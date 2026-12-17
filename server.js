const express = require('express');
const http = require('http');
const { Server } = require('socket.io');
const { randomInt } = require('crypto');

const app = express();
app.use(express.static('public'));
const server = http.createServer(app);
const io = new Server(server);

const SB = 10, BB = 20, START = 1000, rooms = {};
const HN = [
  '하이카드', '원페어', '투페어', '트리플', '스트레이트',
  '플러시', '풀하우스', '포카드', '스트레이트 플러시', '로열 스트레이트 플러시'
];
const cs = c => ({ 11: 'J', 12: 'Q', 13: 'K', 14: 'A' }[c.r] || c.r) + '♠♥♦♣'[c.s];
const say = (r, m) => { r.log.push(m); if (r.log.length > 6) r.log.shift(); };

// ---- 카드/족보 ----
function newDeck() {
  const d = [];
  for (let s = 0; s < 4; s++) for (let r = 2; r <= 14; r++) d.push({ r, s });
  for (let i = d.length - 1; i > 0; i--) {
    const j = randomInt(i + 1);
    [d[i], d[j]] = [d[j], d[i]];
  }
  return d;
}

function eval5(c) {
  const rs = c.map(x => x.r).sort((a, b) => b - a);
  const flush = c.every(x => x.s === c[0].s);
  let straight = 0;
  if (new Set(rs).size === 5) {
    if (rs[0] - rs[4] === 4) straight = rs[0];
    else if (rs[0] === 14 && rs[1] === 5) straight = 5; // 백스트레이트 (A-2-3-4-5)
  }
  const cnt = {};
  rs.forEach(r => cnt[r] = (cnt[r] || 0) + 1);
  const g = Object.keys(cnt).map(Number).sort((a, b) => cnt[b] - cnt[a] || b - a);
  const shape = g.map(r => cnt[r]).join('');
  if (straight && flush) return straight === 14 ? [9, 14] : [8, straight];
  if (shape === '41') return [7, ...g];
  if (shape === '32') return [6, ...g];
  if (flush) return [5, ...rs];
  if (straight) return [4, straight];
  if (shape === '311') return [3, ...g];
  if (shape === '221') return [2, ...g];
  if (shape === '2111') return [1, ...g];
  return [0, ...rs];
}

const cmp = (a, b) => {
  for (let i = 0; i < Math.max(a.length, b.length); i++) {
    const d = (a[i] || 0) - (b[i] || 0);
    if (d) return d;
  }
  return 0;
};

function best7(cards) {
  let best = null;
  const n = cards.length;
  for (let a = 0; a < n; a++) {
    for (let b = a + 1; b < n; b++) {
      const s = eval5(cards.filter((_, i) => i !== a && i !== b));
      if (!best || cmp(s, best) > 0) best = s;
    }
  }
  return best;
}

// ---- 게임 진행 ----
function put(p, a) {
  a = Math.min(a, p.chips);
  p.chips -= a;
  p.bet += a;
  p.total += a;
  if (!p.chips) p.allin = true;
}

function nextActor(r, from) {
  const n = r.players.length;
  for (let i = 1; i <= n; i++) {
    const k = (from + i) % n;
    const p = r.players[k];
    if (!p.folded && !p.allin) return k;
  }
  return -1;
}

function startHand(r) {
  r.players = r.players.filter(p => p.connected);
  r.players.forEach(p => { if (p.chips <= 0) p.chips = START; });
  const n = r.players.length;
  if (n < 2) return say(r, '2명 이상 필요해요');

  r.deck = newDeck();
  r.board = [];
  r.stage = 'preflop';
  r.running = true;
  r.showdown = false;
  r.result = '';
  r.dealer = r.dealer == null ? 0 : (r.dealer + 1) % n;

  r.players.forEach(p => {
    p.hole = [r.deck.pop(), r.deck.pop()];
    p.bet = 0;
    p.total = 0;
    p.folded = false;
    p.allin = false;
    p.acted = false;
    p.score = null;
  });

  const sb = n === 2 ? r.dealer : (r.dealer + 1) % n;
  const bb = (sb + 1) % n;
  put(r.players[sb], SB);
  put(r.players[bb], BB);

  r.currentBet = BB;
  r.minRaise = BB;
  r.turn = bb; // afterAction에서 bb 다음 사람(UTG, 2인일 경우 SB/D)부터 시작
  say(r, `새 판 시작 (SB: ${r.players[sb].name}, BB: ${r.players[bb].name})`);
  afterAction(r);
}

function act(r, p, type, amt) {
  if (!r.running || r.players[r.turn] !== p) return;
  const toCall = r.currentBet - p.bet;

  if (type === 'fold') {
    p.folded = true;
    say(r, p.name + ' 폴드');
  } else if (type === 'check') {
    if (toCall > 0) return;
    say(r, p.name + ' 체크');
  } else if (type === 'call') {
    put(p, toCall);
    say(r, p.name + (toCall ? ' 콜' : ' 체크'));
  } else if (type === 'raise') {
    const max = p.bet + p.chips;
    let to = Math.min(Math.floor(Number(amt)) || 0, max);
    if (to <= r.currentBet) return;
    if (to < r.currentBet + r.minRaise && to < max) return;

    const inc = to - r.currentBet;
    const isFullRaise = inc >= r.minRaise;
    put(p, to - p.bet);
    r.currentBet = to;

    // 정통 룰: 최소 레이즈 이상(Full Raise)일 때만 다른 플레이어의 레이즈 권한을 다시 염
    if (isFullRaise) {
      r.minRaise = inc;
      r.players.forEach(o => { if (o !== p && !o.folded && !o.allin) o.acted = false; });
    }
    say(r, `${p.name} ${p.allin ? '올인' : '레이즈'} ${to}`);
  } else return;

  p.acted = true;
  afterAction(r);
}

function autoAct(r) {
  const p = r.players[r.turn];
  act(r, p, p.bet < r.currentBet ? 'fold' : 'check');
}

function afterAction(r) {
  const alive = r.players.filter(p => !p.folded);
  if (alive.length === 1) {
    const w = alive[0];
    const pot = r.players.reduce((s, p) => s + p.total, 0);
    w.chips += pot;
    return finish(r, `${w.name} 승리 (+${pot})`);
  }

  const can = alive.filter(p => !p.allin);
  const need = !(can.length < 2 && can.every(p => p.bet >= r.currentBet)) &&
    can.some(p => !p.acted || p.bet < r.currentBet);

  if (need) {
    r.turn = nextActor(r, r.turn);
    if (r.turn === -1) return nextStage(r);
    if (!r.players[r.turn].connected) autoAct(r);
  } else {
    nextStage(r);
  }
}

function nextStage(r) {
  r.players.forEach(p => { p.bet = 0; p.acted = false; });
  r.currentBet = 0;
  r.minRaise = BB;

  if (r.stage === 'preflop') {
    r.stage = 'flop';
    r.board.push(r.deck.pop(), r.deck.pop(), r.deck.pop());
  } else if (r.stage === 'flop') {
    r.stage = 'turn';
    r.board.push(r.deck.pop());
  } else if (r.stage === 'turn') {
    r.stage = 'river';
    r.board.push(r.deck.pop());
  } else {
    return showdown(r);
  }

  if (r.players.filter(p => !p.folded && !p.allin).length < 2) return nextStage(r);

  r.turn = nextActor(r, r.dealer);
  if (r.turn === -1) return nextStage(r);
  if (!r.players[r.turn].connected) autoAct(r);
}

function showdown(r) {
  r.stage = 'showdown';
  r.showdown = true;
  r.players.filter(p => !p.folded).forEach(p => p.score = best7(p.hole.concat(r.board)));

  const won = new Map();
  const lv = [...new Set(r.players.filter(p => p.total > 0).map(p => p.total))].sort((a, b) => a - b);
  const n = r.players.length;
  let prev = 0;

  for (const L of lv) {
    const inn = r.players.filter(p => p.total >= L);
    const amt = (L - prev) * inn.length;
    prev = L;
    const el = inn.filter(p => !p.folded);
    if (!el.length) continue;

    const top = el.reduce((m, p) => cmp(p.score, m.score) > 0 ? p : m);
    const w = el.filter(p => cmp(p.score, top.score) === 0);
    const sh = Math.floor(amt / w.length);

    // 정통 룰: 무승부 시 남는 홀수 칩은 딜러 왼쪽(SB)부터 시계방향으로 가장 가까운 승자에게 지급
    const rem = amt - sh * w.length;
    w.sort((a, b) => {
      const da = (r.players.indexOf(a) - r.dealer - 1 + n) % n;
      const db = (r.players.indexOf(b) - r.dealer - 1 + n) % n;
      return da - db;
    });

    w.forEach((p, idx) => {
      const gain = sh + (idx < rem ? 1 : 0);
      p.chips += gain;
      won.set(p, (won.get(p) || 0) + gain);
    });
  }

  finish(r, [...won].map(([p, v]) => `${p.name} +${v} (${HN[p.score[0]]})`).join(', '));
}

function finish(r, text) {
  r.running = false;
  r.turn = -1;
  r.result = text;
  say(r, text);
}

// ---- 통신 ----
function view(r, me) {
  const t = r.players[r.turn];
  return {
    code: r.code,
    running: r.running,
    board: r.board.map(cs),
    pot: r.players.reduce((s, p) => s + p.total, 0),
    currentBet: r.currentBet,
    minRaise: r.minRaise,
    turn: t && r.running ? t.pid : null,
    dealer: r.players[r.dealer]?.pid,
    host: r.players[0]?.pid,
    me: me.pid,
    log: r.log,
    result: r.result,
    players: r.players.map(p => ({
      pid: p.pid,
      name: p.name,
      chips: p.chips,
      bet: p.bet,
      folded: p.folded,
      allin: p.allin,
      connected: p.connected,
      cards: p.folded || !p.hole.length ? [] : (p === me || (r.showdown && !p.folded)) ? p.hole.map(cs) : [null, null]
    }))
  };
}

const broadcast = r => r.players.forEach(p => p.connected && io.to(p.sock).emit('state', view(r, p)));

io.on('connection', s => {
  let r, me;

  s.on('join', ({ code, name, pid }) => {
    code = String(code || '').toUpperCase().slice(0, 8);
    name = String(name || '익명').slice(0, 12);
    pid = String(pid || s.id).slice(0, 40);

    r = rooms[code] || (rooms[code] = {
      code, players: [], board: [], log: [], running: false,
      dealer: null, turn: -1, currentBet: 0, minRaise: BB, result: ''
    });

    me = r.players.find(p => p.pid === pid);
    if (me) {
      me.sock = s.id;
      me.connected = true;
      me.name = name;
    } else {
      if (r.players.length >= 9) return s.emit('err', '방이 가득 찼어요 (최대 9명)');
      me = {
        pid, name, chips: START, hole: [], bet: 0, total: 0,
        folded: true, allin: false, acted: false, score: null,
        connected: true, sock: s.id
      };
      r.players.push(me);
      say(r, name + ' 입장');
    }
    broadcast(r);
  });

  s.on('start', () => {
    if (r && me && !r.running && r.players[0] === me) {
      startHand(r);
      broadcast(r);
    }
  });

  s.on('act', ({ type, amount }) => {
    if (r && me) {
      act(r, me, type, amount);
      broadcast(r);
    }
  });

  s.on('disconnect', () => {
    if (!r || !me || me.sock !== s.id) return;
    me.connected = false;
    if (!r.running) r.players = r.players.filter(p => p !== me);
    else if (r.players[r.turn] === me) autoAct(r);
    if (!r.players.some(p => p.connected)) delete rooms[r.code];
    else broadcast(r);
  });
});

server.listen(process.env.PORT || 3000, () => console.log('holdem server on'));
