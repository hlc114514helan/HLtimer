const STORAGE_KEY = "hlytimer_solves_v9";
const HOLD_DELAY_MS = 300;
const INSPECTION_LIMIT_MS = 15000;
const PLUS2_DEADLINE_MS = 17000;

const COLOR_HEX = {
  W: "#f8fafc",
  Y: "#facc15",
  G: "#22c55e",
  B: "#3b82f6",
  R: "#ef4444",
  O: "#f97316"
};

const MEGA_HEX = {
  U: "#f8fafc",
  F: "#16a34a",
  L: "#9333ea",
  BL: "#facc15",
  BR: "#2563eb",
  R: "#dc2626",
  D: "#9ca3af",
  B: "#84cc16",
  DR: "#f472b6",
  DL: "#f97316",
  DFR: "#e7d3ad",
  DFL: "#38bdf8"
};

const MEGA_DARK_TEXT = new Set(["U", "BL", "B", "DFR", "DFL", "D"]);

const FTO_HEX = {
  U: "#f8fafc",
  D: "#facc15",
  F: "#22c55e",
  B: "#3b82f6",
  R: "#ef4444",
  L: "#9333ea",
  BL: "#f97316",
  BR: "#9ca3af"
};

const ALERT_MODES = ["both", "sound", "voice", "off"];
const ALERT_LABELS = {
  both: "提示：音效＋語音",
  sound: "提示：僅音效",
  voice: "提示：僅語音",
  off: "提示：關閉"
};

const NCUBE_EVENT_SIZE = {
  "222": 2,
  "333": 3,
  "444": 4,
  "555": 5,
  "666": 6,
  "777": 7
};

let currentEvent = "333";
let currentScramble = "";
let inspectionEnabled = true;
let alertMode = "both";
let solvesByEvent = loadSolves();

let timerState = "idle";
let holdTimer = null;
let inspectionStart = 0;
let inspectionRafId = null;
let inspectionPenalty = "none";
let alerted8s = false;
let alerted12s = false;

let startTime = 0;
let rafId = null;
let elapsedMs = 0;
let justStopped = false;
let selectedSolveId = null;

let audioCtx = null;

// ============================================================
// 新增：輸入模式狀態
// ============================================================
let inputMode = "timer"; // "timer" | "gan" | "stackmat" | "voice"
let ganConnection = null;
let ganConnectFn = null;
let ganModuleLoaded = false;
let stackmatStream = null;
let stackmatAudioCtx = null;
let stackmatProcessor = null;
let stackmatSource = null;
let voiceRecognition = null;
let voiceListening = false;

const inspectionToggleBtn = document.getElementById("inspectionToggleBtn");
const alertModeBtn = document.getElementById("alertModeBtn");
const eventSelect = document.getElementById("eventSelect");
const inputModeSelect = document.getElementById("inputModeSelect");
const newScrambleBtn = document.getElementById("newScrambleBtn");
const exportBtn = document.getElementById("exportBtn");
const clearBtn = document.getElementById("clearBtn");
const cubeNetStage = document.getElementById("cubeNetStage");
const cubeNetCaption = document.getElementById("cubeNetCaption");
const scrambleText = document.getElementById("scrambleText");
const scrambleEventLabel = document.getElementById("scrambleEventLabel");
const scrambleTip = document.getElementById("scrambleTip");
const inspectionBadge = document.getElementById("inspectionBadge");
const timerDisplay = document.getElementById("timerDisplay");
const timesList = document.getElementById("timesList");

const statCount = document.getElementById("statCount");
const statBest = document.getElementById("statBest");
const statAo5 = document.getElementById("statAo5");
const statAo12 = document.getElementById("statAo12");
const meanLabel = document.getElementById("meanLabel");

const modalBackdrop = document.getElementById("modalBackdrop");
const modalTitle = document.getElementById("modalTitle");
const modalTime = document.getElementById("modalTime");
const modalEvent = document.getElementById("modalEvent");
const modalScramble = document.getElementById("modalScramble");
const modalPenaltyBtn = document.getElementById("modalPenaltyBtn");
const modalDnfBtn = document.getElementById("modalDnfBtn");
const modalDeleteBtn = document.getElementById("modalDeleteBtn");
const modalCloseBtn = document.getElementById("modalCloseBtn");

const voiceHud = document.getElementById("voiceHud");
const voiceHudText = document.getElementById("voiceHudText");

// === 通用 3D 向量輔助函式（Megaminx / FTO 共用） ===
function vAdd(a, b) {
  return [a[0] + b[0], a[1] + b[1], a[2] + b[2]];
}
function vSub(a, b) {
  return [a[0] - b[0], a[1] - b[1], a[2] - b[2]];
}
function vScale(a, s) {
  return [a[0] * s, a[1] * s, a[2] * s];
}
function vDot(a, b) {
  return a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
}
function vCross(a, b) {
  return [
    a[1] * b[2] - a[2] * b[1],
    a[2] * b[0] - a[0] * b[2],
    a[0] * b[1] - a[1] * b[0]
  ];
}
function vNorm(a) {
  const len = Math.hypot(a[0], a[1], a[2]) || 1;
  return [a[0] / len, a[1] / len, a[2] / len];
}
function rotAroundAxis(vec, axis, angle) {
  const k = vNorm(axis);
  const c = Math.cos(angle);
  const s = Math.sin(angle);
  const kxv = vCross(k, vec);
  const kdv = vDot(k, vec);
  return [
    vec[0] * c + kxv[0] * s + k[0] * kdv * (1 - c),
    vec[1] * c + kxv[1] * s + k[1] * kdv * (1 - c),
    vec[2] * c + kxv[2] * s + k[2] * kdv * (1 - c)
  ];
}
function invertPerm(perm) {
  const inv = new Array(perm.length);
  for (let i = 0; i < perm.length; i++) {
    inv[perm[i]] = i;
  }
  return inv;
}
function lerp2(a, b, t) {
  return [a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t];
}
function fmtPts(pts) {
  return pts.map(([x, y]) => `${x.toFixed(1)},${y.toFixed(1)}`).join(" ");
}

// === 通用 NxNxN 方塊轉動與 2D 展開圖（支援 2~7 階與多層寬轉） ===
function createSolvedCube(size) {
  const faceColor = { U: "W", D: "Y", F: "G", B: "B", L: "O", R: "R" };
  const cube = {};
  for (const f of ["U", "D", "F", "B", "L", "R"]) {
    cube[f] = Array(size * size).fill(faceColor[f]);
  }
  return cube;
}
function rotateMatrixCW(arr, size) {
  const out = Array(size * size);
  for (let r = 0; r < size; r++) {
    for (let c = 0; c < size; c++) {
      out[c * size + (size - 1 - r)] = arr[r * size + c];
    }
  }
  return out;
}
function rotateFace(cube, face, size, turnsCW) {
  let cur = cube[face];
  const steps = ((turnsCW % 4) + 4) % 4;
  for (let i = 0; i < steps; i++) {
    cur = rotateMatrixCW(cur, size);
  }
  cube[face] = cur;
}
function rowIndices(row, size) {
  return Array.from({ length: size }, (_, i) => row * size + i);
}
function colIndices(col, size) {
  return Array.from({ length: size }, (_, i) => i * size + col);
}
function getSlice(cube, face, idxs) {
  return idxs.map((idx) => cube[face][idx]);
}
function setSlice(cube, face, idxs, vals) {
  idxs.forEach((idx, i) => {
    cube[face][idx] = vals[i];
  });
}
function applyLayerCW(cube, face, size, depth) {
  if (depth === 0) rotateFace(cube, face, size, 1);
  const last = size - 1;
  if (face === "U") {
    const r = rowIndices(depth, size);
    const tmp = getSlice(cube, "F", r);
    setSlice(cube, "F", r, getSlice(cube, "R", r));
    setSlice(cube, "R", r, getSlice(cube, "B", r));
    setSlice(cube, "B", r, getSlice(cube, "L", r));
    setSlice(cube, "L", r, tmp);
  } else if (face === "D") {
    const r = rowIndices(last - depth, size);
    const tmp = getSlice(cube, "F", r);
    setSlice(cube, "F", r, getSlice(cube, "L", r));
    setSlice(cube, "L", r, getSlice(cube, "B", r));
    setSlice(cube, "B", r, getSlice(cube, "R", r));
    setSlice(cube, "R", r, tmp);
  } else if (face === "F") {
    const uRow = rowIndices(last - depth, size);
    const rCol = colIndices(depth, size);
    const dRow = rowIndices(depth, size);
    const lCol = colIndices(last - depth, size);
    const tmp = getSlice(cube, "U", uRow);
    setSlice(cube, "U", uRow, getSlice(cube, "L", lCol).reverse());
    setSlice(cube, "L", lCol, getSlice(cube, "D", dRow));
    setSlice(cube, "D", dRow, getSlice(cube, "R", rCol).reverse());
    setSlice(cube, "R", rCol, tmp);
  } else if (face === "B") {
    const uRow = rowIndices(depth, size);
    const lCol = colIndices(depth, size);
    const dRow = rowIndices(last - depth, size);
    const rCol = colIndices(last - depth, size);
    const tmp = getSlice(cube, "U", uRow);
    setSlice(cube, "U", uRow, getSlice(cube, "R", rCol));
    setSlice(cube, "R", rCol, getSlice(cube, "D", dRow).reverse());
    setSlice(cube, "D", dRow, getSlice(cube, "L", lCol));
    setSlice(cube, "L", lCol, tmp.reverse());
  } else if (face === "R") {
    const uCol = colIndices(last - depth, size);
    const bCol = colIndices(depth, size);
    const dCol = colIndices(last - depth, size);
    const fCol = colIndices(last - depth, size);
    const tmp = getSlice(cube, "U", uCol);
    setSlice(cube, "U", uCol, getSlice(cube, "F", fCol));
    setSlice(cube, "F", fCol, getSlice(cube, "D", dCol));
    setSlice(cube, "D", dCol, getSlice(cube, "B", bCol).reverse());
    setSlice(cube, "B", bCol, tmp.reverse());
  } else if (face === "L") {
    const uCol = colIndices(depth, size);
    const fCol = colIndices(depth, size);
    const dCol = colIndices(depth, size);
    const bCol = colIndices(last - depth, size);
    const tmp = getSlice(cube, "U", uCol);
    setSlice(cube, "U", uCol, getSlice(cube, "B", bCol).reverse());
    setSlice(cube, "B", bCol, getSlice(cube, "D", dCol).reverse());
    setSlice(cube, "D", dCol, getSlice(cube, "F", fCol));
    setSlice(cube, "F", fCol, tmp);
  }
}
function applyScrambleToCube(scrambleStr, size) {
  const cube = createSolvedCube(size);
  const tokens = scrambleStr.trim().split(/\s+/).filter(Boolean);
  for (const tok of tokens) {
    const match = tok.match(/^([2-9]?)([UDFBLR])(w?)(['2]?)$/);
    if (!match) continue;
    const [, layerPrefix, baseFace, wideFlag, mod] = match;
    let layers = 1;
    if (wideFlag === "w") {
      layers = layerPrefix ? parseInt(layerPrefix, 10) : 2;
    } else if (layerPrefix) {
      continue;
    }
    layers = Math.min(layers, size);
    let turns = 1;
    if (mod === "'") turns = 3;
    else if (mod === "2") turns = 2;
    for (let t = 0; t < turns; t++) {
      for (let d = 0; d < layers; d++) {
        applyLayerCW(cube, baseFace, size, d);
      }
    }
  }
  return cube;
}
function renderNCubeNet(size) {
  const cube = applyScrambleToCube(currentScramble, size);
  cubeNetCaption.textContent = `${size}x${size}x${size} 展開圖（U 上 / L 左 / F 前 / R 右 / B 後 / D 下）`;
  const grid = document.createElement("div");
  grid.className = "cube-net-grid";
  const layout = [
    { face: "U", col: 2, row: 1 },
    { face: "L", col: 1, row: 2 },
    { face: "F", col: 2, row: 2 },
    { face: "R", col: 3, row: 2 },
    { face: "B", col: 4, row: 2 },
    { face: "D", col: 2, row: 3 }
  ];
  const sizeClass = `n${size}`;
  for (const item of layout) {
    const faceEl = document.createElement("div");
    faceEl.className = `face-grid ${sizeClass}`;
    faceEl.style.gridColumn = String(item.col);
    faceEl.style.gridRow = String(item.row);
    for (const color of cube[item.face]) {
      const cell = document.createElement("div");
      cell.className = `sticker ${color}`;
      faceEl.appendChild(cell);
    }
    grid.appendChild(faceEl);
  }
  cubeNetStage.innerHTML = "";
  cubeNetStage.appendChild(grid);
}

// === Megaminx ===
let megaEngine = null;
function getMegaEngine() {
  if (megaEngine) return megaEngine;
  const faces = ["U", "F", "L", "BL", "BR", "R", "D", "B", "DR", "DL", "DFR", "DFL"];
  const dihedralCos = 1 / Math.sqrt(5);
  const sinT = Math.sqrt(1 - dihedralCos * dihedralCos);
  const normals = { U: [0, 0, 1], D: [0, 0, -1] };
  const upperOrder = ["F", "L", "BL", "BR", "R"];
  upperOrder.forEach((name, i) => {
    const ang = -Math.PI / 2 - i * ((2 * Math.PI) / 5);
    normals[name] = vNorm([sinT * Math.cos(ang), sinT * Math.sin(ang), dihedralCos]);
  });
  const oppMap = {
    U: "D", D: "U", F: "B", B: "F", L: "DR", DR: "L",
    R: "DL", DL: "R", BL: "DFR", DFR: "BL", BR: "DFL", DFL: "BR"
  };
  for (const u of upperOrder) {
    normals[oppMap[u]] = vScale(normals[u], -1);
  }
  const adjMap = {};
  for (const f of faces) {
    const n = normals[f];
    const adj = faces.filter((b) => b !== f && vDot(n, normals[b]) > 0.2);
    const ref = Math.abs(n[2]) < 0.9 ? [0, 0, 1] : [0, 1, 0];
    const e1 = vNorm(vCross(ref, n));
    const e2 = vCross(n, e1);
    adj.sort(
      (a, b) =>
        Math.atan2(vDot(normals[a], e2), vDot(normals[a], e1)) -
        Math.atan2(vDot(normals[b], e2), vDot(normals[b], e1))
    );
    adjMap[f] = adj;
  }
  const stickers = [];
  const faceIndex = {};
  faces.forEach((f, fi) => {
    faceIndex[f] = fi;
    const n = normals[f];
    const adj = adjMap[f];
    stickers.push({ face: f, type: "C", k: 0, normal: n, pos: n });
    for (let k = 0; k < 5; k++) {
      const b1 = adj[k];
      const b2 = adj[(k + 1) % 5];
      const ve = vNorm(vSub(normals[b1], vScale(n, vDot(normals[b1], n))));
      const sumB = vAdd(normals[b1], normals[b2]);
      const vc = vNorm(vSub(sumB, vScale(n, vDot(sumB, n))));
      stickers.push({ face: f, type: "E", k, normal: n, pos: vNorm(vAdd(n, vScale(ve, 0.5))) });
      stickers.push({ face: f, type: "K", k, normal: n, pos: vNorm(vAdd(n, vScale(vc, 0.62))) });
    }
  });
  function findSticker(newN, newP) {
    let bestJ = -1;
    let bestD = -10;
    for (let j = 0; j < stickers.length; j++) {
      if (vDot(stickers[j].normal, newN) > 0.99) {
        const d = vDot(stickers[j].pos, newP);
        if (d > bestD) {
          bestD = d;
          bestJ = j;
        }
      }
    }
    return bestJ;
  }
  function buildSinglePerm(face, stepsCW) {
    const n = normals[face];
    const adjSet = new Set(adjMap[face]);
    const angle = (-stepsCW * 2 * Math.PI) / 5;
    const perm = stickers.map((_, i) => i);
    for (let i = 0; i < stickers.length; i++) {
      const s = stickers[i];
      if (s.face === face || (adjSet.has(s.face) && vDot(s.pos, n) > 0.6)) {
        const j = findSticker(rotAroundAxis(s.normal, n, angle), rotAroundAxis(s.pos, n, angle));
        perm[j] = i;
      }
    }
    return perm;
  }
  function buildWidePerm(fixedFace, stepsCW) {
    const nFix = normals[fixedFace];
    const nOpp = normals[oppMap[fixedFace]];
    const fixAdj = new Set(adjMap[fixedFace]);
    const angle = (-stepsCW * 2 * Math.PI) / 5;
    const perm = stickers.map((_, i) => i);
    for (let i = 0; i < stickers.length; i++) {
      const s = stickers[i];
      const isFixed = s.face === fixedFace || (fixAdj.has(s.face) && vDot(s.pos, nFix) > 0.6);
      if (!isFixed) {
        const j = findSticker(
          rotAroundAxis(s.normal, nOpp, angle),
          rotAroundAxis(s.pos, nOpp, angle)
        );
        perm[j] = i;
      }
    }
    return perm;
  }
  const pU = buildSinglePerm("U", 1);
  const pRpp = buildWidePerm("L", 2);
  const pDpp = buildWidePerm("U", 2);
  const moves = {
    U: pU, "U'": invertPerm(pU),
    "R++": pRpp, "R--": invertPerm(pRpp),
    "D++": pDpp, "D--": invertPerm(pDpp)
  };
  megaEngine = { faces, normals, adjMap, stickers, faceIndex, moves };
  return megaEngine;
}
function renderMegaminxNet() {
  const eng = getMegaEngine();
  let state = eng.stickers.map((s) => s.face);
  const tokens = currentScramble.trim().split(/\s+/).filter(Boolean);
  for (const tok of tokens) {
    const perm = eng.moves[tok];
    if (!perm) continue;
    const next = new Array(state.length);
    for (let i = 0; i < perm.length; i++) next[i] = state[perm[i]];
    state = next;
  }
  const Rp = 38;
  const apothem = Rp * Math.cos(Math.PI / 5);
  const dist = 2 * apothem;
  function makeFrame(f, c2, refNbr, refDir2d) {
    const n = eng.normals[f];
    const d3 = vNorm(vSub(eng.normals[refNbr], vScale(n, vDot(eng.normals[refNbr], n))));
    const p3 = vCross(n, d3);
    const len = Math.hypot(refDir2d[0], refDir2d[1]) || 1;
    const u2 = [refDir2d[0] / len, refDir2d[1] / len];
    const p2 = [u2[1], -u2[0]];
    return { c2, d3, p3, u2, p2, n };
  }
  function projDir(frame, v) {
    const a = vDot(v, frame.d3);
    const b = vDot(v, frame.p3);
    return [frame.u2[0] * a + frame.p2[0] * b, frame.u2[1] * a + frame.p2[1] * b];
  }
  const frames = {};
  const cU = [118, 116];
  const cD = [338, 116];
  frames.U = makeFrame("U", cU, "F", [0, 1]);
  for (const f of ["F", "L", "BL", "BR", "R"]) {
    const dir = projDir(frames.U, eng.normals[f]);
    const len = Math.hypot(dir[0], dir[1]) || 1;
    const u = [dir[0] / len, dir[1] / len];
    frames[f] = makeFrame(f, [cU[0] + u[0] * dist, cU[1] + u[1] * dist], "U", [-u[0], -u[1]]);
  }
  frames.D = makeFrame("D", cD, "B", [0, -1]);
  for (const f of ["B", "DR", "DL", "DFR", "DFL"]) {
    const dir = projDir(frames.D, eng.normals[f]);
    const len = Math.hypot(dir[0], dir[1]) || 1;
    const u = [dir[0] / len, dir[1] / len];
    frames[f] = makeFrame(f, [cD[0] + u[0] * dist, cD[1] + u[1] * dist], "D", [-u[0], -u[1]]);
  }
  const sCenter = 0.44;
  const tCut = 0.30;
  let svgBody = "";
  for (const f of eng.faces) {
    const fr = frames[f];
    const adj = eng.adjMap[f];
    const base = eng.faceIndex[f] * 11;
    const outerV = [];
    const innerV = [];
    for (let k = 0; k < 5; k++) {
      const sumB = vAdd(eng.normals[adj[k]], eng.normals[adj[(k + 1) % 5]]);
      const v3 = vNorm(vSub(sumB, vScale(fr.n, vDot(sumB, fr.n))));
      const d2 = projDir(fr, v3);
      const ov = [fr.c2[0] + d2[0] * Rp, fr.c2[1] + d2[1] * Rp];
      outerV.push(ov);
      innerV.push([
        fr.c2[0] + (ov[0] - fr.c2[0]) * sCenter,
        fr.c2[1] + (ov[1] - fr.c2[1]) * sCenter
      ]);
    }
    const cColorKey = state[base];
    const cFill = MEGA_HEX[cColorKey] || "#94a3b8";
    svgBody += `<polygon points="${fmtPts(innerV)}" fill="${cFill}" stroke="#0f172a" stroke-width="1" stroke-linejoin="round" />`;
    for (let k = 0; k < 5; k++) {
      const prevIdx = (k + 4) % 5;
      const nextIdx = (k + 1) % 5;
      const vPrev = outerV[prevIdx];
      const vCur = outerV[k];
      const vNext = outerV[nextIdx];
      const p1 = lerp2(vPrev, vCur, tCut);
      const p2 = lerp2(vPrev, vCur, 1 - tCut);
      const p3 = lerp2(vCur, vNext, tCut);
      const eFill = MEGA_HEX[state[base + 1 + 2 * k]] || "#94a3b8";
      const kFill = MEGA_HEX[state[base + 2 + 2 * k]] || "#94a3b8";
      svgBody += `<polygon points="${fmtPts([innerV[prevIdx], p1, p2, innerV[k]])}" fill="${eFill}" stroke="#0f172a" stroke-width="1" stroke-linejoin="round" />`;
      svgBody += `<polygon points="${fmtPts([innerV[k], p2, vCur, p3])}" fill="${kFill}" stroke="#0f172a" stroke-width="1" stroke-linejoin="round" />`;
    }
    svgBody += `<polygon points="${fmtPts(outerV)}" fill="none" stroke="#090b0e" stroke-width="2" stroke-linejoin="round" />`;
    const txtFill = MEGA_DARK_TEXT.has(cColorKey) ? "#0f172a" : "#f8fafc";
    svgBody += `<text x="${fr.c2[0].toFixed(1)}" y="${(fr.c2[1] + 3.2).toFixed(1)}" fill="${txtFill}" font-size="${f.length > 2 ? 7.5 : 8.5}" font-weight="800" text-anchor="middle" font-family="ui-monospace, monospace">${f}</text>`;
  }
  cubeNetCaption.textContent = "Megaminx 展開圖（U 上白 / F 前深綠 / L 左紫 / R 右紅 / BL 後左黃 / BR 後右深藍 / D 下灰）";
  cubeNetStage.innerHTML = `<svg class="net-svg" width="456" height="232" viewBox="0 0 456 232">${svgBody}</svg>`;
}

// === Square-1 ===
const SQ1_PIECES = {
  UF: { size: 1, face: "W", sides: ["G"] },
  UFR: { size: 2, face: "W", sides: ["G", "R"] },
  UR: { size: 1, face: "W", sides: ["R"] },
  UBR: { size: 2, face: "W", sides: ["R", "B"] },
  UB: { size: 1, face: "W", sides: ["B"] },
  UBL: { size: 2, face: "W", sides: ["B", "O"] },
  UL: { size: 1, face: "W", sides: ["O"] },
  UFL: { size: 2, face: "W", sides: ["O", "G"] },
  DF: { size: 1, face: "Y", sides: ["G"] },
  DFR: { size: 2, face: "Y", sides: ["G", "R"] },
  DR: { size: 1, face: "Y", sides: ["R"] },
  DBR: { size: 2, face: "Y", sides: ["R", "B"] },
  DB: { size: 1, face: "Y", sides: ["B"] },
  DBL: { size: 2, face: "Y", sides: ["B", "O"] },
  DL: { size: 1, face: "Y", sides: ["O"] },
  DFL: { size: 2, face: "Y", sides: ["O", "G"] }
};
function createSolvedSq1() {
  return {
    U: [
      ["UF", 0], ["UFR", 0], ["UFR", 1], ["UR", 0], ["UBR", 0], ["UBR", 1],
      ["UB", 0], ["UBL", 0], ["UBL", 1], ["UL", 0], ["UFL", 0], ["UFL", 1]
    ],
    D: [
      ["DF", 0], ["DFR", 0], ["DFR", 1], ["DR", 0], ["DBR", 0], ["DBR", 1],
      ["DB", 0], ["DBL", 0], ["DBL", 1], ["DL", 0], ["DFL", 0], ["DFL", 1]
    ],
    eq: 0
  };
}
function canSliceSq1(U, D) {
  return U[0][1] === 0 && U[6][1] === 0 && D[0][1] === 0 && D[6][1] === 0;
}
function rotateSq1(U, D, u, d) {
  const nU = new Array(12);
  const nD = new Array(12);
  for (let i = 0; i < 12; i++) {
    nU[i] = U[(i + u + 24) % 12];
    nD[i] = D[(i - d + 24) % 12];
  }
  return { U: nU, D: nD };
}
function sliceSq1(state) {
  if (!canSliceSq1(state.U, state.D)) return state;
  const flipSlot = ([pid, part]) =>
    SQ1_PIECES[pid].size === 2 ? [pid, 1 - part] : [pid, 0];
  const nU = [];
  const nD = [];
  for (let i = 0; i < 6; i++) {
    nU.push(flipSlot(state.D[5 - i]));
    nD.push(flipSlot(state.U[5 - i]));
  }
  for (let i = 6; i < 12; i++) {
    nU.push(state.U[i]);
    nD.push(state.D[i]);
  }
  return { U: nU, D: nD, eq: 1 - state.eq };
}
function generateSq1Scramble() {
  let state = createSolvedSq1();
  const slashCount = 12;
  const parts = [];
  for (let step = 0; step < slashCount; step++) {
    const validPairs = [];
    for (let u = -5; u <= 6; u++) {
      for (let d = -5; d <= 6; d++) {
        if (u === 0 && d === 0) continue;
        const rot = rotateSq1(state.U, state.D, u, d);
        if (canSliceSq1(rot.U, rot.D)) validPairs.push([u, d]);
      }
    }
    const [u, d] = validPairs[Math.floor(Math.random() * validPairs.length)];
    const rot = rotateSq1(state.U, state.D, u, d);
    state = sliceSq1({ U: rot.U, D: rot.D, eq: state.eq });
    parts.push(`(${u},${d})`);
    parts.push("/");
  }
  if (Math.random() < 0.65) {
    const u = Math.floor(Math.random() * 12) - 5;
    let d = Math.floor(Math.random() * 12) - 5;
    if (u === 0 && d === 0) d = 1;
    parts.push(`(${u},${d})`);
  }
  return parts.join(" ");
}
function applySq1Scramble(scrambleStr) {
  let state = createSolvedSq1();
  const tokens = scrambleStr.match(/\(\s*-?\d+\s*,\s*-?\d+\s*\)|\//g) || [];
  for (const tok of tokens) {
    if (tok === "/") {
      state = sliceSq1(state);
    } else {
      const nums = tok.match(/-?\d+/g);
      if (!nums || nums.length < 2) continue;
      const rot = rotateSq1(state.U, state.D, parseInt(nums[0], 10), parseInt(nums[1], 10));
      state = { U: rot.U, D: rot.D, eq: state.eq };
    }
  }
  return state;
}
function renderSq1LayerSVG(layer, cx, cy, R, band, isBottom) {
  const cos15 = Math.cos(Math.PI / 12);
  const rSeam = R / cos15;
  const rTip = R * Math.SQRT2;
  const rSeamOut = (R + band) / cos15;
  const rTipOut = (R + band) * Math.SQRT2;
  const pt = (angleDeg, rad) => {
    const a = (angleDeg * Math.PI) / 180;
    const x = cx + rad * Math.sin(a);
    const y = cy + (isBottom ? -rad * Math.cos(a) : rad * Math.cos(a));
    return [x, y];
  };
  let startIdx = 0;
  while (startIdx < 12 && layer[startIdx][1] !== 0) startIdx++;
  let svg = "";
  let offset = 0;
  while (offset < 12) {
    const idx = (startIdx + offset) % 12;
    const [pid] = layer[idx];
    const piece = SQ1_PIECES[pid];
    const startDeg = idx * 30;
    const faceFill = COLOR_HEX[piece.face];
    if (piece.size === 1) {
      const endDeg = startDeg + 30;
      const p0 = pt(startDeg, rSeam);
      const p1 = pt(endDeg, rSeam);
      const p0o = pt(startDeg, rSeamOut);
      const p1o = pt(endDeg, rSeamOut);
      const sFill = COLOR_HEX[piece.sides[0]];
      svg += `<polygon points="${fmtPts([p0, p0o, p1o, p1])}" fill="${sFill}" stroke="#090b0e" stroke-width="1.3" stroke-linejoin="round" />`;
      svg += `<polygon points="${fmtPts([[cx, cy], p0, p1])}" fill="${faceFill}" stroke="#090b0e" stroke-width="1.4" stroke-linejoin="round" />`;
      offset += 1;
    } else {
      const midDeg = startDeg + 30;
      const endDeg = startDeg + 60;
      const p0 = pt(startDeg, rSeam);
      const pm = pt(midDeg, rTip);
      const p1 = pt(endDeg, rSeam);
      const p0o = pt(startDeg, rSeamOut);
      const pmo = pt(midDeg, rTipOut);
      const p1o = pt(endDeg, rSeamOut);
      const s0Fill = COLOR_HEX[piece.sides[0]];
      const s1Fill = COLOR_HEX[piece.sides[1]];
      svg += `<polygon points="${fmtPts([p0, p0o, pmo, pm])}" fill="${s0Fill}" stroke="#090b0e" stroke-width="1.3" stroke-linejoin="round" />`;
      svg += `<polygon points="${fmtPts([pm, pmo, p1o, p1])}" fill="${s1Fill}" stroke="#090b0e" stroke-width="1.3" stroke-linejoin="round" />`;
      svg += `<polygon points="${fmtPts([[cx, cy], p0, pm, p1])}" fill="${faceFill}" stroke="#090b0e" stroke-width="1.4" stroke-linejoin="round" />`;
      offset += 2;
    }
  }
  svg += `<line x1="${cx}" y1="${(cy - rTipOut - 5).toFixed(1)}" x2="${cx}" y2="${(cy + rTipOut + 5).toFixed(1)}" stroke="#38bdf8" stroke-width="1.6" stroke-dasharray="4 3" opacity="0.85" />`;
  return svg;
}
function renderSq1Net() {
  const state = applySq1Scramble(currentScramble);
  const R = 46;
  const band = 9;
  const cxU = 96;
  const cxD = 312;
  const cy = 104;
  const eqX = 186;
  const eqY = cy - 9;
  const eqRightPoly =
    state.eq === 0
      ? `<rect x="${eqX + 14}" y="${eqY}" width="22" height="18" fill="${COLOR_HEX.G}" stroke="#090b0e" stroke-width="1.5" rx="2" />`
      : `<polygon points="${eqX + 14},${eqY} ${eqX + 36},${eqY + 4} ${eqX + 30},${eqY + 18} ${eqX + 14},${eqY + 18}" fill="${COLOR_HEX.B}" stroke="#090b0e" stroke-width="1.5" stroke-linejoin="round" />`;
  cubeNetCaption.textContent = `Square-1 展開圖（U 上白 / D 下黃 / F 前綠 / R 右紅 / B 後藍 / L 左橘 · 中層：${state.eq === 0 ? "方" : "翻"}）`;
  cubeNetStage.innerHTML = `
    <svg class="net-svg" width="408" height="206" viewBox="0 0 408 206">
      <text x="${cxU}" y="15" fill="#9aa4b2" font-size="11.5" font-weight="700" text-anchor="middle" font-family="ui-monospace, monospace">U（頂視 · F 在下）</text>
      <text x="${cxD}" y="15" fill="#9aa4b2" font-size="11.5" font-weight="700" text-anchor="middle" font-family="ui-monospace, monospace">D（底視 · F 在上）</text>
      ${renderSq1LayerSVG(state.U, cxU, cy, R, band, false)}
      ${renderSq1LayerSVG(state.D, cxD, cy, R, band, true)}
      <g>
        <text x="${eqX + 18}" y="${eqY - 8}" fill="#9aa4b2" font-size="10" font-weight="700" text-anchor="middle" font-family="ui-monospace, monospace">中層</text>
        <rect x="${eqX}" y="${eqY}" width="12" height="18" fill="${COLOR_HEX.G}" stroke="#090b0e" stroke-width="1.5" rx="2" />
        ${eqRightPoly}
        <text x="${eqX + 18}" y="${eqY + 32}" fill="${state.eq === 0 ? "#86efac" : "#7dd3fc"}" font-size="9.5" font-weight="700" text-anchor="middle" font-family="ui-monospace, monospace">${state.eq === 0 ? "eq=0" : "eq=1"}</text>
      </g>
    </svg>
  `;
}

// === FTO ===
let ftoEngine = null;
function getFtoEngine() {
  if (ftoEngine) return ftoEngine;
  const faces = ["U", "D", "F", "B", "L", "R", "BL", "BR"];
  const sinO = Math.sqrt(8) / 3;
  const cosO = 1 / 3;
  const deg = (d) => (d * Math.PI) / 180;
  const normals = {
    U: [0, 0, 1],
    D: [0, 0, -1],
    F: vNorm([sinO * Math.cos(deg(-90)), sinO * Math.sin(deg(-90)), cosO]),
    BR: vNorm([sinO * Math.cos(deg(30)), sinO * Math.sin(deg(30)), cosO]),
    BL: vNorm([sinO * Math.cos(deg(150)), sinO * Math.sin(deg(150)), cosO]),
    B: vNorm([sinO * Math.cos(deg(90)), sinO * Math.sin(deg(90)), -cosO]),
    L: vNorm([sinO * Math.cos(deg(-150)), sinO * Math.sin(deg(-150)), -cosO]),
    R: vNorm([sinO * Math.cos(deg(-30)), sinO * Math.sin(deg(-30)), -cosO])
  };
  const octVerts = [];
  for (const f of faces) {
    for (const v of faces) {
      const d = vDot(normals[f], normals[v]);
      if (d > -0.5 && d < -0.2) {
        const vec = vNorm(vAdd(normals[f], normals[v]));
        if (!octVerts.some((u) => vDot(u, vec) > 0.99)) octVerts.push(vec);
      }
    }
  }
  function getFaceVertsCCW(f) {
    const n = normals[f];
    const vs = octVerts.filter((v) => vDot(v, n) > 0.5);
    const ref = Math.abs(n[2]) < 0.9 ? [0, 0, 1] : [0, 1, 0];
    const e1 = vNorm(vCross(ref, n));
    const e2 = vCross(n, e1);
    vs.sort((a, b) => Math.atan2(vDot(a, e2), vDot(a, e1)) - Math.atan2(vDot(b, e2), vDot(b, e1)));
    return vs;
  }
  const subTriBary = [
    [[0, 0], [1, 0], [0, 1]],
    [[1, 0], [2, 0], [1, 1]],
    [[1, 0], [1, 1], [0, 1]],
    [[0, 1], [1, 1], [0, 2]],
    [[2, 0], [3, 0], [2, 1]],
    [[2, 0], [2, 1], [1, 1]],
    [[1, 1], [2, 1], [1, 2]],
    [[1, 1], [1, 2], [0, 2]],
    [[0, 2], [1, 2], [0, 3]]
  ];
  const faceVerts = {};
  const stickers = [];
  for (const f of faces) {
    const n = normals[f];
    const [v0, v1, v2] = getFaceVertsCCW(f);
    faceVerts[f] = [v0, v1, v2];
    for (let idx = 0; idx < 9; idx++) {
      const [a, b, c] = subTriBary[idx];
      const i = (a[0] + b[0] + c[0]) / 9;
      const j = (a[1] + b[1] + c[1]) / 9;
      const k = 1 - i - j;
      const pos = [
        k * v0[0] + i * v1[0] + j * v2[0],
        k * v0[1] + i * v1[1] + j * v2[1],
        k * v0[2] + i * v1[2] + j * v2[2]
      ];
      stickers.push({ face: f, idx, normal: n, pos });
    }
  }
  const THRESH = 0.2;
  const perms = {};
  for (const f of faces) {
    const n = normals[f];
    const angle = (-2 * Math.PI) / 3;
    const p = stickers.map((_, i) => i);
    for (let i = 0; i < stickers.length; i++) {
      const s = stickers[i];
      if (vDot(s.pos, n) > THRESH) {
        const nn = rotAroundAxis(s.normal, n, angle);
        const np = rotAroundAxis(s.pos, n, angle);
        let bestJ = -1;
        let bestDist = 999;
        for (let j = 0; j < stickers.length; j++) {
          if (vDot(stickers[j].normal, nn) > 0.99) {
            const d = Math.hypot(
              stickers[j].pos[0] - np[0],
              stickers[j].pos[1] - np[1],
              stickers[j].pos[2] - np[2]
            );
            if (d < bestDist) {
              bestDist = d;
              bestJ = j;
            }
          }
        }
        p[bestJ] = i;
      }
    }
    perms[f] = p;
    perms[f + "'"] = invertPerm(p);
  }
  ftoEngine = { faces, normals, faceVerts, subTriBary, stickers, perms };
  return ftoEngine;
}
function renderFtoNet() {
  const eng = getFtoEngine();
  let state = eng.stickers.map((s) => s.face);
  const tokens = currentScramble.trim().split(/\s+/).filter(Boolean);
  for (const tok of tokens) {
    const perm = eng.perms[tok];
    if (!perm) continue;
    const next = new Array(state.length);
    for (let i = 0; i < perm.length; i++) next[i] = state[perm[i]];
    state = next;
  }
  const s = 82;
  const h = (s * Math.sqrt(3)) / 2;
  const ox = 24 - 0.5 * s;
  const oy = 22;
  const gp = (gx, gy) => [ox + gx * s, oy + gy * h];
  const layout = {
    BL: { vs: [gp(0.5, 0), gp(1.5, 0), gp(1.0, 1)], nbr: "U", e0: gp(1.5, 0), e1: gp(1.0, 1) },
    BR: { vs: [gp(1.5, 0), gp(2.5, 0), gp(2.0, 1)], nbr: "U", e0: gp(1.5, 0), e1: gp(2.0, 1) },
    U: { vs: [gp(1.0, 1), gp(2.0, 1), gp(1.5, 0)], nbr: "F", e0: gp(1.0, 1), e1: gp(2.0, 1) },
    L: { vs: [gp(0.5, 2), gp(1.5, 2), gp(1.0, 1)], nbr: "F", e0: gp(1.0, 1), e1: gp(1.5, 2) },
    F: { vs: [gp(1.0, 1), gp(2.0, 1), gp(1.5, 2)], nbr: "U", e0: gp(1.0, 1), e1: gp(2.0, 1) },
    R: { vs: [gp(1.5, 2), gp(2.5, 2), gp(2.0, 1)], nbr: "F", e0: gp(2.0, 1), e1: gp(1.5, 2) },
    D: { vs: [gp(2.0, 1), gp(3.0, 1), gp(2.5, 2)], nbr: "R", e0: gp(2.0, 1), e1: gp(2.5, 2) },
    B: { vs: [gp(2.5, 2), gp(3.5, 2), gp(3.0, 1)], nbr: "D", e0: gp(3.0, 1), e1: gp(2.5, 2) }
  };
  let svgBody = "";
  eng.faces.forEach((f, fi) => {
    const { vs, nbr, e0, e1 } = layout[f];
    const c2 = [
      (vs[0][0] + vs[1][0] + vs[2][0]) / 3,
      (vs[0][1] + vs[1][1] + vs[2][1]) / 3
    ];
    const n = eng.normals[f];
    const d3 = vNorm(vSub(eng.normals[nbr], vScale(n, vDot(eng.normals[nbr], n))));
    const p3 = vCross(n, d3);
    const mid = [(e0[0] + e1[0]) / 2, (e0[1] + e1[1]) / 2];
    const uRaw = [mid[0] - c2[0], mid[1] - c2[1]];
    const uLen = Math.hypot(uRaw[0], uRaw[1]) || 1;
    const u2 = [uRaw[0] / uLen, uRaw[1] / uLen];
    const p2 = [u2[1], -u2[0]];
    const mappedV = eng.faceVerts[f].map((v3) => {
      const vt = vNorm(vSub(v3, vScale(n, vDot(v3, n))));
      const a = vDot(vt, d3);
      const b = vDot(vt, p3);
      const proj = [
        c2[0] + (s / Math.sqrt(3)) * (u2[0] * a + p2[0] * b),
        c2[1] + (s / Math.sqrt(3)) * (u2[1] * a + p2[1] * b)
      ];
      let best = vs[0];
      let bestD = Infinity;
      for (const tv of vs) {
        const d = Math.hypot(tv[0] - proj[0], tv[1] - proj[1]);
        if (d < bestD) {
          bestD = d;
          best = tv;
        }
      }
      return best;
    });
    const [pv0, pv1, pv2] = mappedV;
    const pt = (i, j) => [
      pv0[0] + (i / 3) * (pv1[0] - pv0[0]) + (j / 3) * (pv2[0] - pv0[0]),
      pv0[1] + (i / 3) * (pv1[1] - pv0[1]) + (j / 3) * (pv2[1] - pv0[1])
    ];
    for (let ti = 0; ti < 9; ti++) {
      const [a, b, c] = eng.subTriBary[ti];
      const fill = FTO_HEX[state[fi * 9 + ti]] || "#94a3b8";
      svgBody += `<polygon points="${fmtPts([pt(a[0], a[1]), pt(b[0], b[1]), pt(c[0], c[1])])}" fill="${fill}" stroke="#0f172a" stroke-width="1.2" stroke-linejoin="round" />`;
    }
    svgBody += `<polygon points="${fmtPts(vs)}" fill="none" stroke="#090b0e" stroke-width="2.6" stroke-linejoin="round" />`;
    svgBody += `<text x="${c2[0].toFixed(1)}" y="${(c2[1] + 4).toFixed(1)}" fill="#0f172a" stroke="#f8fafc" stroke-width="2.5" paint-order="stroke" font-size="10.5" font-weight="800" text-anchor="middle" font-family="ui-monospace, monospace">${f}</text>`;
  });
  cubeNetCaption.textContent = "FTO 展開圖（U 白 / F 綠 / R 紅 / L 紫 / D 黃 / B 藍 / BL 橘 / BR 灰）";
  cubeNetStage.innerHTML = `<svg class="net-svg" width="294" height="186" viewBox="0 0 294 186">${svgBody}</svg>`;
}

// === Pyraminx ===
function createSolvedPyraminx() {
  const faceColor = { F: "G", L: "R", R: "B", D: "Y" };
  const p = {};
  for (const f of ["F", "L", "R", "D"]) p[f] = Array(9).fill(faceColor[f]);
  return p;
}
function cycleVals(p, coords, dir) {
  const vals = coords.map(([f, i]) => p[f][i]);
  const n = vals.length;
  for (let k = 0; k < n; k++) {
    const [f, i] = coords[k];
    const srcIdx = dir === 1 ? (k - 1 + n) % n : (k + 1) % n;
    p[f][i] = vals[srcIdx];
  }
}
function applyPyraminxMove(p, moveToken) {
  if (!moveToken) return;
  const isTip = "ulrb".includes(moveToken[0]);
  const axis = moveToken[0].toUpperCase();
  const dir = moveToken.endsWith("'") ? -1 : 1;
  if (axis === "U") {
    cycleVals(p, [["F", 0], ["L", 0], ["R", 0]], dir);
    if (!isTip) {
      cycleVals(p, [["F", 2], ["L", 2], ["R", 2]], dir);
      cycleVals(p, [["F", 1], ["L", 1], ["R", 1]], dir);
      cycleVals(p, [["F", 3], ["L", 3], ["R", 3]], dir);
    }
  } else if (axis === "L") {
    cycleVals(p, [["F", 4], ["D", 8], ["L", 8]], dir);
    if (!isTip) {
      cycleVals(p, [["F", 5], ["D", 7], ["L", 7]], dir);
      cycleVals(p, [["F", 6], ["D", 3], ["L", 3]], dir);
      cycleVals(p, [["F", 1], ["D", 6], ["L", 6]], dir);
    }
  } else if (axis === "R") {
    cycleVals(p, [["F", 8], ["R", 4], ["D", 4]], dir);
    if (!isTip) {
      cycleVals(p, [["F", 7], ["R", 5], ["D", 5]], dir);
      cycleVals(p, [["F", 3], ["R", 6], ["D", 6]], dir);
      cycleVals(p, [["F", 6], ["R", 1], ["D", 1]], dir);
    }
  } else if (axis === "B") {
    cycleVals(p, [["L", 4], ["D", 0], ["R", 8]], dir);
    if (!isTip) {
      cycleVals(p, [["L", 5], ["D", 2], ["R", 7]], dir);
      cycleVals(p, [["L", 6], ["D", 1], ["R", 3]], dir);
      cycleVals(p, [["L", 1], ["D", 3], ["R", 6]], dir);
    }
  }
}
function svgPyramFace(stickers, v0, v1, v2) {
  const pt = (i, j) => [
    v0[0] + (i / 3) * (v1[0] - v0[0]) + (j / 3) * (v2[0] - v0[0]),
    v0[1] + (i / 3) * (v1[1] - v0[1]) + (j / 3) * (v2[1] - v0[1])
  ];
  const fmt = (a, b, c) =>
    [a, b, c].map(([x, y]) => `${x.toFixed(1)},${y.toFixed(1)}`).join(" ");
  const tris = [
    fmt(pt(0, 0), pt(1, 0), pt(0, 1)),
    fmt(pt(1, 0), pt(2, 0), pt(1, 1)),
    fmt(pt(1, 0), pt(1, 1), pt(0, 1)),
    fmt(pt(0, 1), pt(1, 1), pt(0, 2)),
    fmt(pt(2, 0), pt(3, 0), pt(2, 1)),
    fmt(pt(2, 0), pt(2, 1), pt(1, 1)),
    fmt(pt(1, 1), pt(2, 1), pt(1, 2)),
    fmt(pt(1, 1), pt(1, 2), pt(0, 2)),
    fmt(pt(0, 2), pt(1, 2), pt(0, 3))
  ];
  const cells = tris.map((pts, idx) => {
    const fill = COLOR_HEX[stickers[idx]] || "#94a3b8";
    return `<polygon points="${pts}" fill="${fill}" stroke="#0f172a" stroke-width="1.5" stroke-linejoin="round" />`;
  }).join("");
  const border = `<polygon points="${fmt(v0, v1, v2)}" fill="none" stroke="#090b0e" stroke-width="3" stroke-linejoin="round" />`;
  return cells + border;
}
function renderPyraminxNet() {
  const p = createSolvedPyraminx();
  const tokens = currentScramble.trim().split(/\s+/).filter(Boolean);
  for (const tok of tokens) applyPyraminxMove(p, tok);
  const s = 162;
  const h = (s * Math.sqrt(3)) / 2;
  const ox = 24;
  const oy = 20;
  const vU = [ox + s, oy];
  const vBL = [ox, oy];
  const vBR = [ox + 2 * s, oy];
  const vL = [ox + s / 2, oy + h];
  const vR = [ox + 1.5 * s, oy + h];
  const vBD = [ox + s, oy + 2 * h];
  cubeNetCaption.textContent = "Pyraminx 展開圖（F 前綠 / D 下黃 / L 左紅 / R 右藍）";
  cubeNetStage.innerHTML = `
    <svg class="net-svg" width="276" height="240" viewBox="0 0 372 322">
      ${svgPyramFace(p.F, vU, vL, vR)}
      ${svgPyramFace(p.L, vU, vBL, vL)}
      ${svgPyramFace(p.R, vU, vR, vBR)}
      ${svgPyramFace(p.D, vBD, vR, vL)}
      <g fill="#9aa4b2" font-size="13" font-weight="700" text-anchor="middle" font-family="ui-monospace, monospace">
        <text x="${vU[0]}" y="13">U</text>
        <text x="12" y="24">B</text>
        <text x="360" y="24">B</text>
        <text x="${(vL[0] - 14).toFixed(1)}" y="${(vL[1] + 5).toFixed(1)}">L</text>
        <text x="${(vR[0] + 14).toFixed(1)}" y="${(vR[1] + 5).toFixed(1)}">R</text>
        <text x="${vBD[0]}" y="317">B</text>
      </g>
    </svg>
  `;
}

// === Skewb ===
function createSolvedSkewb() {
  const faceColor = { U: "W", D: "Y", F: "G", B: "B", L: "O", R: "R" };
  const s = {};
  for (const f of ["U", "D", "F", "B", "L", "R"]) s[f] = Array(5).fill(faceColor[f]);
  return s;
}
function cycleSkewb(s, coords, dir) {
  const vals = coords.map(([f, i]) => s[f][i]);
  const n = vals.length;
  for (let k = 0; k < n; k++) {
    const [f, i] = coords[k];
    const srcIdx = dir === 1 ? (k - 1 + n) % n : (k + 1) % n;
    s[f][i] = vals[srcIdx];
  }
}
function applySkewbMove(s, moveToken) {
  if (!moveToken) return;
  const move = moveToken[0].toUpperCase();
  const dir = moveToken.endsWith("'") ? -1 : 1;
  if (move === "U") {
    cycleSkewb(s, [["U", 0], ["L", 0], ["B", 0]], dir);
    cycleSkewb(s, [["U", 1], ["L", 1], ["B", 2]], dir);
    cycleSkewb(s, [["U", 4], ["L", 4], ["B", 1]], dir);
    cycleSkewb(s, [["L", 2], ["B", 3], ["U", 2]], dir);
    cycleSkewb(s, [["F", 1], ["D", 4], ["R", 2]], dir);
  } else if (move === "L") {
    cycleSkewb(s, [["D", 0], ["L", 0], ["F", 0]], dir);
    cycleSkewb(s, [["D", 1], ["L", 3], ["F", 4]], dir);
    cycleSkewb(s, [["D", 4], ["L", 2], ["F", 3]], dir);
    cycleSkewb(s, [["L", 4], ["F", 1], ["D", 2]], dir);
    cycleSkewb(s, [["B", 3], ["U", 4], ["R", 4]], dir);
  } else if (move === "R") {
    cycleSkewb(s, [["D", 0], ["R", 0], ["B", 0]], dir);
    cycleSkewb(s, [["D", 3], ["R", 3], ["B", 4]], dir);
    cycleSkewb(s, [["D", 2], ["R", 2], ["B", 3]], dir);
    cycleSkewb(s, [["R", 4], ["B", 1], ["D", 4]], dir);
    cycleSkewb(s, [["F", 3], ["U", 2], ["L", 4]], dir);
  } else if (move === "B") {
    cycleSkewb(s, [["D", 0], ["B", 0], ["L", 0]], dir);
    cycleSkewb(s, [["D", 4], ["B", 3], ["L", 4]], dir);
    cycleSkewb(s, [["D", 3], ["B", 2], ["L", 3]], dir);
    cycleSkewb(s, [["B", 4], ["L", 1], ["D", 1]], dir);
    cycleSkewb(s, [["R", 3], ["U", 1], ["F", 4]], dir);
  }
}
function svgSkewbFace(stickers, ox, oy, size) {
  const mx = ox + size / 2;
  const my = oy + size / 2;
  const x0 = ox, y0 = oy;
  const x1 = ox + size, y1 = oy + size;
  const polys = [
    { pts: `${mx},${y0} ${x1},${my} ${mx},${y1} ${x0},${my}`, color: stickers[0] },
    { pts: `${x0},${y0} ${mx},${y0} ${x0},${my}`, color: stickers[1] },
    { pts: `${mx},${y0} ${x1},${y0} ${x1},${my}`, color: stickers[2] },
    { pts: `${x1},${my} ${x1},${y1} ${mx},${y1}`, color: stickers[3] },
    { pts: `${x0},${my} ${mx},${y1} ${x0},${y1}`, color: stickers[4] }
  ];
  const cells = polys.map((item) => {
    const fill = COLOR_HEX[item.color] || "#94a3b8";
    return `<polygon points="${item.pts}" fill="${fill}" stroke="#0f172a" stroke-width="1.5" stroke-linejoin="round" />`;
  }).join("");
  const border = `<rect x="${x0}" y="${y0}" width="${size}" height="${size}" fill="none" stroke="#090b0e" stroke-width="2.6" rx="3" />`;
  return cells + border;
}
function renderSkewbNet() {
  const s = createSolvedSkewb();
  const tokens = currentScramble.trim().split(/\s+/).filter(Boolean);
  for (const tok of tokens) applySkewbMove(s, tok);
  cubeNetCaption.textContent = "Skewb 展開圖（U 上白 / L 左橘 / F 前綠 / R 右紅 / B 後藍 / D 下黃 · FCN 固定角 UFR）";
  const fSize = 70;
  const gap = 6;
  cubeNetStage.innerHTML = `
    <svg class="net-svg" width="320" height="238" viewBox="0 0 320 238">
      ${svgSkewbFace(s.U, 8 + fSize + gap, 6, fSize)}
      ${svgSkewbFace(s.L, 8, 6 + fSize + gap, fSize)}
      ${svgSkewbFace(s.F, 8 + fSize + gap, 6 + fSize + gap, fSize)}
      ${svgSkewbFace(s.R, 8 + 2 * (fSize + gap), 6 + fSize + gap, fSize)}
      ${svgSkewbFace(s.B, 8 + 3 * (fSize + gap), 6 + fSize + gap, fSize)}
      ${svgSkewbFace(s.D, 8 + fSize + gap, 6 + 2 * (fSize + gap), fSize)}
    </svg>
  `;
}
function renderCubeNet() {
  const nCubeSize = NCUBE_EVENT_SIZE[currentEvent];
  if (nCubeSize) renderNCubeNet(nCubeSize);
  else if (currentEvent === "megaminx") renderMegaminxNet();
  else if (currentEvent === "sq1") renderSq1Net();
  else if (currentEvent === "fto") renderFtoNet();
  else if (currentEvent === "pyram") renderPyraminxNet();
  else if (currentEvent === "skewb") renderSkewbNet();
}

// === 音效 ===
function ensureAudioContext() {
  const AudioContextClass = window.AudioContext || window.webkitAudioContext;
  if (!AudioContextClass) return null;
  if (!audioCtx) audioCtx = new AudioContextClass();
  if (audioCtx.state === "suspended") audioCtx.resume().catch(() => {});
  return audioCtx;
}
function playTone(freq, durationSec, startOffsetSec = 0, gainPeak = 0.16) {
  const ctx = ensureAudioContext();
  if (!ctx) return;
  const now = ctx.currentTime + startOffsetSec;
  const osc = ctx.createOscillator();
  const gain = ctx.createGain();
  osc.type = "sine";
  osc.frequency.setValueAtTime(freq, now);
  gain.gain.setValueAtTime(0.0001, now);
  gain.gain.exponentialRampToValueAtTime(gainPeak, now + 0.015);
  gain.gain.exponentialRampToValueAtTime(0.0001, now + durationSec);
  osc.connect(gain);
  gain.connect(ctx.destination);
  osc.start(now);
  osc.stop(now + durationSec + 0.02);
}
function playBeep8s() { playTone(660, 0.14, 0, 0.15); }
function playBeep12s() {
  playTone(880, 0.11, 0, 0.18);
  playTone(1046.5, 0.14, 0.14, 0.18);
}
function speakPhrase(text) {
  if (!("speechSynthesis" in window)) return false;
  try {
    window.speechSynthesis.cancel();
    const utter = new SpeechSynthesisUtterance(text);
    utter.lang = "en-US";
    utter.rate = 1.05;
    utter.volume = 1;
    window.speechSynthesis.speak(utter);
    return true;
  } catch {
    return false;
  }
}
function triggerInspectionAlert(secMark) {
  if (alertMode === "off") return;
  const wantSound = alertMode === "both" || alertMode === "sound";
  const wantVoice = alertMode === "both" || alertMode === "voice";
  if (wantSound) {
    if (secMark === 8) playBeep8s();
    if (secMark === 12) playBeep12s();
  }
  if (wantVoice) {
    const phrase = secMark === 8 ? "8 seconds" : "12 seconds";
    const spoke = speakPhrase(phrase);
    if (!spoke && !wantSound) {
      if (secMark === 8) playBeep8s();
      if (secMark === 12) playBeep12s();
    }
  }
}

// === 儲存 ===
function createEmptySolves() {
  return {
    "333": [], "222": [], "444": [], "555": [], "666": [], "777": [],
    megaminx: [], sq1: [], fto: [], pyram: [], skewb: []
  };
}
function loadSolves() {
  try {
    const raw = localStorage.getItem(STORAGE_KEY);
    return raw ? JSON.parse(raw) : createEmptySolves();
  } catch {
    return createEmptySolves();
  }
}
function saveSolves() {
  localStorage.setItem(STORAGE_KEY, JSON.stringify(solvesByEvent));
}
function getCurrentSolves() {
  if (!solvesByEvent[currentEvent]) solvesByEvent[currentEvent] = [];
  return solvesByEvent[currentEvent];
}

function formatTime(ms) {
  if (ms == null || Number.isNaN(ms)) return "-";
  const totalCentis = Math.round(ms / 10);
  const centis = totalCentis % 100;
  const totalSeconds = Math.floor(totalCentis / 100);
  const seconds = totalSeconds % 60;
  const minutes = Math.floor(totalSeconds / 60);
  const csStr = String(centis).padStart(2, "0");
  if (minutes > 0) return `${minutes}:${String(seconds).padStart(2, "0")}.${csStr}`;
  return `${seconds}.${csStr}`;
}
function formatSolveLabel(solve) {
  if (solve.dnf) return "DNF";
  const total = solve.baseMs + (solve.plus2 ? 2000 : 0);
  return formatTime(total) + (solve.plus2 ? "+" : "");
}
function effectiveMsOrInfinity(solve) {
  if (solve.dnf) return Infinity;
  return solve.baseMs + (solve.plus2 ? 2000 : 0);
}
function calcAoN(arr, n) {
  if (arr.length < n) return null;
  const slice = arr.slice(-n).map(effectiveMsOrInfinity);
  const dnfCount = slice.filter((v) => !Number.isFinite(v)).length;
  if (dnfCount >= 2) return Infinity;
  const sorted = [...slice].sort((a, b) => a - b);
  const trimmed = sorted.slice(1, -1);
  if (trimmed.some((v) => !Number.isFinite(v))) return Infinity;
  return trimmed.reduce((acc, v) => acc + v, 0) / trimmed.length;
}
function formatAvgResult(val) {
  if (val == null) return "-";
  if (!Number.isFinite(val)) return "DNF";
  return formatTime(val);
}

// === 打亂產生器（原樣保留） ===
function generateScramble(event) {
  const pick = (list) => list[Math.floor(Math.random() * list.length)];
  if (event === "333" || event === "222") {
    const faces = ["U", "D", "L", "R", "F", "B"];
    const axis = { U: 0, D: 0, L: 1, R: 1, F: 2, B: 2 };
    const mods = ["", "'", "2"];
    const len = event === "222" ? 9 : 20;
    const moves = [];
    let lastFace = "";
    let lastAxis = -1;
    while (moves.length < len) {
      const f = pick(faces);
      const ax = axis[f];
      if (f === lastFace) continue;
      if (ax === lastAxis && moves.length >= 2 && axis[moves[moves.length - 2][0]] === ax) continue;
      moves.push(f + pick(mods));
      lastFace = f;
      lastAxis = ax;
    }
    return moves.join(" ");
  }
  if (event === "444") {
    const faces = ["U", "D", "L", "R", "F", "B", "Uw", "Rw", "Fw"];
    const mods = ["", "'", "2"];
    const moves = [];
    let prevBase = "";
    while (moves.length < 40) {
      const m = pick(faces);
      const base = m[0];
      if (base === prevBase) continue;
      moves.push(m + pick(mods));
      prevBase = base;
    }
    return moves.join(" ");
  }
  if (event === "555" || event === "666" || event === "777") {
    const configs = {
      "555": { len: 60, faces: ["U", "D", "L", "R", "F", "B", "Uw", "Dw", "Lw", "Rw", "Fw", "Bw"] },
      "666": { len: 80, faces: ["U", "D", "L", "R", "F", "B", "Uw", "Dw", "Lw", "Rw", "Fw", "Bw", "3Uw", "3Rw", "3Fw"] },
      "777": { len: 100, faces: ["U", "D", "L", "R", "F", "B", "Uw", "Dw", "Lw", "Rw", "Fw", "Bw", "3Uw", "3Dw", "3Lw", "3Rw", "3Fw", "3Bw"] }
    };
    const { len, faces } = configs[event];
    const axisMap = { U: 0, D: 0, L: 1, R: 1, F: 2, B: 2 };
    const mods = ["", "'", "2"];
    const moves = [];
    let lastAxis = -1;
    let lastFace = "";
    let axisCount = 0;
    let usedOnAxis = new Set();
    while (moves.length < len) {
      const m = pick(faces);
      const baseFace = m.match(/[UDFBLR]/)[0];
      const ax = axisMap[baseFace];
      if (ax === lastAxis) {
        if (axisCount >= 2 || usedOnAxis.has(m) || baseFace === lastFace) continue;
        axisCount++;
      } else {
        lastAxis = ax;
        axisCount = 1;
        usedOnAxis = new Set();
      }
      usedOnAxis.add(m);
      lastFace = baseFace;
      moves.push(m + pick(mods));
    }
    return moves.join(" ");
  }
  if (event === "megaminx") {
    const lines = [];
    for (let row = 0; row < 7; row++) {
      const tokens = [];
      for (let i = 0; i < 10; i++) {
        const face = i % 2 === 0 ? "R" : "D";
        const dir = Math.random() < 0.5 ? "++" : "--";
        tokens.push(face + dir);
      }
      tokens.push(Math.random() < 0.5 ? "U" : "U'");
      lines.push(tokens.join(" "));
    }
    return lines.join("\n");
  }
  if (event === "sq1") return generateSq1Scramble();
  if (event === "fto") {
    const faces = ["U", "D", "F", "B", "L", "R", "BL", "BR"];
    const axisMap = { U: 0, D: 0, F: 1, B: 1, R: 2, BL: 2, L: 3, BR: 3 };
    const mods = ["", "'"];
    const moves = [];
    let lastAxis = -1;
    let lastFace = "";
    let usedOnAxis = new Set();
    while (moves.length < 30) {
      const f = pick(faces);
      const ax = axisMap[f];
      if (f === lastFace) continue;
      if (ax === lastAxis) {
        if (usedOnAxis.size >= 2 || usedOnAxis.has(f)) continue;
      } else {
        lastAxis = ax;
        usedOnAxis = new Set();
      }
      usedOnAxis.add(f);
      lastFace = f;
      moves.push(f + pick(mods));
    }
    return moves.join(" ");
  }
  if (event === "pyram") {
    const faces = ["U", "L", "R", "B"];
    const tips = ["u", "l", "r", "b"];
    const mods = ["", "'"];
    const moves = [];
    let last = "";
    for (let i = 0; i < 8; i++) {
      let f = pick(faces);
      while (f === last) f = pick(faces);
      last = f;
      moves.push(f + pick(mods));
    }
    for (const t of tips) {
      if (Math.random() < 0.65) moves.push(t + pick(mods));
    }
    return moves.join(" ");
  }
  if (event === "skewb") {
    const moves = ["U", "L", "R", "B"];
    const mods = ["", "'"];
    const res = [];
    let last = "";
    for (let i = 0; i < 9; i++) {
      let m = pick(moves);
      while (m === last) m = pick(moves);
      last = m;
      res.push(m + pick(mods));
    }
    return res.join(" ");
  }
  return "";
}

function refreshScramble() {
  currentScramble = generateScramble(currentEvent);
  scrambleText.textContent = currentScramble;
  scrambleText.classList.remove("scramble-mid", "scramble-long", "scramble-mega", "scramble-sq1");
  if (currentEvent === "444" || currentEvent === "555" || currentEvent === "fto") scrambleText.classList.add("scramble-mid");
  else if (currentEvent === "666" || currentEvent === "777") scrambleText.classList.add("scramble-long");
  else if (currentEvent === "megaminx") scrambleText.classList.add("scramble-mega");
  else if (currentEvent === "sq1") scrambleText.classList.add("scramble-sq1");
  scrambleEventLabel.textContent = `項目：${eventSelect.options[eventSelect.selectedIndex].text}`;
  renderCubeNet();
}

function renderStatsAndList() {
  const list = getCurrentSolves();
  statCount.textContent = String(list.length);
  if (list.length === 0) {
    statBest.textContent = "-";
    statAo5.textContent = "-";
    statAo12.textContent = "-";
    meanLabel.textContent = "Mean: -";
    timesList.innerHTML = `<div style="color: var(--muted); font-size: 0.82rem; padding: 12px; text-align: center;">尚無成績，按住空白鍵開始</div>`;
    return;
  }
  const validTimes = list.filter((s) => !s.dnf).map((s) => s.baseMs + (s.plus2 ? 2000 : 0));
  const best = validTimes.length > 0 ? Math.min(...validTimes) : Infinity;
  const mean = validTimes.length > 0 ? validTimes.reduce((a, b) => a + b, 0) / validTimes.length : Infinity;
  const ao5 = calcAoN(list, 5);
  const ao12 = calcAoN(list, 12);
  statBest.textContent = formatAvgResult(best);
  statAo5.textContent = formatAvgResult(ao5);
  statAo12.textContent = formatAvgResult(ao12);
  meanLabel.textContent = `Mean: ${formatAvgResult(mean)}`;
  timesList.innerHTML = "";
  [...list].reverse().forEach((solve, revIdx) => {
    const idx = list.length - revIdx;
    const row = document.createElement("div");
    row.className = "time-row";
    const idxSpan = document.createElement("span");
    idxSpan.className = "time-idx";
    idxSpan.textContent = `#${idx}`;
    const valSpan = document.createElement("span");
    valSpan.className = "time-main" + (solve.dnf ? " dnf" : "");
    valSpan.textContent = formatSolveLabel(solve);
    valSpan.addEventListener("click", () => openModal(solve.id, idx));
    const actions = document.createElement("div");
    actions.className = "time-actions";
    const p2Btn = document.createElement("button");
    p2Btn.textContent = "+2";
    p2Btn.title = "切換 +2";
    p2Btn.disabled = solve.dnf;
    if (solve.plus2 && !solve.dnf) p2Btn.style.borderColor = "var(--holding)";
    p2Btn.addEventListener("click", (e) => { e.stopPropagation(); togglePlus2(solve.id); });
    const dnfBtn = document.createElement("button");
    dnfBtn.textContent = "DNF";
    dnfBtn.title = "切換 DNF";
    if (solve.dnf) dnfBtn.style.borderColor = "var(--danger)";
    dnfBtn.addEventListener("click", (e) => { e.stopPropagation(); toggleDnf(solve.id); });
    const delBtn = document.createElement("button");
    delBtn.textContent = "×";
    delBtn.title = "刪除";
    delBtn.addEventListener("click", (e) => { e.stopPropagation(); deleteSolve(solve.id); });
    actions.append(p2Btn, dnfBtn, delBtn);
    row.append(idxSpan, valSpan, actions);
    timesList.appendChild(row);
  });
}

function clearAllTimerClasses() {
  timerDisplay.classList.remove(
    "inspecting", "inspect-warn8", "inspect-warn12", "inspect-plus2",
    "holding", "ready", "running", "dnf"
  );
  inspectionBadge.classList.remove("warn8", "warn12", "penalty");
}
function setBadge(text, cls = "") {
  inspectionBadge.textContent = text;
  inspectionBadge.className = "inspection-badge" + (cls ? ` ${cls}` : "");
}

function startInspection() {
  ensureAudioContext();
  cancelAnimationFrame(rafId);
  cancelAnimationFrame(inspectionRafId);
  clearTimeout(holdTimer);
  timerState = "inspecting";
  inspectionStart = performance.now();
  inspectionPenalty = "none";
  alerted8s = false;
  alerted12s = false;
  clearAllTimerClasses();
  timerDisplay.classList.add("inspecting");
  setBadge("觀察中 · 按住空白鍵轉綠後放開開始計時");
  const stepInspection = (now) => {
    if (timerState !== "inspecting" && timerState !== "holding_solve" && timerState !== "ready_solve") return;
    const elapsed = now - inspectionStart;
    if (elapsed < INSPECTION_LIMIT_MS) {
      const remainingSec = Math.ceil((INSPECTION_LIMIT_MS - elapsed) / 1000);
      timerDisplay.textContent = String(Math.max(1, remainingSec));
      if (elapsed >= 12000) {
        if (!alerted12s) {
          alerted12s = true;
          triggerInspectionAlert(12);
          setBadge("12 秒提示！剩餘不到 3 秒", "warn12");
        }
        if (timerState === "inspecting") {
          timerDisplay.classList.remove("inspect-warn8");
          timerDisplay.classList.add("inspect-warn12");
        }
      } else if (elapsed >= 8000) {
        if (!alerted8s) {
          alerted8s = true;
          triggerInspectionAlert(8);
          setBadge("8 秒提示！準備開始觀察收尾", "warn8");
        }
        if (timerState === "inspecting") timerDisplay.classList.add("inspect-warn8");
      }
    } else if (elapsed < PLUS2_DEADLINE_MS) {
      inspectionPenalty = "plus2";
      timerDisplay.textContent = "+2";
      if (timerState === "inspecting") {
        timerDisplay.classList.remove("inspect-warn8", "inspect-warn12");
        timerDisplay.classList.add("inspect-plus2");
      }
      setBadge("已超過 15 秒：本局自動判 +2（17 秒後 DNF）", "penalty");
    } else {
      inspectionPenalty = "dnf";
      recordAndResetDnf();
      return;
    }
    inspectionRafId = requestAnimationFrame(stepInspection);
  };
  inspectionRafId = requestAnimationFrame(stepInspection);
}

function recordAndResetDnf() {
  cancelAnimationFrame(inspectionRafId);
  cancelAnimationFrame(rafId);
  clearTimeout(holdTimer);
  timerState = "idle";
  const list = getCurrentSolves();
  list.push({
    id: crypto.randomUUID ? crypto.randomUUID() : String(Date.now() + Math.random()),
    baseMs: 0, plus2: false, dnf: true,
    scramble: currentScramble, date: new Date().toISOString()
  });
  saveSolves();
  renderStatsAndList();
  refreshScramble();
  clearAllTimerClasses();
  timerDisplay.classList.add("dnf");
  timerDisplay.textContent = "DNF";
  setBadge("觀察超過 17 秒，已自動記錄為 DNF", "penalty");
}

function beginHold() {
  ensureAudioContext();
  if (inputMode !== "timer") return; // GAN / Stackmat / 語音模式時 Space 不觸發
  if (modalBackdrop.classList.contains("open")) return;
  if (timerState === "running") {
    stopTimer();
    justStopped = true;
    return;
  }
  if (timerState === "inspecting") {
    timerState = "holding_solve";
    clearAllTimerClasses();
    timerDisplay.classList.add("holding");
    setBadge("按住空白鍵中…轉綠後放開開始計時");
    clearTimeout(holdTimer);
    holdTimer = setTimeout(() => {
      if (timerState === "holding_solve") {
        timerState = "ready_solve";
        clearAllTimerClasses();
        timerDisplay.classList.add("ready");
        setBadge("已就緒（綠色）！放開空白鍵開始計時", "warn8");
      }
    }, HOLD_DELAY_MS);
    return;
  }
  if (timerState === "idle") {
    timerState = "holding_start";
    clearAllTimerClasses();
    timerDisplay.classList.add("holding");
    timerDisplay.textContent = "0.00";
    setBadge(inspectionEnabled ? "放開空白鍵後開始 15 秒 WCA 觀察" : "轉綠後放開空白鍵開始計時");
    clearTimeout(holdTimer);
    holdTimer = setTimeout(() => {
      if (timerState === "holding_start") {
        clearAllTimerClasses();
        timerDisplay.classList.add("ready");
        setBadge(inspectionEnabled ? "放開空白鍵進入觀察倒數" : "放開空白鍵開始計時");
      }
    }, HOLD_DELAY_MS);
  }
}

function releaseHold() {
  if (inputMode !== "timer") return;
  if (justStopped) { justStopped = false; return; }
  clearTimeout(holdTimer);
  if (timerState === "holding_start") {
    if (inspectionEnabled) startInspection();
    else startTimer("none");
    return;
  }
  if (timerState === "holding_solve") {
    timerState = "inspecting";
    clearAllTimerClasses();
    timerDisplay.classList.add("inspecting");
    setBadge("觀察中 · 按住空白鍵轉綠後放開開始計時");
    return;
  }
  if (timerState === "ready_solve") {
    const elapsedInsp = performance.now() - inspectionStart;
    if (elapsedInsp >= PLUS2_DEADLINE_MS) {
      recordAndResetDnf();
    } else {
      const penalty = elapsedInsp >= INSPECTION_LIMIT_MS ? "plus2" : inspectionPenalty;
      startTimer(penalty);
    }
  }
}

function startTimer(penaltyFromInspection) {
  cancelAnimationFrame(inspectionRafId);
  inspectionPenalty = penaltyFromInspection;
  timerState = "running";
  clearAllTimerClasses();
  timerDisplay.classList.add("running");
  if (inspectionPenalty === "plus2") setBadge("觀察超時（15–17s）：本局已帶 +2 罰時", "penalty");
  else setBadge("計時中…按任意鍵停止");
  startTime = performance.now();
  const tick = (now) => {
    elapsedMs = now - startTime;
    timerDisplay.textContent = formatTime(elapsedMs);
    rafId = requestAnimationFrame(tick);
  };
  rafId = requestAnimationFrame(tick);
}

function stopTimer() {
  cancelAnimationFrame(rafId);
  elapsedMs = performance.now() - startTime;
  const baseMs = Math.round(elapsedMs);
  const isPlus2 = inspectionPenalty === "plus2";
  timerDisplay.textContent = formatTime(baseMs + (isPlus2 ? 2000 : 0)) + (isPlus2 ? "+" : "");
  timerState = "idle";
  clearAllTimerClasses();
  setBadge(isPlus2 ? "已完成（含 +2 罰時）" : "");
  const list = getCurrentSolves();
  list.push({
    id: crypto.randomUUID ? crypto.randomUUID() : String(Date.now() + Math.random()),
    baseMs, plus2: isPlus2, dnf: false,
    scramble: currentScramble, date: new Date().toISOString()
  });
  inspectionPenalty = "none";
  saveSolves();
  renderStatsAndList();
  refreshScramble();
}

// ============================================================
// 新增：外部輸入（GAN / Stackmat / 語音）共用記錄入口
// ============================================================
function recordExternalSolve(baseMs, sourceLabel = "") {
  if (baseMs == null || Number.isNaN(baseMs) || baseMs < 0) return;
  const list = getCurrentSolves();
  list.push({
    id: crypto.randomUUID ? crypto.randomUUID() : String(Date.now() + Math.random()),
    baseMs: Math.round(baseMs),
    plus2: false,
    dnf: false,
    scramble: currentScramble,
    date: new Date().toISOString()
  });
  saveSolves();
  renderStatsAndList();
  refreshScramble();

  // 更新大數字顯示
  clearAllTimerClasses();
  timerDisplay.textContent = formatTime(baseMs);
  setBadge(
    (sourceLabel ? `[${sourceLabel}] ` : "") + `已記錄：${formatTime(baseMs)}`
  );
}

function togglePlus2(id) {
  const list = getCurrentSolves();
  const target = list.find((s) => s.id === id);
  if (!target || target.dnf) return;
  target.plus2 = !target.plus2;
  saveSolves();
  renderStatsAndList();
  if (selectedSolveId === id) updateModalText(target);
}
function toggleDnf(id) {
  const list = getCurrentSolves();
  const target = list.find((s) => s.id === id);
  if (!target) return;
  target.dnf = !target.dnf;
  if (target.dnf) target.plus2 = false;
  saveSolves();
  renderStatsAndList();
  if (selectedSolveId === id) updateModalText(target);
}
function deleteSolve(id) {
  solvesByEvent[currentEvent] = getCurrentSolves().filter((s) => s.id !== id);
  saveSolves();
  renderStatsAndList();
  if (selectedSolveId === id) closeModal();
}
function updateModalText(solve) {
  modalTime.textContent = formatSolveLabel(solve);
}
function openModal(id, idx) {
  const solve = getCurrentSolves().find((s) => s.id === id);
  if (!solve) return;
  selectedSolveId = id;
  modalTitle.textContent = `成績詳情 #${idx}`;
  updateModalText(solve);
  modalEvent.textContent = eventSelect.options[eventSelect.selectedIndex].text;
  modalScramble.textContent = solve.scramble;
  modalBackdrop.classList.add("open");
}
function closeModal() {
  selectedSolveId = null;
  modalBackdrop.classList.remove("open");
}

// ============================================================
// 新增：輸入模式切換（GAN / Stackmat / 語音）
// ============================================================
async function disconnectAllExternalInputs() {
  // GAN
  try {
    if (ganConnection) {
      if (ganConnection.disconnect) ganConnection.disconnect();
      else if (ganConnection.device && ganConnection.device.gatt && ganConnection.device.gatt.connected) {
        ganConnection.device.gatt.disconnect();
      }
    }
  } catch (e) { console.warn("GAN 斷線錯誤:", e); }
  ganConnection = null;

  // Stackmat
  try {
    if (stackmatProcessor) stackmatProcessor.disconnect();
    if (stackmatSource) stackmatSource.disconnect();
    if (stackmatStream) stackmatStream.getTracks().forEach((t) => t.stop());
    if (stackmatAudioCtx) stackmatAudioCtx.close();
  } catch (e) { console.warn("Stackmat 清理錯誤:", e); }
  stackmatProcessor = null;
  stackmatSource = null;
  stackmatStream = null;
  stackmatAudioCtx = null;

  // 語音
  try {
    if (voiceRecognition) {
      voiceRecognition.onend = null;
      voiceRecognition.stop();
    }
  } catch (e) { console.warn("語音停止錯誤:", e); }
  voiceRecognition = null;
  voiceListening = false;
  voiceHud.classList.remove("open");
}

// --- GAN 藍牙計時器 ---
async function ensureGanModule() {
  if (ganModuleLoaded) return ganConnectFn;
  try {
    const mod = await import("https://cdn.jsdelivr.net/npm/gan-web-bluetooth@3.0.2/+esm");
    ganConnectFn = mod.connectGanTimer;
    ganModuleLoaded = true;
    return ganConnectFn;
  } catch (err) {
    console.error("gan-web-bluetooth 載入失敗:", err);
    return null;
  }
}

async function connectGanTimer() {
  if (!navigator.bluetooth) {
    alert("此瀏覽器不支援 Web Bluetooth。\n\n請使用 Chrome / Edge（Android 手機或桌面）。\niOS 需透過 Bluefy 等支援 Web Bluetooth 的瀏覽器。");
    return;
  }
  setBadge("正在載入 GAN 藍牙模組…");
  const connectFn = await ensureGanModule();
  if (!connectFn) {
    alert("GAN 藍牙模組載入失敗，請檢查網路連線。");
    setBadge("GAN 藍牙模組載入失敗", "penalty");
    return;
  }
  try {
    setBadge("請在彈出的視窗中選擇 GAN Smart Timer…");
    ganConnection = await connectFn(
      (deviceName) => {
        setBadge(`GAN 計時器已連線（${deviceName}），等待計時器狀態…`);
      },
      () => {
        setBadge("GAN 計時器已斷線", "penalty");
        ganConnection = null;
      }
    );
    if (ganConnection && ganConnection.events$) {
      ganConnection.events$.subscribe((evt) => {
        if (!evt) return;
        // gan-web-bluetooth 的計時器事件格式
        if (evt.type === "TIMER_STATE" || evt.type === "TIMER") {
          if (evt.state === "STOPPED" && evt.record && evt.record.timeMs != null) {
            recordExternalSolve(evt.record.timeMs, "GAN");
          }
        }
      });
    }
    setBadge("GAN 計時器已連線", "warn8");
  } catch (err) {
    console.error("GAN 連線失敗:", err);
    alert("GAN 連線失敗：" + (err.message || err));
    setBadge("GAN 連線失敗", "penalty");
    ganConnection = null;
  }
}

// --- Stackmat 麥克風（簡化音訊活動偵測）---
// ⚠️ 說明：這是實驗性實作。真正的 Stackmat 使用 1200 baud FSK 調變，
// 需要專門的解碼套件（例如 stackmat-v2、stackmat-signal-processor）。
// 此處僅以「麥克風音量」作為觸發：偵測到持續高音量 → 視為計時中，
// 音量驟降超過閾值且持續 → 視為計時停止，並記錄這段時間。
// 精準度低、雜訊環境下容易誤判，請謹慎使用。
async function connectStackmat() {
  if (!navigator.mediaDevices || !navigator.mediaDevices.getUserMedia) {
    alert("此瀏覽器不支援麥克風擷取。");
    return;
  }
  try {
    stackmatStream = await navigator.mediaDevices.getUserMedia({
      audio: {
        echoCancellation: false,
        noiseSuppression: false,
        autoGainControl: false
      }
    });
    stackmatAudioCtx = new (window.AudioContext || window.webkitAudioContext)();
    stackmatSource = stackmatAudioCtx.createMediaStreamSource(stackmatStream);
    stackmatProcessor = stackmatAudioCtx.createScriptProcessor(4096, 1, 1);

    let rmsThreshold = 0.02;
    let active = false;
    let activeStart = 0;
    let silenceFrames = 0;
    let activeFrames = 0;

    stackmatProcessor.onaudioprocess = (e) => {
      const input = e.inputBuffer.getChannelData(0);
      let sum = 0;
      for (let i = 0; i < input.length; i++) sum += input[i] * input[i];
      const rms = Math.sqrt(sum / input.length);

      if (rms > rmsThreshold) {
        // 有音量
        activeFrames++;
        silenceFrames = 0;
        if (!active && activeFrames >= 3) {
          // 連續 3 frame 有訊號 → 開始計時
          active = true;
          activeStart = performance.now();
          clearAllTimerClasses();
          timerDisplay.classList.add("running");
          timerDisplay.textContent = "0.00";
          setBadge("Stackmat：計時中…");
        }
      } else {
        // 靜音
        silenceFrames++;
        activeFrames = 0;
        if (active && silenceFrames >= 10) {
          // 連續 10 frame 靜音 → 停止
          active = false;
          const elapsed = performance.now() - activeStart;
          if (elapsed > 200) {
            recordExternalSolve(elapsed, "Stackmat");
          }
          clearAllTimerClasses();
        }
      }
    };

    stackmatSource.connect(stackmatProcessor);
    stackmatProcessor.connect(stackmatAudioCtx.destination);

    setBadge("Stackmat 模式：聆聽麥克風訊號（實驗性）");
  } catch (err) {
    console.error("Stackmat 麥克風開啟失敗:", err);
    alert("無法存取麥克風：" + (err.message || err));
    setBadge("Stackmat 麥克風開啟失敗", "penalty");
    await disconnectAllExternalInputs();
  }
}

// --- 語音輸入（Web Speech API）---
function startVoiceInput() {
  const SR = window.SpeechRecognition || window.webkitSpeechRecognition;
  if (!SR) {
    alert("此瀏覽器不支援語音辨識。\n\n請使用 Chrome / Edge（Android 或桌面）。");
    return;
  }
  try {
    voiceRecognition = new SR();
    voiceRecognition.lang = "zh-TW";
    voiceRecognition.continuous = true;
    voiceRecognition.interimResults = true;
    voiceRecognition.maxAlternatives = 3;

    voiceRecognition.onstart = () => {
      voiceListening = true;
      voiceHud.classList.add("open");
      voiceHudText.textContent = "語音輸入中…請說出時間";
      setBadge("語音輸入中：說出「12.34」或「十二秒三四」");
    };

    voiceRecognition.onresult = (event) => {
      let transcript = "";
      let isFinal = false;
      for (let i = event.resultIndex; i < event.results.length; i++) {
        transcript += event.results[i][0].transcript;
        if (event.results[i].isFinal) isFinal = true;
      }
      voiceHudText.textContent = "聽到：" + transcript;
      if (isFinal) {
        const ms = parseVoiceTime(transcript);
        if (ms != null) {
          recordExternalSolve(ms, "語音");
          voiceHudText.textContent = `已記錄：${formatTime(ms)}`;
        } else {
          voiceHudText.textContent = "無法解析：" + transcript;
        }
      }
    };

    voiceRecognition.onerror = (e) => {
      console.warn("語音辨識錯誤:", e.error);
      if (e.error === "not-allowed" || e.error === "service-not-allowed") {
        setBadge("麥克風權限被拒絕，請在瀏覽器設定中允許", "penalty");
        stopVoiceInput();
      } else if (e.error === "no-speech") {
        // 忽略，繼續聽
      } else {
        setBadge("語音辨識錯誤：" + e.error, "penalty");
      }
    };

    voiceRecognition.onend = () => {
      // continuous 模式若被系統停止，嘗試重啟
      if (voiceListening && voiceRecognition) {
        try { voiceRecognition.start(); } catch (e) {}
      } else {
        voiceHud.classList.remove("open");
      }
    };

    voiceRecognition.start();
  } catch (err) {
    console.error("語音啟動失敗:", err);
    alert("語音辨識啟動失敗：" + (err.message || err));
    stopVoiceInput();
  }
}

function stopVoiceInput() {
  voiceListening = false;
  if (voiceRecognition) {
    try {
      voiceRecognition.onend = null;
      voiceRecognition.stop();
    } catch (e) {}
    voiceRecognition = null;
  }
  voiceHud.classList.remove("open");
}

// 解析語音文字 → 毫秒
// 支援：「12.34」、「12 34」、「12秒34」、「十二秒三四」、「1分23秒45」等
function parseVoiceTime(text) {
  if (!text) return null;
  let s = String(text).trim();

  // 中文數字 → 阿拉伯數字
  const cnDigits = {
    "零": 0, "〇": 0, "一": 1, "二": 2, "兩": 2, "三": 3, "四": 4,
    "五": 5, "六": 6, "七": 7, "八": 8, "九": 9
  };
  // 簡單處理：把「十」換成 10，「十一」→ 11，「二十」→ 20 等
  s = s.replace(/[零〇一二兩三四五六七八九]/g, (ch) => String(cnDigits[ch] ?? ch));
  s = s.replace(/十/g, "10");

  // 移除常見字詞
  s = s.replace(/[點點秒分鐘分]/g, (ch) => {
    if (ch === "分" || ch === "鐘") return ":";
    return ch === "秒" ? " " : ".";
  });

  // 支援 mm:ss.cc 格式
  if (s.includes(":")) {
    const parts = s.split(":");
    if (parts.length >= 2) {
      const mins = parseInt(parts[0].replace(/\D/g, ""), 10) || 0;
      const rest = parts.slice(1).join(":");
      const nums = rest.replace(/[^\d]/g, "");
      const secsStr = nums.slice(0, 2).padEnd(2, "0");
      const secs = parseInt(secsStr, 10) || 0;
      const centiStr = nums.slice(2, 4).padEnd(2, "0");
      const centis = parseInt(centiStr, 10) || 0;
      return (mins * 60 + secs) * 1000 + centis * 10;
    }
  }

  // 支援「12.34」或「12 34」
  const numMatch = s.match(/(\d+)[^\d]*(\d+)/);
  if (numMatch) {
    const sec = parseInt(numMatch[1], 10);
    const centis = parseInt(numMatch[2].padEnd(2, "0").slice(0, 2), 10);
    return sec * 1000 + centis * 10;
  }

  // 只有一個數字：當作秒
  const single = s.match(/(\d+)/);
  if (single) {
    return parseInt(single[1], 10) * 1000;
  }

  return null;
}

// --- UI 切換 ---
inputModeSelect.addEventListener("change", async () => {
  const newMode = inputModeSelect.value;
  if (newMode === inputMode) return;

  // 先斷開舊模式
  await disconnectAllExternalInputs();
  inputMode = newMode;

  // 若為計時器模式，重置計時顯示
  if (newMode === "timer") {
    setBadge("計時器模式：Space / 觸控");
    scrambleTip.textContent = inspectionEnabled
      ? "WCA 觀察開啟：按住空白鍵後放開開始觀察（8s / 12s 提示）"
      : "WCA 觀察已關閉：按住空白鍵轉綠後放開直接計時";
    clearAllTimerClasses();
    timerDisplay.textContent = "0.00";
  } else if (newMode === "gan") {
    setBadge("GAN 模式：請連接計時器");
    scrambleTip.textContent = "GAN 藍牙模式：點擊下方按鈕連接計時器，計時器停止時自動記錄成績";
    connectGanTimer();
  } else if (newMode === "stackmat") {
    setBadge("Stackmat 模式：請接上麥克風");
    scrambleTip.textContent = "Stackmat 麥克風模式（實驗性）：需音訊線連接計時器到麥克風孔";
    connectStackmat();
  } else if (newMode === "voice") {
    setBadge("語音模式：請授權麥克風");
    scrambleTip.textContent = "語音模式：說出時間（例如「12.34」或「十二秒三四」）";
    startVoiceInput();
  }
});

// === 原有的事件監聽 ===
inspectionToggleBtn.addEventListener("click", () => {
  ensureAudioContext();
  inspectionEnabled = !inspectionEnabled;
  inspectionToggleBtn.textContent = inspectionEnabled ? "WCA 觀察：開" : "WCA 觀察：關";
  inspectionToggleBtn.classList.toggle("active-toggle", inspectionEnabled);
  scrambleTip.textContent = inspectionEnabled
    ? "WCA 觀察開啟：按住空白鍵後放開開始觀察（8s / 12s 提示）"
    : "WCA 觀察已關閉：按住空白鍵轉綠後放開直接計時";
  if (timerState === "inspecting" || timerState === "holding_solve" || timerState === "ready_solve") {
    cancelAnimationFrame(inspectionRafId);
    clearTimeout(holdTimer);
    timerState = "idle";
    clearAllTimerClasses();
    timerDisplay.textContent = "0.00";
    setBadge("");
  }
});

alertModeBtn.addEventListener("click", () => {
  ensureAudioContext();
  const nextIdx = (ALERT_MODES.indexOf(alertMode) + 1) % ALERT_MODES.length;
  alertMode = ALERT_MODES[nextIdx];
  alertModeBtn.textContent = ALERT_LABELS[alertMode];
  alertModeBtn.classList.toggle("active-toggle", alertMode !== "off");
  if (alertMode === "both" || alertMode === "sound") playBeep8s();
  if (alertMode === "both" || alertMode === "voice") speakPhrase("8 seconds");
});

window.addEventListener("keydown", (e) => {
  if (modalBackdrop.classList.contains("open")) {
    if (e.code === "Escape") closeModal();
    return;
  }
  if (timerState === "running") {
    e.preventDefault();
    stopTimer();
    justStopped = true;
    return;
  }
  if (e.code === "Space") {
    e.preventDefault();
    if (!e.repeat) beginHold();
  }
});

window.addEventListener("keyup", (e) => {
  if (e.code === "Space") {
    e.preventDefault();
    releaseHold();
  }
});

eventSelect.addEventListener("change", () => {
  currentEvent = eventSelect.value;
  refreshScramble();
  renderStatsAndList();
});

newScrambleBtn.addEventListener("click", refreshScramble);

clearBtn.addEventListener("click", () => {
  if (getCurrentSolves().length === 0) return;
  if (confirm(`確定要清空「${eventSelect.options[eventSelect.selectedIndex].text}」的所有成績嗎？`)) {
    solvesByEvent[currentEvent] = [];
    saveSolves();
    renderStatsAndList();
  }
});

exportBtn.addEventListener("click", () => {
  const list = getCurrentSolves();
  if (list.length === 0) {
    alert("目前沒有可匯出的成績。");
    return;
  }
  const lines = list.map(
    (s, i) => `#${i + 1}: ${formatSolveLabel(s)} | ${s.scramble.replace(/\n/g, " ")}`
  );
  const blob = new Blob([lines.join("\n")], { type: "text/plain;charset=utf-8" });
  const url = URL.createObjectURL(blob);
  const a = document.createElement("a");
  a.href = url;
  a.download = `hlytimer_${currentEvent}_solves.txt`;
  a.click();
  URL.revokeObjectURL(url);
});

modalPenaltyBtn.addEventListener("click", () => { if (selectedSolveId) togglePlus2(selectedSolveId); });
modalDnfBtn.addEventListener("click", () => { if (selectedSolveId) toggleDnf(selectedSolveId); });
modalDeleteBtn.addEventListener("click", () => { if (selectedSolveId) deleteSolve(selectedSolveId); });
modalCloseBtn.addEventListener("click", closeModal);
modalBackdrop.addEventListener("click", (e) => { if (e.target === modalBackdrop) closeModal(); });

// ============================================================
// 打字模式（HTML 可能沒有這些元素，必須做 null 保護）
// ============================================================
let isTypingMode = false;
const typingModeBtn = document.getElementById("typingModeBtn");
const typingModalBackdrop = document.getElementById("typingModalBackdrop");
const quickTypingInput = document.getElementById("quickTypingInput");
const typingPlus2 = document.getElementById("typingPlus2");
const typingDnf = document.getElementById("typingDnf");

if (typingModeBtn && typingModalBackdrop && quickTypingInput && typingPlus2 && typingDnf) {
  typingModeBtn.addEventListener("click", () => {
    isTypingMode = !isTypingMode;
    if (isTypingMode) {
      typingModeBtn.textContent = "輸入模式：鍵入";
      typingModeBtn.classList.add("active-toggle");
      scrambleTip.textContent = "鍵入模式：按下 Enter 或任意數字鍵即可直接輸入成績";
    } else {
      typingModeBtn.textContent = "輸入模式：計時器";
      typingModeBtn.classList.remove("active-toggle");
      scrambleTip.textContent = inspectionEnabled
        ? "WCA 觀察開啟：按住空白鍵後放開開始觀察（8s / 12s 提示）"
        : "WCA 觀察已關閉：按住空白鍵轉綠後放開直接計時";
    }
  });
  window.addEventListener("keydown", (e) => {
    if (!isTypingMode) return;
    if (typingModalBackdrop.classList.contains("open")) {
      if (e.key === "Enter") { e.preventDefault(); submitQuickTyping(); }
      return;
    }
    if (e.code === "Enter" || (e.key >= "0" && e.key <= "9")) {
      if (modalBackdrop.classList.contains("open")) return;
      e.preventDefault();
      openQuickTyping(e.key >= "0" && e.key <= "9" ? e.key : "");
    }
  });
  window.openQuickTyping = function (initialChar = "") {
    quickTypingInput.value = initialChar;
    typingPlus2.checked = false;
    typingDnf.checked = false;
    typingModalBackdrop.classList.add("open");
    setTimeout(() => quickTypingInput.focus(), 50);
  };
  window.closeQuickTyping = function () {
    typingModalBackdrop.classList.remove("open");
  };
  typingModalBackdrop.addEventListener("click", (e) => {
    if (e.target === typingModalBackdrop) closeQuickTyping();
  });
  function parseCsTimerTyping(str) {
    str = str.replace(/\D/g, "");
    if (!str) return NaN;
    const num = parseInt(str, 10);
    if (str.length <= 4) return num * 10;
    const centis = num % 100;
    const totalSecs = Math.floor(num / 100);
    const secs = totalSecs % 60;
    const mins = Math.floor(totalSecs / 60);
    return (mins * 60 + secs) * 1000 + centis * 10;
  }
  function parseTimeToMs(str) {
    const parts = str.trim().split(":");
    if (parts.length === 1) return parseFloat(parts[0]) * 1000;
    const mins = parseInt(parts[0], 10) || 0;
    const secs = parseFloat(parts[1]) || 0;
    return (mins * 60 + secs) * 1000;
  }
  function submitQuickTyping() {
    const isDnf = typingDnf.checked;
    const isPlus2 = typingPlus2.checked;
    let baseMs = 0;
    if (!isDnf) {
      const rawVal = quickTypingInput.value.trim();
      baseMs = rawVal.includes(":") ? parseTimeToMs(rawVal) : parseCsTimerTyping(rawVal);
      if (isNaN(baseMs) || baseMs < 0) { alert("請輸入有效的時間格式！"); return; }
    }
    const list = getCurrentSolves();
    list.push({
      id: crypto.randomUUID ? crypto.randomUUID() : String(Date.now() + Math.random()),
      baseMs, plus2: isPlus2 && !isDnf, dnf: isDnf,
      scramble: currentScramble, date: new Date().toISOString()
    });
    saveSolves();
    renderStatsAndList();
    refreshScramble();
    closeQuickTyping();
  }
  quickTypingInput.addEventListener("keydown", (e) => {
    if (e.key === "Enter") submitQuickTyping();
    else if (e.key === "Escape") closeQuickTyping();
  });
}

// ============================================================
// 觸控支援（行動裝置）— Pointer Events
// ============================================================
const touchZone = document.getElementById("timerArea");
let touchPointerId = null;
function isBlockedTouchTarget(target) {
  if (!target || !target.closest) return false;
  return !!target.closest(
    "button, a, select, input, textarea, label, .cube-net-card, .scramble-box, .hint, .voice-hud"
  );
}
function cancelTouchHold() {
  clearTimeout(holdTimer);
  if (timerState === "holding_start" || timerState === "holding_solve" || timerState === "ready_solve") {
    timerState = "idle";
    clearAllTimerClasses();
    timerDisplay.textContent = "0.00";
    setBadge("");
  }
}
if (touchZone) {
  touchZone.addEventListener("pointerdown", (e) => {
    if (e.pointerType !== "touch") return;
    if (inputMode !== "timer") return;
    if (modalBackdrop.classList.contains("open")) return;
    if (isBlockedTouchTarget(e.target)) return;
    if (touchPointerId !== null) return;
    touchPointerId = e.pointerId;
    beginHold();
  }, { passive: true });
  touchZone.addEventListener("pointerup", (e) => {
    if (e.pointerType !== "touch") return;
    if (e.pointerId !== touchPointerId) return;
    touchPointerId = null;
    releaseHold();
  }, { passive: true });
  touchZone.addEventListener("pointercancel", (e) => {
    if (e.pointerType !== "touch") return;
    if (e.pointerId !== touchPointerId) return;
    touchPointerId = null;
    if (timerState === "running") return;
    cancelTouchHold();
  }, { passive: true });
}

// === 初始化 ===
refreshScramble();
renderStatsAndList();
