// Adapted from cs0x7f/min2phase.js, upstream revision 0ba83a6177d816f72af1a45c9015349da597456a.
// https://github.com/cs0x7f/min2phase.js
// This entry adds the phase-one suffix index and a deterministic search budget.
/*
Copyright (c) 2023 Chen Shuang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
*/

var USE_TWST_FLIP_PRUN = true;
var PARTIAL_INIT_LEVEL = 0;

const MIN_FORWARD_DEPTH = 7;
var MAX_PRE_MOVES = 20;
var TRY_INVERSE = true;
var TRY_THREE_AXES = true;

var USE_CONJ_PRUN = USE_TWST_FLIP_PRUN;

var MAX_DEPTH2 = 13;

function Search() {
	this.work = 0;

	this.move = [];
	this.moveSol = [];

	this.nodeUD = [];

	this.valid1 = 0;
	this.allowShorter = false;
	this.cc = new CubieCube();
	this.urfCubieCube = [];

	this.phase1Cubie = [];

	this.preMoveCubes = [];
	this.preMoves = [];
	this.preMoveLen = 0;
	this.maxPreMoves = 0;

	for (var i = 0; i < 21; i++) {
		this.nodeUD[i] = new CoordCube();
		this.phase1Cubie[i] = new CubieCube();
	}
	for (var i = 0; i < 6; i++) {
		this.urfCubieCube[i] = new CubieCube();
	}
	for (var i = 0; i < MAX_PRE_MOVES; i++) {
		this.preMoveCubes[i + 1] = new CubieCube();
	}
}

var Ux1 = 0;
var Ux2 = 1;
var Ux3 = 2;
var Rx1 = 3;
var Rx2 = 4;
var Rx3 = 5;
var Fx1 = 6;
var Fx2 = 7;
var Fx3 = 8;
var Dx1 = 9;
var Dx2 = 10;
var Dx3 = 11;
var Lx1 = 12;
var Lx2 = 13;
var Lx3 = 14;
var Bx1 = 15;
var Bx2 = 16;
var Bx3 = 17;

var N_MOVES = 18;
var N_MOVES2 = 10;
var N_FLIP = 2048;
var N_FLIP_SYM = 336;
var N_TWST = 2187;
var N_TWST_SYM = 324;
var N_PERM = 40320;
var N_PERM_SYM = 2768;
var N_MPERM = 24;
var N_SLICE = 495;
var N_COMB = 140;

var SYM_E2C_MAGIC = 0x00DDDD00;
var Cnk = [];
var fact = [1];
var move2str = [
	"U ", "U2", "U'", "R ", "R2", "R'", "F ", "F2", "F'",
	"D ", "D2", "D'", "L ", "L2", "L'", "B ", "B2", "B'"
];
var ud2std = [Ux1, Ux2, Ux3, Rx2, Fx2, Dx1, Dx2, Dx3, Lx2, Bx2, Rx1, Rx3, Fx1, Fx3, Lx1, Lx3, Bx1, Bx3];
var std2ud = [];
var ckmv2bit = [];
var urfMove = [
	[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17],
	[6, 7, 8, 0, 1, 2, 3, 4, 5, 15, 16, 17, 9, 10, 11, 12, 13, 14],
	[3, 4, 5, 6, 7, 8, 0, 1, 2, 12, 13, 14, 15, 16, 17, 9, 10, 11],
	[2, 1, 0, 5, 4, 3, 8, 7, 6, 11, 10, 9, 14, 13, 12, 17, 16, 15],
	[8, 7, 6, 2, 1, 0, 5, 4, 3, 17, 16, 15, 11, 10, 9, 14, 13, 12],
	[5, 4, 3, 8, 7, 6, 2, 1, 0, 14, 13, 12, 17, 16, 15, 11, 10, 9]
];

{ // init util
	for (var i = 0; i < 18; i++) {
		std2ud[ud2std[i]] = i;
	}
	for (var i = 0; i < 10; i++) {
		var ix = ~~(ud2std[i] / 3);
		ckmv2bit[i] = 0;
		for (var j = 0; j < 10; j++) {
			var jx = ~~(ud2std[j] / 3);
			ckmv2bit[i] |= ((ix == jx) || ((ix % 3 == jx % 3) && (ix >= jx)) ? 1 : 0) << j;
		}
	}
	ckmv2bit[10] = 0;
	for (var i = 0; i < 13; i++) {
		Cnk[i] = [];
		fact[i + 1] = fact[i] * (i + 1);
		Cnk[i][0] = Cnk[i][i] = 1;
		for (var j = 1; j < 13; j++) {
			Cnk[i][j] = j <= i ? Cnk[i - 1][j - 1] + Cnk[i - 1][j] : 0;
		}
	}
}

function setPruning(table, index, value) {
	table[index >> 3] ^= value << (index << 2); // index << 2 <=> (index & 7) << 2
}

function getPruning(table, index) {
	return table[index >> 3] >> (index << 2) & 0xf; // index << 2 <=> (index & 7) << 2
}

function distance(table, index) {
	return table[index];
}

function hasZero(val) {
	return ((val - 0x11111111) & ~val & 0x88888888) != 0;
}

function ESym2CSym(idx) {
	return idx ^ (SYM_E2C_MAGIC >> ((idx & 0xf) << 1) & 3);
}

function getPermSymInv(idx, sym, isCorner) {
	var idxi = PermInvEdgeSym[idx];
	if (isCorner) {
		idxi = ESym2CSym(idxi);
	}
	return idxi & 0xfff0 | SymMult[idxi & 0xf][sym];
}

function CubieCube() {
	this.ca = [0, 1, 2, 3, 4, 5, 6, 7];
	this.ea = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
}

function setNPerm(arr, idx, n) {
	n--;
	var val = 0x76543210;
	for (var i = 0; i < n; ++i) {
		var p = fact[n - i];
		var v = ~~(idx / p);
		idx %= p;
		v <<= 2;
		arr[i] = arr[i] & 0xf0 | val >> v & 0xf;
		var m = (1 << v) - 1;
		val = (val & m) + (val >> 4 & ~m);
	}
	arr[n] = arr[n] & 0xf0 | val & 0xf;
}

function getNPerm(arr, n) {
	var idx = 0,
		val = 0x76543210;
	for (var i = 0; i < n - 1; ++i) {
		var v = (arr[i] & 0xf) << 2;
		idx = (n - i) * idx + (val >> v & 0xf);
		val -= 0x11111110 << v;
	}
	return idx;
}

function setNPermFull(arr, idx, n) {
	arr[n - 1] = arr[n - 1] & 0xf0;
	for (var i = n - 2; i >= 0; --i) {
		arr[i] = arr[i] & 0xf0 | idx % (n - i);
		idx = ~~(idx / (n - i));
		for (var j = i + 1; j < n; ++j) {
			if ((arr[j] & 0xf) >= (arr[i] & 0xf)) {
				arr[j] += 1;
			}
		}
	}
}

function getNPermFull(arr, n) {
	var idx = 0;
	for (var i = 0; i < n; ++i) {
		idx *= n - i;
		for (var j = i + 1; j < n; ++j) {
			if ((arr[j] & 0xf) < (arr[i] & 0xf)) {
				++idx;
			}
		}
	}
	return idx;
}

function getComb(arr, mask) {
	var end = arr.length - 1;
	var idxC = 0,
		r = 4;
	for (var i = end; i >= 0; i--) {
		var perm = arr[i] & 0xf;
		if ((perm & 0xc) == mask) {
			idxC += Cnk[i][r--];
		}
	}
	return idxC;
}

function setComb(arr, idxC, mask) {
	var end = arr.length - 1;
	var r = 4,
		fill = end;
	for (var i = end; i >= 0; i--) {
		if (idxC >= Cnk[i][r]) {
			idxC -= Cnk[i][r--];
			arr[i] = arr[i] & 0xf0 | r | mask;
		} else {
			if ((fill & 0xc) == mask) {
				fill -= 4;
			}
			arr[i] = arr[i] & 0xf0 | fill--;
		}
	}
}

function getNParity(idx, n) {
	var p = 0;
	for (var i = n - 2; i >= 0; i--) {
		p ^= idx % (n - i);
		idx = ~~(idx / (n - i));
	}
	return p & 1;
}
CubieCube.EdgeMult = function(a, b, prod) {
	for (var ed = 0; ed < 12; ed++) {
		prod.ea[ed] = a.ea[b.ea[ed] & 0xf] ^ (b.ea[ed] & 0x10);
	}
}
CubieCube.CornMult = function(a, b, prod) {
	for (var corn = 0; corn < 8; corn++) {
		var ori = ((a.ca[b.ca[corn] & 0xf] >> 4) + (b.ca[corn] >> 4)) % 3;
		prod.ca[corn] = a.ca[b.ca[corn] & 0xf] & 0xf | ori << 4;
	}
}
CubieCube.CornMultFull = function(a, b, prod) {
	for (var corn = 0; corn < 8; corn++) {
		var oriA = a.ca[b.ca[corn] & 0xf] >> 4;
		var oriB = b.ca[corn] >> 4;
		var ori = oriA + ((oriA < 3) ? oriB : 6 - oriB);
		ori = ori % 3 + ((oriA < 3) == (oriB < 3) ? 0 : 3);
		prod.ca[corn] = a.ca[b.ca[corn] & 0xf] & 0xf | ori << 4;
	}
}
CubieCube.CornConjugate = function(a, idx, b) {
	var sinv = SymCube[SymMultInv[0][idx]];
	var s = SymCube[idx];
	for (var corn = 0; corn < 8; corn++) {
		var oriA = sinv.ca[a.ca[s.ca[corn] & 0xf] & 0xf] >> 4;
		var oriB = a.ca[s.ca[corn] & 0xf] >> 4;
		var ori = (oriA < 3) ? oriB : (3 - oriB) % 3;
		b.ca[corn] = sinv.ca[a.ca[s.ca[corn] & 0xf] & 0xf] & 0xf | ori << 4;
	}
}
CubieCube.EdgeConjugate = function(a, idx, b) {
	var sinv = SymCube[SymMultInv[0][idx]];
	var s = SymCube[idx];
	for (var ed = 0; ed < 12; ed++) {
		b.ea[ed] = sinv.ea[a.ea[s.ea[ed] & 0xf] & 0xf] ^ (a.ea[s.ea[ed] & 0xf] & 0x10) ^ (s.ea[ed] & 0x10);
	}
}
CubieCube.prototype.init = function(ca, ea) {
	this.ca = ca.slice();
	this.ea = ea.slice();
	return this;
}
CubieCube.prototype.initCoord = function(cperm, twst, eperm, flip) {
	setNPerm(this.ca, cperm, 8);
	this.setTwst(twst);
	setNPermFull(this.ea, eperm, 12);
	this.setFlip(flip);
	return this;
}
CubieCube.prototype.isEqual = function(c) {
	for (var i = 0; i < 8; i++) {
		if (this.ca[i] != c.ca[i]) {
			return false;
		}
	}
	for (var i = 0; i < 12; i++) {
		if (this.ea[i] != c.ea[i]) {
			return false;
		}
	}
	return true;
}
CubieCube.prototype.setFlip = function(idx) {
	var parity = 0;
	for (var i = 10; i >= 0; i--, idx >>= 1) {
		this.ea[i] = this.ea[i] & 0xf | (idx & 1) << 4;
		parity ^= this.ea[i];
	}
	this.ea[11] = this.ea[11] & 0xf | parity & 0x10;
}
CubieCube.prototype.getFlip = function() {
	var idx = 0;
	for (var i = 0; i < 11; i++) {
		idx = idx << 1 | this.ea[i] >> 4 & 1;
	}
	return idx;
}
CubieCube.prototype.getFlipSym = function() {
	return FlipR2S[this.getFlip()];
}
CubieCube.prototype.setTwst = function(idx) {
	var twst = 15;
	for (var i = 6; i >= 0; i--, idx = ~~(idx / 3)) {
		this.ca[i] = this.ca[i] & 0xf | idx % 3 << 4;
		twst -= this.ca[i] >> 4;
	}
	this.ca[7] = this.ca[7] & 0xf | (twst % 3) << 4;
}
CubieCube.prototype.getTwst = function() {
	var idx = 0;
	for (var i = 0; i < 7; i++) {
		idx += (idx << 1) + (this.ca[i] >> 4);
	}
	return idx;
}
CubieCube.prototype.getTwstSym = function() {
	return TwstR2S[this.getTwst()];
}
CubieCube.prototype.setCPerm = function(idx) {
	setNPerm(this.ca, idx, 8);
}
CubieCube.prototype.getCPerm = function() {
	return getNPerm(this.ca, 8);
}
CubieCube.prototype.getCPermSym = function() {
	return ESym2CSym(EPermR2S[getNPerm(this.ca, 8)]);
}
CubieCube.prototype.setEPerm = function(idx) {
	setNPerm(this.ea, idx, 8);
}
CubieCube.prototype.getEPerm = function() {
	return getNPerm(this.ea, 8);
}
CubieCube.prototype.getEPermSym = function() {
	return EPermR2S[getNPerm(this.ea, 8)];
}
CubieCube.prototype.getSlice = function() {
	return 494 - getComb(this.ea, 8);
}
CubieCube.prototype.setSlice = function(idx) {
	setComb(this.ea, 494 - idx, 8);
}
CubieCube.prototype.getMPerm = function() {
	const a = this.ea[8] & 15, b = this.ea[9] & 15;
        const c = this.ea[10] & 15, d = this.ea[11] & 15;
        // Only the last four Lehmer digits contribute modulo 4!.
	return 6 * ((a > b) + (a > c) + (a > d)) + 2 * ((b > c) + (b > d)) + (c > d);
}
CubieCube.prototype.setMPerm = function(idx) {
	setNPermFull(this.ea, idx, 12);
}
CubieCube.prototype.getCComb = function() {
	return getComb(this.ca, 0);
}
CubieCube.prototype.setCComb = function(idx) {
	setComb(this.ca, idx, 0);
}
CubieCube.prototype.URFConjugate = function() {
	var temps = new CubieCube();
	CubieCube.CornMult(CubieCube.urf2, this, temps);
	CubieCube.CornMult(temps, CubieCube.urf1, this);
	CubieCube.EdgeMult(CubieCube.urf2, this, temps);
	CubieCube.EdgeMult(temps, CubieCube.urf1, this);
}
var cornerFacelet = [
	[8, 9, 20],
	[6, 18, 38],
	[0, 36, 47],
	[2, 45, 11],
	[29, 26, 15],
	[27, 44, 24],
	[33, 53, 42],
	[35, 17, 51]
];
var edgeFacelet = [
	[5, 10],
	[7, 19],
	[3, 37],
	[1, 46],
	[32, 16],
	[28, 25],
	[30, 43],
	[34, 52],
	[23, 12],
	[21, 41],
	[50, 39],
	[48, 14]
];
CubieCube.prototype.toFaceCube = function(cFacelet, eFacelet) {
	cFacelet = cFacelet || cornerFacelet;
	eFacelet = eFacelet || edgeFacelet;
	var ts = "URFDLB";
	var f = [];
	for (var i = 0; i < 54; i++) {
		f[i] = ts[~~(i / 9)];
	}
	for (var c = 0; c < 8; c++) {
		var j = this.ca[c] & 0xf; // cornercubie with index j is at
		var ori = this.ca[c] >> 4; // Orientation of this cubie
		for (var n = 0; n < 3; n++)
			f[cFacelet[c][(n + ori) % 3]] = ts[~~(cFacelet[j][n] / 9)];
	}
	for (var e = 0; e < 12; e++) {
		var j = this.ea[e] & 0xf; // edgecubie with index j is at edgeposition
		var ori = this.ea[e] >> 4; // Orientation of this cubie
		for (var n = 0; n < 2; n++)
			f[eFacelet[e][(n + ori) % 2]] = ts[~~(eFacelet[j][n] / 9)];
	}
	return f.join("");
}
CubieCube.prototype.invFrom = function(cc) {
	for (var edge = 0; edge < 12; edge++) {
		this.ea[cc.ea[edge] & 0xf] = edge & 0xf | cc.ea[edge] & 0x10;
	}
	for (var corn = 0; corn < 8; corn++) {
		this.ca[cc.ca[corn] & 0xf] = corn | 0x40 >> (cc.ca[corn] >> 4) & 0x30;
	}
	return this;
}
CubieCube.prototype.fromFacelet = function(facelet, cFacelet, eFacelet) {
	cFacelet = cFacelet || cornerFacelet;
	eFacelet = eFacelet || edgeFacelet;
	var count = 0;
	var f = [];
	var centers = facelet[4] + facelet[13] + facelet[22] + facelet[31] + facelet[40] + facelet[49];
	for (var i = 0; i < 54; ++i) {
		f[i] = centers.indexOf(facelet[i]);
		if (f[i] == -1) {
			return -1;
		}
		count += 1 << (f[i] << 2);
	}
	if (count != 0x999999) {
		return -1;
	}
	var col1, col2, i, j, ori;
	for (i = 0; i < 8; ++i) {
		for (ori = 0; ori < 3; ++ori)
			if (f[cFacelet[i][ori]] == 0 || f[cFacelet[i][ori]] == 3)
				break;
		col1 = f[cFacelet[i][(ori + 1) % 3]];
		col2 = f[cFacelet[i][(ori + 2) % 3]];
		for (j = 0; j < 8; ++j) {
			if (col1 == ~~(cFacelet[j][1] / 9) && col2 == ~~(cFacelet[j][2] / 9)) {
				this.ca[i] = j | ori % 3 << 4;
				break;
			}
		}
	}
	for (i = 0; i < 12; ++i) {
		for (j = 0; j < 12; ++j) {
			if (f[eFacelet[i][0]] == ~~(eFacelet[j][0] / 9) && f[eFacelet[i][1]] == ~~(eFacelet[j][1] / 9)) {
				this.ea[i] = j;
				break;
			}
			if (f[eFacelet[i][0]] == ~~(eFacelet[j][1] / 9) && f[eFacelet[i][1]] == ~~(eFacelet[j][0] / 9)) {
				this.ea[i] = j | 0x10;
				break;
			}
		}
	}
}

function CoordCube() {
	this.twst = 0;
	this.flip = 0;
	this.slice = 0;
	this.prun = 0;
	this.twstc = 0;
	this.flipc = 0;
}
CoordCube.prototype.set = function(node) {
	this.twst = node.twst;
	this.flip = node.flip;
	this.slice = node.slice;
	this.prun = node.prun;
	if (USE_CONJ_PRUN) {
		this.twstc = node.twstc;
		this.flipc = node.flipc;
	}
}
CoordCube.prototype.calcPruning = function(isPhase1) {
	this.prun = Math.max(
		distance(SliceTwstPrun,
			(this.twst >> 3) * N_SLICE + SliceConj[this.slice << 3 | this.twst & 7]),
		distance(SliceFlipPrun,
			(this.flip >> 3) * N_SLICE + SliceConj[this.slice << 3 | this.flip & 7]),
		USE_CONJ_PRUN ? distance(TwstFlipPrun,
			(this.twstc >> 3) << 11 | FlipS2RF[this.flipc ^ (this.twstc & 7)]) : 0,
		USE_TWST_FLIP_PRUN ? distance(TwstFlipPrun,
			(this.twst >> 3) << 11 | FlipS2RF[this.flip ^ (this.twst & 7)]) : 0
	);
}
CoordCube.prototype.setWithPrun = function(cc, depth) {
	this.twst = cc.getTwstSym();
	this.flip = cc.getFlipSym();
	this.prun = USE_TWST_FLIP_PRUN ? distance(TwstFlipPrun,
		(this.twst >> 3) << 11 | FlipS2RF[this.flip ^ (this.twst & 7)]) : 0;
	if (this.prun > depth) {
		return false;
	}
	this.slice = cc.getSlice();
	this.prun = Math.max(this.prun,
		distance(SliceTwstPrun,
			(this.twst >> 3) * N_SLICE + SliceConj[this.slice << 3 | this.twst & 7]),
		distance(SliceFlipPrun,
			(this.flip >> 3) * N_SLICE + SliceConj[this.slice << 3 | this.flip & 7]));
	if (this.prun > depth) {
		return false;
	}
	if (USE_CONJ_PRUN) {
		var pc = new CubieCube();
		CubieCube.CornConjugate(cc, 1, pc);
		CubieCube.EdgeConjugate(cc, 1, pc);
		this.twstc = pc.getTwstSym();
		this.flipc = pc.getFlipSym();
		this.prun = Math.max(this.prun,
			distance(TwstFlipPrun,
				(this.twstc >> 3) << 11 | FlipS2RF[this.flipc ^ (this.twstc & 7)]));
	}
	return this.prun <= depth;
}
CoordCube.prototype.doMovePrun = function(cc, m, isPhase1) {
	this.slice = SliceMove[cc.slice * N_MOVES + m];
	this.flip = FlipMove[(cc.flip >> 3) * N_MOVES + Sym8Move[m << 3 | cc.flip & 7]] ^ (cc.flip & 7);
	this.twst = TwstMove[(cc.twst >> 3) * N_MOVES + Sym8Move[m << 3 | cc.twst & 7]] ^ (cc.twst & 7);
	this.prun = Math.max(
		distance(SliceTwstPrun,
			(this.twst >> 3) * N_SLICE + SliceConj[this.slice << 3 | this.twst & 7]),
		distance(SliceFlipPrun,
			(this.flip >> 3) * N_SLICE + SliceConj[this.slice << 3 | this.flip & 7]),
		USE_TWST_FLIP_PRUN ? distance(TwstFlipPrun,
			(this.twst >> 3) << 11 | FlipS2RF[this.flip ^ (this.twst & 7)]) : 0);
	return this.prun;
}
CoordCube.prototype.doMovePrunConj = function(cc, m) {
	m = SymMove[3][m];
	this.flipc = FlipMove[(cc.flipc >> 3) * N_MOVES + Sym8Move[m << 3 | cc.flipc & 7]] ^ (cc.flipc & 7);
	this.twstc = TwstMove[(cc.twstc >> 3) * N_MOVES + Sym8Move[m << 3 | cc.twstc & 7]] ^ (cc.twstc & 7);
	return distance(TwstFlipPrun,
		(this.twstc >> 3) << 11 | FlipS2RF[this.flipc ^ (this.twstc & 7)]);
}
Search.prototype.solution = function(facelets, maxDepth, workLimit) {
	if (!bucketStarts) {
		initPrunTables();
		initTails();
	}
	if (this.verify(facelets) !== 0) return null;
	this.sol = maxDepth + 1;
	this.work = 0;
	this.workLimit = workLimit;
	this.moveSol = null;
	this.initSearch();
	return this.search();
}

Search.prototype.initSearch = function() {
	this.conjMask = (TRY_INVERSE ? 0 : 0x38) | (TRY_THREE_AXES ? 0 : 0x36);
	this.maxPreMoves = this.conjMask > 7 ? 0 : MAX_PRE_MOVES;

	for (var i = 0; i < 6; i++) {
		this.urfCubieCube[i].init(this.cc.ca, this.cc.ea);
		this.cc.URFConjugate();
		if (i % 3 == 2) {
			var tmp = new CubieCube().invFrom(this.cc);
			this.cc.init(tmp.ca, tmp.ea);
		}
	}
}

Search.prototype.verify = function(facelets) {
	if (this.cc.fromFacelet(facelets) == -1) {
		return -1;
	}
	var sum = 0;
	var edgeMask = 0;
	for (var e = 0; e < 12; e++) {
		edgeMask |= 1 << (this.cc.ea[e] & 0xf);
		sum ^= this.cc.ea[e] >> 4;
	}
	if (edgeMask != 0xfff) {
		return -2; // missing edges
	}
	if (sum != 0) {
		return -3;
	}
	var cornMask = 0;
	sum = 0;
	for (var c = 0; c < 8; c++) {
		cornMask |= 1 << (this.cc.ca[c] & 0xf);
		sum += this.cc.ca[c] >> 4;
	}
	if (cornMask != 0xff) {
		return -4; // missing corners
	}
	if (sum % 3 != 0) {
		return -5; // twisted corner
	}
	if ((getNParity(getNPermFull(this.cc.ea, 12), 12) ^ getNParity(this.cc.getCPerm(), 8)) != 0) {
		return -6; // parity error
	}
	return 0; // cube ok
}

Search.prototype.phase1PreMoves = function(maxl, lm, cc) {
	if (++this.work > this.workLimit || (this.sol <= 16 && this.work >= 500000)) return 0;
	this.preMoveLen = this.maxPreMoves - maxl;
	if (this.preMoveLen == 0 || (0x36FB7 >> lm & 1) == 0) {
		this.depth1 = this.length1 - this.preMoveLen;
		this.valid1 = 0;
		this.phase1Cubie[0].init(cc.ca, cc.ea);
		this.allowShorter = this.depth1 == MIN_FORWARD_DEPTH && this.preMoveLen != 0;

		const t=cc.getTwst(), f=cc.getFlip(), sl=cc.getSlice();
        const key=suffixKey(edgeClass[sl*2048+f],t);
        if (this.dominoDistances[key]<=this.depth1) {
            if (this.depth1>=TAIL_DEPTH && this.sol-this.length1<=8 && !this.allowShorter) {
                const n=this.preMoveLen;
                const hit=this.finishInDomino(cc,this.depth1,this.sol-n,
                    n ? this.preMoves[n-1] : -1,this.workLimit-this.work);
                this.work+=hit.used;
                if(hit.path) {
                    this.moveSol=hit.path;
                    for(let i=n-1;i>=0;i--) {
                        const m=this.preMoves[i];
                        this.appendSolMove(i===n-1 && hit.flip ? m+2-2*(m%3) : m);
                    }
                    this.sol=this.moveSol.length;
                    this.moveSol=this.solutionToString();
                    if(this.sol<=15)return 0;
                }
                if(this.work>=this.workLimit)return 0;
            } else if(this.rawPhase1(t,f,sl,this.depth1,-6)===0)return 0;
        }
	}

	if (maxl == 0 || this.preMoveLen + MIN_FORWARD_DEPTH >= this.length1) {
		return 1;
	}

	var skipMoves = 0;
	if (maxl == 1 || this.preMoveLen + 1 + MIN_FORWARD_DEPTH >= this.length1) { //last pre move
		skipMoves |= 0x36FB7; // 11 0110 1111 1011 0111
	}

	lm = ~~(lm / 3) * 3;
	for (var m = 0; m < 18; m++) {
		if (m == lm || m == lm - 9 || m == lm + 9) {
			m += 2;
			continue;
		}
		if ((skipMoves & 1 << m) != 0) {
			continue;
		}
		CubieCube.CornMult(moveCube[m], cc, this.preMoveCubes[maxl]);
		CubieCube.EdgeMult(moveCube[m], cc, this.preMoveCubes[maxl]);
		this.preMoves[this.maxPreMoves - maxl] = m;
		var ret = this.phase1PreMoves(maxl - 1, m, this.preMoveCubes[maxl]);
		if (ret == 0) {
			return 0;
		}
	}
	return 1;
}

Search.prototype.search = function() {
	for (this.length1 = 0; this.length1 < this.sol; this.length1++) {
		for (this.urfIdx = 0; this.urfIdx < 6; this.urfIdx++) {
			if ((this.conjMask & 1 << this.urfIdx) != 0) {
				continue;
			}
			if (this.phase1PreMoves(this.maxPreMoves, -30, this.urfCubieCube[this.urfIdx], 0) == 0) {
				return this.moveSol;
			}
		}
	}
	return this.moveSol;
}

Search.prototype.initPhase2Pre = function() {

	for (var i = this.valid1; i < this.depth1; i++) {
		CubieCube.CornMult(this.phase1Cubie[i], moveCube[this.move[i]], this.phase1Cubie[i + 1]);
		CubieCube.EdgeMult(this.phase1Cubie[i], moveCube[this.move[i]], this.phase1Cubie[i + 1]);
	}
	this.valid1 = this.depth1;

	var ret = this.initPhase2(this.phase1Cubie[this.depth1]);
	if (ret == 0 || this.preMoveLen == 0 || ret == 2) {
		return ret;
	}

	var m = ~~(this.preMoves[this.preMoveLen - 1] / 3) * 3 + 1;
	CubieCube.CornMult(moveCube[m], this.phase1Cubie[this.depth1], this.phase1Cubie[this.depth1 + 1]);
	CubieCube.EdgeMult(moveCube[m], this.phase1Cubie[this.depth1], this.phase1Cubie[this.depth1 + 1]);

	this.preMoves[this.preMoveLen - 1] += 2 - this.preMoves[this.preMoveLen - 1] % 3 * 2;
	ret = this.initPhase2(this.phase1Cubie[this.depth1 + 1]);
	this.preMoves[this.preMoveLen - 1] += 2 - this.preMoves[this.preMoveLen - 1] % 3 * 2;
	return ret;
}
Search.prototype.initPhase2 = function(phase2Cubie) {
	var p2corn = phase2Cubie.getCPermSym();
	var p2csym = p2corn & 0xf;
	p2corn >>= 4;
	var p2edge = phase2Cubie.getEPermSym();
	var p2esym = p2edge & 0xf;
	p2edge >>= 4;
	var p2mid = phase2Cubie.getMPerm();
	var prun = Math.max(
		distance(EPermCCombPPrun,
			p2edge * N_COMB + CCombPConj[(Perm2CombP[p2corn] & 0xff) << 4 | SymMultInv[p2esym][p2csym]]),
		distance(MCPermPrun,
			p2corn * N_MPERM + MPermConj[p2mid << 4 | p2csym]));
	var maxDep2 = Math.min(MAX_DEPTH2, this.sol - this.depth1 - this.preMoveLen);
	if (prun >= maxDep2) {
		return prun > maxDep2 ? 2 : 1;
	}
	var depth2;
	for (depth2 = maxDep2 - 1; depth2 >= prun; depth2--) {
		var ret = this.phase2(p2edge, p2esym, p2corn, p2csym, p2mid, depth2, this.depth1, 10);
		if (ret < 0) {
			break;
		}
		depth2 -= ret;
		this.moveSol = [];
		for (var i = 0; i < this.depth1 + depth2; i++) {
			this.appendSolMove(this.move[i]);
		}
		for (var i = this.preMoveLen - 1; i >= 0; i--) {
			this.appendSolMove(this.preMoves[i]);
		}
		this.sol = this.moveSol.length;
		this.moveSol = this.solutionToString();
		if (this.sol <= 15) return 0;
	}
	return 1;
}
const TAIL_DEPTH = 7;
const HASH_BITS = 21;
const FULL_TAIL_CODE = 18 ** TAIL_DEPTH;

let bucketStarts, bucketKeys, suffixKeys, suffixPaths, suffixFrames;
let edgeClass, twistInFrame, rawTwist;

// Canonicalize slice position and edge flip together. A quarter rotation about
// U/D can change an edge's orientation depending on whether it is a slice edge.
let representatives = [0], stabilizers = [0];
let moveTwist, moveFlip;
function initEdgeClasses() {
    const cube = new CubieCube();
    const conjugate = new CubieCube();
    const flipInFrame = new Uint16Array(2048 * 16);
    const sliceInFrame = new Uint16Array(495 * 16);
    const flipOffset = new Uint16Array(495 * 16);
    twistInFrame = new Uint16Array(2187 * 16);

    for (let frame = 0; frame < 16; ++frame) {
        cube.setSlice(0);
        for (let flip = 0; flip < 2048; ++flip) {
            cube.setFlip(flip);
            CubieCube.EdgeConjugate(cube, frame, conjugate);
            flipInFrame[flip * 16 + frame] = conjugate.getFlip();
        }
        for (let slice = 0; slice < 495; ++slice) {
            cube.setSlice(slice);
            cube.setFlip(0);
            CubieCube.EdgeConjugate(cube, frame, conjugate);
            sliceInFrame[slice * 16 + frame] = conjugate.getSlice();
            flipOffset[slice * 16 + frame] = conjugate.getFlip();
        }
        for (let twist = 0; twist < 2187; ++twist) {
            cube.setTwst(twist);
            CubieCube.CornConjugate(cube, frame, conjugate);
            twistInFrame[twist * 16 + frame] = conjugate.getTwst();
        }
    }

    edgeClass = new Uint32Array(495 * 2048);
    let classNumber = 0;
    for (let index = 0; index < edgeClass.length; ++index) {
        if (edgeClass[index]) continue;
        ++classNumber;
        representatives.push(index);
        stabilizers.push(0);
        const slice = index >>> 11;
        const flip = index & 2047;
        for (let frame = 0; frame < 16; ++frame) {
            const offset = slice * 16 + frame;
            const rotatedFlip = flipInFrame[flip * 16 + frame] ^ flipOffset[offset];
            const rotatedIndex = sliceInFrame[offset] * 2048 + rotatedFlip;
            if (rotatedIndex === index) stabilizers[classNumber] |= 1 << frame;
            edgeClass[rotatedIndex] = classNumber * 16 + SymMultInv[0][frame];
        }
    }
}

function suffixBucket(key) {
    let slot = Math.imul(key ^ (key >>> 16), 0x9e3779b1) >>> (32 - HASH_BITS);
    while (bucketKeys[slot] && bucketKeys[slot] !== key) slot = (slot+1) & ((1<<HASH_BITS)-1);
    return slot;
}

function suffixKey(edge, twist) {
    return (edge >>> 4) * 2187 + twistInFrame[twist * 16 + (edge & 15)];
}

function unpackDistances(packed, maximum) {
    const distances = new Uint8Array(packed.length * 8);
    for (let i = 0; i < distances.length; ++i) {
        distances[i] = Math.min(maximum, getPruning(packed, i));
    }
    return distances;
}

function initTails() {
    TwstFlipPrun = unpackDistances(TwstFlipPrun, TwstFlipPrunMax);
    SliceTwstPrun = unpackDistances(SliceTwstPrun, SliceTwstPrunMax);
    SliceFlipPrun = unpackDistances(SliceFlipPrun, SliceFlipPrunMax);
    MCPermPrun = unpackDistances(MCPermPrun, MCPermPrunMax);
    EPermCCombPPrun = unpackDistances(EPermCCombPPrun, EPermCCombPPrunMax);

    const cube = new CubieCube();
    const result = new CubieCube();
    rawTwist = new Uint16Array(N_TWST_SYM * 8);
    for (let i = 0; i < N_TWST_SYM; ++i) {
        cube.setTwst(TwstS2R[i]);
        for (let frame = 0; frame < 8; ++frame) {
            CubieCube.CornConjugate(cube, frame * 2, result);
            rawTwist[i * 8 + frame] = result.getTwst();
        }
    }
    moveTwist = new Uint16Array(2187 * 18);
    moveFlip = new Uint16Array(2048 * 18);
    for (let twist = 0; twist < 2187; ++twist) {
        cube.setTwst(twist);
        for (let m = 0; m < 18; ++m) {
            CubieCube.CornMult(cube, moveCube[m], result);
            moveTwist[twist * 18 + m] = result.getTwst();
        }
    }
    for (let flip = 0; flip < 2048; ++flip) {
        cube.setFlip(flip);
        for (let m = 0; m < 18; ++m) {
            CubieCube.EdgeMult(cube, moveCube[m], result);
            moveFlip[flip * 18 + m] = result.getFlip();
        }
    }
    initEdgeClasses();
    bucketKeys = new Uint32Array(1 << HASH_BITS);
    bucketStarts = new Uint32Array((1 << HASH_BITS) + 1);

    // Walk backwards from the subgroup. Fix the final turn to R and use the
    // subgroup's symmetries to reuse its paths for other side quarter turns.
    // The leading base-18 digit 1 preserves both length and leading U turns.
    function extend(twist, flip, slice, lastFace, path, depth, fill) {
        if (depth > 0 && (twist | flip | slice) === 0) return;
        const edge = edgeClass[slice * 2048 + flip];
        const key = suffixKey(edge, twist);
        const bucket = suffixBucket(key);
        if (fill) {
            const index = --bucketStarts[bucket];
            suffixFrames[index] = edge & 15;
            suffixKeys[index] = key;
            suffixPaths[index] = path;
        } else {
            bucketKeys[bucket]=key;
            ++bucketStarts[bucket];
        }
        if (depth === TAIL_DEPTH) return;
        for (let m = 0; m < 18; ++m) {
            if (depth === 0 && m !== Rx1) continue;
            const face = (m / 3) | 0;
            if (face === lastFace || (depth !== 1 && face === lastFace + 3)) continue;
            const inverse = 3 * face + 2 - m % 3;
            extend(moveTwist[twist * 18 + inverse], moveFlip[flip * 18 + inverse],
                SliceMove[slice * 18 + inverse], face, path * 18 + m, depth + 1, fill);
        }
    }

    // Count first, then pack each bucket contiguously in reverse insertion order.
    extend(0, 0, 0, -6, 1, 0, false);
    let total = 0;
    for (let i = 0; i < bucketStarts.length; ++i) {
        total += bucketStarts[i];
        bucketStarts[i] = total;
    }
    suffixFrames = new Uint8Array(total);
    suffixKeys = new Uint32Array(total);
    suffixPaths = new Uint32Array(total);
    extend(0, 0, 0, -6, 1, 0, true);
}

Search.prototype.finishPhase1 = function(twist, flip, slice, lastAxis) {
    const edge = edgeClass[slice * 2048 + flip];
    const key = suffixKey(edge, twist);
    const bucket = suffixBucket(key);
    const fullDepth = this.depth1;
    const prefix = fullDepth - TAIL_DEPTH;
    const stop = bucketStarts[bucket + 1];
    for (let i = bucketStarts[bucket]; i < stop; ++i) {
        if (++this.work > this.workLimit) return 0;

        let code = suffixPaths[i];
        if (!this.allowShorter && code < FULL_TAIL_CODE) continue;

        // Move from the stored frame to the queried frame. The two frame
        // transformations need to be composed in this order for reflections.
        const inverseStored = SymMultInv[0][suffixFrames[i]];
        const moves = SymMove[SymMult[edge & 15][inverseStored]];
        const firstAxis = ((moves[code % 18] / 3) | 0) * 3;
        if (code !== 1 && firstAxis === lastAxis) continue;
        let end = prefix;
        while (code > 1) {
            this.move[end++] = moves[code % 18];
            code = (code / 18) | 0;
        }

        this.valid1 = Math.min(this.valid1, prefix);
        this.depth1 = end;
        const result = this.initPhase2Pre();
        this.depth1 = fullDepth;
        if (result === 0) return 0;
    }
    return 1;
}

// The same joint twist/flip/slice distance used by the WASM polisher can
// prune the initial search before it enumerates any seven-turn suffixes.
Search.prototype.rawPhase1 = function(twist,flip,slice,left,lastFace) {
    if (++this.work>this.workLimit) return 0;
    if (left===TAIL_DEPTH) return this.finishPhase1(twist,flip,slice,lastFace*3);
    if (left===0) return this.initPhase2Pre();
    const level=this.depth1-left;
    for (let face=0;face<6;face++) {
        if(face===lastFace || face===lastFace-3) continue;
        for(let power=0;power<3;power++) {
            const m=face*3+power;
            const t=moveTwist[twist*18+m], f=moveFlip[flip*18+m], sl=SliceMove[slice*18+m];
            const h=this.dominoDistances[suffixKey(edgeClass[sl*2048+f],t)];
            if(h>left)break;
            if(h===left)continue;
            this.move[level]=m;
            this.valid1=Math.min(this.valid1,level);
            if(this.rawPhase1(t,f,sl,left-1,face)===0)return 0;
        }
    }
    return 1;
}
Search.prototype.phase1 = function(node, maxl, lm) {
	if (++this.work > this.workLimit) return 0;
	if (maxl === TAIL_DEPTH) return this.finishPhase1(rawTwist[node.twst], FlipS2RF[node.flip], node.slice, lm);
	if (node.prun == 0 && maxl < 5) {
		if (this.allowShorter || maxl == 0) {
			this.depth1 -= maxl;
			var ret = this.initPhase2Pre();
			this.depth1 += maxl;
			return ret;
		} else {
			return 1;
		}
	}
	for (var axis = 0; axis < 18; axis += 3) {
		if (axis == lm || axis == lm - 9) {
			continue;
		}
		for (var power = 0; power < 3; power++) {
			var m = axis + power;

			var prun = this.nodeUD[maxl].doMovePrun(node, m, true);
			if (prun > maxl) {
				break;
			} else if (prun == maxl) {
				continue;
			}

			if (USE_CONJ_PRUN) {
				prun = this.nodeUD[maxl].doMovePrunConj(node, m);
				if (prun > maxl) {
					break;
				} else if (prun == maxl) {
					continue;
				}
			}
			this.move[this.depth1 - maxl] = m;
			this.valid1 = Math.min(this.valid1, this.depth1 - maxl);
			var ret = this.phase1(this.nodeUD[maxl], maxl - 1, axis);
			if (ret == 0) {
				return 0;
			} else if (ret == 2) {
				break;
			}
		}
	}
	return 1;
}
Search.prototype.appendSolMove = function(curMove) {
	if (this.moveSol.length == 0) {
		this.moveSol.push(curMove);
		return;
	}
	var axisCur = ~~(curMove / 3);
	var axisLast = ~~(this.moveSol[this.moveSol.length - 1] / 3);
	if (axisCur == axisLast) {
		var pow = (curMove % 3 + this.moveSol[this.moveSol.length - 1] % 3 + 1) % 4;
		if (pow == 3) {
			this.moveSol.pop();
		} else {
			this.moveSol[this.moveSol.length - 1] = axisCur * 3 + pow;
		}
		return;
	}
	if (this.moveSol.length > 1 &&
		axisCur % 3 == axisLast % 3 &&
		axisCur == ~~(this.moveSol[this.moveSol.length - 2] / 3)) {
		var pow = (curMove % 3 + this.moveSol[this.moveSol.length - 2] % 3 + 1) % 4;
		if (pow == 3) {
			this.moveSol[this.moveSol.length - 2] = this.moveSol[this.moveSol.length - 1];
			this.moveSol.pop();
		} else {
			this.moveSol[this.moveSol.length - 2] = axisCur * 3 + pow;
		}
		return;
	}
	this.moveSol.push(curMove);
}
Search.prototype.phase2 = function(edge, esym, corn, csym, mid, maxl, depth, lm) {
	if (++this.work > this.workLimit) return -1;
	if (edge == 0 && corn == 0 && mid == 0) {
		return maxl;
	}
	var moveMask = ckmv2bit[lm];
	for (var m = 0; m < 10; m++) {
		if ((moveMask >> m & 1) != 0) {
			m += 0x42 >> m & 3;
			continue;
		}
		var midx = MPermMove[mid * N_MOVES2 + m];
		var cornx = CPermMove[corn * N_MOVES2 + SymMoveUD[csym][m]];
		var csymx = SymMult[cornx & 0xf][csym];
		cornx >>= 4;
		if (distance(MCPermPrun,
				cornx * N_MPERM + MPermConj[midx << 4 | csymx]) >= maxl) {
			continue;
		}
		var edgex = EPermMove[edge * N_MOVES2 + SymMoveUD[esym][m]];
		var esymx = SymMult[edgex & 0xf][esym];
		edgex >>= 4;
		if (distance(EPermCCombPPrun,
				edgex * N_COMB + CCombPConj[(Perm2CombP[cornx] & 0xff) << 4 | SymMultInv[esymx][csymx]]) >= maxl) {
			continue;
		}
		var edgei = getPermSymInv(edgex, esymx, false);
		var corni = getPermSymInv(cornx, csymx, true);
		if (distance(EPermCCombPPrun,
				(edgei >> 4) * N_COMB + CCombPConj[(Perm2CombP[corni >> 4] & 0xff) << 4 | SymMultInv[edgei & 0xf][corni & 0xf]]) >= maxl) {
			continue;
		}

		var ret = this.phase2(edgex, esymx, cornx, csymx, midx, maxl - 1, depth + 1, m);
		if (ret >= 0) {
			this.move[depth] = ud2std[m];
			return ret;
		}
	}
	return -1;
}
Search.prototype.solutionToString = function() {
	var sb = '';
	var urf = this.urfIdx;
	if (urf < 3) {
		for (var s = 0; s < this.moveSol.length; ++s) {
			sb += move2str[urfMove[urf][this.moveSol[s]]] + ' ';
		}
	} else {
		for (var s = this.moveSol.length - 1; s >= 0; --s) {
			sb += move2str[urfMove[urf][this.moveSol[s]]] + ' ';
		}
	}
	return sb;
}

var moveCube = [];
var SymCube = [];
var SymMult = [];
var SymMultInv = [];
var SymMove = [];
var SymMoveUD = [];
var Sym8Move = [];
var FlipS2R = [];
var FlipR2S = [];
var FlipSelfSym = [];
var FlipS2RF = [];
var TwstS2R = [];
var TwstR2S = [];
var TwstSelfSym = [];
var EPermS2R = [];
var EPermR2S = [];
var PermSelfSym = [];
var Perm2CombP = [];
var PermInvEdgeSym = [];
var TwstMove = [];
var FlipMove = [];
var SliceMove = [];
var SliceConj = [];
var SliceTwstPrun = [];
var SliceFlipPrun = [];
var TwstFlipPrun = [];

//phase2
var CPermMove = [];
var EPermMove = [];
var MPermMove = [];
var MPermConj = [];
var CCombPMove = [];
var CCombPConj = [];
var MCPermPrun = [];
var EPermCCombPPrun = [];

var TwstFlipPrunMax = 15;
var SliceTwstPrunMax = 15;
var SliceFlipPrunMax = 15;
var MCPermPrunMax = 15;
var EPermCCombPPrunMax = 15;

{ //init move cubes
	for (var i = 0; i < 18; i++) {
		moveCube[i] = new CubieCube()
	}
	moveCube[0].initCoord(15120, 0, 119750400, 0);
	moveCube[3].initCoord(21021, 1494, 323403417, 0);
	moveCube[6].initCoord(8064, 1236, 29441808, 550);
	moveCube[9].initCoord(9, 0, 5880, 0);
	moveCube[12].initCoord(1230, 412, 2949660, 0);
	moveCube[15].initCoord(224, 137, 328552, 137);
	for (var a = 0; a < 18; a += 3) {
		for (var p = 0; p < 2; p++) {
			CubieCube.EdgeMult(moveCube[a + p], moveCube[a], moveCube[a + p + 1]);
			CubieCube.CornMult(moveCube[a + p], moveCube[a], moveCube[a + p + 1]);
		}
	}
	CubieCube.urf1 = new CubieCube().initCoord(2531, 1373, 67026819, 1367);
	CubieCube.urf2 = new CubieCube().initCoord(2089, 1906, 322752913, 2040);
}

function initBasic() {
	//init sym cubes
	var c = new CubieCube();
	var d = new CubieCube();
	var t;

	var f2 = new CubieCube().initCoord(28783, 0, 259268407, 0);
	var u4 = new CubieCube().initCoord(15138, 0, 119765538, 7);
	var lr2 = new CubieCube().initCoord(5167, 0, 83473207, 0);
	for (var i = 0; i < 8; i++) {
		lr2.ca[i] |= 3 << 4;
	}
	for (var i = 0; i < 16; i++) {
		SymCube[i] = new CubieCube().init(c.ca, c.ea);
		CubieCube.CornMultFull(c, u4, d);
		CubieCube.EdgeMult(c, u4, d);
		c.init(d.ca, d.ea);
		if (i % 4 == 3) {
			CubieCube.CornMultFull(c, lr2, d);
			CubieCube.EdgeMult(c, lr2, d);
			c.init(d.ca, d.ea);
		}
		if (i % 8 == 7) {
			CubieCube.CornMultFull(c, f2, d);
			CubieCube.EdgeMult(c, f2, d);
			c.init(d.ca, d.ea);
		}
	}

	// gen sym tables
	for (var i = 0; i < 16; i++) {
		SymMult[i] = [];
		SymMultInv[i] = [];
		SymMove[i] = [];
		Sym8Move[i] = [];
		SymMoveUD[i] = [];
	}
	for (var i = 0; i < 16; i++) {
		for (var j = 0; j < 16; j++) {
			SymMult[i][j] = i ^ j ^ (0x14ab4 >> j & i << 1 & 2); // SymMult[i][j] = (i ^ j ^ (0x14ab4 >> j & i << 1 & 2)));
			SymMultInv[SymMult[i][j]][j] = i;
		}
	}

	c = new CubieCube();
	for (var s = 0; s < 16; s++) {
		for (var j = 0; j < 18; j++) {
			CubieCube.CornConjugate(moveCube[j], SymMultInv[0][s], c);
			outloop: for (var m = 0; m < 18; m++) {
				for (var k = 0; k < 8; k++) {
					if (moveCube[m].ca[k] != c.ca[k]) {
						continue outloop;
					}
				}
				SymMove[s][j] = m;
				SymMoveUD[s][std2ud[j]] = std2ud[m];
				break;
			}
			if (s % 2 == 0) {
				Sym8Move[j << 3 | s >> 1] = SymMove[s][j];
			}
		}
	}

	// init sym 2 raw tables
	function initSym2Raw(N_RAW, Sym2Raw, Raw2Sym, SelfSym, coord, setFunc, getFunc) {
		var N_RAW_HALF = (N_RAW + 1) >> 1;
		var c = new CubieCube();
		var d = new CubieCube();
		var count = 0;
		var sym_inc = coord >= 2 ? 1 : 2;
		var conjFunc = coord != 1 ? CubieCube.EdgeConjugate : CubieCube.CornConjugate;

		for (var i = 0; i < N_RAW; i++) {
			if (Raw2Sym[i] !== undefined) {
				continue;
			}
			setFunc.call(c, i);
			for (var s = 0; s < 16; s += sym_inc) {
				conjFunc(c, s, d);
				var idx = getFunc.call(d);
				if (USE_TWST_FLIP_PRUN && coord == 0) {
					FlipS2RF[count << 3 | s >> 1] = idx;
				}
				if (idx == i) {
					SelfSym[count] |= 1 << (s / sym_inc);
				}
				Raw2Sym[idx] = (count << 4 | s) / sym_inc;
			}
			Sym2Raw[count++] = i;
		}
		return count;
	}

	initSym2Raw(N_FLIP, FlipS2R, FlipR2S, FlipSelfSym, 0, CubieCube.prototype.setFlip, CubieCube.prototype.getFlip);
	initSym2Raw(N_TWST, TwstS2R, TwstR2S, TwstSelfSym, 1, CubieCube.prototype.setTwst, CubieCube.prototype.getTwst);
	initSym2Raw(N_PERM, EPermS2R, EPermR2S, PermSelfSym, 2, CubieCube.prototype.setEPerm, CubieCube.prototype.getEPerm);

	var cc = new CubieCube();
	for (var i = 0; i < N_PERM_SYM; i++) {
		setNPerm(cc.ea, EPermS2R[i], 8);
		Perm2CombP[i] = getComb(cc.ea, 0) + getNParity(EPermS2R[i], 8) * 70;
		c.invFrom(cc);
		PermInvEdgeSym[i] = EPermR2S[c.getEPerm()];
	}

	// init coord tables
	c = new CubieCube();
	d = new CubieCube();
	function initSymMoveTable(moveTable, SymS2R, N_SIZE, N_MOVES, setFunc, getFunc, multFunc, ud2std) {
		for (var i = 0; i < N_SIZE; i++) {
			setFunc.call(c, SymS2R[i]);
			for (var j = 0; j < N_MOVES; j++) {
				multFunc(c, moveCube[ud2std ? ud2std[j] : j], d);
				moveTable[i * N_MOVES + j] = getFunc.call(d);
			}
		}
	}

	initSymMoveTable(FlipMove, FlipS2R, N_FLIP_SYM, N_MOVES,
		CubieCube.prototype.setFlip, CubieCube.prototype.getFlipSym, CubieCube.EdgeMult);
	initSymMoveTable(TwstMove, TwstS2R, N_TWST_SYM, N_MOVES,
		CubieCube.prototype.setTwst, CubieCube.prototype.getTwstSym, CubieCube.CornMult);
	initSymMoveTable(EPermMove, EPermS2R, N_PERM_SYM, N_MOVES2,
		CubieCube.prototype.setEPerm, CubieCube.prototype.getEPermSym, CubieCube.EdgeMult, ud2std);
	initSymMoveTable(CPermMove, EPermS2R, N_PERM_SYM, N_MOVES2,
		CubieCube.prototype.setCPerm, CubieCube.prototype.getCPermSym, CubieCube.CornMult, ud2std);

	for (var i = 0; i < N_SLICE; i++) {
		c.setSlice(i);
		for (var j = 0; j < N_MOVES; j++) {
			CubieCube.EdgeMult(c, moveCube[j], d);
			SliceMove[i * N_MOVES + j] = d.getSlice();
		}
		for (var j = 0; j < 16; j += 2) {
			CubieCube.EdgeConjugate(c, SymMultInv[0][j], d);
			SliceConj[i << 3 | j >> 1] = d.getSlice();
		}
	}

	for (var i = 0; i < N_MPERM; i++) {
		c.setMPerm(i);
		for (var j = 0; j < N_MOVES2; j++) {
			CubieCube.EdgeMult(c, moveCube[ud2std[j]], d);
			MPermMove[i * N_MOVES2 + j] = d.getMPerm();
		}
		for (var j = 0; j < 16; j++) {
			CubieCube.EdgeConjugate(c, SymMultInv[0][j], d);
			MPermConj[i << 4 | j] = d.getMPerm();
		}
	}

	for (var i = 0; i < N_COMB; i++) {
		c.setCComb(i % 70);
		for (var j = 0; j < N_MOVES2; j++) {
			CubieCube.CornMult(c, moveCube[ud2std[j]], d);
			CCombPMove[i * N_MOVES2 + j] = d.getCComb() + 70 * ((0xA5 >> j & 1) ^ ~~(i / 70));
		}
		for (var j = 0; j < 16; j++) {
			CubieCube.CornConjugate(c, SymMultInv[0][j], d);
			CCombPConj[i << 4 | j] = d.getCComb() + 70 * ~~(i / 70);
		}
	}
}

//init pruning tables
var InitPrunProgress = -1;

function initRawSymPrun(PrunTable, N_RAW, N_SYM, RawMove, RawConj, SymMove, SelfSym, PrunFlag) {
	var SYM_SHIFT = PrunFlag & 0xf;
	var SYM_E2C_MAGIC = ((PrunFlag >> 4) & 1) == 1 ? 0x00DDDD00 : 0x00000000;
	var IS_PHASE2 = ((PrunFlag >> 5) & 1) == 1;
	var INV_DEPTH = PrunFlag >> 8 & 0xf;
	var MAX_DEPTH = PrunFlag >> 12 & 0xf;
	var MIN_DEPTH = PrunFlag >> 16 & 0xf;

	var SYM_MASK = (1 << SYM_SHIFT) - 1;
	var ISTFP = RawMove == null;
	var N_SIZE = N_RAW * N_SYM;
	var N_MOVES = IS_PHASE2 ? 10 : 18;
	var NEXT_AXIS_MAGIC = N_MOVES == 10 ? 0x42 : 0x92492;

	var depth = getPruning(PrunTable, N_SIZE) - 1;

	if (depth == -1) {
		for (var i = 0; i < (N_SIZE >> 3) + 1; i++) {
			PrunTable[i] = -1;
		}
		setPruning(PrunTable, 0, 0 ^ 0xf);
		depth = 0;
	} else {
		setPruning(PrunTable, N_SIZE, 0xf ^ (depth + 1));
	}

	var SEARCH_DEPTH = PARTIAL_INIT_LEVEL > 0 ?
		Math.min(Math.max(depth + 1, MIN_DEPTH), MAX_DEPTH) : MAX_DEPTH;

	while (depth < SEARCH_DEPTH) {
		var inv = depth > INV_DEPTH;
		var select = inv ? 0xf : depth;
		var selArrMask = select * 0x11111111;
		var check = inv ? depth : 0xf;
		depth++;
		InitPrunProgress++;
		var xorVal = depth ^ 0xf;
		var done = 0;
		var val = 0;
		for (var i = 0; i < N_SIZE; i++, val >>= 4) {
			if ((i & 7) == 0) {
				val = PrunTable[i >> 3];
				if (!hasZero(val ^ selArrMask)) {
					i += 7;
					continue;
				}
			}
			if ((val & 0xf) != select) {
				continue;
			}
			var raw = i % N_RAW;
			var sym = ~~(i / N_RAW);
			var flip = 0,
				fsym = 0;
			if (ISTFP) {
				flip = FlipR2S[raw];
				fsym = flip & 7;
				flip >>= 3;
			}

			for (var m = 0; m < N_MOVES; m++) {
				var symx = SymMove[sym * N_MOVES + m];
				var rawx;
				if (ISTFP) {
					rawx = FlipS2RF[
						FlipMove[flip * N_MOVES + Sym8Move[m << 3 | fsym]] ^
						fsym ^ (symx & SYM_MASK)];
				} else {
					rawx = RawConj[RawMove[raw * N_MOVES + m] << SYM_SHIFT | symx & SYM_MASK];
				}
				symx >>= SYM_SHIFT;
				var idx = symx * N_RAW + rawx;
				var prun = getPruning(PrunTable, idx);
				if (prun != check) {
					if (prun < depth - 1) {
						m += NEXT_AXIS_MAGIC >> m & 3;
					}
					continue;
				}
				done++;
				if (inv) {
					setPruning(PrunTable, i, xorVal);
					break;
				}
				setPruning(PrunTable, idx, xorVal);
				for (var j = 1, selfSym = SelfSym[symx];
						(selfSym >>= 1) != 0; j++) {
					if ((selfSym & 1) != 1) {
						continue;
					}
					var idxx = symx * N_RAW;
					if (ISTFP) {
						idxx += FlipS2RF[FlipR2S[rawx] ^ j];
					} else {
						idxx += RawConj[rawx << SYM_SHIFT | (j ^ (SYM_E2C_MAGIC >> (j << 1) & 3))];
					}
					if (getPruning(PrunTable, idxx) == check) {
						setPruning(PrunTable, idxx, xorVal);
						done++;
					}
				}
			}
		}
	}
	setPruning(PrunTable, N_SIZE, (depth + 1) ^ 0xf);
	return depth + 1;
}

function doInitPrunTables(targetProgress) {
	if (USE_TWST_FLIP_PRUN) {
		TwstFlipPrunMax = initRawSymPrun(
			TwstFlipPrun, N_FLIP, N_TWST_SYM,
			null, null,
			TwstMove, TwstSelfSym, 0x19603
		);
	}
	if (InitPrunProgress > targetProgress) {
		return;
	}
	SliceTwstPrunMax = initRawSymPrun(
		SliceTwstPrun, N_SLICE, N_TWST_SYM,
		SliceMove, SliceConj,
		TwstMove, TwstSelfSym, 0x69603
	);
	if (InitPrunProgress > targetProgress) {
		return;
	}
	SliceFlipPrunMax = initRawSymPrun(
		SliceFlipPrun, N_SLICE, N_FLIP_SYM,
		SliceMove, SliceConj,
		FlipMove, FlipSelfSym, 0x69603
	);
	if (InitPrunProgress > targetProgress) {
		return;
	}
	MCPermPrunMax = initRawSymPrun(
		MCPermPrun, 24, N_PERM_SYM,
		MPermMove, MPermConj,
		CPermMove, PermSelfSym, 0x8ea34
	);
	if (InitPrunProgress > targetProgress) {
		return;
	}
	EPermCCombPPrunMax = initRawSymPrun(
		EPermCCombPPrun, N_COMB, N_PERM_SYM,
		CCombPMove, CCombPConj,
		EPermMove, PermSelfSym, 0x7d824
	);
}

function initPrunTables() {
	if (InitPrunProgress < 0) {
		initBasic();
		InitPrunProgress = 0;
	}
	if (InitPrunProgress == 0) {
		doInitPrunTables(99);
	} else if (InitPrunProgress < 54) {
		doInitPrunTables(InitPrunProgress);
	} else {
		return true;
	}
	return false;
}

export { Search };

export function projectionTables() { if (!bucketStarts) { initPrunTables(); initTails(); } return { moveFlip, moveTwist, sliceMove: SliceMove, edgeClass, twistInFrame, representatives, stabilizers, urfMove }; }
export function searchGeometry() {
  const slices = new Uint16Array(4096);
  const c = new CubieCube();
  for (let s=0; s<495; s++) {
    c.setSlice(s);
    let mask=0;
    for(let j=0;j<12;j++) if((c.ea[j]&15)>=8) mask |= 1<<j;
    slices[mask]=s;
  }
  return {slices, moveCube};
}
export function tailTables() {
  return {bucketStarts,bucketKeys,suffixKeys,suffixPaths,suffixFrames,SymMove,SymMult,SymMultInv,moveCube};
}
export function leftTurn(m,c) {
  const out=new CubieCube();
  CubieCube.CornMult(moveCube[m],c,out);
  CubieCube.EdgeMult(moveCube[m],c,out);
  return out;
}
