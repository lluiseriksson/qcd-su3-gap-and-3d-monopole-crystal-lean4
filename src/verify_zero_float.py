#!/usr/bin/env python3
"""Zero-float exact verification layer for the package "paper-m4-qcd-gap-phase"

  "The Exact QCD SU(3) Three-Cube Gap 4/3, the U(1) Holonomy Profile, a Sharp SU(6)
   Product Transition, and the Exact 3D Spectral-Envelope Floor -9/2"

Mathematical source of truth: the Lean 4.36.0 project m4-qcd-gap-su4 (Sun/*.lean), its
report ASTRA_M4_NEXT_REPORT.md, and the companion papers ARR-2026-4A9TXTTCS18BWV2A
(walk decomposition, envelope defect D_d) and ARR-2026-211HGS5FG89JF8SQ (cube constants).

Zero-float semantics
--------------------
No Python float or complex is ever created.  S0 audits the AST of every .py file in src/
and tests/ (float() calls, float/complex literals, numpy/math/cmath/scipy imports) and
requires (0,0,0).  Number systems: int, fractions.Fraction, Gaussian rationals (exact
random unitaries), Eisenstein integers Z[w] (w = e^{i pi/3}, Z_6 lattice fields), formal
multiquadratic rings MQ = Q[sqrt r_1, ...] (exact algebraic witnesses), and mpmath.iv
intervals at iv.dps = 55 (outward rounded) for the signs of explicit transcendental reals.
Interval end points are converted to exact Fractions before any comparison.

Status labels
-------------
  * CERTIFIED: exact identities in formal rings, exact rational / interval inequalities for
    explicit witnesses, exact computations on explicit lattice fields, exhaustive finite
    enumerations.  These prove the stated finite facts.
  * SAMPLE-BASED: identities or inequalities checked exactly on random exact group elements
    or random exact lattice fields.  Evidence for theorems proved in Lean or in the paper,
    not proofs.  Every such check carries "sample-based" in its name.

Raw conventions (as in Lean, namespace Sun): [X,Y] = Re tr(X Y^*), kappa(x,y) = N - [x,y],
f0 = sum of the six cyclic costs, h0 = kappa(a,d)+kappa(b,e)+kappa(c,f) + N - Re tr W,
W = a b^* c d^* e f^*, z = a-b+c-d+e-f, r = 2N - 2 Re tr W - ||z||^2,
q = sum of squared distances between a+d, b+e, c+f, n_i^2 = opposite-face pairs,
P = 4 n0 n1 n2.  Normalised: S_f = f0/N, S_h = h0/N.

Run:  python3 src/verify_zero_float.py            (full run)
      python3 src/verify_zero_float.py --quick    (reduced sample sizes)
Exit code 0 iff every check passes and AST = (0,0,0).
"""
import ast
import glob
import itertools
import os
import random
import sys
import time
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from exact_core import (EIS_POW, MQ, SQ3, C, GMat, SMat, adj3, adjacency_powers_trace,  # noqa: E402
                        cscale, det3, eis_cos6, eis_im, eis_mul, eis_re, fr_dec, gdiag,
                        ginv, iv, iv_bounds, iv_gt, iv_lt, iv_str, ivq, lattice_sites,
                        path_phase, pyth, random_unitary, shift)

ROOT = os.path.dirname(HERE)
RESULTS = []
QUIET = False


def check(name, cond, detail=""):
    """Record and print one check.  Never raises: the summary decides the exit code."""
    ok = bool(cond)
    RESULTS.append((name, ok, detail))
    if not QUIET:
        print("[%s] %s : %s" % ("PASS" if ok else "FAIL", name, detail), flush=True)
    return ok


# ===========================================================================
# S0. AST audit
# ===========================================================================
BANNED_MODULES = ("numpy", "math", "cmath", "scipy")


def default_audit_paths():
    return sorted(glob.glob(os.path.join(ROOT, "src", "*.py")) +
                  glob.glob(os.path.join(ROOT, "tests", "*.py")))


def ast_audit(paths=None):
    """(float() calls, float/complex literals, numpy/math/cmath/scipy imports)."""
    paths = default_audit_paths() if paths is None else paths
    n_call = n_lit = n_imp = 0
    for p in paths:
        with open(p, encoding="utf-8") as fh:
            tree = ast.parse(fh.read(), filename=p)
        for node in ast.walk(tree):
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
                n_call += 1
            if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
                n_lit += 1
            if isinstance(node, ast.Import):
                n_imp += sum(a.name.split(".")[0] in BANNED_MODULES for a in node.names)
            if isinstance(node, ast.ImportFrom) and node.module and \
                    node.module.split(".")[0] in BANNED_MODULES:
                n_imp += 1
    return (n_call, n_lit, n_imp)


def section_ast():
    paths = default_audit_paths()
    aud = ast_audit(paths)
    check("S0 AST audit (float() calls, float/complex literals, numpy/math/cmath/scipy imports) = (0,0,0)",
          aud == (0, 0, 0), "AST=%s over %d files: %s" % (aud, len(paths),
                                                           ", ".join(os.path.relpath(p, ROOT) for p in paths)))
    return aud


# ===========================================================================
# Generic raw hexagon quantities (GMat or SMat)
# ===========================================================================
def hexq(h):
    a, b, c, d, e, f = h
    N = a.N

    def kap(x, y):
        return N - x.dot(y)

    W = a * b.H() * c * d.H() * e * f.H()
    trW = W.retr()
    z = a - b + c - d + e - f
    nz = z.ns()
    cyc = [kap(a, b), kap(b, c), kap(c, d), kap(d, e), kap(e, f), kap(f, a)]
    straight = [kap(a, d), kap(b, e), kap(c, f)]
    alt = N - trW
    f0 = sum(cyc[1:], cyc[0])
    h0 = straight[0] + straight[1] + straight[2] + alt
    r = 2 * N - 2 * trW - nz
    u1, u2, u3 = a + d, b + e, c + f
    q = (u1 - u2).ns() + (u2 - u3).ns() + (u3 - u1).ns()
    n0s, n1s, n2s = cyc[0] + cyc[3], cyc[1] + cyc[4], cyc[2] + cyc[5]
    return dict(N=N, W=W, trW=trW, z=z, nz=nz, cyc=cyc, straight=straight, alt=alt,
                f0=f0, h0=h0, r=r, q=q, n0s=n0s, n1s=n1s, n2s=n2s)


def rot(h):
    """sigma(a,b,c,d,e,f) = (c,d,e,f,a,b)."""
    return tuple(h[2:]) + tuple(h[:2])


def repole(h):
    """Re-poled tuple h' = (c, a b^* c, a, f, f e^* d, d) of the companion paper."""
    a, b, c, d, e, f = h
    return (c, a * b.H() * c, a, f, f * e.H() * d, d)


# ===========================================================================
# exact SU(3) pairs with prescribed relative spectrum
# ===========================================================================
def unit_gauss(m, variant):
    """Gaussian-rational unit from the Pythagorean point of parameter m, in 8 variants."""
    p, q, s = pyth(m)
    vals = [(p, q), (p, -q), (-p, q), (-p, -q), (q, p), (q, -p), (-q, p), (-q, -p)]
    x, y = vals[variant % 8]
    return C(Fr(x, s), Fr(y, s))


def unit_rat(m):
    """Exact unit ((m^2-1) + 2 m i)/(m^2+1) for a rational m (angle 2 arctan(1/m) ... )."""
    m = Fr(m)
    den = m * m + 1
    return C((m * m - 1) / den, 2 * m / den)


def near_w(rng):
    """Exact unit Gaussian rational close to w = e^{i pi/3} (m close to sqrt 3)."""
    return unit_rat(Fr(rng.randrange(1700, 1765), 1000))


def su3_pair_in_window(rng, lo=Fr(4), hi=Fr(9, 2), tries=4000):
    """(x, y) in SU(3)^2, exact, with lo <= kappa(x,y) <= hi.  x = Q diag(l) Q^* y."""
    for _ in range(tries):
        l1 = unit_gauss(rng.randrange(2, 40), rng.randrange(8))
        l2 = unit_gauss(rng.randrange(2, 40), rng.randrange(8))
        l3 = (l1 * l2).conj()
        kap = 3 - (l1.re + l2.re + l3.re)
        if lo <= kap <= hi:
            Q = random_unitary(3, rng, special=False)
            y = random_unitary(3, rng, special=True)
            V = Q * gdiag([l1, l2, l3]) * Q.H()
            return V * y, y
    raise RuntimeError("no pair found")


def section_qcd(quick):
    """Theorem 1: the unrestricted SU(3) gap maximum 4/3."""
    rng = random.Random(20261213)
    n_pairs = 12 if quick else 60
    # -- (a) pair identities for arbitrary SU(3) pairs
    ok_det = ok_ret = ok_A = ok_T = ok_chord = ok_adjT = ok_adjadj = ok_adjnorm = ok_adjsu = True
    for _ in range(n_pairs):
        x = random_unitary(3, rng, special=True)
        y = random_unitary(3, rng, special=True)
        A, T = x + y, x - y
        kap = 3 - x.dot(y)
        eta = kap - 4
        dA, dT = det3(A), det3(T)
        ok_det &= dA.re == -2 * eta and dA.im == 0
        ok_ret &= dT.re == 0
        ok_A &= A.ns() == 4 - 2 * eta
        ok_T &= T.ns() == 8 + 2 * eta
        adjA = adj3(A)
        ok_chord &= dT.abs2() == 64 - 16 * A.ns() + 4 * adjA.ns() - 4 * eta * eta
        ok_adjT &= adj3(T) == (2 * A.H() - adjA)
        ok_adjadj &= adj3(adjA) == cscale(dA, A)
        ok_adjnorm &= 3 * adjA.ns() <= A.ns() ** 2
        ok_adjsu &= adj3(x) == x.H()
    check("S1.1 sample-based: det(x+y) = -2 eta with eta = kappa(x,y)-4 (Lean QCD.det_pair)", ok_det,
          "%d random exact SU(3) pairs" % n_pairs)
    check("S1.2 sample-based: Re det(x-y) = 0 (Lean QCD.det_pair)", ok_ret, "%d pairs" % n_pairs)
    check("S1.3 sample-based: ||x+y||^2 = 4-2 eta, ||x-y||^2 = 8+2 eta", ok_A and ok_T, "%d pairs" % n_pairs)
    check("S1.4 sample-based: |det T|^2 = 64-16||A||^2+4||adj A||^2-4 eta^2 (Lean QCD.chord_det)", ok_chord,
          "%d pairs" % n_pairs)
    check("S1.5 sample-based: adj(x-y) = 2(x+y)^* - adj(x+y), adj x = x^* (Lean QCD.adj_pair, adj_su)",
          ok_adjT and ok_adjsu, "%d pairs" % n_pairs)
    check("S1.6 sample-based: adj(adj A) = det(A) A and 3||adj A||^2 <= ||A||^4 (Lean QCD.adj_norm)",
          ok_adjadj and ok_adjnorm, "%d pairs" % n_pairs)
    # -- (b) pairs in the window 4 <= kappa <= 9/2 (the regime of the proof)
    win = [su3_pair_in_window(rng) for _ in range(n_pairs)]
    ok_rng = ok_50 = True
    mins = []
    for x, y in win:
        A, T = x + y, x - y
        eta = 3 - x.dot(y) - 4
        dT = det3(T)
        ok_rng &= A.ns() <= 4 and 8 <= T.ns() <= 9
        ok_50 &= dT.im ** 2 >= 50 * eta
        if eta > 0:
            mins.append(dT.im ** 2 / eta)
    check("S1.7 sample-based: window 4<=kappa<=9/2 gives ||A||<=2, 8<=||T||^2<=9 (Lean QCD.pair_bounds)",
          ok_rng, "%d pairs" % len(win))
    check("S1.8 sample-based: (Im det T)^2 >= 50 eta in the window (Lean QCD.pair_bounds)", ok_50,
          "min (Im det T)^2/eta = %s" % (fr_dec(min(mins), 6) if mins else "n/a"))
    ok_lip = True
    worst = Fr(0)
    for i in range(len(win)):
        x1, y1 = win[i]
        x2, y2 = win[(i + 1) % len(win)]
        T1, T2, A1, A2 = x1 - y1, x2 - y2, x1 + y1, x2 + y2
        lhs = (cscale(det3(T1), T1) - cscale(det3(T2), T2)).ns()
        rhs = (A1 - A2).ns()
        ok_lip &= lhs <= 729 * rhs
        if rhs > 0:
            worst = max(worst, lhs / rhs)
    check("S1.9 sample-based: ||det(T1)T1-det(T2)T2||^2 <= 27^2 ||A1-A2||^2 (Lean QCD.two_pairs)", ok_lip,
          "max ratio of squares = %s <= 729" % fr_dec(worst, 4))
    # -- (c) the scalar steps of the contradiction (certified, exact)
    # |det T|^2 >= eta (32 + 160/7 - 4 eta) >= 50 eta on 0 <= eta <= 1/2
    ok_chain = all(Fr(32) + Fr(160, 7) - 4 * Fr(k, 200) >= 50 for k in range(0, 101))
    check("S1.10 certified: 32 + 160/7 - 4 eta >= 50 on [0,1/2] (linear, checked at end points and grid)",
          ok_chain and Fr(32) + Fr(160, 7) - 2 >= 50, "min = %s" % (Fr(32) + Fr(160, 7) - 2))
    check("S1.11 certified: ||A||^2 = 4-2eta >= 3 >= (5/3)^2 and e2 bound ||adj T||^2 <= 27 <= (21/4)^2",
          Fr(25, 9) <= 3 and 27 <= Fr(21, 4) ** 2 and Fr(49, 8) * Fr(13, 3) <= 27,
          "Lipschitz product (7/6)(21/4)(2 + (7/6)2) = %s <= 27" % (Fr(49, 8) * Fr(13, 3)))
    # 50 delta (22 - 10 q) - 243 (4 delta - 2 q) = 128 delta + (486 - 500 delta) q  (polynomial identity)
    ok_poly = all(50 * dl * (22 - 10 * qq) - 243 * (4 * dl - 2 * qq) == 128 * dl + (486 - 500 * dl) * qq
                  for dl in (Fr(0), Fr(1, 7), Fr(1, 2), Fr(3)) for qq in (Fr(0), Fr(2, 9), Fr(1), Fr(5)))
    ok_pos = all(128 * Fr(k, 40) + (486 - 500 * Fr(k, 40)) * Fr(j, 10) > 0
                 for k in range(1, 21) for j in range(0, 10))
    check("S1.12 certified: 50d(22-10q) - 243(4d-2q) = 128d + (486-500d)q (identity in d,q, degree <= 2)",
          ok_poly, "checked on a 4x4 grid (bidegree (1,1) => identity)")
    check("S1.13 certified: 128d + (486-500d)q > 0 for 0 < d <= 1/2, 0 <= q (since 500d <= 250 < 486)",
          ok_pos and 500 * Fr(1, 2) < 486, "grid + monotonicity")
    # (3 + sqrt q)^2 <= 10 + 10 q  <=>  (3 sqrt q - 1)^2 >= 0
    ok_sq = all((3 + y) ** 2 <= 10 + 10 * y * y and 10 + 10 * y * y - (3 + y) ** 2 == (3 * y - 1) ** 2
                for y in (Fr(k, 17) for k in range(0, 40)))
    check("S1.14 certified: 10+10q-(3+sqrt q)^2 = (3 sqrt q - 1)^2 >= 0", ok_sq, "identity in y = sqrt q")
    # -- (d) exact attainment by Omega(j pi/3) = diag(e^{ij pi/3}, e^{-ij pi/3}, 1) in Q(sqrt3)[i]
    s3 = MQ.gen(SQ3, 0)
    half = Fr(1, 2)
    w = [C(MQ.const(SQ3, eis_re(EIS_POW[k])), MQ(SQ3, {1: Fr(EIS_POW[k][1], 2)})) for k in range(6)]
    Om = [SMat.diag([w[j], w[(-j) % 6], C(MQ.const(SQ3, 1), MQ.const(SQ3, 0))]) for j in range(6)]
    ok_su = all(o.is_unitary() and o.det() == C(MQ.const(SQ3, 1), MQ.const(SQ3, 0)) for o in Om)
    hq = hexq(tuple(Om))
    Wexp = SMat.diag([C(-1), C(-1), C(1)])
    gap = (hq["h0"] - 2 * hq["f0"]) / 3
    check("S1.15 certified: Omega(j pi/3), j=0..5, are in SU(3) (exact in Q(sqrt3)[i])", ok_su,
          "w = 1/2 + i sqrt3/2, sqrt3 formal: %r" % (s3 * s3 == 3))
    check("S1.16 certified: witness word W = diag(-1,-1,1), raw f0 = 6, h0 = 16, normalised gap = 4/3",
          hq["W"] == Wexp and hq["f0"] == 6 and hq["h0"] == 16 and gap == Fr(4, 3) and half == Fr(1, 2),
          "S_h - 2 S_f = (16 - 12)/3 = %s" % gap.rational())
    # -- (e) the bound S_h - 2 S_f <= 4/3 on random and near-extremal SU(3) tuples
    n_hex = 25 if quick else 150
    worst = Fr(-100)
    ok_gap = True
    for k in range(n_hex):
        if k % 3 == 0:
            h = tuple(random_unitary(3, rng, special=True) for _ in range(6))
        else:
            # Gaussian-rational approximations of the extremal diagonal family, conjugated
            # independently by near-identity SU(3) elements (non-commuting perturbations)
            h = []
            for j in range(6):
                lam_j = near_w(rng) ** j  # exact unit close to e^{ij pi/3}
                D = gdiag([lam_j, lam_j.conj(), C(Fr(1))])
                P = random_unitary(3, rng, special=True, near=True, depth=2) if k % 3 == 2 else GMat.eye(3)
                h.append(P * D * P.H())
            h = tuple(h)
        hq = hexq(h)
        g = (hq["h0"] - 2 * hq["f0"]) / 3
        ok_gap &= g <= Fr(4, 3)
        worst = max(worst, g)
    check("S1.17 sample-based: S_h - 2 S_f <= 4/3 on random and near-extremal exact SU(3) six-tuples "
          "(Lean Sun.qcd_gap)", ok_gap, "%d tuples, max gap = %s" % (n_hex, fr_dec(worst, 10)))
    # -- (f) least-word re-poling preserves the actions (Lean Hex.least_word)
    ok_rep = True
    for _ in range(4 if quick else 10):
        h = tuple(random_unitary(3, rng, special=True) for _ in range(6))
        q0 = hexq(h)
        for g in (rot(h), rot(rot(h)), repole(h)):
            qg = hexq(g)
            ok_rep &= qg["f0"] == q0["f0"] and qg["h0"] == q0["h0"]
    check("S1.18 sample-based: rotation and re-poling preserve f0 and h0 (Lean Hex.rot_Sh, Hex.repole_actions)",
          ok_rep, "")
    return dict(gap_max=worst)


# ===========================================================================
# S2. The U(1) holonomy-conditioned profile
# ===========================================================================
PI = iv.pi


def iv_acos(x, steps=170):
    """Certified enclosure of arccos(x) for an exact rational x in [-1, 1]: bisection on
    rationals in [0, pi] using certified signs of cos(t) - x (cos is decreasing on [0, pi])."""
    x = Fr(x)
    if x == 1:
        return iv.mpf(0)
    if x == -1:
        return PI
    lo, hi = Fr(0), iv_bounds(PI)[1]
    for _ in range(steps):
        mid = (lo + hi) / 2
        dv = iv.cos(ivq(mid)) - ivq(x)
        if iv_gt(dv, 0):
            lo = mid
        elif iv_lt(dv, 0):
            hi = mid
        else:
            break
    return iv.mpf([ivq(lo).a, ivq(hi).b])


def profile_value_iv(theta):
    """F(theta) = max(0, 4 s^3 + 6 s - 8), s = cos((pi - theta)/3), as an interval (branch only)."""
    s = iv.cos((PI - theta) / 3)
    return 4 * s ** 3 + 6 * s - 8


def u1_hex_iv(phases):
    """Raw (N=1) S_h - 2 S_f of the U(1) six-tuple with the given real phases (intervals)."""
    a, b, c, d, e, f = phases

    def k(x, y):
        return 1 - iv.cos(x - y)

    f0 = k(a, b) + k(b, c) + k(c, d) + k(d, e) + k(e, f) + k(f, a)
    wang = a - b + c - d + e - f
    h0 = k(a, d) + k(b, e) + k(c, f) + 1 - iv.cos(wang)
    return h0 - 2 * f0, wang


def section_profile(quick):
    """Theorem 2: F(theta), the cubic threshold, and the odd-rank word-only obstruction."""
    # (a) the trigonometric identity, exactly: with s = cos phi, t = sin phi, theta = pi - 3 phi,
    # cos theta = -(4s^3-3s), cos((2pi+theta)/3) = -s, cos((2pi-theta)/3)+cos(theta/3) = s.
    def expanded(s):
        return 3 * (1 + s) + (1 + (4 * s ** 3 - 3 * s)) - 6 * (2 - s)

    ok_id = all(expanded(Fr(k, 13)) == 4 * Fr(k, 13) ** 3 + 6 * Fr(k, 13) - 8 for k in range(-13, 14))
    check("S2.1 certified: 3(1-cos((2pi+t)/3)) + (1-cos t) - 6(1-cos((2pi-t)/3)) - 6(1-cos(t/3)) = 4s^3+6s-8 "
          "(cubic identity in s, checked at 27 > 4 points; Lean Profile.trig)", ok_id, "")
    ok_trig = True
    for k in range(0, 13):
        th = PI * k / 12
        s = iv.cos((PI - th) / 3)
        lhs = 3 * (1 - iv.cos((2 * PI + th) / 3)) + (1 - iv.cos(th)) - 6 * (1 - iv.cos((2 * PI - th) / 3)) \
            - 6 * (1 - iv.cos(th / 3))
        rhs = 4 * s ** 3 + 6 * s - 8
        lo, hi = iv_bounds(lhs - rhs)
        ok_trig &= lo <= 0 <= hi and hi - lo < Fr(1, 10 ** 40)
    check("S2.2 certified (iv): the same identity holds in interval arithmetic at theta = k pi/12, k=0..12",
          ok_trig, "iv.dps = %d" % iv.dps)
    # (b) the cubic 2 s^3 + 3 s - 4: unique real root, exact rational enclosure by bisection
    def cub(s):
        return 2 * s ** 3 + 3 * s - 4

    lo, hi = Fr(0), Fr(1)
    ok_sign = cub(lo) < 0 < cub(hi)
    for _ in range(140):
        mid = (lo + hi) / 2
        if cub(mid) < 0:
            lo = mid
        else:
            hi = mid
    check("S2.3 certified: 2s^3+3s-4 strictly increasing (6s^2+3>0), sign change on [0,1]; "
          "s_* enclosed in [lo,hi] of width 2^-140", ok_sign and cub(lo) < 0 < cub(hi),
          "s_* = %s..." % fr_dec(lo, 16))
    check("S2.4 certified: s_* = 0.8796148798...", Fr(8796148799, 10 ** 10) > hi and lo > Fr(8796148798, 10 ** 10),
          "s_* in (0.8796148798, 0.8796148799)")
    th_lo = PI - 3 * iv_acos(lo)
    th_hi = PI - 3 * iv_acos(hi)
    th = iv.mpf([th_lo.a, th_hi.b])
    check("S2.5 certified (iv): theta_* = pi - 3 arccos s_* lies in (pi/2, 2pi/3) (Lean Profile.critical)",
          iv_gt(th - PI / 2, 0) and iv_lt(th - 2 * PI / 3, 0), "theta_* in %s" % iv_str(th, 14))
    check("S2.6 certified (iv): theta_* = 1.6543596258... rad",
          iv_gt(th, Fr(16543596258, 10 ** 10)) and iv_lt(th, Fr(16543596259, 10 ** 10)), "")
    # (c) branch sign: F = 0 below theta_*, F > 0 above (spot checks; monotone in theta)
    ok_br = True
    for k in range(1, 25):
        t = PI * k / 24
        b = profile_value_iv(t)
        if iv_lt(t - th, 0):
            ok_br &= iv_lt(b, 0)
        elif iv_gt(t - th, 0):
            ok_br &= iv_gt(b, 0)
    check("S2.7 certified (iv): branch 4s^3+6s-8 < 0 for theta < theta_*, > 0 for theta > theta_* "
          "(theta = k pi/24)", ok_br, "")
    # (d) F(2 pi/3) = 9 cos(pi/9) - 15/2
    c9 = iv.cos(PI / 9)
    F23 = profile_value_iv(2 * PI / 3)
    ok_f23 = iv_lt(F23 - (9 * c9 - ivq(Fr(15, 2))), Fr(1, 10 ** 45)) and \
        iv_gt(F23 - (9 * c9 - ivq(Fr(15, 2))), -Fr(1, 10 ** 45))
    check("S2.8 certified: F(2pi/3) = 9 cos(pi/9) - 15/2 (from 4c^3-3c = 1/2) = 0.95723358707...",
          ok_f23 and iv_gt(F23, Fr(9572335870, 10 ** 10)) and iv_lt(F23, Fr(9572335871, 10 ** 10)),
          "F(2pi/3) in %s" % iv_str(F23, 16))
    # (e) the two witnesses attain F(theta): zero branch (theta,0,0,0,theta,theta),
    #     winding branch (0,-t,-2pi/3,-2pi/3-t,-4pi/3,-4pi/3-t), t = theta/3
    ok_w = True
    for k in range(0, 25):
        t = PI * k / 24
        g0, w0 = u1_hex_iv((t, 0, 0, 0, t, t))
        tt = t / 3
        g1, w1 = u1_hex_iv((0, -tt, -2 * PI / 3, -2 * PI / 3 - tt, -4 * PI / 3, -4 * PI / 3 - tt))
        ok_w &= iv_lt(abs(g0), Fr(1, 10 ** 40))
        ok_w &= iv_lt(abs(g1 - profile_value_iv(t)), Fr(1, 10 ** 40))
        ok_w &= iv_lt(abs(iv.cos(w0) - iv.cos(t)), Fr(1, 10 ** 40)) and \
            iv_lt(abs(iv.sin(w0) - iv.sin(t)), Fr(1, 10 ** 40))
        ok_w &= iv_lt(abs(iv.cos(w1) - iv.cos(t)), Fr(1, 10 ** 40)) and \
            iv_lt(abs(iv.sin(w1) - iv.sin(t)), Fr(1, 10 ** 40))
    check("S2.9 certified (iv): zero witness has gap 0, winding witness has gap 4s^3+6s-8, both with word "
          "e^{i theta} (Lean Profile.zero_witness, winding_witness)", ok_w, "theta = k pi/24, k=0..24")
    # exact versions at theta = pi (sixth roots of unity, in Z[w])
    ph = [0, -1, -2, -3, -4, -5]  # units of pi/3: (0,-t,-2pi/3,-2pi/3-t,...) with t = pi/3
    cyc = sum(1 - eis_cos6(ph[i] - ph[(i + 1) % 6]) for i in range(6))
    st = sum(1 - eis_cos6(ph[i] - ph[i + 3]) for i in range(3))
    wk = ph[0] - ph[1] + ph[2] - ph[3] + ph[4] - ph[5]
    check("S2.10 certified (exact Z[w]): at theta = pi the winding witness has word -1, gap = 2 = F(pi)",
          wk % 6 == 3 and st + (1 - eis_cos6(wk)) - 2 * cyc == 2, "")
    # (f) sample-based upper bound for random U(1) hexagons (Gaussian-rational phases)
    rng = random.Random(7)
    n = 60 if quick else 400
    ok_ub = True
    n_strict = n_pos = 0
    best = Fr(-100)
    for it in range(n):
        if it % 2 == 0:
            u = [unit_gauss(rng.randrange(2, 60), rng.randrange(8)) for _ in range(6)]
        else:
            # perturbations of the winding witness (1, tau, rho, rho tau, rho^2, rho^2 tau), rho ~ e^{-2 i pi/3}
            rho = (near_w(rng) ** 2).conj()
            tau = unit_rat(Fr(rng.randrange(170, 400), 100)).conj()  # e^{-it}, t in (0.49, 1.06)
            u = [C(Fr(1)), tau, rho, rho * tau, rho * rho * near_w(rng) * near_w(rng).conj(), rho * rho * tau]
        a, b, c, d, e, f = u

        def k(x, y):
            return 1 - (x * y.conj()).re

        f0 = k(a, b) + k(b, c) + k(c, d) + k(d, e) + k(e, f) + k(f, a)
        W = a * b.conj() * c * d.conj() * e * f.conj()
        h0 = k(a, d) + k(b, e) + k(c, f) + 1 - W.re
        g = h0 - 2 * f0
        thW = iv_acos(W.re, steps=60)  # theta in [0, pi] with W = e^{+- i theta}
        F = profile_value_iv(thW)
        best = max(best, g)
        if g <= 0:
            continue
        n_pos += 1
        ok_ub &= not iv_gt(ivq(g) - F, 0)  # no certified violation of g <= max(0, branch)
        n_strict += iv_lt(ivq(g) - F, 0)
    check("S2.11 sample-based: random and near-witness U(1) six-tuples satisfy S_h - 2 S_f <= F(theta(W)) "
          "(Lean Profile.upper)", ok_ub, "%d exact tuples; %d with positive gap, none certified above F, %d certified strictly below F; "
          "max gap %s" % (n, n_pos, n_strict, fr_dec(best, 8)))
    # (g) word-only obstruction: F(pi - pi/N) > 2 - 2/N for odd N = 5..19, and the bound 2 - pi^2/N^2
    ok_ob = True
    vals = []
    for N in range(5, 21, 2):
        s = iv.cos(PI / (3 * N))
        v = 4 * s ** 3 + 6 * s - 8
        ok_ob &= iv_gt(v - ivq(2 - Fr(2, N)), 0)
        ok_ob &= iv_gt(v - (2 - PI ** 2 / N ** 2), 0)
        ok_ob &= iv_gt(ivq(Fr(2, N)) - PI ** 2 / N ** 2, 0)
        vals.append((N, v))
    check("S2.12 certified (iv): F(pi - pi/N) > 2 - 2/N for odd N = 5,7,...,19 (Lean Profile.word_only_obstruction)",
          ok_ob, "; ".join("N=%d: %s" % (N, iv_str(v, 10)) for N, v in vals[:3]) + " ...")
    # (h) the reduction identity (h0 - 2 f0)/4 = sum_i g_i cos r_i - 2 - chi g1 g2 g3 (Lean Profile.phase_score)
    ok_red = True
    for _ in range(10 if quick else 40):
        ps = [ivq(Fr(rng.randrange(-4000, 4001), 1000)) for _ in range(6)]
        a, b, c, d, e, f = ps
        gap, _w = u1_hex_iv(ps)
        xs, rs = [], []
        for p1, p2 in ((a - b, e - d), (c - d, a - f), (e - f, c - b)):
            xi, rho = (p1 + p2) / 2, (p1 - p2) / 2
            # reduce xi modulo pi into [-pi/2, pi/2], shifting rho by the same multiple of pi
            kk = 0
            while iv_gt(xi - kk * PI - PI / 2, 0):
                kk += 1
            while iv_lt(xi - kk * PI + PI / 2, 0):
                kk -= 1
            xs.append(xi - kk * PI)
            rs.append(rho + kk * PI)
        chi = iv.cos(rs[0] + rs[1] + rs[2])
        gs = [iv.cos(x) for x in xs]
        rhs = gs[0] * iv.cos(rs[0]) + gs[1] * iv.cos(rs[1]) + gs[2] * iv.cos(rs[2]) - 2 - chi * gs[0] * gs[1] * gs[2]
        ok_red &= iv_lt(abs(gap / 4 - rhs), Fr(1, 10 ** 40))
        ok_red &= iv_lt(abs(abs(chi) - 1), Fr(1, 10 ** 40))
    check("S2.14 sample-based (iv): (h0-2f0)/4 = sum g_i cos r_i - 2 - chi g1g2g3 with g_i = cos xi_i, "
          "|xi_i| <= pi/2, chi = cos(r1+r2+r3) = +-1 (Lean Profile.phase_score)", ok_red, "random rational phases")
    v5 = vals[0][1]
    check("S2.13 certified (iv): at N = 5 the value is 1.6123454009...",
          iv_gt(v5, Fr(16123454009, 10 ** 10)) and iv_lt(v5, Fr(16123454010, 10 ** 10)), iv_str(v5, 14))
    return dict(s_star=lo, theta_star=th, F23=F23)


# ===========================================================================
# S3. Singular and finite-step two-matrix family
# ===========================================================================
def family(X, U):
    """(X^{-1}, I, X, U, U, U)."""
    return (X.H(), GMat.eye(X.N), X, U, U, U)


def fam_data(X, U):
    N = X.N
    I = GMat.eye(N)
    Dl = X - I
    Gm = Dl * Dl.H()
    w = Dl.ns()
    v = Gm.ns()
    sig = N - U.retr()
    eps = Gm.dot(I - U)
    hq = hexq(family(X, U))
    P2 = 16 * hq["n0s"] * hq["n1s"] * hq["n2s"]
    return dict(w=w, v=v, sig=sig, eps=eps, r=hq["r"], P2=P2)


def quotient(energy, mass, total):
    return (energy / mass) ** 2 / total


def section_singular(quick):
    """Theorem 3: Phi_N = 1 for N <= 5, Phi_N > 1 for N >= 6, finite-step identities and bound."""
    rng = random.Random(41)
    n = 6 if quick else 25
    # (a) exact finite-step identities r = 2 eps - v, P^2 = 4 w^2 (2 sigma + w - eps)
    ok_id = True
    for N in (2, 3, 4, 5, 6):
        for _ in range(n // 2 + 1):
            X = random_unitary(N, rng, special=True)
            U = random_unitary(N, rng, special=True)
            dd = fam_data(X, U)
            ok_id &= dd["r"] == 2 * dd["eps"] - dd["v"]
            ok_id &= dd["P2"] == 4 * dd["w"] ** 2 * (2 * dd["sig"] + dd["w"] - dd["eps"])
    check("S3.1 sample-based: r = 2 eps - ||Gamma||^2 and P^2 = 4 w^2 (2 sigma + w - eps) for random exact "
          "SU(N) pairs, N = 2..6, without [X,U] = 0 (Lean Singular.shape_R, shape_P)", ok_id, "")
    # (b) finite-step bound: positive-part ratio <= 1 for N = 2..5 (Lean family_lub, finite_product)
    ok_fin = True
    worst = Fr(0)
    for N in (2, 3, 4, 5):
        for k in range(n):
            X = random_unitary(N, rng, special=True, near=(k % 2 == 0))
            U = random_unitary(N, rng, special=True)
            dd = fam_data(X, U)
            if dd["r"] > 0 and dd["P2"] > 0:
                rat = 2 * dd["r"] ** 2 / dd["P2"]
                ok_fin &= rat <= 1
                worst = max(worst, rat)
    check("S3.2 sample-based: finite-step positive-part ratio 2r^2/P^2 <= 1 = Phi_N for N = 2..5 "
          "(Lean Singular.family_lub, finite_phase)", ok_fin, "max ratio = %s" % fr_dec(worst, 12))
    # (c) Phi_N = 1 attained: alpha = (1,-1,0..), theta = (pi,-pi,0..)
    ok_end = True
    for N in range(2, 7):
        alpha = [1, -1] + [0] * (N - 2)
        loss = [Fr(2), Fr(2)] + [Fr(0)] * (N - 2)
        ok_end &= quotient(sum(l * a * a for l, a in zip(loss, alpha)), sum(a * a for a in alpha), sum(loss)) == 1
    check("S3.3 certified: quotient = 1 at alpha = (1,-1,0,..), theta = (pi,-pi,0,..) in every rank "
          "(Lean Singular.endpoint)", ok_end, "N = 2..6")
    # (d) scalar upper bound for N = 2..5: random rational alpha (trace 0), phases with prod = 1
    ok_sc = True
    worst = Fr(0)
    for N in (2, 3, 4, 5):
        for _ in range(4 * n):
            alpha = [Fr(rng.randrange(-9, 10), rng.randrange(1, 5)) for _ in range(N - 1)]
            alpha.append(-sum(alpha))
            lam = [unit_gauss(rng.randrange(2, 30), rng.randrange(8)) for _ in range(N - 1)]
            prod = C(Fr(1))
            for z in lam:
                prod = prod * z
            lam.append(prod.conj())
            loss = [1 - z.re for z in lam]
            m = sum(a * a for a in alpha)
            tot = sum(loss)
            if m > 0 and tot > 0:
                qv = quotient(sum(l * a * a for l, a in zip(loss, alpha)), m, tot)
                ok_sc &= qv <= 1
                worst = max(worst, qv)
    check("S3.4 sample-based: scalar quotient (sum d_i a_i^2)^2/((sum a_i^2)^2 sum d_i) <= 1 for N = 2..5 "
          "(Lean Singular.maximum)", ok_sc, "max = %s" % fr_dec(worst, 12))
    # (e) the polynomial certificate (4r-3a)(4r-3b) - r^2 = 3(5r^2 - 4r^3 + 3ab) with b = r^2 - a
    ok_cert = all((4 * r - 3 * a) * (4 * r - 3 * (r * r - a)) - r * r == 3 * (5 * r * r - 4 * r ** 3 + 3 * a * (r * r - a))
                  for r in (Fr(k, 7) for k in range(0, 12)) for a in (Fr(j, 5) for j in range(-3, 12)))
    check("S3.5 certified: (4r-3a)(4r-3b) - r^2 = 3(5r^2-4r^3+3ab) with b = r^2-a (identity, bidegree <= (3,2))",
          ok_cert, "Lean Singular.disc / quadratic")
    ok_bud = all(iv_lt(N * iv.cos(PI / N) - ivq(N - Fr(4, 5)), 0) for N in (2, 3, 4, 5))
    check("S3.6 certified (iv): n cos(pi/n) <= n - 4/5 for n = 2..5 (cosine budget; Lean Singular.budget)",
          ok_bud, "")
    # (f) rank-six witness: alpha = (5,-1,..,-1), theta = t alpha, cos t = 21/25
    def T5(x):
        return 16 * x ** 5 - 20 * x ** 3 + 5 * x

    ct = Fr(21, 25)
    loss = [1 - T5(ct)] + [1 - ct] * 5
    alpha = [5, -1, -1, -1, -1, -1]
    qv = quotient(sum(l * a * a for l, a in zip(loss, alpha)), sum(a * a for a in alpha), sum(loss))
    check("S3.7 certified: rank-6 witness losses 1-cos 5t = 19166884/9765625, 1-cos t = 4/25",
          loss[0] == Fr(19166884, 9765625) and loss[1] == Fr(4, 25), "")
    check("S3.8 certified: Phi_6 >= 439174075254/439117578125 = 1.000128660595... > 1 (Lean Singular.six_witness)",
          qv == Fr(439174075254, 439117578125) and qv > 1, "quotient = %s..." % fr_dec(qv, 19))
    # the same quotient from the matrices H = diag(alpha), U = diag(e^{i theta}) over Q[sqrt 46]
    rad = (Fr(46),)
    st = MQ(rad, {1: Fr(2, 25)})  # sin t = 2 sqrt46 / 25
    e1 = C(MQ.const(rad, ct), st)
    e5 = e1 ** 5
    Uent = [e5] + [e1.conj()] * 5
    U = SMat.diag(Uent)
    H = SMat.diag([C(MQ.const(rad, a)) for a in alpha])
    I6 = SMat.eye(6, MQ.const(rad, 1))
    energy = (H * H).dot(I6 - U)
    action = 6 - U.retr()
    detU = U.det()
    ok_mat = detU == C(MQ.const(rad, 1), MQ.const(rad, 0)) and U.is_unitary()
    ok_mat &= quotient(energy.rational(), Fr(H.ns().rational()), action.rational()) == qv
    check("S3.9 certified: the same value from <H^2, I-U>^2/(||H||^4 (N - Re tr U)) with U in SU(6) exact over "
          "Q[sqrt46] (Lean Singular.matrix_sup)", ok_mat, "")
    # padding: zeros in alpha and theta give the same quotient in every rank N >= 6
    ok_pad = all(quotient(sum(l * a * a for l, a in zip(loss + [0] * k, alpha + [0] * k)),
                          sum(a * a for a in alpha + [0] * k), sum(loss + [0] * k)) == qv for k in range(0, 8))
    check("S3.10 certified: zero padding preserves the witness quotient (N = 6..13) (Lean Singular.pad)", ok_pad, "")
    # (g) singular limit along a non-commuting near-identity curve (evidence for product_limit)
    ok_lim = True
    det_lim = []
    for N in (3, 4):
        Hrows = [[(Fr(0), Fr(0)) for _ in range(N)] for _ in range(N)]
        diag = [Fr(rng.randrange(-4, 5)) for _ in range(N - 1)]
        diag.append(-sum(diag))
        for i in range(N):
            Hrows[i][i] = (diag[i], Fr(0))
            for j in range(i + 1, N):
                re, im = Fr(rng.randrange(-3, 4)), Fr(rng.randrange(-3, 4))
                Hrows[i][j] = (re, im)
                Hrows[j][i] = (re, -im)
        H = GMat.from_fracs(Hrows)
        U = random_unitary(N, rng, special=True)
        I = GMat.eye(N)
        energy = (H * H).dot(I - U)
        lim = quotient(energy, H.ns(), N - U.retr())
        errs = []
        for tden in (100, 1000, 10000):
            iH = cscale(C(Fr(0), Fr(1, 2 * tden)), H)  # i t H / 2
            X = (I + iH) * ginv(I - iH)  # Cayley transform: exactly unitary
            dX = det3(X) if N == 3 else C(*X.det())
            X = X * gdiag([dX.conj()] + [C(Fr(1))] * (N - 1))  # exactly special unitary
            dd = fam_data(X, U)
            rat = 2 * dd["r"] ** 2 / dd["P2"]
            errs.append(abs(rat - lim))
        ok_lim &= errs[1] < errs[0] / 50 and errs[2] < errs[1] / 50
        det_lim.append((N, lim, errs))
    check("S3.11 sample-based: along exact SU(N) Cayley curves X_t = exp(itH) + O(t^3) with [H,U] != 0, "
          "2r^2/P^2 -> <H^2,I-U>^2/(||H||^4 S) with error O(t^2) (Lean Singular.product_limit)", ok_lim,
          "; ".join("N=%d: limit %s, errors %s" % (N, fr_dec(l, 8), ", ".join(fr_dec(e, 10) for e in es))
                    for N, l, es in det_lim))
    return dict(phi6=qv)


# ===========================================================================
# S4. Lattice: envelope floor, Z_6 monopole crystal, Z_2 crystal, 4D frustration
# ===========================================================================
def z6_link(x, mu):
    """n_mu(x) in Z/6 (units of pi/3): n_0 = (-1)^{x0}((x1 mod 2) - (-1)^{x1}(x2 mod 2)),
    n_1 = (-1)^{x0+x1}(x2 mod 2), n_2 = 0."""
    x0, x1, x2 = x[0] % 2, x[1] % 2, x[2] % 2
    s0 = 1 if x0 == 0 else -1
    s1 = 1 if x1 == 0 else -1
    if mu == 0:
        return (s0 * (x1 - s1 * x2)) % 6
    if mu == 1:
        return (s0 * s1 * x2) % 6
    return 0


Z2_TABLE = {  # Lean Sun.Envelope3D.z2Link: (x0,x1,x2,mu) -> 0 (+1) or 1 (-1)
    (0, 0, 0, 0): 0, (0, 0, 0, 1): 0, (0, 0, 0, 2): 0, (0, 0, 1, 0): 1, (0, 0, 1, 1): 0, (0, 0, 1, 2): 0,
    (0, 1, 0, 0): 1, (0, 1, 0, 1): 1, (0, 1, 0, 2): 0, (0, 1, 1, 0): 0, (0, 1, 1, 1): 0, (0, 1, 1, 2): 1,
    (1, 0, 0, 0): 1, (1, 0, 0, 1): 1, (1, 0, 0, 2): 0, (1, 0, 1, 0): 1, (1, 0, 1, 1): 1, (1, 0, 1, 2): 1,
    (1, 1, 0, 0): 1, (1, 1, 0, 1): 1, (1, 1, 0, 2): 0, (1, 1, 1, 0): 1, (1, 1, 1, 1): 0, (1, 1, 1, 2): 0}


def z2_link(x, mu):
    return 3 * Z2_TABLE[(x[0] % 2, x[1] % 2, x[2] % 2, mu)]  # -1 = w^3


def build_field(fn, L, d):
    return {(x, mu): fn(x, mu) for x in lattice_sites(L, d) for mu in range(d)}


def star_plaquettes(link, x, mu, L, d):
    """The 2(d-1) plaquette phases starting with the link e = (x, mu):
    x -mu-> x+mu -(s nu)-> -mu-> -(s nu)-> x."""
    out = []
    for nu in range(d):
        if nu == mu:
            continue
        for s in (1, -1):
            ph, end = path_phase(link, x, [(mu, 1), (nu, s), (mu, -1), (nu, -s)], L)
            assert end == x
            out.append((nu, s, ph))
    return out


def lattice_census(link, L, d):
    """Exact loop sums of an abelian Z_6 field: plaquettes, rectangles, chairs (as explicit
    six-cycles), cube equators, edge stars.  Costs are 1 - cos(k pi/3) (exact Fractions)."""
    sites = lattice_sites(L, d)
    V = len(sites)
    plaq_phases = []
    for x in sites:
        for mu in range(d):
            for nu in range(mu + 1, d):
                ph, end = path_phase(link, x, [(mu, 1), (nu, 1), (mu, -1), (nu, -1)], L)
                assert end == x
                plaq_phases.append(ph)
    Splaq = sum(1 - eis_cos6(p) for p in plaq_phases)
    m = 1 - Splaq / (Fr(d * (d - 1), 2) * V)
    # edge stars, rectangles and chairs (explicit six-cycles x -> x+s nu -> +mu -> -s nu -> +s' nu' -> -mu -> x)
    Rrect = Rchair = Fr(0)
    nrect = nchair = 0
    star_defect = Fr(0)
    eom_zero = True
    star_norm_sum = Fr(0)
    star_profiles = set()
    for x in sites:
        for mu in range(d):
            st = star_plaquettes(link, x, mu, L, d)
            Xe = (0, 0)
            for _, _, ph in st:
                u = EIS_POW[ph]
                Xe = (Xe[0] + u[0], Xe[1] + u[1])
            scal = eis_re(Xe)
            eom_zero &= eis_im(Xe).is_zero()  # anti-Hermitian part (D^*F)_e, exact in Q[sqrt3]
            star_defect += (scal - 2 * (d - 1) * m) ** 2
            star_norm_sum += scal ** 2
            star_profiles.add(tuple(sorted(ph for _, _, ph in st)))
            for i in range(len(st)):
                for j in range(i + 1, len(st)):
                    nu, s, _ = st[i]
                    nu2, s2, _ = st[j]
                    steps = [(nu, s), (mu, 1), (nu, -s), (nu2, s2), (mu, -1), (nu2, -s2)]
                    ph, end = path_phase(link, x, steps, L)
                    assert end == x
                    cost = 1 - eis_cos6(ph)
                    if nu == nu2:
                        Rrect += cost
                        nrect += 1
                    else:
                        Rchair += cost
                        nchair += 1
    # cube equators: four six-cycles avoiding an antipodal vertex pair
    Rhex = Fr(0)
    eq_phases = set()
    sf_cubes = Fr(0)
    sh_ok = True
    ncube = 0
    for x in sites:
        for (a, b, c) in itertools.combinations(range(d), 3):
            ax = (a, b, c)
            sf = Fr(0)
            for (p, q) in ((0, 1), (0, 2), (1, 2)):
                for base_shift in (0, 1):
                    y = shift(x, ax[3 - p - q], base_shift, L)
                    ph, _ = path_phase(link, y, [(ax[p], 1), (ax[q], 1), (ax[p], -1), (ax[q], -1)], L)
                    sf += 1 - eis_cos6(ph)
            sh = Fr(0)
            # equator avoiding the antipodal pair (v, v + (1,1,1)), v in {000,100,010,001} mod reflection:
            for v in ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)):
                # the six-cycle of {0,1}^3 minus {v, 1-v}: walk with steps flipping coords
                start = tuple(1 - v[i] if i == 0 else v[i] for i in range(3))  # neighbour of v
                cyc = _equator_steps(v)
                y = x
                for i in range(3):
                    y = shift(y, ax[i], start[i], L)
                steps = [(ax[i], s) for i, s in cyc]
                ph, end = path_phase(link, y, steps, L)
                assert end == y
                eq_phases.add(ph)
                sh += 1 - eis_cos6(ph)
            Rhex += sh
            sf_cubes += sf
            sh_ok &= 3 * sh <= 8 * sf and sh <= 8
            ncube += 1
    return dict(V=V, m=m, Splaq=Splaq, plaq_phases=set(plaq_phases), Rrect=Rrect, Rchair=Rchair,
                nrect=nrect, nchair=nchair, Rhex=Rhex, star_defect=star_defect, eom_zero=eom_zero,
                star_norm_sum=star_norm_sum, star_profiles=star_profiles, eq_phases=eq_phases,
                sf_cubes=sf_cubes, sh_ok=sh_ok, ncube=ncube)


def _equator_steps(v):
    """Signed axis steps of the equator of {0,1}^3 avoiding v and its antipode, starting at the
    neighbour of v across axis 0 (each step flips one coordinate)."""
    cur = [1 - v[0], v[1], v[2]]
    seq = [0, 1, 2, 0, 1, 2]
    # orient: after flipping axis 0 from v we are at cur; continue flipping axes 1,2,0,1,2,0
    order = [1, 0, 2, 1, 0, 2]  # alternate between distance 1 and distance 2 from v
    out = []
    for i in order:
        s = 1 if cur[i] == 0 else -1
        out.append((i, s))
        cur[i] = 1 - cur[i]
    del seq
    return out


def envelope_D(cen, d):
    """D_d / V = 2d(d-1)^2 (1-m^2) + 4 C(d,3) (1-m^3) - (Rrect + Rchair + Rhex)/V."""
    m, V = cen["m"], cen["V"]
    c3 = d * (d - 1) * (d - 2) // 6
    E = 2 * d * (d - 1) ** 2 * (1 - m ** 2) + 4 * c3 * (1 - m ** 3)
    return E - (cen["Rrect"] + cen["Rchair"] + cen["Rhex"]) / V


def monopole_charges(link, L):
    """DeGrand-Toussaint charges of the unit cubes (principal plaquette angles in (-pi, pi])."""
    def pv(k):
        k %= 6
        return k if k <= 3 else k - 6

    out = {}
    for x in lattice_sites(L, 3):
        tot = 0
        for (a, b, c) in ((0, 1, 2), (1, 2, 0), (2, 0, 1)):
            top, _ = path_phase(link, shift(x, c, 1, L), [(a, 1), (b, 1), (a, -1), (b, -1)], L)
            bot, _ = path_phase(link, x, [(a, 1), (b, 1), (a, -1), (b, -1)], L)
            tot += pv(top) - pv(bot)
        assert tot % 6 == 0
        out[x] = tot // 6
    return out


def section_envelope():
    """Theorem 4(a): g(m) = 4(1-m^3) - min(8, 16(1-m)) >= -9/2 on [-1,1], equality only at m = 1/2."""
    def g(m):
        return 4 * (1 - m ** 3) - min(Fr(8), 16 * (1 - m))

    ok_lo = all(Fr(1, 2) - 4 * m ** 3 >= 0 for m in (Fr(k, 64) for k in range(-64, 33)))
    ok_hi = all(-4 * m ** 3 + 16 * m - Fr(15, 2) == (2 * m - 1) * (-2 * m * m - m + Fr(15, 2))
                for m in (Fr(k, 11) for k in range(-11, 12)))
    ok_f2 = all(-2 * m * m - m + Fr(15, 2) > 0 for m in (Fr(k, 64) for k in range(32, 65)))
    grid = [g(Fr(k, 960)) for k in range(-960, 961)]
    check("S4.1 certified: m <= 1/2: g(m) + 9/2 = 1/2 - 4m^3 >= 0 (Lean Envelope3D.envelope_lower_bound)",
          ok_lo and all(4 * (1 - m ** 3) - 8 + Fr(9, 2) == Fr(1, 2) - 4 * m ** 3 for m in (Fr(1, 3), Fr(-1))), "")
    check("S4.2 certified: m >= 1/2: g(m) + 9/2 = (2m-1)(15/2 - m - 2m^2) >= 0 (cubic identity + positivity)",
          ok_hi and ok_f2, "")
    check("S4.3 certified: min over a 1921-point rational grid of [-1,1] is -9/2, attained only at m = 1/2 "
          "(Lean envelope_lower_bound_attained)", min(grid) == Fr(-9, 2) and grid.count(Fr(-9, 2)) == 1 and
          g(Fr(1, 2)) == Fr(-9, 2), "g(1/2) = %s" % g(Fr(1, 2)))
    ok_dim = all(Fr(c3) * g(m) >= Fr(-9, 2) * c3 for c3 in (1, 4, 10, 20) for m in (Fr(k, 8) for k in range(-8, 9)))
    check("S4.4 certified: C(d,3) g(m) >= -(9/2) C(d,3) for d = 3..6 (Lean envelope_lower_bound_dim)", ok_dim, "")
    return {}


def section_crystals(quick):
    """Theorem 4(b,c): exact lattice computations of the Z_6 and Z_2 crystals on (Z/4)^3 and (Z/8)^3."""
    out = {}
    Ls = (4,) if quick else (4, 8)
    for name, fn, m_exp, D_exp, Rrc_exp in (("Z6", z6_link, Fr(1, 2), Fr(-9, 2), Fr(18)),
                                            ("Z2", z2_link, Fr(0), Fr(-4), Fr(24))):
        for L in Ls:
            link = build_field(fn, L, 3)
            cen = lattice_census(link, L, 3)
            V = cen["V"]
            D = envelope_D(cen, 3)
            tag = "S4.%s.L%d" % (name, L)
            if name == "Z6":
                check("%s certified: every plaquette phase is +-pi/3 (Lean z6_all_plaquettes_pm_pi_over_3)" % tag,
                      cen["plaq_phases"] == {1, 5}, "phases (units pi/3) = %s" % sorted(cen["plaq_phases"]))
                check("%s certified: every edge star has two +pi/3 and two -pi/3 plaquettes (Lean z6_edge_star_balanced)"
                      % tag, cen["star_profiles"] == {(1, 1, 5, 5)}, "")
                check("%s certified: every cube equator has phase pi (Lean z6_all_equators_pi)" % tag,
                      cen["eq_phases"] == {3}, "")
                ch = monopole_charges(link, L)
                stag = all(ch[x] == (1 if (x[0] + x[1] + x[2]) % 2 == 0 else -1) for x in ch)
                check("%s certified: DeGrand-Toussaint charge of the cube at x is (-1)^{x0+x1+x2} "
                      "(staggered monopole-antimonopole crystal)" % tag, stag, "%d cubes" % len(ch))
            else:
                check("%s certified: plaquettes are +-1, each edge star has two +1 and two -1 "
                      "(Lean z2_edge_star_balanced)" % tag,
                      cen["plaq_phases"] <= {0, 3} and cen["star_profiles"] == {(0, 0, 3, 3)}, "")
                check("%s certified: every cube equator equals -1 (Lean z2_all_equators_neg_one)" % tag,
                      cen["eq_phases"] == {3}, "")
            check("%s certified: mean plaquette cosine m = %s" % (tag, m_exp), cen["m"] == m_exp, "m = %s" % cen["m"])
            check("%s certified: zero scalar star defect sum_e (sum_a c_ea - 2(d-1)m)^2 = 0 and zero EoM current "
                  "(Im X_e = 0 exactly in Q[sqrt3])" % tag, cen["star_defect"] == 0 and cen["eom_zero"], "")
            check("%s certified: loop counts per site: %d rectangles, %d chairs (= d(d-1), 2d(d-1)(d-2))"
                  % (tag, cen["nrect"] // V, cen["nchair"] // V),
                  cen["nrect"] == 6 * V and cen["nchair"] == 12 * V, "V = %d" % V)
            Rrc = (cen["Rrect"] + cen["Rchair"]) / V
            check("%s certified: (R_rect + R_chair)/V = %s from explicit six-cycles; equals the edge-star "
                  "envelope 2d(d-1)^2(1-m^2) - (1/2V) sum_e |X_e|^2 terms" % (tag, Rrc_exp),
                  Rrc == Rrc_exp and Rrc == 8 * 3 - cen["star_norm_sum"] / (2 * V) and
                  Rrc == 24 * (1 - cen["m"] ** 2), "R_rc/V = %s" % Rrc)
            check("%s certified: R_hex/V = 8 and 3 S_h <= 8 S_f, S_h <= 8 in every cube" % tag,
                  cen["Rhex"] / V == 8 and cen["sh_ok"], "R_hex/V = %s" % (cen["Rhex"] / V))
            check("%s certified: D_3/V = %s exactly (Lean %s)" % (tag, D_exp,
                  "z6_monopole_crystal_D3_eq" if name == "Z6" else "z2_crystal_D3_eq"),
                  D == D_exp, "D_3/V = %s" % D)
            if name == "Z6":
                check("%s certified: the floor is saturated: g(m) = 4(1-m^3) - min(8, 16(1-m)) = -9/2 = D_3/V" % tag,
                      D == 4 * (1 - cen["m"] ** 3) - min(Fr(8), 16 * (1 - cen["m"])), "")
            if L >= 7:
                tr4, tr6 = adjacency_powers_trace(link, L, 3)
                free = {(x, mu): 0 for (x, mu) in link}
                f4, f6 = adjacency_powers_trace(free, L, 3)
                d4, d6 = f4 - tr4, f6 - tr6
                m_sp = 1 - Fr(d4, 4 * 3 * 2 * V)
                D_sp = 24 * (1 - m_sp ** 2) + 4 * (1 - m_sp ** 3) - Fr(d6 - 30 * d4, 12) / V
                check("%s certified (spectral, L = %d >= 7): d_4 = 8 S_plaq, (d_6 - 30 d_4)/12 = R_rect+R_chair+R_hex, "
                      "and D_3/V = %s from (d_4, d_6) alone" % (tag, L, D_exp),
                      d4 == 8 * cen["Splaq"] and Fr(d6 - 30 * d4, 12) == cen["Rrect"] + cen["Rchair"] + cen["Rhex"]
                      and D_sp == D_exp and m_sp == m_exp,
                      "d_4 = %d, d_6 = %d, V = %d" % (d4, d6, V))
            out[(name, L)] = D
    # SU(2k) embedding of the Z_6 crystal: U = diag(w^n I_k, w^-n I_k), checked on (Z/4)^3
    L = 4
    link = build_field(z6_link, L, 3)
    for k in (1, 2):
        def emb(n):
            u = EIS_POW[n % 6]
            ub = EIS_POW[(-n) % 6]
            ce = C(MQ.const(SQ3, eis_re(u)), eis_im(u))
            cb = C(MQ.const(SQ3, eis_re(ub)), eis_im(ub))
            return SMat.diag([ce] * k + [cb] * k)

        ok = True
        N = 2 * k
        one = C(MQ.const(SQ3, 1), MQ.const(SQ3, 0))
        for x in lattice_sites(L, 3)[:16]:
            for mu in range(3):
                Xe = SMat(N, {})
                for nu in range(3):
                    if nu == mu:
                        continue
                    for s in (1, -1):
                        steps = [(mu, 1), (nu, s), (mu, -1), (nu, -s)]
                        y, M = x, SMat.eye(N, MQ.const(SQ3, 1))
                        for ax, sg in steps:
                            if sg > 0:
                                M = M * emb(link[(y, ax)])
                                y = shift(y, ax, 1, L)
                            else:
                                y = shift(y, ax, -1, L)
                                M = M * emb(-link[(y, ax)])
                        ok &= M.is_unitary() and M.det() == one
                        ok &= (1 - M.retr() / N) == MQ.const(SQ3, Fr(1, 2))
                        Xe = Xe + M
                # X_e = (sum c) I exactly: anti-Hermitian part D^*F = 0 and traceless Hermitian part H_e = 0
                ok &= Xe == SMat.eye(N, MQ.const(SQ3, 2))
        check("S4.SU(%d) certified: in the SU(%d) embedding diag(w^n I_%d, w^-n I_%d) every star plaquette has "
              "normalised cost 1/2 and X_e = 2 I exactly (D^*F = 0, H_e = 0)" % (N, N, k, k), ok,
              "16 sites x 3 axes, exact over Q[sqrt3]")
    return out


def section_random_lattice(quick):
    """Sample-based evidence: random exact U(1) fields on (Z/7)^3 satisfy D_3/V >= -9/2, the edge-star
    identity of the companion paper, 3 S_h <= 8 S_f per cube, and sum_cubes S_f = 2(d-2) S_plaq."""
    rng = random.Random(99)
    d = 3
    fields = [(4, "perturbed Z6 crystal")] + ([(5, "random")] if quick else [(7, "random"), (7, "random")])
    ok = True
    vals = []
    for L, kind in fields:
        link = {}
        for x in lattice_sites(L, d):
            for mu in range(d):
                if kind == "random":
                    link[(x, mu)] = unit_gauss(rng.randrange(2, 12), rng.randrange(8))
                else:  # exact units close to w^{n_mu(x)}
                    link[(x, mu)] = near_w(rng) ** z6_link(x, mu)
        cen = _census_gauss(link, L, d)
        D = cen["D"]
        ok &= D >= Fr(-9, 2) and cen["sh_ok"] and cen["sf_cubes"] == 2 * (d - 2) * cen["Splaq"]
        ok &= cen["edge_star_ok"]
        vals.append(D)
    check("S4.R sample-based: exact U(1) fields (perturbed Z6 crystal on (Z/4)^3, random on (Z/L)^3): "
          "D_3/V >= -9/2, edge-star identity, 3S_h <= 8S_f, sum_cubes S_f = 2(d-2) S_plaq", ok,
          "; ".join("%s L=%d: D_3/V = %s" % (k, L, fr_dec(v, 6)) for (L, k), v in zip(fields, vals)))
    return {}


def _path_gauss(link, x, steps, L):
    acc = C(Fr(1))
    for mu, s in steps:
        if s > 0:
            acc = acc * link[(x, mu)]
            x = shift(x, mu, 1, L)
        else:
            x = shift(x, mu, -1, L)
            acc = acc * link[(x, mu)].conj()
    return acc, x


def _census_gauss(link, L, d):
    sites = lattice_sites(L, d)
    V = len(sites)
    Splaq = Fr(0)
    for x in sites:
        for mu in range(d):
            for nu in range(mu + 1, d):
                p, _ = _path_gauss(link, x, [(mu, 1), (nu, 1), (mu, -1), (nu, -1)], L)
                Splaq += 1 - p.re
    m = 1 - Splaq / (Fr(d * (d - 1), 2) * V)
    Rrc = Fr(0)
    env = Fr(0)
    for x in sites:
        for mu in range(d):
            st = []
            for nu in range(d):
                if nu == mu:
                    continue
                for s in (1, -1):
                    p, _ = _path_gauss(link, x, [(mu, 1), (nu, s), (mu, -1), (nu, -s)], L)
                    st.append((nu, s, p))
            Xe = C(Fr(0))
            for _, _, p in st:
                Xe = Xe + p
            env += 2 * (d - 1) ** 2 - Xe.abs2() / 2
            for i in range(len(st)):
                for j in range(i + 1, len(st)):
                    nu, s, _ = st[i]
                    nu2, s2, _ = st[j]
                    p, end = _path_gauss(link, x, [(nu, s), (mu, 1), (nu, -s), (nu2, s2), (mu, -1), (nu2, -s2)], L)
                    Rrc += 1 - p.re
    Rhex = Fr(0)
    sf_cubes = Fr(0)
    sh_ok = True
    for x in sites:
        for ax in itertools.combinations(range(d), 3):
            sf = Fr(0)
            for (p_, q_) in ((0, 1), (0, 2), (1, 2)):
                for bs in (0, 1):
                    y = shift(x, ax[3 - p_ - q_], bs, L)
                    pl, _ = _path_gauss(link, y, [(ax[p_], 1), (ax[q_], 1), (ax[p_], -1), (ax[q_], -1)], L)
                    sf += 1 - pl.re
            sh = Fr(0)
            for v in ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)):
                start = (1 - v[0], v[1], v[2])
                y = x
                for i in range(3):
                    y = shift(y, ax[i], start[i], L)
                p, _ = _path_gauss(link, y, [(ax[i], s) for i, s in _equator_steps(v)], L)
                sh += 1 - p.re
            Rhex += sh
            sf_cubes += sf
            sh_ok &= 3 * sh <= 8 * sf and sh <= 8
    c3 = d * (d - 1) * (d - 2) // 6
    D = 2 * d * (d - 1) ** 2 * (1 - m ** 2) + 4 * c3 * (1 - m ** 3) - (Rrc + Rhex) / V
    return dict(D=D, sh_ok=sh_ok, sf_cubes=sf_cubes, Splaq=Splaq, edge_star_ok=(env == Rrc), m=m)


def section_frustration():
    """Theorem 4(d): no s in {+-1}^6 has |s_jk - s_ik + s_ij| = 3 on all four 3-subsets of {0,1,2,3};
    and the 4D constant Z_2 flux of the companion paper (D_4/V = -448/27) on (Z/4)^4."""
    pairs = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    sols = 0
    best = 0
    for bits in itertools.product((1, -1), repeat=6):
        s = dict(zip(pairs, bits))
        sat = 0
        for (i, j, k) in itertools.combinations(range(4), 3):
            if abs(s[(j, k)] - s[(i, k)] + s[(i, j)]) == 3:
                sat += 1
        best = max(best, sat)
        if sat == 4:
            sols += 1
    check("S4.F certified: exhaustive check of all 2^6 = 64 sign assignments: none saturates all four 3-cubes "
          "(Lean Envelope3D.frustration_4d_abelian)", sols == 0, "max number of saturated 3-cubes = %d" % best)
    check("S4.F2 certified: at most 2 of the 4 three-cubes can be saturated simultaneously (and 2 occurs)",
          best == 2, "")
    # corner identity: the equator of the cube at x in axes a<b<c avoiding x and x+ea+eb+ec has phase
    # p_bc(x) - p_ac(x) + p_ab(x), the signed sum of the three corner plaquettes (Stokes)
    rng = random.Random(11)
    L4 = 3
    rl = {(x, mu): rng.randrange(6) for x in lattice_sites(L4, 4) for mu in range(4)}

    def plq(x, a, b):
        return path_phase(rl, x, [(a, 1), (b, 1), (a, -1), (b, -1)], L4)[0]

    ok_c = True
    for x in lattice_sites(L4, 4):
        for ax in itertools.combinations(range(4), 3):
            a, b, c = ax
            y = shift(x, a, 1, L4)
            ph, end = path_phase(rl, y, [(ax[i], sg) for i, sg in _equator_steps((0, 0, 0))], L4)
            ok_c &= end == y and ph == (plq(x, b, c) - plq(x, a, c) + plq(x, a, b)) % 6
    check("S4.F0 sample-based: corner identity  equator(x; a<b<c) = p_bc(x) - p_ac(x) + p_ab(x)  (mod 2pi) "
          "on a random Z_6 field on (Z/3)^4", ok_c, "%d sites x 4 cubes" % len(lattice_sites(L4, 4)))
    # companion 4D reference value: U_1(x) = (-1)^{x0}, U_3(x) = (-1)^{x2}
    L, d = 4, 4
    link = {(x, mu): (3 * (x[0] % 2) if mu == 1 else (3 * (x[2] % 2) if mu == 3 else 0))
            for x in lattice_sites(L, d) for mu in range(d)}
    cen = lattice_census(link, L, d)
    D4 = envelope_D(cen, d)
    check("S4.F3 certified: companion 4D constant Z_2 flux through planes 01, 23: m = 1/3, D_4/V = -448/27 > -18",
          cen["m"] == Fr(1, 3) and D4 == Fr(-448, 27) and D4 > -18, "D_4/V = %s" % D4)
    return dict(D4=D4)


SECTIONS = [
    ("S1 QCD SU(3) gap", section_qcd, True),
    ("S2 U(1) profile", section_profile, True),
    ("S3 singular/finite", section_singular, True),
    ("S4a envelope bound", section_envelope, False),
    ("S4b crystals", section_crystals, True),
    ("S4c random lattice", section_random_lattice, True),
    ("S4d 4D frustration", section_frustration, False),
]


def main(argv):
    global QUIET
    quick = "--quick" in argv
    t0 = time.perf_counter_ns()
    print("=== zero-float verifier, paper-m4-qcd-gap-phase (quick=%s, iv.dps=%d) ===" % (quick, iv.dps), flush=True)
    aud = section_ast()
    values = {}
    for label, fn, takes_quick in SECTIONS:
        ts = time.perf_counter_ns()
        try:
            values[label] = fn(quick) if takes_quick else fn()
        except Exception as exc:  # a crash is a failed check, never a silent pass
            check("%s: section ran without exception" % label, False, repr(exc))
        print("[time] %-24s %8d ms" % (label, (time.perf_counter_ns() - ts) // 1000000), flush=True)
    print("--- key values ---")
    v = values.get("S2 U(1) profile")
    if v:
        print("s_*      = %s..." % fr_dec(v["s_star"], 16))
        print("theta_*  in %s" % iv_str(v["theta_star"], 16))
        print("F(2pi/3) in %s" % iv_str(v["F23"], 16))
    v = values.get("S3 singular/finite")
    if v:
        print("Phi_6 >= %s = %s..." % (v["phi6"], fr_dec(v["phi6"], 19)))
    v = values.get("S4b crystals")
    if v:
        for k in sorted(v):
            print("D_3/V (%s crystal, L=%d) = %s" % (k[0], k[1], v[k]))
    npass = sum(ok for _, ok, _ in RESULTS)
    ntot = len(RESULTS)
    for name, ok, det in RESULTS:
        if not ok:
            print("FAILED:", name, det)
    print("%d/%d checks PASS" % (npass, ntot))
    print("AST=(%d,%d,%d)" % aud)
    print("runtime %d ms" % ((time.perf_counter_ns() - t0) // 1000000))
    return 0 if npass == ntot and aud == (0, 0, 0) else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
