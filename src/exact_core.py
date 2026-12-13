"""Exact arithmetic core for the zero-float verifier of the package
"paper-m4-qcd-gap-phase" (M4 paper #3).

The number systems MQ, C, SMat, GMat and the exact random-unitary generator are taken
over unchanged from the verified core of the companion package (ARR-2026-211HGS5FG89JF8SQ);
this file adds exact 3x3 adjugates and determinants of Gaussian-rational matrices,
exact inverses, the Eisenstein integers Z[w] (w = exp(i pi/3)) used for Z_6 lattice fields,
and an exact sparse covariant adjacency operator over Z[w].

Zero-float semantics
--------------------
Nothing in this module creates a Python float or complex.  The number systems are

  * ``int`` and ``fractions.Fraction``;
  * ``MQ``: a formal multiquadratic ring Q[s_1..s_k]/(s_i^2 - r_i) with rational r_i >= 0.
    An identity proved in MQ holds for *every* real specialisation s_i = sqrt(r_i),
    because evaluation is a ring homomorphism.  (Formal *inequalities* are never read
    off MQ; signs are certified separately by exact rational or interval arguments.)
  * ``C``: complex numbers x + i y with x, y in any of the commutative rings above
    (or in mpmath ``iv`` intervals, for enclosures of transcendental quantities);
  * ``GMat``: N x N Gaussian-rational matrices stored as Gaussian-integer entries over one
    positive integer denominator (fast exact matrix arithmetic for random unitaries);
  * ``SMat``: sparse N x N matrices with ``C`` entries over an arbitrary ring
    (block / diagonal matrices over MQ or over ``iv``).
  * ``mpmath.iv`` with ``iv.dps = 55`` (outward rounded interval arithmetic) is used only
    to certify signs of explicit transcendental or algebraic reals.  Intervals are built
    from rationals (``ivq``) and their end points are converted back to *exact* Fractions
    (``iv_bounds``) before any comparison with a rational.

Both matrix classes expose the same small interface, so the raw hexagon quantities of
the paper are computed by one generic routine for every number system:
``X * Y``, ``X + Y``, ``X - Y``, ``k * X`` (k rational), ``X.H()`` (adjoint),
``X.dot(Y)`` = Re tr(X Y^*), ``X.ns()`` = Re tr(X X^*), ``X.retr()`` = Re tr X, ``X.N``.
"""
from fractions import Fraction as Fr

import mpmath
from mpmath import iv

iv.dps = 55


# ---------------------------------------------------------------------------
# integers and intervals
# ---------------------------------------------------------------------------
def igcd(a, b):
    a, b = abs(a), abs(b)
    while b:
        a, b = b, a % b
    return a


def ilcm(a, b):
    return a // igcd(a, b) * b


def isqrt_exact(n):
    """Exact integer square root of n, or None if n is not a perfect square."""
    if n < 0:
        return None
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) // 2)
    while True:
        y = (x + n // x) // 2
        if y >= x:
            break
        x = y
    return x if x * x == n else None


def ivq(q):
    """Exact rational -> tight mpmath interval (outward rounded)."""
    q = Fr(q)
    return iv.mpf(q.numerator) / q.denominator


def _mpf_to_fr(t):
    sign, man, exp, _bc = t
    if man == 0:
        if exp != 0:  # special value (inf / nan) in mpmath's encoding
            raise ValueError("non-finite interval end point")
        return Fr(0)
    v = Fr(man) * (Fr(2) ** exp)
    return -v if sign else v


def iv_bounds(x):
    """Exact Fraction end points (lo, hi) of an mpmath interval."""
    x = iv.mpf(x) if not hasattr(x, "_mpi_") else x
    lo, hi = x._mpi_
    return _mpf_to_fr(lo), _mpf_to_fr(hi)


def iv_gt(x, q):
    """Certified: every point of the interval x is > the rational q."""
    return iv_bounds(x)[0] > Fr(q)


def iv_lt(x, q):
    return iv_bounds(x)[1] < Fr(q)


def iv_contains(x, q):
    lo, hi = iv_bounds(x)
    return lo <= Fr(q) <= hi


def iv_overlap(x, y):
    a, b = iv_bounds(x)
    c, d = iv_bounds(y)
    return max(a, c) <= min(b, d)


def iv_str(x, n=20):
    return mpmath.iv.nstr(x, n)


def fr_dec(q, digits=20):
    """Exact decimal expansion of a Fraction, truncated (not rounded) to `digits` places,
    computed by integer arithmetic only."""
    q = Fr(q)
    sign = "-" if q < 0 else ""
    q = abs(q)
    ip = q.numerator // q.denominator
    rest = q - ip
    frac = (rest.numerator * 10 ** digits) // rest.denominator
    return "%s%d.%0*d" % (sign, ip, digits, frac)


# ---------------------------------------------------------------------------
# Formal multiquadratic ring  Q[s_1..s_k] / (s_i^2 - r_i)
# ---------------------------------------------------------------------------
_SQ_CACHE = {}


def _rational_sqrts(rad):
    """For each radicand that is the square of a rational, its non-negative root, else None.
    Folding such generators keeps the formal ring reduced (e.g. sqrt(1-u) at u = 1)."""
    if rad not in _SQ_CACHE:
        out = []
        for r in rad:
            a, b = isqrt_exact(r.numerator), isqrt_exact(r.denominator)
            out.append(Fr(a, b) if (a is not None and b is not None) else None)
        _SQ_CACHE[rad] = tuple(out)
    return _SQ_CACHE[rad]


class MQ:
    """Element of Q[s_1,...,s_k]/(s_i^2 - r_i), stored as {bitmask: Fraction}."""

    __slots__ = ("rad", "c")
    __hash__ = None

    def __init__(self, rad, c=None):
        self.rad = tuple(Fr(r) for r in rad)
        sq = _rational_sqrts(self.rad)
        out = {}
        for m, v in (c or {}).items():
            v = Fr(v)
            for i, q in enumerate(sq):
                if q is not None and (m >> i) & 1:
                    v *= q
                    m ^= 1 << i
            out[m] = out.get(m, 0) + v
        self.c = {m: v for m, v in out.items() if v != 0}

    @staticmethod
    def const(rad, q):
        return MQ(rad, {0: Fr(q)})

    @staticmethod
    def gen(rad, i):
        return MQ(rad, {1 << i: Fr(1)})

    def _co(self, o):
        return o if isinstance(o, MQ) else MQ(self.rad, {0: Fr(o)})

    def __add__(self, o):
        o = self._co(o)
        c = dict(self.c)
        for m, v in o.c.items():
            c[m] = c.get(m, 0) + v
        return MQ(self.rad, c)

    __radd__ = __add__

    def __neg__(self):
        return MQ(self.rad, {m: -v for m, v in self.c.items()})

    def __sub__(self, o):
        return self + (-self._co(o))

    def __rsub__(self, o):
        return self._co(o) - self

    def __mul__(self, o):
        o = self._co(o)
        c = {}
        for m1, v1 in self.c.items():
            for m2, v2 in o.c.items():
                f = v1 * v2
                both, i = m1 & m2, 0
                while both:
                    if both & 1:
                        f *= self.rad[i]
                    both >>= 1
                    i += 1
                m = m1 ^ m2
                c[m] = c.get(m, 0) + f
        return MQ(self.rad, c)

    __rmul__ = __mul__

    def __truediv__(self, q):
        assert not isinstance(q, MQ), "division only by rationals"
        return self * (Fr(1) / Fr(q))

    def is_zero(self):
        return not self.c

    def __eq__(self, o):
        return (self - self._co(o)).is_zero()

    def is_rational(self):
        return set(self.c) <= {0}

    def rational(self):
        assert self.is_rational(), self.c
        return self.c.get(0, Fr(0))

    def to_iv(self):
        s = [iv.sqrt(ivq(r)) for r in self.rad]
        tot = iv.mpf(0)
        for m, v in self.c.items():
            t = ivq(v)
            for i in range(len(self.rad)):
                if (m >> i) & 1:
                    t = t * s[i]
            tot = tot + t
        return tot

    def __repr__(self):
        return "MQ(%r)" % self.c


def is0(x):
    """Exact zero test for int / Fraction / MQ (never True for an interval)."""
    if isinstance(x, (int, Fr)):
        return x == 0
    if isinstance(x, MQ):
        return x.is_zero()
    return False


# ---------------------------------------------------------------------------
# Complex numbers over an arbitrary commutative ring
# ---------------------------------------------------------------------------
class C:
    __slots__ = ("re", "im")
    __hash__ = None

    def __init__(self, re, im=0):
        self.re, self.im = re, im

    def _co(self, o):
        return o if isinstance(o, C) else C(o, 0)

    def __add__(self, o):
        o = self._co(o)
        return C(self.re + o.re, self.im + o.im)

    __radd__ = __add__

    def __neg__(self):
        return C(-self.re, -self.im)

    def __sub__(self, o):
        o = self._co(o)
        return C(self.re - o.re, self.im - o.im)

    def __rsub__(self, o):
        return self._co(o) - self

    def __mul__(self, o):
        if not isinstance(o, C):
            return C(self.re * o, self.im * o)
        return C(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    __rmul__ = __mul__

    def conj(self):
        return C(self.re, -self.im)

    def abs2(self):
        return self.re * self.re + self.im * self.im

    def is_zero(self):
        return is0(self.re) and is0(self.im)

    def __eq__(self, o):
        return (self - self._co(o)).is_zero()

    def __pow__(self, k):
        assert isinstance(k, int)
        if k < 0:
            return self.conj() ** (-k)  # only used for unimodular numbers
        out, base = C(1, 0), self
        while k:
            if k & 1:
                out = out * base
            base = base * base
            k >>= 1
        return out

    def __repr__(self):
        return "C(%r, %r)" % (self.re, self.im)


# ---------------------------------------------------------------------------
# Sparse matrices with C entries (block / diagonal matrices over MQ or iv)
# ---------------------------------------------------------------------------
class SMat:
    __slots__ = ("N", "e")

    def __init__(self, N, ent):
        self.N = N
        self.e = {k: (v if isinstance(v, C) else C(v, 0)) for k, v in ent.items()}
        self.e = {k: v for k, v in self.e.items() if not v.is_zero()}

    @staticmethod
    def eye(N, one=1):
        return SMat(N, {(i, i): C(one, 0) for i in range(N)})

    @staticmethod
    def diag(entries):
        return SMat(len(entries), {(i, i): x for i, x in enumerate(entries)})

    @staticmethod
    def dense(rows):
        return SMat(len(rows), {(i, j): x for i, r in enumerate(rows) for j, x in enumerate(r)})

    @staticmethod
    def blockdiag(blocks):
        N, ent, off = sum(b.N for b in blocks), {}, 0
        for b in blocks:
            for (i, j), v in b.e.items():
                ent[(i + off, j + off)] = v
            off += b.N
        return SMat(N, ent)

    def __mul__(self, o):
        if not isinstance(o, SMat):
            return SMat(self.N, {k: v * o for k, v in self.e.items()})
        rows = {}
        for (k, j), y in o.e.items():
            rows.setdefault(k, []).append((j, y))
        out = {}
        for (i, k), x in self.e.items():
            for j, y in rows.get(k, ()):
                p = x * y
                out[(i, j)] = out[(i, j)] + p if (i, j) in out else p
        return SMat(self.N, out)

    def __rmul__(self, s):
        return SMat(self.N, {k: v * s for k, v in self.e.items()})

    def __add__(self, o):
        out = dict(self.e)
        for k, v in o.e.items():
            out[k] = out[k] + v if k in out else v
        return SMat(self.N, out)

    def __neg__(self):
        return SMat(self.N, {k: -v for k, v in self.e.items()})

    def __sub__(self, o):
        return self + (-o)

    def H(self):
        return SMat(self.N, {(j, i): v.conj() for (i, j), v in self.e.items()})

    def dot(self, o):
        """Re tr(X Y^*) = Re sum_ij X_ij conj(Y_ij)."""
        tot = 0
        for k, x in self.e.items():
            y = o.e.get(k)
            if y is not None:
                tot = tot + (x.re * y.re + x.im * y.im)
        return tot

    def ns(self):
        return self.dot(self)

    def retr(self):
        tot = 0
        for i in range(self.N):
            x = self.e.get((i, i))
            if x is not None:
                tot = tot + x.re
        return tot

    def is_zero(self):
        return not self.e

    def __eq__(self, o):
        return (self - o).is_zero()

    __hash__ = None

    def is_unitary(self):
        return self * self.H() == SMat.eye(self.N) and self.H() * self == SMat.eye(self.N)

    def det(self):
        """Exact determinant by sparse Laplace expansion along rows (memoised on the set of
        used columns); efficient for block-diagonal matrices with small blocks."""
        rows = {}
        for (i, j), v in self.e.items():
            rows.setdefault(i, []).append((j, v))
        memo = {}

        def rec(i, used):
            if i == self.N:
                return C(1, 0)
            key = (i, used)
            if key in memo:
                return memo[key]
            tot = C(0, 0)
            for j, v in rows.get(i, ()):
                if (used >> j) & 1:
                    continue
                # position of column j among the still unused columns
                pos = j - bin(used & ((1 << j) - 1)).count("1")
                sgn = -1 if pos % 2 else 1
                sub = rec(i + 1, used | (1 << j))
                tot = tot + v * sub * sgn
            memo[key] = tot
            return tot

        return rec(0, 0)


# ---------------------------------------------------------------------------
# Gaussian-rational dense matrices: Gaussian-integer entries over one denominator
# ---------------------------------------------------------------------------
class GMat:
    """Exact N x N matrix M / den with M a list of rows of (re, im) integer pairs."""

    __slots__ = ("N", "M", "den")

    def __init__(self, M, den=1):
        self.N = len(M)
        self.M = [list(r) for r in M]
        self.den = den

    @staticmethod
    def eye(N):
        return GMat([[(1 if i == j else 0, 0) for j in range(N)] for i in range(N)], 1)

    @staticmethod
    def from_fracs(rows):
        """Rows of (Fraction re, Fraction im) -> GMat with the least common denominator."""
        den = 1
        for r in rows:
            for x, y in r:
                den = ilcm(den, Fr(x).denominator)
                den = ilcm(den, Fr(y).denominator)
        M = [[(int(Fr(x) * den), int(Fr(y) * den)) for x, y in r] for r in rows]
        return GMat(M, den)

    def to_fracs(self):
        d = self.den
        return [[(Fr(x, d), Fr(y, d)) for x, y in r] for r in self.M]

    def __mul__(self, o):
        if not isinstance(o, GMat):
            return Fr(o) * self
        N, A, B = self.N, self.M, o.M
        out = []
        for i in range(N):
            Ai = A[i]
            row = []
            for j in range(N):
                re = im = 0
                for t in range(N):
                    ar, ai = Ai[t]
                    br, bi = B[t][j]
                    re += ar * br - ai * bi
                    im += ar * bi + ai * br
                row.append((re, im))
            out.append(row)
        return GMat(out, self.den * o.den)

    def __rmul__(self, s):
        s = Fr(s)
        p, q = s.numerator, s.denominator
        return GMat([[(p * x, p * y) for x, y in r] for r in self.M], self.den * q)

    def _lift(self, d):
        f = d // self.den
        return [[(f * x, f * y) for x, y in r] for r in self.M]

    def __add__(self, o):
        d = ilcm(self.den, o.den)
        A, B = self._lift(d), o._lift(d)
        return GMat([[(a[0] + b[0], a[1] + b[1]) for a, b in zip(r, s)] for r, s in zip(A, B)], d)

    def __neg__(self):
        return GMat([[(-x, -y) for x, y in r] for r in self.M], self.den)

    def __sub__(self, o):
        return self + (-o)

    def H(self):
        N = self.N
        return GMat([[(self.M[j][i][0], -self.M[j][i][1]) for j in range(N)] for i in range(N)],
                    self.den)

    def dot(self, o):
        s = 0
        for r1, r2 in zip(self.M, o.M):
            for (a, b), (c, d) in zip(r1, r2):
                s += a * c + b * d
        return Fr(s, self.den * o.den)

    def ns(self):
        return self.dot(self)

    def retr(self):
        return Fr(sum(self.M[i][i][0] for i in range(self.N)), self.den)

    def __eq__(self, o):
        return (self - o).ns() == 0

    __hash__ = None

    def is_unitary(self):
        I = GMat.eye(self.N)
        return self * self.H() == I and self.H() * self == I

    def det(self):
        """Exact determinant (Gaussian elimination over Q(i)); returns (re, im) Fractions."""
        A = [[C(x, y) for x, y in r] for r in self.to_fracs()]
        N, det = self.N, C(Fr(1), Fr(0))
        for col in range(N):
            piv = next((r for r in range(col, N) if not A[r][col].is_zero()), None)
            if piv is None:
                return (Fr(0), Fr(0))
            if piv != col:
                A[col], A[piv] = A[piv], A[col]
                det = -det
            p = A[col][col]
            n2 = p.abs2()
            pinv = C(p.re / n2, -p.im / n2)
            det = det * p
            for r in range(col + 1, N):
                if A[r][col].is_zero():
                    continue
                fct = A[r][col] * pinv
                A[r] = [A[r][k] - fct * A[col][k] for k in range(N)]
        return (Fr(det.re), Fr(det.im))


# ---------------------------------------------------------------------------
# exact random unitaries (products of Gaussian-rational phases and Givens rotations)
# ---------------------------------------------------------------------------
GAUSS5 = [(3, 4), (3, -4), (-3, 4), (-3, -4), (4, 3), (4, -3), (-4, 3), (-4, -3),
          (5, 0), (-5, 0), (0, 5), (0, -5)]


def pyth(m):
    """Primitive Pythagorean point ((m^2-1), 2m) / (m^2+1) on the unit circle."""
    return (m * m - 1, 2 * m, m * m + 1)


def _factor(N, rng, special, near):
    """One exact unitary factor with integer entries over a single denominator s.
    near=True uses Pythagorean points close to 1 (small rotations / phases)."""
    if near:
        p, q, s = pyth(rng.randrange(6, 30))
        if rng.randrange(2):
            q = -q
    else:
        p, q = GAUSS5[rng.randrange(8)]
        s = 5
    M = [[(s if i == j else 0, 0) for j in range(N)] for i in range(N)]
    kind = rng.randrange(3)
    if N == 1:
        kind = 0
    if kind == 0:  # diagonal phase(s)
        if special:
            if N == 1:
                return GMat(M, s)
            i, j = rng.sample(range(N), 2)
            M[i][i], M[j][j] = (p, q), (p, -q)
        else:
            for i in range(N):
                if rng.randrange(2):
                    M[i][i] = (p, q) if rng.randrange(2) else (p, -q)
    else:
        i, j = rng.sample(range(N), 2)
        if kind == 1:  # real Givens rotation, det 1
            M[i][i], M[i][j], M[j][i], M[j][j] = (p, 0), (-q, 0), (q, 0), (p, 0)
        else:  # imaginary Givens rotation [[p, iq], [iq, p]], det 1
            M[i][i], M[i][j], M[j][i], M[j][j] = (p, 0), (0, q), (0, q), (p, 0)
    return GMat(M, s)


def random_unitary(N, rng, special=False, depth=None, near=False):
    """Exact random element of U(N) (or SU(N) if special) with Gaussian-rational entries."""
    depth = depth or (3 * N)
    acc = GMat.eye(N)
    for _ in range(depth):
        acc = acc * _factor(N, rng, special, near)
    return _reduce(acc)


def _reduce(X):
    g = X.den
    for r in X.M:
        for x, y in r:
            g = igcd(g, igcd(x, y))
            if g == 1:
                return X
    return GMat([[(x // g, y // g) for x, y in r] for r in X.M], X.den // g)


# ---------------------------------------------------------------------------
# Gaussian-integer helpers, exact 3x3 adjugate / determinant, exact inverse
# ---------------------------------------------------------------------------
def gmul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def gsub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def adj3(X):
    """Exact adjugate of a 3x3 GMat: adj(M/den) = adj(M)/den^2."""
    assert X.N == 3
    M = X.M

    def minor(r, c):
        rr = [i for i in range(3) if i != r]
        cc = [j for j in range(3) if j != c]
        return gsub(gmul(M[rr[0]][cc[0]], M[rr[1]][cc[1]]), gmul(M[rr[0]][cc[1]], M[rr[1]][cc[0]]))

    out = []
    for i in range(3):
        row = []
        for j in range(3):
            m = minor(j, i)  # adj_{ij} = (-1)^{i+j} minor_{ji}
            row.append(m if (i + j) % 2 == 0 else (-m[0], -m[1]))
        out.append(row)
    return GMat(out, X.den * X.den)


def det3(X):
    """Exact determinant of a 3x3 GMat as a C(Fraction, Fraction)."""
    M = X.M
    t = (0, 0)
    for j in range(3):
        a = M[0][j]
        m = gsub(gmul(M[1][(j + 1) % 3], M[2][(j + 2) % 3]), gmul(M[1][(j + 2) % 3], M[2][(j + 1) % 3]))
        p = gmul(a, m)
        t = (t[0] + p[0], t[1] + p[1])
    d3 = X.den ** 3
    return C(Fr(t[0], d3), Fr(t[1], d3))


def cscale(z, X):
    """Multiply a GMat by an exact Gaussian rational z = C(Fraction, Fraction)."""
    zr, zi = Fr(z.re), Fr(z.im)
    den = ilcm(zr.denominator, zi.denominator)
    a, b = int(zr * den), int(zi * den)
    return GMat([[gmul((a, b), e) for e in r] for r in X.M], X.den * den)


def ginv(X):
    """Exact inverse of an invertible GMat (Gauss-Jordan over Q(i))."""
    N = X.N
    A = [[C(x, y) for x, y in r] + [C(Fr(1 if i == j else 0), Fr(0)) for j in range(N)]
         for i, r in enumerate(X.to_fracs())]
    for col in range(N):
        piv = next(r for r in range(col, N) if not A[r][col].is_zero())
        A[col], A[piv] = A[piv], A[col]
        p = A[col][col]
        n2 = p.abs2()
        pinv = C(p.re / n2, -p.im / n2)
        A[col] = [v * pinv for v in A[col]]
        for r in range(N):
            if r != col and not A[r][col].is_zero():
                fct = A[r][col]
                A[r] = [A[r][k] - fct * A[col][k] for k in range(2 * N)]
    return GMat.from_fracs([[(v.re, v.im) for v in A[i][N:]] for i in range(N)])


def gdiag(entries):
    """Diagonal GMat from a list of C(Fraction, Fraction)."""
    N = len(entries)
    return GMat.from_fracs([[(entries[i].re, entries[i].im) if i == j else (Fr(0), Fr(0))
                             for j in range(N)] for i in range(N)])


# ---------------------------------------------------------------------------
# Eisenstein integers Z[w], w = exp(i pi/3), w^2 = w - 1  (exact Z_6 lattice fields)
# ---------------------------------------------------------------------------
SQ3 = (Fr(3),)


def eis_mul(x, y):
    a, b = x
    c, d = y
    return (a * c - b * d, a * d + b * c + b * d)


EIS_POW = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]  # w^k, k = 0..5


def eis_norm(x):
    """|a + b w|^2 = a^2 + a b + b^2 (an integer)."""
    a, b = x
    return a * a + a * b + b * b


def eis_re(x):
    """Re(a + b w) = a + b/2 (exact Fraction)."""
    return Fr(x[0]) + Fr(x[1], 2)


def eis_im(x):
    """Im(a + b w) = (b/2) sqrt 3, as an element of the formal ring Q[sqrt 3] (MQ)."""
    return MQ(SQ3, {1: Fr(x[1], 2)})


def eis_cos6(k):
    """cos(k pi/3) for an integer k (exact Fraction)."""
    return eis_re(EIS_POW[k % 6])


# ---------------------------------------------------------------------------
# Periodic hypercubic lattices with Z_6 link phases (integers mod 6, units of pi/3)
# ---------------------------------------------------------------------------
def lattice_sites(L, d):
    out = [()]
    for _ in range(d):
        out = [s + (c,) for s in out for c in range(L)]
    return out


def shift(x, mu, k, L):
    y = list(x)
    y[mu] = (y[mu] + k) % L
    return tuple(y)


def path_phase(link, start, steps, L):
    """Phase (mod 6) of the path from `start` along signed unit steps (mu, +-1).
    link[(x, mu)] is the phase of the link x -> x + e_mu."""
    x, tot = start, 0
    for mu, s in steps:
        if s > 0:
            tot += link[(x, mu)]
            x = shift(x, mu, 1, L)
        else:
            x = shift(x, mu, -1, L)
            tot -= link[(x, mu)]
    return tot % 6, x


def adjacency_powers_trace(link, L, d):
    """Exact Tr A^4 and Tr A^6 of the covariant adjacency operator
    (A psi)(x) = sum_{+-mu} U_{+-mu}(x) psi(x +- e_mu), with Z_6 phases in Z[w].
    Uses Tr A^{2k} = sum_{x,y} |(A^k)_{xy}|^2 (A is Hermitian), all in exact integers."""
    sites = lattice_sites(L, d)
    nbr = {}
    for x in sites:
        row = []
        for mu in range(d):
            row.append((shift(x, mu, 1, L), EIS_POW[link[(x, mu)] % 6]))
            y = shift(x, mu, -1, L)
            row.append((y, EIS_POW[(-link[(y, mu)]) % 6]))
        nbr[x] = row
    tr4 = tr6 = 0
    for x in sites:
        r1 = {}
        for y, u in nbr[x]:
            v = r1.get(y, (0, 0))
            r1[y] = (v[0] + u[0], v[1] + u[1])
        r2 = {}
        for y, u in r1.items():
            for z, w in nbr[y]:
                p = eis_mul(u, w)
                v = r2.get(z, (0, 0))
                r2[z] = (v[0] + p[0], v[1] + p[1])
        r3 = {}
        for y, u in r2.items():
            for z, w in nbr[y]:
                p = eis_mul(u, w)
                v = r3.get(z, (0, 0))
                r3[z] = (v[0] + p[0], v[1] + p[1])
        tr4 += sum(eis_norm(v) for v in r2.values())
        tr6 += sum(eis_norm(v) for v in r3.values())
    return tr4, tr6
