"""pytest suite for the zero-float verification layer of paper-m4-qcd-gap-phase.

Run:  python3 -m pytest -W error -v tests/

Every verifier section is run (reduced sample sizes) and every check it records must pass.
Direct assertions pin the exact certified values, and negative controls show that the
checks can fail.  No float is used here either (the AST audit covers this file).
"""
import os
import random
import re
import sys
from fractions import Fraction as Fr

import pytest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, os.path.join(ROOT, "src"))

import exact_core as ec  # noqa: E402
import verify_zero_float as v  # noqa: E402

v.QUIET = True


def run_section(fn, *args):
    start = len(v.RESULTS)
    out = fn(*args)
    new = v.RESULTS[start:]
    assert new, "section recorded no checks"
    failed = [name for name, ok, _ in new if not ok]
    assert not failed, failed
    return out


# --------------------------------------------------------------------------- S0 AST audit
def test_ast_audit_src_and_tests_is_zero():
    paths = v.default_audit_paths()
    assert any(p.endswith("test_zero_float.py") for p in paths)
    assert any(p.endswith("exact_core.py") for p in paths)
    assert any(p.endswith("verify_zero_float.py") for p in paths)
    assert v.ast_audit(paths) == (0, 0, 0)


def test_ast_audit_detects_floats(tmp_path):
    p = tmp_path / "bad.py"
    p.write_text("import numpy\nfrom math import pi\nimport cmath\nx = float(3)\ny = 0.5\nz = 2j\n")
    assert v.ast_audit([str(p)]) == (1, 2, 3)


# --------------------------------------------------------------------------- exact core
def test_random_special_unitaries_and_adjugate():
    rng = random.Random(3)
    for _ in range(5):
        X = ec.random_unitary(3, rng, special=True)
        assert X.is_unitary()
        assert ec.det3(X) == ec.C(Fr(1), Fr(0))
        assert ec.adj3(X) == X.H()
        Y = ec.random_unitary(3, rng)
        assert ec.ginv(Y) == Y.H()


def test_eisenstein_arithmetic():
    for j in range(6):
        for k in range(6):
            assert ec.eis_mul(ec.EIS_POW[j], ec.EIS_POW[k]) == ec.EIS_POW[(j + k) % 6]
        assert ec.eis_norm(ec.EIS_POW[j]) == 1
    assert [ec.eis_cos6(k) for k in range(6)] == [1, Fr(1, 2), Fr(-1, 2), -1, Fr(-1, 2), Fr(1, 2)]


def test_free_adjacency_traces_count_closed_walks():
    # closed walks of length 4 and 6 in Z^3: 90 and 1860 per site (no wraparound for L = 8)
    L = 8
    free = {(x, mu): 0 for x in ec.lattice_sites(L, 3) for mu in range(3)}
    t4, t6 = ec.adjacency_powers_trace(free, L, 3)
    assert t4 == 90 * L ** 3 and t6 == 1860 * L ** 3


# --------------------------------------------------------------------------- sections
def test_section_qcd():
    run_section(v.section_qcd, True)


def test_section_profile():
    out = run_section(v.section_profile, True)
    assert Fr(8796148798, 10 ** 10) < out["s_star"] < Fr(8796148799, 10 ** 10)


def test_section_singular():
    out = run_section(v.section_singular, True)
    assert out["phi6"] == Fr(439174075254, 439117578125)


def test_section_envelope():
    run_section(v.section_envelope)


def test_section_crystals():
    out = run_section(v.section_crystals, True)
    assert out[("Z6", 4)] == Fr(-9, 2) and out[("Z2", 4)] == -4


def test_section_random_lattice():
    run_section(v.section_random_lattice, True)


def test_section_frustration():
    out = run_section(v.section_frustration)
    assert out["D4"] == Fr(-448, 27)


# --------------------------------------------------------------------------- cross-checks with Lean
def test_z2_table_matches_lean_source():
    with open(os.path.join(ROOT, "lean", "m4-qcd-gap-su4", "Sun", "Envelope3D.lean"), encoding="utf-8") as fh:
        src = fh.read()
    body = src.split("def z2Link")[1].split("def z2PlaqPlus")[0]
    rows = re.findall(r"\|\s*(\d),\s*(\d),\s*(\d),\s*(\d)\s*=>\s*(\d)", body)
    table = {tuple(int(t) for t in r[:4]): int(r[4]) for r in rows}
    assert len(table) == 24
    assert table == v.Z2_TABLE


def test_z6_link_matches_lean_definition():
    # Lean: n_0 = s0 * (b1 - s1 * b2), n_1 = s0 * s1 * b2, n_2 = 0 in Fin 6, s = 1 or 5, b = 0 or 1
    for x0 in (0, 1):
        for x1 in (0, 1):
            for x2 in (0, 1):
                s0, s1 = (1 if x0 == 0 else 5), (1 if x1 == 0 else 5)
                assert v.z6_link((x0, x1, x2), 0) == (s0 * (x1 - s1 * x2)) % 6
                assert v.z6_link((x0, x1, x2), 1) == (s0 * s1 * x2) % 6
                assert v.z6_link((x0, x1, x2), 2) == 0


# --------------------------------------------------------------------------- negative controls
def test_control_unit_but_not_special_breaks_det_identity():
    rng = random.Random(5)
    x = ec.random_unitary(3, rng, special=True)
    y = ec.random_unitary(3, rng, special=True) * ec.gdiag([v.unit_gauss(2, 0), ec.C(Fr(1)), ec.C(Fr(1))])
    assert y.is_unitary() and ec.det3(y) != ec.C(Fr(1), Fr(0))
    eta = 3 - x.dot(y) - 4
    assert ec.det3(x + y) != ec.C(-2 * eta, Fr(0))


def test_control_su4_exceeds_four_thirds():
    # in even rank the gap 2 is attained: diag(w^j, w^-j, w^j, w^-j) has normalised gap 2 > 4/3
    w = [ec.C(ec.MQ.const(ec.SQ3, ec.eis_re(ec.EIS_POW[k])), ec.eis_im(ec.EIS_POW[k])) for k in range(6)]
    h = tuple(ec.SMat.diag([w[j], w[(-j) % 6], w[j], w[(-j) % 6]]) for j in range(6))
    q = v.hexq(h)
    gap = ((q["h0"] - 2 * q["f0"]) / 4).rational()
    assert gap == 2 and gap > Fr(4, 3)


def test_control_flipped_link_breaks_saturation():
    L = 4
    link = v.build_field(v.z6_link, L, 3)
    link[((0, 0, 0), 2)] = 1
    cen = v.lattice_census(link, L, 3)
    D = v.envelope_D(cen, 3)
    assert D != Fr(-9, 2) and D >= Fr(-9, 2)


def test_control_envelope_profile_above_floor_off_half():
    for m in (Fr(0), Fr(2, 5), Fr(3, 5), Fr(1)):
        assert 4 * (1 - m ** 3) - min(Fr(8), 16 * (1 - m)) > Fr(-9, 2)


def test_control_single_cube_saturation_possible():
    # one 3-cube alone can be saturated: s01 = s12 = 1, s02 = -1
    assert abs(1 - (-1) + 1) == 3


def test_control_rank_six_quotient_not_always_above_one():
    loss = [Fr(1)] * 6  # cos t = 0: 1 - cos 5t = 1 - cos t = 1
    alpha = [5, -1, -1, -1, -1, -1]
    q = v.quotient(sum(l * a * a for l, a in zip(loss, alpha)), sum(a * a for a in alpha), sum(loss))
    assert q == Fr(1, 6) and q < 1


def test_control_two_matrix_ratio_can_exceed_one_in_rank_six():
    # the companion-paper SU(6) finite-step witness: ratio > 1 (consistent with Phi_6 > 1)
    def T5(x):
        return 16 * x ** 5 - 20 * x ** 3 + 5 * x
    vv, ww = Fr(9999999, 10000000), Fr(21, 25)
    b, a = T5(vv), T5(ww)
    num = ((1 - b) * (b - a) + 5 * (1 - vv) * (vv - ww)) ** 2
    den = (1 - b + 5 * (1 - vv)) ** 2 * (1 - a * b + 5 * (1 - vv * ww))
    assert num / den > 1


@pytest.mark.parametrize("N", [5, 7, 9, 11, 13, 15, 17, 19])
def test_word_only_obstruction_each_odd_rank(N):
    s = ec.iv.cos(v.PI / (3 * N))
    assert ec.iv_gt(4 * s ** 3 + 6 * s - 8 - ec.ivq(2 - Fr(2, N)), 0)


def test_control_word_only_bound_fails_at_rank_three():
    # at N = 3 the profile value at pi - pi/3 is F(2 pi/3) = 0.957... < 2 - 2/3 = 4/3: no obstruction
    s = ec.iv.cos(v.PI / 9)
    assert ec.iv_lt(4 * s ** 3 + 6 * s - 8 - ec.ivq(Fr(4, 3)), 0)
