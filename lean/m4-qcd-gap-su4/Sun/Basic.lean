module
public import ThreeCube.Family
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Use unnormalized real traces internally. -/
@[expose] public noncomputable section
namespace Sun
open scoped Matrix.Norms.Frobenius
abbrev M (ι : Type) := Matrix ι ι ℂ
abbrev G (ι : Type) [Fintype ι] [DecidableEq ι] := ↥(unitary (M ι))
variable {ι : Type} [Fintype ι]
abbrev dim (ι : Type) [Fintype ι] : ℝ := Fintype.card ι
def tr (a : M ι) := a.trace.re
def dot (a b : M ι) := tr (a * star b)
def ns (a : M ι) := dot a a
scoped notation "⟪" a "," b "⟫" => Sun.dot a b

theorem re_cyc (p q : M ι) : tr (p*q) = tr (q*p) := by
  unfold tr
  rw [Matrix.trace_mul_comm]
theorem tr_star (p : M ι) : tr (star p) = tr p := by
  simp [tr, Matrix.star_eq_conjTranspose]
theorem real_inner_comm (a b : M ι) : dot b a = dot a b := by
  rw [dot, ← tr_star, star_mul, star_star, dot]
theorem inner_add_left (x y z : M ι) : dot (x+y) z = dot x z + dot y z := by
  simp [dot, tr, add_mul]
theorem inner_sub_left (x y z : M ι) : dot (x-y) z = dot x z - dot y z := by
  simp [dot, tr, sub_mul]
theorem inner_add_right (x y z : M ι) : dot x (y+z) = dot x y + dot x z := by
  simp [dot, tr, mul_add]
theorem inner_sub_right (x y z : M ι) : dot x (y-z) = dot x y - dot x z := by
  simp [dot, tr, mul_sub]
theorem inner_smul (x y : M ι) (c : ℝ) : dot (c • x) y = c * dot x y := by
  simp [dot, tr]
theorem ns_eq (x : M ι) : ns x = ‖x‖^2 := by
  simp only [ns, dot, tr, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Complex.star_def,
    Complex.re_sum, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
    Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.rpow_two]
  rw [Real.sq_sqrt (by positivity)]
theorem ns_nonneg {x : M ι} : 0 ≤ ns x := by rw [ns_eq]; positivity
theorem ns_star (x : M ι) : ns (star x) = ns x := by
  rw [ns, dot, star_star, re_cyc]; rfl
theorem ns_add (x y : M ι) : ns (x+y) = ns x + ns y + 2 * dot x y := by
  simp only [ns, inner_add_right, real_inner_comm]
  ring
theorem sq_sub (x y : M ι) : ns (x-y) = ns x + ns y - 2 * dot x y := by
  simp only [ns, inner_sub_right, real_inner_comm]
  ring
variable [DecidableEq ι]
theorem unit_sq (x : G ι) : ns (x : M ι) = dim ι := by
  simp [ns, dot, tr, x.property.2, dim]
theorem dot_le (x y : M ι) : dot x y ≤ ‖x‖ * ‖y‖ := by
  by_cases hx : x = 0
  · simp [hx,dot,tr]
  have h : 0 ≤ ns (‖y‖ • x - ‖x‖ • y) := ns_nonneg
  rw [sq_sub, ns_eq, ns_eq, norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (norm_nonneg _), inner_smul, real_inner_comm, inner_smul,
    real_inner_comm x] at h
  by_cases hy : y = 0
  · simp [hy,dot,tr]
  apply le_of_mul_le_mul_left _ (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy))
  linarith only [h]
def tri (a b c : G ι) : M ι := (a : M ι) * star (b : M ι) * c

theorem tri_unit (x y z : G ι) : ns (tri x y z) = dim ι := by
  exact unit_sq (x*y⁻¹*z)

theorem tri_expand (x y z : G ι) :
    tri x y z = (x : M ι) - y + z + ((x : M ι) - (y : M ι)) * star (y : M ι) * ((z : M ι) - y) := by
  unfold tri
  have hy := y.property
  simp only [sub_mul, mul_sub, hy.2, one_mul, mul_assoc, hy.1, mul_one]
  abel

/-- A face or straight equator cost. -/
def cost (x y : G ι) : ℝ := dim ι - ⟪(x : M ι), (y : M ι)⟫

theorem chord (x y : G ι) : ns ((x : M ι) - (y : M ι)) = 2 * cost x y := by
  rw [sq_sub, unit_sq, unit_sq, cost]
  ring

theorem cost_nonneg (x y : G ι) : 0 ≤ cost x y := by
  have h : (0 : ℝ) ≤ ns ((x : M ι) - (y : M ι)) := ns_nonneg
  rw [chord] at h
  linarith

theorem cost_comm (x y : G ι) : cost x y = cost y x := by
  unfold cost
  rw [real_inner_comm]

structure Hex (ι : Type) [Fintype ι] [DecidableEq ι] where
  a : G ι
  b : G ι
  c : G ι
  d : G ι
  e : G ι
  f : G ι

namespace Hex
variable (h : Hex ι)

def rot : Hex ι := ⟨h.c,h.d,h.e,h.f,h.a,h.b⟩
theorem rot_three : h.rot.rot.rot = h := rfl

def W : M ι := (h.a : M ι) * star (h.b : M ι) * h.c * star (h.d : M ι) * h.e * star (h.f : M ι)
def z : M ι := (h.a : M ι) - h.b + h.c - h.d + h.e - h.f
def Q : ℝ :=
  ns ((h.a : M ι) + (h.d : M ι) - ((h.b : M ι) + (h.e : M ι))) +
  ns ((h.b : M ι) + (h.e : M ι) - ((h.c : M ι) + (h.f : M ι))) +
  ns ((h.c : M ι) + (h.f : M ι) - ((h.a : M ι) + (h.d : M ι)))
def R : ℝ := 2 * dim ι - 2 * tr h.W - ns h.z
def Sf : ℝ :=
  cost h.a h.b + cost h.b h.c + cost h.c h.d +
  cost h.d h.e + cost h.e h.f + cost h.f h.a
def Sh : ℝ := cost h.a h.d + cost h.b h.e + cost h.c h.f + (dim ι - tr h.W)
def N0 : ℝ := √(cost h.a h.b + cost h.d h.e)
def N1 : ℝ := √(cost h.b h.c + cost h.e h.f)
def N2 : ℝ := √(cost h.c h.d + cost h.f h.a)

theorem W_split : tr h.W = ⟪tri h.a h.b h.c, tri h.f h.e h.d⟫ := by
  simp only [W, dot, tri, star_mul, star_star, mul_assoc]

theorem W_unit : ns h.W = dim ι := unit_sq (h.a*h.b⁻¹*h.c*h.d⁻¹*h.e*h.f⁻¹)

theorem W_rot : tr h.rot.W = tr h.W := by
  change tr ((h.c : M ι) * star (h.d : M ι) * (h.e : M ι) * star (h.f : M ι) * (h.a : M ι) * star (h.b : M ι)) = _
  unfold W
  rw [mul_assoc _ (h.a : M ι), re_cyc]
  simp only [mul_assoc]

theorem R_rot : h.rot.R = h.R := by
  have hz : h.rot.z = h.z := by simp only [rot, z]; abel
  rw [R, W_rot, hz, R]

theorem Q_nonneg : 0 ≤ h.Q :=
  add_nonneg (add_nonneg ns_nonneg ns_nonneg) ns_nonneg

theorem N0_sq : h.N0^2 = cost h.a h.b + cost h.d h.e :=
  Real.sq_sqrt (add_nonneg (cost_nonneg ..) (cost_nonneg ..))
theorem N1_sq : h.N1^2 = cost h.b h.c + cost h.e h.f :=
  Real.sq_sqrt (add_nonneg (cost_nonneg ..) (cost_nonneg ..))
theorem N2_sq : h.N2^2 = cost h.c h.d + cost h.f h.a :=
  Real.sq_sqrt (add_nonneg (cost_nonneg ..) (cost_nonneg ..))

theorem face_sum : h.Sf = h.N0^2 + h.N1^2 + h.N2^2 := by
  rw [Sf, N0_sq, N1_sq, N2_sq]
  ring

theorem Sf_nonneg : 0 ≤ h.Sf := by
  rw [face_sum]
  positivity

set_option maxHeartbeats 1500000 in
theorem p1 : 4 * h.Sf - 2 * h.Sh = h.Q - h.R := by
  simp only [Sf, Sh, R, Q, z, cost, ns, inner_add_right,
    inner_sub_right, show ∀ x : G ι, dot (x : M ι) x = dim ι from unit_sq,
    real_inner_comm]
  ring

end Hex
end Sun
