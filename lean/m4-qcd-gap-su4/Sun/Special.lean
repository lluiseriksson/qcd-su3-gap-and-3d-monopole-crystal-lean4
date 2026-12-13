module
public import Sun.Spectrum
public import Sun.Polygon
public import Sun.Bounds

@[expose] public noncomputable section
namespace Sun
open scoped Matrix.Norms.Frobenius
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def special (x : G ι) := (x : M ι).det = 1

theorem relative_flat (hn : 2 ≤ Fintype.card ι) (x : G ι) (hx : special x) :
    Flat (√(beta (dim ι))) ((x : M ι) - 1) := by
  obtain ⟨v,hu,hp,h1,h2⟩ := moments x hx
  have hb := beta_pos (n := dim ι) (by unfold dim; exact_mod_cast hn)
  unfold Flat
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) ns_nonneg)).mp
  rw [← ns_eq, mul_pow, Real.sq_sqrt hb.le, h1,h2]
  exact chord_moment hn v hu hp

set_option maxHeartbeats 1500000 in
theorem special_flat (hn : 2 ≤ Fintype.card ι) {x y : G ι} (hx : special x) (hy : special y) :
    Flat (√(beta (dim ι))) ((x : M ι) - (y : M ι)) := by
  have he : special (x*y⁻¹) := by
    change ((x : M ι) * star (y : M ι)).det = 1
    unfold special at hx hy
    rw [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose,hx,hy,star_one,one_mul]
  rw [← flat_right _ y⁻¹,sub_mul,show (↑y⁻¹ : M ι) = star (y : M ι) from rfl, y.property.2]
  exact relative_flat hn (x*y⁻¹) he

namespace Hex
variable (h : Hex ι)
def SU := special h.a ∧ special h.b ∧ special h.c ∧ special h.d ∧ special h.e ∧ special h.f

theorem good_SU (hn : 2 ≤ Fintype.card ι) (hs : h.SU) : h.Good (√(beta (dim ι))) := by
  obtain ⟨a,b,c,d,e,f⟩ := hs
  exact ⟨special_flat hn a b,special_flat hn c b,special_flat hn c d,special_flat hn e d,
    special_flat hn e f,special_flat hn a f⟩

theorem special_bounds (hn : 2 ≤ Fintype.card ι) (hs : h.SU) :
    h.defect ≤ 4 * √(dim ι * beta (dim ι)) * h.pairs ∧
    h.equators - 2*h.faces ≤ √(dim ι * beta (dim ι)) * (2/(3*√3)) * h.faces * √h.faces ∧
    h.equators ≤ 8/3*h.faces ∧ h.equators - 2*h.faces ≤ 2 := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  rw [Real.sqrt_mul (by unfold dim; positivity)]
  exact h.normalized (Real.sqrt_nonneg _) (h.good_SU hn hs)

theorem low_rank (hn : Fintype.card ι = 2 ∨ Fintype.card ι = 3) (hs : h.SU) :
    h.defect ≤ 4 * √(dim ι/2) * h.pairs ∧
    h.equators - 2*h.faces ≤ √(dim ι/2) * (2/(3*√3)) * h.faces * √h.faces := by
  have he : dim ι * beta (dim ι) = dim ι/2 := by
    rcases hn with h|h <;> norm_num [dim,h,beta]
  have t := h.special_bounds (by omega) hs
  rw [he] at t
  exact ⟨t.1,t.2.1⟩
end Hex
end Sun
