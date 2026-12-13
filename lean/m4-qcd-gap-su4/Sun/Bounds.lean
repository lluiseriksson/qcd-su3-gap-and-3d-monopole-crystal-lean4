module
public import Sun.Key
@[expose] public noncomputable section
namespace Sun
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem cost_upper (x y : G ι) : cost x y ≤ 2*dim ι := by
  have hn : 0 ≤ ns ((x : M ι)+(y : M ι)) := ns_nonneg
  rw [ns_add,unit_sq,unit_sq] at hn
  unfold cost
  linarith

namespace Hex
variable (h : Hex ι)

theorem cap : h.Sh ≤ 8*dim ι := by
  have hu := cost_upper (h.a*h.b⁻¹*h.c) (h.f*h.e⁻¹*h.d)
  change dim ι - dot (tri h.a h.b h.c) (tri h.f h.e h.d) ≤ _ at hu
  rw [Sh,W_split]
  linarith only [hu,cost_upper h.a h.d,cost_upper h.b h.e,cost_upper h.c h.f]

theorem straight : cost h.a h.d + cost h.b h.e + cost h.c h.f ≤ 2*h.Sf := by
  have he := h.p1
  unfold Sh R at he
  linarith only [he,h.Q_nonneg,show 0 ≤ ns h.z from ns_nonneg]

def repole : Hex ι := ⟨h.c,h.a*h.b⁻¹*h.c,h.a,h.f,h.f*h.e⁻¹*h.d,h.d⟩

theorem alt : cost h.c h.f + (dim ι - tr h.W) + cost h.a h.d ≤ 2*h.Sf := by
  have he := h.repole.straight
  change cost h.c h.f + (dim ι - dot (tri h.a h.b h.c) (tri h.f h.e h.d)) +
    cost h.a h.d ≤ 2*(cost h.c (h.a*h.b⁻¹*h.c) + cost (h.a*h.b⁻¹*h.c) h.a +
    cost h.a h.f + cost h.f (h.f*h.e⁻¹*h.d) + cost (h.f*h.e⁻¹*h.d) h.d + cost h.d h.c) at he
  have first (x y z : G ι) : cost (x*y⁻¹*z) x = cost z y := by
    unfold cost
    exact congrArg (dim ι - ·) (tri_first x y z)
  have last (x y z : G ι) : cost (x*y⁻¹*z) z = cost x y := by
    unfold cost
    exact congrArg (dim ι - ·) (tri_last x y z)
  rw [cost_comm h.c (h.a*h.b⁻¹*h.c), last, first, cost_comm h.f (h.f*h.e⁻¹*h.d), first, last] at he
  rw [W_split,Sf]
  simp only [cost_comm] at he ⊢
  linarith only [he]

theorem sf_rot : h.rot.Sf = h.Sf := by simp only [Sf,rot]; ring

theorem linear : 3*h.Sh ≤ 8*h.Sf := by
  have ha := h.rot.alt
  have hb := h.rot.rot.alt
  rw [W_rot, sf_rot] at ha
  rw [W_rot, W_rot, sf_rot, sf_rot] at hb
  have hc := h.alt
  have hd := h.straight
  simp only [rot,Sh,cost_comm] at ha hb hc hd ⊢
  linarith only [ha,hb,hc,hd]

theorem gap : h.Sh - 2*h.Sf ≤ 2*dim ι := by linarith only [h.linear,h.cap]

theorem product_amgm : h.N0 * h.N1 * h.N2 ≤ (√(h.Sf/3))^3 := by
  have hs := h.Sf_nonneg
  have hn : 0 ≤ h.N0 * h.N1 * h.N2 := by unfold N0 N1 N2; positivity
  apply (sq_le_sq₀ hn (by positivity)).mp
  rw [← pow_mul, Nat.mul_comm 3 2, pow_mul, Real.sq_sqrt (by positivity), face_sum]
  linarith only [ThreeCube.amgm3 _ _ _ (sq_nonneg h.N0) (sq_nonneg h.N1) (sq_nonneg h.N2)]

theorem envelope {k : ℝ} (hk : 0 ≤ k) (g : h.Good k) :
    h.Sh - 2*h.Sf ≤ k * (2/(3*√3)) * h.Sf * √h.Sf := by
  have h₁ := mul_le_mul_of_nonneg_left h.product_amgm hk
  have h₂ := h.key hk g
  unfold P at h₂
  have h₃ := congrArg (fun x => k*x) (ThreeCube.curve_formula _ h.Sf_nonneg)
  dsimp only [ThreeCube.curve] at h₃
  linarith only [h₁,h₂,h₃,h.Q_nonneg,h.p1]

def faces := h.Sf / dim ι
def equators := h.Sh / dim ι
def defect := h.R / dim ι
def pairs := √((cost h.a h.b + cost h.d h.e)/dim ι) *
  √((cost h.b h.c + cost h.e h.f)/dim ι) * √((cost h.c h.d + cost h.f h.a)/dim ι)

variable [Nonempty ι]
theorem normalized {k : ℝ} (hk : 0 ≤ k) (g : h.Good k) :
    h.defect ≤ 4 * (√(dim ι)*k) * h.pairs ∧
    h.equators - 2*h.faces ≤ (√(dim ι)*k) * (2/(3*√3)) * h.faces * √h.faces ∧
    h.equators ≤ 8/3*h.faces ∧ h.equators - 2*h.faces ≤ 2 := by
  have hn : 0 < dim ι := by unfold dim; positivity
  have hr : 0 < √(dim ι) := by positivity
  have hr' := Real.sq_sqrt hn.le
  unfold defect pairs equators faces
  rw [Real.sqrt_div (add_nonneg (cost_nonneg ..) (cost_nonneg ..)),
      Real.sqrt_div (add_nonneg (cost_nonneg ..) (cost_nonneg ..)),
      Real.sqrt_div (add_nonneg (cost_nonneg ..) (cost_nonneg ..)),
      Real.sqrt_div h.Sf_nonneg]
  refine ⟨(div_le_div_of_nonneg_right (h.key hk g) hn.le).trans_eq ?_,?_,?_,?_⟩
  · unfold P N0 N1 N2
    field_simp
    rw [hr']
  · convert div_le_div_of_nonneg_right (h.envelope hk g) hn.le using 1 <;> field_simp
  · field_simp
    linarith only [h.linear]
  · field_simp
    linarith only [h.gap]

theorem unitary_bounds :
    h.defect ≤ 4 * √(dim ι) * h.pairs ∧
    h.equators - 2*h.faces ≤ √(dim ι) * (2/(3*√3)) * h.faces * √h.faces ∧
    h.equators ≤ 8/3*h.faces ∧ h.equators - 2*h.faces ≤ 2 := by
  simpa only [mul_one] using h.normalized zero_le_one h.good_one
end Hex
end Sun
