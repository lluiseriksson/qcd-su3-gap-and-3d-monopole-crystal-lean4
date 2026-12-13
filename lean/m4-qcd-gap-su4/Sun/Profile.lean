module
public import Sun.ProfileBound
public import Sun.QCDGap

/-! Sharp conditioned maximum for one complex channel, with its holonomy fixed. -/
@[expose] public noncomputable section
namespace Sun
namespace Profile
open Real Matrix Set
abbrev Loop := Hex (Fin 1)

def angles (a b c d e f : ℝ) : Loop :=
  ⟨ph 1 a,ph 1 b,ph 1 c,ph 1 d,ph 1 e,ph 1 f⟩

theorem scalar (x : G (Fin 1)) : ∃ t, x = ph 1 t := by
  have hx := x.property.2
  have h := congrArg (fun M : M (Fin 1) => M 0 0) hx
  simp [Matrix.mul_apply,star_eq_conjTranspose,Complex.mul_conj] at h
  have e : ‖x.val 0 0‖ = 1 := by
    have r := h
    simp [Complex.normSq_eq_norm_sq] at r
    rcases r with r|r
    all_goals nlinarith [norm_nonneg (x.val 0 0)]
  obtain ⟨t,ht⟩ := (Complex.norm_eq_one_iff _).mp e
  refine ⟨t,Subtype.ext ?_⟩
  apply Matrix.ext; intro i j
  rw [Subsingleton.elim i 0,Subsingleton.elim j 0]
  exact ht.symm.trans (diagonal_apply_eq (fun _ : Fin 1 => cis t) 0).symm

theorem parametrization (h : Loop) : ∃ a b c d e f, h = angles a b c d e f := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  obtain ⟨a,rfl⟩ := scalar a
  obtain ⟨b,rfl⟩ := scalar b
  obtain ⟨c,rfl⟩ := scalar c
  obtain ⟨d,rfl⟩ := scalar d
  obtain ⟨e,rfl⟩ := scalar e
  obtain ⟨f,rfl⟩ := scalar f
  exact ⟨a,b,c,d,e,f,rfl⟩

theorem word (a b c d e f : ℝ) :
    (angles a b c d e f).W 0 0 = cis (a-b+c-d+e-f) := by
  simp only [Hex.W,angles,ph,star_eq_conjTranspose,diagonal_conjTranspose,
    diagonal_mul_diagonal,Pi.star_apply,cis_star,cis_add,diagonal_apply_eq,sub_eq_add_neg]

theorem formula (a b c d e f : ℝ) :
    (angles a b c d e f).equators - 2*(angles a b c d e f).faces =
    2*(cos (a-b)+cos (c-d)+cos (e-f)+cos (e-d)+cos (a-f)+cos (c-b)) - 8 -
      (cos (a-b+c-d+e-f)+cos (c-f)+cos (e-b)+cos (a-d)) := by
  have ht : tr (angles a b c d e f).W = cos (a-b+c-d+e-f) := by
    simp [tr,trace_fin_one,word,cis_re]
  simp only [Hex.equators,Hex.faces,Hex.Sh,Hex.Sf,ht]
  simp only [angles,ph_cost,dim,Fintype.card_fin,
    Nat.cast_one,one_mul,div_one]
  rw [show b-e = -(e-b) by ring, show b-c = -(c-b) by ring,
    show d-e = -(e-d) by ring,show f-a = -(a-f) by ring]
  simp only [cos_neg]
  ring

theorem upper {θ : ℝ} (ht : θ ∈ Icc 0 π) (h : Loop) (hw : h.W 0 0 = cis θ) :
    h.equators - 2*h.faces ≤ value θ := by
  obtain ⟨a,b,c,d,e,f,rfl⟩ := parametrization h
  rw [word] at hw
  have r := congrArg Complex.re hw.symm
  rw [cis_re,cis_re] at r
  have t := faces_bound (A := a-b) (B := c-d) (C := e-f) (D := e-d) (E := a-f) (F := c-b)
    ht r (by ring) (by ring)
  rw [show a-b+c-d+e-f-(a-b)-(e-d) = c-f by ring,
      show a-b+c-d+e-f-(c-d)-(a-f) = e-b by ring,
      show a-b+c-d+e-f-(e-f)-(c-b) = a-d by ring] at t
  rwa [formula]

theorem zero_witness (θ : ℝ) :
    ∃ h : Loop, h.W 0 0 = cis θ ∧ h.equators - 2*h.faces = 0 := by
  refine ⟨angles θ 0 0 0 θ θ,?_⟩
  rw [word,formula]
  simp
  ring

/-- Two steps of this walk decrease the phase by 2π/3. -/
def winding (θ : ℝ) :=
  angles 0 (-(θ/3)) (-(2*π/3)) (-(2*π/3)-θ/3) (-(4*π/3)) (-(4*π/3)-θ/3)

theorem winding_witness (θ : ℝ) :
    (winding θ).W 0 0 = cis θ ∧
    (winding θ).equators - 2*(winding θ).faces = branch θ := by
  let t := θ/3
  let a := -(2*π/3)
  let b := -(4*π/3)
  change (angles 0 (-t) a (a-t) b (b-t)).W 0 0 = cis θ ∧
    (angles 0 (-t) a (a-t) b (b-t)).equators - 2*(angles 0 (-t) a (a-t) b (b-t)).faces = _
  rw [word,formula,trig,show 0 - -t+a-(a-t)+b-(b-t) = θ by unfold t; ring,
    show 0 - -t = t by ring, show a-(a-t) = t by ring,show b-(b-t) = t by ring,
    show b-(a-t) = -((2*π-θ)/3) by unfold a b t; ring,
    show 0-(b-t) = -((2*π-θ)/3)+2*π by unfold b t; ring,cos_add_two_pi,
    show a - -t = -((2*π-θ)/3) by unfold a t; ring,cos_neg,
    show a-(b-t) = (2*π+θ)/3 by unfold a b t; ring,
    show b - -t = (2*π+θ)/3-2*π by unfold b t; ring,cos_sub_two_pi,
    show 0-(a-t) = (2*π+θ)/3 by unfold a t; ring]
  exact ⟨rfl,by unfold t; ring⟩

theorem maximum {θ : ℝ} (ht : θ ∈ Icc 0 π) :
    IsGreatest {r : ℝ | ∃ h : Loop, h.W 0 0 = cis θ ∧ h.equators - 2*h.faces = r}
      (max 0 (3*(1-cos ((2*π+θ)/3)) + (1-cos θ) -
        6*(1-cos ((2*π-θ)/3)) - 6*(1-cos (θ/3)))) := by
  rw [← trig]
  constructor
  · rcases le_total 0 (branch θ) with h|h
    · rw [max_eq_right h]
      exact ⟨_,winding_witness θ⟩
    · rw [max_eq_left h]
      exact zero_witness θ
  · rintro _ ⟨h,hw,rfl⟩
    exact upper ht h hw

/-- The determinant constraint on W alone loses too much from rank five on.
This one-channel witness does not impose determinant one on each face. -/
theorem word_only_obstruction {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) :
    ∃ h : Loop, (h.W 0 0)^n = 1 ∧ 2-2/(n:ℝ) < h.equators - 2*h.faces := by
  let θ := π-π/n
  have hn' : 5 ≤ (n:ℝ) := by exact_mod_cast hn
  have p : 0 < (n:ℝ) := by linarith
  refine ⟨winding θ,?_,?_⟩
  · rw [(winding_witness _).1,cis_pow]
    obtain ⟨k,hk⟩ := ho
    have e : (n:ℝ)*θ = (k:ℝ)*(2*π) := by
      unfold θ
      rw [mul_sub,mul_div_cancel₀ _ p.ne']
      rw [hk]
      push_cast
      ring
    rw [e,cis]
    convert Complex.exp_int_mul_two_pi_mul_I k using 2
    push_cast
    ring
  · rw [(winding_witness _).2,branch]
    let t := (π-θ)/3
    have h : 0 < 2/(n:ℝ)-9*t^2 := by
      have u : π^2 < 10 := by nlinarith [pi_lt_d4,pi_pos]
      unfold t θ
      field_simp
      linarith
    have c := one_sub_sq_div_two_le_cos (x := t)
    have z := mul_nonneg (sq_nonneg (cos t-1)) (show 0 ≤ cos t+2 by linarith [neg_one_le_cos t])
    change _ < 2*poly (cos t)
    unfold poly
    linarith only [h,c,z,sq_nonneg t]
end Profile
end Sun
