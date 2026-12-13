module
public import Sun.Winding
@[expose] public noncomputable section
namespace Sun
open Real

theorem odd_example :
    ∃ h : Hex (Fin 19), h.SU ∧ 4*(↑(19 / 2 : ℕ) : ℝ)/19 < h.equators - 2*h.faces := by
  let t := π/57
  let x := π/3 - t
  have he : cis ((19:ℕ)*x) = 1 := by
    have e : (↑(19 : ℕ) : ℝ)*x = 3*(2*π) := by unfold x t; norm_num; ring
    rw [e,cis]
    convert Complex.exp_int_mul_two_pi_mul_I 3 using 2
    push_cast
    ring
  have ht : 0 ≤ t := by unfold t; positivity
  have h₁ : sin (5*t) ≤ 5*sin t := by
    have a := abs_sin_add_le t t
    have b := abs_sin_add_le (t+t) (t+t)
    have c := abs_sin_add_le (t+t+(t+t)) t
    have u := le_abs_self (sin (t+t+(t+t)+t))
    rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi ht (by unfold t; linarith [pi_pos]))] at a c
    rw [show 5*t = t+t+(t+t)+t by ring]
    linarith only [a,b,c,u]
  have h₂ : H x - 2*F x ≥ 2 - 33*t^2 := by
    unfold H F x
    rw [show 3*(π/3-t) = π-3*t by ring,cos_pi_sub,
      show 5*(π/3-t) = -(π/3+5*t)+2*π by ring,cos_add_two_pi,cos_neg,cos_sub,cos_add,
      cos_pi_div_three]
    have h₀ : 0 ≤ sin (π/3) := sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
    linarith only [mul_le_mul_of_nonneg_left h₁ h₀,one_sub_sq_div_two_le_cos (x := t),
      one_sub_sq_div_two_le_cos (x := 5*t),one_sub_sq_div_two_le_cos (x := 3*t)]
  have hu : t^2 < (3.15/57:ℝ)^2 :=
    (sq_lt_sq₀ ht (by norm_num)).mpr (by unfold t; linarith [pi_lt_d2])
  refine ⟨path 19 x,path_SU _ _ he,?_⟩
  rw [Hex.equators,Hex.faces,(path_actions ..).1,(path_actions ..).2]
  norm_num [dim]
  linarith only [h₂,hu]

def compensated (m : ℕ) (x t : ℝ) := (path 1 x).joined (path m (-t))
theorem compensated_SU (m : ℕ) (x t : ℝ) (he : m*t = x) : (compensated m x t).SU := by
  have a (r : ℝ) : special (join (ph 1 (r*x)) (ph m (r*(-t)))) := by
    unfold special
    change (block (ph 1 (r*x)).val (ph m (r*(-t))).val).det = 1
    rw [block,Matrix.det_fromBlocks_zero₂₁,ph_det,ph_det,cis_add]
    convert cis_zero using 2
    rw [← he,Nat.cast_one]
    ring
  have b := a 0; have c := a 1
  simp only [zero_mul] at b
  simp only [one_mul] at c
  exact ⟨b,c,a 2,a 3,a 4,a 5⟩

theorem compensation_actions (m : ℕ) (t : ℝ) :
    (compensated m (π/3) t).Sf = 3 + m*F t ∧
    (compensated m (π/3) t).Sh = 8 + m*H t := by
  unfold compensated
  rw [(Hex.actions_add ..).1,(Hex.actions_add ..).2,(path_actions ..).1,(path_actions ..).2,
    (path_actions ..).1,(path_actions ..).2,sixth.1,sixth.2]
  simp [H,F]

theorem high_rank {m : ℕ} (hm : 43 ≤ m) :
    ∃ h : Hex (Fin (m+1)), h.SU ∧ 0 < h.Sh - 2*h.Sf ∧
      2*h.Sf^3 < 27*(h.Sh - 2*h.Sf)^2 := by
  let t := π/(3*m)
  have hm' : (43:ℝ) ≤ m := by exact_mod_cast hm
  have mp : (0:ℝ) < m := by linarith
  have ht : 0 ≤ t := by unfold t; positivity
  have he : m*t = π/3 := by unfold t; field_simp
  have hi : t ≤ 1/40 := by
    apply le_of_mul_le_mul_left _ mp
    linarith [pi_lt_d2]
  have huu : (m:ℝ)*t^2 ≤ 0.02551 := by
    apply le_of_mul_le_mul_left _ mp
    have hb : (π/3)^2 ≤ (3.142/3:ℝ)^2 := by
      apply (sq_le_sq₀ (by positivity) (by norm_num)).mpr
      linarith [pi_lt_d4]
    rw [← he] at hb
    linarith only [hb,hm']
  have hf : F t ≤ 15*t^2 := by
    unfold F
    linarith only [one_sub_sq_div_two_le_cos (x := t),one_sub_sq_div_two_le_cos (x := 5*t)]
  have hh : 17.99*t^2 ≤ H t := by
    have h₁ : 1.4996*t ≤ sin (3*t/2) := by
      have u := (sq_le_sq₀ ht (by norm_num : (0:ℝ) ≤ 1/40)).mpr hi
      linarith only [sin_ge_sub_cube (show 0 ≤ 3*t/2 by positivity),
        mul_le_mul_of_nonneg_left u ht,ht]
    unfold H
    rw [show 3*t = 2*(3*t/2) by ring,cos_two_mul']
    linarith only [sq_le_sq₀ (by positivity : 0 ≤ 1.4996*t)
      ((show 0 ≤ 1.4996*t by positivity).trans h₁) |>.mpr h₁,sq_nonneg t,sin_sq_add_cos_sq (3*t/2)]
  let w := compensated m (π/3) t
  obtain ⟨y,hy,fy,ey⟩ := pad (x := w) (κ := Fin (m+1)) (by simp; omega)
  have e := compensation_actions m t
  have ub : y.Sf ≤ 3.38265 := by
    rw [fy,e.1]
    linarith only [huu,mul_le_mul_of_nonneg_left hf mp.le]
  have lb : 1.6936 ≤ y.Sh - 2*y.Sf := by
    rw [fy,ey,e.1,e.2]
    linarith only [huu,mul_le_mul_of_nonneg_left hf mp.le,mul_le_mul_of_nonneg_left hh mp.le]
  refine ⟨y,hy (compensated_SU _ _ _ he),by linarith,?_⟩
  have hp := y.Sf_nonneg
  linarith only [pow_le_pow_left₀ hp ub 3,
    pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1.6936) lb 2]
end Sun
