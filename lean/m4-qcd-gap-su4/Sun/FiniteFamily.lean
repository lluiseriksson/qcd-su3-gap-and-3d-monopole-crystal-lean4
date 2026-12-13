module
public import Sun.MatrixPhase
public import Sun.SingularLimit

/-! No finite step in the entire two-matrix family improves on its optimal
singular limit. The two real coordinates of a closed polygon give two
traceless Hermitian tests. -/
@[expose] public noncomputable section
namespace Sun
namespace Singular
open Matrix Finset Real Filter Topology
open scoped Matrix.Norms.Frobenius
variable {n : ℕ}

theorem close_polygon (v : Fin n → ℂ) (hu : ∀ i, ‖v i‖ = 1) (hp : ∏ i, v i = 1) :
    ∃ w : Fin n → ℂ, (∑ i, w i) = 0 ∧ ∀ i, ‖w i‖ = ‖v i-1‖ := by
  let a (j : ℕ) := if h : j < n then v ⟨j,h⟩ else 1
  let p (k : ℕ) := ∏ j ∈ range k, a j
  have ha (i : Fin n) : a i = v i := by simp [a,i.isLt]
  have hpn : p n = 1 := by
    unfold p
    rw [← Fin.prod_univ_eq_prod_range]
    simpa only [ha] using (show (∏ i : Fin n, a i) = 1 by simp only [ha,hp])
  have eq (i : Fin n) : ‖p (i.val+1) - p i.val‖ = ‖v i - 1‖ := by
    have h : ‖p i.val‖ = 1 := by
      unfold p
      rw [norm_prod]
      apply prod_eq_one
      intro j hj
      simp [a, lt_trans (mem_range.mp hj) i.isLt,hu]
    rw [show p (i.val+1) = p i.val * v i by unfold p; rw [prod_range_succ,ha],
      ← mul_sub_one, norm_mul,h,one_mul]
  have hz : ∑ i : Fin n, (p (i.val+1) - p i.val) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => p (j+1) - p j),sum_range_sub,hpn]
    simp [p]
  exact ⟨_,hz,eq⟩

theorem split_chord (x : G (Fin n)) (hx : special x) :
    ∃ A B : M (Fin n), IsSelfAdjoint A ∧ IsSelfAdjoint B ∧ A.trace = 0 ∧ B.trace = 0 ∧
      gram (x.val-1) = gram A + gram B := by
  obtain ⟨V,θ,ht,e⟩ := unitary_basis x hx
  obtain ⟨w,hw,eq⟩ := close_polygon (fun i => cis (θ i)) (fun _ => Complex.norm_exp_ofReal_mul_I _)
    ((cis_sum θ).trans ht)
  let A := diagonal (fun i => ((w i).re : ℂ))
  let B := diagonal (fun i => ((w i).im : ℂ))
  let D := diagonal (fun i => cis (θ i)-1)
  have he : gram D = gram A + gram B := by
    simp only [gram,A,B,D,star_eq_conjTranspose,diagonal_conjTranspose,diagonal_mul_diagonal,
      diagonal_add,Pi.star_apply]
    apply congrArg diagonal
    funext i
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,← eq,Complex.sq_norm,
      Complex.normSq_apply]
    simp
  have conj (M : Sun.M (Fin n)) :
      gram (V.val*M*star V.val) = V.val * gram M * star V.val := by
    simp only [gram,star_mul,star_star,mul_assoc]
    rw [← mul_assoc (star V.val) V.val,V.property.1,one_mul]
  have C : x.val-1 = V.val*D*star V.val := by
    rw [e,show D = (diagU θ).val - 1 by
      unfold D diagU; rw [← diagonal_sub,diagonal_one],mul_sub,sub_mul,mul_one,V.property.2]
  refine ⟨V.val*A*star V.val,V.val*B*star V.val,?_,?_,?_,?_,?_⟩
  · change star _ = _
    simp [A,star_mul,star_eq_conjTranspose,diagonal_conjTranspose,Pi.star_def,mul_assoc]
  · change star _ = _
    simp [B,star_mul,star_eq_conjTranspose,diagonal_conjTranspose,Pi.star_def,mul_assoc]
  · rw [conj_trace,trace_diagonal,← Complex.ofReal_sum,← Complex.re_sum,hw]
    simp
  · rw [conj_trace,trace_diagonal,← Complex.ofReal_sum,← Complex.im_sum,hw]
    simp
  · rw [C,conj,he,mul_add,add_mul,conj,conj]

theorem energy_range (H : M (Fin n)) (u : G (Fin n)) :
    0 ≤ energy H u.val ∧ energy H u.val ≤ 2*ns H := by
  have e : energy H u.val = ns H - dot H (u.val*H) := by
    rw [energy,inner_sub_right]
    simp only [ns,dot,star_one,mul_one,star_mul,mul_assoc]
  have a : 0 ≤ ns (H-u.val*H) := ns_nonneg
  have b : 0 ≤ ns (H+u.val*H) := ns_nonneg
  have r : ns (u.val*H) = ns H := strip_left u H H
  rw [sq_sub,r] at a
  rw [ns_add,r] at b
  rw [e]
  constructor <;> linarith

theorem phi_lower (hn : 2 ≤ n) : 1 ≤ Phi n := le_csSup (bounded n) (endpoint hn)

theorem chord_bound (hn : 2 ≤ n) (x u : G (Fin n)) (hx : special x) (hu : special u)
    (hs : 0 < action u) :
    energy (x.val-1) u.val ≤ √(Phi n * action u)*ns (x.val-1) := by
  have lo := zero_le_one.trans (phi_lower hn)
  have bound (H : M (Fin n)) (hh : IsSelfAdjoint H) (hz : H.trace = 0) :
      energy H u.val ≤ √(Phi n * action u)*ns H := by
    rcases (show 0 ≤ ns H from ns_nonneg).eq_or_lt with h|h
    · rw [← h,mul_zero]
      linarith [(energy_range H u).2]
    · apply (ratio_le (energy_range H u).1 h hs lo).mp
      exact matrix_upper lo (fun _ h => le_csSup (bounded n) h)
        ⟨H,u,hh,hz,hu,h,hs,rfl⟩
  obtain ⟨A,B,a,b,c,d,e⟩ := split_chord x hx
  have m : ns (x.val-1) = ns A + ns B := by
    change tr (gram _) = tr (gram A) + tr (gram B)
    rw [e]; simp [tr]
  have k : energy (x.val-1) u.val = energy A u.val + energy B u.val := by
    change dot (gram _) _ = _
    rw [e,inner_add_left]
    rfl
  rw [m,k,mul_add]
  exact add_le_add (bound A a c) (bound B b d)

theorem algebra {s m e q p : ℝ} (hs : 0 < s) (he : e ≤ 2*m)
    (hq : 0 ≤ q) (hp : 0 ≤ p) (hr : 0 < 2*e-q)
    (h : e^2 ≤ p*s*m^2) (k : e^2 ≤ 2*s*q) :
    2*(2*e-q)^2 ≤ p*(4*m^2*(2*s+(m-e))) := by
  have ep : 0 < e := by linarith
  have u : e ≤ 4*s := le_of_mul_le_mul_left (by
    linarith only [k,mul_pos hs hr]) ep
  have aux : e^2-e*q/2 ≤ p*m^2*(s+(m-e)/2) := by
    apply le_of_mul_le_mul_left _ hs
    linarith only [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr h),
      mul_le_mul_of_nonneg_left k ep.le,
      mul_nonneg (show 0 ≤ p*s*m^2 by positivity) (sub_nonneg.mpr he)]
  linarith only [aux,mul_nonneg hq hr.le]

theorem finite_bound (hn : 2 ≤ n) (x u : G (Fin n)) (hx : special x) (hu : special u)
    (hr : 0 < (shape x u).R) :
    2*(shape x u).R^2 ≤ Phi n * (shape x u).P^2 := by
  let H := x.val-1
  have e : dot (gram H) u.val = ns H - energy H u.val := by
    rw [energy,inner_sub_right,show dot (H * star H) 1 = ns H by rw [dot,star_one,mul_one]; rfl,sub_sub_cancel]
    rfl
  have h : ns (1-u.val) = 2*action u := by
    have t := chord 1 u
    rw [cost_comm,cost_action,inv_one,mul_one] at t
    exact t
  have k : energy H u.val ^ 2 ≤ 2 * action u * ns (gram H) := by
    have a := (sq_le_sq₀ (energy_range H u).1
      (by positivity : 0 ≤ ‖gram H‖ * ‖1-u.val‖)).mpr (dot_le (gram H) (1-u.val))
    rw [mul_pow,← ns_eq,← ns_eq,h,mul_comm (ns _)] at a
    exact a
  rw [shape_R] at hr ⊢
  rw [shape_P,e]
  have q : 0 ≤ ns (gram H) := ns_nonneg
  have a : 0 < action u := by
    apply pos_of_mul_pos_left (b := ns (gram H)) _ q
    have p : 0 < energy H u.val := by change 0 < 2 * energy H u.val - ns (gram H) at hr; linarith
    linarith only [k,sq_pos_of_pos p]
  have low := zero_le_one.trans (phi_lower hn)
  have b := (sq_le_sq₀ (energy_range H u).1 (mul_nonneg (sqrt_nonneg _) ns_nonneg)).mpr
    (chord_bound hn x u hx hu a)
  rw [mul_pow,sq_sqrt (mul_nonneg low a.le)] at b
  exact algebra a (energy_range H u).2 q low hr b k
end Singular
end Sun
