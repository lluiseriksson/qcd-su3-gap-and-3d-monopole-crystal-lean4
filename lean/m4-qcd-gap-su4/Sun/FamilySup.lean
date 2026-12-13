module
public import Sun.FiniteFamily

@[expose] public noncomputable section
namespace Sun
namespace Singular
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator
variable {n : ℕ}

theorem eventually_positive {H : M (Fin n)} (hh : IsSelfAdjoint H) (u : G (Fin n))
    (he : 0 < energy H u.val) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < (shape (flow hh t) u).R := by
  let f (p : ℝ × M (Fin n)) := 2*energy p.2 u.val - p.1^2 * ns (gram p.2)
  have hc : Continuous f := by unfold f energy gram ns dot tr; fun_prop
  have a : 0 < f (0,Complex.I • H) := by
    have e : energy (Complex.I • H) u.val = energy H u.val :=
      congrArg (fun A => dot A (1-u.val)) (i_gram H).1
    simp [f,e,he]
  have h := (hasDerivAt_exp_smul_const (Complex.I • H) (0:ℝ)).tendsto_slope_zero
  simp only [zero_smul,exp_zero,one_mul,zero_add] at h
  have t : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ev := ((hc.tendsto _).comp (t.prodMk_nhds
    (h.mono_left (nhdsGT_le_nhdsNE 0)))).eventually_const_lt a
  filter_upwards [self_mem_nhdsWithin,ev] with s hs hr
  have hp : 0 < s := hs
  let X := (flow hh s).val-1
  let B := s⁻¹ • X
  have eq : X = s • B := (smul_inv_smul₀ hp.ne' _).symm
  have gr : gram X = s^2 • gram B := by
    rw [eq,gram,star_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul,sq]; rfl
  change 0 < 2*energy B u.val-s^2*ns (gram B) at hr
  rw [shape_R]
  change 0 < 2*dot (gram X) (1-u.val) - ns (gram X)
  rw [gr,inner_smul,ns,inner_smul,real_inner_comm (s^2 • gram B) (gram B),inner_smul]
  change 0 < 2*dot (gram B) (1-u.val)-s^2*dot (gram B) (gram B) at hr
  linarith only [mul_pos (sq_pos_of_pos hp) hr]

def positiveRatio (h : Hex (Fin n)) := if 0 < h.R then ratio h else 0

def finiteValues (n : ℕ) : Set ℝ :=
  {r | ∃ x u : G (Fin n), special x ∧ special u ∧ positiveRatio (shape x u) = r}

theorem family_lub (hn : 2 ≤ n) : IsLUB (finiteValues n) (Phi n) := by
  have lo : 0 ≤ Phi n := zero_le_one.trans (phi_lower hn)
  constructor
  · rintro _ ⟨x,u,hx,hu,rfl⟩
    unfold positiveRatio
    split
    · rename_i h
      by_cases e : (shape x u).P = 0
      · simp [ratio,e,lo]
      exact (div_le_iff₀ (sq_pos_of_ne_zero e)).mpr (finite_bound hn x u hx hu h)
    · exact lo
  · intro r hr
    have nonneg : 0 ≤ r := by
      have h : special (1 : G (Fin n)) := Matrix.det_one
      refine hr ⟨1,1,h,h,?_⟩
      simp [positiveRatio,shape_R,energy,gram,ns,dot,tr]
    rw [← matrix_sup hn]
    apply csSup_le ⟨1,scalar_subset n (endpoint hn)⟩
    rintro _ ⟨H,u,hh,hz,hu,hm,hs,rfl⟩
    rcases (energy_range H u).1.eq_or_lt with h|h
    · simpa [quotient,← h] using nonneg
    apply le_of_tendsto (product_limit hh hm u hs)
    filter_upwards [eventually_positive hh u h] with t ht
    exact hr ⟨flow hh t,u,flow_su hh hz t,hu,ite_eq_left ht⟩

theorem finite_phase (hn : 2 ≤ n) :
    (n ≤ 5 → sSup (finiteValues n) = 1) ∧ (6 ≤ n → 1 < sSup (finiteValues n)) := by
  have h : special (1 : G (Fin n)) := Matrix.det_one
  rw [(family_lub hn).csSup_eq ⟨_,1,1,h,h,rfl⟩]
  exact phase hn

theorem finite_product (hn : 2 ≤ n) (hl : n ≤ 5) (x u : G (Fin n))
    (hx : special x) (hu : special u) :
    (shape x u).defect ≤ 4*√((n:ℝ)/2)*(shape x u).pairs := by
  let h := shape x u
  have hp : 0 ≤ h.P := by unfold Hex.P Hex.N0 Hex.N1 Hex.N2; positivity
  have a : h.R ≤ √(1/2)*h.P := by
    rcases le_or_gt h.R 0 with l|l
    · exact l.trans (by positivity)
    have e := finite_bound hn x u hx hu l
    rw [(phase hn).1 hl] at e
    apply (sq_le_sq₀ l.le (by positivity : 0 ≤ √(1/2)*h.P)).mp
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
    change 2*h.R^2 ≤ 1*h.P^2 at e
    linarith
  have p : 0 < dim (Fin n) := by
    unfold dim; rw [Fintype.card_fin]; exact_mod_cast (show 0 < n by omega)
  have e : √((n:ℝ)/2) = √(dim (Fin n))*√(1/2) := by
    rw [← Real.sqrt_mul p.le,dim,Fintype.card_fin]; congr 1; ring
  change h.defect ≤ 4 * √((n:ℝ)/2)*h.pairs
  rw [e,Hex.defect,Hex.pairs,Real.sqrt_div (add_nonneg (cost_nonneg ..) (cost_nonneg ..)),
    Real.sqrt_div (add_nonneg (cost_nonneg ..) (cost_nonneg ..)),
    Real.sqrt_div (add_nonneg (cost_nonneg ..) (cost_nonneg ..))]
  refine (div_le_div_of_nonneg_right a p.le).trans_eq ?_
  unfold Hex.P Hex.N0 Hex.N1 Hex.N2
  field_simp
  rw [Real.sq_sqrt p.le]
end Singular
end Sun
