module
public import Sun.Exponential

/-! Exact cancellation of the order-two zero along the noncommuting singular family. -/
@[expose] public noncomputable section
namespace Sun
namespace Singular
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator
variable {n : ℕ}

def shape (x u : G (Fin n)) : Hex (Fin n) := ⟨x⁻¹,1,x,u,u,u⟩

theorem family_su {H : M (Fin n)} (hh : IsSelfAdjoint H) (hz : H.trace = 0)
    (u : G (Fin n)) (hu : special u) (t : ℝ) : (shape (flow hh t) u).SU := by
  unfold shape
  rw [flow_inv]
  exact ⟨flow_su hh hz _,Matrix.det_one,flow_su hh hz _,hu,hu,hu⟩

def gram (B : M (Fin n)) := B * star B

theorem gram_id (x : G (Fin n)) :
    gram (x.val-1) = 1+1-x.val-star x.val := by
  simp only [gram,star_sub,star_one,sub_mul,mul_sub,x.property.2,one_mul,mul_one]
  abel

theorem shape_R (x u : G (Fin n)) :
    (shape x u).R = 2 * energy (x.val-1) u.val - ns (gram (x.val-1)) := by
  have hw : dim (Fin n) - tr (shape x u).W = cost 1 u := by
    rw [Hex.word_action,cost_action]
    apply congrArg action
    simp only [shape]
    group
  have hz : (shape x u).z = 1-u.val-gram (x.val-1) := by
    rw [gram_id]
    change star x.val - 1 + x.val - u.val + u.val - u.val = _
    abel
  have h := chord 1 u
  change ns (1-u.val) = _ at h
  change _ = 2 * dot (gram (x.val-1)) (1-u.val) - _
  rw [Hex.R,hz,sq_sub,real_inner_comm (gram (x.val-1)) (1-u.val)]
  linarith only [hw,h]

theorem shape_P (x u : G (Fin n)) :
    (shape x u).P^2 = 4 * ns (x.val-1)^2 * (2*action u + dot (gram (x.val-1)) u.val) := by
  have refl (p : G (Fin n)) : cost p p = 0 := sub_eq_zero.mpr (unit_sq p).symm
  have a : cost x⁻¹ 1 = cost x 1 := by
    change dim (Fin n) - tr (star x.val * star (1 : M (Fin n))) =
      dim (Fin n) - tr (x.val * star (1 : M (Fin n)))
    rw [star_one,mul_one,mul_one,tr_star]
  have b : ns (x.val-1) = 2 * cost x 1 := chord x 1
  have c : cost x u + cost u x⁻¹ = 2*action u + dot (gram (x.val-1)) u.val := by
    rw [cost_comm u x⁻¹,gram_id,inner_sub_left,inner_sub_left,inner_add_left,
      show dot (1 : M (Fin n)) u.val = tr u.val by rw [dot,one_mul,tr_star]]
    change dim (Fin n) - dot x.val u.val + (dim (Fin n) - dot (star x.val) u.val) = _
    unfold action
    ring
  rw [Hex.P,mul_pow,mul_pow,mul_pow,Hex.N0_sq,Hex.N1_sq,Hex.N2_sq,← c,b]
  simp only [shape,refl,a,cost_comm (1 : G (Fin n)) x]
  ring

def ratio (h : Hex (Fin n)) := 2*h.R^2 / h.P^2

def regular (u : G (Fin n)) (p : ℝ × M (Fin n)) :=
  (2 * (2*energy p.2 u.val - p.1^2 * ns (gram p.2))^2) /
    (4 * (ns p.2)^2 * (2*action u + p.1^2 * dot (gram p.2) u.val))

theorem cancel (x u : G (Fin n)) {t : ℝ} (ht : t ≠ 0) :
    ratio (shape x u) = regular u (t,t⁻¹ • (x.val-1)) := by
  let B := t⁻¹ • (x.val-1)
  have he : x.val-1 = t • B := (smul_inv_smul₀ ht _).symm
  have gr : gram (t • B) = (t^2) • gram B := by
    rw [gram,star_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul,sq]; rfl
  have sc (r : ℝ) (A : M (Fin n)) : ns (r • A) = r^2 * ns A := by
    rw [ns,inner_smul,real_inner_comm _ A,inner_smul,ns]; ring
  change _ = regular u (t,B)
  rw [ratio,shape_R,shape_P,he,sc,gr,sc,inner_smul]
  change 2 * (2 * dot (gram (t • B)) (1-u.val) - _)^2 / _ = _
  rw [gr,inner_smul]
  simp only [regular,energy,gram]
  rw [show 2 * (2 * (t^2 * dot (B * star B) (1-u.val)) - (t^2)^2 * ns (B * star B))^2 =
    t^4 * (2 * (2*dot (B * star B) (1-u.val) - t^2 * ns (B * star B))^2) by ring]
  rw [show 4*(t^2*ns B)^2*(2*action u + t^2 * dot (B * star B) u.val) =
    t^4*(4*ns B^2*(2*action u + t^2 * dot (B * star B) u.val)) by ring,
    mul_div_mul_left _ _ (pow_ne_zero _ ht)]

theorem i_gram (H : M (Fin n)) :
    gram (Complex.I • H) = gram H ∧ ns (Complex.I • H) = ns H := by
  have g : gram (Complex.I • H) = gram H := by
    rw [gram,star_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.star_def,Complex.conj_I,
      mul_neg,Complex.I_mul_I,neg_neg,one_smul]; rfl
  exact ⟨g,congrArg tr g⟩

theorem regular_zero (H : M (Fin n)) (u : G (Fin n)) :
    regular u (0,Complex.I • H) = quotient (energy H u.val) (ns H) (action u) := by
  have e : energy (Complex.I • H) u.val = energy H u.val :=
    congrArg (fun A => dot A (1-u.val)) (i_gram H).1
  simp only [regular,e,(i_gram H).2,quotient,div_pow]
  ring

theorem product_limit {H : M (Fin n)} (hh : IsSelfAdjoint H) (hm : 0 < ns H)
    (u : G (Fin n)) (hu : 0 < action u) :
    Tendsto (fun t => ratio (shape (flow hh t) u)) (𝓝[>] (0:ℝ))
      (𝓝 (quotient (energy H u.val) (ns H) (action u))) := by
  have h := (hasDerivAt_exp_smul_const (Complex.I • H) (0:ℝ)).tendsto_slope_zero
  simp only [zero_smul,exp_zero,one_mul,zero_add] at h
  have e : ContinuousAt (regular u) (0,Complex.I • H) := by
    have d : 4 * ns (Complex.I • H)^2 *
        (2*action u + (0:ℝ)^2*dot (gram (Complex.I • H)) u.val) ≠ 0 := by
      rw [(i_gram H).2]
      simp only [show (0:ℝ)^2 = 0 by norm_num,zero_mul,add_zero]
      positivity
    unfold regular
    unfold energy gram ns dot tr
    fun_prop (disch := exact d)
  rw [← regular_zero]
  have t : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  apply (e.tendsto.comp (t.prodMk_nhds (h.mono_left (nhdsGT_le_nhdsNE 0)))).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (cancel (flow hh s) u (ne_of_gt hs)).symm
end Singular
end Sun
