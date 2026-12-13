module
public import Sun.SingularBound

/-! The exact first rank for a strict singular-limit violation. -/
@[expose] public noncomputable section
namespace Sun
namespace Singular
open Real Finset

def quotient (energy mass total : ℝ) := (energy/mass)^2 / total

def values (n : ℕ) : Set ℝ :=
  {r | ∃ α θ : Fin n → ℝ, (∑ i, α i) = 0 ∧ cis (∑ i, θ i) = 1 ∧
    0 < (∑ i, α i^2) ∧ 0 < (∑ i, (1-cos (θ i))) ∧
    quotient (∑ i, (1-cos (θ i))*α i^2) (∑ i, α i^2) (∑ i, (1-cos (θ i))) = r}

def Phi (n : ℕ) := sSup (values n)

theorem cis_sum {n : ℕ} (θ : Fin n → ℝ) : ∏ i, cis (θ i) = cis (∑ i, θ i) := by
  simp [cis,Complex.ofReal_sum,sum_mul,Complex.exp_sum]

theorem quotient_le {e m s : ℝ} (he : 0 ≤ e) (hm : 0 < m) (hs : 0 < s) :
    quotient e m s ≤ 1 ↔ e ≤ √s*m := by
  rw [quotient,div_le_iff₀ hs,one_mul,← div_le_iff₀ hm,← sq_le_sq₀
    (div_nonneg he hm.le) (sqrt_nonneg s),sq_sqrt hs.le]

theorem bounded (n : ℕ) : BddAbove (values n) := by
  refine ⟨2,?_⟩
  rintro r ⟨α,θ,_,_,hm,hs,rfl⟩
  let d (i) := 1-cos (θ i)
  have hd (i) : 0 ≤ d i := sub_nonneg.mpr (cos_le_one _)
  let s := ∑ i, d i
  let m := ∑ i, α i^2
  let e := ∑ i, d i*α i^2
  have pos : 0 ≤ e := sum_nonneg fun i _ => mul_nonneg (hd i) (sq_nonneg _)
  have aux (b : ℝ) (h : ∀ i, d i ≤ b) : e/m ≤ b := by
    apply (div_le_iff₀ hm).mpr
    rw [mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)
  have a := aux s fun i => single_le_sum (f := d) (fun j _ => hd j) (mem_univ i)
  have b := aux 2 fun i => by unfold d; linarith [neg_one_le_cos (θ i)]
  change quotient e m s ≤ 2
  rw [quotient,div_le_iff₀ hs,sq]
  exact mul_le_mul b a (div_nonneg pos hm.le) (by norm_num)

theorem pad {m n : ℕ} (h : m ≤ n) : values m ⊆ values n := by
  induction n,h using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ n _ ih =>
    intro r hr
    obtain ⟨α,θ,hα,hθ,hm,hs,e⟩ := ih hr
    refine ⟨Fin.cons 0 α,Fin.cons 0 θ,?_⟩
    simpa only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,cos_zero,sub_self,zero_mul,zero_add,show (0:ℝ)^2=0 by norm_num] using (show (∑ i, α i) = 0 ∧ cis (∑ i, θ i) = 1 ∧
      0 < (∑ i, α i^2) ∧ 0 < (∑ i, (1-cos (θ i))) ∧
      quotient (∑ i, (1-cos (θ i))*α i^2) (∑ i, α i^2) (∑ i, (1-cos (θ i))) = r from
      ⟨hα,hθ,hm,hs,e⟩)

theorem endpoint {n : ℕ} (hn : 2 ≤ n) : 1 ∈ values n := by
  apply pad hn
  refine ⟨![1,-1],![π,-π],?_⟩
  norm_num [Fin.sum_univ_succ,cis_zero,quotient]

theorem maximum {n : ℕ} (hn : 2 ≤ n) (hl : n ≤ 5) : IsGreatest (values n) 1 := by
  refine ⟨endpoint hn,?_⟩
  rintro r ⟨α,θ,ha,ht,hm,hs,rfl⟩
  rw [quotient_le (sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (cos_le_one _))
    (sq_nonneg _)) hm hs]
  simpa only [loss,cis_re] using compression hn hl (fun i => cis (θ i))
    (fun _ => Complex.norm_exp_ofReal_mul_I _) ((cis_sum θ).trans ht) α ha

theorem six_witness : (439174075254/439117578125 : ℝ) ∈ values 6 := by
  let t := arccos (21/25)
  have ht : cos t = 21/25 := cos_arccos (by norm_num) (by norm_num)
  refine ⟨![5,-1,-1,-1,-1,-1],![5*t,-t,-t,-t,-t,-t],?_⟩
  norm_num [Fin.sum_univ_succ,quotient,Six.five,ht,Six.T]
  ring_nf
  simp [cis_zero]

theorem phase {n : ℕ} (hn : 2 ≤ n) :
    (n ≤ 5 → Phi n = 1) ∧ (6 ≤ n → 1 < Phi n) := by
  refine ⟨fun hl => (maximum hn hl).csSup_eq,fun hh => ?_⟩
  exact lt_of_lt_of_le (by norm_num) (le_csSup (bounded n) (pad hh six_witness))
end Singular
end Sun
