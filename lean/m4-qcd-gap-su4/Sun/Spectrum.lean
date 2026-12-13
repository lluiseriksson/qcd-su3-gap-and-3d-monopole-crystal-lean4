module
public import Sun.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

@[expose] public noncomputable section
namespace Sun
open Matrix Polynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem eval_square (A : M ι) (t : ℂ) :
    eval (t^2) (A^2).charpoly = eval t A.charpoly * ((-1)^Fintype.card ι * eval (-t) A.charpoly) := by
  simp only [eval_charpoly, ← det_neg, ← det_mul, map_pow, map_neg, neg_sub, sub_neg_eq_add]
  congr 1
  rw [add_comm A, sub_mul, mul_add, mul_add, scalar_comm t (fun _ => Commute.all ..) A,sq,sq]
  abel

open scoped Matrix.Norms.L2Operator in
theorem spectral_data (x : G ι) :
    ∃ v : Fin (Fintype.card ι) → ℂ, (∀ i, ‖v i‖ = 1) ∧
    (∏ i, v i) = (x : M ι).det ∧ tr (x : M ι) = ∑ i, (v i).re ∧
    tr ((x : M ι)^2) = ∑ i, (v i ^ 2).re := by
  let A : M ι := x
  have sp := IsAlgClosed.splits A.charpoly
  let l := A.charpoly.roots.toList
  have hl : l.length = Fintype.card ι := by
    rw [← charpoly_natDegree_eq_dim A, sp.natDegree_eq_card_roots]
    exact Multiset.length_toList _
  obtain ⟨v,hv⟩ : ∃ v : Fin (Fintype.card ι) → ℂ, List.ofFn v = l := by
    rw [← hl]
    exact ⟨l.get,List.ofFn_get _⟩
  let D := diagonal v
  have eq : A.charpoly = D.charpoly := by
    rw [show D = diagonal v from rfl, charpoly_diagonal, sp.eq_prod_roots_of_monic A.charpoly_monic,
      ← Multiset.coe_toList A.charpoly.roots, ← show List.ofFn v = A.charpoly.roots.toList from hv,
      Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
    rfl
  have eq2 : (A^2).charpoly = (D^2).charpoly := by
    apply Polynomial.funext
    intro r
    obtain ⟨t,rfl⟩ := IsAlgClosed.exists_pow_nat_eq r (show 0 < 2 by decide)
    rw [eval_square, eval_square, eq]
    simp
  have te {κ : Type} [Fintype κ] [DecidableEq κ] (B : M ι) (C : M κ)
      (h : B.charpoly = C.charpoly) : tr B = tr C := by
    unfold tr
    rw [trace_eq_neg_charpoly_nextCoeff, trace_eq_neg_charpoly_nextCoeff C,h]
  refine ⟨v,?_,?_,?_,?_⟩
  · intro i
    apply spectrum.norm_eq_one_of_unitary x.property
    apply Matrix.mem_spectrum_of_isRoot_charpoly
    apply (Polynomial.mem_roots A.charpoly_monic.ne_zero).mp
    rw [← Multiset.mem_toList, ← show List.ofFn v = A.charpoly.roots.toList from hv]
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  · change _ = A.det
    rw [← Matrix.det_diagonal, det_eq_sign_charpoly_coeff, det_eq_sign_charpoly_coeff A, eq]
    simp [D]
  · change tr A = _
    rw [te A D eq]
    simp [tr,D,Complex.re_sum]
  · change tr (A^2) = _
    rw [te _ _ eq2]
    simp [tr,D,sq,diagonal_mul_diagonal,Complex.re_sum]

theorem moments (x : G ι) (hx : (x : M ι).det = 1) :
    ∃ v : Fin (Fintype.card ι) → ℂ, (∀ i, ‖v i‖ = 1) ∧ (∏ i, v i) = 1 ∧
    ns ((x : M ι)-1) = ∑ i, ‖v i - 1‖^2 ∧
    ns (((x : M ι)-1)*star ((x : M ι)-1)) = ∑ i, (‖v i - 1‖^2)^2 := by
  obtain ⟨v,hu,hp,ht,ht2⟩ := spectral_data x
  have e (i) : ‖v i - 1‖^2 = 2 - 2*(v i).re ∧
      (‖v i - 1‖^2)^2 = 6 - 8*(v i).re + 2*(v i^2).re := by
    have h := congrArg (· ^ 2) (hu i)
    simp only [Complex.sq_norm, Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im,sub_zero] at h ⊢
    have e₁ : ((v i).re-1)*((v i).re-1)+(v i).im*(v i).im = 2-2*(v i).re := by linarith
    refine ⟨e₁,?_⟩
    rw [e₁, sq (v i),Complex.mul_re]
    linarith
  have h1 : tr (1 : M ι) = dim ι := by simp [tr,dim]
  have h2 : tr (star (x : M ι)*star (x : M ι)) = tr ((x : M ι)^2) := by
    rw [← star_mul,tr_star,sq]
  have ts (a b : M ι) : tr (a-b) = tr a - tr b := by simp [tr]
  refine ⟨v,hu,hp.trans hx,?_,?_⟩
  · simp only [fun i => (e i).1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← ht,
      ns,dot,star_sub,star_one,sub_mul,mul_sub,x.property.2,one_mul,mul_one,ts,h1,tr_star]
    simp [dim]
    ring
  · simp only [fun i => (e i).2, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← ht, ← ht2, ns,dot,star_star,star_sub,star_one,
      sub_mul,mul_sub,x.property.2,x.property.1,one_mul,mul_one,ts,h1,h2,tr_star]
    simp [dim,sq]
    ring
end Sun
