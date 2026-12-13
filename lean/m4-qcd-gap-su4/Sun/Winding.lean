module
public import Sun.Blocks
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public noncomputable section
namespace Sun
open Real Matrix
def cis (x : ℝ) : ℂ := Complex.exp (x * Complex.I)
theorem cis_add (x y : ℝ) : cis x * cis y = cis (x+y) := by
  simp [cis,add_mul,Complex.exp_add]
theorem cis_star (x : ℝ) : star (cis x) = cis (-x) := by
  simp [cis,← Complex.exp_conj]
theorem cis_zero : cis 0 = 1 := by simp [cis]
theorem cis_re (x : ℝ) : (cis x).re = cos x := Complex.exp_ofReal_mul_I_re _
theorem cis_pow (x : ℝ) (n : ℕ) : cis x ^ n = cis (n*x) := by
  simp [cis,← Complex.exp_nat_mul,mul_assoc]

def ph (n : ℕ) (x : ℝ) : G (Fin n) :=
  ⟨diagonal (fun _ => cis x), by
    simp only [Unitary.mem_iff,star_eq_conjTranspose,diagonal_conjTranspose,
      diagonal_mul_diagonal,Pi.star_apply,cis_star,cis_add,neg_add_cancel,add_neg_cancel,
      cis_zero,diagonal_one,and_self]⟩

theorem ph_cost (n : ℕ) (x y : ℝ) : cost (ph n x) (ph n y) = n*(1-cos (x-y)) := by
  simp only [cost,dot,ph,star_eq_conjTranspose,diagonal_conjTranspose,
    diagonal_mul_diagonal,Pi.star_apply,cis_star,cis_add,tr,trace_diagonal,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,
    cis_re,dim,Fintype.card_fin,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,sub_eq_add_neg]
  ring

theorem ph_det (n : ℕ) (x : ℝ) : (ph n x).val.det = cis (n*x) := by
  simp [ph,det_diagonal,cis_pow]

def path (n : ℕ) (x : ℝ) : Hex (Fin n) :=
  ⟨ph n 0,ph n x,ph n (2*x),ph n (3*x),ph n (4*x),ph n (5*x)⟩

def F (x : ℝ) := 5*(1-cos x)+(1-cos (5*x))
def H (x : ℝ) := 4*(1-cos (3*x))

theorem path_actions (n : ℕ) (x : ℝ) :
    (path n x).Sf = n*F x ∧ (path n x).Sh = n*H x := by
  have hw : tr (path n x).W = n * cos (3*x) := by
    simp only [Hex.W,path,ph,star_eq_conjTranspose,diagonal_conjTranspose,
      diagonal_mul_diagonal,Pi.star_apply,cis_star,cis_add,tr,trace_diagonal,
      Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,cis_re,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [show 0 + -x + 2*x + -(3*x) + 4*x + -(5*x) = -(3*x) by ring,cos_neg]
  rw [Hex.Sh,hw,Hex.Sf]
  simp only [path,ph_cost,dim,Fintype.card_fin,F,H]
  ring_nf
  simp only [cos_neg]
  constructor <;> ring

theorem path_SU (n : ℕ) (x : ℝ) (h : cis (n*x) = 1) : (path n x).SU := by
  have t (j : ℕ) : special (ph n (j*x)) := by
    rw [special,ph_det,mul_left_comm,← cis_pow,h,one_pow]
  have a := t 0; have b := t 1; have c := t 2; have d := t 3; have e := t 4; have f := t 5
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,zero_mul,one_mul] at a b c d e f
  exact ⟨a,b,c,d,e,f⟩

theorem sixth : F (π/3) = 3 ∧ H (π/3) = 8 := by
  rw [F,H,show 5*(π/3) = -(π/3) + 2*π by ring,cos_add_two_pi,cos_neg,cos_pi_div_three,
    show 3*(π/3) = π by ring,cos_pi]
  norm_num

theorem rank_one {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    ∃ h : Hex ι, h.Sf = 3 ∧ h.Sh = 8 := by
  obtain ⟨h,_,hf,hh⟩ := pad (x := path 1 (π/3)) (κ := ι) (by
    rw [Fintype.card_fin]; exact Fintype.card_pos)
  use h
  rw [hf,hh,(path_actions ..).1,(path_actions ..).2,sixth.1,sixth.2]
  norm_num

theorem full_winding {ι : Type} [Fintype ι] [DecidableEq ι] :
    ∃ h : Hex ι, h.Sf = 3*dim ι ∧ h.Sh = 8*dim ι := by
  obtain ⟨h,_,hf,hh⟩ := pad (x := path (Fintype.card ι) (π/3)) (κ := ι) (by simp)
  use h
  rw [hf,hh,(path_actions ..).1,(path_actions ..).2,sixth.1,sixth.2,dim]
  constructor <;> ring
end Sun
