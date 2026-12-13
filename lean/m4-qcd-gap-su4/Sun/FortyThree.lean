module
public import Sun.Extensions

/-! A rational Chebyshev certificate at rank 43. -/
@[expose] public noncomputable section
namespace Sun.FortyThree
open Real Matrix

def r : ℚ := 225999/226000
def t := arccos (r : ℝ)
def q (x : ℝ) := join (ph 1 (42*x)) (ph 42 (-x))
def L (x : ℝ) := 1-cos (42*x)+42*(1-cos x)
def shape (x : ℝ) : Hex (Fin 1 ⊕ Fin 42) :=
  ⟨q 0,q (8*x),q (16*x),q (25*x),q (33*x),q (41*x)⟩

theorem su (x : ℝ) : special (q x) := by
  change (block (ph 1 (42*x)).val (ph 42 (-x)).val).det = 1
  rw [block,det_fromBlocks_zero₂₁,ph_det,ph_det,cis_add]
  convert cis_zero using 2
  norm_num

theorem qcost (a b : ℝ) : cost (q a) (q b) = L (b-a) := by
  rw [cost_comm,q,q,join_cost,ph_cost,ph_cost,L,mul_sub 42 b a,
    show -b - -a = -(b-a) by ring,cos_neg]
  norm_num

theorem actions (x : ℝ) :
    (shape x).Sf = 4*L (8*x)+L (9*x)+L (41*x) ∧ (shape x).Sh = 4*L (25*x) := by
  have aux (n : ℕ) (a b c : ℝ) : (ph n a).val * star (ph n b).val * (ph n c).val =
      (ph n (a-b+c)).val := by
    simp only [ph,star_eq_conjTranspose,diagonal_conjTranspose,diagonal_mul_diagonal,
      Pi.star_apply,cis_star,cis_add,sub_eq_add_neg]
  have qt (a b c : ℝ) : tri (q a) (q b) (q c) = (q (a-b+c)).val := by
    simp only [q,tri,join,block_star,block_mul,aux]
    ring_nf
  have h : dim (Fin 1 ⊕ Fin 42) - tr (shape x).W = L (25*x) := by
    rw [Hex.W_split]
    simp only [shape,qt]
    rw [show 0-8*x+16*x = 8*x by ring,show 41*x-33*x+25*x = 33*x by ring]
    exact (qcost (8*x) (33*x)).trans (by ring_nf)
  rw [Hex.Sf,Hex.Sh,h]
  simp only [shape,qcost,sub_zero,zero_sub,show L (-(41*x)) = L (41*x) by simp [L]]
  constructor <;> ring_nf

def C (n : ℕ) : ℚ :=
  if n = 0 then 1 else if n = 1 then r else
    2*C (n/2+n%2)*C (n/2) - (if n%2 = 0 then 1 else r)
termination_by n
decreasing_by all_goals omega

theorem C_correct (n : ℕ) : cos (n*t) = (C n : ℝ) := by
  have ht : cos t = (r : ℝ) := cos_arccos (by norm_num [r]) (by norm_num [r])
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [C]
    split
    · subst n; simp
    split
    · subst n; simp [ht]
    have e := cos_add_cos (n*t) (↑(n%2)*t)
    have h₁ : (↑n*t+↑(n%2)*t)/2 = (↑(n/2+n%2) : ℝ)*t := by
      have a : (n:ℝ)+↑(n%2) = 2*↑(n/2+n%2) := by exact_mod_cast (show n+n%2=2*(n/2+n%2) by omega)
      linear_combination t/2*a
    have h₂ : (↑n*t-↑(n%2)*t)/2 = (↑(n/2) : ℝ)*t := by
      have a : (n:ℝ) = 2*↑(n/2)+↑(n%2) := by exact_mod_cast (show n=2*(n/2)+n%2 by omega)
      linear_combination t/2*a
    rw [h₁,h₂,ih (n/2+n%2) (by omega),ih (n/2) (by omega)] at e
    by_cases hn : n%2 = 0
    · simp [hn] at e ⊢
      linarith
    · have h : n%2 = 1 := by omega
      simp [h,ht] at e ⊢
      linarith

def B (j : ℕ) : ℚ := 1-C (42*j)+42*(1-C j)
def f := 4*B 8+B 9+B 41
def g := 4*B 25-2*f
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem cert : f < 339/100 ∧ 17/10 < g := by decide +kernel

theorem cost_cast (k : ℕ) : L (↑k*t) = (B k : ℝ) := by
  rw [L,← mul_assoc,show 42*(k:ℝ) = ↑(42*k : ℕ) by push_cast; rfl,C_correct,C_correct]
  simp [B]

theorem failure {ι : Type} [Fintype ι] [DecidableEq ι] (hn : 43 ≤ Fintype.card ι) :
    ∃ h : Hex ι, h.SU ∧ 0 < h.Sh - 2*h.Sf ∧
      2*h.Sf^3 < 27*(h.Sh - 2*h.Sf)^2 := by
  obtain ⟨y,hy,fy,ey⟩ := pad (x := shape t) (κ := ι) (by simpa using hn)
  have su' : (shape t).SU := ⟨su _,su _,su _,su _,su _,su _⟩
  have a : y.Sf = (f : ℝ) := by
    rw [fy,(actions ..).1]
    simp only [f,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,← cost_cast,Nat.cast_ofNat]
  have b : y.Sh-2*y.Sf = (g : ℝ) := by
    rw [ey,(actions ..).2,a]
    simp only [g,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat,← cost_cast,Nat.cast_ofNat]
  have u : y.Sf < 339/100 := by rw [a]; simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr cert.1
  have v : 17/10 < y.Sh-2*y.Sf := by rw [b]; simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr cert.2
  refine ⟨y,hy su',by linarith,?_⟩
  linarith only [pow_le_pow_left₀ y.Sf_nonneg u.le 3,
    pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 17/10) v.le 2]
end Sun.FortyThree
