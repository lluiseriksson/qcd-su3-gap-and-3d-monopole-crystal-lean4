module
public import Sun.Blocks
public import Mathlib.Tactic.FinCases
@[expose] public noncomputable section
namespace Sun
open Matrix Quaternion

def rho (q : ℍ) : M (Fin 2) :=
  !![⟨q.re,q.imI⟩, ⟨q.imJ,q.imK⟩; ⟨-q.imJ,q.imK⟩, ⟨q.re,-q.imI⟩]

theorem rho_mul (p q : ℍ) : rho p * rho q = rho (p*q) := by
  rw [rho,rho,rho,mul_fin_two]
  apply Matrix.ext; intro i j; apply Complex.ext <;> fin_cases i <;> fin_cases j <;>
    simp <;> ring

theorem rho_star (q : ℍ) : star (rho q) = rho (star q) := by
  apply Matrix.ext; intro i j; apply Complex.ext <;> fin_cases i <;> fin_cases j <;>
    simp [rho]

theorem rho_one : rho 1 = 1 := by
  apply Matrix.ext; intro i j; apply Complex.ext <;> fin_cases i <;> fin_cases j <;> simp [rho]

def liftQ (p : ThreeCube.G) : G (Fin 2) :=
  ⟨rho p.val, by rw [Unitary.mem_iff,rho_star,rho_mul,rho_mul,p.property.1,p.property.2,rho_one]
                 exact ⟨rfl,rfl⟩⟩

theorem liftQ_special (p : ThreeCube.G) : special (liftQ p) := by
  change (rho p.val).det = 1
  have he := ThreeCube.unit_sq p
  rw [normSq_def'] at he
  rw [det_fin_two]
  apply Complex.ext <;> simp [rho, Complex.mul_re,Complex.mul_im] <;> linarith only [he]

theorem rho_tr (p : ℍ) : tr (rho p) = 2*p.re := by simp [tr,trace_fin_two,rho]; ring

theorem rho_cost (p q : ThreeCube.G) : cost (liftQ p) (liftQ q) = 2*ThreeCube.cost p q := by
  simp only [cost,dot,liftQ,rho_star,rho_mul,rho_tr,dim,Fintype.card_fin,
    ThreeCube.cost,Quaternion.inner_def]
  norm_num
  ring

def liftHex (h : ThreeCube.Hex) : Hex (Fin 2) :=
  ⟨liftQ h.a,liftQ h.b,liftQ h.c,liftQ h.d,liftQ h.e,liftQ h.f⟩

theorem lift_actions (h : ThreeCube.Hex) :
    (liftHex h).SU ∧ (liftHex h).Sf = 2*h.Sf ∧ (liftHex h).Sh = 2*h.Sh := by
  refine ⟨⟨liftQ_special _,liftQ_special _,liftQ_special _,liftQ_special _,
    liftQ_special _,liftQ_special _⟩,?_⟩
  simp only [Hex.Sf,Hex.Sh,liftHex,rho_cost,ThreeCube.Hex.Sf,ThreeCube.Hex.Sh]
  simp only [Hex.W,liftQ,rho_mul,rho_star,rho_tr,ThreeCube.Hex.W,dim,Fintype.card_fin]
  norm_num
  constructor <;> ring

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem embedded (hn : 2 ≤ Fintype.card ι) (s : ℝ) (hs : 0 ≤ s) (hu : s ≤ 6/dim ι) :
    ∃ h : Hex ι, h.SU ∧ h.faces = s ∧
      h.equators - 2*s = √(dim ι/2) * (2/(3*√3)) * s * √s := by
  have hd : 0 < dim ι := by exact_mod_cast (show 0 < Fintype.card ι by omega)
  have hlo : 0 ≤ dim ι/2*s := by positivity
  have hhi : dim ι/2*s ≤ 3 := by linarith [(le_div_iff₀ hd).mp hu]
  obtain ⟨x,hf,hh⟩ := ThreeCube.p3_attains _ hlo hhi
  obtain ⟨a,b,c⟩ := lift_actions x
  obtain ⟨y,d,e,f⟩ := pad (x := liftHex x) (κ := ι) (by simpa using hn)
  refine ⟨y,d a,?_,?_⟩
  · rw [Hex.faces,e,b,hf]; field_simp
  · rw [Hex.equators,f,c,hh,ThreeCube.curve_formula _ hlo,Real.sqrt_mul (by positivity)]
    field_simp
    ring

theorem stacked (m : ℕ) :
    ∃ h : Hex (Fin (2*m)), h.SU ∧ h.Sf = 6*m ∧ h.Sh = 16*m := by
  induction m with
  | zero =>
    use emptyHex _
    simpa using empty_actions (Fin (2*0))
  | succ m ih =>
    obtain ⟨x,hx,fx,ex⟩ := ih
    let y := liftHex (ThreeCube.family 1 zero_le_one le_rfl)
    obtain ⟨hy,fy,ey⟩ := lift_actions (ThreeCube.family 1 zero_le_one le_rfl)
    rw [ThreeCube.p3_endpoint.1] at fy
    rw [ThreeCube.p3_endpoint.2] at ey
    obtain ⟨z,hz,fz,ez⟩ := pad (x := x.joined y) (κ := Fin (2*(m+1))) (by
      simp only [Fintype.card_sum,Fintype.card_fin]; omega)
    refine ⟨z,hz (Hex.join_su hx hy),?_,?_⟩
    · rw [fz,(x.actions_add y).1,fx,fy,Nat.cast_succ]; ring
    · rw [ez,(x.actions_add y).2,ex,ey,Nat.cast_succ]; ring

theorem monopole [Nonempty ι] :
    ∃ h : Hex ι, h.SU ∧ h.equators - 2*h.faces = 4*↑(Fintype.card ι / 2)/dim ι := by
  obtain ⟨x,hx,fx,ex⟩ := stacked (Fintype.card ι / 2)
  obtain ⟨y,hy,fy,ey⟩ := pad (x := x) (κ := ι) (by rw [Fintype.card_fin]; omega)
  refine ⟨y,hy hx,?_⟩
  rw [Hex.faces,Hex.equators,fy,ey,ex,fx]
  ring
end Sun
