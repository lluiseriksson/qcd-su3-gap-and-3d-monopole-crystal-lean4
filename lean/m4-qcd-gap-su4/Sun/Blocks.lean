module
public import Sun.Special
@[expose] public noncomputable section
namespace Sun
open Matrix
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def block (x : M ι) (y : M κ) : M (ι ⊕ κ) := fromBlocks x 0 0 y

omit [DecidableEq ι] [DecidableEq κ] in
theorem block_mul (x a : M ι) (y b : M κ) :
    block x y * block a b = block (x*a) (y*b) := by
  simp [block,fromBlocks_multiply]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem block_star (x : M ι) (y : M κ) : star (block x y) = block (star x) (star y) := by
  simp [block,star_eq_conjTranspose,fromBlocks_conjTranspose]

omit [DecidableEq ι] [DecidableEq κ] in
theorem block_tr (x : M ι) (y : M κ) : tr (block x y) = tr x + tr y := by
  simp [tr,trace,diag,block,Fintype.sum_sum_type]

def join (x : G ι) (y : G κ) : G (ι ⊕ κ) :=
  ⟨block x.val y.val, by
    rw [Unitary.mem_iff,block_star,block_mul,block_mul,x.property.1,x.property.2,
      y.property.1,y.property.2,block,fromBlocks_one]
    exact ⟨rfl,rfl⟩⟩

theorem join_special {x : G ι} {y : G κ} (hx : special x) (hy : special y) :
    special (join x y) := by
  unfold special at *
  simp only [join,block,det_fromBlocks_zero₂₁,hx,hy,one_mul]

theorem join_cost (x a : G ι) (y b : G κ) :
    cost (join x y) (join a b) = cost x a + cost y b := by
  simp only [cost,dot,join,block_star,block_mul,block_tr,dim,Fintype.card_sum,Nat.cast_add]
  ring

def Hex.joined (x : Hex ι) (y : Hex κ) : Hex (ι ⊕ κ) :=
  ⟨join x.a y.a,join x.b y.b,join x.c y.c,join x.d y.d,join x.e y.e,join x.f y.f⟩

theorem Hex.join_su {x : Hex ι} {y : Hex κ} (hx : x.SU) (hy : y.SU) : (x.joined y).SU := by
  obtain ⟨a,b,c,d,e,f⟩ := hx
  obtain ⟨a',b',c',d',e',f'⟩ := hy
  exact ⟨join_special a a',join_special b b',join_special c c',join_special d d',
    join_special e e',join_special f f'⟩

theorem Hex.actions_add (x : Hex ι) (y : Hex κ) :
    (x.joined y).Sf = x.Sf+y.Sf ∧ (x.joined y).Sh = x.Sh+y.Sh := by
  simp only [Sf,Sh,joined,join_cost]
  simp only [W,join,block_star,block_mul,block_tr,
    dim,Fintype.card_sum,Nat.cast_add]
  constructor <;> ring

def rename (e : ι ≃ κ) (x : G ι) : G κ :=
  let f := reindexAlgEquiv ℂ ℂ e
  have he : star (f x.val) = f (star x.val) := conjTranspose_reindex e e _
  ⟨f x.val, by
    rw [Unitary.mem_iff,he,← map_mul,← map_mul,x.property.1,x.property.2,map_one]
    exact ⟨rfl,rfl⟩⟩

theorem rename_special (e : ι ≃ κ) {x : G ι} (hx : special x) : special (rename e x) :=
  (det_reindex_self e x.val).trans hx

def Hex.renamed (x : Hex ι) (e : ι ≃ κ) : Hex κ :=
  ⟨rename e x.a,rename e x.b,rename e x.c,rename e x.d,rename e x.e,rename e x.f⟩

theorem Hex.renamed_su (x : Hex ι) (e : ι ≃ κ) (hx : x.SU) : (x.renamed e).SU := by
  obtain ⟨a,b,c,d,t,f⟩ := hx
  exact ⟨rename_special e a,rename_special e b,rename_special e c,rename_special e d,
    rename_special e t,rename_special e f⟩

theorem Hex.rename_actions (x : Hex ι) (e : ι ≃ κ) :
    (x.renamed e).Sf = x.Sf ∧ (x.renamed e).Sh = x.Sh := by
  let f := reindexAlgEquiv ℂ ℂ e
  have he (z : M ι) : star (f z) = f (star z) := conjTranspose_reindex e e _
  have ht (z : M ι) : tr (f z) = tr z :=
    congrArg Complex.re (Equiv.sum_comp e.symm (fun i => z i i))
  have hr (z : G ι) : (rename e z).val = f z.val := rfl
  simp only [Sf,Sh,cost,dot,W,renamed,hr,he,← map_mul,ht,dim,Fintype.card_congr e,and_self]

def emptyHex (ι : Type) [Fintype ι] [DecidableEq ι] : Hex ι := ⟨1,1,1,1,1,1⟩

theorem empty_actions (ι : Type) [Fintype ι] [DecidableEq ι] :
    (emptyHex ι).SU ∧ (emptyHex ι).Sf = 0 ∧ (emptyHex ι).Sh = 0 := by
  simp [Hex.SU,special,Hex.Sf,Hex.Sh,Hex.W,cost,dot,tr,emptyHex,dim]

theorem pad {x : Hex ι} (h : Fintype.card ι ≤ Fintype.card κ) :
    ∃ y : Hex κ, (x.SU → y.SU) ∧ y.Sf = x.Sf ∧ y.Sh = x.Sh := by
  let J := Fin (Fintype.card κ - Fintype.card ι)
  let e : (ι ⊕ J) ≃ κ := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum,J,Fintype.card_fin]; omega)
  let t := x.joined (emptyHex J)
  obtain ⟨hs,hf,hh⟩ := empty_actions J
  obtain ⟨a,b⟩ := x.actions_add (emptyHex J)
  obtain ⟨c,d⟩ := t.rename_actions e
  refine ⟨t.renamed e,fun hx => t.renamed_su e (Hex.join_su hx hs), c.trans ?_,d.trans ?_⟩
  · rw [a,hf,add_zero]
  · rw [b,hh,add_zero]
end Sun
