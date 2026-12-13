module
public import Sun.Sharp

@[expose] public noncomputable section
namespace Sun
open Matrix
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem Hex.add_RP (h : Hex ι) (g : Hex κ) :
    (h.joined g).R = h.R+g.R ∧
    (h.joined g).N0^2 = h.N0^2 + g.N0^2 ∧ (h.joined g).N1^2 = h.N1^2 + g.N1^2 ∧
    (h.joined g).N2^2 = h.N2^2 + g.N2^2 := by
  have ha (x x' : M ι) (y y' : M κ) : block x y + block x' y' = block (x+x') (y+y') := by
    simp [block,fromBlocks_add]
  have hs (x x' : M ι) (y y' : M κ) : block x y - block x' y' = block (x-x') (y-y') := by
    rw [sub_eq_iff_eq_add,ha,sub_add_cancel,sub_add_cancel]
  simp only [N0_sq,N1_sq,N2_sq,joined,join_cost]
  simp only [R,z,W,join,ha,hs,ns,dot,block_star,block_mul,block_tr,
    dim,Fintype.card_sum,Nat.cast_add]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem Hex.rename_RP (h : Hex ι) (e : ι ≃ κ) :
    (h.renamed e).R = h.R ∧ (h.renamed e).P = h.P := by
  let f := reindexAlgEquiv ℂ ℂ e
  have he (z : M ι) : star (f z) = f (star z) := conjTranspose_reindex e e _
  have ht (z : M ι) : tr (f z) = tr z :=
    congrArg Complex.re (Equiv.sum_comp e.symm (fun i => z i i))
  have hr (z : G ι) : (rename e z).val = f z.val := rfl
  simp only [P,N0,N1,N2,R,z,ns,cost,dot,W,renamed,hr,he,← map_mul,← map_add,← map_sub,ht,
    dim,Fintype.card_congr e,and_self]

theorem product_failure (hn : 6 ≤ Fintype.card ι) :
    ∃ h : Hex ι, h.SU ∧ 0 < h.R ∧ h.P^2 < 2*h.R^2 := by
  obtain ⟨h,hs,hr,hp⟩ := Six.counterexample
  let J := Fin (Fintype.card ι - 6)
  let e : (Six.I6 ⊕ J) ≃ ι := Fintype.equivOfCardEq (by
    simp only [Six.I6,J,Fintype.card_sum,Fintype.card_fin]; omega)
  let y := h.joined (emptyHex J)
  obtain ⟨a,b,c,d⟩ := h.add_RP (emptyHex J)
  have he : (emptyHex J).R = 0 ∧ (emptyHex J).N0 = 0 ∧ (emptyHex J).N1 = 0 ∧
      (emptyHex J).N2 = 0 := by
    simp [Hex.R,Hex.W,Hex.z,Hex.N0,Hex.N1,Hex.N2,emptyHex,ns,dot,tr,cost,dim]
  rw [he.1,add_zero] at a
  refine ⟨y.renamed e,y.renamed_su e (Hex.join_su hs (empty_actions J).1),?_⟩
  rw [(y.rename_RP e).1,(y.rename_RP e).2,a]
  refine ⟨hr,?_⟩
  rw [Hex.P,mul_pow,mul_pow,mul_pow,b,c,d,he.2.1,he.2.2.1,he.2.2.2]
  unfold Hex.P at hp
  linarith only [hp]

theorem odd_failure (hn : 19 ≤ Fintype.card ι) (ho : Odd (Fintype.card ι)) :
    ∃ h : Hex ι, h.SU ∧ 4*↑(Fintype.card ι / 2)/dim ι < h.equators - 2*h.faces := by
  obtain ⟨h,hs,hg⟩ := odd_example
  let m := (Fintype.card ι - 19)/2
  obtain ⟨y,hy,fy,ey⟩ := stacked m
  obtain ⟨u,hu,fu,eu⟩ := pad (x := h.joined y) (κ := ι) (by
    simp only [Fintype.card_sum,Fintype.card_fin]; unfold m; omega)
  refine ⟨u,hu (Hex.join_su hs hy),?_⟩
  have hd : 0 < dim ι := by exact_mod_cast (show 0 < Fintype.card ι by omega)
  have he : Fintype.card ι / 2 = 9+m := by obtain ⟨k,hk⟩ := ho; unfold m; omega
  rw [Hex.equators,Hex.faces,fu,eu,(Hex.actions_add ..).1,(Hex.actions_add ..).2,fy,ey,he]
  norm_num [dim,Hex.equators,Hex.faces] at hg
  push_cast
  field_simp
  linarith only [hg]
end Sun
