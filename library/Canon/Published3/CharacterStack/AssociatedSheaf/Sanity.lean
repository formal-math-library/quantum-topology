import Canon.LanglandsStatement.SatakeFunctor.RepresentationSheaf
import Canon.Published3.CharacterStack.AssociatedSheaf
import Mathlib.RingTheory.Coalgebra.GroupLike

/-!
# Tests for the sheaf associated with a representation

* On the functions on `G` the points act by translation on the right.
* A character `χ` of `G` is a representation of dimension one, on which `g` acts by `χ(g)`.  Its
  sheaf is free of rank one, for the trivial character it is the structure sheaf, and the sheaves of
  different characters are not isomorphic.
-/

noncomputable section

namespace Published3.AssociatedSheafTests

open CategoryTheory AffineGroup MonoidalCategory
open scoped TensorProduct

universe u w

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {R : Type u} [CommRing R] [Algebra k R] {Γ : Type w} [Group Γ]

/-- The action on `1 ⊗ v`, in terms of the coaction of `v`. -/
theorem pointAction_one_tmul (V : Comod.{u, u, u} k H) (g : Points k H R) (v : V) :
    pointAction V R g (1 ⊗ₜ v) =
      TensorProduct.comm k V R (g.hom.toLinearMap.lTensor V (V.coact v)) :=
  (LinearMap.liftBaseChange_tmul _ _ _ _).trans (one_smul _ _)

/-- Agreement. On a representation of finite dimension the action is that of the first power of `G`,
which is used for the sheaves on the classifying stacks of powers. -/
theorem pointAction_eq_action (V : FDComod.{u, u} k H) (R : CommAlgCat.{u} k)
    (g : Fin 1 → HopfAlgebra.Points k H R) :
    (LanglandsStatement.PowerRepresentation.ofComodule V).action R g =
      pointAction V.toComod R (Points.of (g 0).1.ofConv) :=
  List.prod_singleton

/-- The functions on `G`, as a representation. -/
abbrev regular : Comod.{u, u, u} k H where
  carrier := H
  coact := Coalgebra.comul
  coassoc := Coalgebra.coassoc
  counit := Coalgebra.lTensor_counit_comp_comul

/-- A point `g` takes a function `f` to the function `x ↦ f (x * g)`. -/
theorem pointAction_regular (g x : Points k H R) (f : H) :
    Algebra.TensorProduct.lift (AlgHom.id k R) x.hom (fun _ _ => Commute.all _ _)
      (pointAction regular R g (1 ⊗ₜ f)) = (x * g).hom f := by
  rw [pointAction_one_tmul, Points.mul_hom]
  change _ = Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map x.hom g.hom
    (Coalgebra.comul (R := k) f))
  change Algebra.TensorProduct.lift (AlgHom.id k R) x.hom _ (TensorProduct.comm k H R
    (g.hom.toLinearMap.lTensor H (Coalgebra.comul (R := k) f))) = _
  generalize Coalgebra.comul (R := k) f = z
  induction z with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => simp [mul_comm]

/-- The representation of dimension one of a character `χ` of `G`. -/
abbrev character {χ : H} (hχ : IsGroupLikeElem k χ) : Comod.{u, u, u} k H where
  carrier := k
  coact := (TensorProduct.mk k k H).flip χ
  coassoc := by
    ext
    simp [hχ.comul_eq_tmul_self]
  counit := by
    ext
    simp [hχ.counit_eq_one]

/-- On the representation of a character `χ`, a point `g` acts by `χ(g)`. -/
theorem pointAction_character {χ : H} (hχ : IsGroupLikeElem k χ) (g : Points k H R) :
    pointAction (character hχ) R g (1 ⊗ₜ (1 : k)) = g.hom χ ⊗ₜ (1 : k) :=
  pointAction_one_tmul _ _ _

/-- The restriction of the associated sheaf along an arrow, on pure tensors. -/
theorem map_tmul (V : Comod.{u, u, u} k H) {p q : RepresentationPoint (points k H) Γ} (φ : p ⟶ q)
    (r : p.ring) (v : V) :
    ((associatedSheaf Γ).obj V).map φ (r ⊗ₜ[k] v) =
      (φ.map.hom r • pointAction V q.ring φ.elt (1 ⊗ₜ v) : q.ring ⊗[k] V) := by
  rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rfl

/-- The sheaf of a character is free of rank one at every point, and the arrow `(f, g)` takes the
function `r` to `f(r) * χ(g)`.  For the trivial character this is the structure sheaf. -/
theorem map_character {χ : H} (hχ : IsGroupLikeElem k χ) {p q : RepresentationPoint (points k H) Γ}
    (φ : p ⟶ q) (r : p.ring) :
    ((associatedSheaf Γ).obj (character hχ)).map φ (r ⊗ₜ[k] (1 : k)) =
      ((φ.map.hom r * Points.hom φ.elt χ) ⊗ₜ[k] (1 : k) : q.ring ⊗[k] k) := by
  refine (map_tmul (character hχ) φ r (1 : k)).trans ?_
  refine (congrArg (fun y : q.ring ⊗[k] k => φ.map.hom r • y)
    (pointAction_character hχ (R := q.ring) φ.elt)).trans ?_
  rw [TensorProduct.smul_tmul', smul_eq_mul]

/-- The sheaves of different characters are not isomorphic. -/
theorem eq_of_iso {χ ψ : H} (hχ : IsGroupLikeElem k χ) (hψ : IsGroupLikeElem k ψ)
    (α : (associatedSheaf Γ).obj (character hχ) ≅ (associatedSheaf Γ).obj (character hψ)) :
    χ = ψ := by
  -- the trivial representation over `k` and over `H`, with the universal point of `G`
  let p : RepresentationPoint (points k H) Γ := ⟨CommAlgCat.of k k, 1⟩
  let q : RepresentationPoint (points k H) Γ := ⟨CommAlgCat.of k H, 1⟩
  let φ (g : (points k H).obj (CommAlgCat.of k H)) : p ⟶ q :=
    ⟨CommAlgCat.ofHom (Algebra.ofId k H), g, fun γ => by simp [p, q]⟩
  obtain ⟨c, hc⟩ : ∃ c : k, α.hom.1 p ((1 : k) ⊗ₜ[k] (1 : k)) = (c ⊗ₜ[k] (1 : k) : k ⊗[k] k) := by
    refine ⟨TensorProduct.rid k k (α.hom.1 p ((1 : k) ⊗ₜ[k] (1 : k))), ?_⟩
    exact ((TensorProduct.rid k k).symm_apply_apply _).symm
  have hc0 : c ≠ 0 := by
    rintro rfl
    have h1 := congrArg (fun β => β.1 p ((1 : k) ⊗ₜ[k] (1 : k))) α.hom_inv_id
    have h2 : α.inv.1 p (α.hom.1 p ((1 : k) ⊗ₜ[k] (1 : k))) =
        ((1 : k) ⊗ₜ[k] (1 : k) : k ⊗[k] k) := h1
    rw [hc, TensorProduct.zero_tmul] at h2
    have h3 : TensorProduct.rid k k 0 = TensorProduct.rid k k (1 ⊗ₜ 1) :=
      congrArg _ ((map_zero (α.inv.1 p)).symm.trans h2)
    simp at h3
  have h1 (g : Points k H H) : α.hom.1 q (g.hom χ ⊗ₜ[k] (1 : k)) =
      ((algebraMap k H c * g.hom ψ) ⊗ₜ[k] (1 : k) : H ⊗[k] k) := by
    have h3 := map_character hχ (φ g) 1
    rw [map_one, one_mul] at h3
    exact (congrArg (α.hom.1 q) h3).symm.trans ((α.hom.2 (φ g) _).trans
      ((congrArg _ hc).trans (map_character hψ (φ g) c)))
  have h2 := h1 1
  rw [Points.one_hom_apply, Points.one_hom_apply, hχ.counit_eq_one, hψ.counit_eq_one, map_one,
    mul_one] at h2
  have h3 : χ • ((1 : H) ⊗ₜ[k] (1 : k)) = χ ⊗ₜ[k] (1 : k) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have h4 : ((algebraMap k H c * ψ) ⊗ₜ[k] (1 : k) : H ⊗[k] k) =
      χ • (algebraMap k H c ⊗ₜ[k] (1 : k)) :=
    (h1 (Points.of (AlgHom.id k H))).symm.trans ((congrArg (α.hom.1 q) h3).symm.trans
      (((α.hom.1 q).map_smul χ _).trans (congrArg (fun y : H ⊗[k] k => χ • y) h2)))
  have h5 := congrArg (TensorProduct.rid k H) h4
  rw [TensorProduct.smul_tmul', TensorProduct.rid_tmul, TensorProduct.rid_tmul, one_smul, one_smul,
    smul_eq_mul, mul_comm] at h5
  exact (((IsUnit.mk0 c hc0).map (algebraMap k H)).mul_right_cancel h5).symm

end Published3.AssociatedSheafTests

end
