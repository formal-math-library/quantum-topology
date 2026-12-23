/-
The equivalence of the sheaves on the classifying stack of an affine group scheme with its
representations.
-/
import Canon.Published3.CharacterStack.FibreRepresentation

/-!
# Sheaves on the classifying stack

Let `G = Spec H` be an affine group scheme over a field `k`.  The quotient `[Hom(Γ, G) / G]` for a
trivial group `Γ` is the classifying stack `BG`.  A quasi-coherent sheaf on `BG` is determined by
its fibre at the base point, with the action of `G`.

## Main definitions

* `Published3.classifyingSheafEquivalence Γ`: the equivalence of the quasi-coherent sheaves on `BG`
  with the representations of `G`.
-/

open CategoryTheory AffineGroup
open scoped TensorProduct

universe u w

noncomputable section

namespace Published3

open TrivialPoints

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The **equivalence of the quasi-coherent sheaves on the classifying stack** `BG` with the
representations of the affine group scheme `G = Spec H` over a field `k`.  A sheaf goes to the
representation on its fibre, and a representation goes to the sheaf associated with it.  The sheaf
`F` is identified with the sheaf associated with its fibre `M`: the element `r ⊗ m` of the module
`R ⊗ M` at a point over `R` is `r` times the restriction of `m`.  The fibre `k ⊗ V` of the sheaf
associated with `V` is identified with `V`.

See more: gaitsgory-rozenblyum-vol1 p.8
Convention: the stack BG is given by its trivial torsors, as the quotient of the representations of a trivial group Γ. -/
def classifyingSheafEquivalence (Γ : Type w) [Group Γ] [Subsingleton Γ] :
    (representationPrestack (points k H) Γ).QCoh ≌ Comod.{u, u, u} k H where
  functor := fibreRepresentation Γ
  inverse := associatedSheaf Γ
  unitIso := NatIso.ofComponents
    (fun F =>
      { hom := ⟨fun x : RepresentationPoint (points k H) Γ => (frameAt F (base x)).symm.toLinearMap,
          frameAt_symm_res F⟩
        inv := ⟨fun x : RepresentationPoint (points k H) Γ => (frameAt F (base x)).toLinearMap,
          fun φ m => (res_frameAt_base F φ m).symm⟩
        hom_inv_id := Subtype.ext (funext fun x : RepresentationPoint (points k H) Γ =>
          LinearMap.ext (frameAt F (base x)).apply_symm_apply)
        inv_hom_id := Subtype.ext (funext fun x : RepresentationPoint (points k H) Γ =>
          LinearMap.ext (frameAt F (base x)).symm_apply_apply) })
    fun α => Subtype.ext (funext fun x : RepresentationPoint (points k H) Γ =>
      LinearMap.ext (frameAt_symm_app α (base x)))
  counitIso := NatIso.ofComponents
    (fun V => Comod.isoOfLinearEquiv (TensorProduct.lid k V)
      (ComodulePoints.coact_comp_of_translate (translate_fibreLid V _)))
    fun f => Comod.hom_ext (LinearMap.ext (fibreLid_fibreMap f))
  functor_unitIso_comp F := Comod.hom_ext (LinearMap.ext (lid_frame_symm F))

end Published3

end
