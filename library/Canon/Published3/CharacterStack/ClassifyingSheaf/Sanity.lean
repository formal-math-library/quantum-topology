import Canon.Published3.CharacterStack.ClassifyingSheaf

/-!
# Tests for the sheaves on the classifying stack

* Sheaves with isomorphic fibre representations are isomorphic.
* The identification of a sheaf with the sheaf associated with its fibre, on the elements.
-/

noncomputable section

namespace Published3.ClassifyingSheafTests

open CategoryTheory AffineGroup TrivialPoints
open scoped TensorProduct

universe u w

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {R : Type u} [CommRing R] [Algebra k R] {Γ : Type w} [Group Γ]

/-- On `BG`, the sheaf is determined by the representation on its fibre. -/
theorem nonempty_iso_iff [Subsingleton Γ] (F F' : (representationPrestack (points k H) Γ).QCoh) :
    Nonempty (F ≅ F') ↔
      Nonempty ((fibreRepresentation Γ).obj F ≅ (fibreRepresentation Γ).obj F') :=
  ⟨fun ⟨e⟩ => ⟨(fibreRepresentation Γ).mapIso e⟩,
    fun ⟨e⟩ => ⟨(classifyingSheafEquivalence Γ).functor.preimageIso e⟩⟩

/-- The element `r ⊗ m` of the sheaf associated with the fibre of `F` is `r` times the restriction
of `m` along the algebra map. -/
theorem unitIso_inv_tmul (F : (representationPrestack (points k H) Unit).QCoh) (r : R)
    (m : At F (triv k H Unit k)) :
    ((classifyingSheafEquivalence Unit).unitIso.inv.app F).1 (triv k H Unit R) (r ⊗ₜ[k] m) =
      r • res F (arrow Unit (Algebra.ofId k R) 1) m :=
  frame_tmul F r m

end Published3.ClassifyingSheafTests

end
