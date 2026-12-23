/-
The classes of paragraphs and their values under the homomorphism of a model.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Vectors.WordCells
import Canon.Lemmas.BordismPresentation.Universal.Carries

open CategoryTheory Bicategory SymmetricMonoidalComputad
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

universe w₁ v₁ u₁ u

noncomputable section

namespace BordismPresentation.WordCells

section Transport

variable {C D : Type*} [Bicategory C] [Bicategory D] {x x' y y' : C} {f g : x ⟶ y} {f' g' : x' ⟶ y'}

/-- A 2-cell, read along equalities of its ends. -/
theorem exists_heq (hx : x = x') (hy : y = y') (hf : HEq f f') (hg : HEq g g') (η : f ⟶ g) :
    ∃ η' : f' ⟶ g', HEq η η' := by
  subst hx hy
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  exact ⟨η, HEq.rfl⟩

/-- A pseudofunctor takes 2-cells equal along equalities of their ends to such. -/
theorem map₂_heq (G : C ⥤ᵖ D) (hx : x = x') (hy : y = y') (hf : HEq f f') (hg : HEq g g')
    {η : f ⟶ g} {η' : f' ⟶ g'} (h : HEq η η') : HEq (G.map₂ η) (G.map₂ η') := by
  subst hx hy
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  rw [eq_of_heq h]

end Transport

variable {P : SymmetricMonoidalPresentation.{u}} {a b : P.freeQuotient.carrier} {s t : a ⟶ b}

/-- The class of a paragraph. -/
theorem exists_paragraphCell (p : Paragraph P.gen₂ s t) :
    ∃ η : s ⟶ t, HEq ((Classification.freeCoordinates P).paragraph p) η :=
  exists_heq (evalWord_taut _ a) (evalWord_taut _ b) (evalSentence_taut _ s)
    (evalSentence_taut _ t) _

/-- The class of a paragraph. -/
def paragraphCell (p : Paragraph P.gen₂ s t) : s ⟶ t :=
  (exists_paragraphCell p).choose

variable {N : SymMonBicat.{w₁, v₁, u₁}}

/-- The homomorphism of a model takes the class of a paragraph to its value. -/
theorem map₂_paragraphCell (φ : P.Model N) (p : Paragraph P.gen₂ s t) :
    (hom φ).map₂ (paragraphCell p) = φ.paragraph p :=
  eq_of_heq ((map₂_heq (hom φ).toPseudofunctor (evalWord_taut _ a) (evalWord_taut _ b)
    (evalSentence_taut _ s) (evalSentence_taut _ t) (exists_paragraphCell p).choose_spec).symm.trans
      ((Classification.freeCoordinates P).homomorphism_map₂_paragraph φ p))

end BordismPresentation.WordCells

end
