import Canon.Tangle.Higher.Evaluation
import Canon.TangleGeneral.Assembly.Proofs.Induction
import Canon.TangleGeneral.Local.Proofs.CellPushout
import Canon.TangleGeneral.Local.Proofs.Coherent
import Canon.TangleGeneral.Local.Proofs.Replacement

/-!
# Evaluation at the origin from the attachment of the framed point

The empty tangles with the cell of the framed point attached along its boundary map to all framed
tangles.  When restriction along this map is a weak equivalence on coherent transformations,
evaluation at the origin is a weak equivalence.

## Main results

* `TangleGeneral.isWeakEquivalence_pointedMap_of_desc`
* `TangleGeneral.isWeakEquivalence_evOrigin_of_attach`
-/

universe u

open CategoryTheory Simplicial Opposite Limits HigherCat HigherBord HigherTangle

noncomputable section

namespace TangleGeneral

variable {N : ℕ} {A₀ A B₀ B : NUpleSimplicialSpace.{u} N} {C : NUpleSimplicialSpace.{u} N}

/-- Restriction of pointed maps along a square is a weak equivalence when restriction of
coherent transformations along the map from the pushout of the square is. -/
theorem isWeakEquivalence_pointedMap_of_desc {i : B₀ ⟶ B} [Mono i] {j : A₀ ⟶ A} (f₀ : B₀ ⟶ A₀)
    (f : B ⟶ A) (w : i ≫ f = f₀ ≫ j) (hC : ∀ d, SSet.KanComplex (C.obj d))
    (h : IsWeakEquivalence
      (coherentNat.precomp (pushout.desc (f := f₀) (g := i) j f w.symm) C)) (x : C.Obj) :
    IsWeakEquivalence (pointedMapSpace.map f₀ f w C x) := by
  have hid : IsWeakEquivalence (coherentNat.precomp (𝟙 A₀) C) := by
    rw [coherentNat.precomp_id]
    exact isWeakEquivalence_id _
  have h₁ := Local.isWeakEquivalence_pointedMap (j := j) (i := pushout.inl f₀ i) (𝟙 A₀)
    (pushout.desc j f w.symm)
    ((pushout.inl_desc _ _ _).trans (Category.id_comp j).symm) hC hid h x
  have h₂ := h₁.comp
    (Local.isWeakEquivalence_pointedMap_of_isPushout (IsPushout.of_hasPushout f₀ i) hC x)
  rw [pointedMapSpace.map_comp] at h₂
  simpa only [Category.comp_id, pushout.inr_desc] using h₂

/-- The boundary of a representable is a subdiagram. -/
instance mono_representableBoundaryι (a : Fin N → SimplexCategory) :
    Mono (representableBoundaryι.{u} a) := by
  have (d : (Fin N → SimplexCategory)ᵒᵖ) : Mono ((representableBoundaryι.{u} a).app d) := by
    have (l : SimplexCategoryᵒᵖ) : Mono (((representableBoundaryι.{u} a).app d).app l) :=
      (mono_iff_injective _).2 fun _ _ e ↦ Subtype.ext e
    exact NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _

variable {k n : ℕ} {C : NUpleSimplicialSpace.{0} (k + n)}

/-- **Evaluation at the origin from restriction to the empty tangles and the framed point.** -/
theorem isWeakEquivalence_evOrigin_of_attach (hC : ∀ d, SSet.KanComplex (C.obj d))
    (h : IsWeakEquivalence (coherentNat.precomp
      (pushout.desc (Tang.empty 0 k n) (representable.desc (Tang.point 0 k n))
        (Tang.cellBoundary_point 0 k n).symm) C)) (x : C.Obj) :
    IsWeakEquivalence (evOrigin k n C x) :=
  isWeakEquivalence_pointedMap_of_desc _ _ _ hC h x

end TangleGeneral
