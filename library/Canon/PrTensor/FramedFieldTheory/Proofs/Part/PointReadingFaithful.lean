/-
The reading of the fixed rows is faithful.
-/
import Canon.Lemmas.HigherCat.DiscreteHom
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkedRowFaithful

/-!
# Faithfulness of the reading of the fixed rows

When the rows of the 1-cells are complete, two morphisms of the fixed row with the same value
have their edges in one component, and over the discrete new objects of their ends a morphism is
the component of its edge.

## Main results

* `BraidedDualizability.FramedPart.injective_mapπ₀_mapSpace_fst`
* `BraidedDualizability.FramedPart.faithful_pointReading`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory HigherCat.NUpleSimplicialSpace

noncomputable section

namespace BraidedDualizability.FramedPart

/-- With objects equivalent to labels with constant paths, a morphism is the component of its
edge. -/
theorem injective_mapπ₀_mapSpace_fst {W : SimplicialObject SSet.{u}} (hW : IsSegalSpace W)
    {S : SSet.{u}} [SSet.KanComplex S] (hS : HasConstantPaths (S ⊗ S)) {ℓ : W _⦋0⦌ ⟶ S}
    (hℓ : IsWeakEquivalence ℓ) (x y : (W _⦋0⦌) _⦋0⦌) :
    Function.Injective (SSet.mapπ₀ (hoPullback.fst
      (lift (W.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (W.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
      (lift (SSet.const x : Δ[0] ⟶ _) (SSet.const y)))) := by
  have := hW.1 0
  have := hW.1 1
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have := kanComplex_tensor (W _⦋0⦌) (W _⦋0⦌)
  have := kanComplex_tensor S S
  let p : (Δ[0] : SSet.{u}) ⟶ S ⊗ S := lift (SSet.const x ≫ ℓ) (SSet.const y ≫ ℓ)
  let u := hoPullback.map
      (f := lift (W.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (W.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)) (g := lift (SSet.const x) (SSet.const y))
      (f' := endLabels ℓ) (g' := p) (𝟙 _) (𝟙 _) (ℓ ⊗ₘ ℓ) (by simp [endLabels]) (by simp [p])
  have hu : IsWeakEquivalence u :=
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
      (isWeakEquivalence_id _) (isWeakEquivalence_tensorHom_of_kanComplex hℓ hℓ) _ _
  intro c c' e
  refine hu.bijective_mapπ₀.1 (injective_mapπ₀_hoPullback_fst hS (endLabels ℓ) p ?_)
  rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, hoPullback.map_fst, Category.comp_id]
  exact e

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {e : (A.obj (0 : ℕ)).Obj}
  {Q : SegalGamma ⥤ SSet.{u}} {τ : Q ⟶ pointFibre A e} {hA : ∀ m, IsNUpleSegal (A.obj m)}
  {m : SegalGamma}

/-- Points in one component have the same new object. -/
theorem fixedLabel_eq_of_mk_eq {w w' : ((fixedRow (τ := τ) hA m) _⦋0⦌) _⦋0⦌}
    (h : SSet.π₀.mk w = SSet.π₀.mk w') : fixedLabel w 0 = fixedLabel w' 0 := by
  rw [fixedLabel_eq, fixedLabel_eq]
  have e := congrArg (SSet.mapπ₀ (fixedObjects (rowLabels (τ := τ) hA m))) h
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
  exact congrArg (π₀DiscreteEquiv ((Q.obj m) _⦋0⦌)) e

/-- **The reading of the fixed row is faithful.** -/
theorem faithful_pointReading [SSet.KanComplex (Q.obj m)]
    (hR : IsSegalSpace (readingRow (τ := τ) hA m))
    (hcomp : ∀ b, IsCompleteSegalSpace (((A.obj m).cells 1).obj b)) :
    (pointReading hA m hR).Faithful where
  map_injective {p q} c c' e := by
    have := fibration_rowLabels (τ := τ) hA m
    have := discrete_kanComplex ((Q.obj m) _⦋0⦌)
    have ea := ((pointEdgeFunctor hA m).mk_map c).symm.trans
      ((congrArg Arrow.mk e).trans ((pointEdgeFunctor hA m).mk_map c'))
    refine injective_mapπ₀_mapSpace_fst (isSegalSpace_fixedRow hA m hR)
      (discreteSpace.hasConstantPaths₂ _ _)
      (isWeakEquivalence_fixedObjects hR (isWeakEquivalence_rowLabels hA m)) _ _ ?_
    obtain ⟨w, hw⟩ := SSet.π₀.mk_surjective (SSet.mapπ₀ (hoPullback.fst _ _) c)
    obtain ⟨w', hw'⟩ := SSet.π₀.mk_surjective (SSet.mapπ₀ (hoPullback.fst _ _) c')
    have ends := FFT.mapπ₀_vertex_fst c
    have ends' := FFT.mapπ₀_vertex_fst c'
    rw [← hw, SSet.mapπ₀_mk, SSet.mapπ₀_mk] at ends
    rw [← hw', SSet.mapπ₀_mk, SSet.mapπ₀_mk] at ends'
    rw [← hw, ← hw'] at ea
    rw [← hw, ← hw']
    refine mk_eq_of_arrow_pointEdgeFunctor_eq hcomp (fun v => ?_) ea
    rw [← fixedLabel_map w v, ← fixedLabel_map w' v]
    fin_cases v
    · exact fixedLabel_eq_of_mk_eq (ends.1.trans ends'.1.symm)
    · exact fixedLabel_eq_of_mk_eq (ends.2.trans ends'.2.symm)

end BraidedDualizability.FramedPart

end
