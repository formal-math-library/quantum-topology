import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.DeformationCriterion
import Canon.TangleGeneral.Free.Proofs.Freeness.Equivalences
import Canon.TangleGeneral.Free.Proofs.Freeness.PointedSupport
import Canon.TangleGeneral.Local.Proofs.Pointed

/-!
# Evaluation of pointed maps is decided on small subdiagrams

When the source is small, a lifting problem for the evaluation of pointed maps into a space lies
in a small subdiagram of the target.  So evaluation is a weak equivalence when it is one for
enough small subdiagrams.

## Main results

* `TangleGeneral.Freeness.exists_homotopy_lift`
* `TangleGeneral.Freeness.isWeakEquivalence_evalAt_of_subDiagrams`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

noncomputable section

namespace TangleGeneral.Freeness

/-- A weak equivalence of Kan complexes lifts boundaries up to a homotopy under the boundary. -/
theorem exists_homotopy_lift {A B : SSet.{u}} [SSet.KanComplex A] [SSet.KanComplex B] (f : A ⟶ B)
    (hf : IsWeakEquivalence f) {l : ℕ} (σ : (∂Δ[l] : SSet.{u}) ⟶ A) (τ : Δ[l] ⟶ B)
    (w : σ ≫ f = ∂Δ[l].ι ≫ τ) :
    ∃ (L : Δ[l] ⟶ A) (G : Δ[l] ⊗ Δ[1] ⟶ B), ∂Δ[l].ι ≫ L = σ ∧ SSet.ι₀ ≫ G = τ ∧
      SSet.ι₁ ≫ G = L ≫ f ∧ ∂Δ[l].ι ▷ Δ[1] ≫ G = fst _ _ ≫ σ ≫ f := by
  have := (isWeakEquivalence_iff_hasLiftingProperty_boundary f).1 hf l
  let s := hoPullback.lift (f := 𝟙 B) (g := f) (a := σ ≫ f) (b := σ) (Category.comp_id _)
  have sq : CommSq s ∂Δ[l].ι (hoPullback.fst (𝟙 B) f) τ :=
    ⟨(hoPullback.lift_fst _).trans w⟩
  have e₁ : ∂Δ[l].ι ≫ sq.lift ≫ hoPullback.path (𝟙 B) f = (σ ≫ f) ≫ pathSpace.const B := by
    rw [sq.fac_left_assoc]
    exact (hoPullback.lift_path _).trans (congrArg (_ ≫ ·) (Category.id_comp _))
  refine ⟨sq.lift ≫ hoPullback.snd _ _,
    (β_ _ _).hom ≫ MonoidalClosed.uncurry (sq.lift ≫ hoPullback.path _ _), ?_, ?_, ?_, ?_⟩
  · rw [sq.fac_left_assoc]
    exact hoPullback.lift_snd _
  · have h : (SSet.ι₀ : Δ[l] ⟶ _) ≫ (β_ Δ[l] Δ[1]).hom = pathSpace.incl Δ[l] 0 := by
      ext : 1 <;> simp [SSet.ι₀, pathSpace.incl]
    rw [reassoc_of% h, ← pathSpace.comp_ev, Category.assoc, ← hoPullback.condition₀,
      Category.comp_id, sq.fac_right]
  · have h : (SSet.ι₁ : Δ[l] ⟶ _) ≫ (β_ Δ[l] Δ[1]).hom = pathSpace.incl Δ[l] 1 := by
      ext : 1 <;> simp [SSet.ι₁, pathSpace.incl]
    rw [reassoc_of% h, ← pathSpace.comp_ev, Category.assoc, ← hoPullback.condition₁,
      Category.assoc]
  · rw [BraidedCategory.braiding_naturality_left_assoc, ← MonoidalClosed.uncurry_natural_left,
      e₁, MonoidalClosed.uncurry_natural_left, pathSpace.const, MonoidalClosed.uncurry_curry,
      whiskerLeft_snd, braiding_hom_snd_assoc]

variable {N : ℕ} {A₀ A : NUpleSimplicialSpace.{u} N}

/-- **Evaluation of pointed maps out of a small space is decided on small subdiagrams**: it is a
weak equivalence into a space with Kan levels when each small subdiagram lies in one with Kan
levels for which it is a weak equivalence at every object. -/
theorem isWeakEquivalence_evalAt_of_subDiagrams (j : A₀ ⟶ A) (hA₀ : IsSmallDiagram A₀)
    (hA : IsSmallDiagram A) {X : NUpleSimplicialSpace.{u} N}
    (hX : ∀ K, SSet.KanComplex (X.obj K)) (x : X.Obj) (d : (Fin N → SimplexCategory)ᵒᵖ)
    (a : A.obj d _⦋0⦌)
    (h : ∀ T : SubDiagram X, T.IsSmall → ∃ Y : SubDiagram X, T ≤ Y ∧
      (∀ K, SSet.KanComplex (Y.diagram.obj K)) ∧
      ∀ y, IsWeakEquivalence (pointedMapSpace.evalAt j Y.diagram y d a)) :
    IsWeakEquivalence (pointedMapSpace.evalAt j X x d a) := by
  have := Local.kanComplex_pointedMapSpace j hX x
  have := hX d
  rw [← HigherCat.Bridge.isWeakEquivalence_iff]
  refine Canon.isWeakEquivalence_of_deformed_lifts _ (fst _ _) (fst _ _) (by simp [SSet.ι₀])
    (by simp [SSet.ι₀]) (whiskerRight_fst _ _) fun l σ τ w ↦ ?_
  have hΔ : ∀ m, Small.{0} ((Δ[l] : SSet.{u}).obj m) :=
    CobordismGeneral.Localisation.small_stdSimplex_obj ⦋l⦌
  obtain ⟨T, hT, hfac⟩ := exists_small_support j hA₀ hA x d a ∂Δ[l].ι
    (fun m ↦ have := hΔ m; inferInstance) hΔ σ τ w
  obtain ⟨Y, hTY, hY, hev⟩ := h T hT
  obtain ⟨hx, σ', τ', hσ, hτ, w'⟩ := hfac Y hTY
  have := Local.kanComplex_pointedMapSpace j hY ⟨x, hx⟩
  have := hY d
  obtain ⟨L, G, hL, hG₀, hG₁, hG⟩ := exists_homotopy_lift _ (hev ⟨x, hx⟩) σ' τ' w'
  -- push the solution into the whole space
  let P : pointedMapSpace j Y.diagram ⟨x, hx⟩ ⟶ pointedMapSpace j X x :=
    pointedTarget j Y.incl ⟨x, hx⟩
  have hP : P ≫ pointedMapSpace.evalAt j X x d a =
      pointedMapSpace.evalAt j Y.diagram ⟨x, hx⟩ d a ≫ Y.incl.app d :=
    pointedTarget_evalAt j Y.incl ⟨x, hx⟩ d a
  have hσP : σ' ≫ P = σ := hσ
  refine ⟨L ≫ P, G ≫ Y.incl.app d, fst _ _ ≫ σ, ?_, ?_, ?_, ?_, ?_⟩
  · simp [SSet.ι₀, SSet.ι₁]
  · rw [reassoc_of% hL, hσP]
    simp [SSet.ι₁]
  · rw [reassoc_of% hG₀, hτ]
    simp [SSet.ι₁]
  · rw [reassoc_of% hG₁, Category.assoc, hP]
  · rw [reassoc_of% hG, ← hP, reassoc_of% hσP, Category.assoc]

end TangleGeneral.Freeness
