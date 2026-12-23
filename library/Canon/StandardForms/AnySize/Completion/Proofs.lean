import Canon.CobordismLurie.Completion.Proofs
import Canon.CobordismLurie.Completion.Proofs.Functors
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.LiftDwyerKan
import Canon.StandardForms.AnySize.Completion.Statements

/-!
# Completing the bordisms does not change the functor category, for targets of any size: proof

A completion of a small `Γ`-object stays one in every universe, and functors into a complete target
do not see completions in the universe of that target.

## Main results

* `StandardForms.AnySize.isCompletionOfGamma_liftGammaMap`: the lift of a completion is one.
* `StandardForms.AnySize.completion_functor_category_proved`: the theorem.
-/

universe w

open CategoryTheory Bundle HigherCat HigherBord CobordismLurie

namespace StandardForms.AnySize

-- The instance that the statement elaborates to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

section

variable {n : ℕ} {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} {k : A ⟶ B}

/-- The lift of a completion of a small `Γ`-object to a larger universe is a completion of the
lifted `Γ`-object. -/
theorem isCompletionOfGamma_liftGammaMap (hk : IsCompletionOfGamma k) :
    IsCompletionOfGamma (liftGammaMap.{w} k) := by
  obtain ⟨P, j, i, rfl, hj, hi⟩ := hk
  exact ⟨liftGamma.{w} P, liftGammaMap.{w} j, liftGammaMap.{w} i, rfl,
    fun m K => CobordismGeneral.Localisation.isWeakEquivalence_uliftFunctor_map (hj m K),
    fun m => ⟨AnyUniverse.isNFoldSegal_uliftFunctor (hi m).1,
      AnyUniverse.isCompleteNFoldSegal_uliftFunctor (hi m).2.1,
      FurtherProofs.CatC.isDwyerKanEquivalence_uliftFunctor (hi m).2.2⟩⟩

/-- Composition with the lift of a completion is a weak homotopy equivalence of functor categories
at every level, for symmetric monoidal complete targets of any size. -/
theorem isWeakEquivalence_funPrecomp_liftGammaMap (hk : IsCompletionOfGamma k)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n} (hC : IsSymmetricMonoidalComplete C)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((funPrecomp (liftGammaMap.{w} k) C).app K) :=
  Completion.isWeakEquivalence_funPrecomp_app (isCompletionOfGamma_liftGammaMap hk) hC K

end

/-- **Completing the bordisms does not change the functor category, for targets of any size.**

Route: Lurie, Definition 2.2.10 and Remark 2.1.40. Completions of the small bordisms exist and are
symmetric monoidal by the theorem for small targets,
`CobordismLurie.completion_functor_category_proved`. Departures: the source says nothing of the
size of the target. The lift of a completion is a completion of the lift
(`isCompletionOfGamma_liftGammaMap`), because Dwyer–Kan equivalences stay such in every universe
(`FurtherProofs.CatC.isDwyerKanEquivalence_uliftFunctor`), and functors into a complete target in
that universe do not see it (`CobordismLurie.Completion.isWeakEquivalence_funPrecomp_app`). -/
theorem completion_functor_category_proved (n : ℕ) (hn : 1 ≤ n) :
    ((∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (k : PBordFrGamma n n ⟶ B),
        IsCompletionOfGamma k) ∧
      ∀ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (k : PBordFrGamma n n ⟶ B),
        IsCompletionOfGamma k →
          IsSymmetricMonoidalComplete B ∧
            ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n, IsSymmetricMonoidalComplete C →
              ∀ K, IsWeakEquivalence ((funPrecomp (liftGammaMap.{w} k) C).app K)) ∧
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
      (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
      [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
      [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E],
      (∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
          (k : PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n ⟶ B), IsCompletionOfGamma k) ∧
        ∀ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
          (k : PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n ⟶ B), IsCompletionOfGamma k →
            IsSymmetricMonoidalComplete B ∧
              ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n, IsSymmetricMonoidalComplete C →
                ∀ K, IsWeakEquivalence ((funPrecomp (liftGammaMap.{w} k) C).app K) := by
  obtain ⟨⟨h, hB⟩, h'⟩ := CobordismLurie.completion_functor_category_proved n hn
  refine ⟨⟨h, fun B k hk => ⟨(hB B k hk).1, fun C hC K =>
    isWeakEquivalence_funPrecomp_liftGammaMap hk hC K⟩⟩, fun X _ _ _ E _ _ _ _ _ _ => ?_⟩
  obtain ⟨h, hB⟩ := h' X E
  exact ⟨h, fun B k hk => ⟨(hB B k hk).1, fun C hC K =>
    isWeakEquivalence_funPrecomp_liftGammaMap hk hC K⟩⟩

end StandardForms.AnySize
