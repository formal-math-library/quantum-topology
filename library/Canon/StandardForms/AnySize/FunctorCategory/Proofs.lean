import Canon.CobordismLurie.AnyUniverse.Proofs.Assembly.Theories
import Canon.CobordismLurie.Completion.Proofs.Metric
import Canon.Lemmas.CobordismLurie.FunctorCategory.EssentiallyConstant
import Canon.Lemmas.StatementNotions.FreeOnFullyDualizable.GammaSets
import Canon.StandardForms.AnySize.FunctorCategory.Statements

/-!
# The functor category out of the bordisms, for targets of any size: proof

That the functor category is essentially constant is decided on small pieces of the target, where
it is part of the cobordism hypothesis.  Its levels are Kan complexes because those of the target
are, so in every universe it is a complete n-fold Segal space with invertible morphisms.

## Main results

* `StandardForms.AnySize.functor_category_complete_proved`: the theorem.
-/

universe w

open CategoryTheory HigherCat HigherBord CobordismLurie
open CobordismLurie.AnyUniverse

namespace StandardForms.AnySize

-- The instance that the statement elaborates to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- **The functor category out of the bordisms is a complete Segal space, for targets of any
size.**

Route: that the functors out of the framed bordisms form an ∞-groupoid, assertion (a) of
Remark 2.4.7, is `CobordismLurie.AnyUniverse.isEssentiallyConstant_liftedFramedTheories`.
Departure: the remark sketches a proof by duals of bordisms; the lemma reduces a target of any
universe to small pieces, where assertion (a) is part of the framed cobordism hypothesis.  For
`(X, ζ)`-bordisms the same is
`CobordismLurie.AnyUniverse.isEssentiallyConstant_liftedStructuredTheories`, after choosing an
inner product on `ζ` by
`CobordismLurie.Completion.nonempty_continuousRiemannianMetric_of_cwComplex`.  The levels are Kan
complexes by `CobordismLurie.AnyUniverse.kanComplex_symmMonoidalFun_obj_of_hasKanLevels`; with
essential constancy this gives completeness
(`CobordismLurie.isCompleteNFoldSegal_of_isEssentiallyConstant`) and inverses
(`CobordismLurie.isInvertible_cellLine_of_isEssentiallyConstant`). -/
theorem functor_category_complete_proved (n : ℕ) :
    (∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n, IsSymmetricMonoidalComplete C →
      IsCompleteNFoldSegal (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C) ∧
        IsEssentiallyConstant (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C) ∧
        HasInvertibleMorphisms (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C)) ∧
    ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n, IsSymmetricMonoidalComplete C → HasDuals C →
      ∀ {X : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
        (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
        [∀ x, TopologicalSpace (E x)]
        [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
        [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E],
        IsCompleteNFoldSegal
            (symmMonoidalFun
              (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C) ∧
          IsEssentiallyConstant
            (symmMonoidalFun
              (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C) ∧
          HasInvertibleMorphisms
            (symmMonoidalFun
              (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C) := by
  have key {A C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n} (hC : IsSymmetricMonoidalComplete C)
      (h : IsEssentiallyConstant (symmMonoidalFun A C)) :
      IsCompleteNFoldSegal (symmMonoidalFun A C) ∧ IsEssentiallyConstant (symmMonoidalFun A C) ∧
        HasInvertibleMorphisms (symmMonoidalFun A C) :=
    have hK := kanComplex_symmMonoidalFun_obj_of_hasKanLevels A (hasKanLevels_of_complete hC)
    ⟨isCompleteNFoldSegal_of_isEssentiallyConstant h hK, h,
      fun j _ _ f => isInvertible_cellLine_of_isEssentiallyConstant h hK j f⟩
  refine ⟨fun C hC => key hC (n.eq_zero_or_pos.elim (fun hn => ?_) fun hn =>
    isEssentiallyConstant_liftedFramedTheories hn hC), fun C hC hd {X} => ?_⟩
  · subst hn
    exact isEssentiallyConstant_zero _
  intro _ _ _ E _ _ _ _ _ _
  obtain ⟨G⟩ := Completion.nonempty_continuousRiemannianMetric_of_cwComplex (n := n) (E := E)
  refine key hC (Completion.pBordStrGamma_of_riemannian n
    (Q := fun A => IsEssentiallyConstant (symmMonoidalFun (liftGamma.{w} A) C)) ?_ G)
  intro E' _ _ _ _ _ _
  exact isEssentiallyConstant_liftedStructuredTheories E' hC hd

end StandardForms.AnySize
