import Canon.Lemmas.TensorCat.Gauging.CorrespondenceExamples
import Canon.Lemmas.TensorCat.Gauging.Recovery.DeEquivariantization
import Canon.Lemmas.TensorCat.Gauging.RepFunctor
import Canon.Published2.DeEquivariantization.Induced.Sanity
import Canon.Published2.DeEquivariantization.InducedEquivariant

/-!
# Tests for induction as an equivariant functor

* If idempotents split in `C`, the functor is an equivalence, and its inverse is equivariant too.
* Example: every braided `G`-crossed category in which idempotents split is equivalent, with its
  action of `G`, to the modules over the functions on `G` in its equivariantization.
-/

namespace Published2.DeEquivariantization.InducedEquivariantTest

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat Gauging

attribute [local instance] CentralFunctor.tensorCategory

universe w v u

variable {k : Type w} [Field k] {G : Type w} [Group G] [Finite G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasFiniteBiproducts C] [IsIdempotentComplete C]

/-- If idempotents split in `C`, then the inverse functor is equivariant as well. -/
theorem exists_inverse {a : GroupAction G C} [∀ g, (a.F g).Linear k]
    [IsIdempotentComplete (Equivariant a)] {T : CentralFunctor (Rep.FinDim k G) (Equivariant a)}
    {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k]
      (𝟙_ C ⟶ ((T.toFunctor ⋙ Center.forget (Equivariant a)).obj V).obj)}
    (he : Equivariant.IsRepEmbeddingVia (T.toFunctor ⋙ Center.forget (Equivariant a)) e) :
    ∃ F : EquivariantFunctor T.deEquivAction.toCategoryGroupAction a.toCategoryGroupAction,
      Nonempty ((inducedEquivariant he).functor ⋙ F.functor ≅ 𝟭 C) := by
  have := InducedSanity.isEquivalence_inducedFunctor he
  exact ⟨EquivariantFunctor.inverse (inducedFunctor he).asEquivalence (inducedTranslation he)
    (inducedEquivariant he).isEquivariant, ⟨(inducedFunctor he).asEquivalence.unitIso.symm⟩⟩

/-- Example: a braided `G`-crossed category in which idempotents split is equivalent, with its
action of `G`, to the modules over the functions on `G` in its equivariantization. -/
theorem exists_equivalence (S : BraidedGCrossed k G C)
    [IsIdempotentComplete (Equivariant S.action)] :
    letI := S.equivariantBraidedCategory
    letI := repFunctorBraided S
    ∃ F : EquivariantFunctor S.action.toCategoryGroupAction
      (centralFunctorOfBraided (repFunctor (k := k) S.action)).deEquivAction.toCategoryGroupAction,
      F.functor.IsEquivalence :=
  let := S.equivariantBraidedCategory
  let := repFunctorBraided S
  ⟨inducedEquivariant (isRepEmbeddingVia_centralFunctor (isRepEmbeddingVia_repFunctor S)),
    InducedSanity.isEquivalence_inducedFunctor _⟩

end Published2.DeEquivariantization.InducedEquivariantTest
