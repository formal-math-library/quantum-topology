import Canon.Published3.Frobenius.KnowledgeableEvaluation
import Canon.Frobenius.OpenClosed.KnowledgeableAlgebra.Sanity
import Canon.Lemmas.Links3.Frobenius.FreeEvaluation
import Canon.Lemmas.OpenClosedTFT.Free
import Canon.Lemmas.OpenClosedTFT.Relations.WordGenerators
import Canon.Published3.Frobenius.KnowledgeableImage.Sanity

/-!
# Tests for evaluation at a knowledgeable Frobenius algebra

* A knowledgeable Frobenius algebra generates its category freely exactly if evaluation at it is an
  equivalence for every target.  So evaluation at the interval and the circle is an equivalence
  from the open-closed field theories to the knowledgeable Frobenius algebras.
* Evaluation at an algebra whose open part is the unit object is not an equivalence.
* Extension of scalars, evaluated at the rational `2 × 2` matrices, keeps their products.
-/

namespace Published3.KnowledgeableFrobenius

open CategoryTheory MonoidalCategory MonObj ComonObj

universe v v' u u'

section Evaluation

variable {X : Type u} [Category.{v} X] [MonoidalCategory X] [SymmetricCategory X]
  (P : KnowledgeableFrobenius X)

attribute [local instance] FrobeniusObj.map

/-- **A knowledgeable Frobenius algebra generates its category freely exactly if evaluation at it
is an equivalence**, whatever the target. -/
theorem isFree_iff_isEquivalence :
    IsFreeSymmetricMonoidalOnKnowledgeableFrobenius.{v, u, v', u'} P ↔
      ∀ (V : Type u') [Category.{v'} V] [MonoidalCategory V] [SymmetricCategory V],
        (evaluation V P).IsEquivalence := by
  constructor
  · exact fun h V _ _ _ => isEquivalence_evaluation h V
  · intro h
    refine ⟨fun V _ _ _ Q => ?_, fun V _ _ _ F G _ _ gA gC _ _ _ _ hι hιStar => ?_⟩
    · have := h V
      let F := (evaluation V P).objPreimage Q
      let e := (evaluation V P).objObjPreimageIso Q
      let eA : F.toFunctor.obj P.A ≅ Q.A :=
        ⟨e.hom.homA, e.inv.homA, congrArg KnowledgeableFrobenius.Hom.homA e.hom_inv_id,
          congrArg KnowledgeableFrobenius.Hom.homA e.inv_hom_id⟩
      let eC : F.toFunctor.obj P.C ≅ Q.C :=
        ⟨e.hom.homC, e.inv.homC, congrArg KnowledgeableFrobenius.Hom.homC e.hom_inv_id,
          congrArg KnowledgeableFrobenius.Hom.homC e.inv_hom_id⟩
      exact ⟨F.toFunctor, F.braided, eA, eC, e.hom.isFrobeniusHomA.toIsMonHom,
        e.hom.isFrobeniusHomA.toIsComonHom, e.hom.isFrobeniusHomC.toIsMonHom,
        e.hom.isFrobeniusHomC.toIsComonHom, e.hom.ι_comm, e.hom.ιStar_comm⟩
    · have := h V
      let g : (evaluation V P).obj ⟨F, ‹_›⟩ ⟶ (evaluation V P).obj ⟨G, ‹_›⟩ :=
        @KnowledgeableFrobenius.Hom.mk V _ _ _ (map F P) (map G P) gA gC
          (@IsFrobeniusHom.mk _ _ _ _ _ (FrobeniusObj.map F P.A) (FrobeniusObj.map G P.A) _ ‹_› ‹_›)
          (@IsFrobeniusHom.mk _ _ _ _ _ (FrobeniusObj.map F P.C) (FrobeniusObj.map G P.C) _ ‹_› ‹_›)
          hι hιStar
      obtain ⟨t, ht⟩ := (evaluation V P).map_surjective g
      exact ⟨t.hom, ⟨t.isMonoidal, congrArg KnowledgeableFrobenius.Hom.homA ht,
        congrArg KnowledgeableFrobenius.Hom.homC ht⟩, fun s ⟨hs, h₁, h₂⟩ =>
        congrArg BraidedFunctor.Hom.hom ((evaluation V P).map_injective (a₁ := ⟨s, hs⟩)
          ((KnowledgeableFrobenius.Hom.ext h₁ h₂ : _ = g).trans ht.symm))⟩

/-- **Open-closed field theories are equivalent to knowledgeable Frobenius algebras**, by
evaluation at the interval and the circle with the maps given by the ten generating cobordisms. -/
theorem isEquivalence_evaluation_interval_circle (V : Type u') [Category.{v'} V]
    [MonoidalCategory V] [SymmetricCategory V] :
    (evaluation V OpenClosedWord.planarGenerators.knowledgeable).IsEquivalence :=
  (isFree_iff_isEquivalence _).1 OpenClosedWord.planarGenerators.isFree V

open OpenClosed.KnowledgeableAlgebraSanity in
/-- Evaluation at an algebra whose open part is the unit object is not an equivalence to the
knowledgeable Frobenius algebras in complex vector spaces: it misses the `2 × 2` matrices. -/
theorem not_isEquivalence_evaluation (e : P.A ≅ 𝟙_ X) :
    ¬ (evaluation (ModuleCat.{0} ℂ) P).IsEquivalence := by
  intro h
  obtain ⟨Q, hQ, -⟩ := exists_knowledgeableFrobenius (matrices 2 1 one_ne_zero)
  let F := (evaluation (ModuleCat.{0} ℂ) P).objPreimage Q
  let i := (evaluation (ModuleCat.{0} ℂ) P).objObjPreimageIso Q
  let a : F.toFunctor.obj P.A ≅ Q.A :=
    ⟨i.hom.homA, i.inv.homA, congrArg KnowledgeableFrobenius.Hom.homA i.hom_inv_id,
      congrArg KnowledgeableFrobenius.Hom.homA i.inv_hom_id⟩
  have h₁ := (Functor.Monoidal.εIso F.toFunctor ≪≫ (F.toFunctor.mapIso e).symm ≪≫ a ≪≫
    eqToIso hQ).toLinearEquiv.finrank_eq
  have h₂ := finrank_matrices 2 1 one_ne_zero
  have h₃ : Module.finrank ℂ (𝟙_ (ModuleCat.{0} ℂ)) = 1 := Module.finrank_self ℂ
  rw [h₃] at h₁
  exact absurd (h₁.trans h₂) (by norm_num)

end Evaluation

section BaseChange

open scoped TensorProduct

/-- Extension of scalars, evaluated at the rational `2 × 2` matrices: the product of rational
matrices is kept, with the order of its factors. -/
theorem evaluation_matrixObject_mul (a b : Matrix (Fin 2) (Fin 2) ℚ) :
    ((evaluation (ModuleCat.{0} ℂ) matrixObject).obj
        ⟨ModuleCat.extendScalars (algebraMap ℚ ℂ), complexBraided⟩).frobA.mul.hom
      (complexify a ⊗ₜ[ℂ] complexify b) = complexify (a * b) :=
  complexify_mul a b

end BaseChange

end Published3.KnowledgeableFrobenius
