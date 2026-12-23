import Canon.Lemmas.HigherCat.EmbeddingFibre
import Canon.Lemmas.HigherCat.HoPullbackOfIso
import Canon.TangleGeneral.Labels.Proofs.Descent
import Canon.TangleGeneral.Labels.Proofs.LabelTheories

/-!
# Theories on disjoint pieces of labels

Over no labels all tangles are empty, so the pointed theories there form a contractible space.
Hence an excisive presheaf with a contractible value at the empty set takes two disjoint open sets
to the product of its values on them.

## Main results

* `TangleGeneral.Labels.isWeakEquivalence_toUnit_pointedMapSpace`: pointed maps out of an
  isomorphism.
* `TangleGeneral.Labels.IsExcisive.isWeakEquivalence_lift_of_disjoint`: **disjoint pieces give a
  product.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite TopologicalSpace HigherCat Limits
open HomotopicalAlgebra SSet.modelCategoryQuillen
open CartesianMonoidalCategory (lift toUnit fst snd)

noncomputable section

namespace TangleGeneral.Labels

/-- **Pointed maps out of an isomorphism form a contractible space.** -/
theorem isWeakEquivalence_toUnit_pointedMapSpace {N : ℕ} {A₀ A : NUpleSimplicialSpace.{0} N}
    (i : A₀ ⟶ A) [IsIso i] {C : NUpleSimplicialSpace.{0} N} (x : C.Obj) :
    HigherCat.IsWeakEquivalence (toUnit (pointedMapSpace i C x)) := by
  have : IsIso (coherentNat.precomp i C) :=
    ⟨coherentNat.precomp (inv i) C,
      by rw [← coherentNat.precomp_comp, IsIso.inv_hom_id, coherentNat.precomp_id],
      by rw [← coherentNat.precomp_comp, IsIso.hom_inv_id, coherentNat.precomp_id]⟩
  have e : toUnit (pointedMapSpace i C x) = hoPullback.snd (coherentNat.precomp i C)
      (SSet.const (coherentNat.ofNatTrans (A₀.constAt x)) : Δ[0] ⟶ _) ≫ toUnit _ :=
    CartesianMonoidalCategory.toUnit_unique _ _
  have : IsIso (toUnit (Δ[0] : SSet.{0})) :=
    ⟨SSet.stdSimplex.isTerminalObj₀.from _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _,
      CartesianMonoidalCategory.toUnit_unique _ _⟩
  rw [e]
  exact (isWeakEquivalence_hoPullback_snd_of_isIso _ _).comp
    ((Bridge.isWeakEquivalence_iff _).1 (Canon.IsWeakEquivalence.of_isIso _))

namespace IsExcisive

variable {X : Type} [TopologicalSpace X] {F : (Opens X)ᵒᵖ ⥤ SSet.{0}}

/-- **Two disjoint open sets give a product** when the value at the empty set is contractible. -/
theorem isWeakEquivalence_lift_of_disjoint (hF : IsExcisive F) {U V : Opens X}
    (h : U ⊓ V = ⊥) (hbot : HigherCat.IsWeakEquivalence (toUnit (F.obj (op ⊥)))) :
    Canon.IsWeakEquivalence (lift (F.map (homOfLE (le_sup_left : U ≤ U ⊔ V)).op)
      (F.map (homOfLE (le_sup_right : V ≤ U ⊔ V)).op)) := by
  have := hF.kanComplex U
  have := hF.kanComplex V
  have := hF.kanComplex (U ⊓ V)
  have := hF.fibration (inf_le_left : U ⊓ V ≤ U)
  have hb : HigherCat.IsWeakEquivalence (toUnit (F.obj (op (U ⊓ V)))) := by rwa [h]
  have : SSet.KanComplex (𝟙_ SSet.{0}) := kanComplex_tensorUnit
  have : Fibration (toUnit (F.obj (op U))) :=
    (isFibrant_iff_of_isTerminal _ CartesianMonoidalCategory.isTerminalTensorUnit).1 inferInstance
  let φ : pullback (toUnit (F.obj (op U))) (toUnit (F.obj (op V))) ⟶ F.obj (op U) ⊗ F.obj (op V) :=
    lift (pullback.fst _ _) (pullback.snd _ _)
  have : IsIso φ := ⟨pullback.lift (fst _ _) (snd _ _)
      (CartesianMonoidalCategory.toUnit_unique _ _),
    pullback.hom_ext
      (by simp only [φ, Category.assoc, Category.id_comp, pullback.lift_fst,
        CartesianMonoidalCategory.lift_fst])
      (by simp only [φ, Category.assoc, Category.id_comp, pullback.lift_snd,
        CartesianMonoidalCategory.lift_snd]),
    CartesianMonoidalCategory.hom_ext _ _
      (by simp only [φ, Category.assoc, Category.id_comp, pullback.lift_fst,
        CartesianMonoidalCategory.lift_fst])
      (by simp only [φ, Category.assoc, Category.id_comp, pullback.lift_snd,
        CartesianMonoidalCategory.lift_snd])⟩
  have hm := Canon.IsWeakEquivalence.pullback_map
    (f := F.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op)
    (g := F.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op)
    (f' := toUnit (F.obj (op U))) (g' := toUnit (F.obj (op V))) (a := 𝟙 _) (b := 𝟙 _)
    (c := toUnit _) (CartesianMonoidalCategory.toUnit_unique _ _)
    (CartesianMonoidalCategory.toUnit_unique _ _) (Canon.IsWeakEquivalence.id _)
    (Canon.IsWeakEquivalence.id _) ((Bridge.isWeakEquivalence_iff _).2 hb)
  refine (congrArg Canon.IsWeakEquivalence ?_).mp ((((Bridge.isWeakEquivalence_iff _).2
    (hF.sup U V)).comp hm).comp (Canon.IsWeakEquivalence.of_isIso φ))
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [CartesianMonoidalCategory.lift_fst, Category.assoc, CartesianMonoidalCategory.lift_fst,
      Category.assoc, pullback.lift_fst, Category.comp_id, restrictionPair, pullback.lift_fst]
  · rw [CartesianMonoidalCategory.lift_snd, Category.assoc, CartesianMonoidalCategory.lift_snd,
      Category.assoc, pullback.lift_snd, Category.comp_id, restrictionPair, pullback.lift_snd]

end IsExcisive

end TangleGeneral.Labels
