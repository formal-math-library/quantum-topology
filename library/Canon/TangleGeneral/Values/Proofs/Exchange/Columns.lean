import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.ColumnFibration
import Canon.TangleGeneral.Values.Proofs.Exchange.Slice

/-!
# Columns of the fibres of a target in three directions

In an injectively fibrant diagram on three directions which is constant behind a zero, restriction
of the spaces over a point of the first direction along injections is a trivial fibration, so the
columns of the fibres over chains of objects restrict by trivial fibrations.  A pin of an end of
such a column then extends to the column.

## Main results

* `TangleGeneral.Values.rlp_map_of_mono`: equivalent levels along injections.
* `TangleGeneral.Values.rlp_chainFibre_tripleCells`: the columns of the fibres.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CobordismGeneral.Exchange (tripleCells chainFibre ChainShape Objects pointIndexMap
  rlp_chainFibre_map_zero)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-- In an injectively fibrant diagram a weak equivalence between the levels of two multi-indices
along componentwise injections is a trivial fibration. -/
theorem rlp_map_of_mono {N : ℕ} {Z : Local.Diagram N} (hF : Canon.IsInjectivelyFibrant Z)
    {K K' : Fin N → SimplexCategory} (g : K' ⟶ K) (hg : ∀ i, Mono (g i))
    (hw : HigherCat.IsWeakEquivalence (Z.map g.op)) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (Z.map g.op) := by
  have : Epi g.op := ⟨fun {d} u v e => Quiver.Hom.unop_inj (funext fun i =>
    (hg i).right_cancellation _ _ (congrFun (congrArg Quiver.Hom.unop e) i))⟩
  have : Mono (mapSpace.corepMap g.op) := (NatTrans.mono_iff_mono_app _).2 fun d =>
    (NatTrans.mono_iff_mono_app _).2 fun l => (mono_iff_injective _).2 fun u v e =>
      (cancel_epi g.op).1 e
  have : Fibration (Z.map g.op) := (fibration_iff _).2
    (((fibrations SSet).arrow_mk_iso_iff (Arrow.isoMk (mapSpace.evalCorep _ Z)
      (mapSpace.evalCorep _ Z) (mapSpace.precomp_corepMap g.op Z).symm)).1
      ((fibration_iff _).1 (Canon.mapSpace.fibration_precomp (mapSpace.corepMap g.op) hF)))
  have : SSet.KanComplex (Z.obj (op K)) := hF.kanComplex_obj _
  have : SSet.KanComplex (Z.obj (op K')) := hF.kanComplex_obj _
  exact ((Bridge.isWeakEquivalence_iff _).2 hw).rlp_of_fibration

variable {Z : Local.Diagram 3} (hF : Canon.IsInjectivelyFibrant Z) (hS : IsNFoldSegal Z)

include hF hS in
/-- Restriction of the spaces over a point of the first direction along injections of the two
other directions is a trivial fibration. -/
theorem rlp_map_pointIndexMap {a a' b b' : SimplexCategory} (f : a ⟶ a') (g : b ⟶ b') [Mono f]
    [Mono g] :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (Z.map (pointIndexMap f g).op) := by
  refine rlp_map_of_mono hF _ (fun i => ?_) ?_
  · fin_cases i
    exacts [inferInstanceAs (Mono (𝟙 (⦋0⦌ : SimplexCategory))), ‹Mono f›, ‹Mono g›]
  · exact CobordismGeneral.DualPart.isWeakEquivalence_map_of_globular (hS.2 (0 : Fin 3)) _
      (fun m hm => absurd hm (Fin.not_lt_zero m)) rfl rfl

include hF hS in
/-- **Pins of an end of a column extend** in the fibres over chains of an injectively fibrant
diagram on three directions which is constant behind a zero. -/
theorem rlp_chainFibre_tripleCells (c : ChainShape (Objects (tripleCells Z))) (i : Fin 2) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      ((((chainFibre (tripleCells Z)).obj c) _⦋0⦌).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op) := by
  have hi : Function.Injective (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).toOrderHom :=
    Function.injective_of_subsingleton (α := Fin 1) _
  have := SimplexCategory.mono_iff_injective.2 hi
  refine rlp_chainFibre_map_zero c _ ?_
    (rlp_map_pointIndexMap hF hS (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i))
  refine rlp_map_of_mono hF _ (fun j => ?_) ?_
  · fin_cases j
    exacts [inferInstanceAs (Mono (𝟙 (⦋c.len⦌ : SimplexCategory))),
      inferInstanceAs (Mono (𝟙 (⦋0⦌ : SimplexCategory))),
      SimplexCategory.mono_iff_injective.2 hi]
  · refine CobordismGeneral.DualPart.isWeakEquivalence_map_of_globular (hS.2 (1 : Fin 3)) _
      (fun m hm => ?_) rfl rfl
    obtain rfl : m = 0 := Fin.ext (by have := Fin.lt_def.1 hm; simp at this; omega)
    exact inferInstanceAs (IsIso (𝟙 (⦋c.len⦌ : SimplexCategory)))

end TangleGeneral.Values
