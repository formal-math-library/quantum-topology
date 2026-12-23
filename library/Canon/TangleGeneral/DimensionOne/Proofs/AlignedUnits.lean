import Canon.TangleGeneral.DimensionOne.Proofs.BirthExtensions
import Canon.TangleGeneral.DimensionOne.Proofs.SignedTurns
import Canon.TangleGeneral.Values.Proofs.Pointed.Components

/-!
# Pairs of fillers over the configurations below

The components below the components with pairs of fillers are those all of whose signed lifts have
one.  The pairs map by a fibration, so each lift of a configuration in such a component has pairs
of fillers on the nose: those from which the units of the old data are forced.

## Main results

* `TangleGeneral.DimensionOne.exists_pairFillers_app_eq`
* `TangleGeneral.DimensionOne.exists_pairFillers_signLift`: **both signs have pairs of fillers.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra HigherCat
open SSet.modelCategoryQuillen
open Canon (mapSpace IsInjectivelyFibrant)
open TangleGeneral.Generation (smoothTurnSet smoothSignedTurnSet forgetSign)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {J : Type} [SmallCategory J] {Z A' B' R D : J ⥤ SSet.{0}} {iM : A' ⟶ B'} {iD : R ⟶ D}
  [Mono iM] [Mono iD]

/-- Pairs of fillers map to configurations by a fibration. -/
theorem fibration_pairFillers (hZ : IsInjectivelyFibrant Z) {P : SSet.{0}}
    {β : P ⟶ mapSpace A' Z} (φ : pullback β (mapSpace.precomp iM Z) ⟶ mapSpace R Z) :
    Fibration (pairFillers φ iD) :=
  have := Canon.mapSpace.fibration_precomp iM hZ
  have := Canon.mapSpace.fibration_precomp iD hZ
  have := Canon.fibration_pullback_fst φ (mapSpace.precomp iD Z)
  have := Canon.fibration_pullback_fst β (mapSpace.precomp iM Z)
  inferInstance

variable {S T Q : SSet.{0}} [SSet.KanComplex S] {f : S ⟶ T} {π : Q ⟶ T} [Fibration π]
  {β : pullback f π ⟶ mapSpace A' Z} (φ : pullback β (mapSpace.precomp iM Z) ⟶ mapSpace R Z)

/-- **A configuration below the components with pairs of fillers has one.** -/
theorem exists_pairFillers_app_eq (hZ : IsInjectivelyFibrant Z)
    {v : (pullback f π : SSet.{0}) _⦋0⦌}
    (hv : SSet.mapπ₀ (pullback.snd f π) (SSet.π₀.mk v) ∈
      classesBelow (pullback.snd f π) (Set.range (SSet.mapπ₀ (pairFillers φ iD)))) :
    ∃ z, (pairFillers φ iD).app (op ⦋0⦌) z = v :=
  have := fibration_pairFillers (iD := iD) hZ φ
  have := Canon.fibration_pullback_fst f π
  have : SSet.KanComplex (pullback f π : SSet.{0}) := isFibrant_of_fibration (pullback.fst f π)
  (Values.mk_mem_range_mapπ₀_iff _ v).1 (preimage_classesBelow_subset (pullback.snd f π) _ hv)

/-- **Both signs have pairs of fillers.**  Over a configuration over the turns below the components
with pairs of fillers, each lift with a constant sign has a pair of fillers. -/
theorem exists_pairFillers_signLift {r k : ℕ} {π : Q ⟶ (smoothTurnSet r k : SSet.{0})}
    [Fibration π] [SSet.KanComplex (smoothSignedTurnSet r k : SSet.{0})]
    {β : pullback (forgetSign r k) π ⟶ mapSpace A' Z}
    (φ : pullback β (mapSpace.precomp iM Z) ⟶ mapSpace R Z) (hZ : IsInjectivelyFibrant Z)
    {q : Q _⦋0⦌}
    (hq : SSet.π₀.mk q ∈
      classesBelow (pullback.snd (forgetSign r k) π) (Set.range (SSet.mapπ₀ (pairFillers φ iD))))
    (b : Bool) :
    ∃ z, (pairFillers φ iD).app (op ⦋0⦌) z = (signLift π b).app _ q := by
  refine exists_pairFillers_app_eq φ hZ ?_
  rwa [SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, pullback.lift_snd]

end TangleGeneral.DimensionOne
