/-
Tests of the elementary surfaces with an interval and of the building blocks.
-/
import Canon.Topology.Knot.Khovanov.TangleOneOne.BuildingBlock
import Canon.Lemmas.BarNatan.IntervalGeneration
import Canon.BarNatan.CobordismDegree

/-!
# Tests of `T1`, `T2` and the building blocks
-/

namespace Khovanov.BuildingBlockSanity

open BarNatan BarNatan.Cobordism

/-- `T1` starts at the interval alone and ends at one circle beside the interval; `T2` runs the
other way. -/
theorem saddle_ends :
    Fintype.card interval.Loop = 0 ∧ Fintype.card circleInterval.Loop = 1 ∧
      interval.pair 0 = 1 ∧ circleInterval.pair 0 = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `T1` is connected, of genus `0`: the circle, the two intervals and both side intervals lie on
one component. -/
theorem saddleSplit_connected (x y : Port interval circleInterval) :
    saddleSplit.rel.r x y ∧ saddleSplit.genus x = 0 ∧ saddleSplit.closed = 0 :=
  ⟨trivial, rfl, rfl⟩

/-- `T2` is connected, of genus `0`. -/
theorem saddleMerge_connected (x y : Port circleInterval interval) :
    saddleMerge.rel.r x y ∧ saddleMerge.genus x = 0 ∧ saddleMerge.closed = 0 :=
  ⟨trivial, rfl, rfl⟩

/-- Both saddles are annuli: two boundary circles, one of them the circle and the other made of
the four arcs, and Euler characteristic `0`. -/
theorem saddle_annulus :
    circleCount interval circleInterval Finset.univ = 2 ∧
      circleCount circleInterval interval Finset.univ = 2 ∧
      saddleSplit.eulerChar = 0 ∧ saddleMerge.eulerChar = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Running `T1` and then `T2` puts a handle on the strip. -/
theorem split_merge : saddleSplit.comp saddleMerge = connected interval interval 1 := by
  decide +kernel

/-- Running `T2` and then `T1` gives a connected surface of genus `0`. -/
theorem merge_split :
    saddleMerge.comp saddleSplit = connected circleInterval circleInterval 0 := by
  decide +kernel

/-- The identity strip is none of the saddles composed. -/
theorem split_merge_ne_id : saddleSplit.comp saddleMerge ≠ Cobordism.id interval := by
  decide +kernel

/-- `T1` beside a cylinder and a merge of circles beside `id_I` are building blocks. -/
theorem page_examples :
    IsBuildingBlock ((Cobordism.id (Smoothing.circles 1)).disjointUnion saddleSplit) ∧
      IsBuildingBlock ((Cobordism.elementary 1 2).disjointUnion (Cobordism.id interval)) :=
  ⟨.disjointUnion .cylinder .split, .disjointUnion .merge .idInterval⟩

/-- In a building block every component has genus `0` and weight at least `-1`, and none is
without boundary. -/
theorem block_bound {O O' : Smoothing 2} {B : BarNatan.Cobordism O O'} (hB : IsBuildingBlock B) :
    B.closed = 0 ∧ ∀ x, B.genus x = 0 ∧ -1 ≤ B.weight x := by
  have hsad : ∀ (P P' : Smoothing 2), Fintype.card P.Loop + Fintype.card P'.Loop = 1 → ∀ x,
      (connected P P' 0).genus x = 0 ∧ -1 ≤ (connected P P' 0).weight x := by
    intro P P' h x
    refine ⟨rfl, ?_⟩
    unfold weight
    rw [connected_cls, show (connected P P' 0).genus x = 0 from rfl, partWeight_univ_interval]
    omega
  have hcon : ∀ (A A' : Smoothing 0), Fintype.card A.Loop + Fintype.card A'.Loop ≤ 3 → ∀ x,
      (connected A A' 0).genus x = 0 ∧ -1 ≤ (connected A A' 0).weight x := by
    intro A A' h x
    refine ⟨rfl, ?_⟩
    unfold weight
    rw [connected_cls, show (connected A A' 0).genus x = 0 from rfl, partWeight_univ_circles]
    omega
  induction hB with
  | idInterval => exact ⟨rfl, fun x => ⟨rfl, by rw [weight_id]; omega⟩⟩
  | split => exact ⟨rfl, hsad _ _ rfl⟩
  | merge => exact ⟨rfl, hsad _ _ rfl⟩
  | @disjointUnion A A' O O' P B hP _ ih =>
    have hp : P.closed = 0 ∧ ∀ x, P.genus x = 0 ∧ -1 ≤ P.weight x := by
      cases hP with
      | merge => rw [elementary_eq_connected (by omega)]; exact ⟨rfl, hcon _ _ (by decide)⟩
      | split => rw [elementary_eq_connected (by omega)]; exact ⟨rfl, hcon _ _ (by decide)⟩
      | cup => rw [elementary_eq_connected (by omega)]; exact ⟨rfl, hcon _ _ (by decide)⟩
      | cap => rw [elementary_eq_connected (by omega)]; exact ⟨rfl, hcon _ _ (by decide)⟩
      | swap =>
        exact ⟨rfl, fun x => ⟨rfl, by rw [ofIso, transport_weight, weight_id]; omega⟩⟩
      | cylinder => exact ⟨rfl, fun x => ⟨rfl, by rw [weight_id]; omega⟩⟩
    refine ⟨by rw [disjointUnion_closed, hp.1, ih.1]; rfl, fun x => ?_⟩
    rcases exists_leftPort_or_rightPort x with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · rw [weight_leftPort, disjointUnion_genus, unionSide_leftPort]
      exact hp.2 p
    · rw [weight_rightPort, disjointUnion_genus, unionSide_rightPort]
      exact ih.2 p
  | rename a b _ ih =>
    refine ⟨ih.1, fun x => ⟨(ih.2 _).1, ?_⟩⟩
    rw [transport_weight]
    exact (ih.2 _).2

/-- The cylinder and the cup are among the six pieces; a piece has no handle, so a torus with two
holes is none. -/
theorem circle_pieces :
    IsCirclePiece (Cobordism.id (Smoothing.circles 1)) ∧
      IsCirclePiece (Cobordism.elementary 1 0) ∧
      ¬ IsCirclePiece (connected (Smoothing.circles 1) (Smoothing.circles 1) 1) := by
  refine ⟨.cylinder, .cup, fun h => ?_⟩
  exact absurd ((block_bound (.disjointUnion h .idInterval)).2
    (leftPort _ _ _ _ (Sum.inr (Sum.inl (0 : Fin 1))))).1 (by decide +kernel)

/-- The merge, the split, the cap and the exchange of two circles are pieces as well. -/
theorem other_circle_pieces :
    IsCirclePiece (Cobordism.elementary 1 2) ∧ IsCirclePiece (Cobordism.elementary 2 1) ∧
      IsCirclePiece (Cobordism.elementary 0 1) ∧
      IsCirclePiece (Cobordism.ofIso (O₁ := Smoothing.circles 2) (O₁' := Smoothing.circles 2)
        ⟨fun _ => rfl, (Equiv.swap (0 : Fin 2) 1 : Fin 2 ≃ Fin 2)⟩) :=
  ⟨.merge, .split, .cap, .swap⟩

/-- The product on any object is generated, with however many circles beside the interval. -/
theorem identity_generated (O : Smoothing 2) : IsGenerated (Cobordism.id O) :=
  .block (isBuildingBlock_id O)

/-- Every surface between intervals with circles is generated, as the classification of surfaces
predicts. -/
theorem every_surface_generated {O O' : Smoothing 2} (C : BarNatan.Cobordism O O') :
    IsGenerated C :=
  isGenerated C

/-- A strip with a handle is no building block. -/
theorem handle_not_block : ¬ IsBuildingBlock (connected interval interval 1) := fun h =>
  absurd ((block_bound h).2 (Sum.inl 0)).1 Nat.one_ne_zero

/-- A surface of genus `0` that takes two circles into the interval at once is no building block:
it would need two of the saddles. -/
theorem double_saddle_not_block :
    ¬ IsBuildingBlock (connected ((Smoothing.circles 2).union interval) interval 0) := by
  intro h
  have h1 := ((block_bound h).2 (Sum.inl 0)).2
  revert h1
  decide +kernel

/-- A strip beside a sphere is no building block. -/
theorem sphere_not_block :
    ¬ IsBuildingBlock ((Cobordism.elementary 0 0).disjointUnion (Cobordism.id interval)) :=
  fun h => absurd (block_bound h).1 (by decide)

/-- The composite of the two saddles is generated, though it is no building block. -/
theorem generated_split_merge :
    IsGenerated (saddleSplit.comp saddleMerge) ∧
      ¬ IsBuildingBlock (saddleSplit.comp saddleMerge) :=
  ⟨.comp (.block .split) (.block .merge), by rw [split_merge]; exact handle_not_block⟩

end Khovanov.BuildingBlockSanity
