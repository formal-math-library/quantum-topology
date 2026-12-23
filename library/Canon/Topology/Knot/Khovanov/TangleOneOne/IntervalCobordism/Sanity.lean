/-
Tests of the category of cobordisms with one interval.
-/
import Canon.BarNatan.Cob3
import Canon.Topology.Knot.Khovanov.TangleOneOne.IntervalCobordism
import Mathlib.CategoryTheory.Equivalence

/-!
# Tests of `M1`

The morphisms, some composites, and the comparison with the cobordisms of smoothings with two
boundary points.
-/

namespace Khovanov.IntervalCobordismSanity

open CategoryTheory

open BarNatan IntervalCob

/-- A morphism is its surface and every surface is a morphism. -/
theorem surface_bijective (α β : IntervalCob) :
    Function.Bijective (surface : (α ⟶ β) → BarNatan.Cobordism α.smoothing β.smoothing) :=
  ⟨fun _ _ h => hom_ext h, fun C => ⟨homMk C, rfl⟩⟩

/-- The functor to the category of smoothings with two boundary points. -/
def toCob3 : IntervalCob ⥤ Cob3 2 where
  obj α := Cob3.of α.smoothing
  map f := Cob3.homMk (surface f)

/-- `M1` is the category of smoothings with two boundary points and their cobordisms. -/
def equivCob3 : IntervalCob ≌ Cob3 2 where
  functor := toCob3
  inverse :=
    { obj := fun X => ⟨Cob3.smoothing X⟩
      map := fun f => homMk (Cob3.cob f) }
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := Cobordism.id_comp _

/-- The object with no circle: the bare interval. -/
def bare : IntervalCob := ⟨interval⟩

/-- One circle beside the interval. -/
def one : IntervalCob := ⟨circleInterval⟩

/-- The bare interval is an object, and `T1` a morphism out of it. -/
theorem bare_interval :
    Fintype.card bare.smoothing.Loop = 0 ∧ Nonempty (bare ⟶ one) ∧ Nonempty (one ⟶ bare) :=
  ⟨rfl, ⟨homMk saddleSplit⟩, ⟨homMk saddleMerge⟩⟩

/-- An object may have any number of circles beside its interval. -/
theorem any_number_of_circles (n : ℕ) : ∃ α : IntervalCob, Fintype.card α.smoothing.Loop = n :=
  ⟨⟨(Smoothing.circles n).union interval⟩, Fintype.card_sum.trans
    (congrArg₂ (· + ·) (Fintype.card_fin n) (Fintype.card_fin 0))⟩

/-- The interval has two different ends, and in every surface the two side intervals lie on one
component with both intervals. -/
theorem sides_joined {α β : IntervalCob} (f : α ⟶ β) :
    α.smoothing.pair 0 = 1 ∧ (surface f).rel.r (Sum.inl 0) (Sum.inl 1) := by
  have h : α.smoothing.pair 0 = 1 := α.smoothing.pair_eq_rev 0
  exact ⟨h, h ▸ (surface f).rel_pair 0⟩

/-- An endomorphism of the bare interval is determined by the genus of the component of the
interval and the genera of the components without boundary, and every such pair occurs. -/
theorem bare_endomorphisms : Function.Bijective
    (fun f : bare ⟶ bare => ((surface f).genus (Sum.inl 0), (surface f).closed)) := by
  have hall : ∀ (C : BarNatan.Cobordism interval interval) (x : Port interval interval),
      C.rel.r (Sum.inl 0) x := by
    intro C x
    rcases x with i | l | l
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact C.rel.refl _
      · exact C.rel_pair (0 : Fin 2)
    · exact l.elim0
    · exact l.elim0
  refine ⟨fun f g h => hom_ext (Cobordism.ext' (fun x y => ?_) (fun x => ?_)
    (congrArg Prod.snd h)), fun p => ⟨homMk
      { Cobordism.connected interval interval p.1 with closed := p.2 }, rfl⟩⟩
  · exact ⟨fun _ => (surface g).rel.trans ((surface g).rel.symm (hall _ x)) (hall _ y),
      fun _ => (surface f).rel.trans ((surface f).rel.symm (hall _ x)) (hall _ y)⟩
  · exact (((surface f).genus_congr _ _ (hall _ x)).symm.trans (congrArg Prod.fst h)).trans
      ((surface g).genus_congr _ _ (hall _ x))

/-- `T1` and then `T2` puts a handle on the strip, so it is not the identity. -/
theorem split_then_merge :
    surface (homMk (α := bare) (β := one) saddleSplit ≫ homMk (β := bare) saddleMerge) =
        Cobordism.connected interval interval 1 ∧
      homMk (α := bare) (β := one) saddleSplit ≫ homMk (β := bare) saddleMerge ≠ 𝟙 bare := by
  have h : saddleSplit.comp saddleMerge = Cobordism.connected interval interval 1 := by
    decide +kernel
  refine ⟨h, fun e => ?_⟩
  have e' : saddleSplit.comp saddleMerge = Cobordism.id interval := congrArg surface e
  revert e'
  decide +kernel

/-- A circle split off the interval and capped off leaves the identity strip. -/
theorem split_then_cap :
    surface (homMk (α := bare) (β := one) saddleSplit ≫
      homMk (β := ⟨(Smoothing.circles 0).union interval⟩)
        ((Cobordism.elementary 0 1).disjointUnion (Cobordism.id interval)) ≫
      (isoOfRename (β := bare) (Smoothing.emptyUnion interval)).hom) =
      Cobordism.id interval := by
  change (saddleSplit.comp (((Cobordism.elementary 0 1).disjointUnion
    (Cobordism.id interval)).comp (Cobordism.ofIso (Smoothing.emptyUnion interval)))) = _
  decide +kernel

/-- A circle created beside the interval and merged into it leaves the identity strip. -/
theorem cup_then_merge :
    surface ((isoOfRename (β := bare) (Smoothing.emptyUnion interval)).inv ≫
      homMk (β := one) ((Cobordism.elementary 1 0).disjointUnion (Cobordism.id interval)) ≫
      homMk (β := bare) saddleMerge) = Cobordism.id interval := by
  change ((Cobordism.ofIso (Smoothing.emptyUnion interval).symm).comp
    (((Cobordism.elementary 1 0).disjointUnion (Cobordism.id interval)).comp saddleMerge)) = _
  decide +kernel

/-- A circle created and capped off beside the interval leaves a sphere: composition keeps the
components without boundary. -/
theorem cup_then_cap :
    (surface (homMk (α := ⟨(Smoothing.circles 0).union interval⟩) (β := one)
        ((Cobordism.elementary 1 0).disjointUnion (Cobordism.id interval)) ≫
      homMk (β := ⟨(Smoothing.circles 0).union interval⟩)
        ((Cobordism.elementary 0 1).disjointUnion (Cobordism.id interval)))).closed = {0} := by
  change (((Cobordism.elementary 1 0).disjointUnion (Cobordism.id interval)).comp
    ((Cobordism.elementary 0 1).disjointUnion (Cobordism.id interval))).closed = {0}
  decide +kernel

/-- `T2` and then `T1` joins both circles and the
interval, so it is not the identity. -/
theorem merge_then_split :
    homMk (α := one) (β := bare) saddleMerge ≫ homMk (β := one) saddleSplit ≠ 𝟙 one := by
  intro e
  have e' : saddleMerge.comp saddleSplit = Cobordism.id circleInterval := congrArg surface e
  revert e'
  decide +kernel

end Khovanov.IntervalCobordismSanity
