import Canon.CobordismLow.Structured.Proofs.Assembly.ExtSing
import Canon.CobordismLow.Structured.Proofs.SmallSimplices.OpenCover
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.UnitInterval

/-!
# Paths ending at a point, covered by their starting points

The paths of a space that end at a given point form a contractible space. So for two open sets
covering the space, the simplices of paths starting in one of them and those of paths starting in
the other, glued along those of paths starting in both, are weakly contractible.

## Main definitions

* `TangleGeneral.PathsTo e`: the paths ending at `e`.

## Main results

* `TangleGeneral.isWeakEquivalence_toUnit_extComplex`
* `TangleGeneral.PathsTo.contractibleSpace`
* `TangleGeneral.PathsTo.isWeakEquivalence_toUnit_startsIn_sup`
-/

open CategoryTheory Simplicial HigherCat CobordismLow unitInterval
open CartesianMonoidalCategory (toUnit toUnit_unique)

noncomputable section

namespace TangleGeneral

variable {S : Type} [TopologicalSpace S] {e : S}

/-- The paths of `S` that end at `e`, with the compact-open topology. -/
abbrev PathsTo (e : S) : Type :=
  {γ : C(I, S) // γ 1 = e}

/-- The simplices on extended simplices of a contractible space are weakly contractible. -/
theorem isWeakEquivalence_toUnit_extComplex (Y : Type) [TopologicalSpace Y] [ContractibleSpace Y] :
    HigherCat.IsWeakEquivalence (toUnit (extComplex Y)) := by
  obtain ⟨h⟩ := ContractibleSpace.hequiv_unit Y
  have : IsIso (toUnit (extComplex Unit)) :=
    ⟨{ app := fun k => ↾fun _ => ContinuousMap.const _ () }, by
      ext k x; rfl, toUnit_unique _ _⟩
  rw [← toUnit_unique (extSing.map h.toFun ≫ toUnit _) (toUnit _)]
  exact (isWeakEquivalence_extSing_map h).comp (isWeakEquivalence_of_isIso _)

namespace PathsTo

/-- The constant path at the end point. -/
def refl (e : S) : PathsTo e :=
  ⟨ContinuousMap.const I e, rfl⟩

/-- The starting point of a path. -/
def start (γ : PathsTo e) : S :=
  γ.1 0

/-- The starting point depends continuously on the path. -/
theorem continuous_start : Continuous (start : PathsTo e → S) :=
  (ContinuousEvalConst.continuous_eval_const 0).comp continuous_subtype_val

/-- **The paths ending at a point form a contractible space**: shrink them to their end. -/
instance contractibleSpace : ContractibleSpace (PathsTo e) := by
  refine (contractible_iff_id_nullhomotopic _).2 ⟨refl e, ⟨
    { toFun := fun p => ⟨⟨fun s => p.2.1 (σ (σ p.1 * σ s)), by fun_prop⟩, ?_⟩
      continuous_toFun := ?_
      map_zero_left := fun γ => ?_
      map_one_left := fun γ => ?_ }⟩⟩
  · simp [p.2.2]
  · refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    change Continuous fun q : (I × PathsTo e) × I => q.1.2.1 (σ (σ q.1.1 * σ q.2))
    fun_prop
  · ext s
    simp
  · ext s
    simp [refl, γ.2]

/-- The simplices of paths that start in `U`. -/
abbrev startsIn (e : S) (U : Set S) : (extComplex (PathsTo e)).Subcomplex :=
  extSub (start ⁻¹' U)

/-- The paths starting in both sets are the common part. -/
theorem startsIn_inter (U V : Set S) : startsIn e (U ∩ V) = startsIn e U ⊓ startsIn e V :=
  extSub_inter _ _

/-- **The gluing of two sorts of paths**: for an open cover of `S` by two sets, the simplices of
paths starting in one of them form a weakly contractible simplicial set. -/
theorem isWeakEquivalence_toUnit_startsIn_sup {U V : Set S} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) :
    HigherCat.IsWeakEquivalence (toUnit (startsIn e U ⊔ startsIn e V).toSSet) := by
  have hι := isWeakEquivalence_extSub_sup_ι _ _ (hU.preimage (continuous_start (e := e)))
    (hV.preimage continuous_start) (by rw [← Set.preimage_union, hUV, Set.preimage_univ])
  rw [← toUnit_unique ((startsIn e U ⊔ startsIn e V).ι ≫ toUnit _) (toUnit _)]
  exact hι.comp (isWeakEquivalence_toUnit_extComplex (PathsTo e))

end PathsTo

end TangleGeneral
