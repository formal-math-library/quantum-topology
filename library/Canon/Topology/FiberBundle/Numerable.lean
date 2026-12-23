import Mathlib.Topology.FiberBundle.Trivialization
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.UnitInterval

open Set unitInterval

universe u v w

section NumerableCover

variable {ι : Type u} {B : Type v} [TopologicalSpace B]

structure IsNumerableCover (U : ι → Set B) : Prop where
  iUnion_eq : ⋃ i, U i = univ
  locallyFinite : LocallyFinite U
  exists_support_eq : ∀ i : ι, ∃ f : C(B, I), {b | 0 < f b} = U i

end NumerableCover

namespace Bundle

section NumerableBundle

variable (F : Type u) [TopologicalSpace F] {E : Type v} {B : Type w} [TopologicalSpace E]
  [TopologicalSpace B]

def IsNumerableBundle (p : E → B) : Prop :=
  ∃ O : Set (Set B), IsNumerableCover (fun U : O ↦ (U : Set B)) ∧
    ∀ U ∈ O, ∃ e : Trivialization F p, e.baseSet = U

end NumerableBundle

section ContinuousSection

variable {E : Type u} {X : Type v} [TopologicalSpace E] [TopologicalSpace X]

structure ContinuousSection (p : E → X) extends C(X, E) where
  proj_apply : ∀ x : X, p (toFun x) = x

variable {p : E → X}

instance : FunLike (ContinuousSection p) X E where
  coe s := s.toFun
  coe_injective := by
    rintro ⟨f, hf⟩ ⟨g, hg⟩ h
    obtain rfl : f = g := DFunLike.coe_injective h
    rfl

instance : ContinuousMapClass (ContinuousSection p) X E where
  map_continuous s := s.continuous_toFun

end ContinuousSection

end Bundle
