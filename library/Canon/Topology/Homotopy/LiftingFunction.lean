import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Path

open unitInterval

namespace ContinuousMap

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]

structure LiftingFunction (p : C(E, B)) where
  lift : C({ef : E × C(I, B) // p ef.1 = ef.2 0}, C(I, E))
  lift_zero : ∀ ef, lift ef 0 = ef.1.1
  comp_lift : ∀ ef, p.comp (lift ef) = ef.1.2

variable {p : C(E, B)} (L : LiftingFunction p)

def LiftingFunction.transport {b b' : B} (f : Path b b') : C(p ⁻¹' {b}, p ⁻¹' {b'}) where
  toFun e := ⟨L.lift ⟨(e.1, f.toContinuousMap), (show p e.1 = b from e.2).trans f.source.symm⟩ 1,
    by simp only [Set.mem_preimage, Set.mem_singleton_iff, ← f.target]
       exact DFunLike.congr_fun (L.comp_lift ⟨(e.1, f.toContinuousMap),
         (show p e.1 = b from e.2).trans f.source.symm⟩) 1⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((continuous_eval_const 1).comp (L.lift.continuous.comp ?_)) _
    exact (continuous_subtype_val.prodMk continuous_const).subtype_mk _

def LiftingFunction.IsHomotopyAssociative : Prop :=
  ∀ {b b' b'' : B} (f : Path b b') (g : Path b' b''),
    ((L.transport g).comp (L.transport f)).Homotopic (L.transport (f.trans g))

end ContinuousMap
