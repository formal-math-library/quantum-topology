import Canon.Lemmas.Links2.LocalCoefficients.IntervalHomology
import Canon.Published2.LocalCoefficients.DualityMap
import Canon.Published2.LocalCoefficients.Subspace.Sanity
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Tests for the duality map with local coefficients

* the value on the class of a cocycle, and the dependence on the class of the chain alone;
* the cycles relative to empty subspaces are the cycles;
* the interval is a cycle relative to its two end points;
* Poincaré–Lefschetz duality for the interval and its boundary, for constant coefficients.
-/

namespace Published2.LocalCoefficients.DualityMapTests

universe u v w w'

open scoped TensorProduct

open Constant

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] (L : LocalSystem.{u, v, w} R X)
  {M : LocalSystem.{u, v, w'} R X} {S T : Set X} {p q n : ℕ} (h : p + q = n)

/-- The duality map sends the class of a cocycle to the class of its cap product with the chain. -/
theorem dualityMap_class (z : triadCycles M S T n) (c : relativeCocycles L S q) :
    dualityMap L h z (relativeCocycleClass L S q c) =
      relativeCycleClass (tensor L M) T p ⟨cap L M h c z, cap_mem_relativeCycles h z.2 c.2⟩ :=
  Algebra.factor_apply ..

/-- The duality map depends on the chain only through its class relative to the two subspaces. -/
theorem dualityMap_eq (z z' : triadCycles M S T n) (w : Chain M (n + 1))
    (hw : boundary M n w - (z - z') ∈ chainsIn M S n ⊔ chainsIn M T n) :
    dualityMap L h z = dualityMap L h z' := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨c, rfl⟩ := surjective_relativeCocycleClass L S q x
  rw [dualityMap_class, dualityMap_class, ← sub_eq_zero, ← map_sub, relativeCycleClass_eq_zero_iff]
  obtain ⟨s, hs, t, ht, e⟩ := Submodule.mem_sup.1 hw
  refine ⟨cap L M (p := p + 1) (q := q) (by omega) c w, ?_⟩
  have e' : cap L M h c (boundary M n w) - (cap L M h c z - cap L M h c z') = cap L M h c t := by
    rw [← map_sub, ← map_sub, ← e, map_add, cap_eq_zero h c.2.1 hs, zero_add]
  rw [boundary_cap, LinearMap.mem_ker.1 c.2.2, map_zero, LinearMap.zero_apply, smul_zero, add_zero]
  exact e' ▸ cap_mem_chainsIn h _ ht

/-- The cycles relative to two empty subspaces are the cycles. -/
theorem triadCycles_empty (n : ℕ) : triadCycles M ∅ ∅ n = cycles M n := by
  cases n with
  | zero => rfl
  | succ n =>
    change (chainsIn M ∅ n ⊔ chainsIn M ∅ n).comap _ = _
    rw [sup_idem, Tests.chainsIn_empty]
    rfl

/-- The interval is a cycle relative to its two end points. -/
theorem interval_mem_triadCycles (B : ModuleCat.{w} R) (b : B) :
    single B interval b ∈ triadCycles (constant unitInterval B) {0} {1} 1 := by
  change boundary (constant unitInterval B) 0 _ ∈ chainsIn _ {0} 0 ⊔ chainsIn _ {1} 0
  rw [boundary_single_zero, interval_one, interval_zero]
  exact sub_mem (Submodule.mem_sup_right (single_mem B (by rintro _ ⟨_, rfl⟩; rfl) b))
    (Submodule.mem_sup_left (single_mem B (by rintro _ ⟨_, rfl⟩; rfl) b))

/-- The constant functions, as cohomology classes of the interval in degree zero. -/
noncomputable def constantClass (A : ModuleCat.{w} R) :
    A →ₗ[R] relativeCohomology (constant unitInterval A) ∅ 0 :=
  relativeCocycleClass (constant unitInterval A) ∅ 0 ∘ₗ
    (LinearMap.pi fun _ => LinearMap.id :
      A →ₗ[R] (C(stdSimplex ℝ (Fin 1), unitInterval) → A)).codRestrict _ fun a =>
        ⟨fun _ hσ => (hσ ⟨stdSimplex.vertex 0, rfl⟩).elim, funext fun σ =>
          (coboundary_zero_apply _ σ).trans (sub_self a)⟩

/-- The cohomology of the interval in degree zero consists of the constant functions. -/
theorem bijective_constantClass (A : ModuleCat.{w} R) : Function.Bijective (constantClass A) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun y => ?_⟩
  · exact congrFun ((relativeCocycleClass_zero_eq_zero_iff _ _ _).1 ha) (.const _ 0)
  · obtain ⟨c, rfl⟩ := surjective_relativeCocycleClass (constant unitInterval A) ∅ 0 y
    have : PathConnectedSpace unitInterval := isPathConnected_iff_pathConnectedSpace.1
      ((convex_Icc 0 1).isPathConnected ⟨0, unitInterval.zero_mem⟩)
    refine ⟨c.1 (.const _ 0), congrArg (relativeCocycleClass (constant unitInterval A) ∅ 0)
      (Subtype.ext (funext fun σ => ?_))⟩
    exact eq_of_coboundary_eq_zero c.2.2 _ _

/-- The interval with a coefficient, as a cycle relative to the set of its end points. -/
noncomputable def intervalCycle (B : ModuleCat.{w} R) (b : B) :
    triadCycles (constant unitInterval B) ∅ {0, 1} 1 :=
  ⟨single B interval b, Submodule.mem_sup_right (boundary_interval_mem B b)⟩

/-- The value of the duality map of the interval on a constant function. -/
theorem dualityMap_constantClass (A : ModuleCat.{w} R) (B : ModuleCat.{w'} R) (a : A) (b : B)
    (h : tensorSingle A B interval (a ⊗ₜ[R] b) ∈ relativeCycles _ {0, 1} 1) :
    dualityMap (constant unitInterval A) (add_zero 1) (intervalCycle B b) (constantClass A a) =
      relativeCycleClass _ {0, 1} 1 ⟨tensorSingle A B interval (a ⊗ₜ[R] b), h⟩ :=
  (dualityMap_class ..).trans
    (congrArg (relativeCycleClass _ _ 1) (Subtype.ext (cap_const A B interval a b)))

/-- Poincaré–Lefschetz duality for the interval `I`: the cap product with the interval is an
isomorphism from the cohomology of `I` in degree zero to the homology of `I` relative to its
boundary in degree one. -/
theorem bijective_interval (A : ModuleCat.{w} R) :
    Function.Bijective (dualityMap (constant unitInterval A) (add_zero 1)
      (intervalCycle (ModuleCat.of R R) (1 : R))) := by
  refine (Function.Bijective.of_comp_iff _ (bijective_constantClass A)).1 ?_
  obtain ⟨f, hf, hb⟩ := exists_bijective_interval (tensor_constant A (ModuleCat.of R R))
  refine (congrArg Function.Bijective (funext fun a => ?_)).mp
    (hf.comp (TensorProduct.rid R A).symm.bijective)
  obtain ⟨h, hb⟩ := hb (a ⊗ₜ[R] (1 : R))
  exact hb.trans (dualityMap_constantClass A (ModuleCat.of R R) a (1 : R) h).symm

end Published2.LocalCoefficients.DualityMapTests
