import Canon.Lemmas.Links3.QuantumGroup.SlTwoExample
import Canon.Published3.QuantumGroup.DualWeight
import Mathlib.LinearAlgebra.Projection

/-!
# The weights of functionals, tested

* The functionals of weight `x` are the dual of the weight space of weight `-x`.
* On the vector representation of quantum `sl₂` the first coordinate has weight `-1` and the second
  weight `1`; their sum has no weight.
-/

namespace Published3.QuantumGroup.DualWeightTest

universe u

open _root_.QuantumGroup WeightRep

section General

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {q : kˣ} (M : WeightRep D k q)

/-- Restriction of functionals is a bijection from the weight space of weight `x` of the dual to the
dual of the weight space of weight `-x`. -/
theorem bijective_restrict (x : X) : Function.Bijective
    fun f : M.dualWeight x => (f : Module.Dual k M.V) ∘ₗ (M.weight (-x)).subtype := by
  have hc : IsCompl (M.weight (-x)) (⨆ y ≠ -x, M.weight y) :=
    ⟨M.iSupIndep_weight (-x), codisjoint_iff.2
      ((iSup_split_single M.weight (-x)).symm.trans M.iSup_weight)⟩
  refine ⟨fun f g hfg => Subtype.ext (M.linearMap_ext fun y v hv => ?_), fun g =>
    ⟨⟨g ∘ₗ Submodule.projectionOnto _ _ hc, (Submodule.mem_dualAnnihilator _).2 fun v hv => ?_⟩,
      LinearMap.ext fun v => ?_⟩⟩
  · by_cases hy : y = -x
    · subst hy
      exact LinearMap.congr_fun hfg ⟨v, hv⟩
    · rw [mem_dualWeight.1 f.2 y hy v hv, mem_dualWeight.1 g.2 y hy v hv]
  · rw [LinearMap.comp_apply, (Submodule.projectionOnto_apply_eq_zero_iff hc).2 hv, map_zero]
  · exact congrArg g (Submodule.projectionOnto_apply_left hc v)

end General

/-- The first coordinate on the vector representation has weight `-1` and not weight `1`, and the
second has weight `1`. -/
theorem dualWeight_vector (k : Type u) [Field k] (q : kˣ) :
    firstCoord k q ∈ (vectorRep k q).dualWeight (-1) ∧
      firstCoord k q ∉ (vectorRep k q).dualWeight 1 ∧
      secondCoord k q ∈ (vectorRep k q).dualWeight 1 :=
  ⟨mem_dualWeight.2 fun _ hy _ hv =>
      ((mem_vectorRep_weight k q).1 hv).1 fun h => hy (by simp [← h]),
    fun h => one_ne_zero (α := k) (mem_dualWeight.1 h 1 (by decide) (![1, 0] : Fin 2 → k)
      ((mem_vectorRep_weight k q).2 ⟨fun h => absurd rfl h, fun _ => rfl⟩)),
    mem_dualWeight.2 fun _ hy _ hv => ((mem_vectorRep_weight k q).1 hv).2 fun h => hy h.symm⟩

/-- The sum of the two coordinates on the vector representation has no weight. -/
theorem add_notMem_dualWeight (k : Type u) [Field k] (q : kˣ) (x : ℤ) :
    firstCoord k q + secondCoord k q ∉ (vectorRep k q).dualWeight x := fun h => by
  by_cases hx : x = 1
  · have h1 : (1 : k) + 0 = 0 := mem_dualWeight.1 h 1 (by simp [hx]) (![1, 0] : Fin 2 → k)
      ((mem_vectorRep_weight k q).2 ⟨fun h => absurd rfl h, fun _ => rfl⟩)
    simp at h1
  · have h1 : (0 : k) + 1 = 0 := mem_dualWeight.1 h (-1) (fun h => hx (by omega))
      (![0, 1] : Fin 2 → k)
      ((mem_vectorRep_weight k q).2 ⟨fun _ => rfl, fun h => absurd rfl h⟩)
    simp at h1

end Published3.QuantumGroup.DualWeightTest
