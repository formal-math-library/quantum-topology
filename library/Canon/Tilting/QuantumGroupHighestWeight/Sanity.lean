/-
Tests for the highest weights of objects in the category of a quantum group.
-/
import Canon.Tilting.QuantumGroupHighestWeight
import Canon.Lemmas.Checks.Tilting.HighestWeight
import Canon.Lemmas.Tilting.QuantumGroupFusion
import Canon.Lemmas.Tilting.RankOneTilting
import Canon.Lemmas.Tilting.RankOneAndersen
import Canon.Lemmas.Tilting.LowRank.Rank
import Canon.Lemmas.QuantumGroup.LevelParameter
import Canon.Lemmas.QuantumGroup.CartanExamples

/-!
# Tests for highest weights in the category of a quantum group

* The property passes to isomorphic objects.
* In finite type some object has highest weight `x` exactly when `x` is dominant.
* For a simple Lie algebra at a root of unity the objects with a highest weight in the alcove are
  simple, every simple object has one, and two objects with the same one are isomorphic, with
  different ones not.
* The class of an indecomposable tilting module has the highest weight of the module.
* Quantum `sl₂` at the level `k`: the Weyl module `n ≤ k` gives an object of highest weight `m`,
  for `m ≤ k`, exactly when `m = n`.
-/

namespace Tilting.QuantumGroupHighestWeightSanity

open QuantumGroup CategoryTheory MonoidalCategory

universe v u

section General

variable {I : Type v} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k] (ζ : kˣ)

/-- An object isomorphic to one of highest weight `x` has highest weight `x`. -/
theorem hasHighestWeight_of_iso {x : I → ℤ} {S S' : quantumGroupCategory C ζ} (e : S ≅ S')
    (h : quantumGroupCategory.HasHighestWeight C ζ x S) :
    quantumGroupCategory.HasHighestWeight C ζ x S' := by
  obtain ⟨Z, hZ, ⟨f⟩⟩ := h
  exact ⟨Z, hZ, ⟨e.symm ≪≫ f⟩⟩

end General

variable {I : Type} [Fintype I] (C : CartanDatum I) (ζ : ℂˣ)

/-- In finite type exactly the dominant weights are highest weights of objects. -/
theorem exists_hasHighestWeight_iff (hC : C.IsFiniteType) (x : I → ℤ) :
    (∃ S : quantumGroupCategory C ζ, quantumGroupCategory.HasHighestWeight C ζ x S) ↔
      C.IsDominant x := by
  rw [← Checks.TiltingHighestWeight.exists_isIndecomposableTilting_iff C ζ hC x]
  exact ⟨fun ⟨_, _, hZ, _⟩ => ⟨_, hZ⟩, fun ⟨_, hM⟩ =>
    ⟨(quantumGroupCategory.functor C ζ).obj ⟨_, fun _ _ hle => hle _ hM.1⟩, _, hM, ⟨Iso.refl _⟩⟩⟩

/-- At a root of unity the simple objects are the objects with a highest weight in the alcove,
and the weight determines the object and is determined by it. -/
theorem simple_iff_highestWeight (hC : C.IsSimple)
    (h1 : ¬ C.lacingNumber ∣ orderOf (ζ ^ 2) → C.coxeterNumber ≤ orderOf (ζ ^ 2))
    (h2 : C.lacingNumber ∣ orderOf (ζ ^ 2) →
      C.dualCoxeterNumber ≤ orderOf (ζ ^ 2) / C.lacingNumber) :
    (∀ S : quantumGroupCategory C ζ,
      Simple S ↔ ∃ x ∈ C.alcove (orderOf (ζ ^ 2)),
        quantumGroupCategory.HasHighestWeight C ζ x S) ∧
    ∀ x ∈ C.alcove (orderOf (ζ ^ 2)), ∀ y ∈ C.alcove (orderOf (ζ ^ 2)),
      ∀ S S' : quantumGroupCategory C ζ, quantumGroupCategory.HasHighestWeight C ζ x S →
        quantumGroupCategory.HasHighestWeight C ζ y S' → (Nonempty (S ≅ S') ↔ x = y) := by
  classical
  obtain ⟨-, hS, hI, hE⟩ := quantumGroupCategory.isFusion C ζ hC h1 h2
  refine ⟨fun S => ⟨fun h => ?_, fun ⟨x, hx, Z, hZ, ⟨e⟩⟩ => ?_⟩,
    fun x hx y hy S S' ⟨Z, hZ, ⟨e⟩⟩ ⟨Z', hZ', ⟨e'⟩⟩ => ⟨fun ⟨f⟩ => ?_, fun h => ?_⟩⟩
  · obtain ⟨x, hx, T, hT, he⟩ := hE S h
    exact ⟨x, hx, (quantumGroupCategory.functor C ζ).obj T, hT, he⟩
  · have : Simple Z := (hS x hx).2 Z.as hZ
    exact Simple.of_iso e
  · exact hI x hx y hy Z.as Z'.as hZ hZ' ⟨e.symm ≪≫ f ≪≫ e'⟩
  · subst h
    obtain ⟨f⟩ := nonempty_iso_of_isIndecomposableTilting_of_isFiniteType C ζ hC.1 hZ hZ'
    exact ⟨e ≪≫ (quantumGroupCategory.functor C ζ).mapIso
      ((quantumGroupCategory.tilting C ζ).isoMk f) ≪≫ e'.symm⟩

/-- The class of an indecomposable tilting module with highest weight `x` in the alcove has the
highest weight `y`, in the alcove, exactly when `y = x`. -/
theorem hasHighestWeight_functor_iff (hC : C.IsSimple)
    (h1 : ¬ C.lacingNumber ∣ orderOf (ζ ^ 2) → C.coxeterNumber ≤ orderOf (ζ ^ 2))
    (h2 : C.lacingNumber ∣ orderOf (ζ ^ 2) →
      C.dualCoxeterNumber ≤ orderOf (ζ ^ 2) / C.lacingNumber) {x y : I → ℤ}
    (hx : x ∈ C.alcove (orderOf (ζ ^ 2))) (hy : y ∈ C.alcove (orderOf (ζ ^ 2)))
    (T : (quantumGroupCategory.tilting C ζ).FullSubcategory)
    (hT : IsIndecomposableTilting C ζ x T.obj) :
    quantumGroupCategory.HasHighestWeight C ζ y ((quantumGroupCategory.functor C ζ).obj T) ↔
      y = x :=
  ⟨fun h => ((simple_iff_highestWeight C ζ hC h1 h2).2 y hy x hx _ _ h ⟨_, hT, ⟨Iso.refl _⟩⟩).1
    ⟨Iso.refl _⟩, fun h => h ▸ ⟨_, hT, ⟨Iso.refl _⟩⟩⟩

open CartanDatum in
/-- Quantum `sl₂` at the level `k`: the class of the Weyl module of highest weight `n ≤ k` has
highest weight `m ≤ k` exactly when `m = n`. -/
theorem hasHighestWeight_rankOneWeyl_iff (k n m : ℕ) (hn : n ≤ k) (hm : m ≤ k) :
    ∃ h : quantumGroupCategory.tilting (typeA 1)
        ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index)
        (rankOneWeyl (typeA 1) ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index) n),
      quantumGroupCategory.HasHighestWeight (typeA 1)
          ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index) (fun _ => (m : ℤ))
          ((quantumGroupCategory.functor (typeA 1)
            ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index)).obj
            ⟨rankOneWeyl (typeA 1) ((typeA 1).levelRMatrixRoot k ^ (typeA 1).index) n, h⟩) ↔
        m = n := by
  set ζ := (typeA 1).levelRMatrixRoot k ^ (typeA 1).index
  have ho : orderOf (ζ ^ 2) = k + 2 := by
    rw [(isSimple_typeA (n := 1) le_rfl).orderOf_levelRMatrixRoot_zpow_index_sq k,
      typeA_lacingNumber le_rfl, typeA_dualCoxeterNumber, one_mul]
  have hq : qFactorial (ζ ^ (typeA 1).d default) n ≠ 0 := by
    rw [show (typeA 1).d default = 1 from rfl, pow_one]
    exact qFactorial_ne_zero_of_lt_orderOf _ (by rw [ho]; omega) (by rw [ho]; omega)
  have hT := isIndecomposableTilting_rankOneWeyl_of_qFactorial_ne_zero ζ n hq
  have hmem : ∀ j : ℕ, j ≤ k → (fun _ => (j : ℤ) : Fin 1 → ℤ) ∈
      (typeA 1).alcove (orderOf (ζ ^ 2)) := fun j hj => by
    rw [ho, mem_alcove_typeA le_rfl]
    refine ⟨fun _ => Int.natCast_nonneg j, ?_⟩
    simp only [Fin.sum_univ_one]
    push_cast
    omega
  obtain ⟨-, hI⟩ := simple_iff_highestWeight (typeA 1) ζ (isSimple_typeA le_rfl)
    (fun h => absurd (by rw [typeA_lacingNumber le_rfl]; exact one_dvd _) h)
    (fun _ => by rw [typeA_lacingNumber le_rfl, typeA_dualCoxeterNumber, ho, Nat.div_one]; omega)
  refine ⟨fun _ _ hle => hle _ hT.1, fun h => ?_, fun h => ?_⟩
  · exact Int.ofNat_inj.1 (congrFun ((hI _ (hmem m hm) _ (hmem n hn) _ _ h
      ⟨_, hT, ⟨Iso.refl _⟩⟩).1 ⟨Iso.refl _⟩) 0)
  · subst h
    exact ⟨_, hT, ⟨Iso.refl _⟩⟩

end Tilting.QuantumGroupHighestWeightSanity
