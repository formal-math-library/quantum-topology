/-
Tests for the greatest weight of a representation of the restricted quantum group.
-/
import Canon.Published3.QuantumGroup.GreatestWeight
import Canon.QuantumGroup.RestrictedWeight.Sanity
import Canon.Lemmas.RootSystem.FiniteType
import Canon.Lemmas.RootSystem.RankOne
import Canon.Lemmas.QuantumGroup.Sl3VectorRestricted
import Canon.Lemmas.Links3.QuantumGroup.DirectSumWeights
import Canon.Tilting.Category

/-!
# The greatest weight: tests

* For a Cartan datum of finite type there is at most one greatest weight.
* The Weyl module of quantum `𝔰𝔩₂` with highest weight `n` has the greatest weight `n`, and `n - 2`
  is none of its greatest weights for `n ≥ 1`.
* The vector module of quantum `𝔰𝔩₃` has the greatest weight `(1, 0)`, at every parameter.
* The highest weight of an indecomposable tilting module is its greatest weight.
* The zero module has no greatest weight, and neither has a module with weights in two classes
  modulo the root lattice, such as the direct sum of the trivial module and the vector module of
  quantum `𝔰𝔩₃`.
-/

namespace Published3

namespace GreatestWeightSanity

open _root_.QuantumGroup

section General

variable {I : Type*} {C : CartanDatum I} {B : Type*} [CommRing B] {ζ : Bˣ}
variable {V : Type*} [AddCommGroup V] [Module B V]

/-- A sum of simple roots comes from the root lattice, with coefficients that are not negative. -/
theorem exists_toWeight_eq [Fintype I] [DecidableEq I] {x : I → ℤ}
    (hx : x ∈ AddSubmonoid.closure (Set.range C.simpleRoot)) :
    ∃ β : I → ℤ, 0 ≤ β ∧ C.toWeight β = x := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨Pi.single i 1, Pi.single_nonneg.mpr zero_le_one, C.toWeight_single i⟩
  | zero => exact ⟨0, le_rfl, C.toWeight_zero⟩
  | add x y _ _ hx hy =>
    obtain ⟨β, hβ, rfl⟩ := hx
    obtain ⟨γ, hγ, rfl⟩ := hy
    exact ⟨β + γ, add_nonneg hβ hγ, C.toWeight_add β γ⟩

/-- **Uniqueness**: for a Cartan datum of finite type a representation has at most one greatest
weight. -/
theorem IsGreatestWeight.unique [Fintype I] (hC : C.IsFiniteType)
    {ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V} {x y : I → ℤ}
    (hx : IsGreatestWeight ρ x) (hy : IsGreatestWeight ρ y) : x = y := by
  classical
  obtain ⟨β, hβ, h1⟩ := exists_toWeight_eq (hx.2 y hy.1)
  obtain ⟨γ, hγ, h2⟩ := exists_toWeight_eq (hy.2 x hx.1)
  have h3 : β + γ = 0 := hC.toWeight_injective <| by
    rw [C.toWeight_add, h1, h2, C.toWeight_zero]
    abel
  have h4 : β = 0 := le_antisymm (by rw [← h3]; exact le_add_of_nonneg_right hγ) hβ
  rw [h4, C.toWeight_zero] at h1
  exact (sub_eq_zero.mp h1.symm)

/-- The zero module has no greatest weight. -/
theorem not_isGreatestWeight_of_subsingleton [Subsingleton V]
    (ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V) (x : I → ℤ) :
    ¬ IsGreatestWeight ρ x := fun h =>
  h.1 (Subsingleton.elim _ _)

/-- A representation with two weights whose difference is not in the root lattice has no greatest
weight. -/
theorem not_isGreatestWeight_of_notMem
    {ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V} {x y : I → ℤ}
    (hx : RestrictedUq.weightSpace ρ x ≠ ⊥) (hy : RestrictedUq.weightSpace ρ y ≠ ⊥)
    (hxy : x - y ∉ AddSubgroup.closure (Set.range C.simpleRoot)) (z : I → ℤ) :
    ¬ IsGreatestWeight ρ z := by
  intro hz
  have hle : ∀ w ∈ AddSubmonoid.closure (Set.range C.simpleRoot),
      w ∈ AddSubgroup.closure (Set.range C.simpleRoot) := fun w hw =>
    AddSubmonoid.closure_le (S := (AddSubgroup.closure _).toAddSubmonoid).mpr
      AddSubgroup.subset_closure hw
  have h := sub_mem (hle _ (hz.2 y hy)) (hle _ (hz.2 x hx))
  rw [sub_sub_sub_cancel_left] at h
  exact hxy h

end General

/-- The highest weight of an indecomposable tilting module is its greatest weight. -/
theorem isGreatestWeight_of_isIndecomposableTilting {I : Type*} (C : CartanDatum I) {k : Type*}
    [Field k] [Algebra ℚ k] (ζ : kˣ) (x : I → ℤ)
    (M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ))
    (hM : Tilting.IsIndecomposableTilting C ζ x M) : IsGreatestWeight M.ρ x :=
  hM.2.2

section Sl2

open RestrictedWeightSanity

variable (B : Type*) [CommRing B] [IsDomain B] (ζ : Bˣ)

/-- **Quantum `𝔰𝔩₂`**, at a parameter of infinite order: the Weyl module with highest weight `n` has
the greatest weight `n`. -/
theorem isGreatestWeight_weylEnd (hζ : ∀ m : ℤ, ζ ^ m = 1 → m = 0) (n : ℕ) :
    IsGreatestWeight (C := CartanDatum.typeA 1) (weylEnd B ζ n) (fun _ => (n : ℤ)) := by
  refine ⟨fun h => ?_, fun y hy => ?_⟩
  · have h1 := single_mem_weightSpace_weylEnd B ζ n 0 (fun _ => (n : ℤ)) (by simp)
    rw [h, Submodule.mem_bot] at h1
    have h2 := congrFun h1 0
    rw [Pi.single_eq_same] at h2
    exact one_ne_zero h2
  · obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hy
    obtain ⟨a, ha⟩ : ∃ a : Fin (n + 1), y 0 = (n : ℤ) - 2 * ((a : ℕ) : ℤ) := by
      by_contra hne
      push Not at hne
      exact hv0 (funext fun a => apply_eq_zero_of_mem_weightSpace B ζ hζ n hv a (hne a))
    have h2 : (fun _ => (n : ℤ)) - y = (a : ℕ) • (CartanDatum.typeA 1).simpleRoot 0 := by
      funext i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      have h3 : (CartanDatum.typeA 1).simpleRoot 0 0 = 2 := rfl
      rw [Pi.sub_apply, ha, Pi.smul_apply, h3, nsmul_eq_mul]
      ring
    rw [h2]
    exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self 0)) _

/-- The weight `n - 2` of the Weyl module with highest weight `n ≥ 1` is not its greatest weight. -/
theorem not_isGreatestWeight_weylEnd (hζ : ∀ m : ℤ, ζ ^ m = 1 → m = 0) (n : ℕ) :
    ¬ IsGreatestWeight (C := CartanDatum.typeA 1) (weylEnd B ζ n) (fun _ => (n : ℤ) - 2) := by
  intro h
  have h1 := congrFun (IsGreatestWeight.unique (CartanDatum.isFiniteType_fin_one _) h
    (isGreatestWeight_weylEnd B ζ hζ n)) 0
  simp at h1

end Sl2

section Sl3

open Sl3Vector

/-- **Quantum `𝔰𝔩₃`**: at every unit of a nontrivial commutative ring the vector module has the
greatest weight `(1, 0)`, the first fundamental weight. -/
theorem isGreatestWeight_vectorModule (B : Type*) [CommRing B] [Nontrivial B] (ζ : Bˣ) :
    IsGreatestWeight (restrictedAction B ζ) ![1, 0] := by
  have h0 : (CartanDatum.typeA 2).simpleRoot 0 = ![2, -1] := by decide
  have h1 : (CartanDatum.typeA 2).simpleRoot 1 = ![-1, 2] := by decide
  have hmem (i : Fin 2) : (CartanDatum.typeA 2).simpleRoot i ∈
      AddSubmonoid.closure (Set.range (CartanDatum.typeA 2).simpleRoot) :=
    AddSubmonoid.subset_closure (Set.mem_range_self i)
  refine ⟨fun h => ?_, fun y hy => ?_⟩
  · have h2 : Pi.single 0 1 ∈ RestrictedUq.weightSpace (restrictedAction B ζ) ![1, 0] :=
      (mem_weightSpace_iff B ζ _ _).mpr fun j hj =>
        Pi.single_eq_of_ne (fun hj0 => hj (by rw [hj0]; rfl)) 1
    rw [h, Submodule.mem_bot] at h2
    have h3 := congrFun h2 0
    rw [Pi.single_eq_same] at h3
    exact one_ne_zero h3
  · obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hy
    obtain ⟨j, rfl⟩ : ∃ j, weightCoord j = y := by
      by_contra hne
      push Not at hne
      exact hv0 (funext fun j => (mem_weightSpace_iff B ζ _ _).mp hv j (hne j))
    fin_cases j
    · exact (by decide : (0 : Fin 2 → ℤ) = ![1, 0] - weightCoord 0) ▸ zero_mem _
    · exact (by decide : ![2, -1] = ![1, 0] - weightCoord 1) ▸ h0 ▸ hmem 0
    · exact (by decide : ![2, -1] + ![-1, 2] = ![1, 0] - weightCoord 2) ▸
        h0 ▸ h1 ▸ add_mem (hmem 0) (hmem 1)

/-- The direct sum of the trivial module and the vector module of quantum `𝔰𝔩₃` has no greatest
weight: the weight `(1, 0)` of the vector module is not in the root lattice. -/
theorem not_isGreatestWeight_trivialSum (k : Type*) [Field k] [Algebra ℚ k] (ζ : kˣ)
    (x : Fin 2 → ℤ) : ¬ IsGreatestWeight (trivialSum k ζ) x := by
  refine not_isGreatestWeight_of_notMem
    ((weightSpace_trivialSum_ne_bot k ζ).mpr (Or.inr ⟨0, rfl⟩))
    ((weightSpace_trivialSum_ne_bot k ζ).mpr (Or.inl rfl)) (fun h => ?_) x
  have h3 : ∀ y ∈ AddSubgroup.closure (Set.range (CartanDatum.typeA 2).simpleRoot),
      (3 : ℤ) ∣ y 0 - y 1 := fun y hy => by
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      revert i
      decide
    | zero => exact dvd_zero 3
    | add y z _ _ hy hz =>
      rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
      exact dvd_add hy hz
    | neg y _ hy =>
      rw [Pi.neg_apply, Pi.neg_apply, ← neg_sub', dvd_neg]
      exact hy
  exact absurd (h3 _ h) (by decide)

end Sl3

end GreatestWeightSanity

end Published3
