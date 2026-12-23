import Canon.Skein.Torus.CyclicCommutator
import Canon.Skein.Torus.Presentation

noncomputable section

namespace TorusPresentation.FurtherChecks

/-- `C(t₁,t₂,t₃)` holds (`[tᵢ, tᵢ₊₁]_A = δ tᵢ₊₂` for every `i`) iff the relation set
`Skein.cyclicCommutatorRelators A t` is inside `{0}`. -/
theorem cyclicCommutatorRelators_subset_zero_iff {R B : Type*} [CommRing R] [Ring B]
    [Algebra R B] (A : Rˣ) (t : Fin 3 → B) :
    Skein.cyclicCommutatorRelators A t ⊆ {0} ↔
      ∀ i, deformedCommutator A (t i) (t (i + 1)) = Kauffman.delta A • t (i + 2) := by
  constructor
  · intro h i
    exact sub_eq_zero.1 (Set.mem_singleton_iff.1 (h (Set.mem_range_self i)))
  · rintro h _ ⟨i, rfl⟩
    exact Set.mem_singleton_iff.2 (sub_eq_zero.2 (h i))

/-- Every element of `Skein.cyclicCommutatorRelators A t` is `0` iff `[tᵢ, tᵢ₊₁]_A = δ tᵢ₊₂` for
every `i`. -/
theorem forall_mem_cyclicCommutatorRelators_eq_zero_iff {R B : Type*} [CommRing R] [Ring B]
    [Algebra R B] (A : Rˣ) (t : Fin 3 → B) :
    (∀ x ∈ Skein.cyclicCommutatorRelators A t, x = 0) ↔
      ∀ i, deformedCommutator A (t i) (t (i + 1)) = Kauffman.delta A • t (i + 2) := by
  refine Iff.trans ?_ (cyclicCommutatorRelators_subset_zero_iff A t)
  constructor
  · intro h x hx
    exact Set.mem_singleton_iff.2 (h x hx)
  · intro h x hx
    exact Set.mem_singleton_iff.1 (h hx)

/-- Expanded form: `Skein.cyclicCommutatorRelators A t ⊆ {0}` iff for every `i`,
`A·(tᵢ tᵢ₊₁) − A⁻¹·(tᵢ₊₁ tᵢ) = (A² − A⁻²)·tᵢ₊₂`. -/
theorem cyclicCommutatorRelators_subset_zero_iff_expanded {R B : Type*} [CommRing R] [Ring B]
    [Algebra R B] (A : Rˣ) (t : Fin 3 → B) :
    Skein.cyclicCommutatorRelators A t ⊆ {0} ↔
      ∀ i, (A : R) • (t i * t (i + 1)) - (↑A⁻¹ : R) • (t (i + 1) * t i) =
        ((A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) • t (i + 2) :=
  cyclicCommutatorRelators_subset_zero_iff A t

/-- Dictionary `t 0, t 1, t 2 = t₁, t₂, t₃`: `Skein.cyclicCommutatorRelators A t ⊆ {0}` iff the
three printed equations `[t₁,t₂]_A = δ t₃`, `[t₂,t₃]_A = δ t₁`, `[t₃,t₁]_A = δ t₂` hold. -/
theorem cyclicCommutatorRelators_three_iff {R B : Type*} [CommRing R] [Ring B]
    [Algebra R B] (A : Rˣ) (t : Fin 3 → B) :
    Skein.cyclicCommutatorRelators A t ⊆ {0} ↔
      (deformedCommutator A (t 0) (t 1) = Kauffman.delta A • t 2 ∧
        deformedCommutator A (t 1) (t 2) = Kauffman.delta A • t 0 ∧
        deformedCommutator A (t 2) (t 0) = Kauffman.delta A • t 1) := by
  have e01 : (0 : Fin 3) + 1 = 1 := by decide
  have e02 : (0 : Fin 3) + 2 = 2 := by decide
  have e11 : (1 : Fin 3) + 1 = 2 := by decide
  have e12 : (1 : Fin 3) + 2 = 0 := by decide
  have e21 : (2 : Fin 3) + 1 = 0 := by decide
  have e22 : (2 : Fin 3) + 2 = 1 := by decide
  have cases3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  refine (cyclicCommutatorRelators_subset_zero_iff A t).trans ?_
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · first
        | (have h0 := h 0; rw [e01, e02] at h0; exact h0)
        | exact h 0
    · first
        | (have h1 := h 1; rw [e11, e12] at h1; exact h1)
        | exact h 1
    · first
        | (have h2 := h 2; rw [e21, e22] at h2; exact h2)
        | exact h 2
  · rintro ⟨h0, h1, h2⟩ i
    rcases cases3 i with rfl | rfl | rfl
    · first
        | (rw [e01, e02]; exact h0)
        | exact h0
    · first
        | (rw [e11, e12]; exact h1)
        | exact h1
    · first
        | (rw [e21, e22]; exact h2)
        | exact h2

/-- Each relation `[xᵢ, xᵢ₊₁]_A - δ xᵢ₊₂` of the free algebra maps to `0` in the presented
algebra `R⟨x₁,x₂,x₃ | C(x₁,x₂,x₃)⟩`. -/
theorem presented_relation_eq_zero (R : Type*) [CommRing R] (A : Rˣ) (i : Fin 3) :
    PresentedAlgebra.mk R (Fin 3) (Skein.cyclicCommutatorRelators A (FreeAlgebra.ι R))
      (deformedCommutator A (FreeAlgebra.ι R i) (FreeAlgebra.ι R (i + 1)) -
        Kauffman.delta A • FreeAlgebra.ι R (i + 2)) = 0 := by
  have h : (deformedCommutator A (FreeAlgebra.ι R i) (FreeAlgebra.ι R (i + 1)) -
      Kauffman.delta A • FreeAlgebra.ι R (i + 2)) ∈
        Skein.cyclicCommutatorRelators A (FreeAlgebra.ι R) := ⟨i, rfl⟩
  have h2 := RingQuot.mkAlgHom_rel R
    (s := fun a b : FreeAlgebra R (Fin 3) =>
      a ∈ Skein.cyclicCommutatorRelators A (FreeAlgebra.ι R) ∧ b = 0)
    (⟨h, rfl⟩ : _ ∧ (0 : FreeAlgebra R (Fin 3)) = 0)
  exact h2.trans (map_zero _)

/-- In `R⟨x₁,x₂,x₃ | C(x₁,x₂,x₃)⟩` the generators `gᵢ` satisfy `[gᵢ, gᵢ₊₁]_A = δ gᵢ₊₂`. -/
theorem presented_gen_deformedCommutator (R : Type*) [CommRing R] (A : Rˣ) (i : Fin 3) :
    let g : Fin 3 → PresentedAlgebra R (Fin 3)
        (Skein.cyclicCommutatorRelators A (FreeAlgebra.ι R)) := fun j =>
      PresentedAlgebra.mk R (Fin 3) _ (FreeAlgebra.ι R j)
    deformedCommutator A (g i) (g (i + 1)) = Kauffman.delta A • g (i + 2) := by
  intro g
  have h := presented_relation_eq_zero R A i
  simp only [deformedCommutator, map_sub, map_smul, map_mul] at h
  exact sub_eq_zero.1 h

/-- The generators of `R⟨x₁,x₂,x₃ | C(x₁,x₂,x₃)⟩` satisfy `C`: their relation set is inside
`{0}`. -/
theorem presented_gen_subset_zero (R : Type*) [CommRing R] (A : Rˣ) :
    Skein.cyclicCommutatorRelators A (fun j => PresentedAlgebra.mk R (Fin 3)
      (Skein.cyclicCommutatorRelators A (FreeAlgebra.ι R)) (FreeAlgebra.ι R j)) ⊆ {0} :=
  (cyclicCommutatorRelators_subset_zero_iff A _).2 fun i =>
    presented_gen_deformedCommutator R A i

/-- The three printed equations among the generators `g₁, g₂, g₃` (`g 0, g 1, g 2`) of
`R⟨x₁,x₂,x₃ | C(x₁,x₂,x₃)⟩`: `[g₁,g₂]_A = δ g₃`, `[g₂,g₃]_A = δ g₁`, `[g₃,g₁]_A = δ g₂`. -/
theorem presented_gen_three (R : Type*) [CommRing R] (A : Rˣ) :
    let g : Fin 3 → PresentedAlgebra R (Fin 3)
        (Skein.cyclicCommutatorRelators A (FreeAlgebra.ι R)) := fun j =>
      PresentedAlgebra.mk R (Fin 3) _ (FreeAlgebra.ι R j)
    deformedCommutator A (g 0) (g 1) = Kauffman.delta A • g 2 ∧
      deformedCommutator A (g 1) (g 2) = Kauffman.delta A • g 0 ∧
      deformedCommutator A (g 2) (g 0) = Kauffman.delta A • g 1 := by
  intro g
  exact (cyclicCommutatorRelators_three_iff A g).1
    ((cyclicCommutatorRelators_subset_zero_iff A g).2 fun i =>
      presented_gen_deformedCommutator R A i)

end TorusPresentation.FurtherChecks
