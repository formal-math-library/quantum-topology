import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylGroupFiniteType
import Canon.Other.Proofs.QuantumGroup.SimpleDatum

/-!
# Normalised simple data

A simple datum with a symmetriser one is normalised: its short roots have squared length two, as
every root has the squared length of a simple root. Conversely a normalised datum has a symmetriser
one.

## Main results

* `Canon.CartanDatum.IsSimple.isNormalisedSimple_of_exists`
* `Canon.CartanDatum.IsNormalisedSimple.exists_d_eq_one`
-/

noncomputable section

open Finsupp

namespace Canon.CartanDatum

variable {I : Type*} {D : CartanDatum I}

/-- A simple datum with a symmetriser one is normalised. -/
theorem IsSimple.isNormalisedSimple_of_exists (h : D.IsSimple) (hd : ∃ i, D.d i = 1) :
    D.IsNormalisedSimple := by
  obtain ⟨i, hi⟩ := hd
  refine ⟨h, fun β ⟨hβ, hmin⟩ ↦ ?_⟩
  have hle := hmin _ (⟨⟨1, one_mem _, i, rfl⟩, single_nonneg.2 zero_le_one⟩ :
    single i (1 : ℤ) ∈ D.positiveRoots)
  have key : ∀ γ ∈ D.positiveRoots, ∃ j, D.form γ γ = 2 * D.d j := by
    rintro γ ⟨⟨g, hg, j, rfl⟩, -⟩
    exact ⟨j, by rw [D.form_of_mem_weylGroup hg]; simp⟩
  obtain ⟨j, hj⟩ : ∃ j, D.form β β = 2 * D.d j := by
    rcases hβ with hβ | hβ
    · exact key _ hβ
    · simpa using key _ hβ
  have := D.d_pos j
  simp [hi, hj] at hle ⊢
  omega

/-- A normalised datum has a symmetriser one: a simple root of least squared length is short. -/
theorem IsNormalisedSimple.exists_d_eq_one (h : D.IsNormalisedSimple) : ∃ i, D.d i = 1 := by
  have := h.1.1.1
  have := h.1.2.1
  obtain ⟨i, hi⟩ := Finite.exists_min D.d
  refine ⟨i, ?_⟩
  have hpos : single i (1 : ℤ) ∈ D.positiveRoots :=
    ⟨⟨1, one_mem _, i, rfl⟩, single_nonneg.2 zero_le_one⟩
  have hshort : D.IsShortRoot (single i 1) := by
    refine ⟨Or.inl hpos, ?_⟩
    rintro γ ⟨⟨g, hg, j, rfl⟩, -⟩
    rw [D.form_of_mem_weylGroup hg]
    simpa using hi j
  have := h.2 _ hshort
  simp at this
  omega

end Canon.CartanDatum

end
