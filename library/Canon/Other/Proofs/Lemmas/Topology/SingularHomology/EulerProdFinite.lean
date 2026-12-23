import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerAdditivity
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The Euler characteristic of finitely many copies of a space

The product of a space with a finite discrete space has as Euler characteristic that of the space
times the number of points.
-/

noncomputable section

open Set Topology

namespace Canon

/-- The Euler characteristic of finitely many copies of a space. -/
theorem HasEulerChar.prod_finite {X : Type} [TopologicalSpace X] {χ : ℤ} (h : HasEulerChar X χ)
    (ι : Type) [Finite ι] [TopologicalSpace ι] [DiscreteTopology ι] :
    HasEulerChar (X × ι) (Nat.card ι * χ) := by
  suffices H : ∀ n : ℕ, HasEulerChar (X × Fin n) (n * χ) by
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
    rw [Nat.card_eq_of_equiv_fin e]
    exact (H n).of_homeomorph ((Homeomorph.refl X).prodCongr (Homeomorph.mk e.symm
      continuous_of_discreteTopology continuous_of_discreteTopology))
  intro n
  induction n with
  | zero => simpa using hasEulerChar_of_isEmpty (X := X × Fin 0)
  | succ n ih =>
    let e : Fin n ⊕ Fin 1 ≃ₜ Fin (n + 1) := Homeomorph.mk finSumFinEquiv
      continuous_of_discreteTopology continuous_of_discreteTopology
    rw [show ((n + 1 : ℕ) : ℤ) * χ = n * χ + χ by push_cast; ring]
    exact (ih.sum (h.of_homeomorph (Homeomorph.prodUnique X (Fin 1)).symm)).of_homeomorph
      (Homeomorph.prodSumDistrib.symm.trans ((Homeomorph.refl X).prodCongr e))

end Canon
