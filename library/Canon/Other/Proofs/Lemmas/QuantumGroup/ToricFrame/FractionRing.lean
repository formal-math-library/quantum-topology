import Canon.Other.Proofs.Lemmas.QuantumGroup.ToricFrame
import Canon.Other.Proofs.Skein.BasedQuantumTorus.FractionRing
import Canon.Other.Proofs.Lemmas.Skein.BasedQuantumTorus.FractionRing

/-!
# The toric frame of a based quantum torus

The monomials of a based quantum torus form a toric frame in its skew field of fractions.
-/

namespace Canon.ToricFrame

open BasedQuantumTorus

variable {ι : Type*} [Fintype ι] {k : Type*} [CommRing k] [IsDomain k]

/-- The toric frame of monomials in the fraction field of the quantum torus of `Λ`. -/
noncomputable def ofMatrix (v : kˣ) (Λ : Matrix ι ι ℤ) (hΛ : ∀ i j, Λ i j = -Λ j i) :
    ToricFrame v (FractionRing v Λ) ι where
  Λ := Λ
  M a := toFractionRing v Λ (monomial v Λ a)
  Λ_skew := hΛ
  M_mul a b := by rw [← map_mul, monomial_mul_monomial, map_smul]
  linearIndependent_M :=
    (linearIndependent_monomial v Λ).map' (toFractionRing v Λ).toLinearMap
      (LinearMap.ker_eq_bot.2 (toFractionRing_injective v Λ))
  exists_fraction x := by
    obtain ⟨r, s, hs, rfl⟩ := exists_inv_mul_eq v Λ x
    have hmem : ∀ y, toFractionRing v Λ y ∈ Submodule.span k
        (Set.range fun a => toFractionRing v Λ (monomial v Λ a)) := fun y => by
      have h := Submodule.mem_map_of_mem (f := (toFractionRing v Λ).toLinearMap)
        ((basis v Λ).mem_span y)
      rwa [Submodule.map_span, ← Set.range_comp, funext (basis_apply v Λ)] at h
    exact ⟨_, hmem r, _, hmem s, toFractionRing_ne_zero v Λ hs, rfl⟩

end Canon.ToricFrame
