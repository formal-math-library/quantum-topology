/-
Statements on associators in the completed algebra of chord diagrams on three strands.
-/
import Canon.StrandChord.Associator
import Canon.StrandChord.KZAssociator

/-!
# Associators: twisting, a rational associator, the Knizhnik–Zamolodchikov associator
-/

namespace StrandChord

open CompletedChordAlgebra

/-- Twisting and the set of all associators, over a field `K` of characteristic zero.

1. If `Φ` is an associator and `F` is an invertible element of the completed algebra on two
   strands that is symmetric (fixed by the exchange of the two strands) and that becomes a scalar
   when either strand is deleted, then the twist of `Φ` by `F` is an associator.
2. Any two associators `Φ` and `Φ'` are related by a twist: `Φ'` is the twist of `Φ` by some
   invertible `F`.
3. The element `F` of the second part can be taken symmetric.

Catalogue: qt-thm-classification-of-associators-up-to-twisting
First proved or stated (we believe): Drinfeld (1989), Quasi-Hopf algebras; Drinfeld (1990), On quasitriangular quasi-Hopf algebras and a group closely connected with Gal(Q̄/Q); Le, Murakami (1996), The universal Vassiliev-Kontsevich invariant for framed oriented links. -/
theorem twist_classification (K : Type*) [Field K] [CharZero K] :
    (∀ (Φ : CompletedChordAlgebra K (Fin 3)) (F : (CompletedChordAlgebra K (Fin 2))ˣ),
      IsAssociator K Φ → permute K (Equiv.swap 0 1) F.val = F.val →
      (∃ c : K, delete K 0 F.val = algebraMap K (CompletedChordAlgebra K (Fin 1)) c) →
      (∃ c : K, delete K 1 F.val = algebraMap K (CompletedChordAlgebra K (Fin 1)) c) →
      IsAssociator K (twist K F Φ)) ∧
    (∀ Φ Φ' : CompletedChordAlgebra K (Fin 3), IsAssociator K Φ → IsAssociator K Φ' →
      ∃ F : (CompletedChordAlgebra K (Fin 2))ˣ, Φ' = twist K F Φ) ∧
    (∀ Φ Φ' : CompletedChordAlgebra K (Fin 3), IsAssociator K Φ → IsAssociator K Φ' →
      ∃ F : (CompletedChordAlgebra K (Fin 2))ˣ,
        permute K (Equiv.swap 0 1) F.val = F.val ∧ Φ' = twist K F Φ) :=
  sorry

/-- There is an associator with rational coefficients: an element `Φ` of the completed algebra
of chord diagrams on three strands over the complex numbers, each of whose terms is a rational
combination of diagrams, that satisfies strong invertibility, skew symmetry, the pentagon
relation and both hexagon relations, the one with `R = exp(u / 2)` and the one with its inverse.

Catalogue: qt-thm-existence-of-a-rational-drinfeld-associator
First proved or stated (we believe): Drinfeld (1990), On quasitriangular quasi-Hopf algebras and a group closely connected with Gal(Q̄/Q). -/
theorem exists_rational_associator :
    ∃ Φ : CompletedChordAlgebra ℂ (Fin 3), IsRational ℂ Φ ∧ IsAssociator ℂ Φ ∧
      permute ℂ (finRotate 3) Φ * double ℂ 1 (rMatrix ℂ (0 : Fin 2) 1)⁻¹.val * Φ =
        (rMatrix ℂ (0 : Fin 3) 2)⁻¹.val * permute ℂ (Equiv.swap 0 1) Φ *
          (rMatrix ℂ (0 : Fin 3) 1)⁻¹.val :=
  sorry

/-- The Knizhnik–Zamolodchikov associator `Φ_KZ = φ(u₁₂ / (2 π i), u₂₃ / (2 π i))` is an
associator: it satisfies strong invertibility, skew symmetry, the pentagon relation and the
hexagon relation; it also satisfies the hexagon relation in which `R`, `R₁₃` and `R₁₂` are
replaced by their inverses.

Catalogue: qt-thm-knizhnik-zamolodchikov-associator-is-a-drinfeld-associator
First proved or stated (we believe): Drinfeld (1989), Quasi-Hopf algebras; Drinfeld (1990), On quasitriangular quasi-Hopf algebras and a group closely connected with Gal(Q̄/Q). -/
theorem isAssociator_kzAssociator :
    IsAssociator ℂ kzAssociator ∧
      permute ℂ (finRotate 3) kzAssociator * double ℂ 1 (rMatrix ℂ (0 : Fin 2) 1)⁻¹.val *
          kzAssociator =
        (rMatrix ℂ (0 : Fin 3) 2)⁻¹.val * permute ℂ (Equiv.swap 0 1) kzAssociator *
          (rMatrix ℂ (0 : Fin 3) 1)⁻¹.val :=
  sorry

end StrandChord
