import Canon.StandardForms.CubicCode
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Data.Fintype.Pi

/-!
# Haah's cubic code on the infinite lattice: statement

The generators of Haah's cubic code on `ℤ³` commute and are carried to one another by
translations, their corner factors multiply to the identity, and no operator but the identity
that lives on one site, or repeats along a line of period one, commutes with all of them.
-/

namespace StandardForms

namespace CubicCode

open Quantum Quantum.CubicCode

/-- **Haah's cubic code is a commuting translation-invariant stabilizer code.** On `ℤ³`, up to
phase, the generators `A_v`, `B_v` commute with one another and translation by `w` carries them
to `A_{v+w}`, `B_{v+w}` and so maps the group `S` that they generate onto itself.
(i) `A_v` acts only on the eight corners `v + a`, `a ∈ {0,1}³`, and `B_v` only on the corners
`v - a`, and the eight single-site factors of each multiply to the identity.
(ii) An operator on one site that commutes with `S` is the identity up to phase.
(iii) For each of the 13 directions `d` of period one, an operator of possibly infinite support
that lives on a line `p + ℤd`, is invariant under translation by `d` and commutes with `S` is
the identity up to phase.

Catalogue: qt-thm-w-std-haah-s-cubic-code-is-a-commuting-translation-inv

See more: haah-local-stabilizer-codes p.4 -/
theorem isCubicCode :
    (∀ s t, pauliForm (generator s) (generator t) = 0) ∧
    (∀ v w : Fin 3 → ℤ,
      (generator (Sum.inl v)).mapDomain (Prod.map (· + w) id) = generator (Sum.inl (v + w)) ∧
      (generator (Sum.inr v)).mapDomain (Prod.map (· + w) id) = generator (Sum.inr (v + w))) ∧
    (∀ w : Fin 3 → ℤ,
      (AddSubgroup.closure (Set.range generator)).map
          (Finsupp.mapDomain.addMonoidHom (Prod.map (· + w) id)) =
        AddSubgroup.closure (Set.range generator)) ∧
    (∀ v : Fin 3 → ℤ,
      (∀ q ∈ (generator (Sum.inl v)).support,
        ∃ a : Fin 3 → Fin 2, q.1 = v + fun i => ((a i : ℕ) : ℤ)) ∧
      (∀ j : Fin 2,
        ∑ a : Fin 3 → Fin 2, generator (Sum.inl v) (v + fun i => ((a i : ℕ) : ℤ), j) = 0) ∧
      (∀ q ∈ (generator (Sum.inr v)).support,
        ∃ a : Fin 3 → Fin 2, q.1 = v - fun i => ((a i : ℕ) : ℤ)) ∧
      ∀ j : Fin 2,
        ∑ a : Fin 3 → Fin 2, generator (Sum.inr v) (v - fun i => ((a i : ℕ) : ℤ), j) = 0) ∧
    (∀ (l : PauliVector (Qubit ℤ)) (p : Fin 3 → ℤ),
      (∀ q, q.1 ≠ p → l q = 0) → CommutesWithStabilizer l → l = 0) ∧
    ∀ d ∈ ([![1, 0, 0], ![0, 1, 0], ![0, 0, 1],
        ![1, 1, 0], ![1, -1, 0], ![1, 0, 1], ![1, 0, -1], ![0, 1, 1], ![0, 1, -1],
        ![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![1, -1, -1]] : List (Fin 3 → ℤ)),
      ∀ (l : PauliVector (Qubit ℤ)) (p : Fin 3 → ℤ),
        (∀ q, (∀ t : ℤ, q.1 ≠ p + t • d) → l q = 0) →
        (∀ q, l (q.1 + d, q.2) = l q) →
        CommutesWithStabilizer l → l = 0 :=
  sorry

end CubicCode

end StandardForms
