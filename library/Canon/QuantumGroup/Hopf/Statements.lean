/-
The Hopf algebra structure of the quantum group: statement.
-/
import Mathlib.RingTheory.HopfAlgebra.Basic
import Canon.QuantumGroup.Basic

/-!
# The Hopf algebra structure on `U_q(𝔤)`: statement

The quantized enveloping algebra of a symmetrizable generalized Cartan matrix, with generators
`E_i`, `F_i`, `K_i` and `K_i⁻¹`, carries exactly one Hopf algebra structure, on top of its
algebra structure, with the standard values of the coproduct, the counit and the antipode on
the generators.
-/

open scoped TensorProduct

namespace QuantumGroup

/-- **The Hopf algebra structure of `U_q(𝔤)`** (Etingof–Gelaki–Nikshych–Ostrik, Theorem 5.7.2).
Let `C` be a Cartan datum on a finite index set `I` (a symmetrizable generalized Cartan matrix
`(a i j)` with positive symmetrizers `d i`), `k` a field and `q` a unit of `k` such that
`q_i = q ^ d i` is neither `1` nor `-1` for any `i`.  Let `U = Uq k q (RootDatum.rootLattice C)`
be the quantized enveloping algebra whose generators are the `E_i`, the `F_i` and the monomials
in the `K_i` and their inverses; here `K_i = K (Finsupp.single i 1)` and
`K_i⁻¹ = K (-Finsupp.single i 1)`.

Then there is exactly one Hopf algebra structure `H` on `U` whose algebra structure is the given
one and whose coproduct `Δ`, counit `ε` and antipode `S` satisfy, for every `i`,

* `Δ K_i = K_i ⊗ K_i`, `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`, `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`;
* `ε K_i = 1`, `ε E_i = 0`, `ε F_i = 0`;
* `S K_i = K_i⁻¹`, `S E_i = -E_i K_i⁻¹`, `S F_i = -K_i F_i`.

Catalogue: qt-thm-hopf-algebra-structure-on-the-quantum-group-u-q-g
First proved or stated (we believe): Drinfeld (1985), Hopf algebras and the quantum Yang-Baxter equation; Jimbo (1985), A q-difference analogue of U(g) and the Yang-Baxter equation. -/
theorem Uq.existsUnique_hopfAlgebra {I : Type*} [Finite I] (C : CartanDatum I) (k : Type*)
    [Field k] (q : kˣ) (hq : ∀ i, (q : k) ^ C.d i ≠ 1 ∧ (q : k) ^ C.d i ≠ -1) :
    ∃! H : HopfAlgebra k (Uq k q (RootDatum.rootLattice C)),
      H.toAlgebra = Uq.instAlgebra k q (RootDatum.rootLattice C) ∧
        letI := H.toAlgebra
        ∀ i : I,
          H.comul (Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1)) =
              Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1) ⊗ₜ[k]
                Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1) ∧
            H.comul (Uq.E k q (RootDatum.rootLattice C) i) =
              Uq.E k q (RootDatum.rootLattice C) i ⊗ₜ[k]
                  Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1) +
                (1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k]
                  Uq.E k q (RootDatum.rootLattice C) i ∧
            H.comul (Uq.F k q (RootDatum.rootLattice C) i) =
              Uq.F k q (RootDatum.rootLattice C) i ⊗ₜ[k]
                  (1 : Uq k q (RootDatum.rootLattice C)) +
                Uq.K k q (RootDatum.rootLattice C) (-Finsupp.single i 1) ⊗ₜ[k]
                  Uq.F k q (RootDatum.rootLattice C) i ∧
            H.counit (Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1)) = 1 ∧
            H.counit (Uq.E k q (RootDatum.rootLattice C) i) = 0 ∧
            H.counit (Uq.F k q (RootDatum.rootLattice C) i) = 0 ∧
            H.antipode (Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1)) =
              Uq.K k q (RootDatum.rootLattice C) (-Finsupp.single i 1) ∧
            H.antipode (Uq.E k q (RootDatum.rootLattice C) i) =
              -(Uq.E k q (RootDatum.rootLattice C) i *
                Uq.K k q (RootDatum.rootLattice C) (-Finsupp.single i 1)) ∧
            H.antipode (Uq.F k q (RootDatum.rootLattice C) i) =
              -(Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1) *
                Uq.F k q (RootDatum.rootLattice C) i) :=
  sorry

end QuantumGroup
