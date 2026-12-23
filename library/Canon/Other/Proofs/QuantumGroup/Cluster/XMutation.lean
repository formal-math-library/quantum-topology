import Canon.Other.Proofs.QuantumGroup.Cluster.QuantumSeed
import Canon.Other.Proofs.Skein.BasedQuantumTorus.FractionRing

/-!
# Quantum X-mutations

A skew-symmetric seed with exchange form `ε` has the quantum torus with generators `X i` and
relations `X i * X j = q ^ (2 * ε i j) • (X j * X i)`. A mutation at `k` acts from the skew field of
the mutated seed to that of the seed by the quantum mutation of Fock and Goncharov.

## Main definitions

* `Canon.mutateForm`, `Canon.IsQuantumXMutation`.
-/

namespace Canon

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The exchange form of the seed mutated at `k`: the rule of `mutateExchangeMatrix` with every
index mutable.


-/
def mutateForm (ε : Matrix ι ι ℤ) (k : ι) : Matrix ι ι ℤ :=
  fun i j => mutateExchangeMatrix (ex := Finset.univ) (fun a b => ε a b)
    ⟨k, Finset.mem_univ k⟩ i ⟨j, Finset.mem_univ j⟩

variable {R : Type*} [CommRing R] [IsDomain R]

/-- The product `(1 + q X) (1 + q ^ 3 X) ⋯ (1 + q ^ (2 * a - 1) X)`. -/
def xMutationProd {D : Type*} [Semiring D] [Algebra R D] (q : Rˣ) (a : ℕ) (x : D) : D :=
  ((List.range a).map fun j => 1 + (q : R) ^ (2 * j + 1) • x).prod

/-- The factor of the image of the `i`-th generator under the mutation at `k`: the product in
`X k` for `|ε i k|` if `ε i k ≤ 0`, the inverse of the product in `(X k)⁻¹` otherwise. -/
noncomputable def xMutationFactor (q : Rˣ) (ε : Matrix ι ι ℤ) (k i : ι) :
    BasedQuantumTorus.FractionRing q ε :=
  let x := BasedQuantumTorus.toFractionRing q ε (BasedQuantumTorus.gen q ε k)
  if ε i k ≤ 0 then xMutationProd q (ε i k).natAbs x else (xMutationProd q (ε i k).natAbs x⁻¹)⁻¹

open BasedQuantumTorus in
/-- The quantum X-mutation at `k` of the skew-symmetric seed with exchange form `ε`, the case of
Fock and Goncharov's seeds with every multiplier `d i` equal to one: the map from the skew field
of the quantum torus of the mutated seed to that of the seed that sends the `k`-th generator to
the inverse of the `k`-th one and every other generator `X' i` to `X i` times the factor in `X k`.


-/
structure IsQuantumXMutation (q : Rˣ) (ε : Matrix ι ι ℤ) (k : ι)
    (Φ : FractionRing q (mutateForm ε k) →ₐ[R] FractionRing q ε) : Prop where
  skew : ε.transpose = -ε
  map_self : Φ (toFractionRing q (mutateForm ε k) (gen q (mutateForm ε k) k)) =
    (toFractionRing q ε (gen q ε k))⁻¹
  map_of_ne : ∀ i, i ≠ k →
    Φ (toFractionRing q (mutateForm ε k) (gen q (mutateForm ε k) i)) =
      toFractionRing q ε (gen q ε i) * xMutationFactor q ε k i

end Canon
