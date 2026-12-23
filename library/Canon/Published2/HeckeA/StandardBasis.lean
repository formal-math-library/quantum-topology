import Canon.Lemmas.StandardForms.JimboHecke.StandardBasis
import Canon.StandardForms.JimboHecke
import Mathlib.LinearAlgebra.Basis.SMul

/-!
# The standard basis and the standard trace of the Hecke algebra of type A

The Hecke algebra on `n` strands is free over its ground ring, with one basis vector `T_π` for each
permutation `π` of `n` points: the product of the generators along a reduced word of `π`.  The
coefficient of `T_1 = 1` is the standard symmetrising trace.  For the quadratic relation
`T ^ 2 = (s ^ 2 - 1) T + s ^ 2` the multiples `(x s⁻¹) ^ ℓ(π) T_π` are the positive permutation
braids of the skein algebra of braids, each named by the permutation `π⁻¹` of its end points.

## Main definitions

* `Published2.HeckeA.standardBasis a b n`: the basis `T_π`.
* `Published2.HeckeA.standardTrace a b n`: the coefficient of `T_1`.
* `Published2.HeckeA.permutationBraidBasis s x n`: the basis of positive permutation braids.
-/

open StandardForms.JimboHecke

namespace Published2.HeckeA

variable {R : Type*} [CommRing R]

/-- The Hecke algebra has a basis whose vector at `π` is the product of the generators along every
reduced word of `π`. -/
theorem exists_standardBasis (a b : R) (n : ℕ) :
    ∃ B : Module.Basis (Equiv.Perm (Fin n)) R (HeckeAlgebraB R a b n),
      ∀ (π : Equiv.Perm (Fin n)) (w : List (Fin (n - 1))), IsReducedWord π w →
        B π = (w.map (HeckeAlgebraB.T a b)).prod := by
  cases subsingleton_or_nontrivial R with
  | inl h =>
    have := Module.subsingleton R (HeckeAlgebraB R a b n)
    exact ⟨⟨0⟩, fun _ _ _ => Subsingleton.elim _ _⟩
  | inr h =>
    obtain ⟨B, hB⟩ := exists_permBasis a b n
    exact ⟨B, fun π w hw => hB π w hw.1 hw.2⟩

/-- **The standard basis** `T_π` of the Hecke algebra of type A on `n` strands, indexed by the
permutations of `n` points: for every reduced word `π = s_{i₁} ⋯ s_{i_l}` in the transpositions of
neighbours, `T_π` is the product `T i₁ ⋯ T i_l` of the generators.

See more: lusztig-hecke-unequal-parameters p.22
See more: birman-brendle-braids-survey p.47
Convention: any quadratic relation `T i ^ 2 = a T i + b`; the basis is chosen, but it is determined by the products along reduced words. -/
noncomputable def standardBasis (a b : R) (n : ℕ) :
    Module.Basis (Equiv.Perm (Fin n)) R (HeckeAlgebraB R a b n) :=
  (exists_standardBasis a b n).choose

/-- The basis vector of a permutation is the product of the generators along any reduced word. -/
theorem standardBasis_apply (a b : R) {n : ℕ} {π : Equiv.Perm (Fin n)} {w : List (Fin (n - 1))}
    (h : IsReducedWord π w) : standardBasis a b n π = (w.map (HeckeAlgebraB.T a b)).prod :=
  (exists_standardBasis a b n).choose_spec π w h

/-- **The standard trace** of the Hecke algebra of type A: the linear form that sends an element to
its coefficient at `T_1 = 1` in the standard basis, so that `τ(T_π) = 0` for every other
permutation.

See more: lusztig-hecke-unequal-parameters p.47
Convention: the source has the basis normalised by units, with the same vector `T_1`. -/
noncomputable def standardTrace (a b : R) (n : ℕ) : HeckeAlgebraB R a b n →ₗ[R] R :=
  (standardBasis a b n).coord 1

/-- **The basis of positive permutation braids** of the Hecke algebra `H_q(n)`, `q = s ^ 2`.  The
braid of a permutation `π` joins each point `i` at the top to the point `π i` at the bottom, its
crossings are positive and no two strings cross twice.  Products of braids are read from the top, so
the vector at a permutation `π` with `l` inversions is `(x s⁻¹) ^ l T_{π⁻¹}`, the product of the
positive crossings `x s⁻¹ T i` along any reduced word of `π⁻¹`.

See more: aiston-morton-idempotents-hecke p.4 -/
noncomputable def permutationBraidBasis (s x : Rˣ) (n : ℕ) :
    Module.Basis (Equiv.Perm (Fin n)) R (HeckeAlgebraB R ((s : R) ^ 2 - 1) ((s : R) ^ 2) n) :=
  ((standardBasis _ _ n).unitsSMul fun π => (x * s⁻¹) ^ Garside.Perm.invCount π).reindex
    (Equiv.inv _)

end Published2.HeckeA
