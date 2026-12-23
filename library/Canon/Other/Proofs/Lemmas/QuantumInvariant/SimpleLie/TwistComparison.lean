import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylInvariantFunctional
import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# Comparing the twist forms with a strong Kirby colour at a root of unity

The step of Habiro–Lê's Proposition 8.28 for one component, in the form that needs no description
of the centre: a twist value is the quotient by a factor `N` of a functional `G` on the group ring
of the weights, a colour gives a combination of evaluations, both are compared on the characters
of the root lattice, and an element approximated modulo what vanishes at the root is compared by
symmetrisation over the Weyl group. The factor `N` may itself vanish at the root.

## Main results

* `Canon.CartanDatum.IsFiniteType.exists_quotient_of_symmetrisation`
-/

noncomputable section

open Finset

namespace Canon.CartanDatum

variable {I : Type*} {D : CartanDatum I} {S : Type*} [CommRing S] {k : Type*} [Field k]
  {ev : S →+* k} {ι : Type*} {s : Finset ι} {coef : ι → k} {u : k}
  {χ : ι → (AddMonoidAlgebra S (I → ℤ) →ₛₗ[ev] k)} {G : AddMonoidAlgebra S (I → ℤ) →ₗ[S] S}
  {N : S}

/-- If the quotient of `G` by `N` and the colour agree on the characters of the root lattice, they
agree on the sum of the images under the Weyl group of every element with exponents there. -/
theorem IsFiniteType.exists_quotient_of_symmetrisation (h : D.IsFiniteType)
    [Fintype D.weightLattice.weylGroup]
    (hchar : ∀ κ, D.weightLattice.IsDominant κ → κ ∈ LinearMap.range D.weightLattice.rootHom →
      ∃ t, G (AddMonoidAlgebra.mapRingHom (I → ℤ) (Int.castRingHom S) (D.weylCharacter κ)) =
          N * t ∧
        u * ev t = ∑ i ∈ s, coef i *
          χ i (AddMonoidAlgebra.mapRingHom (I → ℤ) (Int.castRingHom S) (D.weylCharacter κ)))
    {f : AddMonoidAlgebra S (I → ℤ)}
    (hf : ∀ μ ∈ f.coeff.support, μ ∈ LinearMap.range D.weightLattice.rootHom) :
    ∃ t, G (∑ w : D.weightLattice.weylGroup, scalarTransport S w.1 f) = N * t ∧
      u * ev t = ∑ i ∈ s, coef i *
        χ i (∑ w : D.weightLattice.weylGroup, scalarTransport S w.1 f) := by
  refine Submodule.span_induction (R := S)
    (p := fun g _ => ∃ t, G g = N * t ∧ u * ev t = ∑ i ∈ s, coef i * χ i g)
    ?_ ⟨0, by simp⟩ ?_ ?_ (h.symmetrisation_mem_span hf)
  · rintro _ ⟨κ, ⟨hκ, hκ'⟩, rfl⟩
    exact hchar κ hκ hκ'
  · rintro x y _ _ ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩
    exact ⟨a + b, by rw [map_add, ha, hb, mul_add],
      by simp only [map_add, mul_add, sum_add_distrib, ha', hb']⟩
  · rintro r x _ ⟨a, ha, ha'⟩
    refine ⟨r * a, by rw [map_smul, ha, smul_eq_mul]; ring, ?_⟩
    rw [map_mul, mul_left_comm, ha', mul_sum]
    exact sum_congr rfl fun i _ => by rw [map_smulₛₗ, smul_eq_mul]; ring

end Canon.CartanDatum

end
