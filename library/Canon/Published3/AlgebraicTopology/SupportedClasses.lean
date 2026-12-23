/-
The singular cohomology classes of a space with compact support in a subset.
-/
import Canon.AlgebraicTopology.RelativePath
import Canon.Lemmas.Links3.AlgebraicTopology.CompactSupport

/-!
# Cohomology classes with compact support in a subset

A class of `H^q(X; A)` has compact support in a subset `U` of `X` if it has a cocycle that vanishes
on the singular simplices outside some compact subset of `U`.

## Main definition

* `Published3.supportedClasses R A U q`: the submodule of these classes.
-/

universe u v w

open AlgebraicTopology TopologicalSpace

noncomputable section

namespace Published3

variable (R : Type w) [CommRing R] {X : Type u} [TopologicalSpace X]
  (A : Type v) [AddCommGroup A] [Module R A]

/-- The classes of the singular cohomology `H^q(X; A)` with **compact support in the subset** `U` of
`X`: those in the image of `H^q(X, X - K; A)` for some compact subset `K` of `X` with `K ⊆ U`, that
is, the classes of the cocycles that vanish on all singular simplices outside such a `K`.  For `U =
X` they are the image of the cohomology with compact supports in the cohomology of `X`.

Original citation: Hatcher, Algebraic Topology, 3.3.
See more: standard notion (Manning, Wang, Cohomology and the Bowditch boundary, arXiv:1806.07074) -/
def supportedClasses (U : Set X) (q : ℕ) : Submodule R (singularCohomologyB R X A q) where
  carrier := {c | ∃ K : Compacts X, (K : Set X) ⊆ U ∧
    c ∈ LinearMap.range (relativeCohomology.forget R X A (K : Set X)ᶜ q)}
  zero_mem' := ⟨⊥, by simp, Submodule.zero_mem _⟩
  add_mem' := by
    rintro _ _ ⟨K, hK, c, rfl⟩ ⟨L, hL, d, rfl⟩
    refine ⟨K ⊔ L, by simp [hK, hL], ?_⟩
    rw [← forget_complRestrict q (show (K : Set X) ⊆ (K ⊔ L : Compacts X) by simp) c,
      ← forget_complRestrict q (show (L : Set X) ⊆ (K ⊔ L : Compacts X) by simp) d]
    exact Submodule.add_mem _ ⟨_, rfl⟩ ⟨_, rfl⟩
  smul_mem' := by
    rintro r c ⟨K, hK, hc⟩
    exact ⟨K, hK, Submodule.smul_mem _ r hc⟩

end Published3
