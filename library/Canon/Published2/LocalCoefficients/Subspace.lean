import Canon.Lemmas.Links2.LocalCoefficients.Chains

/-!
# Chains of a subspace and small chains with local coefficients

Let `L` be a system of local coefficients on a space `X`.  The chains of a subspace `A` of `X`
with coefficients in `L` are those singular chains of `X` whose simplices have their image in `A`.
For a family `U` of subsets of `X`, the `U`-small chains are those whose simplices have their image
in some member of the family.

## Main definitions

* `Published2.LocalCoefficients.chainsIn L A n`: the module of the `n`-chains of the subspace `A`.
* `Published2.LocalCoefficients.smallChains L U n`: the module of the `U`-small `n`-chains.
-/

universe u v w

namespace Published2.LocalCoefficients

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] (L : LocalSystem.{u, v, w} R X)

/-- The module of the **chains of a subspace** `A` of `X`, with coefficients in the system `L` on
`X`: the singular chains of `X` in which every simplex with a non-zero coefficient has its image
in `A`.

See more: costello-tcft-calabi-yau p.47
See more: costello-tcft-calabi-yau p.47
See more: costello-tcft-calabi-yau p.20
Convention: the coefficients are in any system of modules over a commutative ring; the source has locally constant sheaves of vector spaces. -/
def chainsIn (A : Set X) (n : ℕ) : Submodule R (Chain L n) where
  carrier := {c | ∀ σ, c σ ≠ 0 → Set.range σ ⊆ A}
  add_mem' {c d} hc hd σ h := by
    by_cases hσ : c σ = 0
    · exact hd σ fun h' => h (by rw [DFinsupp.add_apply, hσ, h', add_zero])
    · exact hc σ hσ
  zero_mem' σ h := absurd rfl h
  smul_mem' r c hc σ h := hc σ fun h' => h (by rw [DFinsupp.smul_apply, h', smul_zero])

/-- The module of the **`U`-small chains**, for a family `U` of subsets of `X`, with coefficients in
the system `L` on `X`: the singular chains of `X` in which every simplex with a non-zero
coefficient has its image in some member of the family.

See more: fnop-foundations-four-manifolds p.139
Convention: any family of subsets and any system of coefficients; the source has an open cover and coefficients in the group ring. -/
def smallChains {ι : Type*} (U : ι → Set X) (n : ℕ) : Submodule R (Chain L n) where
  carrier := {c | ∀ σ, c σ ≠ 0 → ∃ i, Set.range σ ⊆ U i}
  add_mem' {c d} hc hd σ h := by
    by_cases hσ : c σ = 0
    · exact hd σ fun h' => h (by rw [DFinsupp.add_apply, hσ, h', add_zero])
    · exact hc σ hσ
  zero_mem' σ h := absurd rfl h
  smul_mem' r c hc σ h := hc σ fun h' => h (by rw [DFinsupp.smul_apply, h', smul_zero])

end Published2.LocalCoefficients
