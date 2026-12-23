/-
Dual blocks as chains of the barycentric subdivision.
-/
import Canon.Lemmas.Links2.SimplexIncidence
import Canon.Published2.OrderComplex.Ordered
import Canon.Published2.OrderedSimplex.Chains

/-!
# Dual blocks as chains

The simplices of the barycentric subdivision of a complex `K` are the flags `t₀ ⊂ ⋯ ⊂ tⱼ` of faces
of `K`, and the block dual to `s` is made up of those with `t₀ = s`.  If `K` is an oriented
manifold, these flags have signs with which the block becomes a chain.

## Main definitions

* `Published2.DualBlock.chain γ s j`: the block dual to `s` as a `j`-chain.
* `Published2.DualBlock.boundaryChains K R s j`: the `j`-chains of the boundary of this block.
-/

universe u v

namespace Published2.DualBlock

open AbstractSimplicialComplex OrderComplex

variable {V : Type u} [LinearOrder V] {K : AbstractSimplicialComplex V} {R : Type v} [Ring R]

/-- The coefficient of the flag `t₀ ⊂ ⋯ ⊂ tⱼ` in the block dual to `s`. -/
private noncomputable def coefficient {n : ℕ} (γ : K.Simplex n →₀ R) (s : K.faces) {j : ℕ}
    (t : (orderedComplex K.faces).OrderedSimplex j) : R :=
  if t.1 0 = s then (∏ i : Fin j, incidence (t.1 i.castSucc).1 (t.1 i.succ).1) •
    γ.mapDomain Simplex.vertices (t.1 (Fin.last j)).1 else 0

private theorem finite_support {n : ℕ} (γ : K.Simplex n →₀ R) (s : K.faces) (j : ℕ) :
    (Function.support (coefficient γ s (j := j))).Finite := by
  let U : Finset V := γ.support.biUnion Simplex.vertices
  refine Set.Finite.of_finite_image (f := fun t i => (t.1 i).1)
    ((Set.Finite.pi fun _ : Fin (j + 1) => U.powerset.finite_toSet).subset ?_)
    fun t _ t' _ h => Subtype.ext (funext fun i => Subtype.ext (congrFun h i))
  rintro _ ⟨t, ht, rfl⟩ i -
  rw [Function.mem_support, coefficient, ite_ne_right_iff] at ht
  have h1 := Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 (right_ne_zero_of_smul ht.2))
  obtain ⟨τ, hτ, h2⟩ := Finset.mem_image.1 h1
  have h3 : (t.1 i).1 ⊆ (t.1 (Fin.last j)).1 :=
    (Fin.le_last i).eq_or_lt.elim (fun h => h ▸ subset_rfl) fun h => (t.2.1 _ _ h).le
  exact Finset.mem_powerset.2 ((h3.trans h2.ge).trans (Finset.subset_biUnion_of_mem _ hτ))

/-- The **block dual to the simplex `s`** of an oriented `n`-manifold, as a `j`-chain of the
barycentric subdivision.  The manifold is a complex `K` with ordered vertices, and `γ` is its
fundamental cycle.  The dual block is the sum of the flags `s = t₀ ⊂ t₁ ⊂ ⋯ ⊂ tⱼ` of faces with the
coefficients `[t₁ : t₀] ⋯ [tⱼ : tⱼ₋₁] γ(tⱼ)`, where the incidence number `[t : s]` is the
coefficient of `s` in the boundary of `t`.

It has the dimension `j = n - dim s`: the chain is zero for all other `j`.  The same formula is used
for any complex `K` and any `n`-chain `γ`.

See more: standard textbooks
Convention: a flag is ordered from the smallest face to the largest. With these signs, the boundary of the block dual to `s` is the sum of the blocks dual to the simplices `t` with the coefficients `[t : s]`. -/
noncomputable def chain {n : ℕ} (γ : K.Simplex n →₀ R) (s : K.faces) (j : ℕ) :
    (OrderedSimplex.chainComplex (orderedComplex K.faces) R).X j :=
  Finsupp.ofSupportFinite (coefficient γ s) (finite_support γ s j)

variable (K R) in
/-- The `j`-chains of the **boundary of the block dual to `s`**: the chains of the barycentric
subdivision that are made up of flags `t₀ ⊂ ⋯ ⊂ tⱼ` of faces that contain `s` and are different
from `s`.

See more: standard textbooks -/
def boundaryChains (s : K.faces) (j : ℕ) :
    Submodule R ((OrderedSimplex.chainComplex (orderedComplex K.faces) R).X j) :=
  Finsupp.supported R R {t | ∀ i, s < t.1 i}

end Published2.DualBlock
