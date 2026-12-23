/-
The monomial part of the mutation intertwiners of quantum cluster varieties.
-/
import Canon.Lemmas.Cluster.QuantumIntertwiner.Inverse

/-!
# The monomial part of a quantum cluster mutation

The intertwiner `K = K♯ ∘ K'` of a mutation of feeds acts between the Hilbert spaces `L²(A⁺)` of the
two feeds, the spaces of square-integrable functions of the logarithms `a_i` of the positive
coordinates. Its factor `K'` comes from the monomial part of the mutation of the `A`-tori, which is
linear in these logarithms.

* `Published.Cluster.monomialOperator` is the unitary operator `K'`.
-/

noncomputable section

open Cluster

namespace Published.Cluster

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- The pull-back along the monomial part of a mutation preserves the norm. -/
theorem norm_mutationPullback_apply (f : RationalFeed I) (k : I) (μ : I ≃ J)
    (h : Schrodinger.L2 J) : ‖f.mutationPullback k μ h‖ = ‖h‖ := by
  simp [RationalFeed.mutationPullback, norm_relabelling_apply]

/-- The pull-back along the monomial part of a mutation is onto. -/
theorem surjective_mutationPullback (f : RationalFeed I) (k : I) (μ : I ≃ J) :
    Function.Surjective (f.mutationPullback k μ) := fun h => by
  obtain ⟨g, hg⟩ := (bijective_relabelling μ).2 (f.mutationPullback k (Equiv.refl I) h)
  refine ⟨g, ?_⟩
  have := DFunLike.congr_fun (f.mutationPullback_comp_self k) h
  simpa [RationalFeed.mutationPullback, relabelling_refl, hg] using this

/-- The *monomial operator* `K'` of the mutation of a feed `(I, ε, d)` in the direction `k`, with
the bijection `μ` of the index sets: the unitary operator from the space `L²(A⁺)` of the mutated
feed to that of the feed which takes a function `h` to `a ↦ h(a')`, where `a'_(μ i) = a_i` for
`i ≠ k` and `a'_(μ k) = ∑ [-ε_kj]₊ a_j - a_k`.

See more: fock-goncharov-quantum-dilogarithm p.34
Convention: this is `K'` in the realisation (78) of the Heisenberg algebras, where it carries each generator of the mutated feed to its monomial image. In the realisation (68) the operator with this property is `K'` conjugated by the quadratic phases of the two feeds that carry (78) to (68). -/
def monomialOperator (f : RationalFeed I) (k : I) (μ : I ≃ J) :
    Schrodinger.L2 J ≃ₗᵢ[ℂ] Schrodinger.L2 I :=
  .ofSurjective ⟨(f.mutationPullback k μ).toLinearMap, norm_mutationPullback_apply _ k μ⟩
    (surjective_mutationPullback _ k μ)

end Published.Cluster
