import Canon.Published2.LocalCoefficients.Cochains
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Relative cohomology with local coefficients

Let `L` be a system of local coefficients on a space `X` and `A` a subspace of `X`.  The relative
cochains of the pair `(X, A)` are the singular cochains with coefficients in `L` that vanish on the
simplices of `A`.  They form a subcomplex of the cochains of `X`, whose cohomology is the relative
cohomology `H^n(X, A; L)`.

## Main definitions

* `Published2.LocalCoefficients.relativeCochains L A n`: the module of the relative `n`-cochains.
* `Published2.LocalCoefficients.relativeCochainComplex L A`: their complex `S^*(X, A; L)`.
* `Published2.LocalCoefficients.relativeCohomology L A n`: the module `H^n(X, A; L)`.
-/

universe u v w

open CategoryTheory

noncomputable section

namespace Published2.LocalCoefficients

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] (L : LocalSystem.{u, v, w} R X)

/-- The module `S^n(X, A; L)` of the **relative cochains** of a subspace `A` of a space `X`, with
coefficients in the system `L` on `X`: the singular cochains that vanish on every simplex whose
image lies in `A`.

See more: fnop-foundations-four-manifolds p.131
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.117.
See more: Anschütz, Lecture notes on étale cohomology, Definition 2.14; Friedl, Nagel, Orson, Powell, A
survey of the foundations of four-manifold theory in the topological category, arXiv:1910.07372,
Definition A.2
Convention: the coefficients are a local system, as in the second source, instead of a module over the group ring of the fundamental group. -/
def relativeCochains (A : Set X) (n : ℕ) : Submodule R (Cochain L n) where
  carrier := {c | ∀ σ : C(stdSimplex ℝ (Fin (n + 1)), X), Set.range σ ⊆ A → c σ = 0}
  add_mem' hc hd σ h := by rw [Pi.add_apply, hc σ h, hd σ h, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' r c hc σ h := by rw [Pi.smul_apply, hc σ h, smul_zero]

variable {L} in
/-- The coboundary of a relative cochain is a relative cochain. -/
theorem coboundary_mem_relativeCochains {A : Set X} {n : ℕ} {c : Cochain L n}
    (hc : c ∈ relativeCochains L A n) : coboundary L n c ∈ relativeCochains L A (n + 1) := by
  rw [coboundary, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun i _ => zsmul_mem ?_ _
  intro σ h
  rw [coalong_apply, hc _ ((Set.range_comp_subset_range _ σ).trans h), map_zero]

/-- The **relative singular cochain complex** `S^*(X, A; L)` of a subspace `A` of a space `X` with a
system `L` of local coefficients: the relative cochains, with the coboundary.

See more: fnop-foundations-four-manifolds p.131
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.117.
See more: Anschütz, Lecture notes on étale cohomology, Definition 2.14; Friedl, Nagel, Orson, Powell, A
survey of the foundations of four-manifold theory in the topological category, arXiv:1910.07372,
Definition A.2
Convention: the coefficients are a local system, as in the second source; the coboundary is the one of the first, without the sign `(-1)ⁿ` in front. -/
def relativeCochainComplex (A : Set X) : CochainComplex (ModuleCat.{max u w} R) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of R (relativeCochains L A n))
    (fun n => ModuleCat.ofHom ((coboundary L n).restrict fun _ => coboundary_mem_relativeCochains))
    fun n => ModuleCat.hom_ext <| LinearMap.ext fun c =>
      Subtype.ext (LinearMap.congr_fun (coboundary_comp_coboundary L n) c.1)

/-- The **relative cohomology with local coefficients** `H^n(X, A; L)` of a subspace `A` of a space
`X` with a system `L` of local coefficients: the cohomology in degree `n` of the complex of the
relative cochains.

See more: fnop-foundations-four-manifolds p.131
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.117.
See more: Anschütz, Lecture notes on étale cohomology, Definition 2.14; Friedl, Nagel, Orson, Powell, A
survey of the foundations of four-manifold theory in the topological category, arXiv:1910.07372,
Definition A.2
Convention: the coefficients are a local system, as in the second source, instead of a module over the group ring of the fundamental group. -/
def relativeCohomology (A : Set X) (n : ℕ) : ModuleCat.{max u w} R :=
  (relativeCochainComplex L A).homology n

end Published2.LocalCoefficients
