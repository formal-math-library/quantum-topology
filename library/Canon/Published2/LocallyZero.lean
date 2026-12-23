/-
Locally zero singular cochains.
-/
import Canon.Lemmas.RelativeCohomology.Basic

/-!
# Locally zero singular cochains

A singular cochain of a space `Y` is a section over `Y` of the presheaf `V ↦ S^n(V; A)`.  This
presheaf is not separated: a cochain can restrict to zero on every member of an open cover without
being zero.  Such cochains are called locally zero.  They are the cochains that are lost when the
presheaf is turned into a sheaf.

## Main definitions

* `Published2.LocallyZero.locallyZeroCochains R A f K n`: the singular `n`-cochains of `Y` which
  are locally zero near the subset `K` of `X`, along `f : Y → X`.
-/

universe u u' v w

open AlgebraicTopology Topology

namespace Published2.LocallyZero

/-- The **locally zero** singular `n`-cochains of a space `Y`, taken near a subset `K` of a space
`X` and along a map `f : Y → X`, with coefficients in a module `A` over `R`: every point of `K` has
a neighbourhood `U` in `X` such that the cochain restricts to zero on the subspace `f⁻¹(U)` of `Y`,
that is, it vanishes on every singular simplex `σ` of `Y` for which `f ∘ σ` has its image in `U`.

For `K = X = Y` and the identity map these are the locally zero cochains `S₀ⁿ(X; A)` of `X`.

Original citation: Bredon, Sheaf Theory.
See more: standard notion (Barnes, On Sikora's spectral sequences, arXiv:math/0607246)
Convention: wider than the usual definition, which has the identity map of `X` and `K = X`; no continuity of `f` is used. -/
noncomputable def locallyZeroCochains (R : Type w) [CommRing R] {Y : Type u} [TopologicalSpace Y]
    {X : Type u'} [TopologicalSpace X] (A : Type v) [AddCommGroup A] [Module R A] (f : Y → X)
    (K : Set X) (n : ℕ) : Submodule R (singularCochain Y A n) where
  carrier := {φ | ∀ x ∈ K, ∃ U ∈ 𝓝 x, φ ∈ relativeCochains R Y A (f ⁻¹' U) n}
  zero_mem' _ _ := ⟨Set.univ, Filter.univ_mem, zero_mem _⟩
  add_mem' {φ ψ} hφ hψ x hx := by
    obtain ⟨U, hU, hφU⟩ := hφ x hx
    obtain ⟨V, hV, hψV⟩ := hψ x hx
    exact ⟨U ∩ V, Filter.inter_mem hU hV, add_mem
      (relativeCochains_le_of_subset (Set.preimage_mono Set.inter_subset_left) n hφU)
      (relativeCochains_le_of_subset (Set.preimage_mono Set.inter_subset_right) n hψV)⟩
  smul_mem' r φ hφ x hx := by
    obtain ⟨U, hU, hφU⟩ := hφ x hx
    exact ⟨U, hU, Submodule.smul_mem _ r hφU⟩

end Published2.LocallyZero
