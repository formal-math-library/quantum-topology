import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Analysis.Complex.Circle
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.Topology.Algebra.ContinuousMonoidHom

universe u v

/-- The cocharacter lattice `cochar(H)` of a topological group `H`: the continuous group
homomorphisms from the circle `S¹` to `H`, a group under pointwise multiplication when `H` is
commutative. For a compact torus `H` it is a lattice and `H ≅ cochar(H) ⊗ S¹`.
See more: donagi-pantev-langlands-hitchin, §3, unnumbered (just before Claim 3.6).
Catalogue: rt-def-cocharacter-lattice. -/
abbrev CocharacterLattice (H : Type u) [Monoid H] [TopologicalSpace H] : Type u :=
  ContinuousMonoidHom Circle H

namespace Subgroup

variable {G : Type u} [Group G] (K : Subgroup G) (R : Type v) [CommRing R]

/-- The Hecke algebra `H(G, K)` with coefficients in `R`, as an `R`-module: the functions
`f : G → R` that are left and right `K`-invariant and vanish outside finitely many cosets `gK`.
For `K` compact open in a locally compact group these are exactly the compactly supported
(hence locally constant) `K`-bi-invariant functions; for `G` finite every bi-invariant function
qualifies. Its product is `Subgroup.heckeConv`.
See more: elias-williamson-soergel-calculus, §1.1, unnumbered.
See more: fgkv-geometric-whittaker, §5.1, unnumbered (p. 19).
See more: zhu-intro-affine-grassmannians, §5.6, unnumbered (p. 82).
See more: frenkel-lectures-langlands-cft, §5.1, formula (5.1), p. 57.
See more: frenkel-gaitsgory-local-geometric-langlands, §0.3, prose.
See more: frenkel-langlands-loop-groups, §10.2.1, unnumbered, formula (10.2-1).
See more: decataldo-migliorini-decomposition, §4.5, unnumbered (p. 70).
See more: frenkel-langlands-loop-groups, §10.4.1, unnumbered, p. 341.
See more: frenkel-lectures-langlands-cft, footnote 43, p. 57.
See more: bezrukavnikov-two-realizations-affine-hecke, §1.1, unnumbered.
Catalogue: rt-def-hecke-algebra-2, rt-def-hecke-algebra-4, rt-def-hecke-algebra-5,
rt-def-spherical-hecke-algebra, rt-def-affine-hecke-algebra-2, rt-def-affine-hecke-algebra-3. -/
def heckeAlgebra : Submodule R (G → R) where
  carrier := {f | (∀ k ∈ K, ∀ g, f (k * g) = f g) ∧ (∀ k ∈ K, ∀ g, f (g * k) = f g) ∧
    ((QuotientGroup.mk : G → G ⧸ K) '' Function.support f).Finite}
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl,
    by simp only [Function.support_zero, Set.image_empty, Set.finite_empty]⟩
  add_mem' hf hg :=
    ⟨fun k hk x => by simp only [Pi.add_apply, hf.1 k hk x, hg.1 k hk x],
      fun k hk x => by simp only [Pi.add_apply, hf.2.1 k hk x, hg.2.1 k hk x],
      (hf.2.2.union hg.2.2).subset
        ((Set.image_mono (Function.support_add _ _)).trans (Set.image_union _ _ _).subset)⟩
  smul_mem' c f hf :=
    ⟨fun k hk x => by simp only [Pi.smul_apply, hf.1 k hk x],
      fun k hk x => by simp only [Pi.smul_apply, hf.2.1 k hk x],
      hf.2.2.subset (Set.image_mono (Function.support_const_smul_subset c f))⟩

/-- Convolution `(f * g)(x) = ∫_G f(y) g(y⁻¹ x) dy` for the Haar measure with `vol(K) = 1`, written
as the sum `Σ_{yK ∈ G/K} f(y) g(y⁻¹ x)` over left cosets (each coset represented by
`Quotient.out`); the summand does not depend on the representative when `f` is right- and `g`
left-`K`-invariant, and the sum is finite on `Subgroup.heckeAlgebra`. The unit is `1_K`.
See more: fgkv-geometric-whittaker, §5.1, unnumbered (p. 19).
See more: zhu-intro-affine-grassmannians, §5.6, unnumbered (p. 82).
See more: frenkel-lectures-langlands-cft, §5.1, formula (5.1), p. 57.
See more: frenkel-gaitsgory-local-geometric-langlands, §0.3, prose.
See more: frenkel-langlands-loop-groups, §10.2.1, unnumbered, formula (10.2-1).
See more: decataldo-migliorini-decomposition, §4.5, unnumbered (p. 70).
Catalogue: rt-def-hecke-algebra-4, rt-def-hecke-algebra-5, rt-def-spherical-hecke-algebra. -/
noncomputable def heckeConv (f g : G → R) (x : G) : R :=
  ∑ᶠ y : G ⧸ K, f y.out * g (y.out⁻¹ * x)

/-- `c_ν`: for a one-parameter subgroup `ν : Fˣ → G` (a weight of the Langlands dual group,
viewed as a cocharacter of `G`) and a uniformiser `ϖ`, the characteristic function of the
double coset `K ν(ϖ) K ⊆ G`.
See more: fgkv-geometric-whittaker, §5.1, unnumbered (p. 19).
Catalogue: rt-def-c-characteristic-function-double-coset-k-k. -/
noncomputable def cocharacterIndicator {F : Type*} [Monoid F] (ν : Fˣ →* G) (ϖ : Fˣ) : G → R :=
  (DoubleCoset.doubleCoset (ν ϖ) (K : Set G) (K : Set G)).indicator 1

end Subgroup
