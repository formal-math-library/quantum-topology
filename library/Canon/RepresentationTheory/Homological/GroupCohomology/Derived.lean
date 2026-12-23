import Canon.RepresentationTheory.Homological.GModule
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.RepresentationTheory.Invariants

universe u

open CategoryTheory Limits

namespace groupCohomology

variable (k G : Type u) [CommRing k] [Group G]

/-- The `r`-th cohomology functor `M ↦ H^r(G,M)`: the `r`-th right derived functor of the
invariants functor `M ↦ M^G` (`Rep.invariantsFunctor k G`) on `G`-modules (`k`-linear
representations; the usual case is `k = ℤ`).
On `M` it is computed by choosing an injective resolution `0 → M → I^•` in `Rep k G` and taking
the `r`-th cohomology of `(I^•)^G`. The hypothesis that injective resolutions exist is Milne's
Proposition 1.5.
Original citation: Milne, Class Field Theory, Chapter II.
See more: Snowden, Math 776: Group cohomology; Sharifi, Group and Galois Cohomology, Remarks 1.3.6(b);
Sharifi, Abstract Algebra, Definition 12.9.8.
Catalogue: nt-def-group-cohomology-h-r-g-m. -/
noncomputable def derivedFunctor [HasInjectiveResolutions (Rep.{u} k G)] (r : ℕ) :
    Rep.{u} k G ⥤ ModuleCat.{u} k :=
  (Rep.invariantsFunctor k G).rightDerived r

variable {k G}

/-- The complex of homogeneous cochains `CQ^r(G,A) = Hom_G(P_r, A)`, where `P_r = k[G^{r+1}]` is
the standard (homogeneous bar) resolution with diagonal `G`-action; an element of degree `r` is a
`G`-equivariant map, i.e. a function `φ : G^{r+1} → A` with `φ(gg₀,…,gg_r) = g φ(g₀,…,g_r)`, and
the differential is `(dφ)(g₀,…,g_{r+1}) = Σᵢ (-1)ⁱ φ(g₀,…,ĝᵢ,…,g_{r+1})`.
Original citation: Milne, Class Field Theory, Chapter II.
See more: Snowden, Math 776: Group cohomology, §2, Corollary 2.3 and following; Sutherland, 18.785
Number theory I, Lecture 23 (Fall 2021), Proposition 23.13; Wiese, Computational Arithmetic of
Modular Forms, arXiv:1809.04645, Definition 3.13.
Catalogue: nt-def-homogeneous-cochain. -/
noncomputable abbrev homogeneousCochains (A : Rep.{u} k G) : CochainComplex (ModuleCat.{u} k) ℕ :=
  (Rep.standardComplex k G).linearYonedaObj k A

end groupCohomology

namespace Rep

variable {k G : Type u} [CommRing k] [Group G]

/-- The canonical embedding of a `G`-module `M` into the induced module `M^ = Ind^G(M₀)`, `M₀` the
underlying abelian group (`k`-module) of `M`: it sends `m` to the map `x ↦ x m`.
Original citation: Milne, Class Field Theory, Chapter II.
See more: Sharifi, Group and Galois Cohomology, §1.7, (1.7.1); Lemma 1.5.10; Sharifi, Algebraic Number
Theory.
Catalogue: nt-con-canonical-acyclic-cover-of-a-g-module. -/
noncomputable def toCoindBot (M : Rep.{u} k G) : M ⟶ coindBot k G M.V :=
  ConcreteCategory.ofHom (C := Rep.{u} k G)
    { toLinearMap := (LinearMap.pi fun x => M.ρ x).codRestrict _ fun m g x => by
        obtain ⟨g, hg⟩ := g
        rw [Subgroup.mem_bot] at hg
        subst hg
        simp
      isIntertwining' := fun g => by
        ext m x
        change M.ρ x (M.ρ g m) = M.ρ (x * g) m
        rw [map_mul, Module.End.mul_apply] }

/-- The short exact sequence `0 → M → M^ → M‾ → 0` attached to any `G`-module: its first map is
`Rep.toCoindBot`, into the module `M^ = Ind^G(M₀)` induced from the underlying `k`-module, and its
last term is the cokernel of that map.
Original citation: Milne, Class Field Theory, Chapter II.
See more: Sharifi, Group and Galois Cohomology, §1.7, (1.7.1); Lemma 1.5.10; Sharifi, Algebraic Number
Theory.
Catalogue: nt-con-canonical-acyclic-cover-of-a-g-module. -/
noncomputable def coindBotShortComplex (M : Rep.{u} k G) : ShortComplex (Rep.{u} k G) :=
  ShortComplex.mk (toCoindBot M) (cokernel.π (toCoindBot M)) (cokernel.condition _)

end Rep

namespace GroupExtension

variable {N E G : Type*} [CommGroup N] [Group E] [Group G]

/-- The action of `G` on `N` attached to an extension `1 → N → E → G → 1` with `N` commutative:
`S.inducedConjAct σ` is the automorphism `n ↦ σn` of `N`, where `σn = e n e⁻¹` is computed in `E`
for a preimage `e` of `σ` under `S.rightHom`, the group `N` being seen inside `E` through `S.inl`.

See more: Sharifi, Group and Galois Cohomology, Definition 1.2.7
Original citation: Milne (2020), Class Field Theory, p.74.
See more: Sharifi, Group and Galois Cohomology, Definition 1.2.7
Convention: the preimage `e` of `σ` is the value at `σ` of Mathlib's section `GroupExtension.surjInvRightHom`, which picks one preimage for each element of `G`; no other preimage gives another automorphism. -/
noncomputable def inducedConjAct (S : GroupExtension N E G) (g : G) : MulAut N :=
  S.conjAct (S.surjInvRightHom g)

/-- The 2-cocycle of a section `s : G → E` of an extension `1 → N → E → G → 1` with `N` abelian:
the function `φ : G × G → N` with `s(σ) s(τ) = φ(σ,τ) · s(στ)`, i.e.
`φ(σ,τ) = s(σ) s(τ) s(στ)⁻¹`, read in `N`.
The lemma `GroupExtension.Section.inl_cocycle_mul` states the defining identity
`S.inl (σ.cocycle (g, h)) * σ (g * h) = σ g * σ h`. The lemma
`GroupExtension.Section.isMulCocycle₂_cocycle` states the 2-cocycle identity
`(g • φ(h,k)) * φ(g,hk) = φ(g,h) * φ(gh,k)` for an action `[SMul G N]` under the hypothesis
`hsmul : ∀ g n, g • n = S.inducedConjAct g n`.
Original citation: Milne, Class Field Theory, Chapter II.
See more: McGovern, Math 505, Lecture 2-10: H^2 and group extensions, slide 4; Schmidt, Generic pro-p
Hecke algebras, arXiv:1801.00353; Löh, Group Cohomology & Bounded Cohomology.
Catalogue: nt-def-group-extension. -/
noncomputable def Section.cocycle {S : GroupExtension N E G} (σ : S.Section) (p : G × G) : N :=
  (MonoidHom.ofInjective S.inl_injective).symm
    ⟨σ p.1 * σ p.2 * (σ (p.1 * p.2))⁻¹, σ.mul_mul_mul_inv_mem_range_inl p.1 p.2⟩

end GroupExtension
