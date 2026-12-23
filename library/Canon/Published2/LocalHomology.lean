/-
The isomorphisms of local homology that excision, homeomorphisms and charts give.
-/
import Canon.Lemmas.Links2.LocalHomology.Excision
import Canon.Lemmas.SingularHomology.PairTools
import Canon.Published2.LocalHomology.PairMap
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Isomorphisms of local homology

The local homology of a space `M` along a subset `K` is the relative singular homology
`H_n(M, M ∖ K; R)`.  By excision it depends only on a neighbourhood of `K`, so a chart carries it
to the local homology of the model space.

## Main definitions

* `Published2.LocalHomology.absoluteIso R M n`: the isomorphism `H_n(M; R) ≅ H_n(M, ∅; R)`.
* `Published2.LocalHomology.excisionIso R h n`: the excision isomorphism
  `H_n(U, U ∖ K; R) ≅ H_n(M, M ∖ K; R)`.
* `Published2.LocalHomology.homeomorphIso R e h n`: the isomorphism
  `H_n(M, M ∖ K; R) ≅ H_n(N, N ∖ L; R)` of a homeomorphism that carries `K` onto `L`.
* `Published2.LocalHomology.chartIso R e h hA hB n`: the isomorphism
  `H_n(M, M ∖ A; R) ≅ H_n(F, F ∖ B; R)` of a chart that carries `A` onto `B`.
-/

universe u

open CategoryTheory Limits TopCat

noncomputable section

namespace Published2.LocalHomology

variable (R : Type u) [CommRing R]

/-- The projection of the singular chains of `M` onto their quotient by the chains of the empty
subspace induces isomorphisms of homology. -/
theorem isIso_homologyMap_π_empty (M : TopCat.{u}) (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      (cokernel.π ((singularChainFunctor R).map (pair M ∅).hom)) n) :=
  have : IsEmpty (pair M ∅).left := inferInstanceAs (IsEmpty (∅ : Set M))
  HomologicalComplex.isIso_homologyMap_cokernel_π_of_isZero_X _
    (AlgebraicTopology.isZero_singularChainComplexFunctor_X_of_isEmpty (ModuleCat.of R R)
      (pair M ∅).left) n

/-- The isomorphism `H_n(M; R) ≅ H_n(M, ∅; R)` between the **absolute homology** of a space and its
homology relative to the empty subspace, induced by the projection of the singular chains of `M`
onto their quotient by the chains of the empty subspace.

See more: standard textbooks -/
def absoluteIso (M : TopCat.{u}) (n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj
      M ≅ (relativeSingularHomologyFunctor R n).obj (pair M ∅) :=
  @asIso _ _ _ _ _ (isIso_homologyMap_π_empty R M n) ≪≫
    (relativeSingularHomologyIso R (pair M ∅).hom n).symm

/-- The inclusion of pairs `(U, U ∖ K) → (M, M ∖ K)` induces isomorphisms of relative homology when
the closure of `K` lies in the interior of `U`. -/
theorem isIso_map_pairMap_val {M : TopCat.{u}} {K U : Set M} (h : closure K ⊆ interior U) (n : ℤ) :
    IsIso ((relativeSingularHomologyFunctor R n).map
      (pairMap (A := (Subtype.val ⁻¹' K : Set U)ᶜ) (B := Kᶜ)
        (ofHom ⟨Subtype.val, continuous_subtype_val⟩ : of U ⟶ M) fun _ hx => hx)) := by
  let i := pairMap (A := (Subtype.val ⁻¹' K : Set U)ᶜ) (B := Kᶜ)
    (ofHom ⟨Subtype.val, continuous_subtype_val⟩ : of U ⟶ M) fun _ hx => hx
  refine isIso_map_of_interior_union R (pair (of U) (Subtype.val ⁻¹' K)ᶜ).hom (pair M Kᶜ).hom
    i.left i.right rfl .subtypeVal .subtypeVal .subtypeVal ?_ ?_ n
  · rintro x y hxy
    exact ⟨⟨x, fun hx => y.2 (by rw [← show x.1 = y.1 from hxy]; exact hx)⟩, rfl, Subtype.ext hxy⟩
  · have hcov : interior U ∪ interior Kᶜ = Set.univ := by
      rw [interior_compl, Set.eq_univ_iff_forall]
      exact fun x => (em (x ∈ closure K)).imp (fun hx => h hx) id
    exact (congrArg₂ (fun S T : Set M => interior S ∪ interior T) Subtype.range_coe
      Subtype.range_coe).trans hcov

/-- The **excision isomorphism** of local homology.  Let `K` and `U` be subsets of a space `M` such
that the closure of `K` lies in the interior of `U`; so `U` may be any open set that contains the
closure of `K`.  The inclusion of pairs `(U, U ∖ K) → (M, M ∖ K)` induces an isomorphism
`H_n(U, U ∖ K; R) ≅ H_n(M, M ∖ K; R)`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.32.
See more: Friedl, Algebraic Topology I–VI (lecture notes), Theorem 43.20(1) -/
def excisionIso {M : TopCat.{u}} {K U : Set M} (h : closure K ⊆ interior U) (n : ℤ) :
    (relativeSingularHomologyFunctor R n).obj (pair (of U) (Subtype.val ⁻¹' K)ᶜ) ≅
      (relativeSingularHomologyFunctor R n).obj (pair M Kᶜ) :=
  @asIso _ _ _ _ _ (isIso_map_pairMap_val R h n)

/-- The **isomorphism of local homology induced by a homeomorphism** `e : M → N` that carries the
subset `K` onto the subset `L`: the isomorphism `H_n(M, M ∖ K; R) ≅ H_n(N, N ∖ L; R)` that `e`
induces as a map of pairs.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.31.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §43.5, Lemma 43.13 -/
def homeomorphIso {M N : TopCat.{u}} {K : Set M} {L : Set N} (e : M ≃ₜ N) (h : e '' K = L)
    (n : ℤ) :
    (relativeSingularHomologyFunctor R n).obj (pair M Kᶜ) ≅
      (relativeSingularHomologyFunctor R n).obj (pair N Lᶜ) :=
  (relativeSingularHomologyFunctor R n).mapIso
    { hom := pairMap (isoOfHomeo e).hom fun x hx hex => hx (by
        obtain ⟨y, hy, hxy⟩ := h.symm.subset hex
        rwa [← e.injective hxy])
      inv := pairMap (isoOfHomeo e).inv fun x hx hex => hx (by
        rw [← h]
        exact ⟨_, hex, e.apply_symm_apply x⟩)
      hom_inv_id := Arrow.hom_ext _ _ (by ext x; exact Subtype.ext (e.symm_apply_apply x.1))
        (by ext x; exact e.symm_apply_apply x)
      inv_hom_id := Arrow.hom_ext _ _ (by ext x; exact Subtype.ext (e.apply_symm_apply x.1))
        (by ext x; exact e.apply_symm_apply x) }

/-- The **isomorphism of local homology along a chart**.  Let `e` be a homeomorphism from an open
subset of `M` onto an open subset of `F` that carries the subset `A` onto the subset `B`, where
the closure of `A` lies in the source of `e` and the closure of `B` in its target.  The composite
`H_n(M, M ∖ A; R) ≅ H_n(U, U ∖ A; R) ≅ H_n(V, V ∖ B; R) ≅ H_n(F, F ∖ B; R)`, with `U` the source
and `V` the target of `e`, of an excision, the isomorphism induced by `e` and another excision.
For a point `x` of the source it is the isomorphism `H_n(M, M ∖ x; R) ≅ H_n(F, F ∖ e(x); R)`.

See more: standard textbooks -/
def chartIso {M F : TopCat.{u}} {A : Set M} {B : Set F} (e : OpenPartialHomeomorph M F)
    (h : e '' A = B) (hA : closure A ⊆ e.source) (hB : closure B ⊆ e.target) (n : ℤ) :
    (relativeSingularHomologyFunctor R n).obj (pair M Aᶜ) ≅
      (relativeSingularHomologyFunctor R n).obj (pair F Bᶜ) :=
  (excisionIso R (e.open_source.interior_eq.symm ▸ hA) n).symm ≪≫
    homeomorphIso R (M := of e.source) (N := of e.target) e.toHomeomorphSourceTarget
      (by
        subst h
        ext ⟨y, hy⟩
        constructor
        · rintro ⟨x, hx, hxy⟩
          exact ⟨x, hx, congrArg Subtype.val hxy⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨⟨x, hA (subset_closure hx)⟩, hx, rfl⟩) n ≪≫
    excisionIso R (e.open_target.interior_eq.symm ▸ hB) n

end Published2.LocalHomology
