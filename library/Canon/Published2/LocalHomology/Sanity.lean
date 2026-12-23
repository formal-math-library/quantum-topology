/-
Tests for the isomorphisms of local homology.
-/
import Canon.AlgebraicTopology.Manifold.Orientation
import Canon.Lemmas.Links2.LocalHomology.Iso
import Canon.Lemmas.Links2.LocalHomology.Naturality
import Canon.Lemmas.SingularHomology.EuclideanDegree
import Canon.Lemmas.SingularHomology.LocalChart
import Canon.Lemmas.SingularHomology.NormalizedEuclidean
import Canon.Lemmas.SingularHomology.RelativeEmpty
import Canon.Published2.LocalHomology

/-!
# Tests for the isomorphisms of local homology

* The isomorphism `H_n(M) ≅ H_n(M, ∅)` is natural, and with the map to `H_n(M, A)` it gives the map
  of the long exact sequence.
* A homeomorphism acts functorially.  On the local homology of `ℝⁿ` at the origin an invertible
  linear map of positive determinant acts as the identity, and a change of sign of one coordinate
  as `-1`.
* Excision to the whole space is the isomorphism of a homeomorphism, excision commutes with
  restriction, and it agrees with the map of pairs of Poincaré duality.  Without its hypothesis the
  two groups can differ.
* The isomorphism along a chart is induced by the chart on its source.  It is functorial and
  commutes with restriction, and it gives the local homology of a manifold at a point.
-/

namespace Published2.LocalHomology.IsoSanity

universe u

open CategoryTheory Limits TopCat

variable (R : Type u) [CommRing R]

/-! ### The absolute homology -/

/-- Property.  Followed by the map `H_n(M, ∅) → H_n(M, A)`, the isomorphism is the map
`H_n(M) → H_n(M, A)` that the projection of the singular chains of `M` onto those of the pair
induces. -/
theorem absoluteIso_hom_comp_map (M : TopCat.{u}) (A : Set M) (n : ℕ) :
    (absoluteIso R M n).hom ≫
        (relativeSingularHomologyFunctor R n).map (pairRestrict M (Set.empty_subset A)) ≫
          (relativeSingularHomologyIso R (pair M A).hom n).hom =
      HomologicalComplex.homologyMap
        (cokernel.π ((singularChainFunctor R).map (pair M A).hom)) n := by
  have e1 := map_comp_relativeSingularHomologyIso_hom R (pair M ∅).hom (pair M A).hom
    (pairRestrict M (Set.empty_subset A)).left (pairRestrict M (Set.empty_subset A)).right rfl n
  have e2 := absoluteIso_hom_comp_relativeSingularHomologyIso_hom R M n
  refine (congrArg ((absoluteIso R M n).hom ≫ ·) e1).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) e2).trans ((HomologicalComplex.homologyMap_comp _ _ n).symm.trans ?_)))
  congr 1
  exact (cokernel.π_desc _ _ _).trans
    ((congrArg (· ≫ _) ((singularChainFunctor R).map_id M)).trans (Category.id_comp _))

/-- Property.  The isomorphism is natural: a continuous map `f : M → N` induces the same map of
absolute homology and of homology relative to the empty subspaces. -/
theorem absoluteIso_hom_naturality {M N : TopCat.{u}} (f : M ⟶ N) (n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map f ≫
        (absoluteIso R N n).hom =
      (absoluteIso R M n).hom ≫
        (relativeSingularHomologyFunctor R n).map
          (pairMap (A := ∅) (B := ∅) f (Set.mapsTo_empty f ∅)) := by
  have e1 := map_comp_relativeSingularHomologyIso_hom R (pair M ∅).hom (pair N ∅).hom
    (pairMap (A := ∅) (B := ∅) f (Set.mapsTo_empty f ∅)).left f rfl n
  have e2 := absoluteIso_hom_comp_relativeSingularHomologyIso_hom R M n
  have e3 := absoluteIso_hom_comp_relativeSingularHomologyIso_hom R N n
  refine (cancel_mono (relativeSingularHomologyIso R (pair N ∅).hom n).hom).1
    ((Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm))
  refine (congrArg (_ ≫ ·) e3).trans (Eq.trans ?_ (congrArg ((absoluteIso R M n).hom ≫ ·) e1).symm)
  refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e2)).symm
  refine (HomologicalComplex.homologyMap_comp _ _ n).symm.trans
    (Eq.trans ?_ (HomologicalComplex.homologyMap_comp _ _ n))
  congr 1
  exact (cokernel.π_desc _ _ _).symm

/-! ### Homeomorphisms -/

section Homeomorphism

variable {M N P : TopCat.{u}} {K K' : Set M} {L L' : Set N} {Q : Set P}

/-- Property.  The identity of a space induces the identity. -/
theorem homeomorphIso_refl (h : Homeomorph.refl M '' K = K) (n : ℤ) :
    homeomorphIso R (Homeomorph.refl M) h n = Iso.refl _ :=
  Iso.ext ((homeomorphIso_hom R _ h n).trans ((relativeSingularHomologyFunctor R n).map_id _))

/-- Property.  A composite of homeomorphisms induces the composite isomorphism. -/
theorem homeomorphIso_trans (e : M ≃ₜ N) (f : N ≃ₜ P) (he : e '' K = L) (hf : f '' L = Q)
    (h : e.trans f '' K = Q) (n : ℤ) :
    homeomorphIso R (e.trans f) h n = homeomorphIso R e he n ≪≫ homeomorphIso R f hf n := by
  refine Iso.ext ?_
  rw [Iso.trans_hom, homeomorphIso_hom, homeomorphIso_hom, homeomorphIso_hom, ← Functor.map_comp]
  rfl

/-- Property.  The inverse of a homeomorphism induces the inverse isomorphism. -/
theorem homeomorphIso_symm (e : M ≃ₜ N) (h : e '' K = L) (h' : e.symm '' L = K) (n : ℤ) :
    homeomorphIso R e.symm h' n = (homeomorphIso R e h n).symm := by
  refine Iso.ext ?_
  rw [Iso.symm_hom, homeomorphIso_hom, homeomorphIso_inv R e h h']
  rfl

/-- Property.  The isomorphisms of a homeomorphism along two subsets commute with the restriction to
the smaller subset. -/
theorem homeomorphIso_hom_comp_localHomologyRestrict (e : M ≃ₜ N) (h : e '' K = L)
    (h' : e '' K' = L') (hK : K' ⊆ K) (hL : L' ⊆ L) (n : ℤ) :
    (homeomorphIso R e h n).hom ≫ localHomologyRestrict R N hL n =
      localHomologyRestrict R M hK n ≫ (homeomorphIso R e h' n).hom := by
  rw [localHomologyRestrict, localHomologyRestrict, homeomorphIso_hom, homeomorphIso_hom]
  rw [← Functor.map_comp, ← Functor.map_comp]
  rfl

end Homeomorphism

section Linear

variable (R : Type) [CommRing R] {n : ℕ}

/-- Value.  An invertible linear map of `ℝⁿ` of positive determinant induces the identity of the
local homology at the origin. -/
theorem homeomorphIso_eq_refl_of_det_pos (A : Matrix (Fin n) (Fin n) ℝ) (hA : 0 < A.det)
    (e : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)) (he : ∀ x, e x = A.mulVec x) (h : e '' {0} = {0}) (k : ℕ) :
    homeomorphIso R (M := of (Fin n → ℝ)) (N := of (Fin n → ℝ)) e h k = Iso.refl _ := by
  have e1 := map_pairMap_comp_relativeSingularHomologyPairIso_hom R
    (isoOfHomeo (X := of (Fin n → ℝ)) (Y := of (Fin n → ℝ)) e).hom
    (mapsTo_compl_of_image_eq e.toEquiv h) k
  have e2 := AlgebraicTopology.relativeHomology.map_mulVec_of_det_pos R hA
    (g := ⟨e, e.continuous⟩) he (mapsTo_compl_of_image_eq e.toEquiv h) k
  exact Iso.ext ((cancel_mono (relativeSingularHomologyPairIso R (of (Fin n → ℝ)) {0}ᶜ k).hom).1
    (e1.trans ((congrArg (_ ≫ ·) e2).trans ((Category.comp_id _).trans (Category.id_comp _).symm))))

/-- Value.  The change of sign of the first coordinate of `ℝⁿ` induces `-1` on the local homology at
the origin, so the isomorphism depends on the homeomorphism and not only on the subsets. -/
theorem homeomorphIso_hom_eq_neg (e : (Fin (n + 1) → ℝ) ≃ₜ (Fin (n + 1) → ℝ))
    (he : ∀ x, e x = Function.update x 0 (-x 0)) (h : e '' {0} = {0}) :
    (homeomorphIso R (M := of (Fin (n + 1) → ℝ)) (N := of (Fin (n + 1) → ℝ)) e h
      ((n + 1 : ℕ) : ℤ)).hom = -𝟙 _ := by
  have e1 := map_pairMap_comp_relativeSingularHomologyPairIso_hom R
    (isoOfHomeo (X := of (Fin (n + 1) → ℝ)) (Y := of (Fin (n + 1) → ℝ)) e).hom
    (mapsTo_compl_of_image_eq e.toEquiv h) (n + 1)
  have e2 := AlgebraicTopology.relativeHomology.map_neg_zero_coord R n
    (g := ⟨e, e.continuous⟩) he (mapsTo_compl_of_image_eq e.toEquiv h)
  refine (cancel_mono (relativeSingularHomologyPairIso R (of (Fin (n + 1) → ℝ)) {0}ᶜ (n + 1)).hom).1
    (e1.trans ((congrArg (_ ≫ ·) e2).trans ?_))
  rw [Preadditive.comp_neg, Preadditive.neg_comp, Category.comp_id, Category.id_comp]

end Linear

/-! ### Excision -/

section Excision

variable {M : TopCat.{u}} {K K' U : Set M}

/-- Property.  Excision to the whole space is the isomorphism of the homeomorphism between the
subset `univ` of `M` and the space `M`. -/
theorem excisionIso_univ (h : closure K ⊆ interior Set.univ)
    (h' : Homeomorph.Set.univ M '' (Subtype.val ⁻¹' K) = K) (n : ℤ) :
    excisionIso R h n =
      homeomorphIso R (M := of (Set.univ : Set M)) (Homeomorph.Set.univ M) h' n := by
  refine Iso.ext ?_
  rw [excisionIso_hom, homeomorphIso_hom]
  rfl

/-- Property.  Excision commutes with the restriction to a smaller subset. -/
theorem excisionIso_hom_comp_localHomologyRestrict (h : closure K ⊆ interior U)
    (h' : closure K' ⊆ interior U) (hK : K' ⊆ K) (n : ℤ) :
    (excisionIso R h n).hom ≫ localHomologyRestrict R M hK n =
      localHomologyRestrict R (of U) (Set.preimage_mono hK) n ≫ (excisionIso R h' n).hom := by
  rw [localHomologyRestrict, localHomologyRestrict, excisionIso_hom, excisionIso_hom,
    ← Functor.map_comp, ← Functor.map_comp]
  rfl

/-- Link.  For a compact subset `K` of an open subset `U`, the excision isomorphism is the map that
the inclusion of pairs `(U, U ∖ K) → (M, M ∖ K)` of Poincaré duality induces. -/
theorem map_pairRestrict_comp_excisionIso_hom (U : TopologicalSpace.Opens M)
    (K : TopologicalSpace.Compacts (of U))
    (h : closure (K.map _ continuous_subtype_val : Set M) ⊆ interior (U : Set M)) (n : ℤ) :
    (relativeSingularHomologyFunctor R n).map (pairRestrict (of U) (A := (K : Set (of U))ᶜ)
        (B := (Subtype.val ⁻¹' (K.map _ continuous_subtype_val : Set M))ᶜ) fun x hx hx' => hx (by
          obtain ⟨y, hy, hyx⟩ := hx'
          rwa [← Subtype.ext hyx])) ≫ (excisionIso R h n).hom =
      (relativeSingularHomologyFunctor R n).map (excisionPairMap U K) := by
  rw [excisionIso_hom, ← Functor.map_comp]
  rfl

/-- Value.  In an open subset `U` of `ℝⁿ` the local homology at a point is the ring of coefficients
in degree `n`, as in `ℝⁿ`. -/
theorem nonempty_iso_local_homology_of_isOpen (R : Type) [CommRing R] {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ U) :
    Nonempty ((relativeSingularHomologyFunctor R n).obj
      (pair (of U) (Subtype.val ⁻¹' {x})ᶜ) ≅ ModuleCat.of R R) := by
  have h := nonempty_iso_relativeSingularHomology_of_mem_source R
    (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) (x := x) (Set.mem_univ x) rfl
  rw [finrank_euclideanSpace_fin] at h
  obtain ⟨e⟩ := h
  refine ⟨excisionIso R (M := of (EuclideanSpace ℝ (Fin n))) (K := {x}) ?_ n ≪≫ e⟩
  rw [hU.interior_eq, closure_singleton]
  exact Set.singleton_subset_iff.2 hx

/-- Non-example.  The hypothesis of excision is needed: the subset `{0}` of the real line is no
neighbourhood of `0`, and its homology at `0` in degree `1` is not that of the real line. -/
theorem isEmpty_iso_local_homology_singleton :
    IsEmpty ((relativeSingularHomologyFunctor ℤ 1).obj
        (pair (of ({0} : Set (Fin 1 → ℝ))) (Subtype.val ⁻¹' {0})ᶜ) ≅
      (relativeSingularHomologyFunctor ℤ 1).obj (pair (of (Fin 1 → ℝ)) {0}ᶜ)) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨f⟩ := nonempty_relativeSingularHomologyFunctor_obj_pair_pi_compl_zero_iso ℤ 1
  have : IsEmpty ((Subtype.val ⁻¹' {0} : Set ({0} : Set (Fin 1 → ℝ)))ᶜ : Set _) :=
    ⟨fun x => x.2 x.1.2⟩
  have h1 := (isZero_relativeSingularHomologyFunctor_obj_pair_of_subsingleton ℤ
    (X := of ({0} : Set (Fin 1 → ℝ))) (Subtype.val ⁻¹' {0})ᶜ one_ne_zero).of_iso (e ≪≫ f).symm
  exact not_subsingleton ℤ (ModuleCat.isZero_iff_subsingleton.1 h1)

end Excision

/-! ### Charts -/

section Chart

variable {M F : TopCat.{u}} {A A' : Set M} {B B' : Set F}

/-- Property.  The isomorphism along a chart, after excision to the source `U` of the chart, is the
map that the chart induces from `(U, U ∖ A)` to `(F, F ∖ B)`. -/
theorem excisionIso_hom_comp_chartIso_hom_eq (e : OpenPartialHomeomorph M F) (h : e '' A = B)
    (hA : closure A ⊆ e.source) (hB : closure B ⊆ e.target) (n : ℤ) (f : of e.source ⟶ F)
    (hf : ∀ x, f x = e x.1) (hm : Set.MapsTo f (Subtype.val ⁻¹' A)ᶜ Bᶜ) :
    (excisionIso R (e.open_source.interior_eq.symm ▸ hA) n).hom ≫ (chartIso R e h hA hB n).hom =
      (relativeSingularHomologyFunctor R n).map (pairMap f hm) := by
  obtain rfl : f = ofHom ⟨e.source.domRestrict e, e.continuousOn.domRestrict⟩ := by
    ext x
    exact hf x
  exact excisionIso_hom_comp_chartIso_hom R e h hA hB n

/-- Property.  A homeomorphism, as a chart defined everywhere, gives the isomorphism of the
homeomorphism. -/
theorem chartIso_toOpenPartialHomeomorph (e : M ≃ₜ F) (h : e '' A = B)
    (hA : closure A ⊆ e.toOpenPartialHomeomorph.source)
    (hB : closure B ⊆ e.toOpenPartialHomeomorph.target) (n : ℤ) :
    chartIso R e.toOpenPartialHomeomorph h hA hB n = homeomorphIso R e h n := by
  refine Iso.ext ((cancel_epi (excisionIso R
    (e.toOpenPartialHomeomorph.open_source.interior_eq.symm ▸ hA) n).hom).1 ?_)
  refine (excisionIso_hom_comp_chartIso_hom R e.toOpenPartialHomeomorph h hA hB n).trans ?_
  rw [excisionIso_hom, homeomorphIso_hom, ← Functor.map_comp]
  rfl

/-- Property.  The isomorphisms along a chart commute with the restriction to a smaller subset. -/
theorem chartIso_hom_comp_localHomologyRestrict (e : OpenPartialHomeomorph M F) (h : e '' A = B)
    (h' : e '' A' = B') (hA : closure A ⊆ e.source) (hA' : closure A' ⊆ e.source)
    (hB : closure B ⊆ e.target) (hB' : closure B' ⊆ e.target) (hAA : A' ⊆ A) (hBB : B' ⊆ B)
    (n : ℤ) :
    (chartIso R e h hA hB n).hom ≫ localHomologyRestrict R F hBB n =
      localHomologyRestrict R M hAA n ≫ (chartIso R e h' hA' hB' n).hom := by
  refine (cancel_epi (excisionIso R (e.open_source.interior_eq.symm ▸ hA) n).hom).1 ?_
  rw [← Category.assoc, excisionIso_hom_comp_chartIso_hom, ← Category.assoc,
    excisionIso_hom_comp_localHomologyRestrict R _ (e.open_source.interior_eq.symm ▸ hA') hAA,
    Category.assoc, excisionIso_hom_comp_chartIso_hom, localHomologyRestrict, localHomologyRestrict,
    ← Functor.map_comp, ← Functor.map_comp]
  rfl

/-- Property.  The inverse of a chart gives the inverse isomorphism. -/
theorem chartIso_symm (e : OpenPartialHomeomorph M F) (h : e '' A = B) (h' : e.symm '' B = A)
    (hA : closure A ⊆ e.source) (hB : closure B ⊆ e.target) (n : ℤ) :
    chartIso R e.symm h' hB hA n = (chartIso R e h hA hB n).symm := by
  refine Iso.ext ?_
  simp only [chartIso, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Category.assoc]
  rfl

/-- Property.  A chart followed by a homeomorphism of the model space gives the composite
isomorphism. -/
theorem chartIso_transHomeomorph {G : TopCat.{u}} {C : Set G} (e : OpenPartialHomeomorph M F)
    (f : F ≃ₜ G) (h : e '' A = B) (hf : f '' B = C) (h' : e.transHomeomorph f '' A = C)
    (hA : closure A ⊆ e.source) (hB : closure B ⊆ e.target)
    (hC : closure C ⊆ (e.transHomeomorph f).target) (n : ℤ) :
    chartIso R (e.transHomeomorph f) h' hA hC n =
      chartIso R e h hA hB n ≪≫ homeomorphIso R f hf n := by
  refine Iso.ext ((cancel_epi (excisionIso R (e.open_source.interior_eq.symm ▸ hA) n).hom).1 ?_)
  refine (excisionIso_hom_comp_chartIso_hom R (e.transHomeomorph f) h' hA hC n).trans ?_
  rw [Iso.trans_hom, ← Category.assoc, excisionIso_hom_comp_chartIso_hom, homeomorphIso_hom,
    ← Functor.map_comp]
  rfl

/-- Value.  At a point `x` of a chart with values in `ℝⁿ` the local homology `H_n(M, M ∖ x; R)` is
the ring of coefficients. -/
theorem nonempty_iso_local_homology_of_chart (R : Type) [CommRing R] {M : TopCat.{0}} [T1Space M]
    {n : ℕ} (e : OpenPartialHomeomorph M (Fin n → ℝ)) {x : M} (hx : x ∈ e.source) :
    Nonempty ((relativeSingularHomologyFunctor R n).obj (pair M {x}ᶜ) ≅ ModuleCat.of R R) := by
  obtain ⟨f⟩ := nonempty_relativeSingularHomologyFunctor_obj_pair_pi_compl_zero_iso R n
  have h0 : Homeomorph.addRight (-e x) '' {e x} = {0} := by
    rw [Set.image_singleton]
    exact congrArg _ (add_neg_cancel (e x))
  exact ⟨chartIso R (F := of (Fin n → ℝ)) e Set.image_singleton
    (by rwa [closure_singleton, Set.singleton_subset_iff])
    (by rw [closure_singleton, Set.singleton_subset_iff]; exact e.map_source hx) n ≪≫
      homeomorphIso R (M := of (Fin n → ℝ)) (N := of (Fin n → ℝ)) _ h0 n ≪≫ f⟩

end Chart

end Published2.LocalHomology.IsoSanity
