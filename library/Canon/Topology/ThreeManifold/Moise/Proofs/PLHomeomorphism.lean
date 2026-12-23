import Canon.Topology.PiecewiseLinear.LocallyFinite
import Canon.Topology.PiecewiseLinear.Triangulated
import Canon.Lemmas.SimplicialComplex.PLInverse
import Canon.Other.Proofs.Lemmas.Manifold.PL.ImageComplex
import Canon.Topology.ThreeManifold.Moise.Proofs.LocallyFiniteSubdivision
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Piecewise affine bijections of locally finite polyhedra

A bijection of the polyhedra of two locally finite complexes, piecewise affine on every face of
the first and matching each face of either with finitely many of the other, is linear on the
faces of a locally finite subdivision, into faces of the second. The images of these faces form an
isomorphic subdivision of the second complex, so it is a piecewise linear homeomorphism.

## Main results

* `Geometry.SimplicialComplex.exists_isomorphic_subdivisions_of_facewise`
-/

open Set Function Canon
open scoped Topology

namespace Geometry.SimplicialComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F} {τ : E → F}

/-- An affine function of one weak sign on a simplex has at every point the sign, or zero, that
it has at an inner point. -/
theorem sign_eq_zero_or_eq_of_weakSign {σ : Finset E} (hσ : σ.Nonempty) {a : E →ᵃ[ℝ] ℝ}
    (h : (∀ x ∈ convexHull ℝ (σ : Set E), 0 ≤ a x) ∨
      (∀ x ∈ convexHull ℝ (σ : Set E), a x ≤ 0))
    {z : E} (hz : z ∈ convexHull ℝ (σ : Set E)) :
    SignType.sign (a z) = 0 ∨
      SignType.sign (a z) = SignType.sign (a (∑ y ∈ σ, (σ.card : ℝ)⁻¹ • y)) := by
  have hpos : (0 : ℝ) < σ.card := by exact_mod_cast hσ.card_pos
  have hsum : ∑ _y ∈ σ, (σ.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']
  have hac := affineMap_apply_sum_smul a σ (fun _ => (σ.card : ℝ)⁻¹) hsum
  rcases eq_or_ne (a z) 0 with h0 | h0
  · exact Or.inl (sign_eq_zero_iff.2 h0)
  refine Or.inr ?_
  rw [hac]
  obtain ⟨w, hw, hw₁, rfl⟩ := Finset.mem_convexHull'.1 hz
  rw [affineMap_apply_sum_smul a σ w hw₁] at h0 ⊢
  obtain ⟨v, hv, hv'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  have hv0 : a v ≠ 0 := right_ne_zero_of_mul hv'
  rcases h with h | h
  · rw [sign_pos, sign_pos]
    · exact Finset.sum_pos' (fun y hy => mul_nonneg (inv_nonneg.2 hpos.le)
        (h y (subset_convexHull ℝ _ hy))) ⟨v, hv, mul_pos (inv_pos.2 hpos)
          ((h v (subset_convexHull ℝ _ hv)).lt_of_ne' hv0)⟩
    · exact (Finset.sum_nonneg fun y hy => mul_nonneg (hw y hy)
        (h y (subset_convexHull ℝ _ hy))).lt_of_ne' h0
  · rw [sign_neg, sign_neg]
    · exact Finset.sum_neg' (fun y hy => mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hpos.le)
        (h y (subset_convexHull ℝ _ hy))) ⟨v, hv, mul_neg_of_pos_of_neg (inv_pos.2 hpos)
          ((h v (subset_convexHull ℝ _ hv)).lt_of_ne hv0)⟩
    · exact (Finset.sum_nonpos fun y hy => mul_nonpos_of_nonneg_of_nonpos (hw y hy)
        (h y (subset_convexHull ℝ _ hy))).lt_of_ne h0

/-- A map piecewise affine on every face, with the image of each face meeting finitely many faces
of the target, is linear on the faces of a locally finite subdivision, into faces of the target. -/
theorem exists_subdivision_linear_into_faces (hK : K.IsStarFinite) (hcount : K.faces.Countable)
    (hτ : MapsTo τ K.space L.space)
    (hpa : ∀ s ∈ K.faces, IsPiecewiseAffineOn τ (convexHull ℝ (s : Set E)))
    (hfin : ∀ s ∈ K.faces,
      {t ∈ L.faces | (τ '' convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set F)).Nonempty}.Finite) :
    ∃ T : SimplicialComplex ℝ E, T.IsStarFinite ∧ T.IsSubdivisionOf K ∧
      ∀ σ ∈ T.faces, ∃ t ∈ L.faces, ∃ a : E →ᴬ[ℝ] F,
        EqOn τ a (convexHull ℝ (σ : Set E)) ∧
          τ '' convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (t : Set F) := by
  classical
  -- on each face: the cover by polyhedra, and the walls of the faces of the target near its image
  have hdata : ∀ s ∈ K.faces, ∃ H : Set (E →ᵃ[ℝ] ℝ), H.Finite ∧ ∀ σ : Finset E, σ.Nonempty →
      convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (s : Set E) →
      (∀ ℓ ∈ H, (∀ x ∈ convexHull ℝ (σ : Set E), 0 ≤ ℓ x) ∨
        (∀ x ∈ convexHull ℝ (σ : Set E), ℓ x ≤ 0)) →
      ∃ t ∈ L.faces, ∃ a : E →ᴬ[ℝ] F, EqOn τ a (convexHull ℝ (σ : Set E)) ∧
        τ '' convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (t : Set F) := by
    intro s hs
    set G := {t ∈ L.faces | (τ '' convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set F)).Nonempty}
    set F₀ : Submodule ℝ F := Submodule.span ℝ (⋃ t ∈ G, (t : Set F))
    have hF₀ : FiniteDimensional ℝ F₀ :=
      Module.Finite.span_of_finite ℝ ((hfin s hs).biUnion fun t _ => t.finite_toSet)
    obtain ⟨R, hR⟩ := Submodule.ClosedComplemented.of_finiteDimensional F₀
    have hGF : ∀ t ∈ G, convexHull ℝ (t : Set F) ⊆ F₀ := fun t ht =>
      convexHull_min (fun x hx => Submodule.subset_span (mem_biUnion ht hx)) F₀.convex
    have hcov : ∀ x ∈ convexHull ℝ (s : Set E), ∃ t ∈ G, τ x ∈ convexHull ℝ (t : Set F) := by
      intro x hx
      obtain ⟨t, ht, hxt⟩ := mem_space_iff.1 (hτ (K.convexHull_subset_space hs hx))
      exact ⟨t, ⟨ht, τ x, mem_image_of_mem τ hx, hxt⟩, hxt⟩
    have hRτ : ∀ x ∈ convexHull ℝ (s : Set E), (R (τ x) : F) = τ x := fun x hx => by
      obtain ⟨t, ht, hxt⟩ := hcov x hx
      exact congrArg Subtype.val (hR ⟨τ x, hGF t ht hxt⟩)
    obtain ⟨P, hP, hPcov, hPaff⟩ :=
      ((isPiecewiseAffineOn_continuousAffineMap R.toContinuousAffineMap univ).comp (hpa s hs)
        fun _ _ => mem_univ _).exists_polyhedral_cover (convex_convexHull ℝ _)
        (s.finite_toSet.isCompact_convexHull (𝕜 := ℝ))
    choose g hg using fun Q : P => hPaff Q Q.2
    obtain ⟨W, hW⟩ := exists_isSignClosed_convexHull ((hfin s hs).image fun t => t.image R)
    have := hP.to_subtype
    refine ⟨(⋃ Q : P, ((↑) : (E →ᴬ[ℝ] ℝ) → E →ᵃ[ℝ] ℝ) '' ((Q : Finset (E →ᴬ[ℝ] ℝ)) : Set _)) ∪
      ⋃ Q : P, (fun h : F₀ →ᴬ[ℝ] ℝ => ((h.comp (g Q) : E →ᴬ[ℝ] ℝ) : E →ᵃ[ℝ] ℝ)) '' (W : Set _),
      (finite_iUnion fun Q => (Finset.finite_toSet _).image _).union
        (finite_iUnion fun Q => W.finite_toSet.image _), fun σ hσ hσs hsign => ?_⟩
    set c := ∑ y ∈ σ, (σ.card : ℝ)⁻¹ • y
    have hc : c ∈ convexHull ℝ (σ : Set E) :=
      openFace_subset_convexHull σ (mean_mem_openFace hσ)
    obtain ⟨Q, hQ, hcQ⟩ := hPcov c (hσs hc)
    have hσQ : convexHull ℝ (σ : Set E) ⊆ halfSpaceInter Q := fun z hz ℓ hℓ => by
      rcases sign_eq_zero_or_eq_of_weakSign hσ
        (hsign _ (Or.inl (mem_iUnion.2 ⟨⟨Q, hQ⟩, mem_image_of_mem _ hℓ⟩))) hz with h | h
      · exact (sign_eq_zero_iff.1 h).ge
      · exact not_lt.1 fun hlt => (sign_eq_neg_one_iff.1 (h.symm.trans (sign_neg hlt))).not_ge
          (hcQ ℓ hℓ)
    have heq : ∀ z ∈ convexHull ℝ (σ : Set E), R (τ z) = g ⟨Q, hQ⟩ z := fun z hz =>
      hg ⟨Q, hQ⟩ ⟨hσs hz, hσQ hz⟩
    obtain ⟨t, ht, hct⟩ := hcov c (hσs hc)
    have hW' := hW (t.image R) ⟨t, ht, rfl⟩
    have hRt : ∀ y ∈ convexHull ℝ (t : Set F), R y ∈
        convexHull ℝ ((t.image R : Finset F₀) : Set F₀) :=
      fun y hy => by
        rw [Finset.coe_image]
        exact ((R : F →ₗ[ℝ] F₀).image_convexHull _).subset (mem_image_of_mem _ hy)
    refine ⟨t, ht.1, F₀.subtypeL.toContinuousAffineMap.comp (g ⟨Q, hQ⟩), fun z hz => ?_, ?_⟩
    · change τ z = ((g ⟨Q, hQ⟩ z : F₀) : F)
      rw [← heq z hz, hRτ z (hσs hz)]
    rintro _ ⟨z, hz, rfl⟩
    have hmem : R (τ z) ∈ convexHull ℝ ((t.image R : Finset F₀) : Set F₀) := by
      refine hW' (R (τ c)) (hRt _ hct) _ fun h => ?_
      simp only [signVector, heq z hz, heq c hc]
      exact sign_eq_zero_or_eq_of_weakSign hσ (hsign _ (Or.inr (mem_iUnion.2
        ⟨⟨Q, hQ⟩, mem_image_of_mem _ h.2⟩))) hz
    have h := mem_image_of_mem (F₀.subtype) hmem
    rw [F₀.subtype.image_convexHull, Finset.coe_image, image_image] at h
    simp only [Submodule.subtype_apply, hRτ z (hσs hz)] at h
    refine convexHull_mono ?_ h
    rintro _ ⟨y, hy, rfl⟩
    change (R y : F) ∈ _
    rwa [show (R y : F) = y from congrArg Subtype.val (hR ⟨y, hGF t ht (subset_convexHull ℝ _ hy)⟩)]
  choose! H hH hgood using hdata
  obtain ⟨T, hTs, hT, hsign⟩ := exists_subdivision_sign_locallyFinite K hK hcount H hH
  refine ⟨T, hTs, hT, fun σ hσ => ?_⟩
  obtain ⟨s, hs, hσs⟩ := hT.2.1 σ hσ
  exact hgood s hs σ (T.nonempty_of_mem_faces hσ) hσs fun ℓ hℓ => hsign σ hσ s hs hσs ℓ hℓ

/-- A bijection of the polyhedra of locally finite complexes which is piecewise affine on each
face and matches each face of either with finitely many of the other gives isomorphic
subdivisions and is a piecewise linear homeomorphism. -/
theorem exists_isomorphic_subdivisions_of_facewise (hK : K.IsStarFinite)
    (hcount : K.faces.Countable) (hbij : BijOn τ K.space L.space)
    (hpa : ∀ s ∈ K.faces, IsPiecewiseAffineOn τ (convexHull ℝ (s : Set E)))
    (hfin : ∀ s ∈ K.faces,
      {t ∈ L.faces | (τ '' convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set F)).Nonempty}.Finite)
    (hfin' : ∀ t ∈ L.faces,
      {s ∈ K.faces | (τ '' convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set F)).Nonempty}.Finite) :
    (∃ (K' : SimplicialComplex ℝ E) (L' : SimplicialComplex ℝ F),
      K'.IsStarFinite ∧ L'.IsStarFinite ∧ K'.IsSubdivisionOf K ∧ L'.IsSubdivisionOf L ∧
        PreAbstractSimplicialComplex.IsIsomorphic K'.toPreAbstractSimplicialComplex
          L'.toPreAbstractSimplicialComplex) ∧
      ∃ f : K.space ≃ L.space, IsPLHomeomorphism f := by
  classical
  obtain ⟨T, hTs, ⟨hTsp, hTref, hTfin⟩, hTlin⟩ :=
    exists_subdivision_linear_into_faces hK hcount hbij.mapsTo hpa hfin
  choose t ht a ha hat using hTlin
  have hinj : InjOn τ T.space := hTsp.symm ▸ hbij.injOn
  have himg : ∀ σ ∈ T.faces,
      τ '' convexHull ℝ (σ : Set E) = convexHull ℝ ((σ.image τ : Finset F) : Set F) := by
    intro σ hσ
    rw [(ha σ hσ).image_eq, Finset.coe_image,
      image_congr (fun v hv => ha σ hσ (subset_convexHull ℝ _ hv) : ∀ v ∈ (σ : Set E),
        τ v = a σ hσ v)]
    exact (a σ hσ : E →ᵃ[ℝ] F).image_convexHull _
  have hvert : ∀ σ ∈ T.faces, ∀ v ∈ σ, v ∈ T.space := fun σ hσ v hv =>
    T.convexHull_subset_space hσ (subset_convexHull ℝ _ hv)
  let L' : SimplicialComplex ℝ F :=
    { faces := Finset.image τ '' T.faces
      isRelLowerSet_faces := by
        rintro _ ⟨σ, hσ, rfl⟩
        refine ⟨(T.nonempty_of_mem_faces hσ).image τ, fun u hu hne =>
          ⟨σ.filter (τ · ∈ u), T.down_closed hσ (Finset.filter_subset _ _) ?_, ?_⟩⟩
        · obtain ⟨y, hy⟩ := hne
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (hu hy)
          exact ⟨v, Finset.mem_filter.2 ⟨hv, hy⟩⟩
        · ext y
          simp only [Finset.mem_image, Finset.mem_filter]
          refine ⟨fun ⟨v, ⟨_, hv⟩, h⟩ => h ▸ hv, fun hy => ?_⟩
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (hu hy)
          exact ⟨v, ⟨hv, hy⟩, rfl⟩
      indep := by
        rintro _ ⟨σ, hσ, rfl⟩
        exact affineIndependent_image_of_injOn (T.indep hσ) (ha σ hσ)
          (hinj.mono (T.convexHull_subset_space hσ))
      inter_subset_convexHull := by
        rintro _ _ ⟨σ, hσ, rfl⟩ ⟨ρ, hρ, rfl⟩ y ⟨hyσ, hyρ⟩
        rw [← himg σ hσ] at hyσ
        rw [← himg ρ hρ] at hyρ
        obtain ⟨x, hx, rfl⟩ := hyσ
        obtain ⟨x', hx', hxx⟩ := hyρ
        obtain rfl := hinj (T.convexHull_subset_space hρ hx') (T.convexHull_subset_space hσ hx) hxx
        have hmem := T.inter_subset_convexHull hσ hρ ⟨hx, hx'⟩
        rw [← Finset.coe_inter] at hmem
        have hne : (σ ∩ ρ).Nonempty :=
          Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨_, hmem⟩)
        refine convexHull_mono ?_ ((himg _ (T.down_closed hσ Finset.inter_subset_left hne)).subset
          (mem_image_of_mem τ hmem))
        rw [← Finset.coe_inter]
        exact Finset.coe_subset.2 (Finset.image_inter_subset τ σ ρ) }
  have hL'sp : L'.space = L.space := by
    rw [← hbij.image_eq, ← hTsp]
    ext y
    simp only [mem_space_iff, mem_image]
    constructor
    · rintro ⟨_, ⟨σ, hσ, rfl⟩, hy⟩
      rw [← himg σ hσ] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, ⟨σ, hσ, hx⟩, rfl⟩
    · rintro ⟨x, ⟨σ, hσ, hx⟩, rfl⟩
      exact ⟨_, ⟨σ, hσ, rfl⟩, (himg σ hσ).subset (mem_image_of_mem τ hx)⟩
  have hL'ref : ∀ u ∈ L'.faces, ∃ r ∈ L.faces,
      convexHull ℝ (u : Set F) ⊆ convexHull ℝ (r : Set F) := by
    rintro _ ⟨σ, hσ, rfl⟩
    exact ⟨t σ hσ, ht σ hσ, (himg σ hσ).symm.trans_subset (hat σ hσ)⟩
  have hL'fin : ∀ r ∈ L.faces,
      {u ∈ L'.faces | convexHull ℝ (u : Set F) ⊆ convexHull ℝ (r : Set F)}.Finite := by
    intro r hr
    refine (((hfin' r hr).biUnion fun s hs => hTfin s hs.1).image (Finset.image τ)).subset ?_
    rintro _ ⟨⟨σ, hσ, rfl⟩, hσr⟩
    obtain ⟨s, hs, hσs⟩ := hTref σ hσ
    obtain ⟨v, hv⟩ := T.nonempty_of_mem_faces hσ
    exact ⟨σ, mem_iUnion₂.2 ⟨s, ⟨hs, τ v, mem_image_of_mem τ (hσs (subset_convexHull ℝ _ hv)),
      hσr (subset_convexHull ℝ _ (Finset.mem_image_of_mem τ hv))⟩, hσ, hσs⟩, rfl⟩
  have hL's : L'.IsStarFinite := by
    intro w hw
    obtain ⟨σ₀, hσ₀, hσw⟩ := hw
    obtain ⟨v, hv, hvw⟩ : ∃ v ∈ σ₀, τ v = w :=
      Finset.mem_image.1 (hσw.symm ▸ Finset.mem_singleton_self w)
    refine ((hTs v (T.down_closed hσ₀ (Finset.singleton_subset_iff.2 hv)
      (Finset.singleton_nonempty v))).image (Finset.image τ)).subset ?_
    rintro _ ⟨⟨σ, hσ, rfl⟩, hwσ⟩
    obtain ⟨v', hv', hv'w⟩ := Finset.mem_image.1 hwσ
    obtain rfl := hinj (hvert σ hσ v' hv') (hvert σ₀ hσ₀ v hv) (hv'w.trans hvw.symm)
    exact ⟨σ, ⟨hσ, hv'⟩, rfl⟩
  -- the isomorphism
  have hvbij : BijOn τ T.toPreAbstractSimplicialComplex.vertices
      L'.toPreAbstractSimplicialComplex.vertices := by
    refine ⟨fun v hv => ⟨{v}, hv, Finset.image_singleton τ v⟩,
      hinj.mono fun v hv => hvert {v} hv v (Finset.mem_singleton_self v), ?_⟩
    rintro w ⟨σ, hσ, hσw⟩
    obtain ⟨v, hv, hvw⟩ := Finset.mem_image.1 (hσw.symm ▸ Finset.mem_singleton_self w)
    exact ⟨v, T.down_closed hσ (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v),
      hvw⟩
  have hiso : PreAbstractSimplicialComplex.IsIsomorphic T.toPreAbstractSimplicialComplex
      L'.toPreAbstractSimplicialComplex := by
    refine ⟨hvbij.equiv τ, fun s => ?_⟩
    have hmap : (s.map ((hvbij.equiv τ).toEmbedding.trans (Embedding.subtype _)) : Finset F) =
        (s.map (Embedding.subtype _) : Finset E).image τ := by
      ext y
      simp [BijOn.equiv]
    rw [hmap]
    refine ⟨fun h => mem_image_of_mem _ h, ?_⟩
    rintro ⟨σ, hσ, hσs⟩
    have hinjv := hvbij.injOn
    have hsub : σ = s.map (Embedding.subtype _) := by
      have h1 : ∀ x ∈ σ, x ∈ T.toPreAbstractSimplicialComplex.vertices := fun x hx =>
        T.down_closed hσ (Finset.singleton_subset_iff.2 hx) (Finset.singleton_nonempty x)
      have h2 : ∀ x ∈ (s.map (Embedding.subtype _) : Finset E),
          x ∈ T.toPreAbstractSimplicialComplex.vertices := fun x hx => by
        obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx
        exact y.2
      ext x
      constructor
      · intro hx
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 (hσs ▸ Finset.mem_image_of_mem τ hx)
        exact hinjv (h2 y hy) (h1 x hx) hyx ▸ hy
      · intro hx
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 (hσs.symm ▸ Finset.mem_image_of_mem τ hx)
        exact hinjv (h1 y hy) (h2 x hx) hyx ▸ hy
    exact hsub ▸ hσ
  refine ⟨⟨T, L', hTs, hL's, ⟨hTsp, hTref, hTfin⟩, ⟨hL'sp, hL'ref, hL'fin⟩, hiso⟩,
    hbij.equiv τ, ⟨T, hTsp, fun σ hσ => ?_, hTfin, fun σ hσ => ?_⟩,
    ⟨L', hL'sp, fun u hu => ?_, hL'fin, fun u hu => ?_⟩⟩
  · obtain ⟨s, hs, hσs⟩ := hTref σ hσ
    exact ⟨s, hs, AffineMap.id ℝ E, fun x hx => ⟨rfl, hσs hx⟩⟩
  · refine ⟨t σ hσ, ht σ hσ, (a σ hσ : E →ᵃ[ℝ] F), fun x hx => ⟨ha σ hσ hx, ?_⟩⟩
    rw [ContinuousAffineMap.coe_toAffineMap, ← ha σ hσ hx]
    exact hat σ hσ (mem_image_of_mem τ hx)
  · obtain ⟨r, hr, hur⟩ := hL'ref u hu
    exact ⟨r, hr, AffineMap.id ℝ F, fun x hx => ⟨rfl, hur hx⟩⟩
  obtain ⟨σ, hσ, rfl⟩ := hu
  obtain ⟨s, hs, hσs⟩ := hTref σ hσ
  obtain ⟨c, hc⟩ := exists_affineMap_weights L' (u := σ.image τ) ⟨σ, hσ, rfl⟩
  set b : F →ᵃ[ℝ] E := (Finsupp.linearCombination ℝ (invFunOn τ T.space)).toAffineMap.comp c
  have hb : ∀ v ∈ σ, b (τ v) = v := fun v hv => by
    have h := hc (Finsupp.single (τ v) 1)
      (subset_convexHull ℝ _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem τ hv)))
    rw [weightedSum_single, one_smul] at h
    simp [b, h, hinj.leftInvOn_invFunOn (hvert σ hσ v hv)]
  have hba : ∀ x ∈ convexHull ℝ (σ : Set E), b (τ x) = x := fun x hx => by
    obtain ⟨w, -, hw₁, rfl⟩ := Finset.mem_convexHull'.1 hx
    rw [ha σ hσ hx, ← ContinuousAffineMap.coe_toAffineMap, ← AffineMap.comp_apply,
      affineMap_sum_smul (b.comp (a σ hσ : E →ᵃ[ℝ] F)) σ _ hw₁]
    exact Finset.sum_congr rfl fun v hv => by
      rw [AffineMap.comp_apply, ContinuousAffineMap.coe_toAffineMap,
        ← ha σ hσ (subset_convexHull ℝ _ hv), hb v hv]
  refine ⟨s, hs, b, fun y hy => ?_⟩
  rw [← himg σ hσ] at hy
  obtain ⟨x, hx, hxy⟩ := hy
  rw [← hxy, hba x hx]
  refine ⟨?_, hσs hx⟩
  have hxK : x ∈ K.space := K.convexHull_subset_space hs (hσs hx)
  have hsymm : (hbij.equiv τ).symm ((Equiv.setCongr hL'sp) y) = ⟨x, hxK⟩ :=
    (Equiv.symm_apply_eq _).2 (Subtype.ext hxy.symm)
  simp only [comp_apply, hsymm]

end Geometry.SimplicialComplex
