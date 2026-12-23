/-
A manifold collapsing onto a subpolyhedron is a derived neighbourhood of it.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Polyhedra
import Canon.Lemmas.HandleCalculus.Collapse.Matching
import Canon.Other.Proofs.Lemmas.Manifold.PL.TwoSheeted
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.CollapseStep
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.Labels
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.Raised

/-!
# Collapses and derived neighbourhoods

A collar is glued outside the boundary of a manifold which collapses onto a subpolyhedron of its
interior.  The manifold is carried onto a low collar, which is a derived neighbourhood of it, and
the collapse carries this onto a derived neighbourhood of the subpolyhedron.  The bijection fixes
the subpolyhedron and is the identity near some point of each component.

## Main results

* `HandleCalculus.exists_bijOn_collapses`: a sequence of collapses inside a manifold.
* `HandleCalculus.derivedNhd_atZero`: neighbourhoods at height zero.
* `HandleCalculus.exists_bijOn_near_collapsed`: the manifold onto the neighbourhood.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Topology

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {m : ℕ}

/-- Collapses inside a manifold carry the derived neighbourhood onto that of what is left, fixing
the latter complex and a closed part of the latter neighbourhood away from those of the other
vertices. -/
theorem exists_bijOn_collapses {T : SimplicialComplex ℝ E} {c : Finset E → E}
    (hT : T.IsCombinatorialManifoldWithBoundary (m + 2)) (hc : IsCentreMap T c)
    {e : Finset E → E} (he : IsCentreMap (derived T c hc) e) {M L : SimplicialComplex ℝ E}
    (hM : M.faces ⊆ T.faces) (hsteps : Relation.ReflTransGen IsElementaryCollapse M L)
    (hint : Disjoint M.space (plBoundary (m + 2) T.space)) {B : Set E} (hB : IsClosed B)
    (hBsub : B ⊆ derivedNhd (derived T c hc) e (c '' L.faces))
    (hBoff : Disjoint B (derivedNhd (derived T c hc) e (c '' L.faces)ᶜ)) :
    ∃ g : E → E, IsPiecewiseAffineBijOn g (derivedNhd (derived T c hc) e (c '' M.faces))
        (derivedNhd (derived T c hc) e (c '' L.faces)) ∧ EqOn g id (L.space ∪ B) := by
  induction hsteps using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨id, .of_affine (ContinuousAffineMap.id ℝ E) (bijOn_id _), fun _ _ ↦ rfl⟩
  | @head M M₁ hstep hrest ih =>
    have hM₁M : M₁.faces ⊆ M.faces := by
      obtain ⟨σ, τ, -, -, -, -, -, h⟩ := hstep
      exact h.subset.trans sdiff_subset
    have hLM₁ : L.faces ⊆ M₁.faces := faces_subset_of_reflTransGen hrest
    have hspace : ∀ {P Q : SimplicialComplex ℝ E}, P.faces ⊆ Q.faces → P.space ⊆ Q.space :=
      fun h ↦ biUnion_subset_biUnion_left h
    obtain ⟨g₁, hg₁, hfix₁⟩ := ih (hM₁M.trans hM) (hint.mono_left (hspace hM₁M))
    obtain ⟨g, hg, hfix⟩ := exists_bijOn_collapse_step hT hc he hM hstep hint hB
      (hBsub.trans (derivedNhd_mono (image_mono hLM₁)))
      (hBoff.mono_right (derivedNhd_mono (compl_subset_compl.2 (image_mono hLM₁))))
    refine ⟨g₁ ∘ g, hg₁.comp hg, fun y hy ↦ ?_⟩
    rw [Function.comp_apply, hfix (union_subset_union_left _ (hspace hLM₁) hy)]
    exact hfix₁ hy

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- The inclusion at height zero carries a closed simplex to one. -/
theorem image_zero_convexHull (s : Finset E) :
    (fun x ↦ (x, (0 : ℝ))) '' convexHull ℝ (s : Set E) =
      convexHull ℝ (((fun x ↦ (x, (0 : ℝ))) '' (s : Set E))) :=
  (LinearMap.inl ℝ E ℝ).image_convexHull _

omit [FiniteDimensional ℝ E] in
/-- A collapse at height zero. -/
theorem isElementaryCollapse_atZero {M M₁ : SimplicialComplex ℝ E}
    (h : IsElementaryCollapse M M₁) : IsElementaryCollapse (atZero M) (atZero M₁) := by
  classical
  obtain ⟨σ, τ, hσ, hτ, hτσ, hcard, hfree, hM₁⟩ := h
  let i : Finset E → Finset (E × ℝ) := fun s ↦ s.image fun x ↦ (x, (0 : ℝ))
  have hi : Function.Injective fun x : E ↦ (x, (0 : ℝ)) := fun _ _ h ↦ (Prod.ext_iff.1 h).1
  have hii : Function.Injective i := Finset.image_injective hi
  refine ⟨i σ, i τ, mem_atZero.2 ⟨σ, hσ, rfl⟩, mem_atZero.2 ⟨τ, hτ, rfl⟩,
    Finset.image_subset_image hτσ, ?_, fun r hr hτr ↦ ?_, ?_⟩
  · simp only [i, Finset.card_image_of_injective _ hi, hcard]
  · obtain ⟨s, hs, rfl⟩ := mem_atZero.1 hr
    exact (hfree s hs ((Finset.image_subset_image_iff hi).1 hτr)).imp (congrArg i) (congrArg i)
  · ext r
    simp only [Set.mem_sdiff, mem_atZero, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨s, hs, rfl⟩
      rw [hM₁] at hs
      exact ⟨⟨s, hs.1, rfl⟩, fun h ↦ hs.2 (by
        rcases h with h | h
        exacts [.inl (hii h), .inr (hii h)])⟩
    · rintro ⟨⟨s, hs, rfl⟩, hne⟩
      refine ⟨s, hM₁ ▸ ⟨hs, fun h ↦ hne ?_⟩, rfl⟩
      rcases h with h | h
      exacts [.inl (congrArg i h), .inr (congrArg i h)]

omit [FiniteDimensional ℝ E] in
/-- A neighbourhood of vertices at height zero whose stars are at height zero is the copy of one
in the complex below. -/
theorem derivedNhd_atZero {S : SimplicialComplex ℝ E} {D : SimplicialComplex ℝ (E × ℝ)}
    {e : Finset (E × ℝ) → E × ℝ} (he : IsCentreMap D e) (hsub : (atZero S).faces ⊆ D.faces)
    {V : Set E} (hstar : ∀ r ∈ D.faces, (∃ v ∈ V, (v, (0 : ℝ)) ∈ r) → r ∈ (atZero S).faces) :
    let d : Finset E → E := fun s ↦ (e (s.image fun x ↦ (x, (0 : ℝ)))).1
    IsCentreMap S d ∧
      derivedNhd D e ((fun x ↦ (x, (0 : ℝ))) '' V) = (fun x ↦ (x, (0 : ℝ))) '' derivedNhd S d V := by
  classical
  intro d
  let ι : E → E × ℝ := fun x ↦ (x, 0)
  have hι : Function.Injective ι := fun _ _ h ↦ (Prod.ext_iff.1 h).1
  have hd : ∀ s ∈ S.faces, d s ∈ openFace s ∧ e (s.image ι) = ι (d s) := fun s hs ↦ by
    have h := he _ (hsub (mem_atZero.2 ⟨s, hs, rfl⟩))
    have hopen := mem_openFace_image (LinearMap.fst ℝ E ℝ) h
    rw [Finset.image_image, show (⇑(LinearMap.fst ℝ E ℝ) ∘ fun x ↦ (x, (0 : ℝ))) = id from rfl,
      Finset.image_id] at hopen
    refine ⟨hopen, Prod.ext rfl ?_⟩
    obtain ⟨w, -, -, hw⟩ := h
    rw [← hw]
    simp [Finset.sum_image hι.injOn, Prod.snd_sum, ι]
  refine ⟨fun s hs ↦ (hd s hs).1, Subset.antisymm (fun p hp ↦ ?_) ?_⟩
  · obtain ⟨C, hC, hne, ⟨_, ⟨v, hv, rfl⟩, hCv⟩, hpC⟩ := mem_derivedNhd.1 hp
    have hC0 : ∀ r ∈ C, ∃ s ∈ S.faces, s.image ι = r := fun r hr ↦
      mem_atZero.1 (hstar r (hC.1 r hr) ⟨v, hv, hCv r hr⟩)
    choose! σ hσ hσr using hC0
    have hchain : IsFaceChain S (C.image σ) := by
      refine ⟨by simpa only [Finset.forall_mem_image] using hσ, ?_⟩
      simp only [Finset.forall_mem_image]
      intro r hr r' hr'
      refine (hC.2 r hr r' hr').imp (fun h ↦ ?_) fun h ↦ ?_
      · rwa [← hσr r hr, ← hσr r' hr', Finset.image_subset_image_iff hι] at h
      · rwa [← hσr r hr, ← hσr r' hr', Finset.image_subset_image_iff hι] at h
    have himg : ((C.image σ).image d).image ι = C.image e := by
      rw [Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun r hr ↦ by
        simp only [Function.comp_apply]
        rw [← (hd _ (hσ r hr)).2, hσr r hr]
    rw [← himg, Finset.coe_image, ← image_zero_convexHull] at hpC
    obtain ⟨y, hy, rfl⟩ := hpC
    refine mem_image_of_mem _ (mem_derivedNhd.2 ⟨_, hchain, hne.image σ, ⟨v, hv, ?_⟩, hy⟩)
    simp only [Finset.forall_mem_image]
    intro r hr
    have := hCv r hr
    rw [← hσr r hr, Finset.mem_image] at this
    obtain ⟨u, hu, hue⟩ := this
    exact hι hue ▸ hu
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨C, hC, hne, ⟨v, hv, hCv⟩, hyC⟩ := mem_derivedNhd.1 hy
    refine mem_derivedNhd.2 ⟨C.image (Finset.image ι), ⟨?_, ?_⟩, hne.image _,
      ⟨ι v, mem_image_of_mem _ hv, ?_⟩, ?_⟩
    · simp only [Finset.forall_mem_image]
      exact fun r hr ↦ hsub (mem_atZero.2 ⟨r, hC.1 r hr, rfl⟩)
    · simp only [Finset.forall_mem_image]
      exact fun r hr r' hr' ↦ (hC.2 r hr r' hr').imp
        (fun h ↦ Finset.image_subset_image h) fun h ↦ Finset.image_subset_image h
    · simp only [Finset.forall_mem_image]
      exact fun r hr ↦ Finset.mem_image_of_mem ι (hCv r hr)
    · rw [show (C.image (Finset.image ι)).image e = (C.image d).image ι by
        rw [Finset.image_image, Finset.image_image]
        exact Finset.image_congr fun r hr ↦ (hd r (hC.1 r hr)).2,
        Finset.coe_image, ← image_zero_convexHull]
      exact mem_image_of_mem _ hyC

/-- A manifold which collapses onto a subpolyhedron of its interior is carried onto a derived
neighbourhood of it in some triangulation, fixing it and equal to the identity near some point of
each component. -/
theorem exists_bijOn_near_collapsed {K : SimplicialComplex ℝ E}
    (hK : K.IsCombinatorialManifoldWithBoundary (m + 2)) {X : Set E}
    (hint : Disjoint X (plBoundary (m + 2) K.space)) (hcol : PolyhedronCollapses K.space X) :
    ∃ (D : SimplicialComplex ℝ E) (e : Finset E → E) (f : E → E), D.faces.Finite ∧
      D.space = K.space ∧ GluingSpines.fullSet D X = X ∧ IsCentreMap D e ∧
      IsPiecewiseAffineBijOn f K.space (derivedNhd D e X) ∧ EqOn f id X ∧
      ∀ x ∈ K.space, ∃ y ∈ connectedComponentIn K.space x, f =ᶠ[𝓝[K.space] y] id := by
  classical
  obtain ⟨S, L, hSf, hSs, hLX, hsteps⟩ := hcol
  have hLS : L.faces ⊆ S.faces := faces_subset_of_reflTransGen hsteps
  have hLf := hSf.subset hLS
  have hS : S.IsCombinatorialManifoldWithBoundary (m + 2) :=
    isCombinatorialManifoldWithBoundary_of_bijOn hK hSf
      (f := ContinuousAffineMap.id ℝ E) (.of_affine _ (by rw [hSs]; exact bijOn_id _))
  have hM := isPLManifoldSet_space hS
  rw [← hSs] at hint ⊢
  replace hint : Disjoint X (plBoundary (m + 1 + 1) S.space) := hint
  set A := plBoundary (m + 1 + 1) S.space
  have hXS : X ⊆ S.space := hLX ▸ biUnion_subset_biUnion_left hLS
  have hXc : IsCompact X :=
    hLX ▸ GluingSpines.isCompact_of_isCompactPolyhedron ⟨L, hLf, rfl⟩
  have hWc : IsCompact S.space :=
    GluingSpines.isCompact_of_isCompactPolyhedron ⟨S, hSf, rfl⟩
  have hAc : IsCompact A := by
    have he : A = ⋃ t ∈ {t ∈ S.faces | convexHull ℝ (t : Set E) ⊆ A},
        convexHull ℝ (t : Set E) := by
      refine subset_antisymm (fun x hx ↦ ?_) (iUnion₂_subset fun t ht ↦ ht.2)
      obtain ⟨t, ht, hxt, htA⟩ := exists_face_subset_plBoundary hSf hM hx
      exact mem_biUnion (x := t) ⟨ht, htA⟩ hxt
    rw [he]
    exact (hSf.subset fun t ht ↦ ht.1).isCompact_biUnion fun t _ ↦
      t.finite_toSet.isCompact_convexHull ℝ
  -- an open set around the boundary away from the subpolyhedron
  obtain ⟨N, O, hN, hO, hAN, hXO, hNO⟩ :=
    SeparatedNhds.of_isCompact_isCompact hAc hXc hint.symm
  obtain ⟨ε, hε, hpush⟩ := exists_collar_push hSf hAc subset_rfl hN hAN
  have hheight : ∀ t : ℝ, 0 ≤ t → IsHeight (m + 1) S.space A (A.indicator fun _ ↦ t) := fun t ht ↦
    ⟨fun x ↦ indicator_nonneg (fun _ _ ↦ ht) x, fun x hx ↦ indicator_of_notMem hx _,
      (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.const ℝ E t) _).congr
        fun x hx ↦ indicator_of_mem hx _⟩
  -- the collar
  obtain ⟨T, hTf, hTs, hST, hTcl⟩ := exists_raised_complex hS hε.le
  obtain ⟨g, hg, hgtop, -⟩ := hpush _ (hheight ε hε.le) fun x ↦ indicator_le_self'
    (fun _ _ ↦ hε.le) x
  rw [← hTs] at hg
  have hT : T.IsCombinatorialManifoldWithBoundary (m + 2) :=
    isCombinatorialManifoldWithBoundary_of_bijOn hS hTf hg
  let ι : E → E × ℝ := fun x ↦ (x, 0)
  have hι : Function.Injective ι := fun _ _ h ↦ (Prod.ext_iff.1 h).1
  have hint0 : Disjoint (atZero S).space (plBoundary (m + 2) T.space) := by
    rw [space_atZero, disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hb
    have hmem : (x, (0 : ℝ)) ∈ T.space := hb.1
    have hgb : g (x, 0) ∈ A := image_mem_plBoundary ⟨T, hTf, rfl⟩ hg hb
    have htopm : (g (x, 0), ε) ∈ T.space := by
      rw [hTs]
      exact ⟨hgb.1, hε.le, by rw [indicator_of_mem hgb]⟩
    have h := hg.bijOn.injOn htopm hmem (by
      have := hgtop _ hgb
      rwa [indicator_of_mem hgb] at this)
    exact hε.ne' (congrArg Prod.snd h)
  -- centres of the collar extending centres below
  obtain ⟨cS, hcS⟩ := GluingSpines.exists_isCentreMap S
  obtain ⟨c₀, hc₀⟩ := GluingSpines.exists_isCentreMap T
  let cT : Finset (E × ℝ) → E × ℝ := fun r ↦
    if r ∈ (atZero S).faces then ι (cS (r.image Prod.fst)) else c₀ r
  have hfst : ∀ s : Finset E, (s.image ι).image Prod.fst = s := fun s ↦ by
    rw [Finset.image_image, show Prod.fst ∘ ι = id from rfl, Finset.image_id]
  have hcT0 : ∀ s ∈ S.faces, cT (s.image ι) = ι (cS s) := fun s hs ↦ by
    simp only [cT]
    rw [if_pos (mem_atZero.2 ⟨s, hs, rfl⟩), hfst]
  have hcT : IsCentreMap T cT := fun r hr ↦ by
    by_cases h0 : r ∈ (atZero S).faces
    · obtain ⟨s, hs, rfl⟩ := mem_atZero.1 h0
      rw [hcT0 s hs]
      exact mem_openFace_image (LinearMap.inl ℝ E ℝ) (hcS s hs)
    · simpa only [cT, if_neg h0] using hc₀ r hr
  set D := derived T cT hcT
  have hDf : D.faces.Finite := finite_derived hTf
  have hDs : D.space = T.space := (isSubdivision_derived hcT).space_eq
  -- a low level
  obtain ⟨θ₀, hθ₀, hlevel⟩ := exists_derivedNhd_eq_raised hDf fun p hp ↦ (hTs ▸ hDs ▸ hp).2.1
  obtain ⟨e, he, hN0⟩ := hlevel (min θ₀ ε) (lt_min hθ₀ hε) (min_le_left _ _)
  set θ := min θ₀ ε with hθ
  have hθ0 : 0 ≤ θ := (lt_min hθ₀ hε).le
  have hV0 : derivedNhd D e {v | v.2 = 0} = derivedNhd D e (cT '' (atZero S).faces) := by
    refine derivedNhd_congr fun v hv ↦ ⟨fun h0 ↦ ?_, ?_⟩
    · obtain ⟨r, hr, rfl⟩ := singleton_mem_derived.1 hv
      have hmem : (cT r).1 ∈ S.space :=
        (hTs ▸ openFace_subset_space hr (hcT r hr) : cT r ∈ raised _ _).1
      have h1 : cT r ∈ (atZero S).space := by
        rw [space_atZero]
        exact ⟨_, hmem, Prod.ext rfl h0.symm⟩
      obtain ⟨u, hu, hru⟩ := exists_face_mem_openFace _ h1
      rw [face_eq_of_mem_openFace hr (hST hu) (hcT r hr) hru]
      exact mem_image_of_mem cT hu
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨s, hs, rfl⟩ := mem_atZero.1 hr
      rw [mem_ofPred_eq, hcT0 s hs]
  have hraised : derivedNhd D e (cT '' (atZero S).faces) =
      raised S.space (A.indicator fun _ ↦ θ) := by
    rw [← hV0, hN0, hDs, hTs]
    ext ⟨x, t⟩
    by_cases hx : x ∈ plBoundary (m + 1 + 1) S.space
    · simp only [A, raised, mem_ofPred_eq, indicator_of_mem hx]
      exact ⟨fun h ↦ ⟨h.1.1, h.1.2.1, h.2⟩,
        fun h ↦ ⟨⟨h.1, h.2.1, h.2.2.trans (min_le_right _ _)⟩, h.2.2⟩⟩
    · simp only [A, raised, mem_ofPred_eq, indicator_of_notMem hx]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.2.2.trans hθ0⟩⟩
  -- the push onto the low collar
  obtain ⟨gθ, hgθ, -, hgfix⟩ := hpush _ (hheight θ hθ0) fun x ↦
    (indicator_le_self' (fun _ _ ↦ hθ0) x).trans (min_le_right _ _)
  obtain ⟨R, hRf, hRs⟩ := isCompactPolyhedron_derivedNhd (T := D) (c := e)
    (V := cT '' (atZero S).faces) hDf
  rw [hraised] at hRs
  obtain ⟨q, hq, hqinv⟩ := exists_symm_space hRf (hRs ▸ hgθ)
  rw [hRs] at hq hqinv
  have hqfix : ∀ x ∈ S.space, x ∉ N → q x = ι x := fun x hx hxN ↦ by
    have hmem : ι x ∈ raised S.space (A.indicator fun _ ↦ θ) :=
      ⟨hx, le_rfl, indicator_nonneg (fun _ _ ↦ hθ0) x⟩
    have := hqinv.1 hmem
    rwa [show gθ (ι x) = x from hgfix x ⟨hx, hxN⟩] at this
  -- the vertices that stay
  set V : Set E := cS '' L.faces
  have hVX : V ⊆ X := by
    rintro _ ⟨r, hr, rfl⟩
    exact hLX ▸ L.convexHull_subset_space hr (openFace_subset_convexHull r (hcS r (hLS hr)))
  have hVT : cT '' (atZero L).faces = ι '' V := by
    ext p
    constructor
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨s, hs, rfl⟩ := mem_atZero.1 hr
      exact ⟨_, mem_image_of_mem cS hs, (hcT0 s (hLS hs)).symm⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨s.image ι, mem_atZero.2 ⟨s, hs, rfl⟩, hcT0 s (hLS hs)⟩
  have hVf : V.Finite := hLf.image cS
  have hGc : IsClosed (derivedNhd D e (ι '' V)ᶜ) :=
    (GluingSpines.isCompact_of_isCompactPolyhedron (isCompactPolyhedron_derivedNhd hDf)).isClosed
  have hdisj : Disjoint (ι '' V) (derivedNhd D e (ι '' V)ᶜ) := by
    rw [disjoint_left]
    rintro _ ⟨v, ⟨s, hs, rfl⟩, rfl⟩ hmem
    have hsing : {ι (cS s)} ∈ D.faces :=
      singleton_mem_derived.2 ⟨s.image ι, hST (mem_atZero.2 ⟨s, hLS hs, rfl⟩), hcT0 s (hLS hs)⟩
    exact (vertex_mem_derivedNhd_iff he hsing).1 hmem ⟨_, mem_image_of_mem cS hs, rfl⟩
  obtain ⟨δ, hδ, hthick⟩ := hdisj.exists_cthickenings ((hVf.image ι).isCompact) hGc
  set B := Metric.cthickening δ (ι '' V) ∩ T.space
  have hBoff : Disjoint B (derivedNhd D e (ι '' V)ᶜ) :=
    (hthick.mono inter_subset_left (Metric.self_subset_cthickening _))
  have hBsub : B ⊆ derivedNhd D e (ι '' V) := fun p hp ↦ by
    have h : p ∈ derivedNhd D e (ι '' V) ∪ derivedNhd D e (ι '' V)ᶜ :=
      (derivedNhd_union_compl he).symm ▸ (hDs.symm ▸ hp.2)
    exact h.resolve_right (disjoint_left.1 hBoff hp)
  -- the collapse
  obtain ⟨gc, hgc, hgcfix⟩ := exists_bijOn_collapses hT hcT he hST
    (hsteps.lift atZero fun _ _ h ↦ isElementaryCollapse_atZero h) hint0
    (Metric.isClosed_cthickening.inter
      (GluingSpines.isCompact_of_isCompactPolyhedron ⟨T, hTf, rfl⟩).isClosed)
    (by rw [hVT]; exact hBsub) (by rw [hVT]; exact hBoff)
  rw [hVT, hraised] at hgc
  -- back at height zero
  set DS := derived S cS hcS
  have hDS0 : (atZero DS).faces ⊆ D.faces := fun r hr ↦ by
    obtain ⟨x, hx, rfl⟩ := mem_atZero.1 hr
    obtain ⟨C, hC, hne, rfl⟩ := mem_derived.1 hx
    refine mem_derived.2 ⟨C.image (Finset.image ι), ⟨?_, ?_⟩, hne.image _, ?_⟩
    · simp only [Finset.forall_mem_image]
      exact fun s hs ↦ hST (mem_atZero.2 ⟨s, hC.1 s hs, rfl⟩)
    · simp only [Finset.forall_mem_image]
      exact fun s hs s' hs' ↦ (hC.2 s hs s' hs').imp
        (fun h ↦ Finset.image_subset_image h) fun h ↦ Finset.image_subset_image h
    · rw [Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun s hs ↦ hcT0 s (hC.1 s hs)
  have hstar : ∀ r ∈ D.faces, (∃ v ∈ V, (v, (0 : ℝ)) ∈ r) → r ∈ (atZero DS).faces := by
    rintro r hr ⟨v, ⟨l, hl, rfl⟩, hvr⟩
    obtain ⟨C, hC, hne, rfl⟩ := mem_derived.1 hr
    obtain ⟨l', hl', hle⟩ := Finset.mem_image.1 hvr
    have hlT := hST (mem_atZero.2 ⟨l, hLS hl, rfl⟩)
    obtain rfl : l' = l.image ι := hcT.injOn (hC.1 l' hl') hlT (hle.trans (hcT0 l (hLS hl)).symm)
    have hall : ∀ t ∈ C, t ∈ (atZero S).faces := fun t ht ↦ by
      rcases hC.2 t ht _ hl' with h | h
      · exact (atZero S).down_closed (mem_atZero.2 ⟨l, hLS hl, rfl⟩) h
          (T.nonempty_of_mem_faces (hC.1 t ht))
      · refine (hTcl t (hC.1 t ht)).resolve_right fun hA ↦ ?_
        obtain ⟨w, hw⟩ := L.nonempty_of_mem_faces hl
        exact disjoint_left.1 hint (hLX ▸ L.convexHull_subset_space hl (subset_convexHull ℝ _ hw))
          (hA _ (subset_convexHull ℝ _ (h (Finset.mem_image_of_mem ι hw))))
    choose! σ hσ hσt using fun t ht ↦ mem_atZero.1 (hall t ht)
    refine mem_atZero.2 ⟨(C.image σ).image cS, mem_derived.2 ⟨C.image σ, ⟨?_, ?_⟩,
      hne.image σ, rfl⟩, ?_⟩
    · simpa only [Finset.forall_mem_image] using hσ
    · simp only [Finset.forall_mem_image]
      intro t ht t' ht'
      refine (hC.2 t ht t' ht').imp (fun h ↦ ?_) fun h ↦ ?_
      · rwa [← hσt t ht, ← hσt t' ht', Finset.image_subset_image_iff hι] at h
      · rwa [← hσt t ht, ← hσt t' ht', Finset.image_subset_image_iff hι] at h
    · rw [Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun t ht ↦
        (hcT0 _ (hσ t ht)).symm.trans (congrArg cT (hσt t ht))
  set eS : Finset E → E := fun s ↦ (e (s.image ι)).1
  obtain ⟨heS, hNS⟩ := derivedNhd_atZero he hDS0 hstar
  rw [hNS] at hgc
  replace heS : IsCentreMap DS eS := heS
  have hfstbij : IsPiecewiseAffineBijOn Prod.fst (ι '' derivedNhd DS eS V)
      (derivedNhd DS eS V) :=
    .of_affine (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap
      ⟨by rintro _ ⟨y, hy, rfl⟩; exact hy,
        by rintro _ ⟨y, -, rfl⟩ _ ⟨y', -, rfl⟩ h; exact congrArg ι h,
        fun y hy ↦ ⟨ι y, mem_image_of_mem ι hy, rfl⟩⟩
  have hf := (hfstbij.comp hgc).comp hq
  have hface : ∀ r ∈ S.faces, cS r ∈ X → r ∈ L.faces := fun r hr hrX ↦ by
    rw [← hLX] at hrX
    obtain ⟨u, hu, hru⟩ := exists_face_mem_openFace L hrX
    exact face_eq_of_mem_openFace hr (hLS hu) (hcS r hr) hru ▸ hu
  have hVeq : derivedNhd DS eS V = derivedNhd DS eS X := derivedNhd_congr fun v hv ↦ by
    obtain ⟨r, hr, rfl⟩ := singleton_mem_derived.1 hv
    exact ⟨fun h ↦ hVX h, fun h ↦ mem_image_of_mem cS (hface r hr h)⟩
  have hfull : GluingSpines.fullSet DS X = X := by
    refine subset_antisymm (iUnion₂_subset fun t ht ↦ ?_) fun x hx ↦ ?_
    · obtain ⟨C, hC, hne, rfl⟩ := mem_derived.1 ht.1
      obtain ⟨top, htop, hle⟩ := hC.exists_top hne
      have htopL := hface top (hC.1 top htop) (ht.2 (Finset.mem_image_of_mem cS htop))
      refine (convexHull_min ?_ (convex_convexHull ℝ _)).trans
        ((L.convexHull_subset_space htopL).trans hLX.subset)
      rintro _ hz
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hz
      exact convexHull_mono (Finset.coe_subset.2 (hle s hs))
        (openFace_subset_convexHull s (hcS s (hC.1 s hs)))
    · rw [← hLX] at hx
      obtain ⟨u, hu, hxu⟩ := exists_face_mem_openFace L hx
      obtain ⟨C, hC, hne, hCu, hxC⟩ := exists_chain_mem_convexHull hcS (hLS hu) hxu
      refine mem_iUnion₂.2 ⟨C.image cS, ⟨mem_derived.2 ⟨C, hC, hne, rfl⟩, ?_⟩, hxC⟩
      intro z hz
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hz
      exact hLX ▸ L.convexHull_subset_space hu (convexHull_mono (Finset.coe_subset.2 (hCu s hs))
        (openFace_subset_convexHull s (hcS s (hC.1 s hs))))
  have hXN : ∀ x ∈ X, x ∉ N := fun x hx h ↦ disjoint_left.1 hNO h (hXO hx)
  have hfix : ∀ x ∈ S.space, x ∉ N → ι x ∈ (atZero L).space ∪ B →
      ((Prod.fst ∘ gc) ∘ q) x = x := fun x hx hxN hxB ↦ by
    simp only [Function.comp_apply]
    rw [hqfix x hx hxN, show gc (ι x) = ι x from hgcfix hxB]
  refine ⟨DS, eS, _, finite_derived hSf, (isSubdivision_derived hcS).space_eq, hfull, heS,
    hVeq ▸ hf, fun x hx ↦ hfix x (hXS hx) (hXN x hx) (.inl ?_), fun x hx ↦ ?_⟩
  · rw [space_atZero]
    exact mem_image_of_mem _ (hLX.symm ▸ hx)
  -- the point of the neighbourhood lies in the star-shaped cell of a vertex that stays
  set f := (Prod.fst ∘ gc) ∘ q
  obtain ⟨p, hp, hpinv⟩ := exists_symm_space hSf hf
  obtain ⟨v, hv, hfxv⟩ := mem_iUnion₂.1 (hf.bijOn.mapsTo hx)
  obtain ⟨l, hl, rfl⟩ := hv
  have hvf : {cS l} ∈ DS.faces := singleton_mem_derived.2 ⟨l, hLS hl, rfl⟩
  have hcell : dualCell DS eS {cS l} ⊆ derivedNhd DS eS V :=
    subset_biUnion_of_mem (u := fun w ↦ dualCell DS eS {w}) (mem_image_of_mem cS hl)
  have hvX : cS l ∈ X := hVX (mem_image_of_mem cS hl)
  have hfv : f (cS l) = cS l := hfix _ (hXS hvX) (hXN _ hvX) (.inl (by
    rw [space_atZero]; exact mem_image_of_mem _ (hLX.symm ▸ hvX)))
  refine ⟨cS l, ?_, ?_⟩
  · have hpre := ((starConvex_dualCell (c := eS) hvf).isPathConnected
      (centre_mem_dualCell hvf)).isConnected.isPreconnected.image p
      (hp.isPiecewiseAffineOn.1.mono hcell)
    have hsub : p '' dualCell DS eS {cS l} ⊆ S.space :=
      (image_mono hcell).trans hp.bijOn.mapsTo.image_subset
    have hxmem : x ∈ p '' dualCell DS eS {cS l} := ⟨f x, hfxv, hpinv.1 hx⟩
    refine hpre.subset_connectedComponentIn hxmem hsub ⟨cS l, ?_, ?_⟩
    · have h := centre_mem_dualCell (c := eS) hvf
      rwa [heS.apply_singleton hvf] at h
    · simpa only [hfv] using hpinv.1 (hXS hvX)
  · have hU : O ∩ ι ⁻¹' Metric.thickening δ (ι '' V) ∈ 𝓝[S.space] (cS l) :=
      mem_nhdsWithin_of_mem_nhds (((hO.inter
        (Metric.isOpen_thickening.preimage (by fun_prop))).mem_nhds ⟨hXO hvX,
          Metric.self_subset_thickening hδ _ (mem_image_of_mem ι (mem_image_of_mem cS hl))⟩))
    filter_upwards [hU, self_mem_nhdsWithin] with y hy hyS
    exact hfix y hyS (fun h ↦ disjoint_left.1 hNO h hy.1) (.inr
      ⟨Metric.thickening_subset_cthickening δ _ hy.2, hTs ▸
        ⟨hyS, le_rfl, indicator_nonneg (fun _ _ ↦ hε.le) y⟩⟩)

end HandleCalculus
