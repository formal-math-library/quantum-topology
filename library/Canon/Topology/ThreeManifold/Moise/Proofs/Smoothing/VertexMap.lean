import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.Weights
import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.Suspension
import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.Sides
import Canon.Topology.ThreeManifold.Moise.Proofs.PLHomeomorphism

/-!
# Vertex maps for a triangulated 3-manifold

A complex mapped bijectively onto a 3-manifold with boundary, continuously on each face and so
that a compact set meets the images of finitely many faces, carries barycentric weights.  Each of
its vertices has piecewise affine coordinates on the closed star with values in the closed
half-space.  A locally finite subdivision on whose faces all these coordinates are affine and the
barycentric coordinates keep their order has vertex maps, sided for the sign which is zero at the
boundary vertices and positive at the others.

## Main results

* `Manifold3.exists_weights`
* `Manifold3.exists_vertexMaps`
-/

noncomputable section

open Set Filter Topology Function
open Geometry (SimplicialComplex)
open Canon

namespace Manifold3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}
  {M : Type*} [TopologicalSpace M] {f : E → M}

/-- On a face a barycentric coordinate is an affine function. -/
theorem exists_affineMap_eq_bary {s : Finset E} (hs : s ∈ K.faces) (v : E) :
    ∃ a : E →ᵃ[ℝ] ℝ, EqOn (bary K v) a (convexHull ℝ (s : Set E)) := by
  classical
  obtain ⟨c, hc⟩ := SimplicialComplex.exists_affineMap_weights K hs
  set a : E →ᵃ[ℝ] ℝ := (Finsupp.lapply v : (E →₀ ℝ) →ₗ[ℝ] ℝ).toAffineMap.comp c
  refine ⟨a, fun x hx => ?_⟩
  obtain ⟨h0, h1, h2, h3⟩ := bary_spec hs hx
  have hau : ∀ u ∈ s, a u = if u = v then 1 else 0 := fun u hu => by
    have h := hc (Finsupp.single u 1) (subset_convexHull ℝ _ (Finset.mem_image_of_mem _ hu))
    rw [SimplicialComplex.weightedSum_single, one_smul] at h
    simp [a, h, Finsupp.single_apply]
  conv_rhs => rw [← h3, SimplicialComplex.affineMap_apply_sum_smul a s _ h2]
  rw [Finset.sum_congr rfl fun u hu => by rw [hau u hu, mul_ite, mul_one, mul_zero],
    Finset.sum_ite_eq']
  split_ifs with h
  exacts [rfl, h1 v h]

/-- On a face a barycentric coordinate is continuous. -/
theorem continuousOn_bary {s : Finset E} (hs : s ∈ K.faces) (v : E) :
    ContinuousOn (bary K v) (convexHull ℝ (s : Set E)) := by
  obtain ⟨a, ha⟩ := exists_affineMap_eq_bary hs v
  exact (a.continuousOn_convexHull_finset s).congr ha

/-- When a compact set meets the images of finitely many faces, the complex is star finite. -/
theorem isStarFinite_of_finite_meet
    (hfin : ∀ C : Set M, IsCompact C →
      {s ∈ K.faces | (f '' convexHull ℝ (s : Set E) ∩ C).Nonempty}.Finite) : K.IsStarFinite :=
  fun v _ => (hfin {f v} isCompact_singleton).subset fun _ hs =>
    ⟨hs.1, f v, mem_image_of_mem f (subset_convexHull ℝ _ hs.2), rfl⟩

/-- A σ-compact space meets countably many faces. -/
theorem countable_faces [SigmaCompactSpace M]
    (hfin : ∀ C : Set M, IsCompact C →
      {s ∈ K.faces | (f '' convexHull ℝ (s : Set E) ∩ C).Nonempty}.Finite) :
    K.faces.Countable := by
  refine Set.Countable.mono (fun s hs => ?_) (countable_iUnion fun n =>
    (hfin _ (isCompact_compactCovering M n)).countable)
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
  obtain ⟨n, hn⟩ := exists_mem_compactCovering (f v)
  exact mem_iUnion.2 ⟨n, hs, f v, mem_image_of_mem f (subset_convexHull ℝ _ hv), hn⟩

/-- A subdivision is again continuous on each face and met by compact sets finitely often. -/
theorem finite_meet_of_isSubdivisionOf {R : SimplicialComplex ℝ E} (hR : R.IsSubdivisionOf K)
    (hfin : ∀ C : Set M, IsCompact C →
      {s ∈ K.faces | (f '' convexHull ℝ (s : Set E) ∩ C).Nonempty}.Finite)
    {C : Set M} (hC : IsCompact C) :
    {σ ∈ R.faces | (f '' convexHull ℝ (σ : Set E) ∩ C).Nonempty}.Finite := by
  refine ((hfin C hC).biUnion fun s hs => hR.2.2 s hs.1).subset ?_
  rintro σ ⟨hσ, p, ⟨x, hx, rfl⟩, hxC⟩
  obtain ⟨s, hs, hσs⟩ := hR.2.1 σ hσ
  exact mem_iUnion₂.2 ⟨s, ⟨hs, f x, mem_image_of_mem f (hσs hx), hxC⟩, hσ, hσs⟩

variable [T2Space M] [LocallyCompactSpace M]

/-- The images of the faces form a locally finite family of closed sets covering the space, and
the inverse map is continuous on each. -/
theorem continuous_comp_invFunOn {Y : Type*} [TopologicalSpace Y] (hbij : BijOn f K.space univ)
    (hcont : ∀ s ∈ K.faces, ContinuousOn f (convexHull ℝ (s : Set E)))
    (hfin : ∀ C : Set M, IsCompact C →
      {s ∈ K.faces | (f '' convexHull ℝ (s : Set E) ∩ C).Nonempty}.Finite)
    {φ : E → Y} (hφ : ∀ s ∈ K.faces, ContinuousOn φ (convexHull ℝ (s : Set E))) :
    Continuous fun p => φ (invFunOn f K.space p) := by
  set g := invFunOn f K.space
  have hgf : ∀ x ∈ K.space, g (f x) = x := fun x hx => hbij.injOn.leftInvOn_invFunOn hx
  have hlf : LocallyFinite fun s : K.faces => f '' convexHull ℝ ((s : Finset E) : Set E) := by
    intro p
    obtain ⟨C, hC, hCp⟩ := exists_compact_mem_nhds p
    refine ⟨C, hCp, Set.Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn⟩
    exact (hfin C hC).subset (by rintro _ ⟨s, hs, rfl⟩; exact ⟨s.2, hs⟩)
  refine hlf.continuous ?_ (fun s => ?_) fun s => ?_
  · refine eq_univ_of_forall fun p => ?_
    obtain ⟨x, hx, rfl⟩ := hbij.surjOn (mem_univ p)
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    exact mem_iUnion.2 ⟨⟨s, hs⟩, x, hxs, rfl⟩
  · exact ((s.1.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).image_of_continuousOn
      (hcont s s.2)).isClosed
  · have hsub := K.convexHull_subset_space s.2
    have hmaps : MapsTo g (f '' convexHull ℝ ((s : Finset E) : Set E))
        (convexHull ℝ ((s : Finset E) : Set E)) := by
      rintro _ ⟨x, hx, rfl⟩
      rwa [hgf x (hsub hx)]
    refine (hφ s s.2).comp (continuousOn_iff_isClosed.2 fun A hA => ?_) hmaps
    have hcpt := (s.1.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).inter_right hA
    refine ⟨_, (hcpt.image_of_continuousOn ((hcont s s.2).mono inter_subset_left)).isClosed, ?_⟩
    ext p
    constructor
    · rintro ⟨hp, x, hx, rfl⟩
      rw [mem_preimage, hgf x (hsub hx)] at hp
      exact ⟨⟨x, ⟨hx, hp⟩, rfl⟩, x, hx, rfl⟩
    · rintro ⟨⟨x, ⟨hx, hxA⟩, rfl⟩, hp⟩
      exact ⟨show g (f x) ∈ A from (hgf x (hsub hx)).symm ▸ hxA, hp⟩

/-- The barycentric coordinates of a complex mapped onto a space are weights on the space. -/
theorem exists_weights (hbij : BijOn f K.space univ)
    (hcont : ∀ s ∈ K.faces, ContinuousOn f (convexHull ℝ (s : Set E)))
    (hfin : ∀ C : Set M, IsCompact C →
      {s ∈ K.faces | (f '' convexHull ℝ (s : Set E) ∩ C).Nonempty}.Finite) :
    ∃ W : Weights M E, W.faces = K.faces ∧
      ∀ v, ∀ x ∈ K.space, W.weight v (f x) = bary K v x := by
  classical
  set g := invFunOn f K.space
  have hgf : ∀ x ∈ K.space, g (f x) = x := fun x hx => hbij.injOn.leftInvOn_invFunOn hx
  have hfg : ∀ p, f (g p) = p := fun p => invFunOn_eq (hbij.surjOn (mem_univ p))
  have hg : ∀ p, g p ∈ K.space := fun p => invFunOn_mem (hbij.surjOn (mem_univ p))
  choose car hcar hgcar using fun p => exists_face_mem_openFace K (hg p)
  have hmem : ∀ {v p}, v ∈ car p ↔ 0 < bary K v (g p) := fun {v p} =>
    (bary_pos_iff (hcar p) (hgcar p) v).symm
  have hconv : ∀ p, g p ∈ convexHull ℝ (car p : Set E) := fun p =>
    openFace_subset_convexHull _ (hgcar p)
  have hsum : ∀ p, ∑ v ∈ car p, bary K v (g p) • v = g p := fun p =>
    (bary_spec (hcar p) (hconv p)).2.2.2
  let W : Weights M E :=
    { faces := K.faces
      nonempty := fun s hs => K.nonempty_of_mem_faces hs
      mono := fun s hs t hts ht => K.down_closed hs hts ht
      weight := fun v p => bary K v (g p)
      continuous_weight := fun v =>
        continuous_comp_invFunOn hbij hcont hfin fun s hs => continuousOn_bary hs v
      weight_nonneg := fun v p => (bary_spec (hcar p) (hconv p)).1 v
      carrier := car
      mem_carrier := hmem
      carrier_mem := hcar
      sum_carrier := fun p => (bary_spec (hcar p) (hconv p)).2.2.1
      eq_of_weight := fun p q h => by
        have hpq : car p = car q := by
          ext v
          rw [hmem, hmem, h v]
        rw [← hfg p, ← hfg q, ← hsum p, ← hsum q, hpq]
        exact congrArg f (Finset.sum_congr rfl fun v _ => by rw [h v])
      exists_point := fun s hs w hw hw₁ => by
        refine ⟨f (∑ u ∈ s, w u • u), fun v => ?_⟩
        rw [hgf _ (K.convexHull_subset_space hs (Finset.mem_convexHull'.2 ⟨w, hw, hw₁, rfl⟩)),
          bary_eq hs hw hw₁]
        simp [Set.indicator_apply]
      finite_star := fun v => by
        by_cases hv : {v} ∈ K.faces
        · exact isStarFinite_of_finite_meet hfin v hv
        · refine finite_empty.subset ?_
          rintro s ⟨hs, hvs⟩
          exact hv (K.down_closed hs (Finset.singleton_subset_iff.2 hvs)
            (Finset.singleton_nonempty v))
      isCompact_face := fun s hs => by
        have h : {p | car p ⊆ s} = f '' convexHull ℝ (s : Set E) := by
          ext p
          refine ⟨fun hp => ⟨g p, convexHull_mono (Finset.coe_subset.2 hp) (hconv p), hfg p⟩, ?_⟩
          rintro ⟨x, hx, rfl⟩ v hv
          rw [hmem, hgf x (K.convexHull_subset_space hs hx)] at hv
          by_contra hvs
          exact hv.ne' ((bary_spec hs hx).2.1 v hvs)
        exact h ▸ (s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).image_of_continuousOn
          (hcont s hs) }
  exact ⟨W, rfl, fun v x hx => congrArg (bary K v) (hgf x hx)⟩

/-- A vertex of a triangulated 3-manifold with boundary has piecewise affine coordinates on its
closed star in the closed half-space, on the bounding plane exactly at the points which the
shrinking to half towards the vertex sends to the boundary; and an open simplex at the vertex
with a boundary point consists of boundary points. -/
theorem exists_starCoordinates (hbij : BijOn f K.space univ)
    (hcont : ∀ s ∈ K.faces, ContinuousOn f (convexHull ℝ (s : Set E)))
    (hfin : ∀ C : Set M, IsCompact C →
      {s ∈ K.faces | (f '' convexHull ℝ (s : Set E) ∩ C).Nonempty}.Finite)
    (hman : ∀ p : M, ∃ e : OpenPartialHomeomorph M (EuclideanHalfSpace 3), p ∈ e.source)
    {v : E} (hv : {v} ∈ K.faces) :
    ∃ c : E → EuclideanSpace ℝ (Fin 3),
      (∀ s ∈ K.faces, v ∈ s → IsPiecewiseAffineOn c (convexHull ℝ (s : Set E))) ∧
        InjOn c (⋃ s ∈ {s ∈ K.faces | v ∈ s}, convexHull ℝ (s : Set E)) ∧
        (∀ s ∈ K.faces, v ∈ s → ∀ x ∈ convexHull ℝ (s : Set E), 0 ≤ c x 0 ∧
          (c x 0 = 0 ↔ f (v + (1 / 2 : ℝ) • (x - v)) ∈ manifoldBoundary 3 M)) ∧
        ∀ r ∈ K.faces, v ∈ r → ∀ x ∈ openFace r, ∀ y ∈ openFace r,
          f x ∈ manifoldBoundary 3 M → f y ∈ manifoldBoundary 3 M := by
  classical
  set B := {s ∈ K.faces | v ∈ s}
  have hB : B.Finite := isStarFinite_of_finite_meet hfin v hv
  set E₀ : Submodule ℝ E := Submodule.span ℝ (⋃ s ∈ B, (s : Set E))
  have hE₀ : FiniteDimensional ℝ E₀ :=
    Module.Finite.span_of_finite ℝ (hB.biUnion fun s _ => s.finite_toSet)
  obtain ⟨R, hR⟩ := Submodule.ClosedComplemented.of_finiteDimensional E₀
  have hRval : ∀ x ∈ E₀, (R x : E) = x := fun x hx => congrArg Subtype.val (hR ⟨x, hx⟩)
  have hBE : ∀ s ∈ B, convexHull ℝ (s : Set E) ⊆ E₀ := fun s hs =>
    convexHull_min (fun x hx => Submodule.subset_span (mem_biUnion hs hx)) E₀.convex
  let K' : SimplicialComplex ℝ E :=
    { faces := {t ∈ K.faces | ∃ s ∈ B, t ⊆ s}
      isRelLowerSet_faces := fun t ht => ⟨(K.isRelLowerSet_faces ht.1).1, fun u hut hu =>
        ⟨(K.isRelLowerSet_faces ht.1).2 hut hu, ht.2.imp fun s hs => ⟨hs.1, hut.trans hs.2⟩⟩⟩
      indep := fun ht => K.indep ht.1
      inter_subset_convexHull := fun ht hu => K.inter_subset_convexHull ht.1 hu.1 }
  have hK' : K'.faces.Finite := (hB.biUnion fun s _ => s.powerset.finite_toSet).subset
    fun t ⟨_, s, hs, hts⟩ => mem_iUnion₂.2 ⟨s, hs, Finset.mem_powerset.2 hts⟩
  have hK'sp : ∀ x ∈ K'.space, x ∈ E₀ ∧ x ∈ K.space := fun x hx => by
    obtain ⟨t, ⟨ht, s, hs, hts⟩, hxt⟩ := SimplicialComplex.mem_space_iff.1 hx
    exact ⟨hBE s hs (convexHull_mono (Finset.coe_subset.2 hts) hxt),
      K.convexHull_subset_space ht hxt⟩
  have hinj : InjOn (R : E →ₗ[ℝ] E₀) K'.space := fun x hx y hy h => by
    have h' := congrArg Subtype.val h
    simpa [hRval x (hK'sp x hx).1, hRval y (hK'sp y hy).1] using h'
  set S := K'.imageOfInjOn (R : E →ₗ[ℝ] E₀) hinj
  have hS : S.faces.Finite := K'.finite_faces_imageOfInjOn _ hinj hK'
  have hSsp : ∀ a ∈ S.space, (a : E) ∈ K'.space := fun a ha => by
    rw [K'.space_imageOfInjOn] at ha
    obtain ⟨x, hx, rfl⟩ := ha
    rwa [ContinuousLinearMap.coe_coe, hRval x (hK'sp x hx).1]
  have hRS : ∀ x ∈ K'.space, R x ∈ S.space := fun x hx =>
    (K'.space_imageOfInjOn _ hinj).symm ▸ mem_image_of_mem _ hx
  -- the two kinds of barycentric coordinates agree
  have hbary : ∀ a ∈ S.space, bary S (R v) a = bary K v (a : E) := fun a ha => by
    obtain ⟨t, ⟨ht, s, hs, hts⟩, hat⟩ := SimplicialComplex.mem_space_iff.1 (hSsp a ha)
    obtain ⟨h0, -, h2, h3⟩ := bary_spec hs.1 (convexHull_mono (Finset.coe_subset.2 hts) hat)
    have hsK' : s ∈ K'.faces := ⟨hs.1, s, hs, subset_rfl⟩
    have hsR : InjOn R (s : Set E) := hinj.mono fun y hy =>
      K'.convexHull_subset_space hsK' (subset_convexHull ℝ _ hy)
    have hinv : ∀ u ∈ s, ((R u : E₀) : E) = u := fun u hu =>
      hRval u (hBE s hs (subset_convexHull ℝ _ hu))
    let w : E₀ → ℝ := fun z => bary K (z : E) (a : E)
    have hwu : ∀ u ∈ s, w (R u) = bary K u (a : E) := fun u hu => by simp only [w, hinv u hu]
    have hw1 : ∑ z ∈ s.image R, w z = 1 := by
      rw [Finset.sum_image hsR, Finset.sum_congr rfl hwu, h2]
    have hwa : ∑ z ∈ s.image R, w z • z = a := by
      rw [Finset.sum_image hsR, Finset.sum_congr rfl fun u hu => by rw [hwu u hu, ← map_smul],
        ← map_sum, h3]
      exact hR a
    have hsS : s.image R ∈ S.faces := ⟨s, hsK', rfl⟩
    have h := bary_eq hsS (w := w) (fun z _ => h0 _) hw1 (R v)
    rw [hwa, if_pos (Finset.mem_image_of_mem R hs.2)] at h
    rw [h, hwu v hs.2]
  -- the open star is carried onto an open part of the manifold
  set g := invFunOn f K.space
  have hgf : ∀ x ∈ K.space, g (f x) = x := fun x hx => hbij.injOn.leftInvOn_invFunOn hx
  have hfg : ∀ p, f (g p) = p := fun p => invFunOn_eq (hbij.surjOn (mem_univ p))
  have hg : ∀ p, g p ∈ K.space := fun p => invFunOn_mem (hbij.surjOn (mem_univ p))
  have hβ : Continuous fun p => bary K v (g p) :=
    continuous_comp_invFunOn hbij hcont hfin fun s hs => continuousOn_bary hs v
  have hgK' : ∀ p, 0 < bary K v (g p) → g p ∈ K'.space := fun p hp => by
    obtain ⟨r, hr, hgr⟩ := exists_face_mem_openFace K (hg p)
    exact K'.convexHull_subset_space ⟨hr, r, ⟨hr, (bary_pos_iff hr hgr v).1 hp⟩, subset_rfl⟩
      (openFace_subset_convexHull _ hgr)
  have hfS : Continuous fun a : S.space => f (a : E) := by
    have hon : ContinuousOn f (⋃ t : K'.faces, convexHull ℝ ((t : Finset E) : Set E)) := by
      have := hK'.to_subtype
      exact (locallyFinite_of_finite _).continuousOn_iUnion
        (fun t => t.1.finite_toSet.isClosed_convexHull ℝ) fun t => hcont t t.2.1
    refine hon.comp_continuous (continuous_subtype_val.comp continuous_subtype_val) fun a => ?_
    obtain ⟨t, ht, hat⟩ := SimplicialComplex.mem_space_iff.1 (hSsp a a.2)
    exact mem_iUnion.2 ⟨⟨t, ht⟩, hat⟩
  have hproj : ∀ a : S.space, 0 < bary S (R v) (a : E₀) →
      ∃ e : OpenPartialHomeomorph S.space M, a ∈ e.source ∧ e a = f (a : E) := by
    intro a ha
    let U : Set S.space := {b | 0 < bary S (R v) (b : E₀)}
    let U' : Set M := {p | 0 < bary K v (g p)}
    have hgb : ∀ b : S.space, g (f (b : E)) = b := fun b =>
      hgf _ (hK'sp _ (hSsp b b.2)).2
    refine Exists.elim (exists_openPartialHomeomorph_of_inverse (U := U) (U' := U')
      (isOpen_lt continuous_const (continuous_bary hS _)) (isOpen_lt continuous_const hβ)
      (fun b => ⟨f (b.1 : E), show 0 < bary K v (g _) by
        rw [hgb, ← hbary b.1 b.1.2]; exact b.2⟩)
      (fun p => ⟨⟨R (g p.1), hRS _ (hgK' p.1 p.2)⟩, show 0 < bary S (R v) (R (g p.1)) by
        rw [hbary _ (hRS _ (hgK' p.1 p.2)), hRval _ (hK'sp _ (hgK' p.1 p.2)).1]; exact p.2⟩)
      ((hfS.comp continuous_subtype_val).subtype_mk _) ?_ (fun b => ?_) (fun p => ?_)
      ⟨a, show a ∈ U from ha⟩) fun e he => ⟨e, he.1.superset ha, he.2 ⟨a, ha⟩⟩
    · exact (Continuous.subtype_mk ((continuous_comp_invFunOn hbij hcont hfin fun s _ =>
        R.continuous.continuousOn).comp continuous_subtype_val) _).subtype_mk _
    · exact Subtype.ext (Subtype.ext (by
        show R (g (f (b.1 : E))) = b.1
        rw [hgb]
        exact hR b.1))
    · exact Subtype.ext (by
        show f ((R (g p.1) : E₀) : E) = p.1
        rw [hRval _ (hK'sp _ (hgK' p.1 p.2)).1, hfg])
  have hman' : ∀ a : S.space, 0 < bary S (R v) (a : E₀) →
      ∃ e : OpenPartialHomeomorph S.space (EuclideanHalfSpace 3), a ∈ e.source := fun a ha => by
    obtain ⟨e, hae, -⟩ := hproj a ha
    obtain ⟨c, hc⟩ := hman (e a)
    exact ⟨e.trans c, hae, hc⟩
  have hbdry : ∀ a : S.space, 0 < bary S (R v) (a : E₀) →
      (a ∈ manifoldBoundary 3 S.space ↔ f (a : E) ∈ manifoldBoundary 3 M) := fun a ha => by
    obtain ⟨e, hae, hea⟩ := hproj a ha
    rw [OpenPartialHomeomorph.mem_manifoldBoundary_iff e hae, hea]
  have hcone : ∀ r ∈ S.faces, ∃ t ∈ S.faces, r ⊆ t ∧ R v ∈ t := by
    rintro _ ⟨r, ⟨-, s, hs, hrs⟩, rfl⟩
    exact ⟨_, ⟨s, ⟨hs.1, s, hs, subset_rfl⟩, rfl⟩, Finset.image_subset_image hrs,
      Finset.mem_image_of_mem R hs.2⟩
  have hvS : ({R v} : Finset E₀) ∈ S.faces :=
    ⟨{v}, ⟨hv, {v}, ⟨hv, Finset.mem_singleton_self v⟩, subset_rfl⟩, Finset.image_singleton R v⟩
  obtain ⟨c, hc, hcinj, hcsign⟩ := exists_injOn_closedStar hS hcone hvS hman'
  have hstar : ∀ s ∈ B, convexHull ℝ (s : Set E) ⊆ K'.space := fun s hs =>
    K'.convexHull_subset_space ⟨hs.1, s, hs, subset_rfl⟩
  refine ⟨c ∘ R, fun s hs hvs => hc.comp
    (isPiecewiseAffineOn_continuousAffineMap R.toContinuousAffineMap _)
    fun x hx => hRS x (hstar s ⟨hs, hvs⟩ hx), fun x hx y hy h => ?_, fun s hs hvs x hx => ?_,
    fun r hr hvr x hx y hy => ?_⟩
  · have hsub : (⋃ s ∈ B, convexHull ℝ (s : Set E)) ⊆ K'.space := iUnion₂_subset hstar
    exact hinj (hsub hx) (hsub hy) (hcinj (hRS x (hsub hx)) (hRS y (hsub hy)) h)
  · have hvs' := subset_convexHull ℝ (s : Set E) (Finset.mem_coe.2 hvs)
    have hxE : (R x : E) = x := hRval x (hBE s ⟨hs, hvs⟩ hx)
    have hvE : (R v : E) = v := hRval v (hBE s ⟨hs, hvs⟩ hvs')
    have hxS := hRS x (hstar s ⟨hs, hvs⟩ hx)
    obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.1 hxS
    have hle := (bary_spec ht hxt).1 (R v)
    obtain ⟨hb, hb'⟩ := ray_mem_space hcone hxS (c := 1 / 2) (by norm_num) (by linarith)
    set b : S.space := ⟨_, hb⟩
    have hval : ((b : E₀) : E) = v + (1 / 2 : ℝ) • (x - v) := by simp [b, hxE, hvE]
    obtain ⟨h1, h2⟩ := hcsign (R x) hxS b rfl
    refine ⟨h1, h2.trans ?_⟩
    rw [hbdry b (show 0 < bary S (R v) (b : E₀) by simp only [b]; linarith), hval]
  · have hrB : r ∈ B := ⟨hr, hvr⟩
    have hrR : InjOn R (r : Set E) := hinj.mono fun z hz =>
      hstar r hrB (subset_convexHull ℝ _ hz)
    have hrS : r.image R ∈ S.faces := ⟨r, ⟨hr, r, hrB, subset_rfl⟩, rfl⟩
    -- the open simplex carried into the finite dimensional subspace
    have key : ∀ z ∈ openFace r, ∃ a : S.space, (a : E₀) ∈ openFace (r.image R) ∧
        (a ∈ manifoldBoundary 3 S.space ↔ f z ∈ manifoldBoundary 3 M) := by
      intro z hz
      have hzr := openFace_subset_convexHull r hz
      have hzE : (R z : E) = z := hRval z (hBE r hrB hzr)
      have hzR : R z ∈ openFace (r.image R) := by
        obtain ⟨w, hw, hw1, hwz⟩ := id hz
        have hinv : ∀ u ∈ r, ((R u : E₀) : E) = u := fun u hu =>
          hRval u (hBE r hrB (subset_convexHull ℝ _ hu))
        refine ⟨fun p => w (p : E), fun p hp => ?_, ?_, ?_⟩
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hp
          simp only [hinv u hu]
          exact hw u hu
        · rw [Finset.sum_image hrR, Finset.sum_congr rfl fun u hu => by rw [hinv u hu], hw1]
        · rw [Finset.sum_image hrR, ← hwz, map_sum]
          exact Finset.sum_congr rfl fun u hu => by simp only [hinv u hu, map_smul]
      refine ⟨⟨R z, hRS z (hstar r hrB hzr)⟩, hzR, ?_⟩
      rw [hbdry ⟨R z, _⟩ ((bary_pos_iff hrS hzR _).2 (Finset.mem_image_of_mem R hvr))]
      simp only [hzE]
    obtain ⟨a, ha, ha'⟩ := key x hx
    obtain ⟨b, hb, hb'⟩ := key y hy
    rw [← ha', ← hb']
    exact mem_manifoldBoundary_of_openFace hS hcone hman' hrS (Finset.mem_image_of_mem R hvr) ha hb

/-- A triangulation of a 3-manifold with boundary has a locally finite subdivision with vertex
maps, and signs of the vertices sided for them which vanish at a point's vertices exactly when
the point is on the boundary. -/
theorem exists_vertexMaps [SigmaCompactSpace M] (hbij : BijOn f K.space univ)
    (hcont : ∀ s ∈ K.faces, ContinuousOn f (convexHull ℝ (s : Set E)))
    (hfin : ∀ C : Set M, IsCompact C →
      {s ∈ K.faces | (f '' convexHull ℝ (s : Set E) ∩ C).Nonempty}.Finite)
    (hman : ∀ p : M, ∃ e : OpenPartialHomeomorph M (EuclideanHalfSpace 3), p ∈ e.source) :
    ∃ (R : SimplicialComplex ℝ E) (W : Weights M E) (P : VertexMaps W) (side : E → SignType),
      R.IsSubdivisionOf K ∧ W.faces = R.faces ∧
      (∀ u, ∀ x ∈ R.space, W.weight u (f x) = bary R u x) ∧
      P.IsSided side ∧ (∀ u, 0 ≤ side u) ∧
      ∀ p, (∀ u ∈ W.carrier p, side u = 0) ↔ p ∈ manifoldBoundary 3 M := by
  classical
  have hK := isStarFinite_of_finite_meet hfin
  choose! c hc hcinj hcsign hchom using fun v (hv : {v} ∈ K.faces) =>
    exists_starCoordinates hbij hcont hfin hman hv
  have hvs : ∀ s ∈ K.faces, ∀ v ∈ s, {v} ∈ K.faces := fun s hs v hv =>
    K.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  -- on each face the walls between the pieces on which the coordinates of its vertices are affine
  have hdata : ∀ s ∈ K.faces, ∃ H : Set (E →ᵃ[ℝ] ℝ), H.Finite ∧ ∀ v ∈ s, ∀ σ : Finset E,
      σ.Nonempty → convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (s : Set E) →
      (∀ ℓ ∈ H, (∀ x ∈ convexHull ℝ (σ : Set E), 0 ≤ ℓ x) ∨
        (∀ x ∈ convexHull ℝ (σ : Set E), ℓ x ≤ 0)) →
      ∃ a : E →ᴬ[ℝ] EuclideanSpace ℝ (Fin 3), EqOn (c v) a (convexHull ℝ (σ : Set E)) := by
    intro s hs
    choose P hP hPcov hPaff using fun v : s =>
      (hc v (hvs s hs v v.2) s hs v.2).exists_polyhedral_cover (convex_convexHull ℝ _)
        (s.finite_toSet.isCompact_convexHull (𝕜 := ℝ))
    refine ⟨⋃ v : s, ⋃ Q ∈ P v,
        ((↑) : (E →ᴬ[ℝ] ℝ) → E →ᵃ[ℝ] ℝ) '' (Q : Set (E →ᴬ[ℝ] ℝ)),
      finite_iUnion fun v => (hP v).biUnion fun Q _ => Q.finite_toSet.image _,
      fun v hv σ hσ hσs hsign => ?_⟩
    obtain ⟨Q, hQ, hcQ⟩ := hPcov ⟨v, hv⟩ _
      (hσs (openFace_subset_convexHull σ (SimplicialComplex.mean_mem_openFace hσ)))
    obtain ⟨a, ha⟩ := hPaff ⟨v, hv⟩ Q hQ
    refine ⟨a, fun z hz => ha ⟨hσs hz, fun ℓ hℓ => ?_⟩⟩
    rcases SimplicialComplex.sign_eq_zero_or_eq_of_weakSign hσ (hsign _
      (mem_iUnion.2 ⟨⟨v, hv⟩, mem_iUnion₂.2 ⟨Q, hQ, mem_image_of_mem _ hℓ⟩⟩)) hz with h | h
    · exact (sign_eq_zero_iff.1 h).ge
    · exact not_lt.1 fun hlt => (sign_eq_neg_one_iff.1 (h.symm.trans (sign_neg hlt))).not_ge
        (hcQ ℓ hℓ)
  choose! H hH hgood using hdata
  -- and the differences of the barycentric coordinates
  choose! A hA using fun (s : Finset E) (hs : s ∈ K.faces) =>
    (fun u : E => exists_affineMap_eq_bary hs u)
  let H' : Finset E → Set (E →ᵃ[ℝ] ℝ) := fun s =>
    H s ∪ (fun q : E × E => A s q.1 - A s q.2) '' ((s : Set E) ×ˢ (s : Set E))
  obtain ⟨R, -, hR, hsign⟩ :=
    SimplicialComplex.exists_subdivision_sign_locallyFinite K hK (countable_faces hfin) H'
      fun s hs => (hH s hs).union ((s.finite_toSet.prod s.finite_toSet).image _)
  have hbijR : BijOn f R.space univ := hR.1.symm ▸ hbij
  have hcontR : ∀ σ ∈ R.faces, ContinuousOn f (convexHull ℝ (σ : Set E)) := fun σ hσ => by
    obtain ⟨s, hs, hσs⟩ := hR.2.1 σ hσ
    exact (hcont s hs).mono hσs
  obtain ⟨W, hWf, hWw⟩ := exists_weights hbijR hcontR fun C hC =>
    finite_meet_of_isSubdivisionOf hR hfin hC
  -- a vertex of the given complex for each point of its space
  have hvtx : ∀ u : E, ∃ v, u ∈ K.space → ∃ r ∈ K.faces, u ∈ openFace r ∧ v ∈ r := fun u => by
    by_cases hu : u ∈ K.space
    · obtain ⟨r, hr, hur⟩ := exists_face_mem_openFace K hu
      obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hr
      exact ⟨v, fun _ => ⟨r, hr, hur, hv⟩⟩
    · exact ⟨u, fun h => absurd h hu⟩
  choose vtx hvtx using hvtx
  let side : E → SignType := fun u => if f u ∈ manifoldBoundary 3 M then 0 else 1
  have hside : ∀ u, side u = 0 ↔ f u ∈ manifoldBoundary 3 M := fun u => by
    by_cases h : f u ∈ manifoldBoundary 3 M <;> simp [side, h]
  -- a boundary point puts its closed simplex on the boundary
  have hclosed : ∀ r ∈ K.faces, ∀ x ∈ openFace r, f x ∈ manifoldBoundary 3 M →
      ∀ y ∈ convexHull ℝ (r : Set E), f y ∈ manifoldBoundary 3 M := by
    intro r hr x hx hxb y hy
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hr
    have hopen : openFace r ⊆ f ⁻¹' manifoldBoundary 3 M := fun z hz =>
      hchom v (hvs r hr v hv) r hr hv x hx z hz hxb
    have hcl : IsClosed (convexHull ℝ (r : Set E) ∩ f ⁻¹' manifoldBoundary 3 M) :=
      (hcont r hr).preimage_isClosed_of_isClosed (r.finite_toSet.isClosed_convexHull ℝ)
        isClosed_manifoldBoundary
    refine (closure_minimal (subset_inter (openFace_subset_convexHull r) hopen) hcl
      (mem_closure_iff.2 fun O hO hyO => ?_ : y ∈ closure (openFace r))).2
    obtain ⟨z, hz, hzO⟩ := exists_mem_openFace_inter hy hO hyO
    exact ⟨z, hzO, hz⟩
  -- on a simplex of the subdivision the simplices carrying its vertices are nested
  have hcarrier : ∀ σ ∈ R.faces, ∀ u ∈ σ,
      ∃ r ∈ K.faces, u ∈ openFace r ∧ vtx u ∈ r := fun σ hσ u hu =>
    hvtx u (hR.1 ▸ R.convexHull_subset_space hσ (subset_convexHull ℝ _ hu))
  have hnested : ∀ σ ∈ R.faces, ∀ u ∈ σ, ∀ u' ∈ σ, ∀ r ∈ K.faces, ∀ r' ∈ K.faces,
      u ∈ openFace r → u' ∈ openFace r' → r ⊆ r' ∨ r' ⊆ r := by
    intro σ hσ u hu u' hu' r hr r' hr' hur hur'
    obtain ⟨s, hs, hσs⟩ := hR.2.1 σ hσ
    by_contra hne
    simp only [not_or, Finset.not_subset] at hne
    obtain ⟨⟨a, har, har'⟩, b, hbr', hbr⟩ := hne
    have has : a ∈ s := face_subset_of_mem hr hs hur (hσs (subset_convexHull ℝ _ hu)) har
    have hbs : b ∈ s := face_subset_of_mem hr' hs hur' (hσs (subset_convexHull ℝ _ hu')) hbr'
    have hval : ∀ z ∈ σ, (A s a - A s b) z = bary K a z - bary K b z := fun z hz => by
      have hzs := hσs (subset_convexHull ℝ _ (Finset.mem_coe.2 hz))
      simp [hA s hs a hzs, hA s hs b hzs]
    have hu1 : 0 < bary K a u := (bary_pos_iff hr hur a).2 har
    have hu2 : bary K b u = 0 := (bary_spec hr (openFace_subset_convexHull _ hur)).2.1 b hbr
    have hu3 : 0 < bary K b u' := (bary_pos_iff hr' hur' b).2 hbr'
    have hu4 : bary K a u' = 0 := (bary_spec hr' (openFace_subset_convexHull _ hur')).2.1 a har'
    rcases hsign σ hσ s hs hσs _ (Or.inr ⟨(a, b), ⟨has, hbs⟩, rfl⟩) with h | h
    · have := h u' (subset_convexHull ℝ _ hu')
      rw [hval u' hu'] at this
      linarith
    · have := h u (subset_convexHull ℝ _ hu)
      rw [hval u hu] at this
      linarith
  -- on the open star the map is the coordinate map of the chosen vertex
  have key : ∀ u, ∀ p ∈ W.openStar {u}, ∃ x : E, x ∈ R.space ∧ f x = p ∧
      (x ∈ ⋃ s ∈ {s ∈ K.faces | vtx u ∈ s}, convexHull ℝ (s : Set E)) ∧
      {vtx u} ∈ K.faces ∧
      W.linearMapAt (fun y => c (vtx u) y) u p = c (vtx u) x := by
    intro u p hp
    obtain ⟨x, hx, rfl⟩ := hbijR.surjOn (mem_univ p)
    obtain ⟨σ, hσ, hxσ⟩ := exists_face_mem_openFace R hx
    have hcar : W.carrier (f x) = σ := by
      ext y
      rw [W.mem_carrier, hWw y x hx, bary_pos_iff hσ hxσ]
    have huσ : u ∈ σ := hcar ▸ hp (Finset.mem_singleton_self u)
    obtain ⟨s, hs, hσs⟩ := hR.2.1 σ hσ
    have hus : u ∈ convexHull ℝ (s : Set E) := hσs (subset_convexHull ℝ _ huσ)
    obtain ⟨r, hr, hur, hvr⟩ := hvtx u (K.convexHull_subset_space hs hus)
    have hv : vtx u ∈ s := face_subset_of_mem hr hs hur hus hvr
    obtain ⟨a, ha⟩ := hgood s hs (vtx u) hv σ (R.nonempty_of_mem_faces hσ) hσs
      fun ℓ hℓ => hsign σ hσ s hs hσs ℓ (Or.inl hℓ)
    obtain ⟨-, -, h2, h3⟩ := bary_spec hσ (openFace_subset_convexHull σ hxσ)
    refine ⟨x, hx, rfl, mem_iUnion₂.2 ⟨s, ⟨hs, hv⟩, hσs (openFace_subset_convexHull σ hxσ)⟩,
      hvs s hs _ hv, ?_⟩
    rw [Weights.linearMapAt_eq_carrier _ hp, hcar, ha (openFace_subset_convexHull σ hxσ)]
    conv_rhs => rw [← h3, affine_sum_smul a h2]
    exact Finset.sum_congr rfl fun y hy => by rw [hWw y x hx, ha (subset_convexHull ℝ _ hy)]
  have hinjP : ∀ u, InjOn (W.linearMapAt (fun y => c (vtx u) y) u) (W.openStar {u}) := by
    intro u p hp q hq h
    obtain ⟨x, -, rfl, hxB, hvK, hx'⟩ := key u p hp
    obtain ⟨x', -, rfl, hxB', -, hx''⟩ := key u q hq
    rw [hx', hx''] at h
    exact congrArg f (hcinj _ hvK hxB hxB' h)
  refine ⟨R, W, ⟨fun u y => c (vtx u) y, hinjP⟩, side, hR, hWf, hWw,
    ⟨fun s _ => Or.inl fun u _ => ?_, fun σ hσ u hu hu0 y hy => ?_⟩, fun u => ?_, fun p => ?_⟩
  · simp only [side]
    split_ifs <;> decide
  · rw [hWf] at hσ
    obtain ⟨r, hr, hur, hvr⟩ := hcarrier σ hσ u hu
    obtain ⟨r', hr', hyr', -⟩ := hcarrier σ hσ y hy
    have hub : f u ∈ manifoldBoundary 3 M := (hside u).1 hu0
    set v := vtx u
    have hvK : {v} ∈ K.faces := hvs r hr v hvr
    obtain ⟨s, hs, hσs⟩ := hR.2.1 σ hσ
    have hvs' : v ∈ s := face_subset_of_mem hr hs hur (hσs (subset_convexHull ℝ _ hu)) hvr
    obtain ⟨hc0, hc0'⟩ := hcsign v hvK s hs hvs' y (hσs (subset_convexHull ℝ _ hy))
    have hyr := openFace_subset_convexHull r' hyr'
    by_cases hyb : f y ∈ manifoldBoundary 3 M
    · -- the larger of the two simplices is on the boundary
      have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have hmid : f (v + (1 / 2 : ℝ) • (y - v)) ∈ manifoldBoundary 3 M := by
        rcases hnested σ hσ u hu y hy r hr r' hr' hur hyr' with hsub | hsub
        · exact hclosed r' hr' y hyr' hyb _ ((convex_convexHull ℝ _).add_smul_sub_mem
            (subset_convexHull ℝ _ (hsub hvr)) hyr hhalf)
        · exact hclosed r hr u hur hub _ ((convex_convexHull ℝ _).add_smul_sub_mem
            (subset_convexHull ℝ _ hvr) (convexHull_mono (Finset.coe_subset.2 hsub) hyr) hhalf)
      show SignType.sign (c v y 0) = side y
      rw [hc0'.2 hmid, sign_zero, (hside y).2 hyb]
    · have hne : c v y 0 ≠ 0 := fun h0 => by
        rcases hnested σ hσ u hu y hy r hr r' hr' hur hyr' with hsub | hsub
        · have hmid : v + (1 / 2 : ℝ) • (y - v) ∈ openFace r' := by
            have := combo_mem_openFace (subset_convexHull ℝ _ (hsub hvr)) hyr'
              (l := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
            convert this using 1
            simp only [smul_sub, sub_smul, one_smul]
            abel
          exact hyb (hclosed r' hr' _ hmid (hc0'.1 h0) y hyr)
        · exact hyb (hclosed r hr u hur hub y (convexHull_mono (Finset.coe_subset.2 hsub) hyr))
      show SignType.sign (c v y 0) = side y
      rw [sign_pos (hc0.lt_of_ne' hne), show side y = 1 from if_neg hyb]
  · simp only [side]
    split_ifs <;> decide
  · obtain ⟨x, hx, rfl⟩ := hbijR.surjOn (mem_univ p)
    obtain ⟨σ, hσ, hxσ⟩ := exists_face_mem_openFace R hx
    have hcar : W.carrier (f x) = σ := by
      ext y
      rw [W.mem_carrier, hWw y x hx, bary_pos_iff hσ hxσ]
    simp only [hcar, hside]
    have hxσ' := openFace_subset_convexHull σ hxσ
    refine ⟨fun hall => ?_, fun hxb u hu => ?_⟩
    · -- the largest of the simplices carrying the vertices contains them all
      choose! rc hrc hurc hvrc using hcarrier σ hσ
      obtain ⟨u, hu, humax⟩ := Finset.exists_max_image σ (fun u => (rc u).card)
        (R.nonempty_of_mem_faces hσ)
      refine hclosed (rc u) (hrc u hu) u (hurc u hu) (hall u hu) x
        (convexHull_min (fun u' hu' => ?_) (convex_convexHull ℝ _) hxσ')
      refine convexHull_mono (Finset.coe_subset.2 ?_) (openFace_subset_convexHull _ (hurc u' hu'))
      rcases hnested σ hσ u' hu' u hu _ (hrc u' hu') _ (hrc u hu) (hurc u' hu') (hurc u hu) with
        h | h
      · exact h
      · rw [Finset.eq_of_subset_of_card_le h (humax u' hu')]
    · obtain ⟨s, hs, hσs⟩ := hR.2.1 σ hσ
      obtain ⟨r, hr, hxr⟩ := exists_face_mem_openFace K (hR.1 ▸ hx)
      exact hclosed r hr x hxr hxb u (convexHull_subset_of_openFace_mem hs hr
        ((subset_convexHull ℝ _).trans hσs) hxσ (openFace_subset_convexHull _ hxr)
        (subset_convexHull ℝ _ hu))

end Manifold3
