/-
Links of vertices in pairs of polyhedra, and local pairs from flat charts.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Cells.LocalLinks
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.Cones
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.SphereBase
import Canon.Lemmas.HandleCalculus.Collapse.Image

/-!
# Link pairs

A point of the link of a vertex belongs to the link in a subcomplex exactly when its ray enters the
subcomplex.  So the pair formed by the links of a vertex in a complex and in a subcomplex depends
only on the germs of the two spaces, and at a point with a chart in which the subcomplex is a cone
in the hyperplane it is the boundary of the cube with its part in that cone.

## Main results

* `HandleCalculus.mem_space_link_iff_rayIn`: the subcomplex is seen by rays.
* `HandleCalculus.exists_linkPair_bijOn`: invariance of link pairs.
* `HandleCalculus.exists_linkPair_model`: link pairs at points with flat charts.
-/

noncomputable section

open Set Filter Topology Geometry Geometry.SimplicialComplex Canon Canon.Ends

namespace HandleCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The ray from `v` through `b` runs inside `S` near `v`. -/
def RayIn (v : E) (S : Set E) (b : E) : Prop :=
  ∀ᶠ c : ℝ in 𝓝[>] 0, v + c • (b - v) ∈ S

/-- The rays that enter a set depend only on its germ. -/
theorem rayIn_congr {v : E} {S S' : Set E} (h : ∀ᶠ y in 𝓝 v, y ∈ S ↔ y ∈ S') (b : E) :
    RayIn v S b ↔ RayIn v S' b := by
  have hc : Tendsto (fun c : ℝ ↦ v + c • (b - v)) (𝓝[>] 0) (𝓝 v) :=
    ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' (0 : ℝ) v
      (by simp)).mono_left nhdsWithin_le_nhds
  exact eventually_congr (hc.eventually h)

/-- Points on the same ray enter a set together. -/
theorem rayIn_iff_of_ray {v b b' : E} {t : ℝ} (ht : 0 < t) (he : b - v = t • (b' - v))
    (S : Set E) : RayIn v S b ↔ RayIn v S b' := by
  have key : ∀ {a a' : E} {r : ℝ}, 0 < r → a - v = r • (a' - v) → RayIn v S a' → RayIn v S a :=
    fun {a a' r} hr hea h ↦ by
      have hm : Tendsto (fun c : ℝ ↦ c * r) (𝓝[>] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (((continuous_id.mul continuous_const).tendsto' (0 : ℝ) 0 (by simp)).mono_left
            nhdsWithin_le_nhds)
          (eventually_mem_nhdsWithin.mono fun c hc ↦ mul_pos (mem_Ioi.1 hc) hr)
      filter_upwards [hm.eventually h] with c hc
      rwa [hea, smul_smul]
  exact ⟨key (inv_pos.2 ht) (by rw [he, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]), key ht he⟩

/-- A subcomplex has a smaller space. -/
theorem space_mono {A L : SimplicialComplex ℝ E} (hA : A.faces ⊆ L.faces) : A.space ⊆ L.space :=
  fun _ hy ↦
  let ⟨_, hs, hys⟩ := mem_space_iff.1 hy
  L.convexHull_subset_space (hA hs) hys

variable [DecidableEq E]

/-- The link in a subcomplex is a subcomplex of the link. -/
theorem faces_link_subset {A L : SimplicialComplex ℝ E} (hA : A.faces ⊆ L.faces) (s : Finset E) :
    (A.link s).faces ⊆ (L.link s).faces :=
  fun _ ht ↦ ⟨hA ht.1, ht.2.1, hA ht.2.2⟩

omit [DecidableEq E] in
/-- A face whose open face meets the space of a subcomplex belongs to it. -/
theorem mem_faces_of_openFace {A L : SimplicialComplex ℝ E} (hA : A.faces ⊆ L.faces)
    {s : Finset E} (hs : s ∈ L.faces) {x : E} (hx : x ∈ openFace s) (hxA : x ∈ A.space) :
    s ∈ A.faces := by
  obtain ⟨r, hr, hxr⟩ := exists_face_mem_openFace A hxA
  exact face_eq_of_mem_openFace (hA hr) hs hxr hx ▸ hr

/-- A point of the link is in the link of a subcomplex exactly when its ray enters the
subcomplex. -/
theorem mem_space_link_iff_rayIn {A L : SimplicialComplex ℝ E} (hA : A.faces ⊆ L.faces) {v : E}
    (hv : {v} ∈ A.faces) {b : E} (hb : b ∈ (L.link {v}).space) :
    b ∈ (A.link {v}).space ↔ RayIn v A.space b := by
  refine ⟨fun hbA ↦ ?_, fun h ↦ ?_⟩
  · rw [GluingSpines.space_link_eq_baseSet] at hbA
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with c hc
    exact starComplex_space_subset (add_smul_mem_starComplex hbA ⟨hc.1.le, hc.2⟩).1
  obtain ⟨c, hcA, hc⟩ := (Eventually.and h (Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))).exists
  obtain ⟨hp, hbary⟩ := add_smul_mem_starComplex
    (GluingSpines.space_link_eq_baseSet.subset hb) ⟨hc.1.le, hc.2.le⟩
  obtain ⟨r, hr, hpr⟩ := exists_face_mem_openFace A hcA
  have hvr : v ∈ r := (bary_pos_iff (hA hr) hpr v).1 (by rw [hbary]; linarith [hc.2])
  have hne : v + c • (b - v) ≠ v := fun h' ↦ by
    have : b - v = 0 := (smul_eq_zero.1 (by simpa using h')).resolve_left hc.1.ne'
    exact (isRadialBase_space_link (hA hv)).1 (sub_eq_zero.1 this ▸ hb)
  obtain ⟨t, ht, hm⟩ := exists_mem_link_of_bary_pos hcA ((bary_pos_iff hr hpr v).2 hvr) hne
  have hsub : (A.link {v}).space ⊆ (L.link {v}).space := space_mono (faces_link_subset hA {v})
  have he := (isRadialBase_space_link (hA hv)).2 b hb _ (hsub hm) (t * c) (mul_pos ht hc.1)
    (by rw [add_sub_cancel_left, add_sub_cancel_left, smul_smul])
  exact he ▸ hm

/-- A map of the link along rays of points of the same open face carries the link of a subcomplex
onto the points whose rays enter it. -/
theorem image_link_of_ray {A L : SimplicialComplex ℝ E} (hA : A.faces ⊆ L.faces) {v : E}
    (hv : {v} ∈ A.faces) {B : Set E} {q : E → E} (hq : BijOn q (L.link {v}).space B)
    (hray : ∀ s ∈ (L.link {v}).faces, ∀ x ∈ openFace s,
      ∃ x' ∈ openFace s, ∃ t : ℝ, 0 < t ∧ q x - v = t • (x' - v)) :
    q '' (A.link {v}).space = {b ∈ B | RayIn v A.space b} := by
  have hiff : ∀ x ∈ (L.link {v}).space,
      (x ∈ (A.link {v}).space ↔ RayIn v A.space (q x)) := fun x hx ↦ by
    obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace _ hx
    obtain ⟨x', hx', t, ht, he⟩ := hray s hs x hxs
    rw [rayIn_iff_of_ray ht he,
      ← mem_space_link_iff_rayIn hA hv (openFace_subset_space hs hx')]
    exact ⟨fun h ↦ openFace_subset_space
        (mem_faces_of_openFace (faces_link_subset hA {v}) hs hxs h) hx',
      fun h ↦ openFace_subset_space
        (mem_faces_of_openFace (faces_link_subset hA {v}) hs hx' h) hxs⟩
  have hsub : (A.link {v}).space ⊆ (L.link {v}).space := space_mono (faces_link_subset hA {v})
  ext b
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hq.mapsTo (hsub hx), (hiff x (hsub hx)).1 hx⟩
  · rintro ⟨hb, hr⟩
    obtain ⟨x, hx, rfl⟩ := hq.surjOn hb
    exact ⟨x, (hiff x hx).2 hr, rfl⟩

variable [FiniteDimensional ℝ E]

/-- Two finite complexes with the same space near a common vertex, and subcomplexes of theirs
with the same space there, have piecewise-linearly homeomorphic pairs of links. -/
theorem exists_linkPair_bijOn {A L M K : SimplicialComplex ℝ E} (hL : L.faces.Finite)
    (hK : K.faces.Finite) (hA : A.faces ⊆ L.faces) (hM : M.faces ⊆ K.faces) {v : E}
    (hvA : {v} ∈ A.faces) (hvM : {v} ∈ M.faces)
    (hLK : ∀ᶠ y in 𝓝 v, y ∈ L.space ↔ y ∈ K.space)
    (hAM : ∀ᶠ y in 𝓝 v, y ∈ A.space ↔ y ∈ M.space) :
    ∃ q : E → E, IsPiecewiseAffineBijOn q (L.link {v}).space (K.link {v}).space ∧
      q '' (A.link {v}).space = (M.link {v}).space := by
  obtain ⟨q, hq, hray⟩ := exists_link_bijOn_ray hK hL (hM hvM) (hA hvA)
    (hLK.mono fun y hy ↦ hy.symm)
  refine ⟨q, hq, ?_⟩
  rw [image_link_of_ray hA hvA hq.bijOn hray]
  ext b
  refine ⟨fun ⟨hb, hr⟩ ↦ (mem_space_link_iff_rayIn hM hvM hb).2 ((rayIn_congr hAM b).1 hr),
    fun hb ↦ ?_⟩
  have hb' : b ∈ (K.link {v}).space := space_mono (faces_link_subset hM {v}) hb
  exact ⟨hb', (rayIn_congr hAM b).2 ((mem_space_link_iff_rayIn hM hvM hb').1 hb)⟩

/-- Near the centre of a cube in which a subcomplex is a cone in the hyperplane, the pair of links
at the centre is the boundary of the cube with its part in the cone. -/
theorem exists_linkPair_cube {A L : SimplicialComplex ℝ (Fin 4 → ℝ)} (hL : L.faces.Finite)
    (hA : A.faces ⊆ L.faces) (h0 : {0} ∈ A.faces) {C : Set (Fin 3 → ℝ)}
    (hC : ∀ r : ℝ, 0 < r → ∀ q, r • q ∈ C ↔ q ∈ C)
    (hLn : ∀ᶠ y in 𝓝 (0 : Fin 4 → ℝ), y ∈ L.space)
    (hAn : ∀ᶠ y in 𝓝 (0 : Fin 4 → ℝ), y ∈ A.space ↔ y ∈ Shadow.flat C) :
    ∃ q : (Fin 4 → ℝ) → Fin 4 → ℝ,
      IsPiecewiseAffineBijOn q (L.link {0}).space (Metric.sphere 0 1) ∧
        q '' (A.link {0}).space = Shadow.flat C ∩ Metric.sphere 0 1 := by
  have h0L := hA h0
  obtain ⟨U, hU, h0U, hst⟩ :=
    exists_star_nhds hL h0L (x := (0 : Fin 4 → ℝ)) (by rw [openFace_singleton]; rfl)
  obtain ⟨q, hq, hray⟩ := exists_bijOn_cone_inter_sphere_ray (R := univ) convex_univ
    (fun _ _ _ _ ↦ mem_univ _) (finite_link hL {0}) (isRadialBase_space_link h0L)
    (subset_univ _) fun y _ hy0 ↦ by
    have ht : Tendsto (fun t : ℝ ↦ t • y) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_id.smul continuous_const).tendsto' (0 : ℝ) 0 (by simp)).mono_left
        nhdsWithin_le_nhds
    obtain ⟨t, ⟨htL, htU⟩, ht0⟩ :=
      ((ht.eventually (hLn.and (hU.mem_nhds h0U))).and self_mem_nhdsWithin).exists
    obtain ⟨s, hs, hsub, hys⟩ := hst _ ⟨htL, htU⟩
    obtain ⟨u, hu, hm⟩ := exists_mem_link_of_bary_pos htL
      ((bary_pos_iff hs hys 0).2 (Finset.singleton_subset_iff.1 hsub))
      (smul_ne_zero (mem_Ioi.1 ht0).ne' hy0)
    rw [sub_zero, zero_add, smul_smul] at hm
    exact ⟨u * t, mul_pos hu ht0, hm⟩
  rw [univ_inter] at hq
  refine ⟨q, hq, ?_⟩
  rw [image_link_of_ray hA h0 hq.bijOn fun s hs x hx ↦ by simpa using hray s hs x hx]
  ext b
  have hb : ∀ c : ℝ, 0 < c → (c • b ∈ Shadow.flat C ↔ b ∈ Shadow.flat C) := fun c hc ↦ by
    have hi : (Fin.init (c • b) : Fin 3 → ℝ) = c • Fin.init b := rfl
    simp only [Shadow.flat, mem_ofPred_eq, hi, hC c hc, Pi.smul_apply, smul_eq_mul,
      mul_eq_zero, hc.ne', false_or]
  have hflat : RayIn 0 (Shadow.flat C) b ↔ b ∈ Shadow.flat C := by
    simp only [RayIn, sub_zero, zero_add]
    exact ⟨fun h ↦ let ⟨c, hc, hc0⟩ := (h.and self_mem_nhdsWithin).exists; (hb c hc0).1 hc,
      fun h ↦ eventually_mem_nhdsWithin.mono fun c hc ↦ (hb c hc).2 h⟩
  simp only [mem_ofPred_eq, mem_inter_iff, rayIn_congr hAn b, hflat]
  exact and_comm

/-- **Link pairs at points with flat charts.**  Let `x` have a chart of `W` in which `X` is the
model `m` in the hyperplane.  In any complex whose space is `W` near `x` and any subcomplex whose
space is `X` near `x`, with `x` a vertex of both, the pair of links at `x` is the boundary of the
cube with its part in the cone of the model. -/
theorem exists_linkPair_model {W X : Set E} {x : E} {m C : Set (Fin 3 → ℝ)}
    (h : Shadow.IsLocalModel X W m x) (hXW : X ⊆ W) (hm : Shadow.ModelCone C m)
    (h0m : (0 : Fin 3 → ℝ) ∈ m) (hmp : IsCompactPolyhedron m)
    {M K : SimplicialComplex ℝ E} (hK : K.faces.Finite) (hM : M.faces ⊆ K.faces)
    (hxM : {x} ∈ M.faces) (hKW : ∀ᶠ y in 𝓝 x, y ∈ K.space ↔ y ∈ W)
    (hMX : ∀ᶠ y in 𝓝 x, y ∈ M.space ↔ y ∈ X) :
    ∃ q : E → Fin 4 → ℝ, IsPiecewiseAffineBijOn q (K.link {x}).space (Metric.sphere 0 1) ∧
      q '' (M.link {x}).space = Shadow.flat C ∩ Metric.sphere 0 1 := by
  classical
  obtain ⟨g, ⟨hgi, T, hT, -, T₁, hT₁, hT₁T, haff⟩, hg0, hgW, hgn, hgX⟩ := h
  set cube := Icc (-1 : Fin 4 → ℝ) 1 with hcube
  -- the model, in the hyperplane, as a union of simplices
  obtain ⟨Tm, hTm, hTms⟩ := hmp
  let S : Set (Finset (Fin 4 → ℝ)) :=
    insert {0} ((fun s ↦ s.image Shadow.hyperplane) '' Tm.faces)
  have hS : S.Finite := (hTm.image _).insert _
  obtain ⟨L, hL, hLsub, -, hfull⟩ := exists_subdivision hT₁ ∅ hS
  have hLs : L.space = cube := hLsub.space_eq.trans (hT₁T.trans hT)
  have hflatm : ⋃ t ∈ (fun s ↦ s.image Shadow.hyperplane) '' Tm.faces,
      convexHull ℝ (t : Set (Fin 4 → ℝ)) = Shadow.hyperplane '' m := by
    rw [biUnion_image, ← hTms, SimplicialComplex.space, image_iUnion₂]
    refine iUnion₂_congr fun s _ ↦ ?_
    rw [Finset.coe_image, AffineMap.image_convexHull]
  have hhyp : Shadow.hyperplane '' m = Shadow.flat C ∩ cube := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hq' := hm.subset_cube hq
      have hi : (Fin.init (Shadow.hyperplane q) : Fin 3 → ℝ) = q := by
        ext i
        fin_cases i <;> simp [Shadow.hyperplane_apply, Fin.init]
      refine ⟨⟨by simp [Shadow.hyperplane_apply], hi.symm ▸ (hm.mem_iff q hq').1 hq⟩, ?_⟩
      simp only [hcube, mem_Icc, Pi.le_def, Fin.forall_fin_succ, Shadow.hyperplane_apply] at hq' ⊢
      simpa using hq'
    · rintro ⟨⟨h3, hp⟩, hpc⟩
      have hi : Fin.init p ∈ Icc (-1 : Fin 3 → ℝ) 1 := ⟨fun i ↦ hpc.1 _, fun i ↦ hpc.2 _⟩
      refine ⟨Fin.init p, (hm.mem_iff _ hi).2 hp, ?_⟩
      rw [Shadow.hyperplane_apply]
      ext i
      fin_cases i <;> simp [h3, Fin.init]
  have h0c : (0 : Fin 4 → ℝ) ∈ cube := by simp [hcube]
  have h0f : (0 : Fin 4 → ℝ) ∈ Shadow.hyperplane '' m :=
    ⟨0, h0m, by ext i; fin_cases i <;> simp [Shadow.hyperplane_apply]⟩
  have h0L : {0} ∈ L.faces := by
    obtain ⟨s, hs, h0s⟩ := exists_face_mem_openFace L (hLs.symm ▸ h0c)
    have h1 : convexHull ℝ (s : Set (Fin 4 → ℝ)) ⊆ {0} := by
      simpa using hfull {{0}} (singleton_subset_iff.2 (mem_insert _ _)) s hs
        (.inr ⟨0, h0s, by simp⟩)
    rwa [← Finset.Nonempty.subset_singleton_iff (L.nonempty_of_mem_faces hs) |>.1 fun u hu ↦
      Finset.mem_singleton.2 (h1 (subset_convexHull ℝ _ hu))]
  let A : SimplicialComplex ℝ (Fin 4 → ℝ) :=
    { faces := {s ∈ L.faces | convexHull ℝ (s : Set (Fin 4 → ℝ)) ⊆ Shadow.hyperplane '' m}
      indep := fun hs ↦ L.indep hs.1
      isRelLowerSet_faces := fun s hs ↦ ⟨L.nonempty_of_mem_faces hs.1, fun t hts ht ↦
        ⟨L.down_closed hs.1 hts ht, (convexHull_mono (Finset.coe_subset.2 hts)).trans hs.2⟩⟩
      inter_subset_convexHull := fun hs ht ↦ L.inter_subset_convexHull hs.1 ht.1 }
  have hAL : A.faces ⊆ L.faces := fun s hs ↦ hs.1
  have hAs : A.space = Shadow.hyperplane '' m := by
    refine Subset.antisymm (fun p hp ↦ ?_) fun p hp ↦ ?_
    · obtain ⟨s, hs, hps⟩ := mem_space_iff.1 hp
      exact hs.2 hps
    · obtain ⟨s, hs, hps⟩ := exists_face_mem_openFace L
        (hLs.symm ▸ (hhyp.subset hp).2)
      have := hfull _ (subset_insert _ _) s hs (.inr ⟨p, hps, hflatm.symm ▸ hp⟩)
      exact A.convexHull_subset_space (show s ∈ A.faces from ⟨hs, hflatm ▸ this⟩)
        (openFace_subset_convexHull s hps)
  have h0A : {0} ∈ A.faces := ⟨h0L, by simpa using h0f⟩
  have hinj : InjOn g L.space := hLs ▸ hgi
  have hvert : ∀ s ∈ L.faces, ∀ u ∈ s, u ∈ L.space := fun s hs u hu ↦
    L.convexHull_subset_space hs (subset_convexHull ℝ _ hu)
  obtain ⟨img, himg, -⟩ := exists_imageComplex L g hinj fun s hs ↦ by
    obtain ⟨u, hu⟩ := openFace_nonempty (L.nonempty_of_mem_faces hs)
    obtain ⟨t, ht, hst⟩ := hLsub.exists_openFace_subset hs
    obtain ⟨a, ha⟩ := haff t ht
    have hcl : convexHull ℝ (s : Set (Fin 4 → ℝ)) ⊆ convexHull ℝ (t : Set (Fin 4 → ℝ)) :=
      convexHull_min (coe_subset_of_openFace_subset (t.finite_toSet.isClosed_convexHull ℝ)
        (hst.trans (openFace_subset_convexHull t))) (convex_convexHull ℝ _)
    exact ⟨a, fun y hy ↦ ha ⟨y, hT₁T ▸ T₁.convexHull_subset_space ht (hcl hy)⟩ (hcl hy)⟩
  -- links are carried by `g`
  have hlink : ∀ B : SimplicialComplex ℝ (Fin 4 → ℝ), B.faces ⊆ L.faces → {0} ∈ B.faces →
      ((img B).link {x}).space = g '' (B.link {0}).space := fun B hB h0B ↦ by
    have hBl : (B.link {0}).faces ⊆ L.faces := fun s hs ↦ hB hs.1
    rw [← (himg _ hBl).2]
    suffices hf : ((img B).link {x}).faces = (img (B.link {0})).faces by
      simp only [SimplicialComplex.space, hf]
    rw [(himg _ hBl).1]
    have hio : ∀ s ∈ B.faces, ∀ t ∈ B.faces, s.image g = t.image g → s = t := fun s hs t ht he ↦ by
      ext u
      constructor <;> intro hu
      · obtain ⟨w, hw, hwu⟩ := Finset.mem_image.1 (he ▸ Finset.mem_image_of_mem g hu)
        exact hinj (hvert t (hB ht) w hw) (hvert s (hB hs) u hu) hwu ▸ hw
      · obtain ⟨w, hw, hwu⟩ := Finset.mem_image.1 (he.symm ▸ Finset.mem_image_of_mem g hu)
        exact hinj (hvert s (hB hs) w hw) (hvert t (hB ht) u hu) hwu ▸ hw
    ext t
    show (t ∈ (img B).faces ∧ Disjoint {x} t ∧ {x} ∪ t ∈ (img B).faces) ↔ _
    rw [(himg B hB).1]
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, hd, r, hr, hre⟩
      have h0s : (0 : Fin 4 → ℝ) ∉ s := fun h ↦
        Finset.disjoint_singleton_left.1 hd (hg0 ▸ Finset.mem_image_of_mem g h)
      refine ⟨s, ⟨hs, Finset.disjoint_singleton_left.2 h0s, ?_⟩, rfl⟩
      have hre' : r.image g = ({0} ∪ s).image g := by
        rw [Finset.image_union, Finset.image_singleton, hg0]; exact hre
      have hr0 : {0} ∪ s = r := by
        ext u
        constructor <;> intro hu
        · obtain ⟨w, hw, hwu⟩ := Finset.mem_image.1
            (hre'.symm ▸ Finset.mem_image_of_mem g hu)
          have hus : u ∈ L.space := by
            rcases Finset.mem_union.1 hu with h | h
            · exact hvert _ (hB h0B) u h
            · exact hvert s (hB hs) u h
          exact hinj (hvert r (hB hr) w hw) hus hwu ▸ hw
        · obtain ⟨w, hw, hwu⟩ := Finset.mem_image.1 (hre' ▸ Finset.mem_image_of_mem g hu)
          have hws : w ∈ L.space := by
            rcases Finset.mem_union.1 hw with h | h
            · exact hvert _ (hB h0B) w h
            · exact hvert s (hB hs) w h
          exact hinj hws (hvert r (hB hr) u hu) hwu ▸ hw
      exact hr0 ▸ hr
    · rintro ⟨s, ⟨hs, hd, hu⟩, rfl⟩
      refine ⟨⟨s, hs, rfl⟩, Finset.disjoint_singleton_left.2 fun h ↦ ?_, {0} ∪ s, hu,
        by simp only [Finset.image_union, Finset.image_singleton, hg0]⟩
      obtain ⟨w, hw, hwu⟩ := Finset.mem_image.1 h
      exact Finset.disjoint_singleton_left.1 hd
        (hinj (hvert s (hB hs) w hw) (hLs.symm ▸ h0c) (hwu.trans hg0.symm) ▸ hw)
  have himgL : (img L).faces.Finite := (himg L subset_rfl).1 ▸ hL.image _
  have hx0 : ∀ B : SimplicialComplex ℝ (Fin 4 → ℝ), B.faces ⊆ L.faces → {0} ∈ B.faces →
      {x} ∈ (img B).faces := fun B hB h0B ↦
    (himg B hB).1 ▸ ⟨{0}, h0B, by simp only [Finset.image_singleton, hg0]⟩
  have hgim : ∀ᶠ y in 𝓝 x, y ∈ W → y ∈ g '' cube :=
    eventually_nhdsWithin_iff.1 hgn
  obtain ⟨q₁, hq₁, hq₁A⟩ := exists_linkPair_bijOn (A := M) (L := K) (M := img A) (K := img L)
    hK himgL hM (by rw [(himg A hAL).1, (himg L subset_rfl).1]; exact image_mono hAL) hxM
    (hx0 A hAL h0A)
    (by
      rw [(himg L subset_rfl).2, hLs]
      filter_upwards [hKW, hgim] with y hy hy'
      exact hy.trans ⟨hy', fun h ↦ hgW h⟩)
    (by
      rw [(himg A hAL).2, hAs, hhyp]
      filter_upwards [hMX, hgim] with y hy hy'
      refine hy.trans ⟨fun hyX ↦ ?_, ?_⟩
      · obtain ⟨p, hp, rfl⟩ := hy' (hXW hyX)
        obtain ⟨h3, hpm⟩ := (hgX p hp).1 hyX
        exact ⟨p, ⟨⟨h3, (hm.mem_iff _ ⟨fun i ↦ hp.1 _, fun i ↦ hp.2 _⟩).1 hpm⟩, hp⟩, rfl⟩
      · rintro ⟨p, ⟨⟨h3, hpC⟩, hp⟩, rfl⟩
        exact (hgX p hp).2 ⟨h3, (hm.mem_iff _ ⟨fun i ↦ hp.1 _, fun i ↦ hp.2 _⟩).2 hpC⟩)
  rw [hlink L subset_rfl h0L] at hq₁
  rw [hlink A hAL h0A] at hq₁A
  obtain ⟨q₂, hq₂, hq₂A⟩ := exists_linkPair_cube hL hAL h0A hm.smul_mem_iff
    (hLs.symm ▸ mem_interior_iff_mem_nhds.1 (zero_mem_interior_cube 4))
    (by
      rw [hAs, hhyp]
      filter_upwards [mem_interior_iff_mem_nhds.1 (zero_mem_interior_cube 4)] with y hy
      exact and_iff_left hy)
  -- the inverse of `g` on the link
  have hlL : (L.link {0}).space ⊆ L.space := fun y hy ↦ by
    obtain ⟨s, hs, hys⟩ := mem_space_iff.1 hy
    exact L.convexHull_subset_space hs.1 hys
  have hinv : IsPiecewiseAffineBijOn (Function.invFunOn g cube) (g '' (L.link {0}).space)
      (L.link {0}).space := by
    have hgP : IsPiecewiseAffineOn g (L.link {0}).space := by
      have := hT₁.to_subtype
      refine isPiecewiseAffineOn_of_finite_cover (ι := T₁.faces)
        (s := fun t ↦ convexHull ℝ ((t.1 : Finset (Fin 4 → ℝ)) : Set (Fin 4 → ℝ)))
        (fun t ↦ t.1.finite_toSet.isClosed_convexHull ℝ) ?_ fun t ↦ ?_
      · exact hlL.trans (hLs ▸ (hT₁T.trans hT).symm.subset.trans fun y hy ↦ by
          obtain ⟨t, ht, hyt⟩ := mem_space_iff.1 hy
          exact mem_iUnion.2 ⟨⟨t, ht⟩, hyt⟩)
      · obtain ⟨a, ha⟩ := haff t t.2
        refine (isPiecewiseAffineOn_continuousAffineMap ⟨a, a.continuous_of_finiteDimensional⟩
          _).congr fun y hy ↦ ha ⟨y, hT₁T ▸ T₁.convexHull_subset_space t.2 hy.2⟩ hy.2
    refine ⟨GluingSpines.isPiecewiseAffineOn_of_comp_polyhedron
      ⟨L.link {0}, finite_link hL _, rfl⟩ hgP
      (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ _) _) fun y hy ↦ ?_, ?_⟩
    · exact hgi.leftInvOn_invFunOn (hLs ▸ hlL hy)
    · have hb := (hgi.mono (hLs ▸ hlL)).bijOn_image
      exact BijOn.symm (InvOn.symm ⟨hgi.leftInvOn_invFunOn.mono (hLs ▸ hlL), fun y hy ↦ by
        obtain ⟨z, hz, rfl⟩ := hy
        rw [hgi.leftInvOn_invFunOn (hLs ▸ hlL hz)]⟩) hb
  refine ⟨q₂ ∘ Function.invFunOn g cube ∘ q₁, hq₂.comp (hinv.comp hq₁), ?_⟩
  rw [image_comp, image_comp, hq₁A]
  suffices h : Function.invFunOn g cube '' (g '' (A.link {0}).space) = (A.link {0}).space by
    rw [h, hq₂A]
  rw [image_image]
  refine (image_congr fun y hy ↦ hgi.leftInvOn_invFunOn ?_).trans (image_id _)
  obtain ⟨s, hs, hys⟩ := mem_space_iff.1 hy
  exact hLs ▸ L.convexHull_subset_space (hAL hs.1) hys

end HandleCalculus
