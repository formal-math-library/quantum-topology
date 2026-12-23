/-
Links at arbitrary points and faces of combinatorial manifolds with boundary.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Cells.ConeMaps
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SubdivisionExtension
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.GapShear

/-!
# Links in combinatorial manifolds with boundary

Any point of a combinatorial manifold with boundary has, in any complex with the same space near
it, a sphere or a ball as link.  So being such a manifold is invariant under piecewise-affine
bijections, spheres and balls are such manifolds, and the links of faces are spheres and balls.

## Main results

* `HandleCalculus.exists_link_bijOn_of_germ`: the link is an invariant of the germ.
* `HandleCalculus.isCombinatorialSphere_or_ball_link`: links at any point.
* `HandleCalculus.isCombinatorialManifoldWithBoundary_of_bijOn`: invariance.
* `HandleCalculus.isCombinatorialSphere_or_ball_link_face`: links of faces.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Filter Topology
open StandardSimplex (verts affineIndependent_verts)

namespace HandleCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [DecidableEq E]
  [DecidableEq F]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [DecidableEq F] in
/-- The link is finite. -/
theorem finite_link {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) (s : Finset E) :
    (K.link s).faces.Finite :=
  hK.subset fun _ ht ↦ ht.1

omit [DecidableEq E] in
/-- A finite complex has a subdivision with a given point of its space as a vertex. -/
theorem exists_subdivision_vertex {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) {x : E}
    (hx : x ∈ K.space) :
    ∃ K' : SimplicialComplex ℝ E, K'.faces.Finite ∧ K'.space = K.space ∧ {x} ∈ K'.faces := by
  obtain ⟨K', hK', hsub, -, hfull⟩ := exists_subdivision hK ∅ (finite_singleton ({x} : Finset E))
  obtain ⟨s, hs, hxs⟩ := Canon.exists_face_mem_openFace K' (hsub.space_eq.symm ▸ hx)
  have h : convexHull ℝ (s : Set E) ⊆ {x} := by
    simpa using hfull {{x}} subset_rfl s hs (.inr ⟨x, hxs, by simp⟩)
  refine ⟨K', hK', hsub.space_eq, ?_⟩
  rwa [← Finset.Nonempty.subset_singleton_iff (K'.nonempty_of_mem_faces hs) |>.1 fun u hu ↦
    Finset.mem_singleton.2 (h (subset_convexHull ℝ _ hu))]

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- A vertex stays one in a subdivision. -/
theorem singleton_mem_of_isSubdivision {K K' : SimplicialComplex ℝ E} (h : IsSubdivision K' K)
    {x : E} (hx : {x} ∈ K.faces) : {x} ∈ K'.faces := by
  have hmem : x ∈ openFace ({x} : Finset E) := openFace_singleton x ▸ mem_singleton x
  obtain ⟨s, hs, hxs⟩ := Canon.exists_face_mem_openFace K'
    (h.space_eq.symm ▸ openFace_subset_space hx hmem)
  obtain ⟨ρ, hρ, hsρ⟩ := h.exists_openFace_subset hs
  obtain rfl := face_eq_of_mem_openFace hρ hx (hsρ hxs) hmem
  obtain ⟨u, rfl⟩ := Finset.card_eq_one.1 (le_antisymm
    ((Canon.card_le_of_openFace_subset (K'.indep hs) hsρ).trans_eq (Finset.card_singleton _))
    (K'.nonempty_of_mem_faces hs).card_pos)
  rw [openFace_singleton, mem_singleton_iff] at hxs
  exact hxs ▸ hs

/-- Polyhedra which correspond piecewise affinely have corresponding links at corresponding
points, in any complexes with the same spaces near these points. -/
theorem exists_link_bijOn_of_germ {A K : SimplicialComplex ℝ E} {B L : SimplicialComplex ℝ F}
    {f : E → F} {x : E} (hA : A.faces.Finite) (hB : B.faces.Finite) (hK : K.faces.Finite)
    (hL : L.faces.Finite) (hf : IsPiecewiseAffineBijOn f A.space B.space) (hxK : {x} ∈ K.faces)
    (hxL : {f x} ∈ L.faces) (hAK : ∀ᶠ y in 𝓝 x, y ∈ K.space ↔ y ∈ A.space)
    (hBL : ∀ᶠ y in 𝓝 (f x), y ∈ L.space ↔ y ∈ B.space) :
    ∃ q : E → F, IsPiecewiseAffineBijOn q (K.link {x}).space (L.link {f x}).space := by
  classical
  have hxA : x ∈ A.space :=
    hAK.self_of_nhds.1 (K.convexHull_subset_space hxK (subset_convexHull ℝ _ (by simp)))
  obtain ⟨A', hA', hsA, hxA'⟩ := exists_subdivision_vertex hA hxA
  obtain ⟨A₁, B₁, hA₁, hB₁, hsA₁, hsB₁, hfaces, haff⟩ :=
    GluingSpines.exists_common_subdivisions hA' hB (hsA.symm ▸ hf)
  have hxA₁ : {x} ∈ A₁.faces := singleton_mem_of_isSubdivision hsA₁ hxA'
  have hsp : A₁.space = A.space := hsA₁.space_eq.trans hsA
  have hxB₁ : {f x} ∈ B₁.faces := hfaces ▸ ⟨{x}, hxA₁, Finset.image_singleton f x⟩
  have hinj : InjOn f A₁.vertices := fun u hu u' hu' h ↦
    hf.bijOn.injOn (hsp ▸ A₁.convexHull_subset_space hu (subset_convexHull ℝ _ (by simp)))
      (hsp ▸ A₁.convexHull_subset_space hu' (subset_convexHull ℝ _ (by simp))) h
  have hvert : ∀ s ∈ A₁.faces, (s : Set E) ⊆ A₁.vertices := fun s hs v hv ↦
    A₁.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  have himage : ∀ s ∈ A₁.faces, f '' convexHull ℝ (s : Set E) =
      convexHull ℝ ((s.image f : Finset F) : Set F) := fun s hs ↦ by
    obtain ⟨g, hg⟩ := haff s hs
    rw [hg.image_eq, Finset.coe_image, (hg.mono (subset_convexHull ℝ _)).image_eq]
    exact (g : E →ᵃ[ℝ] F).image_convexHull _
  have hlink : (B₁.link {f x}).faces = Finset.image f '' (A₁.link {x}).faces := by
    ext t
    show (t ∈ B₁.faces ∧ Disjoint {f x} t ∧ {f x} ∪ t ∈ B₁.faces) ↔ _
    rw [hfaces]
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, hd, hu⟩
      obtain ⟨r, hr, hre⟩ := hu
      have hxs : x ∉ s := fun h ↦ Finset.disjoint_singleton_left.1 hd (Finset.mem_image_of_mem f h)
      have hr' : r = {x} ∪ s := by
        ext v
        constructor
        · intro hv
          have := hre ▸ Finset.mem_image_of_mem f hv
          rcases Finset.mem_union.1 this with h | h
          · exact Finset.mem_union_left _ (Finset.mem_singleton.2
              (hinj (hvert r hr hv) (hvert _ hxA₁ (by simp)) (Finset.mem_singleton.1 h)))
          · obtain ⟨u, hu, hue⟩ := Finset.mem_image.1 h
            exact Finset.mem_union_right _ (hinj (hvert s hs hu) (hvert r hr hv) hue ▸ hu)
        · intro hv
          have : f v ∈ r.image f := hre.symm ▸ by
            rcases Finset.mem_union.1 hv with h | h
            · exact Finset.mem_union_left _ (by simp [Finset.mem_singleton.1 h])
            · exact Finset.mem_union_right _ (Finset.mem_image_of_mem f h)
          obtain ⟨u, hu, hue⟩ := Finset.mem_image.1 this
          have hvA : v ∈ A₁.vertices := by
            rcases Finset.mem_union.1 hv with h | h
            · exact hvert _ hxA₁ h
            · exact hvert s hs h
          exact hinj (hvert r hr hu) hvA hue ▸ hu
      exact ⟨s, ⟨hs, Finset.disjoint_singleton_left.2 hxs, hr' ▸ hr⟩, rfl⟩
    · rintro ⟨s, ⟨hs, hd, hu⟩, rfl⟩
      refine ⟨⟨s, hs, rfl⟩, Finset.disjoint_singleton_left.2 fun h ↦ ?_,
        ⟨{x} ∪ s, hu, by rw [Finset.image_union, Finset.image_singleton]⟩⟩
      obtain ⟨u, hus, hue⟩ := Finset.mem_image.1 h
      exact Finset.disjoint_singleton_left.1 hd
        (hinj (hvert s hs hus) (hvert _ hxA₁ (by simp)) hue ▸ hus)
  have hsubspace : (A₁.link {x}).space ⊆ A.space := fun y hy ↦ by
    obtain ⟨s, hs, hys⟩ := mem_space_iff.1 hy
    exact hsp ▸ A₁.convexHull_subset_space hs.1 hys
  have hbij : IsPiecewiseAffineBijOn f (A₁.link {x}).space (B₁.link {f x}).space := by
    refine ⟨hf.isPiecewiseAffineOn.mono hsubspace, ?_⟩
    have him : f '' (A₁.link {x}).space = (B₁.link {f x}).space := by
      ext y
      simp only [mem_space_iff, mem_image]
      constructor
      · rintro ⟨z, ⟨s, hs, hzs⟩, rfl⟩
        exact ⟨_, hlink.symm ▸ mem_image_of_mem _ hs,
          (himage s hs.1).subset (mem_image_of_mem f hzs)⟩
      · rintro ⟨t, ht, hyt⟩
        obtain ⟨s, hs, rfl⟩ := hlink.subset ht
        obtain ⟨z, hz, rfl⟩ := (himage s hs.1).superset hyt
        exact ⟨z, ⟨s, hs, hz⟩, rfl⟩
    exact him ▸ (hf.bijOn.injOn.mono hsubspace).bijOn_image
  obtain ⟨q₁, hq₁⟩ := exists_link_bijOn hA₁ hK hxA₁ hxK
    (hAK.mono fun y hy ↦ hsp.symm ▸ hy.symm)
  obtain ⟨q₂, hq₂⟩ := exists_link_bijOn hL hB₁ hxL hxB₁
    (hBL.mono fun y hy ↦ hsB₁.space_eq.symm ▸ hy)
  exact ⟨q₂ ∘ f ∘ q₁, hq₂.comp (hbij.comp hq₁)⟩

/-- At the apex, the link in a complex which is near there a closed cone of `ℝⁿ` is carried onto
the part of the boundary of the cube in the cone. -/
theorem exists_bijOn_link_cone {n : ℕ} {R : Set (Fin n → ℝ)} (hRc : Convex ℝ R)
    (hR : ∀ y ∈ R, ∀ t : ℝ, 0 ≤ t → t • y ∈ R) {L : SimplicialComplex ℝ (Fin n → ℝ)}
    (hL : L.faces.Finite) (h0 : {0} ∈ L.faces)
    (h : ∀ᶠ y in 𝓝 (0 : Fin n → ℝ), y ∈ L.space ↔ y ∈ R) :
    ∃ q : (Fin n → ℝ) → Fin n → ℝ,
      IsPiecewiseAffineBijOn q (L.link {0}).space (R ∩ Metric.sphere 0 1) := by
  classical
  have hsmall : ∀ y : Fin n → ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), t • y ∈ L.space ↔ t • y ∈ R := fun y ↦
    ((continuous_id.smul continuous_const).tendsto' (0 : ℝ) (0 : Fin n → ℝ) (by simp)
      |>.mono_left nhdsWithin_le_nhds).eventually h
  have hsub : (L.link {0}).space ⊆ R := fun b hb ↦ by
    rw [GluingSpines.space_link_eq_baseSet] at hb
    obtain ⟨t, ⟨ht, ht1⟩, htR⟩ := ((hsmall b).and
      (Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))).exists.imp fun t ht ↦
        (show t ∈ Ioc (0 : ℝ) 1 ∧ _ from ⟨ht.2, ht.1⟩)
    have hm := starComplex_space_subset (add_smul_mem_starComplex hb ⟨ht.le, ht1⟩).1
    rw [sub_zero, zero_add] at hm
    have := hR _ (htR.1 hm) t⁻¹ (inv_nonneg.2 ht.le)
    rwa [inv_smul_smul₀ ht.ne'] at this
  refine exists_bijOn_cone_inter_sphere hRc hR (finite_link hL {0})
    (isRadialBase_space_link h0) hsub fun y hy hy0 ↦ ?_
  obtain ⟨U, hU, h0U, hst⟩ :=
    exists_star_nhds hL h0 (x := (0 : Fin n → ℝ)) (by rw [openFace_singleton]; rfl)
  have hUt : ∀ᶠ t in 𝓝[>] (0 : ℝ), t • y ∈ U :=
    ((continuous_id.smul continuous_const).tendsto' (0 : ℝ) (0 : Fin n → ℝ) (by simp)
      |>.mono_left nhdsWithin_le_nhds).eventually (hU.mem_nhds h0U)
  obtain ⟨t, ⟨ht, htU⟩, ht0⟩ := ((hsmall y).and hUt |>.and self_mem_nhdsWithin).exists
  have htL := ht.2 (hR y hy t ht0.le)
  obtain ⟨s, hs, hsub, hys⟩ := hst _ ⟨htL, htU⟩
  obtain ⟨u, hu, hm⟩ := exists_mem_link_of_bary_pos htL
    ((bary_pos_iff hs hys 0).2 (Finset.singleton_subset_iff.1 hsub)) (smul_ne_zero ht0.ne' hy0)
  rw [sub_zero, zero_add, smul_smul] at hm
  exact ⟨u * t, mul_pos hu ht0, hm⟩

section Recentre

variable {n : ℕ}

/-- The least coordinate. -/
def minCoord (z : Fin (n + 1) → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty z

/-- The translation by `-y`, corrected along the diagonal so that it keeps the least coordinate. -/
def recentre (y z : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ := fun i ↦
  (z - y) i + (minCoord z - minCoord (z - y))

/-- Adding a constant to each coordinate adds it to the least. -/
theorem minCoord_add_const (z : Fin (n + 1) → ℝ) (c : ℝ) :
    minCoord (fun i ↦ z i + c) = minCoord z + c := by
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ ↦ ?_)
  swap
  · have h : minCoord z ≤ z i := Finset.inf'_le z (Finset.mem_univ i)
    linarith
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty z
  exact (Finset.inf'_le _ (Finset.mem_univ i)).trans_eq (by rw [minCoord, hi])

/-- The least coordinate is not changed. -/
theorem minCoord_recentre (y z : Fin (n + 1) → ℝ) : minCoord (recentre y z) = minCoord z := by
  rw [show recentre y z = fun i ↦ (z - y) i + (minCoord z - minCoord (z - y)) from rfl,
    minCoord_add_const]
  ring

/-- The map for `-y` undoes the map for `y`. -/
theorem recentre_neg (y z : Fin (n + 1) → ℝ) : recentre (-y) (recentre y z) = z := by
  have h : recentre y z - -y = fun i ↦ z i + (minCoord z - minCoord (z - y)) := by
    ext i
    simp [recentre]
    ring
  ext i
  show (recentre y z - -y) i + (minCoord (recentre y z) - minCoord (recentre y z - -y)) = z i
  rw [minCoord_recentre, h, minCoord_add_const]
  ring

/-- It is piecewise affine. -/
theorem isPiecewiseAffineOn_recentre (y : Fin (n + 1) → ℝ) (s : Set (Fin (n + 1) → ℝ)) :
    IsPiecewiseAffineOn (recentre y) s := by
  have hc : ∀ i, IsPiecewiseAffineOn (fun z : Fin (n + 1) → ℝ ↦ z i) s := fun i ↦
    isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) i).toContinuousAffineMap s
  have hd : ∀ i, IsPiecewiseAffineOn (fun z : Fin (n + 1) → ℝ ↦ (z - y) i) s := fun i ↦
    isPiecewiseAffineOn_sub (hc i) (Ends.isPiecewiseAffineOn_const (y i) s)
  exact isPiecewiseAffineOn_pi fun i ↦ isPiecewiseAffineOn_add (hd i)
    (isPiecewiseAffineOn_sub (TetrahedralGluing.isPiecewiseAffineOn_inf' _ fun j _ ↦ hc j)
      (TetrahedralGluing.isPiecewiseAffineOn_inf' _ fun j _ ↦ hd j))

/-- The orthant consists of the points with least coordinate not negative. -/
theorem mem_orthant_iff {z : Fin (n + 1) → ℝ} : z ∈ orthant (n + 1) ↔ 0 ≤ minCoord z := by
  simp [orthant, minCoord, Finset.le_inf'_iff]

/-- Near any of its points, space or the orthant is carried onto space or the orthant near the
origin by a piecewise-affine map with such an inverse. -/
theorem exists_recentre {R : Set (Fin (n + 1) → ℝ)} (hR : R = univ ∨ R = orthant (n + 1))
    {y : Fin (n + 1) → ℝ} (hy : y ∈ R) :
    ∃ ψ χ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ, IsPiecewiseAffineOn ψ univ ∧
      IsPiecewiseAffineOn χ univ ∧ (∀ z, χ (ψ z) = z) ∧ (∀ z, ψ (χ z) = z) ∧ ψ y = 0 ∧
      ∃ R' : Set (Fin (n + 1) → ℝ), (R' = univ ∨ R' = orthant (n + 1)) ∧
        ∀ᶠ z in 𝓝 0, χ z ∈ R ↔ z ∈ R' := by
  by_cases hbd : R = orthant (n + 1) ∧ minCoord y = 0
  · obtain ⟨rfl, hy0⟩ := hbd
    refine ⟨recentre y, recentre (-y), isPiecewiseAffineOn_recentre y _,
      isPiecewiseAffineOn_recentre (-y) _, recentre_neg y,
      fun z ↦ by simpa using recentre_neg (-y) z, funext fun i ↦ ?_, orthant (n + 1), .inr rfl,
      .of_forall fun z ↦ by rw [mem_orthant_iff, mem_orthant_iff, minCoord_recentre]⟩
    have h0 : minCoord (0 : Fin (n + 1) → ℝ) = 0 := by simp [minCoord]
    simp [recentre, hy0, h0]
  · let τ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →ᴬ[ℝ] (Fin (n + 1) → ℝ) := fun c ↦
      ContinuousAffineMap.id ℝ _ + ContinuousAffineMap.const ℝ _ c
    have hnh : ∀ᶠ z in 𝓝 y, z ∈ R := by
      rcases hR with rfl | rfl
      · simp
      · have hpos : 0 < minCoord y :=
          (mem_orthant_iff.1 hy).lt_of_ne fun h ↦ hbd ⟨rfl, h.symm⟩
        have hc : Continuous (minCoord (n := n)) :=
          Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ ↦ continuous_apply i
        exact ((hc.tendsto y).eventually (lt_mem_nhds hpos)).mono fun z hz ↦
          mem_orthant_iff.2 hz.le
    refine ⟨τ (-y), τ y, isPiecewiseAffineOn_continuousAffineMap _ _,
      isPiecewiseAffineOn_continuousAffineMap _ _, fun z ↦ by simp [τ], fun z ↦ by simp [τ],
      by simp [τ], univ, .inl rfl, ?_⟩
    have ht : Tendsto (τ y) (𝓝 0) (𝓝 y) := (τ y).continuous.tendsto' _ _ (by simp [τ])
    exact (ht.eventually hnh).mono fun z hz ↦ by simp [hz]

end Recentre

omit [DecidableEq E] in
/-- A complex carried onto the part of the boundary of the cube in space or in the orthant is a
sphere or a ball. -/
theorem isCombinatorialSphere_or_ball_of_bijOn {m : ℕ} {T : SimplicialComplex ℝ E}
    (hT : T.faces.Finite) {R : Set (Fin (m + 1) → ℝ)} (hR : R = univ ∨ R = orthant (m + 1))
    {f : E → Fin (m + 1) → ℝ} (hf : IsPiecewiseAffineBijOn f T.space (R ∩ Metric.sphere 0 1)) :
    T.IsCombinatorialSphere m ∨ T.IsCombinatorialBall m := by
  rcases hR with rfl | rfl
  · obtain ⟨q, hq⟩ := exists_bijOn_sphereModel m
    obtain ⟨p, hp, -⟩ := exists_symm_space finite_properFaceComplex hq
    rw [univ_inter] at hf
    exact .inl ((isCombinatorialSphere_iff hT).2 ⟨p ∘ f, hp.comp hf⟩)
  · obtain ⟨q, hq⟩ := exists_bijOn_ballModel m
    obtain ⟨p, hp, -⟩ := exists_symm_space finite_faceComplex hq
    exact .inr ((isCombinatorialBall_iff hT).2 ⟨p ∘ f, hp.comp hf⟩)

/-- The models are not empty. -/
theorem inter_sphere_nonempty {m : ℕ} {R : Set (Fin (m + 1) → ℝ)}
    (hR : R = univ ∨ R = orthant (m + 1)) : (R ∩ Metric.sphere 0 1).Nonempty := by
  refine ⟨fun _ ↦ 1, by rcases hR with rfl | rfl <;> simp [orthant], ?_⟩
  rw [mem_sphere_zero_iff_norm, pi_norm_const, norm_one]

/-- At any point of a combinatorial manifold with boundary the link, in any complex with the same
space near the point, is a sphere or a ball. -/
theorem isCombinatorialSphere_or_ball_link {m : ℕ} {K L : SimplicialComplex ℝ E}
    (hK : K.IsCombinatorialManifoldWithBoundary (m + 1)) (hL : L.faces.Finite) {x : E}
    (hx : {x} ∈ L.faces) (h : ∀ᶠ y in 𝓝 x, y ∈ L.space ↔ y ∈ K.space) :
    (L.link {x}).IsCombinatorialSphere m ∨ (L.link {x}).IsCombinatorialBall m := by
  classical
  obtain ⟨hKf, hlinks⟩ := hK
  have hxK : x ∈ K.space :=
    h.self_of_nhds.1 (L.convexHull_subset_space hx (subset_convexHull ℝ _ (by simp)))
  obtain ⟨s, hs, hxs⟩ := Canon.exists_face_mem_openFace K hxK
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
  have hvK : {v} ∈ K.faces :=
    K.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  obtain ⟨R, hR, φ, hφ⟩ : ∃ R : Set (Fin (m + 1) → ℝ), (R = univ ∨ R = orthant (m + 1)) ∧
      ∃ φ, IsPiecewiseAffineBijOn φ (K.link {v}).space (R ∩ Metric.sphere 0 1) := by
    rcases (hlinks v hvK : (K.link {v}).IsCombinatorialSphere m ∨
      (K.link {v}).IsCombinatorialBall m) with h | h
    · obtain ⟨f, hf⟩ := (isCombinatorialSphere_iff (finite_link hKf {v})).1 h
      obtain ⟨q, hq⟩ := exists_bijOn_sphereModel m
      exact ⟨univ, .inl rfl, q ∘ f, (univ_inter (Metric.sphere (0 : Fin (m + 1) → ℝ) 1)).symm ▸
        hq.comp hf⟩
    · obtain ⟨f, hf⟩ := (isCombinatorialBall_iff (finite_link hKf {v})).1 h
      obtain ⟨q, hq⟩ := exists_bijOn_ballModel m
      exact ⟨orthant (m + 1), .inr rfl, q ∘ f, hq.comp hf⟩
  have hRc : Convex ℝ R := by
    rcases hR with rfl | rfl
    exacts [convex_univ, convex_orthant _]
  have hRs : ∀ y ∈ R, ∀ t : ℝ, 0 ≤ t → t • y ∈ R := by
    rcases hR with rfl | rfl
    exacts [fun _ _ _ _ ↦ trivial, fun y hy t ht i ↦ mul_nonneg ht (hy i)]
  have hne := inter_sphere_nonempty hR
  have hrad : IsRadialBase (0 : Fin (m + 1) → ℝ) (R ∩ Metric.sphere 0 1) :=
    isRadialBase_of_subset_sphere inter_subset_right
  have hlne : (K.link {v}).space.Nonempty :=
    let ⟨b, hb⟩ := hne; let ⟨y, hy, _⟩ := hφ.bijOn.surjOn hb; ⟨y, hy⟩
  obtain ⟨Φ, hΦ, hval⟩ :=
    exists_bijOn_coneOver (finite_link hKf {v}) (isRadialBase_space_link hvK) hrad hφ
  rw [← space_starComplex_eq_coneOver hlne, coneOver_inter_sphere hRs hne] at hΦ
  have hA : (starComplex K v).faces.Finite := hKf.subset fun _ h ↦ h.1
  have hxS : x ∈ (starComplex K v).space :=
    mem_starComplex_of_bary_pos hxK ((bary_pos_iff hs hxs v).2 hv)
  obtain ⟨U, hU, hxU, hUK⟩ := exists_star_nhds hKf hs hxs
  have hAK : ∀ᶠ y in 𝓝 x, y ∈ L.space ↔ y ∈ (starComplex K v).space := by
    filter_upwards [h, hU.mem_nhds hxU] with y hy hyU
    refine hy.trans ⟨fun hyK ↦ ?_, fun hyS ↦ starComplex_space_subset hyS⟩
    obtain ⟨t, ht, hst, hyt⟩ := hUK y ⟨hyK, hyU⟩
    exact mem_starComplex_of_bary_pos hyK ((bary_pos_iff ht hyt v).2 (hst hv))
  have hnorm : ‖Φ x‖ < 1 := by
    have hpos : 0 < bary K v x := (bary_pos_iff hs hxs v).2 hv
    rcases eq_or_ne x v with rfl | hxv
    · obtain ⟨b, hb⟩ := hlne
      have := hval b hb 0 (by simp)
      simp only [zero_smul, add_zero] at this
      simp [this]
    have hlt : bary K v x < 1 :=
      (bary_le_one hxK).lt_of_ne fun h ↦ hxv (eq_of_bary_eq_one hxK h)
    have hb := exists_base_of_bary hxS hlt
    rw [← GluingSpines.space_link_eq_baseSet] at hb
    have hv' := hval _ hb (1 - bary K v x) ⟨by linarith, by linarith⟩
    rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ (sub_pos.2 hlt).ne', one_smul,
      add_sub_cancel, sub_zero, zero_add] at hv'
    rw [hv', norm_smul, mem_sphere_zero_iff_norm.1 (hφ.bijOn.mapsTo hb).2, mul_one,
      Real.norm_of_nonneg (by linarith)]
    linarith
  obtain ⟨ψ, χ, hψ, hχ, hχψ, hψχ, hψx, R', hR', hgerm⟩ :=
    exists_recentre hR (hΦ.bijOn.mapsTo hxS).1
  obtain ⟨B, hBf, hBs⟩ := GluingSpines.isCompactPolyhedron_image
    ⟨starComplex K v, hA, rfl⟩ (hψ.comp hΦ.isPiecewiseAffineOn (mapsTo_univ _ _))
  have hf : IsPiecewiseAffineBijOn (ψ ∘ Φ) (starComplex K v).space B.space :=
    ⟨hψ.comp hΦ.isPiecewiseAffineOn (mapsTo_univ _ _), hBs ▸
      (((Function.LeftInverse.injective hχψ).injOn).comp hΦ.bijOn.injOn
        (mapsTo_univ _ _)).bijOn_image⟩
  obtain ⟨B', hB', hBs', h0⟩ := exists_subdivision_vertex hBf (x := (0 : Fin (m + 1) → ℝ))
    (hψx ▸ hf.bijOn.mapsTo hxS)
  have hgB : ∀ᶠ z in 𝓝 (0 : Fin (m + 1) → ℝ), z ∈ B'.space ↔ z ∈ R' := by
    have hcont : Continuous χ := continuousOn_univ.1 hχ.1
    have hball : ∀ᶠ z in 𝓝 (0 : Fin (m + 1) → ℝ), χ z ∈ Metric.closedBall 0 1 := by
      refine (hcont.tendsto' 0 (Φ x) (by rw [← hψx, hχψ])).eventually ?_
      exact mem_of_superset (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hnorm))
        Metric.ball_subset_closedBall
    filter_upwards [hgerm, hball] with z hz hzb
    rw [hBs', hBs, image_comp, hΦ.bijOn.image_eq, ← hz]
    exact ⟨fun ⟨w, hw, he⟩ ↦ by rw [← he, hχψ]; exact hw.1, fun hw ↦ ⟨χ z, ⟨hw, hzb⟩, hψχ z⟩⟩
  have hR'c : Convex ℝ R' := by
    rcases hR' with rfl | rfl
    exacts [convex_univ, convex_orthant _]
  have hR's : ∀ y ∈ R', ∀ t : ℝ, 0 ≤ t → t • y ∈ R' := by
    rcases hR' with rfl | rfl
    exacts [fun _ _ _ _ ↦ trivial, fun y hy t ht i ↦ mul_nonneg ht (hy i)]
  obtain ⟨q₁, hq₁⟩ := exists_link_bijOn_of_germ hA hBf hL hB' hf hx
    (show {(ψ ∘ Φ) x} ∈ B'.faces by rw [Function.comp_apply, hψx]; exact h0) hAK
    (by rw [hBs']; exact .of_forall fun _ ↦ Iff.rfl)
  rw [Function.comp_apply, hψx] at hq₁
  obtain ⟨q₂, hq₂⟩ := exists_bijOn_link_cone hR'c hR's hB' h0 hgB
  exact isCombinatorialSphere_or_ball_of_bijOn (finite_link hL {x}) hR' (hq₂.comp hq₁)

/-- Piecewise-affine bijections of polyhedra keep combinatorial manifolds with boundary. -/
theorem isCombinatorialManifoldWithBoundary_of_bijOn {m : ℕ} {K : SimplicialComplex ℝ E}
    {L : SimplicialComplex ℝ F} (hK : K.IsCombinatorialManifoldWithBoundary (m + 1))
    (hL : L.faces.Finite) {f : F → E} (hf : IsPiecewiseAffineBijOn f L.space K.space) :
    L.IsCombinatorialManifoldWithBoundary (m + 1) := by
  refine ⟨hL, fun x hx ↦ ?_⟩
  have hxs : f x ∈ K.space :=
    hf.bijOn.mapsTo (L.convexHull_subset_space hx (subset_convexHull ℝ _ (by simp)))
  obtain ⟨K', hK', hKs, hx'⟩ := exists_subdivision_vertex hK.1 hxs
  obtain ⟨q, hq⟩ := exists_link_bijOn_of_germ hL hK.1 hL hK' hf hx hx'
    (.of_forall fun _ ↦ Iff.rfl) (by rw [hKs]; exact .of_forall fun _ ↦ Iff.rfl)
  rcases isCombinatorialSphere_or_ball_link hK hK' hx'
    (by rw [hKs]; exact .of_forall fun _ ↦ Iff.rfl) with h | h
  · exact .inl (isCombinatorialSphere_of_bijOn (finite_link hL {x}) (finite_link hK' _) hq h)
  · exact .inr (isCombinatorialBall_of_bijOn (finite_link hL {x}) (finite_link hK' _) hq h)

/-- Spheres and balls of positive dimension are combinatorial manifolds with boundary. -/
theorem isCombinatorialManifoldWithBoundary_sphere_or_ball {m : ℕ} {T : SimplicialComplex ℝ E}
    (hT : T.faces.Finite)
    (h : T.IsCombinatorialSphere (m + 1) ∨ T.IsCombinatorialBall (m + 1)) :
    T.IsCombinatorialManifoldWithBoundary (m + 1) := by
  classical
  rcases h with h | h
  · obtain ⟨f, hf⟩ := (isCombinatorialSphere_iff hT).1 h
    refine isCombinatorialManifoldWithBoundary_of_bijOn ⟨finite_properFaceComplex, fun v hv ↦ ?_⟩
      hT hf
    have hv' : v ∈ verts (m + 1 + 1) := Finset.singleton_subset_iff.1 hv.2.1
    rw [link_properFaceComplex hv']
    exact .inl (isCombinatorialSphere_properFaceComplex _
      (by rw [Finset.card_erase_of_mem hv', card_verts]; omega))
  · obtain ⟨f, hf⟩ := (isCombinatorialBall_iff hT).1 h
    refine isCombinatorialManifoldWithBoundary_of_bijOn ⟨finite_faceComplex, fun v hv ↦ ?_⟩ hT hf
    have hv' : v ∈ verts (m + 1) := Finset.singleton_subset_iff.1 hv.2
    rw [link_faceComplex hv']
    exact .inr (isCombinatorialBall_faceComplex _
      (by rw [Finset.card_erase_of_mem hv', card_verts]; omega))

/-- The link of a face of codimension `k + 1` in a combinatorial manifold with boundary is a
`k`-sphere or a `k`-ball. -/
theorem isCombinatorialSphere_or_ball_link_face {n : ℕ} {K : SimplicialComplex ℝ E}
    (hK : K.IsCombinatorialManifoldWithBoundary (n + 1)) {σ : Finset E} (hσ : σ ∈ K.faces) {k : ℕ}
    (hk : σ.card + k = n + 1) :
    (K.link σ).IsCombinatorialSphere k ∨ (K.link σ).IsCombinatorialBall k := by
  induction hc : σ.card generalizing σ k with
  | zero => exact absurd (Finset.card_eq_zero.1 hc) (K.nonempty_of_mem_faces hσ).ne_empty
  | succ j ih =>
    obtain ⟨v, σ', hv, rfl, hj⟩ := Finset.card_eq_succ.1 hc
    rcases σ'.eq_empty_or_nonempty with rfl | hne
    · obtain rfl : k = n := by simp at hk; omega
      simpa using hK.2 v (show ({v} : Finset E) ∈ K.faces by simpa using hσ)
    have hσ' : σ' ∈ K.faces := K.down_closed hσ (Finset.subset_insert v σ') hne
    have hvK : {v} ∈ K.faces :=
      K.down_closed hσ (by simp) (Finset.singleton_nonempty v)
    have hv' : {v} ∈ (K.link σ').faces :=
      ⟨hvK, Finset.disjoint_singleton_right.2 hv, by rwa [Finset.union_comm, ← Finset.insert_eq]⟩
    have hlink : K.link (insert v σ') = (K.link σ').link {v} := by
      refine SimplicialComplex.ext (Set.ext fun t ↦ ?_)
      show (t ∈ K.faces ∧ Disjoint (insert v σ') t ∧ insert v σ' ∪ t ∈ K.faces) ↔
        (t ∈ K.faces ∧ Disjoint σ' t ∧ σ' ∪ t ∈ K.faces) ∧ Disjoint {v} t ∧
          ({v} ∪ t ∈ K.faces ∧ Disjoint σ' ({v} ∪ t) ∧ σ' ∪ ({v} ∪ t) ∈ K.faces)
      rw [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
        Finset.disjoint_union_right, Finset.disjoint_singleton_right,
        show σ' ∪ ({v} ∪ t) = insert v σ' ∪ t by
          rw [Finset.insert_eq, ← Finset.union_assoc, Finset.union_comm σ' {v}]]
      constructor
      · rintro ⟨ht, ⟨hvt, hd⟩, hu⟩
        exact ⟨⟨ht, hd, K.down_closed hu (Finset.union_subset_union_left (Finset.subset_insert _ _))
          (hne.mono Finset.subset_union_left)⟩, hvt,
          K.down_closed hu (Finset.union_subset_union_left (by simp))
            ⟨v, by simp⟩, ⟨hv, hd⟩, hu⟩
      · rintro ⟨⟨ht, hd, -⟩, hvt, -, -, hu⟩
        exact ⟨ht, ⟨hvt, hd⟩, hu⟩
    rw [hlink]
    have hk' : σ'.card + (k + 1) = n + 1 := by
      rw [Finset.card_insert_of_notMem hv] at hk; omega
    exact (isCombinatorialManifoldWithBoundary_sphere_or_ball (finite_link hK.1 σ')
      (ih hσ' hk' hj)).2 v hv'

end HandleCalculus
