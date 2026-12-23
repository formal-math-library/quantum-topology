/-
Closed discs in the space of a triangulated surface.
-/
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Cocycle
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.StarConnected
import Canon.Other.Proofs.Lemmas.Manifold.PL.DiscBall
import Canon.Other.Proofs.Lemmas.Manifold.PL.DoubleCover
import Canon.Other.Proofs.Lemmas.Manifold.PL.LevelEuler
import Canon.Other.Proofs.Lemmas.Manifold.PL.PLBall
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.DiscMotion
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.SurfaceComplex

/-!
# Closed discs in a triangulated surface

By invariance of domain an embedded closed disc of a surface is cut off: the image of the open
disc is open.  If its rim runs in the edges of the triangulation then the triangles inside form a
disc of triangles, so the disc is a piecewise affine square.

## Main results

* `NormalSurfaces.Conjugacy.isCutOffDisc_of_injective`: embedded discs are cut off.
* `NormalSurfaces.Conjugacy.exists_bijOn_plBall_of_disc`: the piecewise affine Schoenflies
  theorem in a surface.
-/

open Set Filter Metric Topology Geometry Canon Canon.TriangleSurface

namespace NormalSurfaces.Conjugacy

/-- The open disc is dense in the closed disc. -/
theorem closure_openDisc :
    closure {z : (closedBall (0 : ℂ) 1) | ‖(z : ℂ)‖ < 1} = univ := by
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  have : Subtype.val '' {z : (closedBall (0 : ℂ) 1) | ‖(z : ℂ)‖ < 1} = ball 0 1 := by
    ext z
    simp only [mem_image, mem_ball_zero_iff]
    exact ⟨fun ⟨a, ha, he⟩ => he ▸ ha,
      fun h => ⟨⟨z, mem_closedBall_zero_iff.2 h.le⟩, h, rfl⟩⟩
  rw [this, closure_ball _ one_ne_zero, Subtype.coe_preimage_self]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : SimplicialComplex ℝ E} (hM : TopManifold.IsTopologicalManifold 2 K.space)
  {δ : C((closedBall (0 : ℂ) 1), K.space)}

include hM

omit [FiniteDimensional ℝ E] in
/-- The image of the open disc under an embedding of the closed disc in a surface is open in the
surface, as the trace of an open set of the surrounding space. -/
theorem exists_isOpen_eq_image (hδ : Function.Injective δ) :
    ∃ U, IsOpen U ∧ K.space ∩ U = (fun z => (δ z : E)) '' {z | ‖(z : ℂ)‖ < 1} := by
  let π : ℂ → E := Function.extend Subtype.val (fun z => (δ z : E)) fun _ => 0
  have hπ : ∀ z : (closedBall (0 : ℂ) 1), π z = δ z := fun z =>
    Subtype.val_injective.extend_apply _ _ z
  have hmem : ∀ z ∈ ball (0 : ℂ) 1, z ∈ closedBall (0 : ℂ) 1 := fun z hz =>
    ball_subset_closedBall hz
  have hc : ContinuousOn π (ball 0 1) := by
    refine ContinuousOn.mono ?_ ball_subset_closedBall
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp δ.continuous).congr fun z => (hπ z).symm
  have hi : InjOn π (ball 0 1) := fun a ha b hb h => by
    rw [hπ ⟨a, hmem a ha⟩, hπ ⟨b, hmem b hb⟩] at h
    exact congrArg Subtype.val (hδ (Subtype.ext h))
  have hm : MapsTo π (ball 0 1) K.space := fun a ha => by
    rw [hπ ⟨a, hmem a ha⟩]
    exact (δ _).2
  have himg : π '' ball 0 1 = (fun z => (δ z : E)) '' {z | ‖(z : ℂ)‖ < 1} := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, hmem a ha⟩, mem_ball_zero_iff.1 ha, (hπ ⟨a, hmem a ha⟩).symm⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, mem_ball_zero_iff.2 ha, hπ a⟩
  choose V hV hwV hsub using
    fun w : ball (0 : ℂ) 1 => exists_isOpen_subset_image hM isOpen_ball hc hi hm w.2
  refine ⟨⋃ w, V w, isOpen_iUnion hV, himg ▸ subset_antisymm ?_ ?_⟩
  · rintro x ⟨hx, hxV⟩
    obtain ⟨w, hw⟩ := mem_iUnion.1 hxV
    exact hsub w ⟨hx, hw⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨hm ha, mem_iUnion.2 ⟨⟨a, ha⟩, hwV ⟨a, ha⟩⟩⟩

omit [FiniteDimensional ℝ E] in
/-- An embedded closed disc of a surface is cut off. -/
theorem isCutOffDisc_of_injective (hδ : Function.Injective δ) : IsCutOffDisc δ := by
  refine ⟨hδ, ?_⟩
  rintro _ ⟨hx, z, rfl⟩
  rcases (mem_closedBall_zero_iff.1 z.2).lt_or_eq with h | h
  · obtain ⟨U, hU, hUe⟩ := exists_isOpen_eq_image hM hδ
    obtain ⟨y, hyU, hy⟩ := mem_closure_iff.1 hx _ (hU.preimage continuous_subtype_val)
      (hUe.superset ⟨z, h, rfl⟩).2
    obtain ⟨w, -, hw⟩ := hUe.subset ⟨y.2, hyU⟩
    exact absurd ⟨w, Subtype.ext hw⟩ hy
  · exact ⟨z, h, rfl⟩

omit hM [FiniteDimensional ℝ E] in
/-- A continuous injection of an open set of the plane into an embedded disc of a surface has no
value on the rim. -/
theorem notMem_rim_of_plane (hδ : Function.Injective δ) {W : Set ℂ} {π : ℂ → E} (hW : IsOpen W)
    (hπ : ContinuousOn π W) (hinj : InjOn π W)
    (hmaps : MapsTo π W (range fun z => (δ z : E))) {w : ℂ} (hw : w ∈ W) :
    π w ∉ (fun z => (δ z : E)) '' {z | ‖(z : ℂ)‖ = 1} := by
  have hemb : IsClosedEmbedding fun z => (δ z : E) :=
    (continuous_subtype_val.comp δ.continuous).isClosedEmbedding
      fun a b h => hδ (Subtype.ext h)
  let e := hemb.isEmbedding.toHomeomorph
  classical
  let ψ : ℂ → ℂ := fun v =>
    if h : π v ∈ range fun z => (δ z : E) then (e.symm ⟨π v, h⟩ : ℂ) else 0
  have hψ : ∀ v ∈ W, ∃ z : (closedBall (0 : ℂ) 1), (δ z : E) = π v ∧ ψ v = z := fun v hv => by
    refine ⟨e.symm ⟨π v, hmaps hv⟩, ?_, dif_pos (hmaps hv)⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨π v, hmaps hv⟩)
  have hψc : ContinuousOn ψ W := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun v : W => e.symm ⟨π v, hmaps v.2⟩ :=
      e.symm.continuous.comp ((continuousOn_iff_continuous_domRestrict.1 hπ).subtype_mk _)
    refine (continuous_subtype_val.comp hc).congr fun v => ?_
    simp only [Function.comp_apply, domRestrict_apply, ψ, dif_pos (hmaps v.2)]
  have hψi : InjOn ψ W := fun a ha b hb h => by
    obtain ⟨z, hz, hz'⟩ := hψ a ha
    obtain ⟨z', hz₁, hz₂⟩ := hψ b hb
    rw [hz', hz₂] at h
    exact hinj ha hb (by rw [← hz, ← hz₁, Subtype.ext h])
  have hopen := Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hW hψc hψi
  rintro ⟨z, hz, hzw⟩
  obtain ⟨z', hz', hψw⟩ := hψ w hw
  obtain rfl : z = z' := hδ (Subtype.ext (hzw.trans hz'.symm))
  have hsub : ψ '' W ⊆ interior (closedBall 0 1) := interior_maximal (image_subset_iff.2 fun v hv =>
    by
    obtain ⟨z, -, hz⟩ := hψ v hv
    rw [mem_preimage, hz]
    exact z.2) hopen
  rw [interior_closedBall _ one_ne_zero] at hsub
  have hlt := mem_ball_zero_iff.1 (hsub (mem_image_of_mem ψ hw))
  rw [hψw] at hlt
  exact hlt.ne hz

omit hM [FiniteDimensional ℝ E] in
/-- Triangles which fill a disc, their open parts off the rim, are connected. -/
theorem isConnected_of_fill [DecidableEq E]
    (hδ : Function.Injective δ) {T : Finset (Finset E)} (hTK : ∀ t ∈ T, t ∈ K.faces ∧ t.card = 3)
    (hTD : ∀ t ∈ T, convexHull ℝ (t : Set E) ⊆ range fun z => (δ z : E))
    (hcov : (range fun z => (δ z : E)) = ⋃ t ∈ T, convexHull ℝ (t : Set E))
    (hoff : ∀ t ∈ T, ∀ x ∈ openFace t, x ∉ (fun z => (δ z : E)) '' {z | ‖(z : ℂ)‖ = 1}) :
    TriangleSurface.IsConnected T := by
  classical
  set δ' := fun z => (δ z : E)
  have hδ'c : Continuous δ' := continuous_subtype_val.comp δ.continuous
  set D := range δ'
  refine ⟨?_, fun s hs t ht => ?_⟩
  · by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have := hcov.subset (mem_range_self ⟨0, mem_closedBall_self zero_le_one⟩ : δ' _ ∈ D)
    rw [hemp] at this
    simp at this
  let F : Set (closedBall (0 : ℂ) 1) := δ' ⁻¹' (T.biUnion id : Finset E)
  have hF : F.Finite := (Finset.finite_toSet _).preimage fun a _ b _ h => hδ (Subtype.ext h)
  let u : ℂ → (closedBall (0 : ℂ) 1) := fun w =>
    ⟨Homeomorph.unitBall w, ball_subset_closedBall (Homeomorph.unitBall w).2⟩
  have hu : Function.Injective u := fun a b h =>
    Homeomorph.unitBall.injective (Subtype.ext (congrArg Subtype.val h :))
  have huc : Continuous u := by fun_prop
  have hpre : IsPreconnected (δ' '' (u '' (u ⁻¹' F)ᶜ)) := by
    refine IsPreconnected.image (IsPreconnected.image ?_ u huc.continuousOn) δ' hδ'c.continuousOn
    refine ((hF.preimage hu.injOn).countable.isPathConnected_compl_of_one_lt_rank
      ?_).isConnected.isPreconnected
    rw [Complex.rank_real_complex]
    exact Cardinal.one_lt_two
  refine reflTransGen_adj_of_isPreconnected hTK hpre ?_ (fun t' ht' => ?_)
    (fun x hx f hf hxf => ⟨?_, fun _ => trivial⟩) hs ht
  · rintro _ ⟨z, -, rfl⟩
    exact hcov.subset (mem_range_self z)
  · obtain ⟨y, hy⟩ := openFace_nonempty (K.nonempty_of_mem_faces (hTK t' ht').1)
    obtain ⟨z, hz⟩ := hTD t' ht' (openFace_subset_convexHull t' hy)
    have hlt : ‖(z : ℂ)‖ < 1 := (mem_closedBall_zero_iff.1 z.2).lt_of_ne fun h =>
      hoff t' ht' y hy ⟨z, h, hz⟩
    refine ⟨y, ⟨z, ⟨Homeomorph.unitBall.symm ⟨z, mem_ball_zero_iff.2 hlt⟩, fun hF' => ?_,
      Subtype.ext (by simp [u])⟩, hz⟩, openFace_subset_convexHull t' hy⟩
    have hzF : z ∈ F := by simpa [u] using hF'
    rw [mem_preimage, hz, Finset.mem_coe, Finset.mem_biUnion] at hzF
    obtain ⟨t'', ht'', hyt⟩ := hzF
    have hyf : ({y} : Finset E) ∈ K.faces := K.down_closed (hTK t'' ht'').1
      (Finset.singleton_subset_iff.2 hyt) (Finset.singleton_nonempty y)
    have := congrArg Finset.card (face_eq_of_mem_openFace (hTK t' ht').1 hyf hy
      (by rw [openFace_singleton]; rfl))
    rw [(hTK t' ht').2, Finset.card_singleton] at this
    omega
  · obtain ⟨z, ⟨w, hw, rfl⟩, rfl⟩ := hx
    by_contra hlt
    obtain ⟨p, rfl⟩ := Finset.card_eq_one.1
      (show f.card = 1 by have := (K.nonempty_of_mem_faces hf).card_pos; omega)
    rw [openFace_singleton, mem_singleton_iff] at hxf
    obtain ⟨t', ht', hxt⟩ := mem_iUnion₂.1 (hcov.subset (mem_range_self (u w)))
    have hsub := face_subset_of_mem hf (hTK t' ht').1
      (show δ' (u w) ∈ openFace ({p} : Finset E) by rw [openFace_singleton, hxf]; rfl) hxt
    refine hw ?_
    show δ' (u w) ∈ ((T.biUnion id : Finset E) : Set E)
    rw [hxf]
    exact Finset.mem_biUnion.2 ⟨t', ht', hsub (Finset.mem_singleton_self p)⟩

omit hM [FiniteDimensional ℝ E] in
/-- Triangles which fill a disc with rim in the edges have a boundary edge. -/
theorem boundary_nonempty_of_fill [DecidableEq E] (hK : K.faces.Finite)
    (hδ : Function.Injective δ) {T : Finset (Finset E)} (hTK : ∀ t ∈ T, t ∈ K.faces ∧ t.card = 3)
    (hT : ∀ t ∈ T, t ∈ topFaces hK 2)
    (hTD : ∀ t ∈ T, convexHull ℝ (t : Set E) ⊆ range fun z => (δ z : E))
    (hcov : (range fun z => (δ z : E)) = ⋃ t ∈ T, convexHull ℝ (t : Set E))
    (hrim : (fun z => (δ z : E)) '' {z | ‖(z : ℂ)‖ = 1} ⊆
      ⋃ e ∈ {e ∈ K.faces | e.card ≤ 2}, convexHull ℝ (e : Set E)) :
    (boundary T).Nonempty := by
  classical
  set δ' := fun z => (δ z : E)
  set rim := δ' '' {z : (closedBall (0 : ℂ) 1) | ‖(z : ℂ)‖ = 1}
  obtain ⟨x, hxr, hxv⟩ : ∃ x ∈ rim, x ∉ (T.biUnion id : Finset E) := by
    by_contra! hall
    have hinf : rim.Infinite := by
      refine Set.Infinite.image (fun a _ b _ h => hδ (Subtype.ext h)) ?_
      refine Set.Infinite.of_image Subtype.val ?_
      have : Subtype.val '' {z : (closedBall (0 : ℂ) 1) | ‖(z : ℂ)‖ = 1} = sphere 0 1 := by
        ext z
        simp only [mem_image, mem_sphere_zero_iff_norm]
        exact ⟨fun ⟨a, ha, he⟩ => he ▸ ha,
          fun h => ⟨⟨z, mem_closedBall_zero_iff.2 h.le⟩, h, rfl⟩⟩
      rw [this]
      have h2 : 1 < Module.rank ℝ ℂ := by
        rw [Complex.rank_real_complex]
        exact Cardinal.one_lt_two
      refine (isConnected_sphere h2 0 zero_le_one).isPreconnected.infinite_of_nontrivial
        ⟨1, by simp, -1, by simp, by norm_num⟩
    exact hinf ((T.biUnion id).finite_toSet.subset hall)
  obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 (hrim hxr)
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 (hcov.subset (image_subset_range _ _ hxr))
  obtain ⟨f, hft, hf, hxf⟩ := exists_mem_openFace hxt
  have hfK := K.down_closed (hTK t ht).1 hft hf
  have hfe := Finset.card_le_card (face_subset_of_mem hfK he.1 hxf hxe)
  have hf2 : f.card = 2 := by
    have := he.2
    by_contra hne
    obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 (show f.card = 1 by have := hf.card_pos; omega)
    rw [openFace_singleton, mem_singleton_iff] at hxf
    exact hxv (Finset.mem_biUnion.2 ⟨t, ht, hxf ▸ hft (Finset.mem_singleton_self p)⟩)
  refine ⟨f, Finset.mem_filter.2 ⟨mem_edges.2 ⟨hf2, t, ht, hft⟩, ?_⟩⟩
  by_contra hne
  obtain ⟨s, hs, hst⟩ := Finset.exists_mem_ne (show 1 < degree T f by
    have : 0 < degree T f := Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, hft⟩⟩
    omega) t
  obtain ⟨hs, hfs⟩ := Finset.mem_filter.1 hs
  obtain ⟨W, π, w, hW, hw, rfl, hπ, hinj, hmaps⟩ := exists_hinge hK
    (hT t ht) (hT s hs) hst.symm hf2 hft hfs hxf
  refine notMem_rim_of_plane hδ hW hπ.continuousOn hinj (fun v hv => ?_) hw hxr
  rcases hmaps hv with (h | h) | h
  · exact hTD t ht (convexHull_mono (Finset.coe_subset.2 hft) (openFace_subset_convexHull f h))
  · exact hTD t ht (openFace_subset_convexHull t h)
  · exact hTD s hs (openFace_subset_convexHull s h)

omit hM in
/-- Triangles which fill a disc have no cocycles but coboundaries. -/
theorem hasTrivialCocycles_of_fill [DecidableEq E] (hK : K.faces.Finite)
    (hδ : Function.Injective δ) {T : Finset (Finset E)} (hTK : ∀ t ∈ T, t ∈ K.faces ∧ t.card = 3)
    (hTD : ∀ t ∈ T, convexHull ℝ (t : Set E) ⊆ range fun z => (δ z : E))
    (hcov : (range fun z => (δ z : E)) = ⋃ t ∈ T, convexHull ℝ (t : Set E)) :
    HasTrivialCocycles T := by
  classical
  set δ' := fun z => (δ z : E)
  have hδ'c : Continuous δ' := continuous_subtype_val.comp δ.continuous
  set D := range δ'
  have hDK : D ⊆ K.space := range_subset_iff.2 fun z => (δ z).2
  intro κ hκ
  have hTspace : ∀ f ∈ K.faces, (openFace f ∩ D).Nonempty → convexHull ℝ (f : Set E) ⊆ D := by
    rintro f hf ⟨x, hxf, hxD⟩
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 (hcov.subset hxD)
    exact (convexHull_mono (Finset.coe_subset.2
      (face_subset_of_mem hf (hTK t ht).1 hxf hxt))).trans (hTD t ht)
  obtain ⟨L, hLfin, hLspace, hLfaces⟩ := exists_subcomplex_space hK hDK hTspace
  let κ' : E → E → ZMod 2 := fun x y => if x = y then 0 else κ {x, y}
  have hκ' : IsEdgeCocycle L κ' := by
    intro s hs x hx y hy z hz
    rcases eq_or_ne x y with rfl | hxy
    · simp [κ']
    rcases eq_or_ne y z with rfl | hyz
    · simp [κ']
    rcases eq_or_ne x z with rfl | hxz
    · simp [κ', hxy, hxy.symm, Finset.pair_comm, CharTwo.add_self_eq_zero]
    obtain ⟨hsK, hsD⟩ := (hLfaces s).1 hs
    obtain ⟨c, hc⟩ := openFace_nonempty (K.nonempty_of_mem_faces hsK)
    obtain ⟨t, ht, hct⟩ := mem_iUnion₂.1 (hcov.subset (hsD (openFace_subset_convexHull s hc)))
    have hst : s ⊆ t := face_subset_of_mem hsK (hTK t ht).1 hc hct
    have hY : ({x, y, z} : Finset E) = t :=
      Finset.eq_of_subset_of_card_le
        (by simp [Finset.insert_subset_iff, hst hx, hst hy, hst hz])
        (by rw [(hTK t ht).2, Finset.card_eq_three.2 ⟨x, y, z, hxy, hxz, hyz, rfl⟩])
    have hsum := hκ t ht
    have hpc : t.powersetCard 2 = {{x, y}, {x, z}, {y, z}} := by
      subst hY
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;>
          simp [Finset.mem_powersetCard, hxy, hxz, hyz,
            Finset.insert_subset_iff]
      · rw [Finset.card_powersetCard, (hTK _ ht).2, Finset.card_eq_three.2
          ⟨_, _, _, ?_, ?_, ?_, rfl⟩]
        · rfl
        all_goals
          intro h
          have h' := Finset.coe_inj.2 h
          simp [Set.pair_eq_pair_iff, hxy, hxz, hyz, hxy.symm, hyz.symm] at h'
    rw [hpc, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton] at hsum
    · simp only [κ', hxy, hyz, hxz, if_false]
      exact CharTwo.add_eq_zero.1 (by rw [← hsum]; ring)
    all_goals
      simp only [Finset.mem_insert, Finset.mem_singleton, ← Finset.coe_inj, Finset.coe_pair,
        Set.pair_eq_pair_iff]
      simp [hxy, hxz, hyz, hxy.symm, hyz.symm]
  set V := hLfin.toFinset.biUnion id
  have hV : ∀ s ∈ L.faces, s ⊆ V := fun s hs x hx =>
    Finset.mem_biUnion.2 ⟨s, hLfin.mem_toFinset.2 hs, hx⟩
  let G : C((closedBall (0 : ℂ) 1), L.space) :=
    ⟨fun z => ⟨δ' z, hLspace.symm ▸ mem_range_self z⟩, hδ'c.subtype_mk _⟩
  have := (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have := (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  obtain ⟨z₀, hz₀, hz₀'⟩ := (DoubleCover.image_fst hκ' hV).superset
    (G ⟨0, mem_closedBall_self zero_le_one⟩).2
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    (DoubleCover.isCoveringMap_restrict hκ' hV hLfin).existsUnique_continuousMap_lifts G
      ⟨0, mem_closedBall_self zero_le_one⟩ ⟨z₀, hz₀⟩ (Subtype.ext hz₀')
  have hemb : IsClosedEmbedding δ' :=
    hδ'c.isClosedEmbedding fun a b h => hδ (Subtype.ext h)
  let e := hemb.isEmbedding.toHomeomorph
  let σ := fun x : E => if h : x ∈ D then (F (e.symm ⟨x, h⟩)).1 else z₀
  have hσval : ∀ x (h : x ∈ D), σ x = (F (e.symm ⟨x, h⟩)).1 := fun x h => by simp [σ, h]
  have hσc : ContinuousOn σ D := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (F.continuous.comp e.symm.continuous)).congr
      fun x => (hσval x.1 x.2).symm
  obtain ⟨ψ, hψ⟩ := DoubleCover.exists_coboundary_of_section hκ' hV hLfin (σ := σ) (S := D)
    hσc (fun x hx => hσval x hx ▸ (F _).2) fun x hx => by
      rw [hσval x hx]
      exact (congrArg Subtype.val (congrFun hF (e.symm ⟨x, hx⟩))).trans
        (congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩))
  refine ⟨ψ, fun X hX => ?_⟩
  obtain ⟨hX2, Y, hY, hXY⟩ := mem_edges.1 hX
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hX2
  have := hψ Y ((hLfaces Y).2 ⟨(hTK Y hY).1, hTD Y hY⟩) (hTD Y hY) a (hXY (by simp)) b
    (hXY (by simp))
  rw [Finset.sum_pair hab, ← this]
  simp [κ', hab]

omit hM [FiniteDimensional ℝ E] in
/-- A piecewise affine square which is the disc carries the rim onto the rim. -/
theorem image_plSphere_eq (hδ : Function.Injective δ) {j : (Fin 2 → ℝ) → E}
    (hj' : IsPiecewiseAffineBijOn j (plBall 2) (range fun z => (δ z : E))) :
    j '' plSphere 1 = (fun z => (δ z : E)) '' {z | ‖(z : ℂ)‖ = 1} := by
  classical
  set δ' := fun z => (δ z : E) with hδ'
  have hδ'c : Continuous δ' := continuous_subtype_val.comp δ.continuous
  set D := range δ'
  have hcP : IsCompact (plBall 2) := isCompact_plBall 2
  have := isCompact_iff_compactSpace.1 hcP
  let J := ((hj'.isPiecewiseAffineOn.1.mapsToRestrict hj'.bijOn.mapsTo).homeoOfEquivCompactToT2
    (f := hj'.bijOn.equiv j)).symm
  have hJ : ∀ x : D, j (J x) = x := fun x =>
    congrArg Subtype.val ((hj'.bijOn.equiv j).apply_symm_apply x)
  let L : ℂ ≃L[ℝ] (Fin 2 → ℝ) := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.trans
    (EuclideanSpace.equiv (Fin 2) ℝ)
  have hball : ∀ v : ℂ, L v ∈ ball (0 : Fin 2 → ℝ) 1 → L v ∈ plBall 2 := fun v hv => by
    rw [plBall_eq_closedBall]
    exact ball_subset_closedBall hv
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨z, hz⟩ := hj'.bijOn.mapsTo hs.1
    refine ⟨z, (mem_closedBall_zero_iff.1 z.2).eq_of_not_lt fun hlt => ?_, hz⟩
    let π : ℂ → Fin 2 → ℝ := fun w =>
      if h : w ∈ closedBall (0 : ℂ) 1 then (J ⟨δ' ⟨w, h⟩, mem_range_self _⟩ : Fin 2 → ℝ) else 0
    have hπc : ContinuousOn π (ball 0 1) := by
      refine ContinuousOn.mono ?_ ball_subset_closedBall
      rw [continuousOn_iff_continuous_domRestrict]
      refine (continuous_subtype_val.comp (J.continuous.comp
        (hδ'c.subtype_mk fun w => mem_range_self w))).congr fun w => ?_
      simp only [Function.comp_apply, domRestrict_apply, π, dif_pos w.2]
    have hπi : InjOn π (ball 0 1) := fun a ha b hb h => by
      simp only [π, dif_pos (ball_subset_closedBall ha), dif_pos (ball_subset_closedBall hb)] at h
      exact congrArg Subtype.val
        (hδ (Subtype.ext (congrArg Subtype.val (J.injective (Subtype.ext h)) :)))
    have hsub : π '' ball 0 1 ⊆ interior (plBall 2) := interior_maximal (image_subset_iff.2
      fun w hw => by
        rw [mem_preimage, show π w = _ from dif_pos (ball_subset_closedBall hw)]
        exact (J _).2)
      (Brouwer.isOpen_image_of_injOn_of_finrank_eq
        (by rw [Complex.finrank_real_complex, Module.finrank_fin_fun]) isOpen_ball hπc hπi)
    have hsJ : π z = s := by
      simp only [π, dif_pos z.2, Subtype.coe_eta]
      refine hj'.bijOn.injOn (J _).2 hs.1 ?_
      rw [hJ]
      exact hz
    have hs1 := hsub (mem_image_of_mem π (mem_ball_zero_iff.2 hlt))
    rw [hsJ, plBall_eq_closedBall, interior_closedBall _ one_ne_zero] at hs1
    have hs2 := (plSphere_eq_sphere 1).subset hs
    exact ne_of_lt (mem_ball.1 hs1) (mem_sphere.1 hs2)
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨s, hs, hsz⟩ := hj'.bijOn.surjOn (mem_range_self z)
    refine ⟨s, ?_, hsz⟩
    rw [plSphere_eq_sphere]
    refine mem_sphere.2 (le_antisymm ((plBall_eq_closedBall 2).subset hs) (not_lt.1 fun hlt => ?_))
    refine notMem_rim_of_plane hδ (π := j ∘ L) (isOpen_ball.preimage L.continuous)
      (hj'.isPiecewiseAffineOn.1.comp L.continuous.continuousOn hball)
      (hj'.bijOn.injOn.comp L.injective.injOn hball) (fun v hv => hj'.bijOn.mapsTo (hball v hv))
      (show L.symm s ∈ L ⁻¹' ball 0 1 by simpa using hlt) ⟨z, hz, ?_⟩
    simp [hsz, hδ']

/-- **The piecewise affine Schoenflies theorem in a surface**: a closed disc whose rim runs in
the edges of the triangulation is a piecewise affine square, rim to rim. -/
theorem exists_bijOn_plBall_of_disc (hK : K.faces.Finite) (hδ : Function.Injective δ)
    (hrim : (fun z => (δ z : E)) '' {z | ‖(z : ℂ)‖ = 1} ⊆
      ⋃ e ∈ {e ∈ K.faces | e.card ≤ 2}, convexHull ℝ (e : Set E)) :
    ∃ j, IsPiecewiseAffineBijOn j (plBall 2) (range fun z => (δ z : E)) ∧
      j '' plSphere 1 = (fun z => (δ z : E)) '' {z | ‖(z : ℂ)‖ = 1} := by
  classical
  set δ' := fun z => (δ z : E) with hδ'
  have hδ'c : Continuous δ' := continuous_subtype_val.comp δ.continuous
  set rim := δ' '' {z : (closedBall (0 : ℂ) 1) | ‖(z : ℂ)‖ = 1}
  set D := range δ'
  have hDc : IsClosed D := (isCompact_range hδ'c).isClosed
  have hDK : D ⊆ K.space := range_subset_iff.2 fun z => (δ z).2
  obtain ⟨U, hU, hUe⟩ := exists_isOpen_eq_image hM hδ
  have hsplit : ∀ z, δ' z ∈ U ∨ δ' z ∈ rim := fun z =>
    (mem_closedBall_zero_iff.1 z.2).lt_or_eq.imp (fun h => (hUe.superset ⟨z, h, rfl⟩).2)
      fun h => ⟨z, h, rfl⟩
  -- an open triangle misses the rim
  have hoff : ∀ t ∈ topFaces hK 2, ∀ x ∈ openFace t, x ∉ rim := by
    intro t ht x hx hxr
    obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 (hrim hxr)
    obtain ⟨htf, htc⟩ := (mem_topFaces hK).1 ht
    have := Finset.card_le_card (face_subset_of_mem htf he.1 hx hxe)
    have := he.2
    omega
  -- the triangles inside
  set T := (topFaces hK 2).filter fun t : Finset E => convexHull ℝ (t : Set E) ⊆ D
  have hin : ∀ t ∈ topFaces hK 2, (openFace t ∩ D).Nonempty → t ∈ T := by
    intro t ht hne
    refine Finset.mem_filter.2 ⟨ht, ?_⟩
    have hopen : openFace t ⊆ D := by
      by_contra hnot
      obtain ⟨y, hy, hyD⟩ := not_subset.1 hnot
      obtain ⟨x, hx, z, hzx⟩ := hne
      obtain ⟨w, hw, hwU, hwD⟩ := (convex_openFace t).isPreconnected U Dᶜ hU hDc.isOpen_compl
        (fun w hw => (em (w ∈ D)).imp (fun ⟨z, hz⟩ => hz ▸ (hsplit z).resolve_right
          fun h => hoff t ht w hw (hz ▸ h)) id)
        ⟨x, hx, hzx ▸ (hsplit z).resolve_right fun h => hoff t ht x hx (hzx ▸ h)⟩ ⟨y, hy, hyD⟩
      obtain ⟨z', -, hz'⟩ := hUe.subset ⟨openFace_subset_space ((mem_topFaces hK).1 ht).1 hw, hwU⟩
      exact hwD ⟨z', hz'⟩
    refine fun y hy => hDc.closure_subset (mem_closure_iff.2 fun V hV hyV => ?_)
    obtain ⟨z, hz, hzV⟩ := exists_mem_openFace_inter hy hV hyV
    exact ⟨z, hzV, hopen hz⟩
  have hTK : ∀ t ∈ T, t ∈ K.faces ∧ t.card = 3 := fun t ht =>
    (mem_topFaces hK).1 (Finset.mem_filter.1 ht).1
  have hTD : ∀ t ∈ T, convexHull ℝ (t : Set E) ⊆ D := fun t ht => (Finset.mem_filter.1 ht).2
  have hcov : D = ⋃ t ∈ T, convexHull ℝ (t : Set E) := by
    refine subset_antisymm ?_ (iUnion₂_subset hTD)
    show range δ' ⊆ _
    rw [← image_univ, ← closure_openDisc]
    refine (image_closure_subset_closure_image hδ'c).trans (closure_minimal ?_
      (T.finite_toSet.isClosed_biUnion fun t _ => t.finite_toSet.isClosed_convexHull ℝ))
    rintro x ⟨z, hz, rfl⟩
    obtain ⟨hxK, hxU⟩ := hUe.superset ⟨z, hz, rfl⟩
    obtain ⟨f, hf, hxf⟩ := exists_face_mem_openFace K hxK
    obtain ⟨t, ht, hft⟩ := exists_triangle_superset hK hM hf
    have hxt := convexHull_mono (Finset.coe_subset.2 hft) (openFace_subset_convexHull f hxf)
    obtain ⟨y, hy, hyU⟩ := exists_mem_openFace_inter hxt hU hxU
    obtain ⟨z', -, hz'⟩ :=
      hUe.subset ⟨openFace_subset_space ((mem_topFaces hK).1 ht).1 hy, hyU⟩
    exact mem_biUnion (hin t ht ⟨y, hy, z', hz'⟩) hxt
  have hd : ∀ e ∈ edges T, degree T e ≤ 2 := fun e he =>
    degree_le_two hK hM (Finset.filter_subset _ _) he
  have hconn : IsConnected T :=
    isConnected_of_fill hδ hTK hTD hcov fun t ht => hoff t (Finset.mem_filter.1 ht).1
  have hb : (boundary T).Nonempty :=
    boundary_nonempty_of_fill hK hδ hTK (fun t ht => (Finset.mem_filter.1 ht).1) hTD hcov hrim
  have hco : HasTrivialCocycles T := hasTrivialCocycles_of_fill hK hδ hTK hTD hcov
  have h3 := fun t ht => (hTK t ht).2
  have hdisc : TriangleSurface.IsDisc T := isDisc_of_eulerChar_eq_one h3 hd hconn hb
    ((isAcyclic_iff_eulerChar_eq_one h3 hd hconn hb).1 (isAcyclic_of_cocycles hco))
  obtain ⟨j, hj, -⟩ := hdisc.exists_bijOn_plBall (g := id)
    (fun t ht => K.indep (hTK t ht).1) fun s hs t ht => by
      simpa [Finset.coe_inter] using K.inter_subset_convexHull (hTK s hs).1 (hTK t ht).1
  have hj' : IsPiecewiseAffineBijOn j (plBall 2) D := by
    convert hj using 1
    simpa using hcov
  exact ⟨j, hj', image_plSphere_eq hδ hj'⟩

end NormalSurfaces.Conjugacy
