/-
The rim of a listed surface is its boundary.
-/
import Canon.Lemmas.TopManifold.Double
import Canon.Surface.ConjugacyProblem.Proofs.Double.Listed
import Canon.Surface.ConjugacyProblem.Proofs.Double.RimCycles
import Canon.TopManifold.Double

/-!
# The rim of a listed surface

In a surface a point is on the boundary exactly when no continuous injection of an open set of
the plane passes through it, and no point of the boundary is isolated in it.  So for a listed
surface the boundary is the union of the edges that lie in one triangle only, which are the rim
edges of the program: the two copies in the double are glued along the boundary.

## Main results

* `NormalSurfaces.Conjugacy.mem_boundary_iff_forall`: boundary points and plane injections.
* `NormalSurfaces.Conjugacy.mem_boundary_iff_mem_edge`: the boundary of a listed surface.
* `NormalSurfaces.Conjugacy.boundary_eq_empty_of_rimPairs`,
  `NormalSurfaces.Conjugacy.mem_faceSpace_shared_iff`, `isGluedDouble_sideEmb`,
  `exists_homeomorph_of_rimPairs_eq_nil`: the double.
-/

open Set Filter Topology Manifold3 Canon Canon.TriangleSurface AbstractSimplicialComplex

namespace NormalSurfaces.Conjugacy

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}

omit [NormedSpace ℝ E] in
/-- A point of a surface is on the boundary exactly when no continuous injection of an open set
of the plane passes through it. -/
theorem mem_boundary_iff_forall (hM : TopManifold.IsTopologicalManifold 2 S) (x : S) :
    x ∈ TopManifold.boundary 2 S ↔ ∀ (W : Set ℂ) (π : ℂ → E), IsOpen W → ContinuousOn π W →
      InjOn π W → MapsTo π W S → (x : E) ∉ π '' W := by
  classical
  constructor
  · rintro ⟨Φ, hΦ, h0⟩ W π hW hπ hinj hmaps ⟨w, hw, hwx⟩
    obtain ⟨O, hO, hOs⟩ := isOpen_induced_iff.1 Φ.open_source
    have hsrc : ∀ p : S, p ∈ Φ.source ↔ (p : E) ∈ O := fun p => by rw [← hOs]; rfl
    let F : ℂ → EuclideanSpace ℝ (Fin 2) := fun z =>
      if h : π z ∈ S then (Φ ⟨π z, h⟩).1 else 0
    have hW' : IsOpen (W ∩ π ⁻¹' O) := hπ.isOpen_inter_preimage hW hO
    have hF : ContinuousOn F (W ∩ π ⁻¹' O) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hc : Continuous fun p : (W ∩ π ⁻¹' O : Set ℂ) => Φ ⟨π p, hmaps p.2.1⟩ :=
        Φ.continuousOn.comp_continuous
          ((hπ.comp_continuous continuous_subtype_val fun p => p.2.1).subtype_mk _)
          fun p => (hsrc _).2 p.2.2
      exact (continuous_subtype_val.comp hc).congr fun p => by simp [F, hmaps p.2.1]
    have hFinj : InjOn F (W ∩ π ⁻¹' O) := fun a ha b hb h => by
      simp only [F, dif_pos (hmaps ha.1), dif_pos (hmaps hb.1)] at h
      exact hinj ha.1 hb.1 (congrArg Subtype.val
        (Φ.injOn ((hsrc ⟨π a, hmaps ha.1⟩).2 ha.2) ((hsrc ⟨π b, hmaps hb.1⟩).2 hb.2)
          (Subtype.ext h)))
    have hfin : Module.finrank ℝ ℂ = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
    have hopen := Brouwer.isOpen_image_of_injOn_of_finrank_eq hfin hW' hF hFinj
    have hwO : π w ∈ O := hwx ▸ (hsrc x).1 hΦ
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (F w) (mem_image_of_mem F ⟨hw, hwO⟩)
    have hF0 : (F w) 0 = 0 := by
      simp only [F, dif_pos (hmaps hw)]
      rw [show (⟨π w, hmaps hw⟩ : S) = x from Subtype.ext hwx]
      exact h0
    obtain ⟨z, hz, hzv⟩ := hball (show F w + EuclideanSpace.single 0 (-(ε / 2)) ∈ _ from by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, PiLp.norm_single, norm_neg,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith)
    have h : (0 : ℝ) ≤ (F z) 0 := by
      simp only [F, dif_pos (hmaps hz.1)]
      exact (Φ ⟨π z, hmaps hz.1⟩).2
    rw [hzv] at h
    simp [hF0] at h
    linarith
  · intro hno
    obtain ⟨Φ, hΦ⟩ := hM.exists_halfSpace_chart x
    by_contra hx
    have h0 : 0 < (Φ x).1 0 := lt_of_le_of_ne (Φ x).2
      fun h => hx ⟨Φ, hΦ, h.symm⟩
    let ψ := Complex.orthonormalBasisOneI.repr
    obtain ⟨N, hN, hNt⟩ := isOpen_induced_iff.1 Φ.open_target
    let W : Set ℂ := ψ ⁻¹' (N ∩ {y | 0 < y 0})
    let π : ℂ → E := fun z =>
      if h : 0 ≤ (ψ z) 0 then (Φ.symm ⟨ψ z, h⟩).1 else 0
    have htgt : ∀ z (hz : z ∈ W), (⟨ψ z, hz.2.le⟩ : EuclideanHalfSpace 2) ∈ Φ.target :=
      fun z hz => hNt.subset hz.1
    refine hno W π ((hN.inter (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0))).preimage
      ψ.continuous) ?_ (fun a ha b hb h => ?_) (fun z hz => ?_) ⟨ψ.symm (Φ x).1, ⟨?_, ?_⟩, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have hc : Continuous fun p : W => Φ.symm ⟨ψ p.1, p.2.2.le⟩ :=
        Φ.continuousOn_symm.comp_continuous
          ((ψ.continuous.comp continuous_subtype_val).subtype_mk _) fun p => htgt _ p.2
      refine (continuous_subtype_val.comp hc).congr fun p => ?_
      simp only [π, Function.comp_apply, Set.domRestrict_apply]
      rw [dif_pos p.2.2.le]
    · have ha' : 0 ≤ (ψ a) 0 := le_of_lt (show (0 : ℝ) < (ψ a) 0 from ha.2)
      have hb' : 0 ≤ (ψ b) 0 := le_of_lt (show (0 : ℝ) < (ψ b) 0 from hb.2)
      simp only [π, dif_pos ha', dif_pos hb'] at h
      exact ψ.injective (congrArg Subtype.val
        (Φ.symm.injOn (htgt a ha) (htgt b hb) (Subtype.ext h)))
    · simp only [π, dif_pos (le_of_lt (show (0 : ℝ) < (ψ z) 0 from hz.2))]
      exact (Φ.symm _).2
    · rw [ψ.apply_symm_apply]
      exact hNt.superset (Φ.map_source hΦ)
    · show 0 < (ψ (ψ.symm (Φ x).1)) 0
      rwa [ψ.apply_symm_apply]
    · have h : 0 ≤ (ψ (ψ.symm (Φ x).1)) 0 := by rw [ψ.apply_symm_apply]; exact h0.le
      simp only [π, dif_pos h]
      rw [show (⟨ψ (ψ.symm (Φ x).1), h⟩ : EuclideanHalfSpace 2) = Φ x from
        Subtype.ext (ψ.apply_symm_apply _), Φ.left_inv hΦ]

/-- No point of the boundary of a surface is isolated in it. -/
theorem exists_ne_mem_boundary {X : Type*} [TopologicalSpace X] {x : X}
    (hx : x ∈ TopManifold.boundary 2 X) {U : Set X} (hU : U ∈ 𝓝 x) :
    ∃ y ∈ U, y ≠ x ∧ y ∈ TopManifold.boundary 2 X := by
  obtain ⟨Φ, hΦ, h0⟩ := hx
  let γ : ℝ → EuclideanHalfSpace 2 := fun s =>
    ⟨(Φ x).1 + EuclideanSpace.single 1 s, by simpa using (Φ x).2⟩
  have hγc : Continuous γ := by
    refine Continuous.subtype_mk (continuous_const.add ?_) _
    exact (PiLp.continuous_toLp 2 fun _ : Fin 2 => ℝ).comp
      (continuous_single (A := fun _ : Fin 2 => ℝ) 1)
  have hγ0 : γ 0 = Φ x := Subtype.ext (by simp [γ])
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ Φ.target ∧ Φ.symm (γ s) ∈ U := by
    refine (hγc.tendsto' 0 _ hγ0).eventually
      (show ∀ᶠ p in 𝓝 (Φ x), p ∈ Φ.target ∧ Φ.symm p ∈ U from
        Filter.Eventually.and (Φ.open_target.mem_nhds (Φ.map_source hΦ)) ?_)
    exact (Φ.continuousAt_symm (Φ.map_source hΦ)).preimage_mem_nhds
      (by rwa [Φ.left_inv hΦ])
  obtain ⟨s, ⟨hst, hsU⟩, hs⟩ :=
    (Filter.Eventually.and (nhdsWithin_le_nhds hev) eventually_mem_nhdsWithin :
      ∀ᶠ s in 𝓝[≠] (0 : ℝ), (γ s ∈ Φ.target ∧ Φ.symm (γ s) ∈ U) ∧ s ∈ ({0}ᶜ : Set ℝ)).exists
  refine ⟨_, hsU, fun h => hs ?_, Φ, Φ.map_target hst, ?_⟩
  · have := congrArg (fun y : EuclideanHalfSpace 2 => y.1 1)
      ((Φ.right_inv hst).symm.trans (congrArg Φ h))
    simpa [γ] using this
  · rw [Φ.right_inv hst]
    simpa [γ] using h0

end Surface

variable {c : ℕ × List (List ℕ)}

/-- The coordinates of a point of an open face. -/
theorem apply_pos_iff_of_mem_openFace {n : ℕ} {s : Finset (Fin n)} {x : Fin n → ℝ}
    (hx : x ∈ openFace (s.map unitVertex)) (i : Fin n) :
    (i ∈ s → 0 < x i) ∧ (i ∉ s → x i = 0) := by
  classical
  obtain ⟨w, hw, -, rfl⟩ := hx
  simp only [Finset.sum_map, Finset.sum_apply, Pi.smul_apply, unitVertex_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  exact ⟨fun h => by simpa [h] using hw _ (Finset.mem_map_of_mem _ h), fun h => by simp [h]⟩

/-- **Without rim the side is the whole double.** -/
theorem exists_homeomorph_of_rimPairs_eq_nil (h : rimPairs c = []) :
    ∃ e : tetrahedraSpace c ≃ₜ ListedDouble c, ∀ k x, sideEmb c k x = e x := by
  have := compactSpace_tetrahedraSpace (d := c)
  have hshare : ∀ k x, sideEmb c k x = sideEmb c false x := fun k x =>
    sideEmb_eq_iff.2 ⟨rfl, .inr (by
      obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 ((faceSpace_listed c).superset x.2)
      exact mem_iUnion₂.2 ⟨s, ⟨hs, .inl h⟩, hxs⟩)⟩
  have hbij : Function.Bijective (sideEmb c false) := by
    refine ⟨fun x y h => (sideEmb_eq_iff.1 h).1, fun p => ?_⟩
    obtain ⟨k, x, rfl⟩ := sideEmb_surjective p
    exact ⟨x, (hshare k x).symm⟩
  exact ⟨(sideEmb c false).continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij),
    hshare⟩

variable (hM : TopManifold.IsTopologicalManifold 2 (tetrahedraSpace c))

include hM

/-- A point in the open face of an edge with one triangle is on the boundary. -/
theorem mem_boundary_of_mem_openFace {e : Finset (Fin (c.1 + 1) → ℝ)}
    (he : e ∈ boundary (topFaces (finite_faces_listComplex c) 2)) {x : tetrahedraSpace c}
    (hx : x.1 ∈ openFace e) : x ∈ TopManifold.boundary 2 (tetrahedraSpace c) := by
  classical
  have hK := finite_faces_listComplex c
  have hMK := isTopologicalManifold_space_listComplex hM
  obtain ⟨hedge, hdeg⟩ := Finset.mem_filter.1 he
  obtain ⟨he2, t, ht, het⟩ := mem_edges.1 hedge
  have htK := (mem_topFaces hK).1 ht
  have heK : e ∈ (listComplex c).faces :=
    (listComplex c).down_closed htK.1 het (Finset.card_pos.1 (by omega))
  obtain ⟨se, rfl⟩ := exists_map_eq_of_mem_faces c heK
  obtain ⟨st, rfl⟩ := exists_map_eq_of_mem_faces c htK.1
  rw [Finset.card_map] at he2
  have hst : st.card = 3 := (Finset.card_map _).symm.trans htK.2
  obtain ⟨k, hk, hst'⟩ : ∃ k, k ∉ se ∧ st = insert k se := by
    obtain ⟨k, hk⟩ := Finset.card_eq_one.1 (show (st \ se).card = 1 by
      rw [Finset.card_sdiff_of_subset (Finset.map_subset_map.1 het)]; omega)
    refine ⟨k, (Finset.mem_sdiff.1 (hk.symm ▸ Finset.mem_singleton_self k)).2, ?_⟩
    rw [Finset.insert_eq, ← hk, Finset.sdiff_union_of_subset (Finset.map_subset_map.1 het)]
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 he2
  obtain ⟨U, hU, hxU, hUf⟩ := exists_star_nhds hK heK hx
  -- near the point the surface is in the triangle
  have hnear : ∀ y ∈ tetrahedraSpace c ∩ U,
      y ∈ closedSimplex st := by
    intro y hy
    obtain ⟨u, hu, heu, hyu⟩ := hUf y ⟨(space_listComplex c).symm ▸ hy.1, hy.2⟩
    rw [← convexHull_map_unitVertex]
    refine convexHull_mono (Finset.coe_subset.2 ?_) (openFace_subset_convexHull u hyu)
    have h3 := card_le_three hMK hu
    have h2 : 2 ≤ u.card := by
      have := Finset.card_le_card heu
      rwa [Finset.card_map, Finset.card_pair hij] at this
    rcases (show u.card = 2 ∨ u.card = 3 by omega) with h | h
    · rw [← Finset.eq_of_subset_of_card_le heu (by rw [Finset.card_map, Finset.card_pair hij, h])]
      exact het
    · obtain ⟨t', ht'⟩ := Finset.card_eq_one.1 hdeg
      have h1 : u = t' := Finset.mem_singleton.1
        (ht' ▸ Finset.mem_filter.2 ⟨(mem_topFaces hK).2 ⟨hu, h⟩, heu⟩)
      have h2 : st.map unitVertex = t' := Finset.mem_singleton.1
        (ht' ▸ Finset.mem_filter.2 ⟨ht, het⟩)
      exact (h1.trans h2.symm).le
  refine (mem_boundary_iff_forall hM x).2 fun W π hW hπ hinj hmaps hmem => ?_
  obtain ⟨w, hw, hwx⟩ := hmem
  let q : (Fin (c.1 + 1) → ℝ) → ℝ × ℝ := fun y => (y i, y k)
  have hW' : IsOpen (W ∩ π ⁻¹' U) := hπ.isOpen_inter_preimage hW hU
  have hin : ∀ z ∈ W ∩ π ⁻¹' U, π z ∈ closedSimplex st := fun z hz =>
    hnear _ ⟨hmaps hz.1, hz.2⟩
  have hik : i ≠ k := fun h => hk (by simp [← h])
  have hjk : j ≠ k := fun h => hk (by simp [← h])
  have hq : InjOn (fun z => q (π z)) (W ∩ π ⁻¹' U) := by
    refine fun a ha b hb h => hinj ha.1 hb.1 (funext fun l => ?_)
    obtain ⟨⟨-, ha1⟩, ha0⟩ := hin a ha
    obtain ⟨⟨-, hb1⟩, hb0⟩ := hin b hb
    have h1 : π a i = π b i := congrArg Prod.fst h
    have h2 : π a k = π b k := congrArg Prod.snd h
    have hsum : ∀ y : Fin (c.1 + 1) → ℝ, (∀ v ∉ st, y v = 0) →
        ∑ v, y v = y k + (y i + y j) := fun y hy => by
      rw [← Finset.sum_subset (Finset.subset_univ st) fun v _ hv => hy v hv, hst',
        Finset.sum_insert hk, Finset.sum_pair hij]
    rw [hsum _ ha0] at ha1
    rw [hsum _ hb0] at hb1
    by_cases hl : l ∈ st
    · rw [hst'] at hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl | rfl
      exacts [h2, h1, by linarith]
    · rw [ha0 l hl, hb0 l hl]
  have hfin : Module.finrank ℝ ℂ = Module.finrank ℝ (ℝ × ℝ) := by simp
  have hopen := Brouwer.isOpen_image_of_injOn_of_finrank_eq hfin hW'
    ((show Continuous q by fun_prop).comp_continuousOn (hπ.mono inter_subset_left)) hq
  have hwU : π w ∈ U := hwx ▸ hxU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (q (π w)) ⟨w, ⟨hw, hwU⟩, rfl⟩
  have hw0 : π w k = 0 := hwx ▸ (apply_pos_iff_of_mem_openFace hx k).2 hk
  obtain ⟨z, hz, hzv⟩ := hball (show (π w i, -(ε / 2)) ∈ _ from by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    simp only [q, hw0, dist_self, dist_zero_right, norm_neg, Real.norm_eq_abs]
    exact ⟨hε, by rw [abs_of_pos (half_pos hε)]; linarith⟩)
  have : 0 ≤ π z k := (hin z hz).1.1 k
  have h' : π z k = -(ε / 2) := congrArg Prod.snd hzv
  linarith

/-- A point of the boundary which is not a vertex is in the open face of an edge with one
triangle. -/
theorem mem_edge_of_mem_boundary {x : tetrahedraSpace c}
    (hx : x ∈ TopManifold.boundary 2 (tetrahedraSpace c))
    {f : Finset (Fin (c.1 + 1) → ℝ)} (hf : f ∈ (listComplex c).faces) (hxf : x.1 ∈ openFace f)
    (h2 : 2 ≤ f.card) : f ∈ boundary (topFaces (finite_faces_listComplex c) 2) := by
  classical
  have hK := finite_faces_listComplex c
  have hMK := isTopologicalManifold_space_listComplex hM
  have hno := (mem_boundary_iff_forall hM x).1 hx
  have hmaps : ∀ {u : Finset (Fin (c.1 + 1) → ℝ)}, u ∈ (listComplex c).faces →
      ∀ y ∈ openFace u, y ∈ tetrahedraSpace c := fun hu y hy =>
    space_listComplex c ▸ openFace_subset_space hu hy
  rcases (show f.card = 2 ∨ f.card = 3 by have := card_le_three hMK hf; omega) with h | h
  · obtain ⟨t, ht, hft⟩ := exists_triangle_superset hK hMK hf
    have hedge : f ∈ edges (topFaces hK 2) := mem_edges.2 ⟨h, t, ht, hft⟩
    refine Finset.mem_filter.2 ⟨hedge, le_antisymm ?_
      (Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, hft⟩⟩)⟩
    by_contra! hgt
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hgt
    rw [Finset.mem_filter] at ha hb
    obtain ⟨W, π, w, hW, hw, hwx, hπ, hinj, hm⟩ := exists_hinge hK ha.1 hb.1 hab h ha.2 hb.2 hxf
    refine hno W π hW hπ.continuousOn hinj (fun z hz => ?_) ⟨w, hw, hwx⟩
    rcases hm hz with (h' | h') | h'
    exacts [hmaps hf _ h', hmaps ((mem_topFaces hK).1 ha.1).1 _ h',
      hmaps ((mem_topFaces hK).1 hb.1).1 _ h']
  · obtain ⟨π, hπ, Ω, hΩ, hΩf⟩ := exists_openFace_param ((listComplex c).indep hf) h
    let L : ℂ ≃L[ℝ] (Fin 2 → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
    obtain ⟨z, hz, hzx⟩ := hΩf.superset hxf
    exact absurd ⟨L.symm z, by simpa using hz, by simpa using hzx⟩
      (hno (L ⁻¹' Ω) (fun z => π (L z)) (hΩ.preimage L.continuous)
        (π.continuous.comp L.continuous).continuousOn (hπ.comp L.injective).injOn
        fun z hz => hmaps hf _ (hΩf.subset ⟨L z, hz, rfl⟩))

/-- **The boundary of a listed surface** is the union of the edges with one triangle. -/
theorem mem_boundary_iff_mem_edge (x : tetrahedraSpace c) :
    x ∈ TopManifold.boundary 2 (tetrahedraSpace c) ↔
      ∃ e ∈ boundary (topFaces (finite_faces_listComplex c) 2),
        x.1 ∈ convexHull ℝ (e : Set (Fin (c.1 + 1) → ℝ)) := by
  classical
  have hK := finite_faces_listComplex c
  constructor
  · intro hx
    obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.1 ((space_listComplex c).superset x.2)
    obtain ⟨u, huf, hu, hxu⟩ := exists_mem_openFace hxf
    have huK := (listComplex c).down_closed hf huf hu
    by_cases h2 : 2 ≤ u.card
    · exact ⟨u, mem_edge_of_mem_boundary hM hx huK hxu h2, openFace_subset_convexHull u hxu⟩
    -- a vertex is not alone on the boundary
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (show u.card = 1 by have := hu.card_pos; omega)
    obtain ⟨U, hU, hxU, hUf⟩ := exists_star_nhds hK huK hxu
    obtain ⟨y, hyU, hyx, hy⟩ :=
      exists_ne_mem_boundary hx (continuous_subtype_val.continuousAt.preimage_mem_nhds
        (hU.mem_nhds hxU))
    obtain ⟨w, hwK, hvw, hyw⟩ := hUf y.1 ⟨(space_listComplex c).symm ▸ y.2, hyU⟩
    have hxv : x.1 = v := by rwa [openFace_singleton] at hxu
    by_cases hw : 2 ≤ w.card
    · exact ⟨w, mem_edge_of_mem_boundary hM hy hwK hyw hw,
        hxv ▸ subset_convexHull ℝ _ (Finset.singleton_subset_iff.1 hvw)⟩
    · rw [← Finset.eq_of_subset_of_card_le hvw (by simp; omega), openFace_singleton] at hyw
      exact absurd (Subtype.ext (hyw.trans hxv.symm)) hyx
  · rintro ⟨e, he, hxe⟩
    obtain ⟨h2, t, ht, het⟩ := mem_edges.1 (boundary_subset_edges he)
    have heK : e ∈ (listComplex c).faces :=
      (listComplex c).down_closed ((mem_topFaces hK).1 ht).1 het
        (Finset.card_pos.1 (by omega))
    obtain ⟨u, hue, hu, hxu⟩ := exists_mem_openFace hxe
    by_cases h : 2 ≤ u.card
    · rw [Finset.eq_of_subset_of_card_le hue (by omega)] at hxu
      exact mem_boundary_of_mem_openFace hM he hxu
    -- the ends are limits of inner points
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (show u.card = 1 by have := hu.card_pos; omega)
    have hxv : x.1 = v := by rwa [openFace_singleton] at hxu
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 h2
    obtain ⟨a, b, hab, hva, heab⟩ : ∃ a b, a ≠ b ∧ v = a ∧ ({p, q} : Finset _) = {a, b} := by
      rcases Finset.mem_insert.1 (Finset.singleton_subset_iff.1 hue) with h | h
      · exact ⟨p, q, hpq, h, rfl⟩
      · exact ⟨q, p, hpq.symm, Finset.mem_singleton.1 h, Finset.pair_comm p q⟩
    rw [heab] at he heK
    have hcl : IsClosed (TopManifold.boundary 2 (tetrahedraSpace c)) :=
      TopManifold.isClosed_boundary_of_forall_exists_chart hM.exists_halfSpace_chart
    obtain ⟨C, hC, hCB⟩ := isClosed_induced_iff.1 hcl
    have hin : ∀ᶠ s in 𝓝[>] (0 : ℝ), (1 - s) • a + s • b ∈ C := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
      have hopen : (1 - s) • a + s • b ∈ openFace ({a, b} : Finset _) :=
        ⟨fun y => if y = a then 1 - s else s, fun y hy => by
          dsimp only
          split_ifs <;> linarith [hs.1, hs.2],
          by rw [Finset.sum_pair hab]; simp [hab.symm],
          by rw [Finset.sum_pair hab]; simp [hab.symm]⟩
      have hS : (1 - s) • a + s • b ∈ tetrahedraSpace c :=
        space_listComplex c ▸ openFace_subset_space heK hopen
      exact hCB.superset (mem_boundary_of_mem_openFace hM he (x := ⟨_, hS⟩) hopen)
    refine hCB.subset (show x.1 ∈ C from ?_)
    refine hC.mem_of_tendsto ?_ hin
    rw [hxv, hva]
    exact tendsto_nhdsWithin_of_tendsto_nhds
      (Continuous.tendsto' (by fun_prop) 0 a (by simp))

/-- Without rim edges a listed surface has no boundary. -/
theorem boundary_eq_empty_of_rimPairs (h : rimPairs c = []) :
    TopManifold.boundary 2 (tetrahedraSpace c) = ∅ := by
  classical
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨e, he, -⟩ := (mem_boundary_iff_mem_edge hM x).1 hx
  obtain ⟨h2, t, ht, het⟩ := mem_edges.1 (boundary_subset_edges he)
  obtain ⟨se, rfl⟩ := exists_map_eq_of_mem_faces c ((listComplex c).down_closed
    ((mem_topFaces _).1 ht).1 het (Finset.card_pos.1 (by omega)))
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 ((Finset.card_map _).symm.trans h2)
  rw [Finset.map_insert, Finset.map_singleton] at he
  have hr : ((i : ℕ), (j : ℕ)) ∈ rimPairs c := List.mem_filter.2
    ⟨List.mem_flatMap.2 ⟨i, List.mem_range.2 i.2, List.mem_map.2 ⟨j, List.mem_range.2 j.2, rfl⟩⟩,
      (isRimPair_iff hM).2 ⟨i, j, rfl, rfl, he⟩⟩
  simp [h] at hr

/-- With rim edges the common part of the copies is the boundary. -/
theorem mem_faceSpace_shared_iff (h : rimPairs c ≠ []) (x : tetrahedraSpace c) :
    x.1 ∈ faceSpace (sharedFamily c) ↔ x ∈ TopManifold.boundary 2 (tetrahedraSpace c) := by
  classical
  rw [mem_boundary_iff_mem_edge hM]
  simp only [faceSpace, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨s, ⟨-, hrim⟩, hx⟩
    obtain ⟨p, hp, hs⟩ := hrim.resolve_left h
    obtain ⟨i, j, hi, hj, he⟩ := (isRimPair_iff hM).1 (List.mem_filter.1 hp).2
    refine ⟨_, he, ?_⟩
    rw [← Finset.map_singleton, ← Finset.map_insert, convexHull_map_unitVertex]
    refine ⟨hx.1, fun v hv => hx.2 v fun hvs => hv ?_⟩
    rcases hs v hvs with h' | h'
    · simp [Fin.ext (h'.trans hi.symm)]
    · simp [Fin.ext (h'.trans hj.symm)]
  · rintro ⟨e, he, hx⟩
    obtain ⟨h2, t, ht, het⟩ := mem_edges.1 (boundary_subset_edges he)
    have heK := (listComplex c).down_closed ((mem_topFaces _).1 ht).1 het
      (Finset.card_pos.1 (by omega))
    obtain ⟨se, rfl⟩ := exists_map_eq_of_mem_faces c heK
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 ((Finset.card_map _).symm.trans h2)
    rw [convexHull_map_unitVertex] at hx
    rw [Finset.map_insert, Finset.map_singleton] at he
    refine ⟨{i, j}, ⟨?_, .inr ⟨((i : ℕ), (j : ℕ)), List.mem_filter.2
      ⟨List.mem_flatMap.2 ⟨i, List.mem_range.2 i.2, List.mem_map.2 ⟨j, List.mem_range.2 j.2,
        rfl⟩⟩, (isRimPair_iff hM).2 ⟨i, j, rfl, rfl, he⟩⟩, fun v hv => ?_⟩⟩, hx⟩
    · exact (mem_faces_listComplex c).1 heK
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      exacts [.inl rfl, .inr rfl]

/-- **The double of a listed surface with a rim**: two copies glued along the boundary. -/
theorem isGluedDouble_sideEmb (h : rimPairs c ≠ []) :
    TopManifold.IsGluedDouble 2 (sideEmb c false) (sideEmb c true) := by
  have hcpt : CompactSpace (tetrahedraSpace c) := compactSpace_tetrahedraSpace (d := c)
  refine ⟨(sideEmb c false).continuous.isClosedEmbedding fun x y he => (sideEmb_eq_iff.1 he).1,
    (sideEmb c true).continuous.isClosedEmbedding fun x y he => (sideEmb_eq_iff.1 he).1, ?_,
    fun x y => ?_⟩
  · refine eq_univ_of_forall fun z => ?_
    obtain ⟨k, x, rfl⟩ := sideEmb_surjective z
    cases k
    exacts [.inl (mem_range_self x), .inr (mem_range_self x)]
  · rw [sideEmb_eq_iff, ← mem_faceSpace_shared_iff hM h]
    simp

end NormalSurfaces.Conjugacy
