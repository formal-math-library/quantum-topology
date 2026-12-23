/-
Triangles, accesses and motions in a triangulated surface.
-/
import Canon.Lemmas.Jordan.Arc
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.Disc
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Triangles, accesses and motions

Straight triangles of a triangulated surface as embedded discs, short segments out of their
boundary, the transfer of arcs into a disc, and the combination of motions with disjoint
supports.

## Main results

* `NormalSurfaces.Conjugacy.exists_triangle_disc`: a straight triangle is a disc.
* `NormalSurfaces.Conjugacy.exists_crosscut_motion`: a crosscut of a disc moved onto another.
* `NormalSurfaces.Conjugacy.exists_combined_motion`: motions with disjoint supports combine.
-/

open Set Filter Metric Topology Geometry Homeomorph Canon

namespace NormalSurfaces.Conjugacy

/-- The closed round disc is carried injectively onto the closure of a bounded convex body of the
plane, the open disc onto the interior. -/
theorem exists_closedBall_map {s : Set ℂ} (hc : Convex ℝ s) (hne : (interior s).Nonempty)
    (hb : Bornology.IsBounded s) :
    ∃ e : C((closedBall (0 : ℂ) 1), ℂ), Function.Injective e ∧ range e = closure s ∧
      e '' {z | ‖(z : ℂ)‖ < 1} = interior s := by
  obtain ⟨h, hi, hcl, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hne hb
  refine ⟨⟨fun z => h.symm z, by fun_prop⟩, fun a b hab => Subtype.ext (h.symm.injective hab),
    ?_, ?_⟩
  · show range (h.symm ∘ Subtype.val) = _
    rw [range_comp, Subtype.range_coe, ← hcl]
    exact h.toEquiv.symm_image_image _
  · show (h.symm ∘ Subtype.val) '' _ = _
    rw [image_comp]
    have : Subtype.val '' {z : (closedBall (0 : ℂ) 1) | ‖(z : ℂ)‖ < 1} = ball 0 1 := by
      ext z
      simp only [mem_image, mem_ball_zero_iff]
      exact ⟨fun ⟨a, ha, he⟩ => he ▸ ha,
        fun h => ⟨⟨z, mem_closedBall_zero_iff.2 h.le⟩, h, rfl⟩⟩
    rw [this, ← hi]
    exact h.toEquiv.symm_image_image _

/-- An arc in the image of an embedded compact space comes from an arc there. -/
theorem isArc_preimage {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] [T2Space β]
    [CompactSpace α] {f : α → β} (hf : Continuous f) (hi : Function.Injective f) {A : Set β}
    {p q : α} (hA : Jordan.IsArc A (f p) (f q)) (hsub : A ⊆ range f) :
    Jordan.IsArc (f ⁻¹' A) p q := by
  obtain ⟨γ, hγ, hγi, rfl, h0, h1⟩ := hA
  have : Nonempty α := ⟨p⟩
  have hc : ContinuousOn (Function.invFunOn f univ) (range f) := image_univ (f := f) ▸
    Jordan.continuousOn_invFunOn isCompact_univ hf.continuousOn hi.injOn
  have hl : ∀ a, Function.invFunOn f univ (f a) = a := fun a =>
    hi.injOn.leftInvOn_invFunOn (mem_univ a)
  have hr : ∀ t ∈ Icc (0 : ℝ) 1, f (Function.invFunOn f univ (γ t)) = γ t := fun t ht => by
    obtain ⟨a, ha⟩ := hsub (mem_image_of_mem γ ht)
    rw [← ha, hl]
  refine ⟨fun t => Function.invFunOn f univ (γ t),
    hc.comp hγ fun t ht => hsub (mem_image_of_mem γ ht),
    fun s hs t ht h => hγi hs ht (by rw [← hr s hs, ← hr t ht]; exact congrArg f h), ?_,
    by simp only [h0, hl], by simp only [h1, hl]⟩
  ext a
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, (hr t ht).symm⟩
  · rintro ⟨t, ht, he⟩
    exact ⟨t, ht, by simp only [he, hl]⟩

/-- Motions whose supports are disjoint combine into one. -/
theorem exists_combined_motion {X J : Type*} [TopologicalSpace X] [Finite J] {U : J → Set X}
    (hU : Pairwise fun i j => Disjoint (U i) (U j)) {G : Subgroup (X ≃ₜ X)} {q : J → X ≃ₜ X}
    (hiso : ∀ j, IsotopicThrough G (q j) 1) (hfix : ∀ j x, x ∉ U j → q j x = x) :
    ∃ g : X ≃ₜ X, IsotopicThrough G g 1 ∧ (∀ j x, x ∈ U j → g x = q j x) ∧
      ∀ x, (∀ j, x ∉ U j) → g x = x := by
  classical
  cases nonempty_fintype J
  suffices h : ∀ S : Finset J, ∃ g : X ≃ₜ X, IsotopicThrough G g 1 ∧
      (∀ j ∈ S, ∀ x ∈ U j, g x = q j x) ∧ ∀ x, (∀ j ∈ S, x ∉ U j) → g x = x by
    obtain ⟨g, hg, hq, hf⟩ := h Finset.univ
    exact ⟨g, hg, fun j x => hq j (Finset.mem_univ j) x, fun x hx => hf x fun j _ => hx j⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨1, IsotopicThrough.refl G.one_mem, by simp, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨g, hg, hgq, hgf⟩ := ih
    refine ⟨q i * g, by simpa using (hiso i).mul hg, fun j hj x hx => ?_, fun x hx => ?_⟩
    · rw [Homeomorph.mul_apply]
      rcases Finset.mem_insert.1 hj with rfl | hj
      · rw [hgf x fun k hk hxk => (hU (fun h : j = k => hi (h ▸ hk))).le_bot ⟨hx, hxk⟩]
      · rw [hgq j hj x hx]
        refine hfix i _ fun hm => ?_
        have hne : i ≠ j := fun h => hi (h ▸ hj)
        have hxj : q j x ∈ U j := by
          by_contra hout
          have := (q j).injective (hfix j _ hout)
          exact hout (this.symm ▸ hx)
        exact (hU hne).le_bot ⟨hm, hxj⟩
    · rw [Homeomorph.mul_apply, hgf x fun j hj => hx j (Finset.mem_insert_of_mem hj),
        hfix i x (hx i (Finset.mem_insert_self i S))]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : SimplicialComplex ℝ E}

/-- A straight triangle in the space is an embedded disc, its open face the open disc. -/
theorem exists_triangle_disc {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E))
    (h3 : s.card = 3) (hsub : convexHull ℝ (s : Set E) ⊆ K.space) :
    ∃ δ : C((closedBall (0 : ℂ) 1), K.space), Function.Injective δ ∧
      (range fun z => (δ z : E)) = convexHull ℝ (s : Set E) ∧
      (fun z => (δ z : E)) '' {z | ‖(z : ℂ)‖ < 1} = openFace s := by
  obtain ⟨π, hπ, Ω, hΩ, hΩs⟩ := exists_openFace_param (m := 2) hs h3
  obtain ⟨r, hr⟩ := exists_affine_leftInverse π hπ
  let L : ℂ ≃L[ℝ] (Fin 2 → ℝ) := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.trans
    (EuclideanSpace.equiv (Fin 2) ℝ)
  let A : ℂ →ᴬ[ℝ] E := π.comp (L : ℂ →L[ℝ] (Fin 2 → ℝ)).toContinuousAffineMap
  have hAi : Function.Injective A := hπ.comp L.injective
  have hAs : A '' (L ⁻¹' Ω) = openFace s := by
    rw [← hΩs]
    show (π ∘ L) '' _ = _
    rw [image_comp, image_preimage_eq _ L.surjective]
  have hco : IsOpen (L ⁻¹' Ω) := hΩ.preimage L.continuous
  have hconv : Convex ℝ (L ⁻¹' Ω) := by
    rw [show L ⁻¹' Ω = A ⁻¹' openFace s by rw [← hAs, preimage_image_eq _ hAi]]
    exact (convex_openFace s).affine_preimage (A : ℂ →ᵃ[ℝ] E)
  have hne : (interior (L ⁻¹' Ω)).Nonempty := by
    rw [hco.interior_eq]
    obtain ⟨y, hy⟩ := openFace_nonempty (Finset.card_pos.1 (by omega : 0 < s.card))
    obtain ⟨z, hz, -⟩ := hAs.superset hy
    exact ⟨z, hz⟩
  have hbdd : Bornology.IsBounded (L ⁻¹' Ω) := by
    refine ((s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).image
      (L.symm.continuous.comp r.continuous)).isBounded.subset fun z hz => ?_
    exact ⟨A z, openFace_subset_convexHull s (hAs.subset (mem_image_of_mem A hz)),
      by simp [A, hr]⟩
  obtain ⟨e, hei, her, heo⟩ := exists_closedBall_map hconv hne hbdd
  rw [hco.interior_eq] at heo
  have hrange : range (A ∘ e) = convexHull ℝ (s : Set E) := by
    rw [range_comp, her]
    refine subset_antisymm ((image_closure_subset_closure_image A.continuous).trans ?_)
      fun y hy => ?_
    · rw [hAs]
      exact closure_minimal (openFace_subset_convexHull s) (s.finite_toSet.isClosed_convexHull ℝ)
    · refine (hbdd.isCompact_closure.image A.continuous).isClosed.closure_subset
        (mem_closure_iff.2 fun V hV hyV => ?_)
      obtain ⟨w, hw, hwV⟩ := exists_mem_openFace_inter hy hV hyV
      exact ⟨w, hwV, image_mono subset_closure (hAs.superset hw)⟩
  let δ : C((closedBall (0 : ℂ) 1), K.space) :=
    ⟨fun z => ⟨A (e z), hsub (hrange.subset (mem_range_self z))⟩, by fun_prop⟩
  refine ⟨δ, fun a b h => hei (hAi (congrArg Subtype.val h)), hrange, ?_⟩
  rw [← hAs, ← heo, ← image_comp]
  rfl

variable (hM : TopManifold.IsTopologicalManifold 2 K.space)
include hM

/-- The open face of a straight triangle in the space is open in it. -/
theorem exists_isOpen_inter_subset_openFace {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (h3 : s.card = 3)
    (hsub : convexHull ℝ (s : Set E) ⊆ K.space) {x : E} (hx : x ∈ openFace s) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ K.space ∩ V ⊆ openFace s := by
  obtain ⟨δ, hδ, -, hδo⟩ := exists_triangle_disc hs h3 hsub
  obtain ⟨U, hU, hUe⟩ := exists_isOpen_eq_image hM hδ
  exact ⟨U, hU, ((hUe.trans hδo).superset hx).2, (hUe.trans hδo).subset⟩

omit hM [FiniteDimensional ℝ E] in
/-- Where an embedded disc fills a neighbourhood in the space, its rim avoids the open
triangles. -/
theorem notMem_openFace_of_rim (hK : K.faces.Finite) {δ : C((closedBall (0 : ℂ) 1), K.space)}
    (hδ : Function.Injective δ) {U : Set E} (hU : IsOpen U)
    (hfill : K.space ∩ U ⊆ range fun z => (δ z : E)) {z : (closedBall (0 : ℂ) 1)}
    (hz : ‖(z : ℂ)‖ = 1) (hzU : (δ z : E) ∈ U) {t : Finset E} (ht : t ∈ topFaces hK 2) :
    (δ z : E) ∉ openFace t := by
  intro hzt
  obtain ⟨htf, htc⟩ := (mem_topFaces hK).1 ht
  obtain ⟨π, hπ, Ω, hΩ, hΩt⟩ := exists_openFace_param (m := 2) (K.indep htf) htc
  obtain ⟨w, hw, hwz⟩ := hΩt.superset hzt
  let L : ℂ ≃L[ℝ] (Fin 2 → ℝ) := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.trans
    (EuclideanSpace.equiv (Fin 2) ℝ)
  refine notMem_rim_of_plane hδ (π := π ∘ L) (W := L ⁻¹' (Ω ∩ π ⁻¹' U))
    ((hΩ.inter (hU.preimage π.continuous)).preimage L.continuous)
    (π.continuous.comp L.continuous).continuousOn (hπ.comp L.injective).injOn
    (fun v hv => hfill ⟨openFace_subset_space htf (hΩt.subset (mem_image_of_mem π hv.1)), hv.2⟩)
    (show L.symm w ∈ L ⁻¹' (Ω ∩ π ⁻¹' U) from ⟨by simpa using hw, by simpa [hwz] using hzU⟩)
    ⟨z, hz, by simp [hwz]⟩

omit hM [FiniteDimensional ℝ E] in
/-- Out of a point there is a segment into any open face around it, short enough to stay in a
given neighbourhood. -/
theorem exists_segment_into_openFace {t : Finset E} {p : E} (hp : p ∈ convexHull ℝ (t : Set E))
    {U : Set E} (hU : IsOpen U) (hpU : p ∈ U) (hne : p ∉ openFace t) :
    ∃ q, q ≠ p ∧ segment ℝ p q \ {p} ⊆ openFace t ∩ U := by
  obtain ⟨c, hc⟩ := openFace_nonempty
    (Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨p, hp⟩) : t.Nonempty)
  have hcont : Continuous fun l : ℝ => (1 - l) • p + l • c := by fun_prop
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hU.preimage hcont) 0 (by simpa using hpU)
  set η := min (ε / 2) 1
  have hη : 0 < η ∧ η ≤ 1 ∧ η < ε := ⟨lt_min (by positivity) one_pos, min_le_right _ _,
    (min_le_left _ _).trans_lt (by linarith)⟩
  have hmem := combo_mem_openFace hp hc hη.1 hη.2.1
  refine ⟨(1 - η) • p + η • c, fun h => hne (h ▸ hmem), ?_⟩
  rintro x ⟨hx, hxp⟩
  rw [segment_eq_image'] at hx
  obtain ⟨θ, hθ, rfl⟩ := hx
  have he : p + θ • ((1 - η) • p + η • c - p) = (1 - θ * η) • p + (θ * η) • c := by module
  have hθ0 : 0 < θ := hθ.1.lt_of_ne fun h => hxp (by simp [← h])
  simp only [he]
  refine ⟨combo_mem_openFace hp hc (mul_pos hθ0 hη.1)
    (mul_le_one₀ hθ.2 hη.1.le hη.2.1), hball ?_⟩
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (mul_pos hθ0 hη.1)]
  calc θ * η ≤ η := mul_le_of_le_one_left hη.1.le hθ.2
    _ < ε := hη.2.2

/-- Out of a point on the rim of a straight triangle inside an open triangle there is a segment
outside it, short enough to stay in a given neighbourhood. -/
theorem exists_segment_outside {t s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E))
    (h3 : s.card = 3) (htK : t ∈ K.faces) (hst : convexHull ℝ (s : Set E) ⊆ openFace t) {p : E}
    (hp : p ∈ convexHull ℝ (s : Set E))
    (hcl : p ∈ closure (K.space \ convexHull ℝ (s : Set E))) {U : Set E} (hU : IsOpen U)
    (hpU : p ∈ U) :
    ∃ q, q ≠ p ∧ segment ℝ p q \ {p} ⊆ (openFace t ∩ U) \ convexHull ℝ (s : Set E) := by
  classical
  have hsK : convexHull ℝ (s : Set E) ⊆ K.space := hst.trans (openFace_subset_space htK)
  obtain ⟨c, hc⟩ := openFace_nonempty (Finset.card_pos.1 (by omega : 0 < s.card))
  have hrim : p ∉ openFace s := fun h => by
    obtain ⟨V, hV, hpV, hVs⟩ := exists_isOpen_inter_subset_openFace hM hs h3 hsK h
    obtain ⟨y, hyV, hy⟩ := mem_closure_iff.1 hcl V hV hpV
    exact hy.2 (openFace_subset_convexHull s (hVs ⟨hy.1, hyV⟩))
  obtain ⟨w, hw, hw1, rfl⟩ := hst (openFace_subset_convexHull s hc)
  obtain ⟨u, hu, hu1, rfl⟩ := hst hp
  set p := ∑ v ∈ t, u v • v
  set c := ∑ v ∈ t, w v • v
  have hpc : p - c ≠ 0 := fun h => hrim (sub_eq_zero.1 h ▸ hc)
  have hpos : ∀ᶠ l in 𝓝 (0 : ℝ), (∀ v ∈ t, 0 < u v + l * (u v - w v)) ∧ p + l • (p - c) ∈ U := by
    refine ((Finset.eventually_all t).2 fun v hv => ?_).and ?_
    · exact (continuous_const.add (continuous_id.mul continuous_const)).continuousAt
        |>.eventually (isOpen_Ioi.mem_nhds (by simpa using hu v hv))
    · exact (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
        |>.eventually (hU.mem_nhds (by simpa using hpU))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hpos
  refine ⟨p + (ε / 2) • (p - c), fun h => hpc ?_, ?_⟩
  · simpa [hε.ne', sub_eq_zero] using h
  rintro x ⟨hx, hxp⟩
  rw [segment_eq_image'] at hx
  obtain ⟨θ, hθ, rfl⟩ := hx
  have hθ0 : 0 < θ := hθ.1.lt_of_ne fun h => hxp (by simp [← h])
  set l := θ * (ε / 2) with hl
  have hl0 : 0 < l := mul_pos hθ0 (by positivity)
  have he : p + θ • (p + (ε / 2) • (p - c) - p) = p + l • (p - c) := by
    rw [add_sub_cancel_left, smul_smul]
  have hd : dist l 0 < ε := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hl0, hl]
    nlinarith [hθ.2]
  obtain ⟨hw', hUl⟩ := hball hd
  simp only [he]
  refine ⟨⟨⟨fun v => u v + l * (u v - w v), hw', ?_, ?_⟩, hUl⟩, fun hin => hrim ?_⟩
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hu1, hw1]
  · simp only [add_smul, mul_smul, sub_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
      Finset.sum_sub_distrib]
    rfl
  · have h1l : (1 : ℝ) + l ≠ 0 := by linarith
    have := combo_mem_openFace hin hc (l := l / (1 + l)) (by positivity)
      ((div_le_one (by linarith)).2 (by linarith))
    convert this using 1
    match_scalars <;> field_simp <;> ring

omit [FiniteDimensional ℝ E] in
/-- A crosscut of an embedded disc is moved inside it onto any crosscut with the same ends. -/
theorem exists_crosscut_motion {δ : C((closedBall (0 : ℂ) 1), K.space)}
    (hδ : Function.Injective δ) {p q : (closedBall (0 : ℂ) 1)} (hp : ‖(p : ℂ)‖ = 1)
    (hq : ‖(q : ℂ)‖ = 1) {A B : Set E} (hA : Jordan.IsArc A (δ p) (δ q))
    (hAsub : A ⊆ (fun z => (δ z : E)) '' {z | ‖(z : ℂ)‖ < 1} ∪ {(δ p : E), (δ q : E)})
    (hB : Jordan.IsArc B (δ p) (δ q))
    (hBsub : B ⊆ (fun z => (δ z : E)) '' {z | ‖(z : ℂ)‖ < 1} ∪ {(δ p : E), (δ q : E)}) :
    ∃ g : K.space ≃ₜ K.space, IsotopicThrough ⊤ g 1 ∧
      (∀ x, x ∉ δ '' {z | ‖(z : ℂ)‖ < 1} → g x = x) ∧
      ∀ x : K.space, (x : E) ∈ A → (g x : E) ∈ B := by
  have hc : Continuous fun z => (δ z : E) := by fun_prop
  have hi : Function.Injective fun z => (δ z : E) := fun a b h => hδ (Subtype.ext h)
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have key : ∀ C : Set E, Jordan.IsArc C (δ p) (δ q) →
      C ⊆ (fun z => (δ z : E)) '' {z | ‖(z : ℂ)‖ < 1} ∪ {(δ p : E), (δ q : E)} →
      C ⊆ (range fun z => (δ z : E)) ∧
      Jordan.IsArc ((fun z => (δ z : E)) ⁻¹' C) p q ∧
      ∀ z ∈ (fun z => (δ z : E)) ⁻¹' C, ‖(z : ℂ)‖ = 1 → z = p ∨ z = q := by
    intro C hC hsub
    have hr : C ⊆ range fun z => (δ z : E) := fun x hx => by
      rcases hsub hx with ⟨z, -, rfl⟩ | rfl | rfl <;> exact mem_range_self _
    refine ⟨hr, isArc_preimage hc hi hC hr, fun z hz hz1 => ?_⟩
    rcases hsub hz with ⟨w, hw, hwz⟩ | h | h
    · exact absurd (hi hwz ▸ hw : ‖(z : ℂ)‖ < 1) hz1.not_lt
    · exact Or.inl (hi h)
    · exact Or.inr (hi h)
  obtain ⟨hrA, hA', hAe⟩ := key A hA hAsub
  obtain ⟨-, hB', hBe⟩ := key B hB hBsub
  obtain ⟨g, hg, himg, hfix⟩ :=
    (isCutOffDisc_of_injective hM hδ).exists_motion_crosscut hp hq hA' hAe hB' hBe
  refine ⟨g, hg, hfix, fun x hx => ?_⟩
  obtain ⟨z, hz⟩ := hrA hx
  obtain rfl : δ z = x := Subtype.ext hz
  obtain ⟨w, hw, he⟩ := himg.subset (mem_image_of_mem g (mem_image_of_mem δ hx))
  exact he ▸ hw

end NormalSurfaces.Conjugacy
