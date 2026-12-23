/-
Triangulations in which a straight link is a union of faces.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.StraightLink
import Canon.Topology.ThreeManifold.Moise.Proofs.Boundary.Domain.Chart
import Canon.Bridge.Proofs.StateSum.FourManifold.Existence.Smooth.Step

/-!
# Triangulations cut along a straight link

A closed smooth 3-manifold is covered by one smooth complex cut along a closed straight link: the
complex grows chart by chart, each chart either avoiding the link or making it an axis, and the
displacement of each step keeps the link. A face inside the link then has at most two vertices.

## Main results

* `QuantumHyperbolic.mapsTo_line_iff`
* `QuantumHyperbolic.IsStraightLink.exists_cutComplex`
* `QuantumHyperbolic.IsStraightLink.card_le_two`
-/

noncomputable section

open Set Function Filter Topology Metric Geometry
open scoped Manifold ContDiff

namespace QuantumHyperbolic

open Canon

/-- The point of the axis `x₀ = x₁ = 0` with last coordinate `t`. -/
def axisPoint (t : ℝ) : Fin 3 → ℝ := ![0, 0, t]

/-- The point of the axis depends continuously on its coordinate. -/
theorem continuous_axisPoint : Continuous axisPoint := by
  unfold axisPoint; fun_prop

/-- A point of the axis is the point with its last coordinate. -/
theorem eq_axisPoint {x : Fin 3 → ℝ} (h0 : x 0 = 0) (h1 : x 1 = 0) : x = axisPoint (x 2) := by
  funext i
  fin_cases i <;> simp [axisPoint, h0, h1]

variable {X : Type*} [TopologicalSpace X] [T2Space X]

omit [T2Space X] in
/-- In a chart in which a set is the axis, the last coordinate parametrises it. -/
theorem axis_spec {L : Set X} {φ : OpenPartialHomeomorph X (Fin 3 → ℝ)}
    (hφL : ∀ q ∈ φ.source, q ∈ L ↔ φ q 0 = 0 ∧ φ q 1 = 0) :
    (∀ t, axisPoint t ∈ φ.target → φ.symm (axisPoint t) ∈ L) ∧
      ∀ q ∈ φ.source, q ∈ L → axisPoint (φ q 2) ∈ φ.target ∧
        φ.symm (axisPoint (φ q 2)) = q := by
  refine ⟨fun t ht => (hφL _ (φ.map_target ht)).2 (by rw [φ.right_inv ht]; exact ⟨rfl, rfl⟩),
    fun q hq hqL => ?_⟩
  obtain ⟨h0, h1⟩ := (hφL q hq).1 hqL
  rw [← eq_axisPoint h0 h1]
  exact ⟨φ.map_source hq, φ.left_inv hq⟩

/-- An injective continuous function on an open set of the line has open images. -/
theorem image_mem_nhds_of_injOn {G : ℝ → ℝ} {T : Set ℝ} (hGc : ContinuousOn G T)
    (hGi : InjOn G T) {t : ℝ} (ht : T ∈ 𝓝 t) : G '' T ∈ 𝓝 (G t) := by
  obtain ⟨δ, hδ, hsub⟩ := nhds_basis_closedBall.mem_iff.1 ht
  rw [Real.closedBall_eq_Icc] at hsub
  have hab : t - δ ≤ t + δ := by linarith
  have hm := (hGc.mono hsub).strictMonoOn_of_injOn_Icc' hab (hGi.mono hsub)
  have hu : uIcc (G (t - δ)) (G (t + δ)) ⊆ G '' T :=
    (intermediate_value_uIcc (by rw [uIcc_of_le hab]; exact hGc.mono hsub)).trans
      (image_mono (by rw [uIcc_of_le hab]; exact hsub))
  refine mem_of_superset ?_ hu
  have h1 : t - δ ∈ Icc (t - δ) (t + δ) := left_mem_Icc.2 hab
  have h2 : t + δ ∈ Icc (t - δ) (t + δ) := right_mem_Icc.2 hab
  have h3 : t ∈ Icc (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  rcases hm with hm | hm
  · exact mem_of_superset (Ioo_mem_nhds (hm h1 h3 (by linarith)) (hm h3 h2 (by linarith)))
      (Ioo_subset_Icc_self.trans Icc_subset_uIcc)
  · exact mem_of_superset (Ioo_mem_nhds (hm h3 h2 (by linarith)) (hm h1 h3 (by linarith)))
      (Ioo_subset_Icc_self.trans Icc_subset_uIcc')

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]

/-- A homeomorphism which fixes the complement of a chart and maps into itself a compact straight
set that is the axis in the chart maps it onto itself. -/
theorem mapsTo_line_iff {L : Set X} (hL : IsCompact L) (hs : IsStraightLink L)
    {φ : OpenPartialHomeomorph X (Fin 3 → ℝ)}
    (hφL : ∀ q ∈ φ.source, q ∈ L ↔ φ q 0 = 0 ∧ φ q 1 = 0) {Ψ : X ≃ₜ X}
    (hΨ : ∀ p ∉ φ.source, Ψ p = p) (hmap : MapsTo Ψ L L) {p : X} (hp : Ψ p ∈ L) : p ∈ L := by
  set S : Set X := Ψ '' L
  -- the image is open in the set
  have hopen : ∀ y ∈ S, ∃ U, IsOpen U ∧ y ∈ U ∧ U ∩ L ⊆ S := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, -, -, hxc, -, -, hc⟩ := hs x hx
    obtain ⟨c', -, -, hyc, -, -, hc'⟩ := hs _ (hmap hx)
    set T : Set ℝ := axisPoint ⁻¹' (c.target ∩ c.symm ⁻¹' (Ψ ⁻¹' c'.source))
    have hT : IsOpen T := (c.isOpen_inter_preimage_symm
      (Ψ.continuous.isOpen_preimage _ c'.open_source)).preimage continuous_axisPoint
    let G : ℝ → ℝ := fun t => c' (Ψ (c.symm (axisPoint t))) 2
    have hGγ : ∀ t ∈ T, c'.symm (axisPoint (G t)) = Ψ (c.symm (axisPoint t)) := fun t ht =>
      ((axis_spec hc').2 _ ht.2 (hmap ((axis_spec hc).1 t ht.1))).2
    have hGc : ContinuousOn G T := (continuous_apply 2).comp_continuousOn
      (c'.continuousOn.comp (Ψ.continuous.comp_continuousOn
        (c.continuousOn_symm.comp continuous_axisPoint.continuousOn fun t ht => ht.1))
        fun t ht => ht.2)
    have hGi : InjOn G T := fun s hs t ht h => by
      have h' := Ψ.injective (((hGγ s hs).symm.trans (congrArg _ (congrArg axisPoint h))).trans
        (hGγ t ht))
      have h2 := congrArg (fun q => c q 2) h'
      simp only [c.right_inv hs.1, c.right_inv ht.1] at h2
      exact h2
    obtain ⟨hx2, hxeq⟩ := (axis_spec hc).2 x hxc hx
    have hxT : c x 2 ∈ T := ⟨hx2, by rw [mem_preimage, hxeq]; exact hyc⟩
    have hGx : G (c x 2) = c' (Ψ x) 2 := by simp only [G, hxeq]
    refine ⟨c'.source ∩ c' ⁻¹' ((fun z => z 2) ⁻¹' interior (G '' T)),
      c'.isOpen_inter_preimage (isOpen_interior.preimage (continuous_apply 2)), ⟨hyc, ?_⟩, ?_⟩
    · show c' (Ψ x) 2 ∈ interior (G '' T)
      rw [← hGx]
      exact mem_interior_iff_mem_nhds.2 (image_mem_nhds_of_injOn hGc hGi (hT.mem_nhds hxT))
    · rintro q ⟨⟨hq, hqI⟩, hqL⟩
      obtain ⟨t, ht, htq⟩ := interior_subset hqI
      refine ⟨c.symm (axisPoint t), (axis_spec hc).1 t ht.1, ?_⟩
      rw [← hGγ t ht, htq]
      exact ((axis_spec hc').2 q hq hqL).2
  choose U hU hyU hUS using hopen
  -- what it misses is compact and open on the axis of the chart
  set E : Set X := L \ S
  have hEsrc : E ⊆ φ.source := fun q hq => by_contra fun h => hq.2 ⟨q, hq.1, hΨ q h⟩
  have hE : IsCompact E := by
    have : E = L \ ⋃ y : S, U y y.2 := by
      ext q
      refine ⟨fun hq => ⟨hq.1, fun h => ?_⟩, fun hq => ⟨hq.1, fun h => hq.2 (mem_iUnion.2
        ⟨⟨q, h⟩, hyU q h⟩)⟩⟩
      obtain ⟨y, hy⟩ := mem_iUnion.1 h
      exact hq.2 (hUS y y.2 ⟨hy, hq.1⟩)
    rw [this]
    exact hL.diff (isOpen_iUnion fun y => hU y y.2)
  have hC : IsCompact ((fun q => φ q 2) '' E) := hE.image_of_continuousOn
    ((continuous_apply 2).comp_continuousOn (φ.continuousOn.mono hEsrc))
  have hO : IsOpen ((fun q => φ q 2) '' E) := by
    have hSc : IsClosed S := (hL.image Ψ.continuous).isClosed
    have : (fun q => φ q 2) '' E = axisPoint ⁻¹' (φ.target ∩ φ.symm ⁻¹' Sᶜ) := by
      ext t
      refine ⟨?_, fun ht => ⟨φ.symm (axisPoint t), ⟨(axis_spec hφL).1 t ht.1, ht.2⟩, ?_⟩⟩
      · rintro ⟨q, hq, rfl⟩
        obtain ⟨h1, h2⟩ := (axis_spec hφL).2 q (hEsrc hq) hq.1
        exact ⟨h1, show φ.symm (axisPoint (φ q 2)) ∉ S from h2.symm ▸ hq.2⟩
      · show φ (φ.symm (axisPoint t)) 2 = t
        rw [φ.right_inv ht.1]
        rfl
    rw [this]
    exact (φ.isOpen_inter_preimage_symm hSc.isOpen_compl).preimage continuous_axisPoint
  have hE0 : E = ∅ := by
    by_contra hne
    have hne' := (nonempty_iff_ne_empty.2 hne).image fun q => φ q 2
    exact noncompact_univ ℝ (IsClopen.eq_univ ⟨hC.isClosed, hO⟩ hne' ▸ hC)
  obtain ⟨x, hx, hxp⟩ : Ψ p ∈ S := by_contra fun h => (hE0 ▸ ⟨hp, h⟩ : Ψ p ∈ (∅ : Set X))
  exact Ψ.injective hxp ▸ hx

/-- A closed smooth 3-manifold is covered by a smooth complex cut along a compact straight link. -/
theorem IsStraightLink.exists_cutComplex [CompactSpace X] [Nonempty X] [IsManifold (𝓡 3) ∞ X]
    {L : Set X} (hs : IsStraightLink L) (hL : IsCompact L) :
    ∃ (m : ℕ) (K : SimplicialComplex ℝ (Fin m → ℝ)) (h : (Fin m → ℝ) → X),
      IsSmoothComplex K h ∧ h '' K.space = univ ∧ IsCutAlong K h L := by
  classical
  let π : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj i
  let Λ : Finset ((Fin 3 → ℝ) →L[ℝ] ℝ) := {π 0, -π 0, π 1, -π 1}
  let F : Finset ((Fin 3 → ℝ) →ᴬ[ℝ] ℝ) := Λ.image fun ℓ => ℓ.toContinuousAffineMap
  have hΛ : ∀ y : Fin 3 → ℝ, (∀ ℓ ∈ Λ, 0 ≤ ℓ y) ↔ y 0 = 0 ∧ y 1 = 0 := fun y => by
    simp [Λ, π, le_antisymm_iff]
    tauto
  have hchart : ∀ p : X, ∃ φ : OpenPartialHomeomorph X (Fin 3 → ℝ),
      ContMDiffOn (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ φ φ.source ∧
      ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) ∞ φ.symm φ.target ∧
      closedBall 0 3 ⊆ φ.target ∧ p ∈ φ.source ∧ φ p = 0 ∧
      (Disjoint φ.source L ∨ ∀ q ∈ φ.source, q ∈ L ↔ φ q 0 = 0 ∧ φ q 1 = 0) := by
    intro p
    by_cases hp : p ∈ L
    · obtain ⟨c, hc, hc', hpc, h0, h1, hcL⟩ := hs p hp
      obtain ⟨φ, a, ha, hφ, hφ', hball, hps, hz, hsub, hval⟩ :=
        exists_cubicalChart_of_chart hc hc' isOpen_univ hpc (mem_univ p)
      refine ⟨φ, hφ, hφ', hball, hps, hz, Or.inr fun q hq => ?_⟩
      rw [hcL q (hsub hq).1, hval]
      simp [h0, h1, ha.ne']
    · obtain ⟨φ, -, -, hφ, hφ', hball, hps, hz, hsub, -⟩ := exists_cubicalChart_of_chart
        (contMDiffOn_coordChart p) (contMDiffOn_coordChart_symm p) hL.isClosed.isOpen_compl
        (mem_coordChart_source p) hp
      exact ⟨φ, hφ, hφ', hball, hps, hz, Or.inl (disjoint_left.2 fun q hq => (hsub hq).2)⟩
  choose φ hφ hφ' hball hmem hzero hcase using hchart
  have hb : ∀ p, closedBall 0 (1 / 2) ⊆ (φ p).target := fun p =>
    (closedBall_subset_closedBall (by norm_num)).trans (hball p)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun p => (φ p).symm '' ball 0 (1 / 2))
    (fun p => (φ p).symm.isOpen_image_of_subset_source isOpen_ball
      (ball_subset_closedBall.trans (hb p)))
    fun p _ => mem_iUnion.2 ⟨p, 0, mem_ball_self (by norm_num), by
      rw [← hzero p, (φ p).left_inv (hmem p)]⟩
  suffices H : ∀ s : Finset X, ∃ (m : ℕ) (K : SimplicialComplex ℝ (Fin m → ℝ))
      (h : (Fin m → ℝ) → X), IsSmoothComplex K h ∧
        (⋃ p ∈ s, (φ p).symm '' closedBall 0 (1 / 2)) ⊆ interior (h '' K.space) ∧
        IsCutAlong K h L by
    obtain ⟨m, K, h, hh, hcov, hcut⟩ := H t
    exact ⟨m, K, h, hh, univ_subset_iff.1 ((ht.trans (iUnion₂_mono fun p _ =>
      image_mono ball_subset_closedBall)).trans (hcov.trans interior_subset)), hcut⟩
  intro s
  induction s using Finset.induction with
  | empty =>
    exact ⟨0, ⊥, fun _ => Classical.arbitrary X, ⟨by simp [SimplicialComplex.faces_bot],
      by simp [SimplicialComplex.space_bot],
      fun s hs => by simp [SimplicialComplex.faces_bot] at hs⟩, by simp,
      fun x hx => by simp [SimplicialComplex.space_bot] at hx⟩
  | insert p s _ ih =>
    obtain ⟨m, K, h, hh, hcov, hcut⟩ := ih
    have hc : IsCompact (⋃ q ∈ s, (φ q).symm '' closedBall 0 (1 / 2)) :=
      s.isCompact_biUnion fun q _ => (isCompact_closedBall _ _).image_of_continuousOn
        ((φ q).continuousOn_symm.mono (hb q))
    obtain ⟨B, hB, hBs, hBc⟩ := exists_isSmoothComplexIn_cube (I := 𝓡 3) (hφ p) (hφ' p)
      ((closedBall_subset_closedBall (by norm_num)).trans (hball p)) F
    obtain ⟨m', K', h', Ψ, hh', hcov', hΨid, hkeep, hcut', -⟩ :=
      (isSmoothComplexIn_iff_isSmoothComplex.2 hh).exists_extend hc hcov (hφ p) (hφ' p) (hball p)
        hB hBs
    have hBt : B.space ⊆ (φ p).target :=
      hBs.trans_subset ((closedBall_subset_closedBall (by norm_num)).trans (hball p))
    refine ⟨m', K', h', isSmoothComplexIn_iff_isSmoothComplex.1 hh', ?_, hcut' L ?_ ?_⟩
    · rw [Finset.set_biUnion_insert, union_comm]
      exact hcov'
    · rcases hcase p with hd | hax
      · have hfix : ∀ q ∈ L, Ψ q = q := fun q hq => hΨid q fun hqs => disjoint_left.1 hd hqs hq
        exact hcut.comp (fun q hq => (hfix q hq).symm ▸ hq) fun q hq => by
          have := Ψ.injective (hfix _ hq)
          rwa [← this]
      · have hm : MapsTo Ψ L L := hkeep L ↑Λ
          (fun q hq => (hax q hq).trans (hΛ _).symm) hcut
        exact hcut.comp hm fun q hq => mapsTo_line_iff hL hs hax hΨid hm hq
    · intro x hx hxL
      rcases hcase p with hd | hax
      · exact absurd hxL (disjoint_left.1 hd ((φ p).map_target (hBt hx)))
      have hx0 : x 0 = 0 ∧ x 1 = 0 := by
        have := (hax _ ((φ p).map_target (hBt hx))).1 hxL
        rwa [(φ p).right_inv (hBt hx)] at this
      obtain ⟨u, hu, hxu⟩ := exists_face_mem_openFace B hx
      refine ⟨u, hu, openFace_subset_convexHull u hxu, fun z hz => ?_⟩
      have hzt := hBt (B.convexHull_subset_space hu hz)
      refine (hax _ ((φ p).map_target hzt)).2 ?_
      rw [(φ p).right_inv hzt, ← hΛ]
      intro ℓ hℓ
      obtain ⟨v, hv, hxv, hvℓ⟩ := hBc _ (Finset.mem_image_of_mem _ hℓ) x hx
        (show 0 ≤ ℓ x from (hΛ x).2 hx0 ℓ hℓ)
      exact hvℓ (convexHull_subset_of_openFace_mem hu hv (subset_convexHull ℝ _) hxu hxv hz)

omit [T2Space X] in
/-- A face of a complex which the map carries injectively into a straight link has at most two
vertices. -/
theorem IsStraightLink.card_le_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Set X} (hs : IsStraightLink L) {h : E → X} {t : Finset E}
    (hind : AffineIndependent ℝ ((↑) : t → E)) (hc : ContinuousOn h (convexHull ℝ (t : Set E)))
    (hi : InjOn h (convexHull ℝ (t : Set E))) (hm : MapsTo h (convexHull ℝ (t : Set E)) L) :
    t.card ≤ 2 := by
  classical
  by_contra hcard
  obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ :=
    Finset.two_lt_card.1 (show 2 < t.card by omega)
  let x : E := (3 : ℝ)⁻¹ • a + (3 : ℝ)⁻¹ • b + (3 : ℝ)⁻¹ • d
  let P : ℝ × ℝ → E := fun w => x + w.1 • (b - a) + w.2 • (d - a)
  have hPc : Continuous P := by fun_prop
  have hPi : Injective P := by
    intro w w' hw
    have h0 : (w.1 - w'.1) • (b - a) + (w.2 - w'.2) • (d - a) = 0 := by
      linear_combination (norm := module) hw
    have hli := (hind.comp_embedding ⟨![⟨a, ha⟩, ⟨b, hb⟩, ⟨d, hd⟩], fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp_all [Subtype.ext_iff, eq_comm]⟩)
    have := affineIndependent_iff.1 hli Finset.univ
      ![-(w.1 - w'.1) - (w.2 - w'.2), w.1 - w'.1, w.2 - w'.2]
      (by
        rw [Fin.sum_univ_three]
        show (-(w.1 - w'.1) - (w.2 - w'.2)) + (w.1 - w'.1) + (w.2 - w'.2) = 0
        ring) (by
        rw [Fin.sum_univ_three]
        show (-(w.1 - w'.1) - (w.2 - w'.2)) • a + (w.1 - w'.1) • b + (w.2 - w'.2) • d = 0
        linear_combination (norm := module) h0)
    have h1 := this 1 (Finset.mem_univ _)
    have h2 := this 2 (Finset.mem_univ _)
    simp at h1 h2
    exact Prod.ext (sub_eq_zero.1 h1) (sub_eq_zero.1 h2)
  have hPt : ∀ w : ℝ × ℝ, |w.1| ≤ 1 / 6 → |w.2| ≤ 1 / 6 → P w ∈ convexHull ℝ (t : Set E) := by
    intro w h1 h2
    rw [abs_le] at h1 h2
    have hsub : ({a, b, d} : Set E) ⊆ (t : Set E) := by
      simp [insert_subset_iff, ha, hb, hd]
    refine convexHull_mono hsub ?_
    have := (convex_convexHull ℝ ({a, b, d} : Set E)).sum_mem (t := Finset.univ)
      (w := ![(3 : ℝ)⁻¹ - w.1 - w.2, (3 : ℝ)⁻¹ + w.1, (3 : ℝ)⁻¹ + w.2]) (z := ![a, b, d])
      (fun i _ => by fin_cases i <;> simp <;> norm_num <;> linarith)
      (by simp [Fin.sum_univ_three]; ring)
      (fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp))
    convert this using 1
    simp [Fin.sum_univ_three, P, x]
    module
  obtain ⟨c, -, -, hxc, -, -, hcL⟩ :=
    hs _ (hm (hPt 0 (by simp) (by simp)))
  have hnhds : ∀ᶠ w in 𝓝 (0 : ℝ × ℝ), |w.1| ≤ 1 / 6 ∧ |w.2| ≤ 1 / 6 :=
    ((continuous_abs.comp continuous_fst).tendsto' 0 0 (by simp)
      |>.eventually (ge_mem_nhds (by norm_num))).and
    ((continuous_abs.comp continuous_snd).tendsto' 0 0 (by simp)
      |>.eventually (ge_mem_nhds (by norm_num)))
  have hev : ∀ᶠ w in 𝓝 (0 : ℝ × ℝ), P w ∈ convexHull ℝ (t : Set E) ∧ h (P w) ∈ c.source := by
    have h1 : ∀ᶠ w in 𝓝 (0 : ℝ × ℝ), P w ∈ convexHull ℝ (t : Set E) :=
      hnhds.mono fun w hw => hPt w hw.1 hw.2
    refine h1.and ?_
    have h2 : Tendsto P (𝓝 0) (𝓝[convexHull ℝ (t : Set E)] P 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hPc.tendsto 0, h1⟩
    exact ((hc _ (hPt 0 (by simp) (by simp))).tendsto.comp h2).eventually
      (c.open_source.mem_nhds hxc)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.eventually_nhds_iff.1 hev
  set r : ℝ := δ / 2
  let f : ℝ × ℝ → ℝ := fun w => c (h (P w)) 2
  have hball : ∀ w : ℝ × ℝ, |w.1| ≤ r → |w.2| ≤ r → dist w 0 < δ := fun w h1 h2 => by
    rw [dist_zero_right, Prod.norm_def]
    simp only [Real.norm_eq_abs, max_lt_iff]
    constructor <;> simp only [r] at h1 h2 <;> linarith
  have hfi : ∀ w w' : ℝ × ℝ, dist w 0 < δ → dist w' 0 < δ → f w = f w' → w = w' := by
    intro w w' hw hw' hf
    obtain ⟨hwt, hws⟩ := hδsub hw
    obtain ⟨hwt', hws'⟩ := hδsub hw'
    refine hPi (hi hwt hwt' ?_)
    rw [← ((axis_spec hcL).2 _ hws (hm hwt)).2, ← ((axis_spec hcL).2 _ hws' (hm hwt')).2]
    exact congrArg (fun u => c.symm (axisPoint u)) hf
  have hr : 0 < r := half_pos hδ
  -- two arcs between the points `(-r, 0)` and `(r, 0)`
  let g : ℝ → ℝ → ℝ × ℝ := fun σ s => (s, σ * (r - |s|))
  have hg : ∀ σ : ℝ, |σ| ≤ 1 → ∀ s ∈ Icc (-r) r, dist (g σ s) 0 < δ := by
    intro σ hσ s hs
    have hs' : |s| ≤ r := abs_le.2 hs
    refine hball _ hs' ?_
    simp only [g, abs_mul]
    calc |σ| * |(r - |s|)| ≤ 1 * |(r - |s|)| := by gcongr
      _ ≤ r := by rw [one_mul, abs_le]; constructor <;> linarith [abs_nonneg s]
  have hfc : ∀ σ : ℝ, |σ| ≤ 1 → ContinuousOn (fun s => f (g σ s)) (Icc (-r) r) := by
    intro σ hσ
    have hgc : Continuous (g σ) := by fun_prop
    have : ContinuousOn (fun s => h (P (g σ s))) (Icc (-r) r) :=
      hc.comp (hPc.comp hgc).continuousOn fun s hs => (hδsub (hg σ hσ s hs)).1
    exact (continuous_apply 2).comp_continuousOn (c.continuousOn.comp this
      fun s hs => (hδsub (hg σ hσ s hs)).2)
  have hl : ∀ σ : ℝ, g σ (-r) = (-r, 0) := fun σ => by simp [g, abs_of_pos hr]
  have hrt : ∀ σ : ℝ, g σ r = (r, 0) := fun σ => by simp [g, abs_of_pos hr]
  have hne : f (-r, 0) ≠ f (r, 0) := fun he => by
    have := congrArg Prod.fst (hfi _ _ (hball (-r, 0) (by simp [abs_of_pos hr]) (by simp [hr.le]))
      (hball (r, 0) (by simp [abs_of_pos hr]) (by simp [hr.le])) he)
    simp at this
    linarith
  set v : ℝ := (f (-r, 0) + f (r, 0)) / 2
  have hv : v ∈ uIcc (f (-r, 0)) (f (r, 0)) := by
    simp only [v, mem_uIcc]
    rcases le_total (f (-r, 0)) (f (r, 0)) with h' | h'
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  have hval : ∀ σ : ℝ, |σ| ≤ 1 → ∃ s ∈ Icc (-r) r, f (g σ s) = v := by
    intro σ hσ
    have hle : -r ≤ r := by linarith
    have := intermediate_value_uIcc (f := fun s => f (g σ s)) (a := -r) (b := r)
      (by rw [uIcc_of_le hle]; exact hfc σ hσ)
    rw [hl, hrt] at this
    obtain ⟨s, hs, hsv⟩ := this hv
    exact ⟨s, uIcc_of_le hle ▸ hs, hsv⟩
  obtain ⟨s, hs, hsv⟩ := hval 1 (by simp)
  obtain ⟨s', hs', hsv'⟩ := hval (-1) (by simp)
  have heq := hfi _ _ (hg 1 (by simp) s hs) (hg (-1) (by simp) s' hs') (hsv.trans hsv'.symm)
  simp only [g, Prod.mk.injEq] at heq
  obtain ⟨rfl, h2⟩ := heq
  have hs0 : |s| = r := by linarith
  rcases abs_eq hr.le |>.1 hs0 with rfl | rfl
  · rw [hrt] at hsv; simp only [v] at hsv; exact hne (by linarith)
  · rw [hl] at hsv; simp only [v] at hsv; exact hne (by linarith)

end QuantumHyperbolic

end
