/-
Lifted tetrahedra near their truncation triangles, in the coordinates of the cusps.
-/
import Canon.Hyperbolic.BlochInvariant.Proofs.Cusps
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.CuspBalls
import Canon.Lemmas.SpineCalculus.Peripheral.Triangle
import Canon.ThreeDIndex.Invariance.Proofs.Holonomy.CuspCover
import Canon.ThreeDIndex.Invariance.Proofs.Lift.Basic
import Canon.ThreeDIndex.Invariance.Proofs.Peripheral.ImageClass

/-!
# Charts at the corners of lifts

Near a truncation triangle a lift of a tetrahedron is a translate of the lift of the cusp band,
read in plane coordinates.  The ideal vertex there is the translated centre of the cusp.

## Main definitions

* `SpineCalculus.CornerChart`: such coordinates at a corner of a lift.

## Main results

* `SpineCalculus.nonempty_cornerChart`: every corner of every lift has one.
* `SpineCalculus.CornerChart.vertex_eq`: the ideal vertex is the translated centre.
-/

noncomputable section

open Set Filter TuraevViro TuraevViro.GluedTetrahedra Hyperbolic Hyperbolic.CompleteStructure
open scoped MatrixGroups Manifold OnePoint Topology

namespace SpineCalculus

open Canon.UpperHalfSpace3 (Gaussian.torusExp)

/-- The tetrahedron cut at all four corners, with the cuts. -/
def cutTetrahedron : Set (Fin 4 → ℝ) :=
  {x | x ∈ stdSimplex ℝ (Fin 4) ∧ ∀ b, x b ≤ 2 / 3}

/-- The part of the cut tetrahedron within a width of the cut at `a`. -/
def cornerNhd (a : Fin 4) (ε : ℝ) : Set (Fin 4 → ℝ) :=
  {x | x ∈ cutTetrahedron ∧ 2 / 3 - ε < x a}

/-- The cut tetrahedron is compact. -/
theorem isCompact_cutTetrahedron : IsCompact cutTetrahedron := by
  rw [show cutTetrahedron = stdSimplex ℝ (Fin 4) ∩ ⋂ b, {x | x b ≤ 2 / 3} by
    ext; simp [cutTetrahedron]]
  exact (isCompact_stdSimplex ℝ (Fin 4)).inter_right
    (isClosed_iInter fun b => isClosed_le (continuous_apply b) continuous_const)

/-- A neighbourhood of a cut is convex. -/
theorem convex_cornerNhd (a : Fin 4) (ε : ℝ) : Convex ℝ (cornerNhd a ε) := by
  rintro x ⟨⟨hx, hx'⟩, hxa⟩ y ⟨⟨hy, hy'⟩, hya⟩ s t hs ht hst
  exact ⟨⟨convex_stdSimplex ℝ (Fin 4) hx hy hs ht hst,
    fun b => convex_Iic (2 / 3 : ℝ) (hx' b) (hy' b) hs ht hst⟩,
    convex_Ioi (2 / 3 - ε) hxa hya hs ht hst⟩

/-- A truncation triangle lies in each of its neighbourhoods. -/
theorem trianglePoints_subset_cornerNhd {a : Fin 4} {ε : ℝ} (hε : 0 < ε) :
    trianglePoints a ⊆ cornerNhd a ε := fun x hx =>
  ⟨⟨hx.1, fun b => by
    rcases eq_or_ne b a with rfl | hb
    · exact hx.2.le
    · linarith [le_third_of_mem_trianglePoints hx hb]⟩, by rw [hx.2]; linarith⟩

/-- A point near the cut at `a` and off it is in the punctured tetrahedron. -/
theorem mem_puncturedTetrahedron_of_lt {a : Fin 4} {ε : ℝ} (hε : ε ≤ 1 / 3) {x : Fin 4 → ℝ}
    (hx : x ∈ cornerNhd a ε) (hxa : x a < 2 / 3) : x ∈ puncturedTetrahedron := by
  refine ⟨hx.1.1, fun b => ?_⟩
  rcases eq_or_ne b a with rfl | hb
  · exact hxa
  · have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {a, b})
      fun i _ _ => hx.1.1.1 i
    rw [Finset.sum_pair hb.symm, hx.1.1.2] at h
    linarith [hx.2]

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The map of the cut tetrahedron `t` into the space. -/
def cutPoint (t : T.Tet) : C(cutTetrahedron, M) where
  toFun x := T.homeo (Quot.mk _ ⟨t, x.1, x.2.1, fun b _ => x.2.2 b⟩)
  continuous_toFun := T.homeo.continuous.comp (continuous_quot_mk.comp
    ((continuous_sigmaMk (σ := fun t => truncatedTetrahedron (T.ideal t)) (i := t)).comp
      (continuous_subtype_val.subtype_mk _)))

variable [ChartedSpace (EuclideanHalfSpace 3) M] {T}
  {S : CompleteStructure ↥((𝓡∂ 3).interior M)} {k : ℕ} {g : Fin k → SL(2, ℂ)}
  (C : CuspCover S g)

/-- Coordinates of a lift near one of its corners: a cusp, an element of the group and plane
coordinates in which the lift is the translate by the element of the lift of the cusp band. -/
structure CornerChart (L : T.Lift S) (a : Fin 4) where
  /-- The cusp. -/
  idx : Fin k
  /-- The element of the group. -/
  deck : S.Γ
  /-- The width of the neighbourhood. -/
  width : ℝ
  width_pos : 0 < width
  width_le : width ≤ 1 / 3
  /-- The plane coordinates. -/
  plane : C(cornerNhd a width, ℝ × ℝ)
  mem_band : ∀ x : cornerNhd a width, cutPoint T L.tet ⟨x.1, x.2.1⟩ ∈ C.band idx
  torusExp_plane : ∀ x, Gaussian.torusExp (plane x) = (C.coord idx ⟨_, mem_band x⟩).1
  map_eq : ∀ (x : cornerNhd a width) (hx : x.1 ∈ puncturedTetrahedron),
    L.map ⟨x.1, hx⟩ = deck • C.lift idx (plane x, (C.coord idx ⟨_, mem_band x⟩).2)

variable [T2Space M] [CompactSpace M]

/-- Points off the cuts lie below the top of their band. -/
theorem CornerChart.coord_lt {L : T.Lift S} {a : Fin 4} (c : CornerChart C L a)
    (x : cornerNhd a c.width) (hx : x.1 ∈ puncturedTetrahedron) :
    (C.coord c.idx ⟨_, c.mem_band x⟩).2 < C.top c.idx :=
  C.coord_lt _ _ (homeo_mem_interior L.tet ⟨x.1, hx⟩)

/-- **Every corner of every lift has coordinates.** -/
theorem nonempty_cornerChart (h : ∀ t a, T.ideal t a) (L : T.Lift S) (a : Fin 4) :
    Nonempty (CornerChart C L a) := by
  classical
  have hsub : trianglePoints a ⊆ cutTetrahedron := fun x hx =>
    (trianglePoints_subset_cornerNhd one_pos hx).1
  let f : trianglePoints a → M := fun x => cutPoint T L.tet ⟨x.1, hsub x.2⟩
  have hf : Continuous f := (cutPoint T L.tet).continuous.comp
    (continuous_subtype_val.subtype_mk _)
  have hfb : ∀ x, ∃ i, f x ∈ C.band i := fun x => by
    have hx : f x ∈ T.truncationSurface :=
      ⟨L.tet, a, ⟨x.1, trianglePoints_subset_truncated _ _ x.2⟩, h _ _, x.2.2, rfl⟩
    rw [truncationSurface_eq_boundary, ← C.iUnion_torus] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact ⟨i, C.range_torus_subset i hi⟩
  obtain ⟨i, hi⟩ := hfb (centreDot a)
  have hall : ∀ x, f x ∈ C.band i := by
    have : PreconnectedSpace (trianglePoints a) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_trianglePoints a).isPreconnected
    have hcl : IsClopen (f ⁻¹' C.band i) := by
      refine ⟨⟨?_⟩, (C.isOpen_band i).preimage hf⟩
      have : (f ⁻¹' C.band i)ᶜ = ⋃ j : {j // j ≠ i}, f ⁻¹' C.band j.1 := by
        ext x
        refine ⟨fun hx => ?_, fun hx hx' => ?_⟩
        · obtain ⟨j, hj⟩ := hfb x
          exact mem_iUnion.2 ⟨⟨j, fun e => hx (e ▸ hj : f x ∈ C.band i)⟩, hj⟩
        · obtain ⟨⟨j, hj⟩, hx⟩ := mem_iUnion.1 hx
          exact Set.disjoint_left.1 (C.disjoint_band hj) hx hx'
      rw [this]
      exact isOpen_iUnion fun j => (C.isOpen_band j.1).preimage hf
    exact fun x => (hcl.eq_univ ⟨centreDot a, hi⟩).ge (mem_univ x)
  -- a width within which the lift stays in the band
  obtain ⟨ε, hε0, hε, hband⟩ : ∃ ε, 0 < ε ∧ ε ≤ 1 / 3 ∧
      ∀ x : cornerNhd a ε, cutPoint T L.tet ⟨x.1, x.2.1⟩ ∈ C.band i := by
    have : CompactSpace cutTetrahedron := isCompact_iff_compactSpace.1 isCompact_cutTetrahedron
    let K : Set cutTetrahedron := (cutPoint T L.tet ⁻¹' C.band i)ᶜ
    have hK : IsCompact K :=
      (((C.isOpen_band i).preimage (cutPoint T L.tet).continuous).isClosed_compl).isCompact
    rcases K.eq_empty_or_nonempty with hK0 | hK0
    · exact ⟨1 / 3, by norm_num, le_rfl, fun x =>
        not_not.1 fun hx => eq_empty_iff_forall_notMem.1 hK0 _ hx⟩
    obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hK0
      ((continuous_apply a).comp continuous_subtype_val).continuousOn
    have hlt : x₀.1 a < 2 / 3 := (x₀.2.2 a).lt_of_ne fun e =>
      hx₀ (hall ⟨x₀.1, x₀.2.1, e⟩)
    refine ⟨min (2 / 3 - x₀.1 a) (1 / 3), lt_min (by linarith) (by norm_num), min_le_right _ _,
      fun x => not_not.1 fun hx => ?_⟩
    have h1 : x.1 a ≤ x₀.1 a := hmax (a := ⟨x.1, x.2.1⟩) hx
    have h2 := x.2.2
    linarith [min_le_left (2 / 3 - x₀.1 a) (1 / 3)]
  -- plane coordinates
  have hmid : centreDot a ∈ {x : trianglePoints a | x.1 ∈ cornerNhd a ε} :=
    trianglePoints_subset_cornerNhd hε0 (centreDot a).2
  have : ContractibleSpace (cornerNhd a ε) :=
    (convex_cornerNhd a ε).contractibleSpace ⟨_, hmid⟩
  have : LocallyPathConnectedSpace (cornerNhd a ε) :=
    (convex_cornerNhd a ε).locallyPathConnectedSpace
  let F : C(cornerNhd a ε, (Circle × Circle) × ℝ) :=
    ⟨fun x => C.coord i ⟨_, hband x⟩, (C.coord i).continuous.comp (((cutPoint T
        L.tet).continuous.comp
      (continuous_subtype_val.subtype_mk _)).subtype_mk _)⟩
  have hlift : ∀ f : C(cornerNhd a ε, Circle), ∃ θ : C(cornerNhd a ε, ℝ),
      ∀ x, Circle.exp (2 * Real.pi * θ x) = f x := fun f => by
    obtain ⟨e₀, he⟩ := Circle.exp_surjective (f ⟨_, hmid⟩)
    obtain ⟨θ, ⟨-, hθ⟩, -⟩ :=
      Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f ⟨_, hmid⟩ e₀ he
    refine ⟨⟨fun x => θ x / (2 * Real.pi), θ.continuous.div_const _⟩, fun x => ?_⟩
    show Circle.exp (2 * Real.pi * (θ x / (2 * Real.pi))) = f x
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
    exact congrFun hθ x
  obtain ⟨θ₁, hθ₁⟩ := hlift ⟨fun x => (F x).1.1, by fun_prop⟩
  obtain ⟨θ₂, hθ₂⟩ := hlift ⟨fun x => (F x).1.2, by fun_prop⟩
  let v : C(cornerNhd a ε, ℝ × ℝ) := θ₁.prodMk θ₂
  have hv : ∀ x, Gaussian.torusExp (v x) = (F x).1 := fun x => Prod.ext (hθ₁ x) (hθ₂ x)
  -- the two lifts over the part off the cut
  let U : Set (Fin 4 → ℝ) := {x | x ∈ cornerNhd a ε ∧ x a < 2 / 3}
  have hUc : Convex ℝ U := fun x hx y hy s t hs ht hst =>
    ⟨convex_cornerNhd a ε hx.1 hy.1 hs ht hst, convex_Iio (2 / 3 : ℝ) hx.2 hy.2 hs ht hst⟩
  have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.1 hUc.isPreconnected
  have hUp : ∀ x : U, x.1 ∈ puncturedTetrahedron := fun x =>
    mem_puncturedTetrahedron_of_lt hε x.2.1 x.2.2
  have ht : ∀ x : U, C.low i < (F ⟨x.1, x.2.1⟩).2 ∧ (F ⟨x.1, x.2.1⟩).2 < C.top i := fun x =>
    ⟨(C.coord_mem i _).1, C.coord_lt i _ (homeo_mem_interior L.tet ⟨x.1, hUp x⟩)⟩
  let g₂ : U → UpperHalfSpace := fun x => C.lift i (v ⟨x.1, x.2.1⟩, (F ⟨x.1, x.2.1⟩).2)
  have hg₂ : Continuous g₂ := by
    have hinc : Continuous fun x : U => (⟨x.1, x.2.1⟩ : cornerNhd a ε) :=
      continuous_subtype_val.subtype_mk _
    exact (C.continuousOn_lift i).comp_continuous
      ((v.continuous.comp hinc).prodMk ((continuous_snd.comp F.continuous).comp hinc)) ht
  have hproj : ∀ x : U, S.proj (L.map ⟨x.1, hUp x⟩) = S.proj (g₂ x) := fun x => Subtype.ext <|
    (L.proj_map _).trans (C.proj_lift i ⟨_, hband ⟨x.1, x.2.1⟩⟩ _ (ht x).2 (hv _)).symm
  have hUne : ∃ x, x ∈ U := by
    refine ⟨fun b => if b = a then 2 / 3 - ε / 2 else 1 / 9 + ε / 6,
      ⟨⟨⟨fun b => by dsimp only; split_ifs <;> linarith, ?_⟩,
        fun b => by dsimp only; split_ifs <;> linarith⟩, by simp; linarith⟩, by simp; linarith⟩
    fin_cases a <;> simp [Fin.sum_univ_four] <;> ring
  obtain ⟨x₀, hx₀⟩ := hUne
  obtain ⟨γ, hγ, hγx⟩ := S.proj_eq_iff_exists_mem.1 (hproj ⟨x₀, hx₀⟩).symm
  have heq : (fun x : U => γ (g₂ x)) = fun x => L.map ⟨x.1, hUp x⟩ :=
    S.proj_isQuotientCoveringMap.isCoveringMap.eq_of_comp_eq (γ.continuous.comp hg₂)
      (L.map.continuous.comp (continuous_subtype_val.subtype_mk _))
      (funext fun x => (S.proj_apply_of_mem hγ _).trans (hproj x).symm) ⟨x₀, hx₀⟩ hγx
  exact ⟨{
    idx := i
    deck := ⟨γ, hγ⟩
    width := ε
    width_pos := hε0
    width_le := hε
    plane := v
    mem_band := hband
    torusExp_plane := hv
    map_eq := fun x hx => (congrFun heq ⟨x.1, x.2, hx.2 a⟩).symm }⟩

variable {C}

/-- **The ideal vertex of a lift at a corner is the translated centre of the cusp.** -/
theorem CornerChart.vertex_eq (h : ∀ t a, T.ideal t a) (hS : S.IsOriented) {L : T.Lift S} {a : Fin
    4}
    (c : CornerChart C L a) {v : Fin 4 → OnePoint ℂ} (hv : L.HasIdealVertices v) :
    v a = moebiusAtInfinity ((lift hS).toFun c.deck) (moebiusAtInfinity (g c.idx) ∞) := by
  refine vert_unique hv fun y hy hya => ?_
  set W := cornerNhd a c.width
  let lW : Filter puncturedTetrahedron := comap Subtype.val (𝓝 y)
  have hev : ∀ᶠ x in lW, x.1 a > 2 / 3 - c.width :=
    (tendsto_comap (f := Subtype.val)).eventually <|
      ((continuous_apply a).tendsto y).eventually (lt_mem_nhds (by rw [hya]; linarith
        [c.width_pos]))
  have hmem : ∀ x : puncturedTetrahedron, x.1 a > 2 / 3 - c.width → x.1 ∈ W := fun x hx =>
    ⟨⟨x.2.1, fun b => (x.2.2 b).le⟩, hx⟩
  let y' : W := ⟨y, trianglePoints_subset_cornerNhd c.width_pos ⟨hy, hya⟩⟩
  let tt : W → ℝ := fun x => (C.coord c.idx ⟨_, c.mem_band x⟩).2
  have htt : Continuous tt := continuous_snd.comp ((C.coord c.idx).continuous.comp
    (((cutPoint T L.tet).continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _))
  have htop : tt y' = C.top c.idx := by
    refine le_antisymm (C.coord_mem _ _).2 (not_lt.1 fun hlt => ?_)
    have h1 := (S.proj (C.lift c.idx (c.plane y', tt y'))).2
    rw [C.proj_lift c.idx ⟨_, c.mem_band y'⟩ (c.plane y') hlt (c.torusExp_plane y')] at h1
    have h2 : cutPoint T L.tet ⟨y, y'.2.1⟩ ∈ (𝓡∂ 3).boundary M := by
      rw [← truncationSurface_eq_boundary T]
      by_contra hn
      exact hn ⟨L.tet, a, ⟨y, trianglePoints_subset_truncated _ _ ⟨hy, hya⟩⟩,
        h L.tet a, hya, rfl⟩
    rw [← ModelWithCorners.compl_interior] at h2
    exact h2 h1
  refine Tendsto.congr' (f₁ := fun x : puncturedTetrahedron =>
      (lift hS).toFun c.deck • (g c.idx • ((g c.idx)⁻¹ • (c.deck⁻¹ • L.map x)))) ?_ ?_
  · refine Eventually.of_forall fun x => ?_
    dsimp only
    rw [smul_inv_smul, show (lift hS).toFun c.deck • c.deck⁻¹ • L.map x =
      moebius ((lift hS).toFun c.deck) (c.deck⁻¹ • L.map x) from rfl, moebius_lift]
    exact smul_inv_smul c.deck (L.map x)
  refine (tendsto_smul_idealNhds ((lift hS).toFun c.deck) _).comp
    (((tendsto_smul_idealNhds (g c.idx) ∞).comp
      (tendsto_idealNhds_infty_of_t (tendsto_atTop.2 fun R => ?_))))
  obtain ⟨δ, hδ, hR⟩ := C.eventually_high c.idx R
  obtain ⟨N, hN, hNy⟩ : ∃ N ∈ 𝓝 y, ∀ x : W, x.1 ∈ N → δ < tt x := by
    have := htt.continuousAt.preimage_mem_nhds (x := y') (Ioi_mem_nhds (htop.symm ▸ hδ))
    rw [mem_nhds_subtype] at this
    obtain ⟨N, hN, hsub⟩ := this
    exact ⟨N, hN, fun x hx => hsub hx⟩
  filter_upwards [hev, preimage_mem_comap hN] with x hx hxN
  have hxW := hmem x hx
  rw [c.map_eq ⟨x.1, hxW⟩ x.2, inv_smul_smul]
  exact (hR _ _ (C.coord_mem _ _).1 (hNy ⟨x.1, hxW⟩ hxN) (c.coord_lt C ⟨x.1, hxW⟩ x.2)).le

end SpineCalculus

end
