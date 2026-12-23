/-
A fusion on a five-holed sphere keeps seams outside its four-holed piece.
-/
import Canon.BordismPresentation.GenusZero.Witnesses.FourHoles
import Canon.Lemmas.BordismPresentation.GenusZero.Param
import Canon.Lemmas.BordismPresentation.GenusZero.TreeMarking
import Canon.Lemmas.BordismPresentation.GenusZero.TreeRotation
import Canon.Lemmas.BordismPresentation.Markings.Connected.PieceTransfer
import Canon.Lemmas.Skein.DiscHolesType
import Canon.Lemmas.Surface.DiscType
import Canon.Surface.LegoGraph.Witnesses.FusionMove

/-!
# A fusion inside a larger surface

The five-holed sphere is parametrised by the model disc with four holes.  The bracketing
`((a b) c) d` cuts off a four-holed sphere which a radial map carries the standard one onto, so
the standard fusion goes into it.  The seams of the remaining pair of pants stay, and avoid the
two exchanged curves.

* `Surface.FusionKeepWitness.exists_isFusionMove_keeps_seam`: the fusion.
-/

open scoped Manifold ContDiff
open Metric Set Surface Surface.Planar BordismPresentation BordismPresentation.GenusZero
  BordismPresentation.Markings

noncomputable section

namespace Surface.FusionKeepWitness

/-- The centres of the holes. -/
def centres : Fin 4 → ℂ :=
  ![-3 / 4, -1 / 4, 1 / 4, 3 / 4]

/-- The unit disc with four holes of radius `1/8` on the real axis. -/
def sphere5 : CircleDomain 5 where
  centre := Matrix.vecCons 0 centres
  radius := Matrix.vecCons 1 fun _ => 1 / 8
  side := Matrix.vecCons 1 fun _ => -1
  radius_pos k := by fin_cases k <;> simp
  side_eq k := by fin_cases k <;> simp
  separated k j hkj z hz := by
    have hre := Complex.abs_re_le_norm
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hz' := congrArg (· ^ 2) hz
    simp only [Complex.sq_norm, Complex.normSq_apply] at hz'
    fin_cases k <;> fin_cases j <;> (try exact absurd rfl hkj) <;>
      simp [centres] at hz' ⊢ <;>
      nlinarith [sq_nonneg z.im, sq_nonneg (z.re + 1), sq_nonneg (z.re - 1),
        sq_nonneg (z.re + 1 / 2), sq_nonneg (z.re - 1 / 2), sq_nonneg z.re]

/-- The five-holed sphere. -/
abbrev Sphere5 : Type := sphere5.carrier

theorem carrier_eq : sphere5.carrier = Skein.discWithHoles centres fun _ => 1 / 8 := by
  ext z
  simp only [CircleDomain.carrier, CircleDomain.defining, sphere5, Skein.discWithHoles,
    mem_ofPred_eq, Fin.forall_fin_succ, mem_sdiff, mem_closedBall, mem_iUnion, mem_ball,
    dist_eq_norm, not_exists, not_lt]
  simp [centres]
  intro _
  rw [← inv_pow, sq_le_sq₀ (by norm_num) (norm_nonneg _), sq_le_sq₀ (by norm_num) (norm_nonneg _),
    sq_le_sq₀ (by norm_num) (norm_nonneg _), sq_le_sq₀ (by norm_num) (norm_nonneg _)]

/-- The lowest points of the circles. -/
def vertex (k : Fin 5) : ℂ :=
  sphere5.centre k - sphere5.radius k * Complex.I

theorem vertex_mem_sphere (k : Fin 5) :
    vertex k ∈ sphere (sphere5.centre k) (sphere5.radius k) := by
  simp [vertex, abs_of_pos (sphere5.radius_pos k)]

/-- The five-holed sphere with the lowest point of each circle marked. -/
def eSurface : ESurface (𝓡∂ 2) Sphere5 where
  orientation := sphere5.orientation
  finrank_eq_two := finrank_euclideanSpace_fin
  t2Space := inferInstance
  compactSpace := sphere5.compactSpace (by simp [sphere5])
  markedPoints := Subtype.val ⁻¹' range vertex
  markedPoints_subset p := by
    rintro ⟨k, hk⟩
    exact sphere5.mem_boundary.2 ⟨k, hk ▸ vertex_mem_sphere k⟩
  existsUnique_markedPoint p hp := by
    obtain ⟨k, hk⟩ := sphere5.mem_boundary.1 hp
    rw [sphere5.connectedComponentIn_boundary hk]
    refine ⟨⟨vertex k, sphere5.sphere_subset_carrier k (vertex_mem_sphere k)⟩,
      ⟨mem_range_self k, vertex_mem_sphere k⟩, ?_⟩
    rintro ⟨q, _⟩ ⟨⟨j, rfl : vertex j = q⟩, hs⟩
    refine Subtype.ext (congrArg vertex ?_)
    by_contra hjk
    exact (sphere5.defining_pos_of_ne (Ne.symm hjk) (mem_sphere_iff_norm.1 hs)).ne'
      (sphere5.defining_eq_zero_iff.2 (mem_sphere_iff_norm.1 (vertex_mem_sphere j)))

theorem exists_isParam : ∃ Φ, IsParam eSurface 4 Φ := by
  refine GenusZero.exists_isParam eSurface (n := 5) ?_ (by norm_num)
  have hc : Skein.IsHoleConfiguration centres fun _ => 1 / 8 := by
    refine ⟨fun i => ⟨by norm_num, closedBall_subset_ball' ?_⟩, fun i j hij =>
      closedBall_disjoint_closedBall ?_⟩
    · fin_cases i <;> norm_num [centres]
    · fin_cases i <;> fin_cases j <;> simp [centres, dist_eq_norm] at hij ⊢ <;> norm_num
  exact (Skein.isOfType_discWithHoles hc).of_homeomorph (Homeomorph.setCongr carrier_eq.symm)

/-- The radial map from the standard four-holed sphere onto the disc of radius `17/6` about `-1`
with its three holes: a translation up to radius `11/4`. -/
def radial : ℂ ≃ₜ ℂ :=
  ((FusionWitness.stretchHomeo 0 (r₀ := 11 / 4) (r₁ := 66 / 17) (s := 4) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).trans
      (Homeomorph.mulLeft₀ (17 / 24) (by norm_num))).trans (Homeomorph.addLeft (-1))

theorem radial_apply (z : ℂ) :
    radial z = -1 + 17 / 24 * FusionWitness.stretch 0 (11 / 4) (66 / 17) 4 z :=
  rfl

theorem radial_inner {z : ℂ} (hz : ‖z‖ ≤ 11 / 4) : radial z = -1 + z := by
  rw [radial_apply, FusionWitness.stretch_of_le (by norm_num) (by norm_num) (by simpa using hz)]
  push_cast
  ring

theorem radial_outer {z : ℂ} (hz : 4 ≤ ‖z‖) : radial z = -1 + 17 / 24 * z := by
  rw [radial_apply, FusionWitness.stretch_of_ge (by norm_num) (by simpa using hz)]

theorem isOrientationPreservingAt_radial (z : ℂ) : IsOrientationPreservingAt radial z := by
  set f : ℂ → ℂ := fun w => -1 + 17 / 24 * w
  have hf : Continuous f := by fun_prop
  have h : ∀ x, IsOrientationPreservingAt f x := fun x => by
    refine isOrientationPreservingAt_of_homotopy hf.continuousAt one_pos
      (fun t y => ((17 / 24 + 7 / 24 * t : ℝ) : ℂ) * (y - x)) (by fun_prop)
      (fun y _ => by simp [f]; ring) (fun y _ => by norm_num)
      fun t ht y hy => mul_ne_zero ?_ (sub_ne_zero.2 hy.2)
    exact_mod_cast (by linarith [ht.1] : (0 : ℝ) < 17 / 24 + 7 / 24 * t).ne'
  exact (h _).comp (FusionWitness.isOrientationPreservingAt_stretch 0 (r₀ := 11 / 4)
    (r₁ := 66 / 17) (s := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) z)

theorem norm_radial_add_one_of_le {z : ℂ} (hz : 4 ≤ ‖z‖) : ‖radial z + 1‖ = 17 / 24 * ‖z‖ := by
  rw [radial_outer hz]
  simp

/-- The disc of radius `4` goes onto the disc of radius `17/6`. -/
theorem lt_four_iff {z : ℂ} : ‖radial z + 1‖ < 17 / 6 ↔ ‖z‖ < 4 := by
  constructor <;> intro h <;> by_contra hc <;> rw [not_lt] at hc
  · rw [norm_radial_add_one_of_le hc] at h; linarith
  · set w : ℂ := 24 / 17 * (radial z + 1)
    have hw : 4 ≤ ‖w‖ := by simp [w]; linarith
    have e : radial w = radial z := by rw [radial_outer hw]; simp only [w]; ring
    rw [radial.injective e] at hw
    linarith

theorem image_sphere_four : radial '' sphere 0 4 = sphere (-1) (17 / 6) := by
  ext w
  simp only [mem_image, mem_sphere_iff_norm, sub_zero, sub_neg_eq_add]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [norm_radial_add_one_of_le hz.ge, hz]
    norm_num
  · intro hw
    have h : ‖24 / 17 * (w + 1)‖ = 4 := by simp [hw]; norm_num
    exact ⟨_, h, by rw [radial_outer h.ge]; ring⟩

/-- The holes are translated. -/
theorem mem_hole_iff {a z : ℂ} (ha : a ∈ fourHoles) :
    radial z ∈ closedBall (-1 + a) (1 / 2) ↔ z ∈ closedBall a (1 / 2) := by
  have hle : ∀ {w : ℂ}, w ∈ closedBall a (1 / 2) → ‖w‖ ≤ 11 / 4 := fun {w} hw => by
    have h : ‖a‖ ≤ 2 := by
      simp [fourHoles] at ha
      rcases ha with rfl | rfl | rfl <;> norm_num
    rw [mem_closedBall_iff_norm] at hw
    linarith [norm_le_norm_add_norm_sub' w a]
  constructor
  · intro h
    have hw : radial z + 1 ∈ closedBall a (1 / 2) := by
      rw [mem_closedBall_iff_norm] at h ⊢
      convert h using 2; ring
    have e : radial (radial z + 1) = radial z := by rw [radial_inner (hle hw)]; ring
    rwa [radial.injective e] at hw
  · intro h
    rw [radial_inner (hle h), mem_closedBall_iff_norm, add_sub_add_left_eq_sub]
    exact mem_closedBall_iff_norm.1 h

theorem image_hole_circle {a : ℂ} (ha : a ∈ fourHoles) :
    radial '' sphere a (1 / 2) = sphere (-1 + a) (1 / 2) := by
  have e : ∀ z ∈ sphere a (1 / 2), radial z = -1 + z := fun z hz => by
    refine radial_inner ?_
    have h : ‖a‖ ≤ 2 := by
      simp [fourHoles] at ha
      rcases ha with rfl | rfl | rfl <;> norm_num
    rw [mem_sphere_iff_norm] at hz
    linarith [norm_le_norm_add_norm_sub' z a]
  rw [image_congr e, image_add_left, preimage_add_sphere]
  simp [sub_eq_add_neg, add_comm]

/-- The bracketing `((a b) c) d`. -/
def tree : Bracketing Unit :=
  .join (.join (.join (.leaf ()) (.leaf ())) (.leaf ())) (.leaf ())

theorem pieces_tree : pieces 0 tree = [(0, 3, 1), (0, 2, 1), (0, 1, 1)] := by
  rfl

theorem size_tree : size tree = 4 :=
  rfl

/-- The standard four-holed sphere goes onto that of the first three holes. -/
theorem image_openHoledDisc :
    radial '' openHoledDisc 4 fourHoles = fourRegion 4 0 1 1 1 := by
  ext w
  obtain ⟨z, rfl⟩ := radial.surjective w
  rw [radial.injective.mem_set_image, fourRegion, openHoledDisc, mem_sdiff, mem_sdiff]
  refine and_congr ?_ (not_congr ?_)
  · simp only [mem_ball_iff_norm, sub_zero]
    rw [← lt_four_iff, show nodeCentre 4 0 (1 + 1 + 1) = -1 by norm_num [nodeCentre],
      show nodeRadius (1 + 1 + 1) = 17 / 6 by norm_num [nodeRadius], sub_neg_eq_add]
  · simp only [fourHoles, Finset.mem_insert, Finset.mem_singleton, iUnion_iUnion_eq_or_left,
      iUnion_iUnion_eq_left, mem_union, nodeRadius_one]
    rw [← mem_hole_iff (a := -2) (by simp [fourHoles]), ← mem_hole_iff (a := 0)
      (by simp [fourHoles]), ← mem_hole_iff (a := 2) (by simp [fourHoles])]
    norm_num [nodeCentre, or_assoc]

variable {Φ : ℂ → Sphere5} {M : Marking eSurface}

/-- The four-holed sphere of the first three holes is cut off by the circle around it. -/
theorem isCutComponent_fourRegion (hΦ : IsParam eSurface 4 Φ) :
    IsCutComponent (𝓡∂ 2) {Φ '' nodeCircle 4 (0, 2, 1)} (Φ '' fourRegion 4 0 1 1 1) := by
  set U := fourRegion 4 0 1 1 1
  set V := modelRegion 4 \ closedBall (nodeCentre 4 0 3) (nodeRadius 3)
  have hA : ((0, 1 + 1, 1) : ℕ × ℕ × ℕ) ∈ pieces 0 tree := by simp [pieces_tree]
  have hB : ((0, 1, 1) : ℕ × ℕ × ℕ) ∈ pieces 0 tree := by simp [pieces_tree]
  have hUm : U ⊆ modelRegion 4 := fourRegion_subset_modelRegion size_tree hA hB
  have hC : nodeCircle 4 (0, 2, 1) = sphere (nodeCentre 4 0 3) (nodeRadius 3) := rfl
  have hCm : nodeCircle 4 (0, 2, 1) ⊆ modelRegion 4 :=
    nodeCircle_subset_modelRegion size_tree (by simp [pieces_tree])
  have hsd : (modelRegion 4 : Set ℂ) ⊆ modelDisc 4 := modelRegion_subset_modelDisc
  have hregion : ((𝓡∂ 2).boundary Sphere5 ∪ ⋃₀ {Φ '' nodeCircle 4 (0, 2, 1)})ᶜ =
      Φ '' U ∪ Φ '' V := by
    rw [sUnion_singleton, ← image_union]
    ext p
    obtain ⟨z, hz, rfl⟩ : p ∈ Φ '' modelDisc 4 := hΦ.image_eq.symm ▸ mem_univ p
    rw [mem_compl_iff, mem_union, hΦ.apply_mem_boundary_iff (by norm_num) hz,
      hΦ.injOn.mem_image_iff (hCm.trans hsd) hz,
      hΦ.injOn.mem_image_iff (union_subset (hUm.trans hsd) (sdiff_subset.trans hsd)) hz, hC]
    constructor
    · intro h
      rw [not_or, not_not] at h
      rcases lt_trichotomy (dist z (nodeCentre 4 0 3)) (nodeRadius 3) with h' | h' | h'
      · refine Or.inl ⟨h', ?_⟩
        rintro ((e | e) | e) <;>
          exact h.1.2 (mem_iUnion₂.2 ⟨_, mem_holeCentres.2 ⟨_, by norm_num,
            holeCentre_eq_nodeCentre _ _⟩, nodeRadius_one ▸ e⟩)
      · exact absurd h' h.2
      · exact Or.inr ⟨h.1, fun e => not_le.2 h' e⟩
    · rintro (h | h) (e | e)
      · exact e (hUm h)
      · exact (mem_ball.1 h.1).ne e
      · exact e h.1
      · exact h.2 (sphere_subset_closedBall e)
  have hUo : IsOpen U :=
    isOpen_ball.sdiff ((isClosed_closedBall.union isClosed_closedBall).union isClosed_closedBall)
  have hVo : IsOpen V :=
    (isOpen_ball.sdiff ((holeCentres 4).finite_toSet.isClosed_biUnion
      fun _ _ => isClosed_closedBall)).sdiff isClosed_closedBall
  have hUc : IsPreconnected (Φ '' U) :=
    ((show U = radial '' _ from image_openHoledDisc.symm) ▸
      isPreconnected_openHoledDisc_four.image _ radial.continuous.continuousOn).image Φ
        (hΦ.continuousOn.mono (hUm.trans hsd))
  have hp : (nodePoint 4 (0, 1, 1)) ∈ U := by
    rw [show U = _ from fourRegion_eq le_rfl le_rfl le_rfl]
    exact Or.inr (nodePoint_mem_nodeCircle (by norm_num))
  refine ⟨_, hregion.symm.subset (Or.inl (mem_image_of_mem Φ hp)), ?_⟩
  rw [hregion]
  refine subset_antisymm (hUc.subset_connectedComponentIn (mem_image_of_mem Φ hp)
    subset_union_left) ?_
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
    (hΦ.isOpen_image hUo (hUm.trans hsd)) (hΦ.isOpen_image hVo (sdiff_subset.trans hsd)) ?_
    (connectedComponentIn_subset _ _)
    ⟨_, mem_connectedComponentIn (Or.inl (mem_image_of_mem Φ hp)), mem_image_of_mem Φ hp⟩
  refine disjoint_left.2 ?_
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
  exact hw.2 (ball_subset_closedBall
    (hΦ.injOn (hsd hw.1) (hsd (hUm hz)) e ▸ hz.1))

/-- The circle around the first three holes is not in their open four-holed sphere. -/
theorem not_subset (hΦ : IsParam eSurface 4 Φ) :
    ¬ Φ '' nodeCircle 4 (0, 2, 1) ⊆ Φ '' fourRegion 4 0 1 1 1 := fun h => by
  have hp : nodePoint 4 (0, 2, 1) ∈ nodeCircle 4 (0, 2, 1) :=
    nodePoint_mem_nodeCircle (by norm_num)
  obtain ⟨w, hw, e⟩ := h (mem_image_of_mem Φ hp)
  have hwm := fourRegion_subset_modelRegion size_tree (s := 0) (p := 1) (q := 1) (r := 1)
    (by simp [pieces_tree]) (by simp [pieces_tree]) hw
  have hpm := nodeCircle_subset_modelRegion size_tree (x := (0, 2, 1)) (by simp [pieces_tree]) hp
  obtain rfl := hΦ.injOn (modelRegion_subset_modelDisc hwm) (modelRegion_subset_modelDisc hpm) e
  exact (mem_ball.1 hw.1).ne hp

/-- In the marking of the bracketing the standard four-holed sphere models the first three
holes. -/
theorem isInnerModel (hΦ : IsParam eSurface 4 Φ) (hM : IsTreeMarking eSurface Φ tree M) :
    IsInnerModel FusionWitness.eSurface M (Φ '' fourRegion 4 0 1 1 1)
      fun p : FusionWitness.Sphere4 => Φ (radial p) := by
  set U := fourRegion 4 0 1 1 1
  set π : FusionWitness.Sphere4 → Sphere5 := fun p => Φ (radial p) with hπ
  have hA : ((0, 1 + 1, 1) : ℕ × ℕ × ℕ) ∈ pieces 0 tree := by simp [pieces_tree]
  have hB : ((0, 1, 1) : ℕ × ℕ × ℕ) ∈ pieces 0 tree := by simp [pieces_tree]
  have hUm : U ⊆ modelRegion 4 := fourRegion_subset_modelRegion size_tree hA hB
  have hCB : nodeCircle 4 (0, 1, 1) ⊆ U := by
    rw [show U = _ from fourRegion_eq le_rfl le_rfl le_rfl]
    exact subset_union_right
  have hCA : nodeCircle 4 (0, 2, 1) ⊆ modelRegion 4 :=
    nodeCircle_subset_modelRegion size_tree (by simp [pieces_tree])
  have hout : outer M (Φ '' U) = {Φ '' nodeCircle 4 (0, 2, 1)} := by
    have hcur : M.curves = {Φ '' nodeCircle 4 (0, 2, 1), Φ '' nodeCircle 4 (0, 1, 1)} := by
      rw [hM.curves_eq]
      ext C
      simp [treeCircles, pieces_tree, size_tree, eq_comm]
    have hne := not_subset hΦ
    ext C
    simp only [outer, hcur, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun ⟨h, h'⟩ => h.resolve_right fun e => h' (e ▸ image_mono hCB),
      fun h => ⟨Or.inl h, h ▸ hne⟩⟩
  have hopen : openHoledDisc 4 fourHoles ⊆ FusionWitness.sphere4.carrier :=
    FusionWitness.inner_eq ▸ FusionWitness.sphere4.inner_subset_carrier
  have hint : ((𝓡∂ 2).boundary FusionWitness.Sphere4)ᶜ =
      Subtype.val ⁻¹' openHoledDisc 4 fourHoles := by
    rw [FusionWitness.boundary_eq, FusionWitness.inner_eq]
    ext p
    simp
  have himg : π '' ((𝓡∂ 2).boundary FusionWitness.Sphere4)ᶜ = Φ '' U := by
    rw [hint, hπ, ← image_image Φ, ← image_image radial Subtype.val, Subtype.image_preimage_coe,
      inter_eq_right.2 hopen, image_openHoledDisc]
  have hcirc : ∀ d : Set FusionWitness.Sphere4, IsBoundaryCircle (𝓡∂ 2) d →
      ∃ k, d = Subtype.val ⁻¹' sphere (FusionWitness.sphere4.centre k)
        (FusionWitness.sphere4.radius k) := by
    rintro d ⟨p, hp, rfl⟩
    obtain ⟨k, hk⟩ := FusionWitness.sphere4.mem_boundary.1 hp
    exact ⟨k, FusionWitness.sphere4.connectedComponentIn_boundary hk⟩
  -- the four circles of the piece
  have hhole : ∀ {a : ℂ}, a ∈ fourHoles → -1 + a ∈ holeCentres 4 := fun {a} ha => by
    simp [fourHoles] at ha
    refine mem_holeCentres.2 ?_
    rcases ha with rfl | rfl | rfl
    · exact ⟨0, by norm_num [holeCentre]⟩
    · exact ⟨1, by norm_num [holeCentre]⟩
    · exact ⟨2, by norm_num [holeCentre]⟩
  have hC : ∀ C ∈ circles 4 fourHoles,
      radial '' C = nodeCircle 4 (0, 2, 1) ∨ radial '' C ∈ modelCircles 4 := by
    rintro C (rfl | ⟨a, ha, rfl⟩)
    · left
      rw [image_sphere_four]
      norm_num [nodeCircle, nodeCentre, nodeRadius]
    · right
      rw [image_hole_circle ha]
      exact Or.inr ⟨_, hhole ha, rfl⟩
  have hmaps : ∀ C ∈ circles 4 fourHoles, radial '' C ⊆ modelDisc 4 := fun C h => by
    rcases hC C h with e | e
    · exact e ▸ hCA.trans modelRegion_subset_modelDisc
    · exact (modelDisc_eq 4 (by norm_num)).1 ▸ (subset_sUnion_of_mem e).trans subset_union_right
  have hcarrier : ∀ p : FusionWitness.Sphere4, radial p ∈ modelDisc 4 := fun p => by
    by_cases hp : (p : ℂ) ∈ openHoledDisc 4 fourHoles
    · exact modelRegion_subset_modelDisc (hUm (image_openHoledDisc.subset (mem_image_of_mem radial hp)))
    · obtain ⟨k, hk⟩ := FusionWitness.sphere4.mem_boundary.1 (show p ∈ _ from not_not.1
        fun h => hp (hint.subset h))
      exact hmaps _ (FusionWitness.circles_eq.symm.subset (mem_range_self k))
        (mem_image_of_mem radial hk)
  refine ⟨⟨hΦ.continuousOn.comp_continuous (radial.continuous.comp continuous_subtype_val)
      hcarrier, ?_, ?_, ?_, (finite_range _).subset fun d hd => (hcirc d hd).imp fun _ h => h.symm,
      ?_, ?_, ?_, ?_⟩, himg⟩
  · exact fun p _ q _ h =>
      Subtype.ext (radial.injective (hΦ.injOn (hcarrier p) (hcarrier q) h))
  · rw [himg, hout]
    exact isCutComponent_fourRegion hΦ
  · intro y hy
    have hy' : (y : ℂ) ∈ openHoledDisc 4 fourHoles := hint.subset hy
    have ho : IsOpen (openHoledDisc 4 fourHoles) :=
      FusionWitness.inner_eq ▸ FusionWitness.sphere4.isOpen_inner
    exact ⟨FusionWitness.lift, y, _, ho, hy', FusionWitness.continuousOn_lift.mono hopen,
      FusionWitness.injOn_lift.mono hopen, FusionWitness.lift_val y,
      FusionWitness.preservesOrientationAt_lift (FusionWitness.inner_eq.symm.subset hy'),
      ((hΦ.preserves _ (hUm (image_openHoledDisc.subset (mem_image_of_mem radial hy')))).comp_right
        (isOrientationPreservingAt_radial _)).congr (Filter.eventuallyEq_of_mem
          (ho.mem_nhds hy') fun z hz => congrArg (fun w => Φ (radial w))
            (FusionWitness.val_lift (hopen hz))).symm⟩
  · intro d hd
    obtain ⟨k, rfl⟩ := hcirc d hd
    obtain ⟨γ, hγ, hr⟩ := isSimpleClosedCurve_sphere _ (FusionWitness.sphere4.radius_pos k)
    have hm : ∀ u, γ u ∈ FusionWitness.sphere4.carrier := fun u =>
      FusionWitness.sphere4.sphere_subset_carrier k (hr.subset (mem_range_self u))
    refine ⟨codRestrict γ _ hm, hγ.codRestrict _ hm, ?_⟩
    ext p
    simp [← hr]
  · exact fun d _ p _ q _ h =>
      Subtype.ext (radial.injective (hΦ.injOn (hcarrier p) (hcarrier q) h))
  · intro d hd
    obtain ⟨k, rfl⟩ := hcirc d hd
    rw [hout, hπ, ← image_image Φ fun p : FusionWitness.Sphere4 => radial (p : ℂ),
      ← image_image radial Subtype.val, Subtype.image_preimage_coe,
      inter_eq_right.2 (FusionWitness.sphere4.sphere_subset_carrier k)]
    rcases hC _ (FusionWitness.circles_eq.symm.subset (mem_range_self k)) with e | e
    · exact Or.inl (congrArg (Φ '' ·) e)
    · exact Or.inr (hΦ.isBoundaryCircle (by norm_num) e)
  · intro p hp
    obtain e | ⟨a, ha, e⟩ := hp
    · refine Or.inl (hM.points_eq ▸ mem_image_of_mem Φ ⟨(0, 2, 1), by simp [pieces_tree], ?_⟩)
      rw [e, radial_outer (by simp)]
      norm_num [nodePoint, size_tree, nodeCentre, nodeRadius]
      ring
    · refine Or.inr (hΦ.mapsTo_vertices (Or.inr ⟨_, hhole ha, ?_⟩))
      rw [← e, radial_inner]
      · ring
      · simp [fourHoles] at ha
        rcases ha with rfl | rfl | rfl <;>
          refine (norm_sub_le _ _).trans ?_ <;> norm_num

/-- A fusion from a marking with two curves, keeping a seam off the exchanged curves. -/
theorem exists_isFusionMove_keeps_seam :
    ∃ M M' : Marking eSurface, M.IsFusionMove M' ∧ 1 < M.curves.ncard ∧
      ∃ A ∈ M.seams, A ∈ M'.seams ∧
        ∀ C, (C ∈ M.curves ∧ C ∉ M'.curves ∨ C ∈ M'.curves ∧ C ∉ M.curves) → Disjoint A C := by
  obtain ⟨Φ, hΦ⟩ := exists_isParam
  obtain ⟨M, hM, -⟩ := exists_isTreeMarking hΦ size_tree (by norm_num)
  have hπ := isInnerModel hΦ hM
  set U := fourRegion 4 0 1 1 1
  refine ⟨hπ.push FusionWitness.fusionMarking, hπ.push FusionWitness.mirrorMarking,
    hπ.isFusionMove_push FusionWitness.isFusionMove, ?_, ?_⟩
  · refine (one_lt_ncard (hπ.push _).finite_curves).2 ⟨Φ '' nodeCircle 4 (0, 2, 1), Or.inl ?_,
      _, Or.inr (mem_image_of_mem _ rfl), fun e => ?_⟩
    · exact ⟨hM.curves_eq ▸ mem_image_of_mem _ ⟨(0, 2, 1), by simp [pieces_tree], by
        rw [size_tree]⟩, not_subset hΦ⟩
    · exact not_subset hΦ (e ▸ image_subset_iff.2 fun y hy =>
        hπ.mapsTo_interior (IsInnerModel.curve_subset FusionWitness.fusionMarking rfl hy))
  · have hx : ((0, 3, 1) : ℕ × ℕ × ℕ) ∈ pieces 0 tree := by simp [pieces_tree]
    set A := nodeMap 4 0 3 1 '' segment ℝ leftPoint rightPoint
    have hAs : A ∈ nodeSeams 4 (0, 3, 1) := mem_image_of_mem _ (mem_insert _ _)
    have hmem : Φ '' A ∈ M.seams := by
      rw [hM.seams_eq, treeSeams, size_tree]
      exact mem_image_of_mem _ (mem_iUnion₂.2 ⟨_, hx, hAs⟩)
    have hAd : A ⊆ modelDisc 4 :=
      (nodeSeam_subset (x := (0, 3, 1)) (by norm_num) (by norm_num) hAs).trans
        (nodeClosure_subset_modelDisc size_tree hx)
    have hAU : Disjoint (Φ '' A) (Φ '' U) := by
      refine disjoint_left.2 ?_
      rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
      have hd := disjoint_nodeClosure_fourRegion (k := 4) (s := 0) (p := 1) (q := 1) (r := 1)
        (by simp [pieces_tree]) (by simp [pieces_tree]) hx (by simp) (by simp)
      refine disjoint_left.1 hd (nodeSeam_subset (x := (0, 3, 1)) (by norm_num) (by norm_num)
        hAs hz) ?_
      rwa [← hΦ.injOn (modelRegion_subset_modelDisc
        (fourRegion_subset_modelRegion size_tree (by simp [pieces_tree])
          (by simp [pieces_tree]) hw)) (hAd hz) e]
    have hnot : Φ '' A ∉ seamsIn M.seams (Φ '' U) := fun ⟨_, q, hq, hq'⟩ =>
      disjoint_left.1 hAU hq hq'
    refine ⟨Φ '' A, Or.inl ⟨hmem, hnot⟩, Or.inl ⟨hmem, hnot⟩, fun C hC => hAU.mono_right ?_⟩
    rcases hC with ⟨h | ⟨c, hc, rfl⟩, h'⟩ | ⟨h | ⟨c, hc, rfl⟩, h'⟩
    · exact absurd (Or.inl h) h'
    · exact image_subset_iff.2 fun y hy => hπ.mapsTo_interior (IsInnerModel.curve_subset _ hc hy)
    · exact absurd (Or.inl h) h'
    · exact image_subset_iff.2 fun y hy => hπ.mapsTo_interior (IsInnerModel.curve_subset _ hc hy)

end Surface.FusionKeepWitness
