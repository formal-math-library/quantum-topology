import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.RegionTopology

/-!
# A graph move is carried out by a homeomorphism

In a graph region a shear along the vertical lines, linear below and above the graph of a section,
moves this graph to that of another section with the same ends. Extended by the identity it is a
homeomorphism of the surface fixing the marked points.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

/-- The shear of the interval from `l` to `r` that moves `m` to `m'`, linear on either side. -/
def verticalShear (l m m' r v : ℝ) : ℝ :=
  v + (m' - m) * min ((v - l) / (m - l)) ((r - v) / (r - m))

section Shear

variable {l m m' r v : ℝ}

lemma verticalShear_of_le (hl : l < m) (hr : m < r) (h : v ≤ m) :
    verticalShear l m m' r v = v + (m' - m) * ((v - l) / (m - l)) := by
  have h1 : (v - l) / (m - l) ≤ 1 := (div_le_one (sub_pos.2 hl)).2 (by linarith)
  have h2 : 1 ≤ (r - v) / (r - m) := (one_le_div (sub_pos.2 hr)).2 (by linarith)
  rw [verticalShear, min_eq_left (h1.trans h2)]

lemma verticalShear_of_ge (hl : l < m) (hr : m < r) (h : m ≤ v) :
    verticalShear l m m' r v = v + (m' - m) * ((r - v) / (r - m)) := by
  have h1 : 1 ≤ (v - l) / (m - l) := (one_le_div (sub_pos.2 hl)).2 (by linarith)
  have h2 : (r - v) / (r - m) ≤ 1 := (div_le_one (sub_pos.2 hr)).2 (by linarith)
  rw [verticalShear, min_eq_right (h2.trans h1)]

lemma verticalShear_mid (hl : l < m) (hr : m < r) : verticalShear l m m' r m = m' := by
  rw [verticalShear_of_le hl hr le_rfl, div_self (sub_pos.2 hl).ne']
  ring

lemma verticalShear_left (hl : l < m) (hr : m < r) : verticalShear l m m' r l = l := by
  rw [verticalShear_of_le hl hr hl.le]
  simp

lemma verticalShear_right (hl : l < m) (hr : m < r) : verticalShear l m m' r r = r := by
  rw [verticalShear_of_ge hl hr hr.le]
  simp

lemma verticalShear_self : verticalShear l m m r v = v := by simp [verticalShear]

lemma verticalShear_mem_Ioo (hl : l < m) (hr : m < r) (hl' : l < m') (hr' : m' < r)
    (hv : v ∈ Ioo l r) : verticalShear l m m' r v ∈ Ioo l r := by
  rcases le_total v m with h | h
  · have hd := sub_pos.2 hl
    have e : v + (m' - m) * ((v - l) / (m - l)) = l + (v - l) / (m - l) * (m' - l) := by
      field_simp
      ring
    have h0 : 0 < (v - l) / (m - l) := div_pos (sub_pos.2 hv.1) hd
    have h1 : (v - l) / (m - l) ≤ 1 := (div_le_one hd).2 (by linarith)
    rw [verticalShear_of_le hl hr h, e]
    constructor <;> nlinarith
  · have hd := sub_pos.2 hr
    have e : v + (m' - m) * ((r - v) / (r - m)) = r - (r - v) / (r - m) * (r - m') := by
      field_simp
      ring
    have h0 : 0 < (r - v) / (r - m) := div_pos (sub_pos.2 hv.2) hd
    have h1 : (r - v) / (r - m) ≤ 1 := (div_le_one hd).2 (by linarith)
    rw [verticalShear_of_ge hl hr h, e]
    constructor <;> nlinarith

lemma verticalShear_verticalShear (hl : l < m) (hr : m < r) (hl' : l < m') (hr' : m' < r) :
    verticalShear l m' m r (verticalShear l m m' r v) = v := by
  rcases le_total v m with h | h
  · have hd := sub_pos.2 hl
    have hd' := sub_pos.2 hl'
    rw [verticalShear_of_le hl hr h]
    have e : v + (m' - m) * ((v - l) / (m - l)) - m' = (v - m) * ((m' - l) / (m - l)) := by
      field_simp
      ring
    rw [verticalShear_of_le hl' hr' (by
      have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (div_pos hd' hd).le
      linarith)]
    field_simp
    ring
  · have hd := sub_pos.2 hr
    have hd' := sub_pos.2 hr'
    rw [verticalShear_of_ge hl hr h]
    have e : v + (m' - m) * ((r - v) / (r - m)) - m' = (v - m) * ((r - m') / (r - m)) := by
      field_simp
      ring
    rw [verticalShear_of_ge hl' hr' (by
      have := mul_nonneg (sub_nonneg.2 h) (div_pos hd' hd).le
      linarith)]
    field_simp
    ring

lemma abs_verticalShear_sub_le (hl : l ≤ m) (hr : m ≤ r) (hv : v ∈ Icc l r) :
    |verticalShear l m m' r v - v| ≤ |m' - m| := by
  rw [verticalShear, add_sub_cancel_left, abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩)
  · have h1 : 0 ≤ (v - l) / (m - l) := div_nonneg (by linarith [hv.1]) (by linarith)
    have h2 : 0 ≤ (r - v) / (r - m) := div_nonneg (by linarith [hv.2]) (by linarith)
    linarith [le_min h1 h2]
  · rcases le_total v m with h | h
    · exact (min_le_left _ _).trans (div_le_one_of_le₀ (by linarith) (by linarith))
    · exact (min_le_right _ _).trans (div_le_one_of_le₀ (by linarith) (by linarith))

end Shear

variable {S : MarkedSurface}

lemma continuous_planePoint : Continuous fun p : ℝ × ℝ => planePoint p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp ?_
  fun_prop

namespace GraphRegion

variable (R : GraphRegion S)

lemma notMem_marked_of_mem_carrier {x : S.carrier} (hx : x ∈ R.carrier) : x ∉ S.marked := by
  obtain ⟨z, hz, rfl⟩ := hx
  rw [← planePoint_eta z]
  exact (R.interior _ (Ioo_subset_Icc_self hz.1) _ (Ioo_subset_Icc_self hz.2)
    fun h => absurd h hz.1.1.ne').2

/-- The shear of the band that moves the graph of `g` to that of `g'`. -/
def bandShear (g g' : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planePoint (z 0) (verticalShear (R.lo (z 0)) (g (z 0)) (g' (z 0)) (R.hi (z 0)) (z 1))

variable {R} {g g' : ℝ → ℝ}

lemma bandShear_mem_bandRegion (hg : R.IsSection g) (hg' : R.IsSection g')
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ bandRegion R.a R.b R.lo R.hi) :
    R.bandShear g g' z ∈ bandRegion R.a R.b R.lo R.hi := by
  have h := hg.2.1 _ (Ioo_subset_Ioc_self hz.1)
  have h' := hg'.2.1 _ (Ioo_subset_Ioc_self hz.1)
  exact ⟨hz.1, verticalShear_mem_Ioo h.1 h.2 h'.1 h'.2 hz.2⟩

lemma bandShear_bandShear (hg : R.IsSection g) (hg' : R.IsSection g')
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ bandRegion R.a R.b R.lo R.hi) :
    R.bandShear g' g (R.bandShear g g' z) = z := by
  have h := hg.2.1 _ (Ioo_subset_Ioc_self hz.1)
  have h' := hg'.2.1 _ (Ioo_subset_Ioc_self hz.1)
  show planePoint (z 0) (verticalShear (R.lo (z 0)) (g' (z 0)) (g (z 0)) (R.hi (z 0))
    (verticalShear (R.lo (z 0)) (g (z 0)) (g' (z 0)) (R.hi (z 0)) (z 1))) = z
  rw [verticalShear_verticalShear h.1 h.2 h'.1 h'.2, planePoint_eta]

lemma eq_of_mem_left (hg : R.IsSection g) (hg' : R.IsSection g')
    (hga : R.lo R.a < R.hi R.a → g R.a = g' R.a) : g R.a = g' R.a := by
  rcases R.left_end with h | h
  · exact hga h
  · rw [(hg.2.2.2 h.1).1, (hg'.2.2.2 h.1).1]

/-- Outside the open band the shear does nothing. -/
lemma bandShear_of_notMem (hg : R.IsSection g) (hg' : R.IsSection g') (hgb : g R.b = g' R.b)
    (hga : R.lo R.a < R.hi R.a → g R.a = g' R.a) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ R.closedBand) (hn : z ∉ bandRegion R.a R.b R.lo R.hi) :
    R.bandShear g g' z = z := by
  suffices h : verticalShear (R.lo (z 0)) (g (z 0)) (g' (z 0)) (R.hi (z 0)) (z 1) = z 1 by
    rw [bandShear, h, planePoint_eta]
  rcases hz.1.1.eq_or_lt with h | ha
  · rw [← h, eq_of_mem_left hg hg' hga, verticalShear_self]
  rcases hz.1.2.eq_or_lt with h | hb
  · rw [h, hgb, verticalShear_self]
  have hm := hg.2.1 _ ⟨ha, hb.le⟩
  rcases hz.2.1.eq_or_lt with h | h1
  · rw [← h, verticalShear_left hm.1 hm.2]
  rcases hz.2.2.eq_or_lt with h | h2
  · rw [h, verticalShear_right hm.1 hm.2]
  exact absurd ⟨⟨ha, hb⟩, h1, h2⟩ hn

lemma bandShear_mem_closedBand (hg : R.IsSection g) (hg' : R.IsSection g')
    (hgb : g R.b = g' R.b) (hga : R.lo R.a < R.hi R.a → g R.a = g' R.a)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ R.closedBand) :
    R.bandShear g g' z ∈ R.closedBand := by
  by_cases h : z ∈ bandRegion R.a R.b R.lo R.hi
  · exact R.bandRegion_subset_closedBand (bandShear_mem_bandRegion hg hg' h)
  · rwa [bandShear_of_notMem hg hg' hgb hga hz h]

/-- A section lies between the bounds, the left end included. -/
lemma IsSection.mem_Icc (hg : R.IsSection g) {u : ℝ} (hu : u ∈ Icc R.a R.b) :
    g u ∈ Icc (R.lo u) (R.hi u) := by
  rcases hu.1.eq_or_lt with rfl | h
  · rcases R.left_end with h | h
    · exact Ioo_subset_Icc_self (hg.2.2.1 h)
    · rw [(hg.2.2.2 h.1).1]
      exact ⟨le_rfl, h.1.le⟩
  · exact Ioo_subset_Icc_self (hg.2.1 u ⟨h, hu.2⟩)

lemma continuousOn_bandShear (hg : R.IsSection g) (hg' : R.IsSection g')
    (hga : R.lo R.a < R.hi R.a → g R.a = g' R.a) :
    ContinuousOn (R.bandShear g g') R.closedBand := by
  intro z hz
  have c0 : ContinuousWithinAt (fun w : EuclideanSpace ℝ (Fin 2) => w 0) R.closedBand z :=
    (show Continuous fun w : EuclideanSpace ℝ (Fin 2) => w 0 by fun_prop).continuousWithinAt
  have c1 : ContinuousWithinAt (fun w : EuclideanSpace ℝ (Fin 2) => w 1) R.closedBand z :=
    (show Continuous fun w : EuclideanSpace ℝ (Fin 2) => w 1 by fun_prop).continuousWithinAt
  have comp : ∀ {φ : ℝ → ℝ}, ContinuousOn φ (Icc R.a R.b) →
      ContinuousWithinAt (fun w : EuclideanSpace ℝ (Fin 2) => φ (w 0)) R.closedBand z :=
    fun hφ => ContinuousWithinAt.comp (f := fun w : EuclideanSpace ℝ (Fin 2) => w 0)
      (hφ _ hz.1) c0 fun _ h => h.1
  have cl := comp R.contDiffOn_lo.continuousOn
  have ch := comp R.contDiffOn_hi.continuousOn
  have cg := comp hg.1.continuousOn
  have cg' := comp hg'.1.continuousOn
  suffices h : ContinuousWithinAt (fun w : EuclideanSpace ℝ (Fin 2) =>
      verticalShear (R.lo (w 0)) (g (w 0)) (g' (w 0)) (R.hi (w 0)) (w 1)) R.closedBand z from
    continuous_planePoint.continuousAt.comp_continuousWithinAt (c0.prodMk h)
  by_cases hdeg : R.lo (z 0) < g (z 0) ∧ g (z 0) < R.hi (z 0)
  · exact c1.add ((cg'.sub cg).mul (((c1.sub cl).div (cg.sub cl) (sub_pos.2 hdeg.1).ne').min
      ((ch.sub c1).div (ch.sub cg) (sub_pos.2 hdeg.2).ne')))
  · -- at a wedge the shear tends to the identity
    have hza : z 0 = R.a := by
      by_contra h
      exact hdeg (hg.2.1 _ ⟨lt_of_le_of_ne hz.1.1 (Ne.symm h), hz.1.2⟩)
    have he : g' (z 0) - g (z 0) = 0 := by rw [hza, eq_of_mem_left hg hg' hga, sub_self]
    have hd : ContinuousWithinAt (fun w : EuclideanSpace ℝ (Fin 2) =>
        verticalShear (R.lo (w 0)) (g (w 0)) (g' (w 0)) (R.hi (w 0)) (w 1) - w 1)
        R.closedBand z := by
      have h0 : verticalShear (R.lo (z 0)) (g (z 0)) (g' (z 0)) (R.hi (z 0)) (z 1) - z 1 = 0 := by
        simp [verticalShear, he]
      rw [ContinuousWithinAt, h0]
      refine squeeze_zero_norm' (a := fun w => |g' (w 0) - g (w 0)|) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with w hw
        have hm := hg.mem_Icc hw.1
        exact abs_verticalShear_sub_le hm.1 hm.2 hw.2
      · have hl : ContinuousWithinAt (fun w : EuclideanSpace ℝ (Fin 2) =>
            |g' (w 0) - g (w 0)|) R.closedBand z := (cg'.sub cg).abs
        rw [ContinuousWithinAt, show |g' (z 0) - g (z 0)| = 0 by rw [he, abs_zero]] at hl
        exact hl
    exact (hd.add c1).congr (fun w _ => (sub_add_cancel _ _).symm) (sub_add_cancel _ _).symm

open Classical in
/-- The shear of the band, carried to the surface and extended by the identity. -/
def surfaceShear (R : GraphRegion S) (g g' : ℝ → ℝ) (x : S.carrier) : S.carrier :=
  if x ∈ R.carrier then R.coords.invFun (R.bandShear g g' (R.coords x)) else x

lemma surfaceShear_of_notMem {x : S.carrier} (hx : x ∉ R.carrier) :
    R.surfaceShear g g' x = x :=
  if_neg hx

lemma surfaceShear_invFun {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ bandRegion R.a R.b R.lo R.hi) :
    R.surfaceShear g g' (R.coords.invFun z) = R.coords.invFun (R.bandShear g g' z) := by
  rw [surfaceShear, if_pos ⟨z, hz, rfl⟩]
  exact congrArg (fun w => R.coords.invFun (R.bandShear g g' w))
    (R.coords.right_inv (R.closedBand_subset_target (R.bandRegion_subset_closedBand hz)))

lemma surfaceShear_surfaceShear (hg : R.IsSection g) (hg' : R.IsSection g') (x : S.carrier) :
    R.surfaceShear g' g (R.surfaceShear g g' x) = x := by
  by_cases hx : x ∈ R.carrier
  · obtain ⟨z, hz, rfl⟩ := hx
    rw [surfaceShear_invFun hz, surfaceShear_invFun (bandShear_mem_bandRegion hg hg' hz),
      bandShear_bandShear hg hg' hz]
  · rw [surfaceShear_of_notMem hx, surfaceShear_of_notMem hx]

lemma continuous_surfaceShear (hg : R.IsSection g) (hg' : R.IsSection g') (hgb : g R.b = g' R.b)
    (hga : R.lo R.a < R.hi R.a → g R.a = g' R.a) : Continuous (R.surfaceShear g g') := by
  set K := R.closedCarrier
  have hinv : ContinuousOn R.coords.invFun R.closedBand :=
    R.coords.contMDiffOn_invFun.continuousOn.mono R.closedBand_subset_target
  have hK : IsClosed K := R.isCompact_closedCarrier.isClosed
  have hmem : ∀ x ∈ K, x ∈ R.coords.source ∧ R.coords x ∈ R.closedBand := fun x hx =>
    ⟨R.closedCarrier_subset_source hx,
      (R.mem_closedCarrier_iff (R.closedCarrier_subset_source hx)).1 hx⟩
  have hcont : ContinuousOn (fun x => R.coords.invFun (R.bandShear g g' (R.coords x))) K :=
    hinv.comp ((continuousOn_bandShear hg hg' hga).comp
      (R.coords.contMDiffOn_toFun.continuousOn.mono fun x hx => (hmem x hx).1)
      fun x hx => (hmem x hx).2) fun x hx => bandShear_mem_closedBand hg hg' hgb hga (hmem x hx).2
  have hcover : K ∪ R.carrierᶜ = univ := eq_univ_of_forall fun x =>
    (em (x ∈ R.carrier)).imp (fun h => image_mono R.bandRegion_subset_closedBand h) id
  rw [← continuousOn_univ, ← hcover]
  refine ContinuousOn.union_of_isClosed (hcont.congr fun x hx => ?_)
    (continuousOn_id.congr fun x hx => surfaceShear_of_notMem hx) hK
    R.isOpen_carrier.isClosed_compl
  by_cases h : x ∈ R.carrier
  · exact if_pos h
  · have hb := bandShear_of_notMem hg hg' hgb hga (hmem x hx).2
      fun hb => h (by rw [R.carrier_eq]; exact ⟨(hmem x hx).1, hb⟩)
    rw [surfaceShear_of_notMem h]
    show x = R.coords.invFun (R.bandShear g g' (R.coords x))
    rw [hb]
    exact (R.coords.left_inv (hmem x hx).1).symm

lemma surfaceShear_image_graph (hg : R.IsSection g) :
    R.surfaceShear g g' '' R.graph g = R.graph g' := by
  rw [graph, graph, image_image]
  refine image_congr fun u hu => ?_
  have hm := hg.2.1 u (Ioo_subset_Ioc_self hu)
  rw [surfaceShear_invFun ⟨hu, hm⟩]
  exact congrArg (fun v => R.coords.invFun (planePoint u v)) (verticalShear_mid hm.1 hm.2)

end GraphRegion

/-- A graph move is carried out by a homeomorphism of the surface that fixes the marked points. -/
theorem CurveDiagram.IsGraphMove.exists_homeomorph {A B B' : CurveDiagram S}
    (h : A.IsGraphMove B B') :
    ∃ f : S.carrier ≃ₜ S.carrier, (∀ x ∈ S.marked, f x = x) ∧ f '' B.image = B'.image := by
  obtain ⟨R, g, g', hg, hg', hb, ha, hB, hB', hout, -⟩ := h
  have hgb : g R.b = g' R.b := hb.self_of_nhdsWithin ⟨R.lt.le, le_rfl⟩
  have hga : R.lo R.a < R.hi R.a → g R.a = g' R.a := fun h =>
    (ha h).self_of_nhdsWithin ⟨le_rfl, R.lt.le⟩
  let f : S.carrier ≃ₜ S.carrier :=
    { toFun := R.surfaceShear g g'
      invFun := R.surfaceShear g' g
      left_inv := GraphRegion.surfaceShear_surfaceShear hg hg'
      right_inv := GraphRegion.surfaceShear_surfaceShear hg' hg
      continuous_toFun := GraphRegion.continuous_surfaceShear hg hg' hgb hga
      continuous_invFun := GraphRegion.continuous_surfaceShear hg' hg hgb.symm
        fun h => (hga h).symm }
  refine ⟨f, fun x hx => GraphRegion.surfaceShear_of_notMem
    fun h => R.notMem_marked_of_mem_carrier h hx, ?_⟩
  show R.surfaceShear g g' '' B.image = B'.image
  rw [← inter_union_sdiff B.image R.carrier, image_union, hB,
    GraphRegion.surfaceShear_image_graph hg, ← hB',
    image_congr (fun x hx => GraphRegion.surfaceShear_of_notMem hx.2), image_id', ← hout,
    inter_union_sdiff]

end Canon.MarkedSurface

end
