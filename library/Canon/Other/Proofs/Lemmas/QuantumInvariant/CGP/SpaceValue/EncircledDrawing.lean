import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.CylinderMoves
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.TwistedBundle
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Encircling.Drawing
import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.Picture

/-!
# The circle round a bundle in the chart of the cube

A tilt of the flat circle round a unit framed bundle, framed radially, makes the graph in the chart
of the cube a drawing of the circle round the bundle, with nothing changed outside.

## Main results

* `Canon.SpaceRibbonGraph.exists_encircled_drawing`
* `Canon.SpaceRibbonGraph.exists_encircled_drawing_of_framingNumber`
-/

noncomputable section

open CategoryTheory Set Function Real
open scoped Manifold ContDiff

namespace Canon

open Skein Skein.Encircled
open Skein.RibbonExamples (Space framedPoint velocityWithin_eq)

variable {r : ℕ} [r.AtLeastTwo]

namespace SpaceRibbonGraph

/-- A deformation of the framings of loops off a graph is an isotopy of the graph with the loops. -/
theorem withLoops_isIsotopic_of_framings (G : SpaceRibbonGraph r) (L : SpatialFramedLink)
    (w : Fin L.numComponents → ℝ → Space) (hw : ∀ i, IsFraming (L.curve i) (w i))
    (H : ∀ i, AreFramingsHomotopic (L.curve i) (L.framing i) (w i))
    (c : Fin L.numComponents → UnrolledWeightModule r)
    (hd : Disjoint L.toFramedLink.image G.1.image)
    (hd' : Disjoint (⟨L.toLink, w, hw⟩ : SpatialFramedLink).toFramedLink.image G.1.image) :
    (G.withLoops L.toFramedLink c hd).IsIsotopic
      (G.withLoops (⟨L.toLink, w, hw⟩ : SpatialFramedLink).toFramedLink c hd') := by
  choose F hF hFr h0 h1 using H
  let β : Fin L.numComponents → ℝ × ℝ → TangentBundle (𝓡 3) Space :=
    fun i p => framedPoint (L.curve i p.2) (F i p.1 p.2)
  refine G.withLoops_isIsotopic_of_family (L := L.toFramedLink)
    (L' := (⟨L.toLink, w, hw⟩ : SpatialFramedLink).toFramedLink) β (Equiv.refl _) (fun i => ?_)
    (fun s => (⟨L.toLink, fun i => F i s, fun i => hFr i s⟩ :
      SpatialFramedLink).toFramedLink.isFramedLinkBand) (fun i t => ?_) (fun i t => ?_)
    (fun s i t hm => ?_) c hd hd'
  · have h := ((L.smooth i).comp contDiff_snd).contMDiff.prodMk (hF i).contMDiff
    rw [chartedSpaceSelf_prod] at h
    exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓡 3) (n := ∞)).comp h
  · exact congrArg (fun v => framedPoint (L.curve i t) (v t)) (h0 i)
  · exact congrArg (fun v => framedPoint (L.curve i t) (v t)) (h1 i)
  · exact disjoint_left.1 hd ⟨L.toFramedLink.band i t, mem_iUnion.2 ⟨i, t, rfl⟩, rfl⟩ hm

end SpaceRibbonGraph

namespace CylinderProfile

/-- The height of the tilted circle on the cylinder. -/
def tiltHeight (t : ℝ) : ℝ := 3 / 40 * (4 * cos (2 * π * t) - 3 * sin (2 * π * t))

/-- The slope of the tilted circle. -/
def tiltSlope (t : ℝ) : ℝ := -(3 / 20 * π * (4 * sin (2 * π * t) + 3 * cos (2 * π * t)))

lemma hasDerivAt_tiltHeight (t : ℝ) : HasDerivAt tiltHeight (tiltSlope t) t := by
  have h : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  exact (((h.cos.const_mul 4).sub (h.sin.const_mul 3)).const_mul (3 / 40)).congr_deriv
    (by simp [tiltSlope]; ring)

/-- The tilted circle, framed radially. -/
def tilted : CylinderProfile where
  angle t := 2 * π * t
  height := tiltHeight
  turn _ := π
  degree := 0
  smooth_angle := by fun_prop
  smooth_height := by unfold tiltHeight; fun_prop
  smooth_turn := contDiff_const
  angle_add_one t := by ring
  height_periodic t := by simp [tiltHeight, mul_add]
  turn_add_one t := by simp
  deriv_angle_nonneg t := by simp [pi_pos.le]
  regular t := .inl (by simp [pi_pos])
  injective s t _ hc hs := exists_int_of_strictMono
    (strictMono_id.const_mul (by positivity : (0 : ℝ) < 2 * π)) (fun t => by simp; ring) hc hs

lemma abs_tiltHeight_le (t : ℝ) : |tiltHeight t| ≤ 3 / 8 := by
  have h := sin_sq_add_cos_sq (2 * π * t)
  rw [tiltHeight, abs_le]
  constructor <;> nlinarith [sq_nonneg (3 * cos (2 * π * t) + 4 * sin (2 * π * t)),
    sq_nonneg (4 * cos (2 * π * t) - 3 * sin (2 * π * t) - 5),
    sq_nonneg (4 * cos (2 * π * t) - 3 * sin (2 * π * t) + 5)]

/-- The framing of the tilted circle that is planar in the drawing. -/
def planarField (t : ℝ) : Space := !₂[-tiltSlope t, 0, -(2 * π * sin (2 * π * t))]

lemma field_tilted (o : Bool) (t : ℝ) :
    tilted.field o t = !₂[cos (2 * π * t), side o * sin (2 * π * t), 0] := by
  ext i
  fin_cases i <;> simp [field, radial, tilted]

lemma deriv_curve_tilted (o : Bool) (t : ℝ) : deriv (tilted.curve o) t =
    !₂[-(2 * π * sin (2 * π * t)), side o * (2 * π * cos (2 * π * t)), tiltSlope t] := by
  have e : deriv tilted.angle t = 2 * π :=
    (((hasDerivAt_id t).const_mul (2 * π)).congr_deriv (mul_one _)).deriv
  rw [deriv_curve, e, show deriv tilted.height t = tiltSlope t from (hasDerivAt_tiltHeight t).deriv]
  rfl

/-- Between the radial and the planar framing the circle meets no tangent vector. -/
lemma ne_smul_tilted (o : Bool) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) (t c : ℝ) :
    (1 - w) • tilted.field o t + w • planarField t ≠ c • deriv (tilted.curve o) t := by
  rw [field_tilted, deriv_curve_tilted]
  intro h
  have e0 := congrArg (fun x : Space => x 0) h
  have e1 := congrArg (fun x : Space => x 1) h
  have e2 := congrArg (fun x : Space => x 2) h
  simp [planarField] at e0 e1 e2
  have hs := side_mul_self o
  set C := cos (2 * π * t)
  set S := sin (2 * π * t)
  set k := tiltSlope t with hk
  have hk' : k = -(3 / 20 * π * (4 * S + 3 * C)) := rfl
  have hpy : S ^ 2 + C ^ 2 = 1 := sin_sq_add_cos_sq _
  have e1' : (1 - w) * S = c * (2 * π * C) := by
    linear_combination side o * e1 - ((1 - w) * S - c * (2 * π * C)) * hs
  have hsplit : 1 - w = w * k * C := by
    linear_combination C * e0 + S * e1' - (1 - w) * hpy
  have hc : 2 * π * c = w * k * S := by
    linear_combination -C * e1' + S * e0 - 2 * π * c * hpy
  have hwS : w * S = 0 := by
    have : w * S * (k ^ 2 + (2 * π) ^ 2) = 0 := by
      linear_combination -k * hc - 2 * π * e2
    exact (mul_eq_zero.1 this).resolve_right (by positivity)
  rcases mul_eq_zero.1 hwS with h0 | h0
  · simp [h0] at hsplit
  · rw [hk', h0] at hsplit
    have hC : C ^ 2 = 1 := by simpa [h0] using hpy
    have : 1 - w + w * (9 / 20 * π) = 0 := by linear_combination hsplit - w * (9 / 20 * π) * hC
    nlinarith [pi_gt_three, hw.1, hw.2]

lemma contDiff_planarField : ContDiff ℝ ∞ planarField :=
  contDiff_euclidean.2 fun i => by fin_cases i <;> simp [planarField, tiltSlope] <;> fun_prop

lemma periodic_planarField : Function.Periodic planarField 1 := fun t => by
  simp [planarField, tiltSlope, mul_add]

/-- The planar field is a framing of the tilted circle. -/
lemma isFraming_planarField (o : Bool) : IsFraming (tilted.curve o) planarField :=
  ⟨contDiff_planarField, periodic_planarField, fun t c => by
    simpa using ne_smul_tilted o (w := 1) ⟨zero_le_one, le_rfl⟩ t c⟩

/-- The radial framing of the tilted circle deforms to the planar one. -/
lemma areFramingsHomotopic_planarField (o : Bool) :
    AreFramingsHomotopic (tilted.curve o) (tilted.field o) planarField := by
  refine ⟨fun u t => (1 - smoothTransition u) • tilted.field o t +
    smoothTransition u • planarField t, ?_, fun u => ?_, ?_, ?_⟩
  · have hw : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothTransition p.1 :=
      smoothTransition.contDiff.comp contDiff_fst
    exact ((contDiff_const.sub hw).smul ((tilted.isFraming_field o).smooth.comp contDiff_snd)).add
      (hw.smul (contDiff_planarField.comp contDiff_snd))
  · exact ⟨((tilted.isFraming_field o).smooth.const_smul (1 - smoothTransition u)).add
        (contDiff_planarField.const_smul (smoothTransition u)),
      fun t => by simp only [(tilted.isFraming_field o).periodic t, periodic_planarField t],
      fun t c => ne_smul_tilted o ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩ t c⟩
  · funext t; simp
  · funext t; simp

/-- The tilted circle with the planar framing. -/
def planarTilted (o : Bool) : SpatialFramedLink :=
  ⟨(tilted.toLink o).toLink, fun _ => planarField, fun _ => isFraming_planarField o⟩

/-- The planar framing in the chart. -/
def chartField (t : ℝ) : Space := !₂[-tiltSlope t, -(16 / 9 * π * sin (2 * π * t)), 0]

lemma bundleChart_tilted (o : Bool) (t : ℝ) :
    bundleChart (tilted.curve o t) = circlePoint o t := by
  ext i
  fin_cases i <;> simp [curve, point, tilted, tiltHeight, circlePoint] <;> ring

lemma bundleChart_deriv_tilted (o : Bool) (t : ℝ) :
    bundleChart (deriv (tilted.curve o) t) = circleVel o t := by
  rw [deriv_curve_tilted]
  ext i
  fin_cases i <;> simp [circleVel, tiltSlope] <;> ring

lemma bundleChart_planarField (t : ℝ) :
    (4 / 3 : ℝ) • bundleChart (planarField t) = chartField t := by
  ext i
  fin_cases i <;> simp [chartField, planarField] <;> ring

lemma isPlanarFraming_chartField (o : Bool) : IsPlanarFraming o chartField where
  smooth := contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp [chartField, tiltSlope] <;> fun_prop
  periodic t := by simp [chartField, tiltSlope, mul_add]
  planar t := by simp [chartField]
  left t := by
    simp [circleVel, chartField, tiltSlope]
    have hne : sin (2 * π * t) ≠ 0 ∨ 4 * sin (2 * π * t) + 3 * cos (2 * π * t) ≠ 0 := by
      by_contra! h
      have := sin_sq_add_cos_sq (2 * π * t)
      have hC : cos (2 * π * t) = 0 := by linarith [h.1, h.2]
      simp [h.1, hC] at this
    have hpi := mul_pos pi_pos pi_pos
    rcases hne with h | h
    · nlinarith [mul_pos hpi (sq_pos_of_ne_zero h),
        mul_nonneg hpi.le (sq_nonneg (4 * sin (2 * π * t) + 3 * cos (2 * π * t)))]
    · nlinarith [mul_pos hpi (sq_pos_of_ne_zero h), mul_nonneg hpi.le (sq_nonneg (sin (2 * π * t)))]

lemma circlePoint_mem_modelBox (o : Bool) (t : ℝ) : circlePoint o t ∈ modelBox := by
  intro i
  have hs : |side o| = 1 := by cases o <;> simp [side]
  have h1 := abs_cos_le_one (2 * π * t)
  have h2 := abs_sin_le_one (2 * π * t)
  have h3 := (circlePoint_eq_arm o t).1
  fin_cases i
  · simp [circlePoint, abs_mul]
    linarith
  · exact h3.trans_lt (by norm_num)
  · simp [circlePoint, abs_mul, hs]
    linarith

/-- The ribbons of the planar tilted circle in the chart are those of the circle of the drawing. -/
lemma chartPicture_planarTilted (o : Bool) (U : UnrolledWeightModule r) :
    (chartPicture (RibbonPicture.ofGraph
        ((planarTilted o).toFramedLink.toRibbonGraph
          (Coupon := CouponColour (UnrolledWeightModule r)) fun _ => U).1)).ribbons =
      RibbonPicture.strandRibbon (circleBand o chartField) (Icc 0 1) U := by
  let P : ℝ → ℝ → RibbonPoint (UnrolledWeightModule r) (𝓡 3) Space := fun t q =>
    (framedPoint (circlePoint o t) (chartField t), ⟨circlePoint o t, q • circleVel o t⟩, U)
  have hper : ∀ q, Function.Periodic (fun t => P t q) 1 := fun q t => by
    have h1 : circlePoint o (t + 1) = circlePoint o t := by simp [circlePoint, mul_add]
    have h2 : circleVel o (t + 1) = circleVel o t := by simp [circleVel, mul_add]
    have key : ∀ {p p' v v' a a' : Space}, p = p' → v = v' → a = a' →
        ((framedPoint p a, ⟨p, q • v⟩, U) : RibbonPoint (UnrolledWeightModule r) (𝓡 3) Space) =
          (framedPoint p' a', ⟨p', q • v'⟩, U) := by
      rintro _ _ _ _ _ _ rfl rfl rfl
      rfl
    exact key h1 h2 ((isPlanarFraming_chartField o).periodic t)
  have hcircle : RibbonPicture.strandRibbon (circleBand o chartField) (Icc 0 1) U =
      {d | ∃ t ∈ Icc (0 : ℝ) 1, ∃ q : ℝ, 0 < q ∧ d = P t q} := by
    refine Set.ext fun d => exists_congr fun t => and_congr_right fun ht => exists_congr fun q =>
      and_congr_right fun _ => ?_
    have hv : (mfderivWithin 𝓘(ℝ) (𝓡 3) (fun u => (circleBand o chartField u).proj) (Icc 0 1) t
        (1 : ℝ) : Space) = circleVel o t := velocityWithin_eq _ (hasDerivAt_circlePoint o t) ht
    show d = (_, ⟨_, q • _⟩, U) ↔ _
    dsimp only [tangentMapWithin]
    erw [hv]
    rfl
  rw [hcircle]
  set T := ((planarTilted o).toFramedLink.toRibbonGraph
    (Coupon := CouponColour (UnrolledWeightModule r)) fun _ => U).1
  have hpt : ∀ (i : Fin 1) (t q : ℝ), bundleChartPoint ((T.band (.inl i) t,
      ⟨T.curve (.inl i) t, q • T.velocity (.inl i) t⟩, T.strandColour (.inl i)) :
        RibbonPoint (UnrolledWeightModule r) (𝓡 3) Space) = P t q := fun i t q => by
    have hv : T.velocity (.inl i) t = deriv (tilted.curve o) t := by
      show (mfderivWithin 𝓘(ℝ) (𝓡 3) (tilted.curve o) univ t (1 : ℝ) : Space) = _
      rw [mfderivWithin_univ, mfderiv_eq_fderiv]
      show fderiv ℝ (tilted.curve o) t 1 = _
      rw [fderiv_apply_one_eq_deriv]
    refine Prod.ext (Bundle.TotalSpace.ext (bundleChart_tilted o t) (heq_of_eq ?_))
      (Prod.ext (Bundle.TotalSpace.ext (bundleChart_tilted o t) (heq_of_eq ?_)) rfl)
    · show (4 / 3 : ℝ) • mfderiv (𝓡 3) (𝓡 3) bundleChart (tilted.curve o t) (planarField t) = _
      rw [mfderiv_bundleChart]
      exact bundleChart_planarField t
    · show mfderiv (𝓡 3) (𝓡 3) bundleChart (tilted.curve o t) (q • T.velocity (.inl i) t) = _
      rw [mfderiv_bundleChart, hv]
      exact (map_smul bundleChart q _).trans (congrArg (q • ·) (bundleChart_deriv_tilted o t))
  ext d
  constructor
  · rintro ⟨_, ⟨e, t, -, q, hq, rfl⟩, rfl⟩
    rcases e with i | i
    · refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, q, hq, ?_⟩
      rw [hpt i t q]
      exact ((hper q).sub_int_mul_eq ⌊t⌋).symm.trans (by rw [mul_one]; rfl)
    · exact i.elim0
  · rintro ⟨t, -, q, hq, rfl⟩
    exact ⟨_, ⟨.inl ⟨0, Nat.one_pos⟩, t, mem_univ _, q, hq, rfl⟩, hpt _ t q⟩

end CylinderProfile

namespace SpaceRibbonGraph

open CylinderProfile

/-- **The circle in the chart.** A unit framed bundle with the radially framed flat circle round it
is isotopic to a graph that shows what the bundle shows in the chart off the open cube and a
drawing of the circle round the bundle inside. -/
theorem exists_encircled_drawing (o : Bool) (R : SpaceRibbonGraph r)
    {s : List (TangleEnd (UnrolledWeightModule r))} (h : R.1.IsDiscBundle 2 s)
    (hu : ∀ a, ∀ u ∈ R.1.domain a, R.1.curve a u ∈ bundleCylinder 2 →
      ∃ b : ℝ, |b| = 1 ∧ ((R.1.band a u).2 : Space) = b • EuclideanSpace.single 0 1)
    (U : UnrolledWeightModule r)
    (hd : Disjoint ((flat (fun _ => π) 0 contDiff_const (by simp)).toLink o).toFramedLink.image
      R.1.image) :
    ∃ S : SpaceRibbonGraph r,
      (R.withLoops _ (fun _ => U) hd).IsIsotopic S ∧
      (RibbonPicture.ofGraph S.1).restrict modelBoxᶜ =
        (RibbonPicture.ofGraph R.bundleCharted.1).restrict modelBoxᶜ ∧
      IsDrawing ((RibbonPicture.ofGraph S.1).restrict closedBox)
        (SlicedTangle.encircling o s U) ∧
      ∀ a b : ℝ, -(4 / 3) ≤ a → b ≤ 4 / 3 → b ≤ -1 ∨ 1 ≤ a →
        IsStraightRow (RibbonPicture.ofGraph S.1) s (lane s.length) a b := by
  set P := flat (fun _ => π) 0 contDiff_const (by simp)
  have hd₁ : Disjoint (tilted.toLink o).toFramedLink.image R.1.image := by
    refine h.disjoint_twistWall.symm.mono_left ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
    refine ⟨?_, ?_⟩
    · show (tilted.curve o t) 0 ^ 2 + (tilted.curve o t) 1 ^ 2 = 1
      simp only [curve, point, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination sin (tilted.angle t) ^ 2 * side_mul_self o +
        cos_sq_add_sin_sq (tilted.angle t)
    · show |tilted.curve o t 2| ≤ 1
      simpa [curve, point, tilted] using (abs_tiltHeight_le t).trans (by norm_num)
  have hd₂ : Disjoint (planarTilted o).toFramedLink.image R.1.image := by
    refine Eq.subst (motive := fun A => Disjoint A R.1.image) ?_ hd₁
    simp only [FramedLink.image, FramedLink.support, image_iUnion, ← range_comp]
    rfl
  have hflat : ∀ t, |P.height t| ≤ 1 := fun t => by simp [P, flat]
  have h1 := CylinderProfile.withLoops_isIsotopic o R h.disjoint_twistWall P tilted
    (fun t => by simp [P, flat, pi_pos]) rfl hflat
    (fun t => (abs_tiltHeight_le t).trans (by norm_num)) U hd hd₁
  have h2 := R.withLoops_isIsotopic_of_framings (tilted.toLink o) (fun _ => planarField)
    (fun _ => isFraming_planarField o) (fun _ => areFramingsHomotopic_planarField o)
    (fun _ => U) hd₁ hd₂
  set X : SpaceRibbonGraph r := R.withLoops (planarTilted o).toFramedLink (fun _ => U) hd₂
  set L := chartPicture (RibbonPicture.ofGraph
    ((planarTilted o).toFramedLink.toRibbonGraph
      (Coupon := CouponColour (UnrolledWeightModule r)) fun _ => U).1)
  have hX : RibbonPicture.ofGraph X.bundleCharted.1 =
      L.union (chartPicture (RibbonPicture.ofGraph R.1)) := by
    rw [ClosedEmbeddedRibbonGraph.ofGraph_bundleCharted]
    refine (congrArg chartPicture (RibbonPicture.ofGraph_union _ R.1
      (hd₂.mono_left (FramedLink.image_toRibbonGraph _ _).le))).trans ?_
    exact Prod.ext (image_union ..) (by
      simp only [chartPicture, RibbonPicture.map_union]; rfl)
  have hLc : L.coupons = ∅ := by
    refine subset_empty_iff.1 ?_
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    exact c.elim0
  have hLr : L.ribbons = RibbonPicture.strandRibbon (circleBand o chartField) (Icc 0 1) U :=
    chartPicture_planarTilted o U
  have hLmem : ∀ d ∈ L.ribbons, d.framed.proj ∈ modelBox := fun d hd => by
    rw [hLr] at hd
    obtain ⟨t, -, q, -, rfl⟩ := hd
    exact circlePoint_mem_modelBox o t
  have hout : (RibbonPicture.ofGraph X.bundleCharted.1).restrict modelBoxᶜ =
      (RibbonPicture.ofGraph R.bundleCharted.1).restrict modelBoxᶜ := by
    rw [hX, ClosedEmbeddedRibbonGraph.ofGraph_bundleCharted, RibbonPicture.restrict_union]
    refine Prod.ext (union_eq_right.2 ?_) (union_eq_right.2 ?_)
    · exact fun d hd => absurd (hLmem d hd.1) hd.2
    · exact fun c hc => absurd hc.1 (by rw [hLc]; exact notMem_empty c)
  have hin : (RibbonPicture.ofGraph X.bundleCharted.1).restrict closedBox =
      picture o s (fun _ => 1) chartField U := by
    rw [hX, RibbonPicture.restrict_union, h.restrict_chartPicture hu]
    refine Prod.ext ?_ ?_
    · show _ ∪ (linesPicture s).1 = _ ∪ _
      rw [union_comm]
      refine congrArg₂ (· ∪ ·) rfl ((Set.ext fun d => ⟨fun hd => hd.1, fun hd => ?_⟩).trans hLr)
      exact ⟨hd, fun i => (hLmem d hd i).le⟩
    · show (L.restrict closedBox).coupons ∪ ∅ = ∅
      rw [union_empty]
      exact subset_empty_iff.1 fun c hc => hLc ▸ hc.1
  refine ⟨X.bundleCharted, ?_, hout, ?_, fun a b ha hb hab => ?_⟩
  · exact Relation.EqvGen.trans _ _ _ h1
      (Relation.EqvGen.trans _ _ _ h2 X.isIsotopic_bundleCharted)
  · rw [hin]
    exact Encircled.isDrawing (fun _ => one_pos) (isPlanarFraming_chartField o)
  · have hrow : IsStraightRow (RibbonPicture.ofGraph R.bundleCharted.1) s (lane s.length) a b := by
      rw [ClosedEmbeddedRibbonGraph.ofGraph_bundleCharted]
      exact h.isStraightRow_chartPicture hu ha hb
    refine hrow.congr ?_
    have hK : columnBox a b ⊆ modelBoxᶜ := fun z hz hm => by
      have := abs_lt.1 (hm 1)
      rcases hab with hab | hab <;> linarith [hz.2.2.1, hz.2.2.2]
    rw [← RibbonPicture.restrict_restrict _ hK, hout, RibbonPicture.restrict_restrict _ hK]

/-- A circle of framing number zero over the flat unit circle, round a unit framed bundle, is
drawn as the circle round the bundle. -/
theorem exists_encircled_drawing_of_framingNumber (o : Bool) (R : SpaceRibbonGraph r)
    {s : List (TangleEnd (UnrolledWeightModule r))} (h : R.1.IsDiscBundle 2 s)
    (hu : ∀ a, ∀ u ∈ R.1.domain a, R.1.curve a u ∈ bundleCylinder 2 →
      ∃ b : ℝ, |b| = 1 ∧ ((R.1.band a u).2 : Space) = b • EuclideanSpace.single 0 1)
    (K : SpatialFramedLink) (hK : K.numComponents = 1) (hf : ∀ i, K.framingNumber i = 0)
    (hcurve : ∀ i t, K.curve i t = !₂[cos (2 * π * t), side o * sin (2 * π * t), 0])
    (U : UnrolledWeightModule r) (hd : Disjoint K.toFramedLink.image R.1.image) :
    ∃ S : SpaceRibbonGraph r,
      (R.withLoops K.toFramedLink (fun _ => U) hd).IsIsotopic S ∧
      (RibbonPicture.ofGraph S.1).restrict modelBoxᶜ =
        (RibbonPicture.ofGraph R.bundleCharted.1).restrict modelBoxᶜ ∧
      IsDrawing ((RibbonPicture.ofGraph S.1).restrict closedBox)
        (SlicedTangle.encircling o s U) ∧
      ∀ a b : ℝ, -(4 / 3) ≤ a → b ≤ 4 / 3 → b ≤ -1 ∨ 1 ≤ a →
        IsStraightRow (RibbonPicture.ofGraph S.1) s (lane s.length) a b := by
  obtain ⟨L, v, hv⟩ := K
  obtain ⟨n, γ, hγs, hγp, hγd, hγe⟩ := L
  obtain rfl : n = 1 := hK
  obtain rfl : γ = fun _ => (flat (fun _ => π) 0 contDiff_const (by simp)).curve o :=
    funext fun i => funext fun t => hcurve i t
  set F := (flat (fun _ => π) 0 contDiff_const (by simp)).toLink o
  have hfr : ∀ i : Fin 1, AreFramingsHomotopic (F.curve i) (v i) (F.framing i) := fun i =>
    SpatialFramedLink.areFramingsHomotopic_of_framingNumber_eq (L := F.toLink) hv F.isFraming i
      ((hf i).trans (by
        refine (Eq.symm ?_)
        exact (framingNumber_flat o (fun _ => π) 0 contDiff_const (by simp) i).trans
          (by cases o <;> simp)))
  have hd' : Disjoint F.toFramedLink.image R.1.image := by
    refine Eq.subst (motive := fun A => Disjoint A R.1.image) ?_ hd
    simp only [FramedLink.image, FramedLink.support, image_iUnion, ← range_comp]
    rfl
  obtain ⟨S, hiso, hS⟩ := exists_encircled_drawing o R h hu U hd'
  exact ⟨S, Relation.EqvGen.trans _ _ _ (R.withLoops_isIsotopic_of_framings ⟨F.toLink, v, hv⟩
    (fun i => F.framing i) F.isFraming hfr (fun _ => U) hd hd') hiso, hS⟩

end SpaceRibbonGraph

end Canon

end
