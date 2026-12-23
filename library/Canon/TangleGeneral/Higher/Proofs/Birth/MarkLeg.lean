import Canon.TangleGeneral.Higher.Proofs.Birth.AxisBoundKeep
import Canon.TangleGeneral.Higher.Proofs.Birth.FlattenShear
import Canon.TangleGeneral.Higher.Proofs.Birth.MarkReach
import Canon.TangleGeneral.Higher.Proofs.Birth.MarkScaled

/-!
# The second derivatives allowed on the way of moving the marks through a leg

A member allows the bound `b` on the way to a mark at a point of its axis when, in a chart, the
segment from the mark of the point to it has the data with all second derivatives up to `b`.
Flattening gives this from the segments of marks before it, carried by the shear of the point;
smaller boxes and the contraction across the axis keep it.  Beside a bound along the axis it gives
the form of a birth to the families with moved marks.

## Main definitions

* `TangleGeneral.Higher.HasSegmentValues p Q σ s X μ' b`: the bound on the way.

## Main results

* `TangleGeneral.Higher.hasSegmentValues_iff`: **on the fold it is asked in a chart.**
* `TangleGeneral.Higher.hasSegmentValues_flattenSqueezed`: **flattening gives it.**
* `TangleGeneral.Higher.HasSegmentValues.cutDown`,
  `TangleGeneral.Higher.HasSegmentValues.acrossFamily`: **it is kept.**
* `TangleGeneral.Higher.hasBirthFormNear_movedImage_of_hasSegmentValues`: **the moved marks keep
  the form.**
-/

open CategoryTheory Opposite Set Function HigherBord HigherTangle CobordismGeneral Matrix
open CobordismGeneral.Generation (Coord)
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open TangleGeneral.Continuous
open scoped ContDiff Matrix

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {K K' : Fin (k + (n + 1)) → ℕ}
  {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
  {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l}
  {s : ExtSimplex l} {Y : ℝ} {ν : Mark k n} {b : ℝ}

/-- **The bound `b` on the way to the mark `ν` at the point `Y` of the axis**: in some chart, on
the segment from the mark of the point to `ν` the data lie in the condition with all second
derivatives of at most this size.  Off the fold of the member, where no chart has the point, nothing
is asked; on it every chart has the point, see `hasSegmentValues_iff`. -/
def HasSegmentValues (p : Fin (n + 1)) (Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop)
    (σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l)
    (s : ExtSimplex l) (Y : ℝ) (ν : Mark k n) (b : ℝ) : Prop :=
  ∃ D ψ G sg, IsBirthChart (l := 0) p (memberOverPoint σ.M s) D ψ G sg ∧
    (((Pi.single p Y : Coord (n + 1)), pointParam) ∈ D →
      ∀ z, (simplexMembers σ s).label ((0 : ℕ → ℝ), ψ (Pi.single p Y, pointParam)) = some z →
        ∀ a, |a| ≤ b → ∀ t, HasAxisValueAt p Q (lineMark z.1.1.2 ν t)
          (sheetVelocity ψ (Pi.single p Y, pointParam)) (fun y ↦ G (y, pointParam)) Y a)

/-- **On the fold the bound is asked in a chart which has the point.** -/
theorem hasSegmentValues_iff (hn : 0 < n) (hY : Y ∈ foldSet σ.toPBordSimplex s) :
    HasSegmentValues p Q σ s Y ν b ↔
      ∃ D ψ G sg, IsBirthChart (l := 0) p (memberOverPoint σ.M s) D ψ G sg ∧
        ((Pi.single p Y : Coord (n + 1)), pointParam) ∈ D ∧
        ∀ z, (simplexMembers σ s).label ((0 : ℕ → ℝ), ψ (Pi.single p Y, pointParam)) = some z →
          ∀ a, |a| ≤ b → ∀ t, HasAxisValueAt p Q (lineMark z.1.1.2 ν t)
            (sheetVelocity ψ (Pi.single p Y, pointParam)) (fun y ↦ G (y, pointParam)) Y a :=
  ⟨fun ⟨D, ψ, G, sg, g, h⟩ ↦ ⟨D, ψ, G, sg, g, (mem_foldSet_iff hn g).1 hY,
      h ((mem_foldSet_iff hn g).1 hY)⟩,
    fun ⟨D, ψ, G, sg, g, _, h⟩ ↦ ⟨D, ψ, G, sg, g, fun _ ↦ h⟩⟩

/-- **Smaller boxes keep it.** -/
theorem HasSegmentValues.cutDown (h : HasSegmentValues p Q σ s Y ν b)
    (J : ∀ i, IntSimplex (K' i) l) (hJ : boxFamily J ⊆ boxFamily σ.I)
    (hcut : ∀ i j, ∀ x ∈ σ.M, x.2 ∈ boxFamily J → (J i).a j x.2.2 ≤ x.2.1 i →
      x.2.1 i ≤ (J i).b j x.2.2 →
      IsSubmersiveOnAt (n + 1 + l) (Total.toAmbient '' σ.M) (cutProj 0 (k + (n + 1)) l i)
        (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient) :
    HasSegmentValues p Q (σ.cutDown J hJ hcut) s Y ν b := by
  obtain ⟨D, ψ, G, sg, g, hg⟩ := h
  let V : Set ((Fin (k + (n + 1)) → ℝ) × (Fin 1 → ℝ)) :=
    (fun z ↦ euclid 0 (k + (n + 1)) ((0 : Fin 0 → ℝ), z.1)) ⁻¹'
      {v | (fun j ↦ v (Sum.inr j), s) ∈ boxFamily J}
  have hV : IsOpen V := (isOpen_setOf_mem_boxFamily 0 J s).preimage
    ((euclid 0 (k + (n + 1))).continuous.comp (continuous_const.prodMk continuous_fst))
  have g' : IsBirthChart (l := 0) p (memberOverPoint (σ.cutDown J hJ hcut).M s) _ ψ G sg :=
    { g.inter_open hV with mem_iff := fun y o ↦ (g.inter_open hV).mem_iff y o }
  refine ⟨_, ψ, G, sg, g', fun hY z hz a ha t ↦ ?_⟩
  have hmem : ((0 : Fin 0 → ℝ), ψ (Pi.single p Y, pointParam), s) ∈ σ.M :=
    (g.mem_iff _ (ExtSimplex.vertex 0)).2 ⟨_, hY.1, rfl⟩
  rw [pointMark_eq_of_label hz ((g'.mem_iff _ (ExtSimplex.vertex 0)).2 ⟨_, hY, rfl⟩)]
  have he : ((0 : ℕ → ℝ), ψ (Pi.single p Y, pointParam)) ∈ (simplexMembers σ s).base.union :=
    (mem_union_simplexMembers_iff σ).2 ⟨rfl, hmem⟩
  have hz₀ := label_simplexMembers_of_mem σ he
  have := hg hY.1 _ hz₀ a ha t
  rwa [pointMark_eq_of_label hz₀ hmem] at this

/-- **The contraction across the axis keeps it.** -/
theorem HasSegmentValues.acrossFamily {J : ∀ i, IntSimplex (K i) l} {T : (Fin (l + 1) → ℝ) → ℝ}
    (hn : 1 ≤ n) (hroom : IsAcrossRoom p σ.toPBordSimplex J) (hT : ContDiff ℝ ∞ T)
    (hT01 : ∀ s : ExtSimplex l, T s.1 ∈ Icc (0 : ℝ) 1)
    (hcut : HasAcrossCuts p σ.toPBordSimplex T J) (hmiss : MissesVertical p σ T J)
    (h : HasSegmentValues p Q σ s Y ν b) :
    HasSegmentValues p Q (Higher.acrossFamily hn hroom hT hT01 hcut hmiss) s Y ν b := by
  obtain ⟨D, ψ, G, sg, g, hg⟩ := h
  have g' := g.acrossMember (J := J) (T := T) hn
  refine ⟨_, _, _, _, g', fun hY z hz a ha t ↦ ?_⟩
  have hY₀ : ((Pi.single p Y : Fin (n + 1) → ℝ), pointParam) ∈ D := by simpa using hY.1.1
  rw [g.acrossPath_single hY₀] at hz
  obtain ⟨z₀, hz₀, hmark⟩ := exists_label_acrossFamily hn hroom hT hT01 hcut hmiss g hY₀ hz
  have hV : sheetVelocity (fun q ↦ acrossPath p ψ G (T s.1) q) (Pi.single p Y, pointParam) =
      sheetVelocity ψ (Pi.single p Y, pointParam) := by
    rw [g'.sheetVelocity_eq_fderiv hY, g.sheetVelocity_eq_fderiv hY₀]
    exact g.fderiv_acrossPath_single hY₀
  have hH : fderiv ℝ (fderiv ℝ fun y ↦ acrossHeight p G (T s.1) (y, pointParam)) (Pi.single p Y) =
      fderiv ℝ (fderiv ℝ fun y ↦ G (y, pointParam)) (Pi.single p Y) := by
    ext u v
    exact hessian_acrossHeight g.contDiff_height g.isAxisFunction _ _ _ u v
  rw [hmark]
  intro M hM
  rw [hV] at hM ⊢
  simp only [CobordismGeneral.Generation.axisJet, axisRestriction_acrossHeight g.contDiff_height,
    hH]
  exact hg hY₀ z₀ hz₀ a ha t M hM

/-- **On the way from the centre marks these second derivatives are allowed.** -/
theorem HasSegmentValues.mem_segmentValueSet (hn : 1 ≤ n)
    (hc : HasMemberCharts σ.toPBordSimplex p) {ζ : ExtSimplex l → ℝ} (hζ : Continuous ζ)
    (hmem : ∀ s, ζ s ∈ foldSet σ.toPBordSimplex s) {μ' : ExtSimplex l → Mark k n}
    (h : HasSegmentValues p Q σ s (ζ s) (μ' s) b) {c : ℝ} (hcb : |c| ≤ b) :
    (s, c) ∈ segmentValueSet p Q σ.toPBordSimplex ζ (foldCentreMark hn hc hζ hmem) μ' := by
  obtain ⟨D, ψ, G, sg, g, hX, hg⟩ := (hasSegmentValues_iff hn (hmem s)).1 h
  have hmem₀ : ((0 : Fin 0 → ℝ), ψ (Pi.single p (ζ s), pointParam), s) ∈ σ.M :=
    (g.mem_iff _ (ExtSimplex.vertex 0)).2 ⟨_, hX, rfl⟩
  have he : ((0 : ℕ → ℝ), ψ (Pi.single p (ζ s), pointParam)) ∈ (simplexMembers σ s).base.union :=
    (mem_union_simplexMembers_iff σ).2 ⟨rfl, hmem₀⟩
  have hz := label_simplexMembers_of_mem σ he
  intro r hr
  refine ⟨univ, D, ψ, G, sg, isOpen_univ, by simpa using g, hX, ?_⟩
  rw [← value_label_foldCentre hn hc hζ hmem g hX hz]
  refine hg _ hz (r.2 * c) ?_ r.1
  rw [abs_mul, abs_of_nonneg hr.2.1]
  exact (mul_le_of_le_one_left (abs_nonneg c) hr.2.2).trans hcb

section Flattened

variable {j : ℕ} {ι : Type*} {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  (σ) (C : FoldStar σ.toPBordSimplex) (hn : 0 < n) (hc : HasMemberCharts σ.toPBordSimplex p)
  {Λ : (Fin (l + 1) → ℝ) → ℝ} (hΛ : ContDiff ℝ ∞ Λ) (h0 : ∀ w, 0 ≤ Λ w)
  {e : ℝ × (Fin (l + 1) → ℝ) → ℝ} (hR : IsShiftRoom C e Λ)

include hn hc in
/-- **Flattened members allow on the way to a carried mark** the second derivatives which divided
by one more than the magnification are allowed before on the way to the mark. -/
theorem hasSegmentValues_flattenSqueezed {ζ : ExtSimplex l → ℝ} (hζ : Continuous ζ)
    (hmem : ∀ s, ζ s ∈ foldSet σ.toPBordSimplex s) {μ' : ExtSimplex l → Mark k n}
    {s : ExtSimplex l} {b : ℝ}
    (h : ∀ a, |a| ≤ b → (s, a / (1 + Λ s.1)) ∈
      segmentValueSet p (IsPairClass g j) σ.toPBordSimplex ζ (foldCentreMark hn hc hζ hmem) μ') :
    HasSegmentValues p (IsPairClass g j)
      (flattenSqueezed σ C hn hc hΛ h0 hR (markTwistAction k n)) s (ζ s)
      ((μ' s).pushMatrix
        (flattenShear (Λ s.1) (deriv (fun W ↦ C.shiftedLevel e (W, s.1)) (ζ s)))) b := by
  obtain ⟨dom₀, φ₀, F₀, sh₀, hch⟩ := hc s
  set Φ := squeezedMove σ C hn hΛ h0 hR
  set M := flattenShear (k := k) (n := n) (Λ s.1)
    (deriv (fun W ↦ C.shiftedLevel e (W, s.1)) (ζ s))
  have hnew := isBirthChart_flattenSqueezed σ C hn hc hΛ h0 hR s hch
  have hX : ((Pi.single p (ζ s) : Coord (n + 1)), pointParam) ∈ dom₀ :=
    (mem_foldSet_iff hn hch).1 (hmem s)
  refine ⟨_, _, _, _, hnew, fun hY z hz a ha t ↦ ?_⟩
  have hax : φ₀ (Pi.single p (ζ s), pointParam) (axisDir k n) = ζ s :=
    (hch.part_axisDir hn hX).trans (by simp)
  have hmat : timesMatrix (Φ.backMaps s ((Generation.positionCoords 0 (k + (n + 1))).symm
      (0, Φ.invTimesAt s (φ₀ (Pi.single p (ζ s), pointParam)))) 0) = M := by
    rw [timesMatrix_backMaps_squeezedMove hn σ C hΛ h0 hR, Φ.timesAt_invTimesAt, hax]
  obtain ⟨z₀, hz₀, hmark⟩ := Φ.exists_label_moveLabelled σ (squeezedEnd σ C)
    (pullback_squeezedMove_mem σ C hn hΛ h0 hR) (isCutInto_squeezedMove σ C hn hc hΛ h0 hR) hz
  rw [Φ.timesAt_invTimesAt] at hz₀
  have hM : IsUnit M := isUnit_flattenShear hn (by linarith [h0 s.1]) _
  have hV : ∀ u, sheetVelocity (fun q : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) ↦
      Φ.invTimesAt s (φ₀ (q.1, pointParam))) (Pi.single p (ζ s), pointParam) u =
        M *ᵥ sheetVelocity φ₀ (Pi.single p (ζ s), pointParam) u := fun u ↦ by
    rw [hnew.sheetVelocity_eq_fderiv hY, hch.sheetVelocity_eq_fderiv hX, ← hmat,
      Φ.timesMatrix_backMaps_mulVec, Φ.timesAt_invTimesAt]
    exact DFunLike.congr_fun (fderiv_comp (Pi.single p (ζ s) : Coord (n + 1))
      (f := fun y ↦ φ₀ (y, pointParam)) ((Φ.contDiff_invTimesAt s).differentiable (by simp) _)
      (((hch.contDiffOn.contDiffAt (hch.isOpen.mem_nhds hX)).differentiableAt (by simp)).comp
        (Pi.single p (ζ s) : Coord (n + 1))
        (differentiableAt_id.prodMk (differentiableAt_const _)))) u
  have hd := hch.hasAxisValueAt_member hn hc hX (c := a / (1 + Λ s.1))
    (mem_markValueSet_of_mem_segmentValueSet (h a ha) (t := t) (Set.right_mem_uIcc))
  rw [← value_label_foldCentre hn hc hζ hmem hch hX hz₀] at hd
  have hC2 : ContDiff ℝ 2 fun y ↦ F₀ (y, pointParam) :=
    (hch.contDiff_height.comp (contDiff_id.prodMk contDiff_const)).of_le
      (WithTop.coe_le_coe.2 le_top)
  have hprof : axisRestriction (fun y ↦ flattenedHeight p (Λ s.1)
      (C.shiftedProfile e (Λ s.1) s) F₀ (y, pointParam)) p = C.shiftedProfile e (Λ s.1) s :=
    axisRestriction_shiftedHeight
  rw [hmark, hmat, ← Mark.pushMatrix_lineMark]
  refine hd.of_pushed hM (fun u i hi ↦ flattenShear_mulVec_of_ne _ _ u hi) hV
    (by linarith [h0 s.1] : 0 < 1 + Λ s.1) (fun u v ↦ ?_) fun c hc' ↦ ?_
  · rw [hprof, show (fun y ↦ flattenedHeight p (Λ s.1) (C.shiftedProfile e (Λ s.1) s) F₀
        (y, pointParam)) = shiftedHeight (fun y ↦ F₀ (y, pointParam)) p (Λ s.1)
          (C.shiftedProfile e (Λ s.1) s) from rfl,
      hessian_shiftedHeight hC2 ((hR.contDiff_shiftedProfile (Λ s.1) s).of_le
        (WithTop.coe_le_coe.2 le_top)), Pi.single_eq_same]
    field_simp [(by linarith [h0 s.1] : 1 + Λ s.1 ≠ 0)]
    ring
  · rw [hprof]
    exact mul_pos (pos_of_mul_pos_left hc' ((hch.isAxisFunction _).third _).le)
      (hR.third s _ ⟨h0 _, le_rfl⟩ _)

end Flattened

section Moved

variable {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n)))).obj d).Subcomplex}
  (r : (Z : SSet) ⟶ (Labelled (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n)))).obj d)
  (hn : 1 ≤ n)
  (J : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L →
    ∀ i, IntSimplex (d.unop i).len L.unop.len)
  (ζ : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → (Fin (L.unop.len + 1) → ℝ) → ℝ)
  (hζ : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L), ContDiff ℝ ∞ (ζ z))
  (hroom : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    IsAlongRoom p (LabelledSimplex.toPBordSimplex (r.app L z)) (J z) (ζ z))
  (hcut : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
    AlongCuts p (LabelledSimplex.toPBordSimplex (r.app L z)) (J z) (ζ z) (alongScale w))
  (μ' : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → C(ExtSimplex L.unop.len, Mark k n))
  {ι : Type*} {A : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {j : ℕ}

/-- **With both bounds the families with moved marks have the form of a birth.** -/
theorem hasBirthFormNear_movedImage_of_hasSegmentValues
    (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1)) {L : SimplexCategoryᵒᵖ}
    (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L)
    (hc : HasMemberCharts (LabelledSimplex.toPBordSimplex (r.app L z)) p)
    (hmem : ∀ s : ExtSimplex L.unop.len,
      ζ z s.1 ∈ foldSet (LabelledSimplex.toPBordSimplex (r.app L z)) s)
    {s : ExtSimplex L.unop.len} {b : ℝ}
    (haxis : HasAxisBound p (IsPairClass A j) (r.app L z : LabelledSimplex (r := 0) (e := k)
      (n := n + 1) (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len) L.unop.len) s b)
    (hway : HasSegmentValues p (IsPairClass A j) (r.app L z : LabelledSimplex (r := 0) (e := k)
      (n := n + 1) (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len) L.unop.len) s
        (ζ z s.1) (μ' z s) b) :
    HasBirthFormNear p (IsPairClass A j)
      (simplexMembers (movedImage r (markTwistAction k n) hn J ζ hζ hroom hcut μ' w z) s) := by
  obtain ⟨D, ψ, G, sg, g, hg⟩ := haxis
  exact hasBirthFormNear_movedImage_centre r hn J ζ hζ hroom hcut μ' w z hπ hc hmem g
    fun W hW _ ↦ hway.mem_segmentValueSet (μ' := fun t ↦ μ' z t) hn hc
      ((hζ z).continuous.comp continuous_subtype_val) hmem (hg W hW).1

end Moved

end TangleGeneral.Higher

end
