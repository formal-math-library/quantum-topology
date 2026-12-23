import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Boxing
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Triple

/-!
# Resolving a crossing of a regular tangle

A crossing of a vertically framed tangle with regular shadow is boxed and smoothed in both ways.
The two smoothings again have regular shadows, and exactly the other crossings.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : ManifoldOrientation (𝓡∂ 2) F}

/-- A model in the cube without two points over one point of the plane. -/
def IsFlatModel (S : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  InjOn planePoint (S ∩ modelBox)

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- Both smoothings are flat models. -/
lemma isFlatModel_smoothing : IsFlatModel smoothingModelA ∧ IsFlatModel smoothingModelB := by
  constructor <;>
  · intro p hp q hq h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    ext i
    fin_cases i
    exacts [h0, h1, hp.1.2.trans hq.1.2.symm]

namespace Tangle.BoxedCrossing

variable {T : Tangle F} (B : T.BoxedCrossing o)

/-- The framed points outside the middle column of a boxed crossing. -/
def outside : Set (FramedPoint F) :=
  T.support \ columnPiece (B.chart ∘ planePoint) (1 / 2) (1 / 2) (crossingModel ∩ modelBox)

/-- Outside the column nothing lies over the open square. -/
lemma notMem_square {z : FramedPoint F} (hz : z ∈ B.outside) {w : EuclideanSpace ℝ (Fin 2)}
    (hw : ∀ i, |w i| < 1) : z.proj.1 ≠ B.chart w := fun e => by
  refine hz.2 ?_
  have hinj := B.isChart.1.injective
  rw [columnPiece_eq]
  rcases B.only z hz.1 w (fun i => (hw i).le) e with rfl | rfl
  · have hw1 : w 1 = 0 := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) (hinj e)
      simpa [planePoint, upperModel] using h.symm
    exact mem_image_of_mem _ ⟨.inl ⟨rfl, rfl⟩, modelPoint_mem_modelBox.2 ⟨hw 0, by simp, by
      rw [abs_of_nonneg (bend_nonneg _)]; linarith [bend_le ((w 0) ^ 2)]⟩⟩
  · exact mem_image_of_mem _ ⟨.inr ⟨rfl, rfl⟩, modelPoint_mem_modelBox.2
      ⟨by simp, hw 1, by simp⟩⟩

/-- The part outside avoids the column over the cube. -/
lemma isColumn_outside :
    IsColumn (B.chart ∘ planePoint) modelBox (1 / 2) (1 / 2) B.outside := by
  refine ⟨by norm_num, by norm_num, by norm_num, Set.disjoint_left.2 ?_⟩
  rintro _ ⟨z, hz, rfl⟩ ⟨p, hp, e⟩
  exact B.notMem_square hz (w := planePoint p)
    (fun i => by fin_cases i <;> simpa [planePoint] using hp _) (congrArg Prod.fst e).symm

/-- A boxed crossing is the model crossing in its column. -/
lemma agreesInColumn (s : T.End → ℤˣ) :
    AgreesInColumn (B.chart ∘ planePoint) modelBox (1 / 2) (1 / 2) B.outside
      (StatedTangle.statedEnds ⟨T, s⟩) crossingModel ∅ ⟨T, s⟩ := by
  refine ⟨(sdiff_union_of_subset ?_).symm, by simp [columnEnds]⟩
  rw [columnPiece_eq]
  rintro _ ⟨p, ⟨hp | hp, hbox⟩, rfl⟩
  · have h : p = upperModel (p 0) := eq_modelPoint_iff.2 ⟨rfl, hp.1, hp.2⟩
    rw [h, ← B.upper_eq _ (hbox 0).le]
    exact (T.isBandWithinAt_compPath (B.upper_inner _ (hbox 0).le)).2
  · have h : p = lowerModel (p 1) := eq_modelPoint_iff.2 ⟨hp.1, rfl, hp.2⟩
    rw [h, ← B.lower_eq _ (hbox 1).le]
    exact (T.isBandWithinAt_compPath (B.lower_inner _ (hbox 1).le)).2

/-- Over the closed square only the centre has two points. -/
lemma eq_zero_of_two_points {y z : F × ℝ} (hy : y ∈ T.image) (hz : z ∈ T.image) (hne : y ≠ z)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : ∀ i, |w i| ≤ 1) (ey : y.1 = B.chart w)
    (ez : z.1 = B.chart w) : w = 0 := by
  obtain ⟨u, hu, rfl⟩ := hy
  obtain ⟨v, hv, rfl⟩ := hz
  have hinj := B.isChart.1.injective
  have key : ∀ (u v : FramedPoint F), u.proj.1 = B.chart w → v.proj.1 = B.chart w →
      u = columnPoint B.chart (1 / 2) (1 / 2) (upperModel (w 0)) →
      v = columnPoint B.chart (1 / 2) (1 / 2) (lowerModel (w 1)) → w = 0 := by
    rintro _ _ e1 e2 rfl rfl
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) (hinj e1)
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) (hinj e2)
    ext i
    fin_cases i
    · simpa [planePoint, lowerModel] using h0.symm
    · simpa [planePoint, upperModel] using h1.symm
  rcases B.only u hu w hw ey with h | h <;> rcases B.only v hv w hw ez with h' | h'
  · exact absurd (by rw [h, h']) hne
  · exact key u v ey ez h h'
  · exact key v u ez ey h' h
  · exact absurd (by rw [h, h']) hne

variable [T2Space F] {α β : StatedTangle F} {E : Set ((F × ℝ) × ℤˣ)}
  {S : Set (EuclideanSpace ℝ (Fin 3))}

/-- A flat change in the column of a boxed crossing leaves a regular shadow with exactly the other
crossings. -/
theorem regular_of_agreesInColumn (hT : T.IsRegular) (hS : IsFlatModel S)
    (hβ : AgreesInColumn (B.chart ∘ planePoint) modelBox (1 / 2) (1 / 2) B.outside E S ∅ β) :
    β.toTangle.IsRegular ∧ β.shadowCrossings = T.shadowCrossings \ {B.chart 0} := by
  set sq : Set F := B.chart '' {w | ∀ i, |w i| ≤ 1} with hsq
  have hcl : IsClosed sq := by
    refine (IsCompact.image ?_ B.isChart.1.continuous).isClosed
    refine Metric.isCompact_of_isClosed_isBounded ?_
      ((Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2)).subset
        fun w hw => ?_)
    · simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
    · rw [Metric.mem_closedBall, dist_zero_right,
        ← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith [hw 0, hw 1, abs_nonneg (w 0), abs_nonneg (w 1)]
  have hopen : ∀ p ∈ modelBox, ∀ i, |planePoint p i| < 1 := fun p hp i => by
    fin_cases i <;> simpa [planePoint] using hp _
  have himg : ∀ y ∈ β.image, (y ∈ T.image ∧ ∀ w, (∀ i, |w i| < 1) → y.1 ≠ B.chart w) ∨
      ∃ p ∈ S ∩ modelBox, y = column (B.chart ∘ planePoint) (1 / 2) (1 / 2) p := by
    rintro _ ⟨z, hz, rfl⟩
    rcases hβ.1.subset hz with h | ⟨p, hp, rfl⟩
    exacts [.inl ⟨mem_image_of_mem _ h.1, fun w hw => B.notMem_square h hw⟩, .inr ⟨p, hp, rfl⟩]
  have hback : ∀ y ∈ T.image, y.1 ∉ sq → y ∈ β.image := by
    rintro _ ⟨z, hz, rfl⟩ hn
    refine mem_image_of_mem _ (hβ.1.symm.subset (.inl ⟨hz, ?_⟩))
    rintro ⟨p, hp, rfl⟩
    exact hn (mem_image_of_mem _ fun i => (hopen p hp.2 i).le)
  have hnsq : ∀ x ∈ T.shadowCrossings, x ≠ B.chart 0 → x ∉ sq := by
    rintro x ⟨y, hy, z, hz, hne, ey, ez⟩ hx ⟨w, hw, rfl⟩
    exact hx (by rw [B.eq_zero_of_two_points hy hz hne hw ey ez])
  have hout : ∀ x y, y ∈ β.image → y.1 = x → ∀ z ∈ β.image, z.1 = x → y ≠ z →
      y ∈ T.image ∧ z ∈ T.image ∧ x ≠ B.chart 0 := by
    intro x y hy ey z hz ez hne
    rcases himg y hy with ⟨hy', hy''⟩ | ⟨p, hp, rfl⟩
    · rcases himg z hz with ⟨hz', -⟩ | ⟨q, hq, rfl⟩
      · exact ⟨hy', hz', fun e => hy'' 0 (by simp) (ey.trans e)⟩
      · exact absurd (ey.trans ez.symm) (hy'' _ (hopen q hq.2))
    · rcases himg z hz with ⟨-, hz''⟩ | ⟨q, hq, rfl⟩
      · exact absurd (ez.trans ey.symm) (hz'' _ (hopen p hp.2))
      · exact absurd (by rw [hS hp hq (B.isChart.1.injective (ey.trans ez.symm))]) hne
  have hcross : β.shadowCrossings = T.shadowCrossings \ {B.chart 0} := by
    ext x
    constructor
    · rintro ⟨y, hy, z, hz, hne, ey, ez⟩
      obtain ⟨hy', hz', hx⟩ := hout x y hy ey z hz ez hne
      exact ⟨⟨y, hy', z, hz', hne, ey, ez⟩, hx⟩
    · rintro ⟨hx, hx0⟩
      have hn := hnsq x hx hx0
      obtain ⟨y, hy, z, hz, hne, ey, ez⟩ := hx
      exact ⟨y, hback y hy (ey.symm ▸ hn), z, hback z hz (ez.symm ▸ hn), hne, ey, ez⟩
  refine ⟨⟨(B.agreesInColumn fun _ => 1).isVertical (by norm_num) hT.isVertical
    hβ, hcross ▸ hT.finite.subset sdiff_subset, fun x hx => ?_⟩, hcross⟩
  · rw [hcross] at hx
    have hn := hnsq x hx.1 hx.2
    obtain ⟨hi, h3, hind⟩ := hT.transverse x hx.1
    have hold : ∀ y ∈ β.image, y.1 = x → y ∈ T.image := fun y hy ey => by
      rcases himg y hy with h | ⟨p, hp, rfl⟩
      · exact h.1
      · exact absurd ⟨_, fun i => (hopen p hp.2 i).le, ey⟩ hn
    refine ⟨hi, fun y hy z hz w hw ey ez ew =>
      h3 y (hold y hy ey) z (hold z hz ez) w (hold w hw ew) ey ez ew,
      fun y hy z hz hne ey ez => ?_⟩
    obtain ⟨c, d, hc, hd, hli⟩ := hind y (hold y hy ey) z (hold z hz ez) hne ey ez
    have hcurve : ∀ c y, T.IsCurveThrough c y → y.1 = x → β.IsCurveThrough c y := by
      intro c y hc ey
      refine ⟨hc.smooth, hc.zero, ?_⟩
      have hcont : ContinuousAt (fun u => (c u).1) 0 :=
        (contMDiffAt_fst_comp hc.smooth.self_of_nhds).continuousAt
      filter_upwards [hc.eventually_mem, hcont.preimage_mem_nhds
        (hcl.isOpen_compl.mem_nhds (by rw [hc.zero, ey]; exact hn))] with u hu hu'
      exact hback _ hu hu'
    exact ⟨c, d, hcurve c y hc ey, hcurve d z hd ez, hli⟩

end Tangle.BoxedCrossing

variable [T2Space F]

/-- A crossing of a stated tangle with regular shadow is resolved inside a given neighbourhood:
after a change of heights the tangle is the first member of a Kauffman triple whose other two have
regular shadows without that crossing, the same signed ends and the same points off the
neighbourhood. -/
theorem exists_resolution_off (o : ManifoldOrientation (𝓡∂ 2) F) {α : StatedTangle F}
    (hα : α.toTangle.IsRegular) {x : F} (hx : x ∈ α.shadowCrossings) {V : Set F} (hV : V ∈ 𝓝 x) :
    ∃ (H : α.toTangle.Heights) (αA αB : StatedTangle F),
      IsStatedKauffmanTriple o ⟨H.tangle hα.isVertical, α.state⟩ αA αB ∧
      StatedTangle.statedEnds ⟨H.tangle hα.isVertical, α.state⟩ = α.statedEnds ∧
      αA.toTangle.IsRegular ∧ αB.toTangle.IsRegular ∧
      αA.shadowCrossings = α.shadowCrossings \ {x} ∧
      αB.shadowCrossings = α.shadowCrossings \ {x} ∧
      αA.statedEnds = α.statedEnds ∧ αB.statedEnds = α.statedEnds ∧
      ∀ y : F × ℝ, y.1 ∉ V → (y ∈ αA.image ↔ y ∈ (H.tangle hα.isVertical).image) ∧
        (y ∈ αB.image ↔ y ∈ (H.tangle hα.isVertical).image) := by
  obtain ⟨H, B, hB0, hBV, hreg, hcross, hends⟩ := Tangle.exists_boxedCrossing (o := o) hα hx hV
  obtain ⟨αA, αB, hA, hB, htriple⟩ :=
    exists_smoothings B.isChart B.isColumn_outside (B.agreesInColumn α.state)
  obtain ⟨hrA, hcA⟩ := B.regular_of_agreesInColumn hreg isFlatModel_smoothing.1 hA
  obtain ⟨hrB, hcB⟩ := B.regular_of_agreesInColumn hreg isFlatModel_smoothing.2 hB
  rw [hB0, hcross] at hcA hcB
  have hE : StatedTangle.statedEnds ⟨H.tangle hα.isVertical, α.state⟩ = α.statedEnds :=
    congrArg range (funext fun e => Prod.ext (hends e) rfl)
  have hoff : ∀ (γ : StatedTangle F) (S' : Set (EuclideanSpace ℝ (Fin 3))),
      AgreesInColumn (B.chart ∘ planePoint) modelBox (1 / 2) (1 / 2) B.outside
        (StatedTangle.statedEnds ⟨H.tangle hα.isVertical, α.state⟩) S' ∅ γ →
      ∀ y : F × ℝ, y.1 ∉ V → (y ∈ γ.image ↔ y ∈ (H.tangle hα.isVertical).image) := by
    intro γ S' hγ y hy
    have key : ∀ S'' z, z ∈ columnPiece (B.chart ∘ planePoint) (1 / 2) (1 / 2) S'' →
        z.proj.1 ∈ V := by
      rintro S'' _ ⟨p, -, rfl⟩
      exact hBV (mem_range_self _)
    constructor <;> rintro ⟨z, hz, rfl⟩
    · rcases hγ.1.subset hz with h | h
      exacts [⟨z, h.1, rfl⟩, absurd (key _ z h) hy]
    · refine ⟨z, hγ.1.symm.subset (.inl ⟨hz, fun h => hy (key _ z h)⟩), rfl⟩
  have hAE : αA.statedEnds = α.statedEnds := (hA.2.trans (by simp [columnEnds])).trans hE
  have hBE : αB.statedEnds = α.statedEnds := (hB.2.trans (by simp [columnEnds])).trans hE
  exact ⟨H, αA, αB, htriple, hE, hrA, hrB, hcA, hcB, hAE, hBE,
    fun y hy => ⟨hoff αA _ hA y hy, hoff αB _ hB y hy⟩⟩

/-- A crossing of a stated tangle with regular shadow is resolved: up to isotopy the tangle is the
first member of a Kauffman triple whose other two have regular shadows without that crossing and
the same signed ends. -/
theorem exists_resolution (o : ManifoldOrientation (𝓡∂ 2) F) {α : StatedTangle F}
    (hα : α.toTangle.IsRegular) {x : F} (hx : x ∈ α.shadowCrossings) :
    ∃ α' αA αB : StatedTangle F, α.IsIsotopic α' ∧ IsStatedKauffmanTriple o α' αA αB ∧
      α'.statedEnds = α.statedEnds ∧
      αA.toTangle.IsRegular ∧ αB.toTangle.IsRegular ∧
      αA.shadowCrossings = α.shadowCrossings \ {x} ∧
      αB.shadowCrossings = α.shadowCrossings \ {x} ∧
      αA.statedEnds = α'.statedEnds ∧ αB.statedEnds = α'.statedEnds := by
  obtain ⟨H, αA, αB, ht, hE, hrA, hrB, hcA, hcB, hEA, hEB, -⟩ :=
    exists_resolution_off o hα hx univ_mem
  exact ⟨⟨H.tangle hα.isVertical, α.state⟩, αA, αB, H.isIsotopic α hα.isVertical, ht, hE, hrA,
    hrB, hcA, hcB, hEA.trans hE.symm, hEB.trans hE.symm⟩

end Canon.Skein

end
