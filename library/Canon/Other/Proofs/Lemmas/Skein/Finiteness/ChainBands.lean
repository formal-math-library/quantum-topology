import Canon.Other.Proofs.Lemmas.Skein.Finiteness.ModelBands

/-!
# Bands joining neighbouring squares of a middle disc

Two ends at one vertex with no direction of a third end between them are joined by a band that runs
along the circle from the square of the first to that of the second. It meets the squares only at
its ends, and neither the bands of the edges nor the bands of other neighbours.
-/

noncomputable section

open scoped Real Manifold ContDiff Topology
open Set Filter

namespace Canon.Skein

open BandModel (Plane IsPositivePatch startCutoff startCutoff_of_le startCutoff_of_ge area)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M}

namespace GraphModel

variable (Γ : GraphModel o)

/-- Two ends at one vertex, the second next to the first in increasing direction. -/
structure IsNeighbour (a b : Γ.Edge × Bool) : Prop where
  endPoint_eq : Γ.endPoint a = Γ.endPoint b
  lt : Γ.portAngle a < Γ.portAngle b
  next : ∀ c, Γ.endPoint c = Γ.endPoint a → Γ.portAngle a < Γ.portAngle c →
    Γ.portAngle b ≤ Γ.portAngle c

/-- The length of the band between the squares of two ends. -/
def chainLength (a b : Γ.Edge × Bool) : ℝ := (Γ.portAngle b - Γ.portAngle a) / Γ.portScale - 2

/-- The factor by which the band between two squares shrinks towards the centre near its ends. -/
def chainShrink (l t : ℝ) : ℝ :=
  1 - startCutoff t * (1 - Real.cos (Γ.portScale * (1 + t))) -
    startCutoff (l - t) * (1 - Real.cos (Γ.portScale * (1 + (l - t))))

/-- The band between two squares in the coordinates of their disc. -/
def chainCoord (a b : Γ.Edge × Bool) (p : Plane) : Plane :=
  polarPlane ((1 - p 1 / 20) / Γ.chainShrink (Γ.chainLength a b) (p 0))
    (Γ.portAngle a + Γ.portScale * (1 + p 0))

/-- The band between the squares of two ends. -/
def chainBand (a b : Γ.Edge × Bool) : Plane → Γ.middleSurface :=
  Γ.pieceAt (.inl (Γ.endPoint a)) ∘ Γ.chainCoord a b

variable {Γ} {a b : Γ.Edge × Bool}

/-- The band between neighbours is long. -/
lemma IsNeighbour.six_lt_length (h : Γ.IsNeighbour a b) : 6 < Γ.chainLength a b := by
  have := Γ.portAngle_add_lt_portAngle h.lt h.endPoint_eq
  rw [chainLength, lt_sub_iff_add_lt, lt_div_iff₀ Γ.portScale_pos]
  linarith

/-- The direction of the last square of a band between neighbours. -/
lemma portAngle_add_chainLength (a b : Γ.Edge × Bool) :
    Γ.portAngle a + Γ.portScale * (Γ.chainLength a b + 2) = Γ.portAngle b := by
  rw [chainLength, sub_add_cancel, mul_div_cancel₀ _ Γ.portScale_pos.ne']
  ring

/-- The shrinking factor is close to one. -/
lemma lt_chainShrink {l t : ℝ} (hl : 2 ≤ l) (ht : -(1 / 2) < t) (ht' : t < l + 1 / 2) :
    49 / 50 < Γ.chainShrink l t := by
  have key : ∀ u : ℝ, -(1 / 2) < u → startCutoff u * (1 - Real.cos (Γ.portScale * (1 + u))) <
      1 / 50 := by
    intro u hu
    by_cases h : 3 / 4 ≤ u
    · rw [startCutoff_of_ge h]; norm_num
    · have hk := Γ.portScale_pos
      have hc := Γ.lt_cos_of_abs_lt (ψ := Γ.portScale * (1 + u))
        (by rw [abs_of_pos (by nlinarith)]; nlinarith)
      have h0 : 0 ≤ startCutoff u := Real.smoothTransition.nonneg _
      have h1 : startCutoff u ≤ 1 := Real.smoothTransition.le_one _
      nlinarith [Real.cos_le_one (Γ.portScale * (1 + u))]
  by_cases h : 3 / 4 ≤ t
  · have := key (l - t) (by linarith)
    simp only [chainShrink, startCutoff_of_ge h, zero_mul, sub_zero]
    linarith
  · have := key t ht
    simp only [chainShrink, startCutoff_of_ge (show 3 / 4 ≤ l - t by linarith), zero_mul, sub_zero]
    linarith

/-- The polar coordinates of a point of a band between neighbours. -/
lemma IsNeighbour.chain_bounds (h : Γ.IsNeighbour a b) {p : Plane}
    (hp : p ∈ BandModel.bandBox (Γ.chainLength a b)) :
    0 < (1 - p 1 / 20) / Γ.chainShrink (Γ.chainLength a b) (p 0) ∧
      (1 - p 1 / 20) / Γ.chainShrink (Γ.chainLength a b) (p 0) < 5 / 2 ∧
      Γ.portAngle a + Γ.portScale / 2 < Γ.portAngle a + Γ.portScale * (1 + p 0) ∧
      Γ.portAngle a + Γ.portScale * (1 + p 0) < Γ.portAngle b - Γ.portScale / 2 := by
  obtain ⟨h0, h0', h1⟩ := hp
  obtain ⟨l1, l1'⟩ := abs_lt.1 h1
  have hD := lt_chainShrink (Γ := Γ) (by linarith [h.six_lt_length]) h0 h0'
  have := portAngle_add_chainLength a b
  have hk := Γ.portScale_pos
  refine ⟨div_pos (by linarith) (by linarith), ?_, by nlinarith, by nlinarith⟩
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- The directions of a band between neighbours lie in the window of directions. -/
lemma IsNeighbour.chain_mem_window (h : Γ.IsNeighbour a b) {p : Plane}
    (hp : p ∈ BandModel.bandBox (Γ.chainLength a b)) :
    Γ.portAngle a + Γ.portScale * (1 + p 0) ∈
      Ico (-(4 * Γ.portScale)) (-(4 * Γ.portScale) + 2 * π) := by
  obtain ⟨-, -, h1, h2⟩ := h.chain_bounds hp
  obtain ⟨h3, -⟩ := Γ.portAngle_mem a
  have := Γ.portAngle_add_lt b
  have := Γ.portScale_pos
  constructor <;> linarith

/-- A band between neighbours lies in their disc. -/
lemma IsNeighbour.chainCoord_mem (h : Γ.IsNeighbour a b) {p : Plane}
    (hp : p ∈ BandModel.bandBox (Γ.chainLength a b)) :
    Γ.chainCoord a b p ∈ Γ.middleDomain (.inl (Γ.endPoint a)) := by
  obtain ⟨h1, h2, -⟩ := h.chain_bounds hp
  show _ ∈ Metric.ball (0 : Plane) (5 / 2)
  rwa [mem_ball_zero_iff, chainCoord, norm_polarPlane h1.le]

/-- A band between neighbours meets a sector only at one of its two ends, and at which
parameters. -/
lemma IsNeighbour.sector_eq (h : Γ.IsNeighbour a b) {c : Γ.Edge × Bool}
    (hv : Γ.endPoint c = Γ.endPoint a) {p : Plane}
    (hp : p ∈ BandModel.bandBox (Γ.chainLength a b)) {X ψ : ℝ} (hX : 0 < X)
    (hψ : |ψ| ≤ Γ.portScale) (heq : Γ.chainCoord a b p = sectorPoint (Γ.portAngle c) X ψ) :
    (c = a ∧ Γ.portScale * (1 + p 0) = ψ) ∨
      (c = b ∧ Γ.portScale * (1 + (Γ.chainLength a b - p 0)) = -ψ) := by
  have hk := Γ.portScale_pos
  have hψ4 : |ψ| ≤ 4 * Γ.portScale := by linarith
  have hc : 0 < Real.cos ψ := by linarith [Γ.lt_cos_of_abs_lt hψ4]
  obtain ⟨hr, -, hlo, hhi⟩ := h.chain_bounds hp
  obtain ⟨-, hφ⟩ := polarPlane_inj hr (div_pos hX hc) (h.chain_mem_window hp)
    (Γ.mem_window c hψ4) heq
  obtain ⟨l1, l2⟩ := abs_le.1 hψ
  rcases le_or_gt (Γ.portAngle c) (Γ.portAngle a) with hca | hca
  · rcases hca.lt_or_eq with hlt | heq'
    · linarith [Γ.portAngle_add_lt_portAngle hlt hv]
    · exact .inl ⟨Γ.eq_of_portAngle_eq hv heq', by linarith⟩
  · rcases (h.next c hv hca).lt_or_eq with hlt | heq'
    · linarith [Γ.portAngle_add_lt_portAngle hlt (h.endPoint_eq.symm.trans hv.symm)]
    · refine .inr ⟨Γ.eq_of_portAngle_eq (hv.trans h.endPoint_eq) heq'.symm, ?_⟩
      have := portAngle_add_chainLength a b
      linarith

/-- A band between neighbours meets the squares only at its ends. -/
lemma IsNeighbour.chainBand_square (h : Γ.IsNeighbour a b) {c : Γ.Edge × Bool} {p q : Plane}
    (hp : p ∈ BandModel.bandBox (Γ.chainLength a b)) (hq : q ∈ BandModel.vertexSquare)
    (heq : Γ.chainBand a b p = Γ.endSquare c q) :
    (p 0 ≤ 0 ∧ c = a) ∨ (Γ.chainLength a b ≤ p 0 ∧ c = b) := by
  have hq' : q ∈ BandModel.vertexBox := fun i => (hq i).trans_lt (by norm_num)
  rcases Γ.glued_of_pieceAt_eq (h.chainCoord_mem hp) (Γ.squareCoord_mem c hq') heq with
    ⟨hv, hcq⟩ | ⟨e, s, he, -⟩ | ⟨e, s, he, -⟩
  · obtain ⟨h0, -, -⟩ := Γ.squareCoord_bounds hq'
    have hk := Γ.portScale_pos
    obtain ⟨l1, l2⟩ := abs_le.1 (hq 1)
    rcases h.sector_eq (Sum.inl.inj hv).symm hp (by linarith)
      (by rw [abs_mul, abs_of_pos hk]; nlinarith [abs_le.2 ⟨l1, l2⟩]) hcq with ⟨hc, he⟩ | ⟨hc, he⟩
    · exact .inl ⟨by nlinarith, hc⟩
    · exact .inr ⟨by nlinarith, hc⟩
  · exact absurd he (by simp)
  · exact absurd he (by simp)

/-- A band between neighbours meets no band of an edge. -/
lemma IsNeighbour.chainBand_ne_edgeBand (h : Γ.IsNeighbour a b) {e : Γ.Edge} {p q : Plane}
    (hp : p ∈ BandModel.bandBox (Γ.chainLength a b)) (hq : q ∈ BandModel.bandBox 58) :
    Γ.chainBand a b p ≠ Γ.edgeBand e q := by
  intro heq
  obtain ⟨s, hv, -, hc⟩ := Γ.exists_of_edgeBand_eq_pieceAt hq (h.chainCoord_mem hp) heq.symm
  obtain ⟨l, l', -⟩ := Γ.edgeBand_bounds hq
  have hψ := Γ.abs_radial_lt hq s
  obtain ⟨h1, h2⟩ := abs_lt.1 hψ
  have hk := Γ.portScale_pos
  rcases h.sector_eq hv.symm hp (by cases s <;> simp [endSign] <;> linarith)
    (by linarith) hc with ⟨-, he⟩ | ⟨-, he⟩ <;> nlinarith [hp.1, hp.2.1]

/-- Equal points of bands between neighbours have the same ends and parameters. -/
lemma IsNeighbour.eq_of_chainBand_eq (h : Γ.IsNeighbour a b) {a' b' : Γ.Edge × Bool}
    (h' : Γ.IsNeighbour a' b') {p q : Plane} (hp : p ∈ BandModel.bandBox (Γ.chainLength a b))
    (hq : q ∈ BandModel.bandBox (Γ.chainLength a' b'))
    (heq : Γ.chainBand a b p = Γ.chainBand a' b' q) : a = a' ∧ p = q := by
  rcases Γ.glued_of_pieceAt_eq (h.chainCoord_mem hp) (h'.chainCoord_mem hq) heq with
    ⟨hv, hc⟩ | ⟨e, s, he, -⟩ | ⟨e, s, he, -⟩
  · have hv := Sum.inl.inj hv
    obtain ⟨hr, -, hlo, hhi⟩ := h.chain_bounds hp
    obtain ⟨hr', -, hlo', hhi'⟩ := h'.chain_bounds hq
    obtain ⟨hR, hφ⟩ := polarPlane_inj hr hr' (h.chain_mem_window hp) (h'.chain_mem_window hq) hc
    have hk := Γ.portScale_pos
    obtain rfl : a = a' := by
      rcases lt_trichotomy (Γ.portAngle a) (Γ.portAngle a') with hlt | heq' | hlt
      · linarith [h.next a' hv.symm hlt]
      · exact Γ.eq_of_portAngle_eq hv heq'
      · linarith [h'.next a hv hlt]
    obtain rfl : b = b' := Γ.eq_of_portAngle_eq (h.endPoint_eq.symm.trans h'.endPoint_eq)
      (le_antisymm (h.next b' h'.endPoint_eq.symm h'.lt) (h'.next b h.endPoint_eq.symm h.lt))
    have h0 : p 0 = q 0 := by simpa [hk.ne'] using hφ
    have hD : 0 < Γ.chainShrink (Γ.chainLength a b) (q 0) := by
      linarith [lt_chainShrink (Γ := Γ) (by linarith [h.six_lt_length]) hq.1 hq.2.1]
    rw [h0, div_left_inj' hD.ne'] at hR
    refine ⟨rfl, ?_⟩
    ext i
    fin_cases i
    · exact h0
    · simpa using hR
  · exact absurd he (by simp)
  · exact absurd he (by simp)

/-- A band between neighbours is a positive patch. -/
lemma IsNeighbour.isPositivePatch_chainBand (h : Γ.IsNeighbour a b) :
    IsPositivePatch Γ.middleOrientation (BandModel.bandBox (Γ.chainLength a b))
      (Γ.chainBand a b) := by
  have main : ∀ p ∈ BandModel.bandBox (Γ.chainLength a b), ContDiffAt ℝ ∞ (Γ.chainCoord a b) p ∧
      0 < LinearMap.det (fderiv ℝ (Γ.chainCoord a b) p).toLinearMap := by
    intro p hp
    obtain ⟨hr, -, -⟩ := h.chain_bounds hp
    obtain ⟨h0, h0', -⟩ := hp
    have hD := lt_chainShrink (Γ := Γ) (by linarith [h.six_lt_length]) h0 h0'
    set l := Γ.chainLength a b
    set R : Plane → ℝ := fun q => (1 - q 1 / 20) / Γ.chainShrink l (q 0)
    set Φ : Plane → ℝ := fun q => Γ.portAngle a + Γ.portScale * (1 + q 0)
    have hS : ContDiffAt ℝ ∞ (fun q : Plane => Γ.chainShrink l (q 0)) p := by
      unfold chainShrink startCutoff
      have := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
      fun_prop
    have hR : ContDiffAt ℝ ∞ R p := ContDiffAt.div (by fun_prop) hS (by linarith)
    have hΦ : ContDiffAt ℝ ∞ Φ p := by fun_prop
    refine ⟨contDiffAt_polarPlane hR hΦ, ?_⟩
    have hdR := (hR.differentiableAt (by simp)).hasFDerivAt
    have hdΦ : HasFDerivAt Φ (Γ.portScale • (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ)) p :=
      ((((EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt).const_add 1).const_mul
        Γ.portScale).const_add (Γ.portAngle a)
    have hR1 : fderiv ℝ R p (EuclideanSpace.single 1 1) =
        -(1 / 20) / Γ.chainShrink l (p 0) := by
      rw [← (hdR.hasLineDerivAt _).lineDeriv]
      refine HasLineDerivAt.lineDeriv ?_
      show HasDerivAt (fun t : ℝ => R (p + t • EuclideanSpace.single 1 1)) _ 0
      simp [R]
      simpa [neg_div, div_eq_mul_inv] using
        ((((hasDerivAt_id' (0 : ℝ)).const_add (p 1)).div_const 20).const_sub 1).div_const
          (Γ.chainShrink l (p 0))
    rw [show Γ.chainCoord a b = fun q => polarPlane (R q) (Φ q) from rfl,
      det_fderiv_polarPlane hdR hdΦ]
    refine mul_pos hr ?_
    simp [area, hR1]
    have : 0 < Γ.portScale / 20 / Γ.chainShrink l (p 0) := by
      have := Γ.portScale_pos
      positivity
    field_simp at this ⊢
    linarith
  exact Γ.isPositivePatch_pieceAt_comp _ (BandModel.isOpen_bandBox _)
    (fun p hp => (main p hp).1.contDiffWithinAt) (fun _ hp => h.chainCoord_mem hp)
    (fun p hp q hq hpq => (h.eq_of_chainBand_eq h hp hq
      (congrArg (Γ.pieceAt (.inl (Γ.endPoint a))) hpq)).2)
    (fun p hp => (main p hp).2)

/-- A band between neighbours starts in the square of the first. -/
lemma IsNeighbour.chainBand_start (h : Γ.IsNeighbour a b) {p : Plane}
    (ht : p 0 < 1 / 2) :
    Γ.chainBand a b p = Γ.endSquare a (BandModel.outPort 1 (1 / 2) p) := by
  simp only [chainBand, endSquare, Function.comp_apply, chainCoord, squareCoord, sectorPoint,
    chainShrink, startCutoff_of_le ht.le,
    startCutoff_of_ge (show 3 / 4 ≤ Γ.chainLength a b - p 0 by linarith [h.six_lt_length])]
  simp [BandModel.outPort, BandModel.quarterTurn]
  ring_nf

/-- A band between neighbours ends in the square of the second. -/
lemma IsNeighbour.chainBand_end (h : Γ.IsNeighbour a b) {p : Plane}
    (ht : Γ.chainLength a b - 1 / 2 < p 0) :
    Γ.chainBand a b p = Γ.endSquare b (BandModel.inPort 3 (1 / 2) (Γ.chainLength a b) p) := by
  simp only [chainBand, endSquare, Function.comp_apply, chainCoord, squareCoord, sectorPoint,
    chainShrink, startCutoff_of_ge (show 3 / 4 ≤ p 0 by linarith [h.six_lt_length]),
    startCutoff_of_le (show Γ.chainLength a b - p 0 ≤ 1 / 2 by linarith), h.endPoint_eq]
  rw [← portAngle_add_chainLength a b]
  simp [BandModel.inPort, BandModel.quarterTurn]
  rw [show Γ.portScale * (p 0 - Γ.chainLength a b + -1) =
    -(Γ.portScale * (1 + (Γ.chainLength a b - p 0))) by ring, Real.cos_neg]
  ring_nf

end GraphModel

end Canon.Skein
