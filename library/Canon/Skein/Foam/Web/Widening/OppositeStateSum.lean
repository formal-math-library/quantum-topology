import Canon.Skein.Foam.Web
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

open Set Metric LaurentPolynomial
open scoped Manifold ContDiff

namespace Kuperberg.OppositeStateSum

open LabeledManifoldGraph LabeledManifoldGraph.WithCrossings

/-- The basis `(1, i)` of `ℂ` over `ℝ`, indexed by `Fin (finrank ℝ ℂ)`.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9; pdf p. 8.

Catalogue: qt-def-sl-3-state-sum-bracket-of-a-link-diagram. -/
noncomputable def planeBasis : Module.Basis (Fin (Module.finrank ℝ ℂ)) ℝ ℂ :=
  Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)

/-- The basis `planeBasis` is `(1, i)`.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9; pdf p. 8.

Catalogue: qt-def-sl-3-state-sum-bracket-of-a-link-diagram. -/
theorem planeBasis_apply (i : Fin (Module.finrank ℝ ℂ)) :
    planeBasis i = if (i : ℕ) = 0 then 1 else Complex.I := by
  obtain ⟨n, hn⟩ := i
  have hn' : n < 2 := by rwa [Complex.finrank_real_complex] at hn
  interval_cases n <;> simp [planeBasis]

/-- The standard (counterclockwise) orientation of the plane, the source's: that of `(1, i)` at
every point.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9; pdf p. 8.
Catalogue: qt-def-sl-3-state-sum-bracket-of-a-link-diagram. -/
noncomputable def standardOrientation : ManifoldOrientation 𝓘(ℝ, ℂ) ℂ where
  toFun _ := planeBasis.orientation
  eventually_det_pos _ := Filter.Eventually.of_forall fun y b b' hb hb' => by
    rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, mfderiv_id]
    exact (Module.Basis.orientation_eq_iff_det_pos b b').1 (hb.trans hb'.symm)

/-- The opposite (clockwise) orientation of the plane: that of `(1, -i)` at every point.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9; pdf p. 8.
Catalogue: qt-def-sl-3-state-sum-bracket-of-a-link-diagram. -/
noncomputable def oppositeOrientation : ManifoldOrientation 𝓘(ℝ, ℂ) ℂ where
  toFun _ := -planeBasis.orientation
  eventually_det_pos _ := Filter.Eventually.of_forall fun y b b' hb hb' => by
    rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, mfderiv_id]
    exact (Module.Basis.orientation_eq_iff_det_pos b b').1 (hb.trans hb'.symm)

/-- The dropped assumption fails: the opposite orientation is not the standard one.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9; pdf p. 8.
Catalogue: qt-def-sl-3-state-sum-bracket-of-a-link-diagram. -/
theorem oppositeOrientation_ne_standard : oppositeOrientation ≠ standardOrientation := by
  intro h
  have h0 := congrFun (congrArg ManifoldOrientation.toFun h) 0
  exact Module.Ray.ne_neg_self planeBasis.orientation h0.symm

/-- The identity is a disc positive for the standard orientation.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9; pdf p. 8.

Catalogue: qt-def-sl-3-state-sum-bracket-of-a-link-diagram. -/
theorem isOrientedEmbeddedDisc_id : IsOrientedEmbeddedDisc standardOrientation id :=
  ⟨Manifold.IsSmoothEmbedding.id, fun _ => ⟨planeBasis, rfl, fun i => by
    rw [planeBasis_apply, mfderiv_id]; split_ifs <;> rfl⟩⟩

/-- The manifold derivative of complex conjugation is conjugation.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9; pdf p. 8.

Catalogue: qt-def-sl-3-state-sum-bracket-of-a-link-diagram. -/
theorem mfderiv_conj_apply (z a : ℂ) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Complex.conjCLE : ℂ → ℂ) z a : ℂ) = (starRingEnd ℂ) a := by
  rw [mfderiv_eq_fderiv, Complex.conjCLE.fderiv]
  rfl

/-- Complex conjugation is a smooth embedding of the plane.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9; pdf p. 8.

Catalogue: qt-def-sl-3-state-sum-bracket-of-a-link-diagram. -/
theorem isSmoothEmbedding_conj :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Complex.conjCLE : ℂ → ℂ) := by
  let e : ℂ ≃ₜ ℂ := Complex.conjCLE.toHomeomorph
  have he : ∀ z, e z = (starRingEnd ℂ) z := fun z => rfl
  have hes : ∀ z, e.symm z = (starRingEnd ℂ) z := fun z => by
    apply e.injective; rw [e.apply_symm_apply, he, Complex.conj_conj]
  refine ⟨Manifold.IsImmersionOfComplement.isImmersion (F := PUnit.{1}) fun x => ?_, ?_⟩
  · refine Manifold.IsImmersionAtOfComplement.mk_of_charts (.prodUnique ℝ ℂ PUnit.{1})
      e.toOpenPartialHomeomorph (chartAt ℂ ((starRingEnd ℂ) x)) (by simp) (by simp) ?_
      (IsManifold.chart_mem_maximalAtlas _) (by simp [chartAt_self_eq]) ?_
    · rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn, contMDiffOn_iff_contDiffOn,
        contMDiffOn_iff_contDiffOn]
      refine ⟨?_, ?_⟩
      · exact (Complex.conjCLE.contDiff.contDiffOn).congr fun z _ => he z
      · exact (Complex.conjCLE.contDiff.contDiffOn).congr fun z _ => hes z
    · intro z _
      simp [hes, chartAt_self_eq]
  · exact e.isEmbedding

/-- The basis `(1, -i)`: `planeBasis` with its second vector negated.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9; pdf p. 8.

Catalogue: qt-def-sl-3-state-sum-bracket-of-a-link-diagram. -/
theorem conjBasis_apply (i : Fin (Module.finrank ℝ ℂ)) :
    planeBasis.unitsSMul (Function.update 1 (finCongr Complex.finrank_real_complex.symm 1) (-1)) i
      = if (i : ℕ) = 0 then 1 else -Complex.I := by
  rw [Module.Basis.unitsSMul_apply, planeBasis_apply]
  obtain ⟨n, hn⟩ := i
  have hn' : n < 2 := by rwa [Complex.finrank_real_complex] at hn
  interval_cases n
  · simp [Function.update, Fin.ext_iff]
  · simp [Function.update, Fin.ext_iff]

/-- The named instance that the source excludes: complex conjugation is a disc positive for the
opposite orientation (its frame `(1, -i)` is clockwise).
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9; pdf p. 8.
Catalogue: qt-def-sl-3-state-sum-bracket-of-a-link-diagram. -/
theorem isOrientedEmbeddedDisc_conj : IsOrientedEmbeddedDisc oppositeOrientation (Complex.conjCLE : ℂ → ℂ) :=
  ⟨isSmoothEmbedding_conj, fun z => ⟨planeBasis.unitsSMul
      (Function.update 1 (finCongr Complex.finrank_real_complex.symm 1) (-1)),
    Module.Basis.orientation_neg_single _ _, fun i => by
      rw [conjBasis_apply, mfderiv_conj_apply, mfderiv_conj_apply]
      by_cases hi : (i : ℕ) = 0 <;> simp [hi]⟩⟩

/-- Complex conjugation is not a disc positive for the standard orientation.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9; pdf p. 8.
Catalogue: qt-def-sl-3-state-sum-bracket-of-a-link-diagram. -/
theorem not_isPositiveDisc_conj_standard :
    ¬ IsOrientedEmbeddedDisc standardOrientation (Complex.conjCLE : ℂ → ℂ) := by
  rintro ⟨-, h⟩
  obtain ⟨b, hb, hbi⟩ := h 0
  have hbe : b = planeBasis.unitsSMul
      (Function.update 1 (finCongr Complex.finrank_real_complex.symm 1) (-1)) := by
    refine Module.Basis.eq_of_apply_eq fun i => ?_
    rw [hbi i, conjBasis_apply, mfderiv_conj_apply, mfderiv_conj_apply]
    by_cases hi : (i : ℕ) = 0 <;> simp [hi]
  rw [hbe, Module.Basis.orientation_neg_single] at hb
  exact Module.Ray.ne_neg_self planeBasis.orientation hb.symm

/-- Conjugation maps a subset of the plane closed under conjugation onto itself.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9; pdf p. 8.

Catalogue: qt-def-sl-3-state-sum-bracket-of-a-link-diagram. -/
theorem conj_image_eq {S : Set ℂ} (hS : ∀ z, (starRingEnd ℂ) z ∈ S ↔ z ∈ S) :
    (Complex.conjCLE : ℂ → ℂ) '' S = S := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (hS z).2 hz
  · intro hy
    exact ⟨(starRingEnd ℂ) y, (hS y).2 hy, Complex.conj_conj y⟩

/-- Conjugation preserves the unit open disc, circle and closed disc about 0.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9; pdf p. 8.

Catalogue: qt-def-sl-3-state-sum-bracket-of-a-link-diagram. -/
theorem conj_image_discs :
    (Complex.conjCLE : ℂ → ℂ) '' ball 0 1 = ball 0 1 ∧
      (Complex.conjCLE : ℂ → ℂ) '' sphere 0 1 = sphere 0 1 ∧
      (Complex.conjCLE : ℂ → ℂ) '' closedBall 0 1 = closedBall 0 1 :=
  ⟨conj_image_eq fun z => by simp, conj_image_eq fun z => by simp,
    conj_image_eq fun z => by simp⟩

/-- In the frame of conjugation a pair of vectors has the opposite sign to the one it has in the
frame of the identity.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9; pdf p. 8.

Catalogue: qt-def-sl-3-state-sum-bracket-of-a-link-diagram. -/
theorem frameSign_conj_iff (x v w : ℂ) (ε : SignType) :
    FrameSign 𝓘(ℝ, ℂ) (Complex.conjCLE : ℂ → ℂ) x v w (-ε) ↔ FrameSign 𝓘(ℝ, ℂ) id x v w ε := by
  have key : ∀ a b : ℂ, ((starRingEnd ℂ) a).re * ((starRingEnd ℂ) b).im -
      ((starRingEnd ℂ) a).im * ((starRingEnd ℂ) b).re = -(a.re * b.im - a.im * b.re) := by
    intro a b
    simp only [Complex.conj_re, Complex.conj_im]
    ring
  constructor
  · rintro ⟨z, (a : ℂ), (b : ℂ), hz, ha, hb, hs⟩
    refine ⟨(starRingEnd ℂ) z, (starRingEnd ℂ) a, (starRingEnd ℂ) b, hz, ?_, ?_, ?_⟩
    · rw [mfderiv_id, ← ha]; exact (mfderiv_conj_apply z a).symm
    · rw [mfderiv_id, ← hb]; exact (mfderiv_conj_apply z b).symm
    · exact (congrArg SignType.sign (key a b)).trans (by rw [Left.sign_neg, hs, neg_neg])
  · rintro ⟨z, (a : ℂ), (b : ℂ), hz, ha, hb, hs⟩
    refine ⟨(starRingEnd ℂ) z, (starRingEnd ℂ) a, (starRingEnd ℂ) b, ?_, ?_, ?_, ?_⟩
    · simpa using hz
    · rw [← ha, mfderiv_id]; exact (mfderiv_conj_apply _ _).trans (Complex.conj_conj a)
    · rw [← hb, mfderiv_id]; exact (mfderiv_conj_apply _ _).trans (Complex.conj_conj b)
    · exact (congrArg SignType.sign (key a b)).trans (by rw [Left.sign_neg, hs])

/-- Read by conjugation, a crossing has the opposite sign to the one it has read by the identity.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9; pdf p. 8.

Catalogue: qt-def-sl-3-state-sum-bracket-of-a-link-diagram. -/
theorem crossingSign_conj_iff (D : PlaneDiagram) (s : SignType) :
    CrossingSign (Complex.conjCLE : ℂ → ℂ) D (-s) ↔ CrossingSign id D s := by
  simp only [CrossingSign, frameSign_conj_iff, image_id, (conj_image_discs).2.2]

/-- `IsFlattening` evaluated at the excluded instance: in the opposite orientation, with the disc
of conjugation, `D'` is the `!f`-flattening of a crossing of sign `-s` of `D` exactly when, in the
standard orientation with the identity disc, it is the `f`-flattening of a crossing of sign `s`:
for a crossing in the unit disc, read by these two discs, the sign is reversed and the two
flattening indices are exchanged (the mirror).
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9; pdf p. 8.

Catalogue: qt-def-sl-3-state-sum-bracket-of-a-link-diagram. -/
theorem isFlattening_opposite_conj_iff (D D' : PlaneDiagram) (s : SignType) (f : Bool) :
    IsFlattening oppositeOrientation (Complex.conjCLE : ℂ → ℂ) D D' (-s) (!f) ↔
      IsFlattening standardOrientation id D D' s f := by
  obtain ⟨hb, hs, hc⟩ := conj_image_discs
  have hx := crossingSign_conj_iff D s
  simp only [IsFlattening, AgreeOffDisc, RimTransverse, IsBlob, IsArcs, image_id, hb, hs, hc,
    isOrientedEmbeddedDisc_conj, isOrientedEmbeddedDisc_id, true_and]
  rw [hx]
  cases s <;> cases f <;> simp

/-- Mirroring the weights of the print turns them by `q ↦ q⁻¹`: the weight
of the `!f`-flattening of a crossing of sign `-s` is the inverted weight of the `f`-flattening of a
crossing of sign `s` (`s = ±1`).
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 10; pdf p. 8.
Catalogue: qt-def-sl-3-state-sum-bracket-of-a-link-diagram. -/
theorem flatteningWeight_mirror {s : SignType} (hs : s = 1 ∨ s = -1) (f : Bool) :
    flatteningWeight (-s) (!f) = invert (flatteningWeight s f) := by
  rcases hs with rfl | rfl <;> cases f <;> simp [flatteningWeight]

/-- The state sum evaluated at the excluded instance: a crossing of `D` of sign `s` whose standard
flattenings (by the identity disc) `D₀`, `D₁` have state sums `p₀`, `p₁` in the opposite
orientation expands there, by the disc of conjugation, as the mirror of the printed expansion:
`⟨D⟩ = b̄₁ ⟨D₁⟩ + b̄₀ ⟨D₀⟩`, `b̄_f` the weight `b_f` turned by `q ↦ q⁻¹`.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 10; pdf p. 8.
Catalogue: qt-def-sl-3-state-sum-bracket-of-a-link-diagram. -/
theorem hasStateSum_opposite {D D₀ D₁ : PlaneDiagram} {s : SignType}
    {p₀ p₁ : LaurentPolynomial ℤ} (h₀ : IsFlattening standardOrientation id D D₀ s false)
    (h₁ : IsFlattening standardOrientation id D D₁ s true)
    (hp₀ : HasStateSum oppositeOrientation D₀ p₀) (hp₁ : HasStateSum oppositeOrientation D₁ p₁) :
    HasStateSum oppositeOrientation D
      (invert (flatteningWeight s true) * p₁ + invert (flatteningWeight s false) * p₀) := by
  have hs : s = 1 ∨ s = -1 := h₀.2.2.2.2.2.1
  have e₁ := (isFlattening_opposite_conj_iff D D₁ s true).2 h₁
  have e₀ := (isFlattening_opposite_conj_iff D D₀ s false).2 h₀
  have h := HasStateSum.flatten (Complex.conjCLE : ℂ → ℂ) (-s) e₁ e₀ hp₁ hp₀
  rwa [← flatteningWeight_mirror hs true, ← flatteningWeight_mirror hs false]

/-- The empty diagram of the plane.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 7; pdf p. 8.

Catalogue: qt-def-sl-3-state-sum-bracket-of-a-link-diagram. -/
noncomputable def emptyDiagram : PlaneDiagram where
  V := ∅
  finite_V := finite_empty
  nE := 0
  nC := 0
  edge := Fin.elim0
  loop := Fin.elim0
  contMDiffOn_edge i := i.elim0
  mfderivWithin_edge_ne_zero i := i.elim0
  contMDiff_loop j := j.elim0
  mfderiv_loop_ne_zero j := j.elim0
  periodic_loop j := j.elim0
  edge_end_mem i := i.elim0
  cell_notMem := by rintro (i | i) <;> exact i.elim0
  cell_inj := by rintro (i | i) <;> exact i.elim0
  valence_ne_two _ hv := False.elim hv
  valence_ext _ hv := False.elim hv
  label c _ := Sum.elim (fun i => i.elim0) (fun i => i.elim0) c
  involutive := by intro x; cases x <;> rfl
  label_not := by rintro (i | i) <;> exact i.elim0
  X := ∅
  X_subset := empty_subset _
  over _ := false
  card_strand _ hx := False.elim hx
  opposite p := p.1.elim0
  transverse p := p.1.elim0

/-- The declaration holds at the excluded instance, a closed term: the empty diagram has state sum
`1` in the opposite orientation. Degenerate: a closed web has no crossing, and its state sum does
not read the orientation.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 10; pdf p. 8.
Catalogue: qt-def-sl-3-state-sum-bracket-of-a-link-diagram. -/
theorem emptyDiagram_hasStateSum_opposite : HasStateSum oppositeOrientation emptyDiagram 1 := by
  have hc : IsClosedWeb emptyDiagram := by
    refine ⟨⟨empty_inter _, ?_, fun p => p.1.elim0, fun v hv => False.elim hv.1⟩, rfl⟩
    rintro (i | i) <;> exact i.elim0
  exact .web (.empty hc rfl rfl)

end Kuperberg.OppositeStateSum
