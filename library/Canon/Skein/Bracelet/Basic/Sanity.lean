import Canon.Skein.Bracelet.Basic
import Canon.Skein.Bracelet.Basic.Widening.Agreement
import Canon.Skein.Bracelet.Basic.Widening.NestedCircles
import Canon.Skein.Diagram.Taut
import Canon.Lemmas.ComplementaryLemmas.CurveDiagram.ComplexityDrop
import Canon.Lemmas.ComplementaryLemmas.CurveDiagram.Monogon
import Canon.Lemmas.SharedLemmasB.IrreducibleSupport
import Canon.Lemmas.CurveDiagram.AmbientHomotopic
import Canon.Lemmas.CurveDiagram.BentArc
import Canon.Lemmas.CurveDiagram.CrossDisc
import Canon.Lemmas.CurveDiagram.MarkedPlanesComplexity
import Canon.Lemmas.CurveDiagram.MarkedPlanesLink
import Canon.Lemmas.CurveDiagram.MonogonPicture
import Canon.Lemmas.CurveDiagram.ResolvedClass
import Canon.Lemmas.CurveDiagram.SkeinReduction
import Canon.Lemmas.CurveDiagram.TorusArc
import Canon.Lemmas.CurveDiagram.TorusLoop
import Canon.Lemmas.CurveDiagram.TrivialClass

/-!
# Tests for skein reductions, the skein algebra at `q = 1`, complexity and laminations

Most examples live on the plane `ℂ`. Without marked points: two nested circles about `0`, of
radii `1 / 2` and `2` (`BraceletNested.nestedCircles`), and the outer one alone
(`BraceletNested.outerCircle`). With the marked point `1`: the core loop round the mark, the far
loop, which does not surround it, and the kinked loop, a limaçon round the mark with one
crossing. With the marked point `2`: the monogon, a circle run once from the mark back to it.
With the marked points `0` and `1`: the unit arc from `0` to `1`, the bent arc, a parabola from
`0` to `1` which is an isotopic copy of the unit arc, the pair loop round both marks, the mark
loop round the mark `0` alone, and the lasso, the unit circle run once as an arc from the mark
`1` back to it, round the mark `0` (`CurveDiagram.lassoArc`). With the marked points `-2`, `0`
and `1`: the left
arc from `-2` to `0`, the right arc from `0` to `1`, and the round loop round `0` and `1`, which
crosses the left arc. With the marked points `1`, `-1`, `i` and `-i`: the crossed arcs, the two
diameters of the unit disc (`CurveDiagram.crossedArcs`), and their two resolutions
(`CurveDiagram.resolvedArcs`), which join `1` to `i` and `-1` to `-i`, or `1` to `-i` and `-1` to
`i`.

The other examples live on the torus `Circle × Circle`, a compact oriented surface, which the
plane covers by `x + i y ↦ (exp (i x), exp (i y))`. The disc of radius `1` about a point `c` of
the plane is embedded in the torus, and the circle of radius `1 / 2` about `c` is the small loop
of this disc (`CurveDiagram.torusLoop`). Without marked points: the small loops of all discs.
With the marked point `(1, 1)`: the core loop, the small loop of the disc about `0`, which runs
round the mark, and the far loop, the small loop of the disc about `2`, which holds no mark
(`CurveDiagram.torusCoreLoop`, `CurveDiagram.torusFarLoop`). With the marked points `(1, 1)` and
`(-1, 1)`: the torus arc, the upper half of the circle `Circle × {1}`, which runs from the first
mark to the second (`CurveDiagram.torusArc`).
-/

namespace CurveDiagram

open Set BraceletNested
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S}

/-! ### Diagrams up to ambient isotopy -/

/-- Every diagram is ambient isotopic to itself, by the constant isotopy. -/
theorem ambientIsotopic_refl (D : CurveDiagram I S P) : D.AmbientIsotopic D :=
  ⟨fun _ ↦ Homeomorph.refl S, continuous_snd, rfl, fun _ _ _ ↦ rfl, Equiv.refl _, Equiv.refl _,
    fun c ↦ ⟨Homeomorph.refl ℝ, by
      rcases c with i | j
      · exact ⟨image_id _, fun _ ↦ Or.inl fun _ ↦ rfl, fun _ _ ↦ rfl⟩
      · exact ⟨image_id _, fun _ ↦ Or.inl fun _ ↦ rfl, fun _ _ ↦ rfl⟩⟩⟩

/-- Ambient isotopic diagrams have the same class. -/
theorem ambientClass_eq_of_ambientIsotopic {D D' : CurveDiagram I S P}
    (h : D.AmbientIsotopic D') : D.ambientClass = D'.ambientClass :=
  Quot.sound h

/-- In the plane without marked points, a translation moves a circle in its class: the circles
with the same radius are all ambient isotopic. -/
theorem ambientClass_circleLoop_translate (c c' r : ℂ) (hr : r ≠ 0) :
    (circleLoop ∅ c r hr fun _ ↦ Finset.notMem_empty _).toCurveDiagram.ambientClass =
      (circleLoop ∅ c' r hr fun _ ↦ Finset.notMem_empty _).toCurveDiagram.ambientClass := by
  refine Quot.sound ⟨fun t ↦ Homeomorph.addRight ((t : ℝ) • (c' - c)), ?_, ?_,
    fun _ x hx ↦ absurd hx (Finset.notMem_empty x), Equiv.refl _, Equiv.refl _,
    fun j ↦ ⟨Homeomorph.refl ℝ, ?_, fun _ ↦ Or.inl fun _ ↦ rfl, fun s _ ↦ ?_⟩⟩
  · change Continuous fun p : unitInterval × ℂ ↦ p.2 + (p.1 : ℝ) • (c' - c)
    fun_prop
  · ext x
    simp
  · rcases j with i | j <;> exact image_id _
  · change c + r * Complex.exp (2 * Real.pi * Complex.I * s) + ((1 : unitInterval) : ℝ) • (c' - c) =
      c' + r * Complex.exp (2 * Real.pi * Complex.I * s)
    rw [Set.Icc.coe_one, one_smul]
    ring

/-- Two different diagrams with one class: in the plane with the marks `0` and `1`, the shears
`z ↦ z + s x (1 - x) i`, with `x` the real part of `z`, fix both marks and bend the unit arc to
the parabola arc `t ↦ t + t (1 - t) i`. -/
theorem ambientClass_unitArc_eq_bentArc :
    unitArc ≠ bentArc ∧ unitArc.ambientClass = bentArc.ambientClass :=
  ⟨unitArc_ne_bentArc, Quot.sound ambientIsotopic_unitArc_bentArc⟩

/-- On a compact surface, the torus without marked points: the translations of the torus move a
small loop in its class, so the small loops of any two discs have one class. -/
theorem ambientClass_torusLoop_translate (c c' : ℂ) :
    (torusLoop ∅ c fun _ ↦ Finset.notMem_empty _).ambientClass =
      (torusLoop ∅ c' fun _ ↦ Finset.notMem_empty _).ambientClass :=
  Quot.sound (ambientIsotopic_torusLoop c c')

/-- The number of crossings tells classes apart: the core loop and the kinked loop of the
once-punctured plane are not in the same class. -/
theorem ambientClass_coreLoop_ne_kinkedLoop : coreLoop.ambientClass ≠ kinkedLoop.ambientClass :=
  fun h ↦ by
    have h1 := complexity_eq_of_ambientClass_eq h
    rw [complexity_coreLoop, complexity, cross_kinkedLoop, ncard_singleton] at h1
    have h2 := congrArg (fun p ↦ (ofLex p).1) h1
    simp at h2

/-- The number of components tells classes apart: the core loop is not in the class of the
empty diagram. -/
theorem ambientClass_coreLoop_ne_empty :
    coreLoop.ambientClass ≠ (empty 𝓘(ℝ, ℂ) ℂ {1}).ambientClass := fun h ↦ by
  have h1 := support_eq_empty_of_ambientClass_eq h
  have h2 : (2 : ℂ) ∈ coreLoop.support := by
    rw [coreLoop, mem_support_circleLoop]
    norm_num
  rw [h1] at h2
  exact h2

/-- The marked point tells classes apart: in the once-punctured plane the core loop, which runs
round the marked point, is not in the class of the far loop, which bounds a disc without marked
point. The far loop contracts in the complement of the marked point and the core loop does not,
and the end of an ambient isotopy, a homeomorphism which fixes the marked point, carries
contractible loops to contractible loops. -/
theorem ambientClass_coreLoop_ne_farLoop : coreLoop.ambientClass ≠ farLoop.ambientClass :=
  fun h ↦ by
    obtain ⟨c, hc⟩ := (exists_isTrivialComponent_iff_of_eqvGen (Quot.eqvGen_exact h)).2
      ⟨.inr (0 : Fin 1), isTrivialComponent_farLoop _⟩
    exact not_isTrivialComponent_coreLoop c hc

/-- Diagrams of one class are homotopic: the homeomorphisms of an ambient isotopy move the first
diagram through curves which avoid the marked points, up to a change of parameter at the end. -/
theorem homotopic_of_ambientClass_eq {D D' : CurveDiagram I S P}
    (h : D.ambientClass = D'.ambientClass) : D.Homotopic D' :=
  (homotopic_of_eqvGen (Quot.eqvGen_exact h)).1

/-- A class is smaller than a homotopy class: in the once-punctured plane the core loop and the
kinked loop are homotopic, a kink being pushed out of the circle, and they are not in the same
class, since an ambient isotopy keeps the crossings. -/
theorem homotopic_coreLoop_kinkedLoop_and_ambientClass_ne :
    coreLoop.Homotopic kinkedLoop ∧ coreLoop.ambientClass ≠ kinkedLoop.ambientClass :=
  ⟨homotopic_coreLoop_kinkedLoop, ambientClass_coreLoop_ne_kinkedLoop⟩

/-- On the torus with one marked point, the far loop is not in the class of the empty
diagram. -/
theorem ambientClass_torusFarLoop_ne_empty :
    torusFarLoop.ambientClass ≠
      (empty ((𝓡 1).prod (𝓡 1)) (Circle × Circle) {(1, 1)}).ambientClass := fun h ↦ by
  have h1 := support_eq_empty_of_ambientClass_eq h
  have h2 : torusLoopPath 2 0 ∈ torusFarLoop.support :=
    mem_iUnion.2 ⟨.inr (0 : Fin 1), 0, mem_univ _, rfl⟩
  rw [h1] at h2
  exact h2

/-! ### Pictures in a reduction disc -/

/-- The crossing picture meets the rim of the unit disc in the four points `1`, `i`, `-1`,
`-i`, the ends of its two diameters. -/
theorem mem_crossPicture_iff_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    z ∈ crossPicture ↔ z = 1 ∨ z = Complex.I ∨ z = -1 ∨ z = -Complex.I := by
  have h1 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at this
    linarith
  constructor
  · rintro (h | h)
    · have h2 : (z.im - 1) * (z.im + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact Or.inr (Or.inl (Complex.ext (by simp [h]) (by simp; linarith)))
      · exact Or.inr (Or.inr (Or.inr (Complex.ext (by simp [h]) (by simp; linarith))))
    · have h2 : (z.re - 1) * (z.re + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact Or.inl (Complex.ext (by simp; linarith) (by simp [h]))
      · exact Or.inr (Or.inr (Or.inl (Complex.ext (by simp; linarith) (by simp [h]))))
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inr Complex.one_im
    · exact Or.inl Complex.I_re
    · exact Or.inr (by simp)
    · exact Or.inl (by simp)

/-- Both resolution pictures pass through the four ends `1`, `i`, `-1`, `-i` of the two
diameters of the crossing picture. -/
theorem rim_subset_smoothingPicture :
    ({1, Complex.I, -1, -Complex.I} : Set ℂ) ⊆
      smoothingPicture (1 + Complex.I) ∩ smoothingPicture (1 - Complex.I) := by
  have h1 : ‖(-Complex.I : ℂ)‖ = 1 := by rw [norm_neg, Complex.norm_I]
  rintro z (rfl | rfl | rfl | rfl)
  · refine ⟨Or.inl ?_, Or.inl ?_⟩
    · rw [show (1 : ℂ) - (1 + Complex.I) = -Complex.I by ring, h1]
    · rw [show (1 : ℂ) - (1 - Complex.I) = Complex.I by ring, Complex.norm_I]
  · refine ⟨Or.inl ?_, Or.inr ?_⟩
    · rw [show Complex.I - (1 + Complex.I) = -1 by ring, norm_neg, norm_one]
    · rw [show Complex.I + (1 - Complex.I) = 1 by ring, norm_one]
  · refine ⟨Or.inr ?_, Or.inr ?_⟩
    · rw [show (-1 : ℂ) + (1 + Complex.I) = Complex.I by ring, Complex.norm_I]
    · rw [show (-1 : ℂ) + (1 - Complex.I) = -Complex.I by ring, h1]
  · refine ⟨Or.inr ?_, Or.inl ?_⟩
    · rw [show -Complex.I + (1 + Complex.I) = 1 by ring, norm_one]
    · rw [show -Complex.I - (1 - Complex.I) = -1 by ring, norm_neg, norm_one]

/-- The two resolution pictures join the four ends in pairs in the two different ways: in the
closed unit disc the picture for `1 + i` joins `1` to `i` and the picture for `1 - i` joins `1`
to `-i`, while no path in the picture for `1 + i` leads from `1` to `-i`, and none in the
picture for `1 - i` from `1` to `i`. -/
theorem smoothingPicture_pairings :
    (∃ γ : ℝ → ℂ, Continuous γ ∧
        γ '' Icc 0 1 ⊆ smoothingPicture (1 + Complex.I) ∩ Metric.closedBall 0 1 ∧
        γ 0 = 1 ∧ γ 1 = Complex.I) ∧
    (∃ γ : ℝ → ℂ, Continuous γ ∧
        γ '' Icc 0 1 ⊆ smoothingPicture (1 - Complex.I) ∩ Metric.closedBall 0 1 ∧
        γ 0 = 1 ∧ γ 1 = -Complex.I) ∧
    (¬ ∃ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 1) ∧ γ '' Icc 0 1 ⊆ smoothingPicture (1 + Complex.I) ∧
        γ 0 = 1 ∧ γ 1 = -Complex.I) ∧
    (¬ ∃ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 1) ∧ γ '' Icc 0 1 ⊆ smoothingPicture (1 - Complex.I) ∧
        γ 0 = 1 ∧ γ 1 = Complex.I) :=
  BraceletAgreement.smoothingPicture_pairings_differ

/-- The disc with centre `1` and radius `2` shows the core loop of the once-punctured plane as a
small loop round its one mark, the centre, and removing the loop leaves the empty diagram. -/
theorem replaces_coreLoop :
    coreLoop.Replaces (discChart 1 1) {0} circlePicture ∅ (empty 𝓘(ℝ, ℂ) ℂ {1}) :=
  replaces_coreLoop_empty

/-- The marks of the disc count: the disc with centre `1` and radius `2` holds the marked point
of the once-punctured plane, so that it does not show the core loop in a disc without marks. -/
theorem not_isPictureIn_coreLoop_empty :
    ¬ coreLoop.IsPictureIn (discChart 1 1) ∅ circlePicture := fun h ↦ by
  have h1 : (1 : ℂ) ∈ (↑({1} : Finset ℂ) : Set ℂ) ∩ range (discChart 1 1) := by
    rw [marks_discChart_one]
    exact ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, rfl, by simp [discChart]⟩
  rw [h.2.1] at h1
  obtain ⟨z, hz, -⟩ := h1
  exact hz

/-- The picture is all that the diagram covers in the open disc: the core loop does not show
the empty picture in the disc with centre `1` and radius `2`, so that the core loop is not the
core loop with its loop removed. -/
theorem not_replaces_coreLoop_coreLoop :
    ¬ coreLoop.Replaces (discChart 1 1) {0} circlePicture ∅ coreLoop := fun h ↦ by
  have h2 : ‖(2⁻¹ : ℂ)‖ < 1 := mem_circlePicture.1
  have h1 : (2 : ℂ) ∈ coreLoop.support ∩ discChart 1 1 '' {z | ‖(z : ℂ)‖ < 1} := by
    refine ⟨?_, ⟨2⁻¹, mem_closedBall_zero_iff.2 h2.le⟩, h2, ?_⟩
    · rw [coreLoop, mem_support_circleLoop]
      norm_num
    · change (1 : ℂ) + 2 * 1 * 2⁻¹ = 2
      norm_num
  rw [h.2.1.2.2] at h1
  obtain ⟨z, hz, -⟩ := h1
  exact hz.2

/-- The picture must be the diagram's own: the disc with centre `1` and radius `2` does not
show the far loop, which lies across its rim, as a small loop. -/
theorem not_isPictureIn_farLoop :
    ¬ farLoop.IsPictureIn (discChart 1 1) {0} circlePicture := fun h ↦ by
  have h2 : ‖(2⁻¹ : ℂ)‖ < 1 := mem_circlePicture.1
  have h1 : (2 : ℂ) ∈ discChart 1 1 ''
      {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ < 1 ∧ ↑z ∈ circlePicture} := by
    refine ⟨⟨2⁻¹, mem_closedBall_zero_iff.2 h2.le⟩, ⟨h2, mem_circlePicture.2⟩, ?_⟩
    change (1 : ℂ) + 2 * 1 * 2⁻¹ = 2
    norm_num
  rw [← h.2.2] at h1
  have h3 := h1.1
  rw [farLoop, mem_support_circleLoop] at h3
  norm_num at h3

/-- A picture lists all the marks of its disc. The disc with centre `-1` and radius `2` shows
the lasso, the unit circle run as an arc from the mark `1` back to it, as the monogon picture;
it holds the mark `1`, at the point `1` of its rim, and the mark `0`, at the point `1 / 2`.
Removing the arc in this disc leaves the empty diagram. -/
theorem replaces_lassoArc_empty :
    lassoArc.Replaces (discChart (-1) 1) {1, 2⁻¹} monogonPicture ∅ (empty 𝓘(ℝ, ℂ) ℂ {0, 1}) := by
  have he := isEmbedding_discChart (-1) one_ne_zero
  refine ⟨⟨he, marks_discChart_lasso, support_lassoArc_inter_discChart⟩,
    ⟨he, marks_discChart_lasso, ?_⟩, ?_⟩
  · rw [support_empty_eq, empty_inter]
    simp
  · rw [support_empty_eq, empty_sdiff, sdiff_eq_empty]
    exact support_lassoArc_subset

/-! ### Complexity -/

/-- The empty diagram has complexity `(0, 0)`: it is irreducible. -/
theorem isIrreducible_empty : (empty I S P).IsIrreducible :=
  complexity_empty

/-- Two nested circles in the plane without marked points have complexity `(0, 2)`: no crossing,
and two reducible components. The outer circle counts although its disc holds the inner one. -/
theorem complexity_nestedCircles : nestedCircles.complexity = toLex (0, 2) := by
  rw [complexity, cross_nestedCircles, ncard_empty, reducibleCount_nestedCircles]

/-- The complexity of the combination with two nested circles as its only term. -/
theorem complexityList_nestedCircles :
    complexityList (Finsupp.single nestedCircles.ambientClass 1) = [toLex (0, 2)] := by
  rw [complexityList_single _ one_ne_zero, complexity_nestedCircles]

/-- A single circle in the plane without marked points has complexity `(0, 1)`. -/
theorem complexityList_outerCircle :
    complexityList (Finsupp.single outerCircle.ambientClass 1) = [toLex (0, 1)] := by
  rw [complexityList_single _ one_ne_zero, complexity, cross_outerCircle, ncard_empty,
    reducibleCount_outerCircle]

/-- A multiple of the core loop of the once-punctured plane has complexity `(0, 1)`: the loop
has no crossing, and the move (P) applies to it. -/
theorem complexityList_coreLoop :
    complexityList (Finsupp.single coreLoop.ambientClass 7) = [toLex (0, 1)] := by
  rw [complexityList_single _ (by norm_num), complexity_coreLoop]

/-- The far loop of the once-punctured plane has complexity `(0, 1)`: it has no crossing, and
the move (U) applies to it. -/
theorem complexityList_farLoop :
    complexityList (Finsupp.single farLoop.ambientClass 1) = [toLex (0, 1)] := by
  rw [complexityList_single _ one_ne_zero, complexity_farLoop]

/-- The monogon has complexity `(0, 1)`: it has no crossing, and the move (M) applies to its
arc. -/
theorem complexityList_monogonArc :
    complexityList (Finsupp.single monogonArc.ambientClass 1) = [toLex (0, 1)] := by
  rw [complexityList_single _ one_ne_zero, complexity_monogonArc]

/-- The kinked loop of the once-punctured plane has one crossing: its complexity is `(1, r)`
for some `r`. -/
theorem complexityList_kinkedLoop :
    ∃ r, complexityList (Finsupp.single kinkedLoop.ambientClass 1) = [toLex (1, r)] :=
  ⟨kinkedLoop.reducibleCount, by
    rw [complexityList_single _ one_ne_zero, complexity, cross_kinkedLoop, ncard_singleton]⟩

/-- Ambient isotopic diagrams have the same complexity: one is irreducible if and only if the
other is. -/
theorem isIrreducible_iff_of_ambientIsotopic {D D' : CurveDiagram I S P}
    (h : D.AmbientIsotopic D') : D.IsIrreducible ↔ D'.IsIrreducible := by
  rw [IsIrreducible, IsIrreducible, h.complexity_eq]

/-- An irreducible diagram has no crossing. -/
theorem IsIrreducible.cross_ncard_eq_zero {D : CurveDiagram I S P} (h : D.IsIrreducible) :
    D.cross.ncard = 0 :=
  congrArg (fun p ↦ (ofLex p).1) h

/-- An irreducible diagram has no reducible component. -/
theorem IsIrreducible.not_isReducibleComponent {D : CurveDiagram I S P} (h : D.IsIrreducible)
    (c : Fin D.nA ⊕ Fin D.nL) : ¬ D.IsReducibleComponent c := fun hc ↦ by
  have h1 : D.reducibleCount = 0 := congrArg (fun p ↦ (ofLex p).2) h
  have : IsEmpty {c // D.IsReducibleComponent c} := by
    rcases Nat.card_eq_zero.1 h1 with h2 | h2
    · exact h2
    · exact absurd (inferInstance : Finite {c // D.IsReducibleComponent c})
        (not_finite_iff_infinite.2 h2)
  exact this.false ⟨c, hc⟩

/-- Irreducible diagrams are not the simple ones: the core loop of the once-punctured plane is
simple, and it is not irreducible, because it is a loop round a puncture. -/
theorem isSimple_coreLoop_not_isIrreducible : coreLoop.IsSimple ∧ ¬ coreLoop.IsIrreducible :=
  ⟨⟨cross_coreLoop, not_isTrivialComponent_coreLoop⟩, fun h ↦ by
    have h1 : coreLoop.complexity = toLex (0, 0) := h
    rw [complexity_coreLoop] at h1
    simp at h1⟩

/-- The far loop and the kinked loop are not irreducible: a loop that bounds a disc without
marks, and a loop with a crossing. -/
theorem not_isIrreducible_farLoop_kinkedLoop :
    ¬ farLoop.IsIrreducible ∧ ¬ kinkedLoop.IsIrreducible :=
  ⟨fun h ↦ by
    have h1 : farLoop.complexity = toLex (0, 0) := h
    rw [complexity_farLoop] at h1
    simp at h1, fun h ↦ by
    have h1 := IsIrreducible.cross_ncard_eq_zero h
    rw [cross_kinkedLoop, ncard_singleton] at h1
    exact one_ne_zero h1⟩

/-- On the torus with one marked point, the core loop and the far loop have complexity `(0, 1)`:
neither has a crossing, the move (P) applies to the first and the move (U) to the second. -/
theorem complexityList_torusCoreLoop_torusFarLoop :
    complexityList (Finsupp.single torusCoreLoop.ambientClass (-3)) = [toLex (0, 1)] ∧
      complexityList (Finsupp.single torusFarLoop.ambientClass 1) = [toLex (0, 1)] :=
  ⟨by rw [complexityList_single _ (by norm_num), complexity_torusCoreLoop],
    by rw [complexityList_single _ one_ne_zero, complexity_torusFarLoop]⟩

/-- On the torus with one marked point, neither the core loop nor the far loop is
irreducible. -/
theorem not_isIrreducible_torusCoreLoop_torusFarLoop :
    ¬ torusCoreLoop.IsIrreducible ∧ ¬ torusFarLoop.IsIrreducible :=
  ⟨fun h ↦ by
    have h1 : torusCoreLoop.complexity = toLex (0, 0) := h
    rw [complexity_torusCoreLoop] at h1
    simp at h1, fun h ↦ by
    have h1 : torusFarLoop.complexity = toLex (0, 0) := h
    rw [complexity_torusFarLoop] at h1
    simp at h1⟩

/-- A non-empty irreducible diagram on a compact surface: on the torus with the marked points
`(1, 1)` and `(-1, 1)`, the arc from the first mark to the second along the upper half of the
circle `Circle × {1}` has no crossing, and none of the moves (U), (P), (M) applies to it, because
no circle is embedded in a half circle. -/
theorem isIrreducible_torusArc : torusArc.IsIrreducible :=
  complexity_torusArc

/-- On the torus with two marked points, a non-zero multiple of the arc between them has
complexity `(0, 0)`. -/
theorem complexityList_torusArc :
    complexityList (Finsupp.single torusArc.ambientClass (-4)) = [toLex (0, 0)] := by
  rw [complexityList_single _ (by norm_num), complexity_torusArc]

/-- A non-empty irreducible diagram: the straight arc from the mark `0` to the mark `1` of the
plane with these two marks. It has no crossing, and none of the moves (U), (P), (M) applies to
it, because no disc meets the arc in a closed curve. -/
theorem isIrreducible_unitArc : unitArc.IsIrreducible :=
  complexity_unitArc

/-- A loop round two punctures is irreducible, a loop round one puncture is not. In the plane
with the marks `0` and `1`, the circle of radius `2` about `0` runs round both marks: it has no
crossing, and the move (P) does not apply to it, since a disc bounded by the loop holds two
marks. The circle of radius `1 / 4` about `0` runs round the mark `0` alone, and the move (P)
removes it. -/
theorem isIrreducible_pairLoop_not_markLoop :
    pairLoop.IsIrreducible ∧ ¬ markLoop.IsIrreducible :=
  ⟨complexity_pairLoop, fun h ↦ by
    have h1 : markLoop.complexity = toLex (0, 0) := h
    rw [complexity_markLoop] at h1
    simp at h1⟩

/-- An arc from a mark back to it is irreducible when the disc that it bounds holds a mark, and
it is not when this disc holds none. In the plane with the marks `0` and `1`, the lasso runs
along the unit circle from the mark `1` back to it, round the mark `0`: it has no crossing, and
the move (M) does not apply to it, since a disc which shows it as a monogon holds a second mark.
The monogon of the plane with the one mark `2` bounds a disc without marks, and the move (M)
removes it. -/
theorem isIrreducible_lassoArc_not_monogonArc :
    lassoArc.IsIrreducible ∧ ¬ monogonArc.IsIrreducible :=
  ⟨complexity_lassoArc, fun h ↦ by
    have h1 : monogonArc.complexity = toLex (0, 0) := h
    rw [complexity_monogonArc] at h1
    simp at h1⟩

/-- What the four curves of the plane with the marks `0` and `1` are, and which of them are
irreducible. The unit arc is one arc and covers the segment from `0` to `1`; the pair loop is
one loop, the circle of radius `2` about `0`, round both marks; the mark loop is one loop, the
circle of radius `1 / 4` about `0`, round the mark `0` alone; the lasso is one arc and covers
the unit circle, which passes through the mark `1` and runs round the mark `0`. All but the mark
loop are irreducible. -/
theorem support_eq_and_isIrreducible_of_marks_zero_one :
    (unitArc.nA = 1 ∧ unitArc.nL = 0 ∧ unitArc.support = segment ℝ (0 : ℂ) 1 ∧
      unitArc.IsIrreducible) ∧
    (pairLoop.nA = 0 ∧ pairLoop.nL = 1 ∧ pairLoop.support = Metric.sphere (0 : ℂ) 2 ∧
      pairLoop.IsIrreducible) ∧
    (markLoop.nA = 0 ∧ markLoop.nL = 1 ∧ markLoop.support = Metric.sphere (0 : ℂ) (1 / 4) ∧
      ¬ markLoop.IsIrreducible) ∧
    (lassoArc.nA = 1 ∧ lassoArc.nL = 0 ∧ lassoArc.support = Metric.sphere (0 : ℂ) 1 ∧
      lassoArc.IsIrreducible) :=
  ⟨⟨rfl, rfl, support_unitArc, isIrreducible_unitArc⟩,
    ⟨rfl, rfl, support_pairLoop, isIrreducible_pairLoop_not_markLoop.1⟩,
    ⟨rfl, rfl, support_markLoop, isIrreducible_pairLoop_not_markLoop.2⟩,
    ⟨rfl, rfl, Set.ext fun z ↦ by rw [mem_support_lassoArc, mem_sphere_zero_iff_norm],
      isIrreducible_lassoArc_not_monogonArc.1⟩⟩

/-- What the curves of the planes with one mark are, none of them irreducible. In the plane with
the mark `1`: the core loop is one loop, the circle of radius `1` about the mark, and the far
loop is one loop, the circle of radius `1 / 2` about `-1`, which leaves the mark outside. In the
plane with the mark `2`: the monogon is one arc and covers the circle of radius `1` about `1`,
which passes through the mark and bounds a disc without marks. -/
theorem support_eq_and_not_isIrreducible_of_one_mark :
    (coreLoop.nA = 0 ∧ coreLoop.nL = 1 ∧ coreLoop.support = Metric.sphere (1 : ℂ) 1 ∧
      ¬ coreLoop.IsIrreducible) ∧
    (farLoop.nA = 0 ∧ farLoop.nL = 1 ∧ farLoop.support = Metric.sphere (-1 : ℂ) (1 / 2) ∧
      ¬ farLoop.IsIrreducible) ∧
    (monogonArc.nA = 1 ∧ monogonArc.nL = 0 ∧ monogonArc.support = Metric.sphere (1 : ℂ) 1 ∧
      ¬ monogonArc.IsIrreducible) := by
  refine ⟨⟨rfl, rfl, Set.ext fun z ↦ ?_, isSimple_coreLoop_not_isIrreducible.2⟩,
    ⟨rfl, rfl, Set.ext fun z ↦ ?_, not_isIrreducible_farLoop_kinkedLoop.1⟩,
    ⟨rfl, rfl, Set.ext fun z ↦ ?_, isIrreducible_lassoArc_not_monogonArc.2⟩⟩
  · rw [coreLoop, mem_support_circleLoop, mem_sphere_iff_norm, norm_one]
  · rw [farLoop, mem_support_circleLoop, mem_sphere_iff_norm]
    norm_num
  · rw [mem_support_monogonArc, mem_sphere_iff_norm]

/-- What the curves with a crossing are, none of them irreducible. The crossed arcs are two arcs
which cross at the point `0` only, and their first resolution has two arcs and no crossing; the
kinked loop is one loop which crosses itself at the point `-1` only. -/
theorem cross_eq_and_not_isIrreducible_crossedArcs_kinkedLoop :
    (crossedArcs.nA = 2 ∧ crossedArcs.nL = 0 ∧ crossedArcs.cross = {(0 : ℂ)} ∧
      ¬ crossedArcs.IsIrreducible) ∧
    ((resolvedArcs Complex.I (Or.inl rfl)).nA = 2 ∧ (resolvedArcs Complex.I (Or.inl rfl)).nL = 0 ∧
      (resolvedArcs Complex.I (Or.inl rfl)).cross = ∅) ∧
    (kinkedLoop.nA = 0 ∧ kinkedLoop.nL = 1 ∧ kinkedLoop.cross = {(-1 : ℂ)} ∧
      ¬ kinkedLoop.IsIrreducible) :=
  ⟨⟨rfl, rfl, cross_crossedArcs, fun h ↦ by
      have h1 := IsIrreducible.cross_ncard_eq_zero h
      rw [cross_crossedArcs, ncard_singleton] at h1
      exact one_ne_zero h1⟩,
    ⟨rfl, rfl, cross_resolvedArcs _ _⟩,
    ⟨rfl, rfl, cross_kinkedLoop, not_isIrreducible_farLoop_kinkedLoop.2⟩⟩

/-- What the two loops of the torus with the marked point `(1, 1)` are, neither of them
irreducible: each is one loop, the image under the covering `x + i y ↦ (exp (i x), exp (i y))`
of the circle of radius `1 / 2` about `0`, a point over the marked point, for the core loop, and
about `2` for the far loop. -/
theorem support_eq_and_not_isIrreducible_torus_loops :
    (torusCoreLoop.nA = 0 ∧ torusCoreLoop.nL = 1 ∧ torusCoreLoop.support =
        (fun z : ℂ ↦ ((Circle.exp z.re, Circle.exp z.im) : Circle × Circle)) ''
          Metric.sphere 0 2⁻¹ ∧ ¬ torusCoreLoop.IsIrreducible) ∧
    (torusFarLoop.nA = 0 ∧ torusFarLoop.nL = 1 ∧ torusFarLoop.support =
        (fun z : ℂ ↦ ((Circle.exp z.re, Circle.exp z.im) : Circle × Circle)) ''
          Metric.sphere 2 2⁻¹ ∧ ¬ torusFarLoop.IsIrreducible) := by
  have key : ∀ (P : Finset (Circle × Circle)) (c : ℂ) (hP : ∀ s, torusLoopPath c s ∉ P),
      (torusLoop P c hP).support = torusPoint '' Metric.sphere c 2⁻¹ := fun P c hP ↦ by
    rw [support_torusLoop]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨c + z, by rw [mem_sphere_iff_norm, add_sub_cancel_left]; exact hz, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      rw [mem_sphere_iff_norm] at hw
      refine ⟨⟨w - c, mem_closedBall_zero_iff.2 (by rw [hw]; norm_num)⟩, hw, ?_⟩
      change torusPoint (c + (w - c)) = torusPoint w
      rw [add_sub_cancel]
  exact ⟨⟨rfl, rfl, key _ _ _, not_isIrreducible_torusCoreLoop_torusFarLoop.1⟩,
    ⟨rfl, rfl, key _ _ _, not_isIrreducible_torusCoreLoop_torusFarLoop.2⟩⟩

/-- What the arc of the torus is: one arc, from the mark `(1, 1)` to the mark `(-1, 1)`, in the
closed upper half of the circle `Circle × {1}`; it is irreducible. -/
theorem support_subset_and_isIrreducible_torusArc :
    torusArc.nA = 1 ∧ torusArc.nL = 0 ∧ torusArc.path (.inl (0 : Fin 1)) 0 = (1, 1) ∧
      torusArc.path (.inl (0 : Fin 1)) 1 = (Circle.exp Real.pi, 1) ∧
      torusArc.support ⊆ {p : Circle × Circle | p.2 = 1 ∧ 0 ≤ ((p.1 : Circle) : ℂ).im} ∧
      torusArc.IsIrreducible :=
  ⟨rfl, rfl, torusArcPath_zero, torusArcPath_one, support_torusArc_subset,
    isIrreducible_torusArc⟩

/-- Irreducible diagrams in the plane with the three marks `-2`, `0` and `1`: the arc from `-2`
to `0`, the arc from `0` to `1`, and the circle of radius `3 / 2` about `0`, a loop round the
marks `0` and `1` which leaves the mark `-2` outside. -/
theorem isIrreducible_leftArc_rightArc_roundLoop :
    leftArc.IsIrreducible ∧ rightArc.IsIrreducible ∧ roundLoop.IsIrreducible :=
  ⟨complexity_leftArc, complexity_rightArc, complexity_roundLoop⟩

/-- What the curves of the plane with the three marks `-2`, `0` and `1` are, all irreducible:
the left arc is one arc and covers the segment of the real line from `-2` to `0`, the right arc
is one arc and covers the segment from `0` to `1`, and the round loop is one loop, the circle of
radius `3 / 2` about `0`. In the plane with the marks `0` and `1`, the bent arc is one arc and
covers the part of the parabola `y = x (1 - x)` over the segment from `0` to `1`. -/
theorem support_eq_and_isIrreducible_of_three_marks :
    (leftArc.nA = 1 ∧ leftArc.nL = 0 ∧
      leftArc.support = {z : ℂ | z.im = 0 ∧ -2 ≤ z.re ∧ z.re ≤ 0} ∧ leftArc.IsIrreducible) ∧
    (rightArc.nA = 1 ∧ rightArc.nL = 0 ∧
      rightArc.support = {z : ℂ | z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ 1} ∧ rightArc.IsIrreducible) ∧
    (roundLoop.nA = 0 ∧ roundLoop.nL = 1 ∧ roundLoop.support = Metric.sphere (0 : ℂ) (3 / 2) ∧
      roundLoop.IsIrreducible) ∧
    (bentArc.nA = 1 ∧ bentArc.nL = 0 ∧
      bentArc.support = {z : ℂ | z.im = z.re * (1 - z.re) ∧ 0 ≤ z.re ∧ z.re ≤ 1} ∧
      bentArc.IsIrreducible) :=
  ⟨⟨rfl, rfl, Set.ext mem_support_leftArc, isIrreducible_leftArc_rightArc_roundLoop.1⟩,
    ⟨rfl, rfl, Set.ext mem_support_rightArc, isIrreducible_leftArc_rightArc_roundLoop.2.1⟩,
    ⟨rfl, rfl, Set.ext fun z ↦ by rw [mem_support_roundLoop, mem_sphere_zero_iff_norm],
      isIrreducible_leftArc_rightArc_roundLoop.2.2⟩,
    ⟨rfl, rfl, Set.ext mem_support_bentArc, complexity_bentArc⟩⟩

/-- Agreement with `MarkedSurface.IsIrreducible`, the notion of an irreducible diagram for
diagrams taken as subsets of the surface: on the three curves of the plane with the marks `0`
and `1`, a diagram is irreducible if and only if the set that it covers is. The unit arc and the
loop round both marks are irreducible in both senses, the loop round the mark `0` alone in
neither. -/
theorem isIrreducible_iff_isIrreducible_support :
    (unitArc.IsIrreducible ↔
      MarkedSurface.IsIrreducible (↑({0, 1} : Finset ℂ)) unitArc.support) ∧
    (pairLoop.IsIrreducible ↔
      MarkedSurface.IsIrreducible (↑({0, 1} : Finset ℂ)) pairLoop.support) ∧
    (markLoop.IsIrreducible ↔
      MarkedSurface.IsIrreducible (↑({0, 1} : Finset ℂ)) markLoop.support) :=
  ⟨iff_of_true isIrreducible_unitArc isIrreducible_support_unitArc,
    iff_of_true isIrreducible_pairLoop_not_markLoop.1 isIrreducible_support_pairLoop,
    iff_of_false isIrreducible_pairLoop_not_markLoop.2 not_isIrreducible_support_markLoop⟩

/-- Agreement with `MarkedSurface.IsIrreducible` on every surface, with or without boundary: a
diagram is irreducible if and only if the set that it covers is. -/
theorem isIrreducible_iff_support {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    [T2Space S] [SecondCountableTopology S] [IsManifold (𝓡∂ 2) ∞ S] {P : Finset S}
    {D : CurveDiagram (𝓡∂ 2) S P} :
    D.IsIrreducible ↔ MarkedSurface.IsIrreducible ↑P D.support :=
  SharedLemmasB.isIrreducible_iff_support

/-- The reducible components are found by the moves: on an oriented surface a diagram is irreducible
if and only if it has no crossing and no disc shows a small loop without a mark or round one mark,
or a monogon, so that none of the moves (U), (P), (M) applies. -/
theorem isIrreducible_iff_not_isPictureIn {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    [T2Space S] [SecondCountableTopology S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) {P : Finset S} {D : CurveDiagram (𝓡∂ 2) S P} :
    D.IsIrreducible ↔ D.cross = ∅ ∧ ∀ e, ¬ (D.IsPictureIn e ∅ circlePicture ∨
      D.IsPictureIn e {0} circlePicture ∨ D.IsPictureIn e {1} monogonPicture) :=
  SharedLemmasB.isIrreducible_iff_not_isPictureIn o

/-- The zero combination has the empty list as its complexity. -/
theorem complexityList_zero_eq : complexityList (0 : AmbientClass I S P →₀ ℤ) = [] :=
  complexityList_zero

/-- The complexity of a non-zero multiple of a diagram is the one-term list of the complexity
of the diagram, whichever diagram of the class is taken. -/
theorem complexityList_single_eq (D : CurveDiagram I S P) {a : ℤ} (ha : a ≠ 0) :
    complexityList (Finsupp.single D.ambientClass a) = [D.complexity] :=
  complexityList_single D ha

/-- Terms with coefficient `0` do not count. -/
theorem complexityList_single_zero (D : CurveDiagram I S P) :
    complexityList (Finsupp.single D.ambientClass 0) = [] := by
  rw [Finsupp.single_zero]
  exact complexityList_zero

/-- The complexities are listed in decreasing order, whatever the order of the terms: the
kinked loop, with a crossing, comes before the core loop. -/
theorem complexityList_coreLoop_add_kinkedLoop :
    complexityList (Finsupp.single coreLoop.ambientClass 5 +
      Finsupp.single kinkedLoop.ambientClass (-1)) = [kinkedLoop.complexity, toLex (0, 1)] := by
  rw [add_comm, complexityList_single_add_single (by norm_num) (by norm_num)
    ambientClass_coreLoop_ne_kinkedLoop.symm, complexity_coreLoop]
  rw [complexity_coreLoop, complexity, cross_kinkedLoop, ncard_singleton]
  exact Prod.Lex.toLex_le_toLex.2 (Or.inl zero_lt_one)

/-- A complexity is listed once for each class: the core loop and the far loop of the
once-punctured plane, both of complexity `(0, 1)`, give a list of two terms. -/
theorem complexityList_coreLoop_add_farLoop :
    complexityList (Finsupp.single coreLoop.ambientClass 1 +
      Finsupp.single farLoop.ambientClass 1) = [toLex (0, 1), toLex (0, 1)] := by
  rw [complexityList_single_add_single one_ne_zero one_ne_zero ambientClass_coreLoop_ne_farLoop,
    complexity_coreLoop, complexity_farLoop]
  rw [complexity_coreLoop, complexity_farLoop]

/-- Lists are compared in the lexicographic order: a multiple of the core loop is below the
kinked loop, `0` is below every multiple of a diagram, and a list is below its extensions. -/
theorem complexityList_lt :
    complexityList (Finsupp.single coreLoop.ambientClass 7) <
        complexityList (Finsupp.single kinkedLoop.ambientClass 1) ∧
      complexityList (0 : AmbientClass 𝓘(ℝ, ℂ) ℂ ({1} : Finset ℂ) →₀ ℤ) <
        complexityList (Finsupp.single coreLoop.ambientClass 7) ∧
      complexityList (Finsupp.single coreLoop.ambientClass 7) <
        complexityList (Finsupp.single coreLoop.ambientClass 1 +
          Finsupp.single farLoop.ambientClass 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [complexityList_single _ (by norm_num), complexityList_single _ one_ne_zero,
      complexity_coreLoop, complexity, cross_kinkedLoop, ncard_singleton]
    exact List.cons_lt_cons_iff.2 (Or.inl (Prod.Lex.toLex_lt_toLex.2 (Or.inl zero_lt_one)))
  · rw [complexityList_zero, complexityList_single _ (by norm_num)]
    exact List.nil_lt_cons _ _
  · rw [complexityList_coreLoop_add_farLoop, complexityList_coreLoop]
    exact List.cons_lt_cons_iff.2 (Or.inr ⟨rfl, List.nil_lt_cons _ _⟩)

end CurveDiagram

namespace Kauffman

open Set CurveDiagram BraceletNested
open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S}

/-! ### Skein reductions -/

/-- (U) Removing the inner one of two nested circles is a skein reduction, to `-2` times the
outer circle. -/
theorem isSkeinReduction_nestedCircles :
    IsSkeinReduction nestedCircles (Finsupp.single outerCircle.ambientClass (-2)) :=
  ⟨unitChart, Or.inr (Or.inl ⟨outerCircle, replaces_nestedCircles, rfl⟩)⟩

/-- (U) Removing the far loop of the once-punctured plane, which bounds a disc without marks,
is a skein reduction, to `-2` times the empty diagram. -/
theorem isSkeinReduction_farLoop :
    IsSkeinReduction farLoop (Finsupp.single (empty 𝓘(ℝ, ℂ) ℂ {1}).ambientClass (-2)) :=
  ⟨discChart (-1) (1 / 2), Or.inr (Or.inl ⟨_, replaces_farLoop_empty, rfl⟩)⟩

/-- (P) Removing the core loop of the once-punctured plane, which runs round the puncture, is a
skein reduction, to `2` times the empty diagram. -/
theorem isSkeinReduction_coreLoop :
    IsSkeinReduction coreLoop (Finsupp.single (empty 𝓘(ℝ, ℂ) ℂ {1}).ambientClass 2) :=
  ⟨discChart 1 1, Or.inr (Or.inr (Or.inl ⟨_, replaces_coreLoop_empty, rfl⟩))⟩

/-- (M) Removing the monogon at the marked point `2` of the plane is a skein reduction, to
`0`. -/
theorem isSkeinReduction_monogonArc : IsSkeinReduction monogonArc 0 :=
  ⟨discChart 0 1, Or.inr (Or.inr (Or.inr ⟨_, replaces_monogonArc_empty, rfl⟩))⟩

/-- (U) On a compact surface, the torus with one marked point: removing the far loop, which
bounds a disc without the mark, is a skein reduction, to `-2` times the empty diagram. -/
theorem isSkeinReduction_torusFarLoop :
    IsSkeinReduction torusFarLoop (Finsupp.single
      (empty ((𝓡 1).prod (𝓡 1)) (Circle × Circle) {(1, 1)}).ambientClass (-2)) :=
  ⟨torusDisc 2, Or.inr (Or.inl ⟨_, replaces_torusFarLoop_empty, rfl⟩)⟩

/-- (P) On the torus with one marked point, removing the core loop, which runs round the mark,
is a skein reduction, to `2` times the empty diagram. -/
theorem isSkeinReduction_torusCoreLoop :
    IsSkeinReduction torusCoreLoop (Finsupp.single
      (empty ((𝓡 1).prod (𝓡 1)) (Circle × Circle) {(1, 1)}).ambientClass 2) :=
  ⟨torusDisc 0, Or.inr (Or.inr (Or.inl ⟨_, replaces_torusCoreLoop_empty, rfl⟩))⟩

/-- The marks of the reduction disc count: the move (U) does not apply to the core loop of the
once-punctured plane, which runs round the puncture, so that `-2` times the empty diagram is
not a skein reduction of it. A disc without marks which shows the core loop as a small loop
would contract the loop in the plane without the puncture. -/
theorem not_isSkeinReduction_coreLoop :
    ¬ IsSkeinReduction coreLoop (Finsupp.single (empty 𝓘(ℝ, ℂ) ℂ {1}).ambientClass (-2)) := by
  classical
  rintro ⟨e, ⟨D₁, D₂, -, -, h⟩ | ⟨D', h1, -⟩ | ⟨D', -, h⟩ | ⟨D', -, h⟩⟩
  · have h3 := congrArg (fun w : AmbientClass 𝓘(ℝ, ℂ) ℂ ({1} : Finset ℂ) →₀ ℤ ↦
      w (empty 𝓘(ℝ, ℂ) ℂ {1}).ambientClass) h
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_apply] at h3
    omega
  · obtain ⟨hemb, hQ, hsupp⟩ := h1.1
    have hne : ∀ z, e z ≠ 1 := fun z hz ↦ by
      have hm : (1 : ℂ) ∈ (↑({1} : Finset ℂ) : Set ℂ) ∩ range e := ⟨by simp, z, hz⟩
      rw [hQ] at hm
      obtain ⟨w, hw, -⟩ := hm
      exact hw
    have hC : ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 2⁻¹ → ‖e z - 1‖ = 1 := fun z hz ↦ by
      have hm : e z ∈ e '' {z : Metric.closedBall (0 : ℂ) 1 |
          ‖(z : ℂ)‖ < 1 ∧ ↑z ∈ circlePicture} := ⟨z, ⟨by rw [hz]; norm_num, hz⟩, rfl⟩
      rw [← hsupp] at hm
      have h2 := hm.1
      rw [coreLoop, mem_support_circleLoop, norm_one] at h2
      exact h2
    have hq : ∀ p : unitInterval × unitInterval, ((p.1 : ℝ) : ℂ) *
        (2⁻¹ * Complex.exp (2 * Real.pi * Complex.I * (p.2 : ℝ))) ∈
          Metric.closedBall (0 : ℂ) 1 := fun p ↦ by
      rw [mem_closedBall_zero_iff, norm_mul, norm_mul, norm_exp_two_pi_I_mul, Complex.norm_real,
        Real.norm_of_nonneg p.1.2.1, norm_inv, Complex.norm_two]
      nlinarith [p.1.2.2]
    have hFc : Continuous fun p : unitInterval × unitInterval ↦ e ⟨_, hq p⟩ - 1 := by
      refine (hemb.continuous.comp (Continuous.subtype_mk ?_ hq)).sub continuous_const
      fun_prop
    obtain ⟨h, hhc, hh01, hhF⟩ := exists_angle_lift _ hFc (fun p ↦ sub_ne_zero.2 (hne _))
      (fun s ↦ by simp) (fun t ↦ by simp [Complex.exp_two_pi_mul_I])
    refine not_injOn_Ico_of_eq
      (hhc.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one))) (by
        change h (projIcc 0 1 zero_le_one 0) = h (projIcc 0 1 zero_le_one 1)
        rw [projIcc_left, projIcc_right]
        exact hh01) ?_
    intro s hs s' hs' hss
    have hs1 : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
    have hs1' : s' ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs'
    simp only [Function.comp_apply, projIcc_of_mem _ hs1, projIcc_of_mem _ hs1'] at hss
    have ha := hhF ⟨s, hs1⟩
    have ha' := hhF ⟨s', hs1'⟩
    rw [hss, ha'] at ha
    have hn : ∀ t : ℝ, ‖(2⁻¹ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t)‖ = 2⁻¹ :=
      fun t ↦ by rw [norm_mul, norm_exp_two_pi_I_mul, norm_inv, Complex.norm_two, mul_one]
    have he := Complex.ext_norm_arg
      ((hC ⟨_, hq (1, ⟨s', hs1'⟩)⟩ (by simpa using hn s')).trans
        (hC ⟨_, hq (1, ⟨s, hs1⟩)⟩ (by simpa using hn s)).symm)
      (Complex.arg_coe_angle_eq_iff.1 ha)
    have hz := congrArg Subtype.val (hemb.injective (sub_left_injective he))
    simp only [Set.Icc.coe_one, Complex.ofReal_one, one_mul] at hz
    exact (exp_two_pi_I_mul_injOn_Ico hs' hs (mul_left_cancel₀ (by norm_num) hz)).symm
  · have h3 := congrArg (fun w : AmbientClass 𝓘(ℝ, ℂ) ℂ ({1} : Finset ℂ) →₀ ℤ ↦
      w (empty 𝓘(ℝ, ℂ) ℂ {1}).ambientClass) h
    simp only [Finsupp.single_eq_same, Finsupp.single_apply] at h3
    omega
  · have h3 := congrArg (fun w : AmbientClass 𝓘(ℝ, ℂ) ℂ ({1} : Finset ℂ) →₀ ℤ ↦
      w (empty 𝓘(ℝ, ℂ) ℂ {1}).ambientClass) h
    simp only [Finsupp.single_eq_same, Finsupp.zero_apply] at h3
    omega

/-- The empty diagram has no skein reduction. -/
theorem not_isSkeinReduction_empty' (z : AmbientClass I S P →₀ ℤ) :
    ¬ IsSkeinReduction (empty I S P) z :=
  not_isSkeinReduction_empty z

/-- A diagram with a skein reduction is not in the class of the empty diagram. -/
theorem ambientClass_ne_empty_of_isSkeinReduction {D : CurveDiagram I S P}
    {z : AmbientClass I S P →₀ ℤ} (h : IsSkeinReduction D z) :
    D.ambientClass ≠ (empty I S P).ambientClass :=
  h.ambientClass_ne_empty

/-- A diagram on a Hausdorff surface to which one of the moves (U), (P), (M) applies has a reducible
component: it is not irreducible. -/
theorem not_isIrreducible_of_replaces [T2Space S] {D D' : CurveDiagram I S P}
    {e : Metric.closedBall (0 : ℂ) 1 → S}
    (h : D.Replaces e ∅ circlePicture ∅ D' ∨ D.Replaces e {0} circlePicture ∅ D' ∨
      D.Replaces e {1} monogonPicture ∅ D') : ¬ D.IsIrreducible := fun hD ↦ by
  have key : ¬ D'.complexity < D.complexity := by
    rw [show D.complexity = toLex (0, 0) from hD]
    exact not_lt_bot
  rcases h with h | h | h
  · exact key (ComplementaryLemmas.CurveBranches.complexity_lt_of_removal h (empty_subset _))
  · exact key (ComplementaryLemmas.CurveBranches.complexity_lt_of_removal h Subset.rfl)
  · obtain ⟨c, hc⟩ := ComplementaryLemmas.CurveBranches.exists_isReducibleComponent_of_monogon h.1
    exact IsIrreducible.not_isReducibleComponent hD c hc

/-- The marks of the reduction disc count for the move (M) as well: `0` is not a skein
reduction of the lasso, the arc of the plane with the marks `0` and `1` which runs from the mark
`1` back to it round the mark `0`. A disc which shows the lasso as a monogon holds both marks,
as the disc with centre `-1` and radius `2` does, and a reduction disc of the move (M) holds
one. -/
theorem not_isSkeinReduction_lassoArc : ¬ IsSkeinReduction lassoArc 0 := by
  classical
  rintro ⟨e, ⟨D₁, D₂, -, -, h⟩ | ⟨D₁, -, h⟩ | ⟨D₁, -, h⟩ | ⟨D₁, h1, -⟩⟩
  · have h3 := congrArg (fun w : AmbientClass 𝓘(ℝ, ℂ) ℂ ({0, 1} : Finset ℂ) →₀ ℤ ↦
      w D₁.ambientClass) h
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_apply,
      Finsupp.zero_apply] at h3
    omega
  · have h3 := congrArg (fun w : AmbientClass 𝓘(ℝ, ℂ) ℂ ({0, 1} : Finset ℂ) →₀ ℤ ↦
      w D₁.ambientClass) h
    simp only [Finsupp.single_eq_same, Finsupp.zero_apply] at h3
    omega
  · have h3 := congrArg (fun w : AmbientClass 𝓘(ℝ, ℂ) ℂ ({0, 1} : Finset ℂ) →₀ ℤ ↦
      w D₁.ambientClass) h
    simp only [Finsupp.single_eq_same, Finsupp.zero_apply] at h3
    omega
  · exact not_isIrreducible_of_replaces (Or.inr (Or.inr h1))
      isIrreducible_lassoArc_not_monogonArc.1

/-- (C) Resolving the crossing of the two crossed arcs of the plane, the diameters of the unit
disc with their four ends marked, is a skein reduction, to the sum of the two resolutions: the
arcs from `1` to `i` and from `-1` to `-i`, and the arcs from `1` to `-i` and from `-1` to
`i`. -/
theorem isSkeinReduction_crossedArcs :
    IsSkeinReduction crossedArcs
      (Finsupp.single (resolvedArcs Complex.I (Or.inl rfl)).ambientClass 1 +
        Finsupp.single (resolvedArcs (-Complex.I) (Or.inr rfl)).ambientClass 1) :=
  ⟨crossDisc, Or.inl ⟨_, _, replaces_crossedArcs_pos, replaces_crossedArcs_neg, rfl⟩⟩

/-- The two resolutions of the crossed arcs are different classes: one joins the marked point
`1` to `i`, the other joins it to `-i`, and an ambient isotopy fixes the marked points. So the
two terms of the reduction (C) of the crossed arcs do not add up to twice one diagram. A
quarter turn of the plane carries one resolution to the other; it permutes the four marked
points, so that this test is about the marked points staying fixed. -/
theorem ambientClass_resolvedArcs_ne :
    (resolvedArcs Complex.I (Or.inl rfl)).ambientClass ≠
      (resolvedArcs (-Complex.I) (Or.inr rfl)).ambientClass :=
  quot_mk_resolvedArcs_ne

/-- The marked points have to stay fixed during an ambient isotopy. The multiplications by the
numbers `(1 - t) + t i`, for `t` in the unit interval, form an isotopy of the plane from the
identity to the quarter turn, which carries the first resolution of the crossed arcs to the
second, with its arcs exchanged and run backwards. This isotopy meets every condition of an
ambient isotopy but one, it moves the four marked points; and the two resolutions are different
classes. -/
theorem exists_isotopy_resolvedArcs_and_ambientClass_ne :
    (∃ h : unitInterval → ℂ ≃ₜ ℂ, Continuous (fun p : unitInterval × ℂ ↦ h p.1 p.2) ∧
        h 0 = Homeomorph.refl ℂ ∧
          (resolvedArcs Complex.I (Or.inl rfl)).IsReparam
            (fun c s ↦ h 1 ((resolvedArcs Complex.I (Or.inl rfl)).path c s))
            (resolvedArcs (-Complex.I) (Or.inr rfl))) ∧
      (resolvedArcs Complex.I (Or.inl rfl)).ambientClass ≠
        (resolvedArcs (-Complex.I) (Or.inr rfl)).ambientClass :=
  ⟨exists_isotopy_resolvedArcs, quot_mk_resolvedArcs_ne⟩

/-! ### Reduction of linear combinations -/

/-- Complexity strictly reduces under skein reductions (Lemma 3.6 of the source), on every Hausdorff
surface and for all linear combinations. -/
theorem complexityList_lt_of_elementarySkeinReduction [T2Space S] {z₁ z₂ : AmbientClass I S P →₀ ℤ}
    (h : ElementarySkeinReduction z₁ z₂) : complexityList z₂ < complexityList z₁ :=
  ComplementaryLemmas.CurveBranches.complexityList_lt_of_elementarySkeinReduction h

/-- Any sequence of skein reductions terminates (Lemma 3.7 of the source). -/
theorem wellFounded_elementarySkeinReduction [T2Space S] :
    WellFounded fun z₂ z₁ : AmbientClass I S P →₀ ℤ ↦ ElementarySkeinReduction z₁ z₂ :=
  ComplementaryLemmas.CurveBranches.wellFounded_elementarySkeinReduction

/-- An elementary skein reduction acts on a term with any non-zero coefficient and leaves the
other terms alone: `3⟨far loop⟩ + ⟨kinked loop⟩` reduces to `3 • (-2⟨∅⟩) + ⟨kinked loop⟩`. -/
theorem elementarySkeinReduction_farLoop :
    ElementarySkeinReduction
      (Finsupp.single farLoop.ambientClass 3 + Finsupp.single kinkedLoop.ambientClass 1)
      ((3 : ℤ) • Finsupp.single (empty 𝓘(ℝ, ℂ) ℂ {1}).ambientClass (-2) +
        Finsupp.single kinkedLoop.ambientClass 1) := by
  refine ⟨farLoop, _, Finsupp.single kinkedLoop.ambientClass 1, 3, by norm_num,
    isSkeinReduction_farLoop, ?_, rfl, rfl⟩
  refine Finsupp.single_eq_of_ne fun h ↦ ?_
  have h1 := complexity_eq_of_ambientClass_eq h
  rw [complexity_farLoop, complexity, cross_kinkedLoop, ncard_singleton] at h1
  have h2 := congrArg (fun p ↦ (ofLex p).1) h1
  simp at h2

/-- The elementary skein reductions of the source, on a term with coefficient `1`: if `z` is a
skein reduction of the diagram `D` and `z₃` has no term `D`, then `⟨D⟩ + z₃` has an elementary
skein reduction to `z + z₃`. -/
theorem elementarySkeinReduction_of_isSkeinReduction {D : CurveDiagram I S P}
    {z z₃ : AmbientClass I S P →₀ ℤ} (h : IsSkeinReduction D z) (h3 : z₃ D.ambientClass = 0) :
    ElementarySkeinReduction (Finsupp.single D.ambientClass 1 + z₃) (z + z₃) :=
  ⟨D, z, z₃, 1, one_ne_zero, h, h3, rfl, by rw [one_smul]⟩

/-- On a combination in which every diagram has coefficient `0` or `1` there are no other
elementary skein reductions than those of the source: the reduced term has coefficient `1`. -/
theorem elementarySkeinReduction_iff_of_apply_eq {z₁ z₂ : AmbientClass I S P →₀ ℤ}
    (h01 : ∀ x, z₁ x = 0 ∨ z₁ x = 1) :
    ElementarySkeinReduction z₁ z₂ ↔ ∃ (D : CurveDiagram I S P)
      (z z₃ : AmbientClass I S P →₀ ℤ), IsSkeinReduction D z ∧ z₃ D.ambientClass = 0 ∧
        z₁ = Finsupp.single D.ambientClass 1 + z₃ ∧ z₂ = z + z₃ := by
  constructor
  · rintro ⟨D, z, z₃, a, ha, hz, h3, h1, h2⟩
    have h4 : z₁ D.ambientClass = a := by
      rw [h1, Finsupp.add_apply, Finsupp.single_eq_same, h3, add_zero]
    have h5 : a = 1 := by
      rcases h01 D.ambientClass with h | h
      · exact absurd (h4.symm.trans h) ha
      · exact h4.symm.trans h
    subst h5
    exact ⟨D, z, z₃, hz, h3, h1, by rw [h2, one_smul]⟩
  · rintro ⟨D, z, z₃, hz, h3, rfl, rfl⟩
    exact elementarySkeinReduction_of_isSkeinReduction hz h3

/-- A step with another coefficient, which the source does not have: `2⟨far loop⟩` has an
elementary skein reduction, to `2 • (-2⟨∅⟩)`. -/
theorem elementarySkeinReduction_two_farLoop :
    ElementarySkeinReduction (Finsupp.single farLoop.ambientClass 2)
      ((2 : ℤ) • Finsupp.single (empty 𝓘(ℝ, ℂ) ℂ {1}).ambientClass (-2)) :=
  ⟨farLoop, _, 0, 2, two_ne_zero, isSkeinReduction_farLoop, rfl, (add_zero _).symm,
    (add_zero _).symm⟩

/-- No elementary skein reduction starts at `0`. -/
theorem not_elementarySkeinReduction_zero (z : AmbientClass I S P →₀ ℤ) :
    ¬ ElementarySkeinReduction 0 z := by
  rintro ⟨D, z', z₃, a, ha, -, h3, h0, -⟩
  have h1 := congrArg (fun w : AmbientClass I S P →₀ ℤ ↦ w D.ambientClass) h0
  simp only [Finsupp.zero_apply, Finsupp.add_apply, Finsupp.single_eq_same, h3, add_zero] at h1
  exact ha h1.symm

/-- No elementary skein reduction starts at a multiple of the empty diagram. -/
theorem not_elementarySkeinReduction_empty (a : ℤ) (z : AmbientClass I S P →₀ ℤ) :
    ¬ ElementarySkeinReduction (Finsupp.single (empty I S P).ambientClass a) z := by
  rintro ⟨D, z', z₃, b, hb, hz', h3, h0, -⟩
  have h1 := congrArg (fun w : AmbientClass I S P →₀ ℤ ↦ w D.ambientClass) h0
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, h3, add_zero,
    Finsupp.single_eq_of_ne hz'.ambientClass_ne_empty] at h1
  exact hb h1.symm

/-- Every combination skein reduces to itself, by the empty chain. -/
theorem skeinReducesTo_refl (z : AmbientClass I S P →₀ ℤ) : SkeinReducesTo z z :=
  Relation.ReflTransGen.refl

/-- A chain of two elementary skein reductions: two nested circles reduce to `-2` times a
circle, and then to `4` times the empty diagram. -/
theorem skeinReducesTo_nestedCircles :
    SkeinReducesTo (Finsupp.single nestedCircles.ambientClass 1)
      (Finsupp.single (empty 𝓘(ℝ, ℂ) ℂ ∅).ambientClass 4) := by
  have houter : IsSkeinReduction outerCircle
      (Finsupp.single (empty 𝓘(ℝ, ℂ) ℂ ∅).ambientClass (-2)) := by
    refine ⟨fourChart, Or.inr (Or.inl ⟨_, ⟨isPictureIn_outerCircle_four,
      ⟨isEmbedding_fourChart, marks_empty _, ?_⟩, ?_⟩, rfl⟩)⟩
    · rw [support_empty_eq, empty_inter]
      simp
    · rw [support_empty_eq, empty_sdiff, sdiff_eq_empty]
      intro x hx
      rw [mem_support_outerCircle] at hx
      refine Or.inl ⟨⟨4⁻¹ * x, mem_closedBall_zero_iff.2 ?_⟩, ?_, ?_⟩
      · rw [norm_mul, hx]
        norm_num
      · change ‖4⁻¹ * x‖ < 1
        rw [norm_mul, hx]
        norm_num
      · change 4 * (4⁻¹ * x) = x
        rw [← mul_assoc]
        norm_num
  have step1 : ElementarySkeinReduction (Finsupp.single nestedCircles.ambientClass 1)
      (Finsupp.single outerCircle.ambientClass (-2)) :=
    ⟨nestedCircles, _, 0, 1, one_ne_zero, isSkeinReduction_nestedCircles, rfl,
      (add_zero _).symm, by rw [one_smul, add_zero]⟩
  have step2 : ElementarySkeinReduction (Finsupp.single outerCircle.ambientClass (-2))
      (Finsupp.single (empty 𝓘(ℝ, ℂ) ℂ ∅).ambientClass 4) :=
    ⟨outerCircle, _, 0, -2, by norm_num, houter, rfl, (add_zero _).symm, by
      rw [add_zero, Finsupp.smul_single]
      rfl⟩
  exact Relation.ReflTransGen.head step1 (Relation.ReflTransGen.single step2)

/-- The empty chain is allowed: in the once-punctured plane, `0` skein reduces to `0`. -/
theorem skeinReducesTo_zero :
    SkeinReducesTo (0 : AmbientClass 𝓘(ℝ, ℂ) ℂ ({1} : Finset ℂ) →₀ ℤ) 0 :=
  Relation.ReflTransGen.refl

/-- On the torus with one marked point, the far loop skein reduces to `-2` times the empty
diagram, and three times the core loop to `6` times the empty diagram. -/
theorem skeinReducesTo_torusFarLoop_torusCoreLoop :
    SkeinReducesTo (Finsupp.single torusFarLoop.ambientClass 1) (Finsupp.single
        (empty ((𝓡 1).prod (𝓡 1)) (Circle × Circle) {(1, 1)}).ambientClass (-2)) ∧
      SkeinReducesTo (Finsupp.single torusCoreLoop.ambientClass 3) (Finsupp.single
        (empty ((𝓡 1).prod (𝓡 1)) (Circle × Circle) {(1, 1)}).ambientClass 6) :=
  ⟨Relation.ReflTransGen.single ⟨torusFarLoop, _, 0, 1, one_ne_zero,
      isSkeinReduction_torusFarLoop, rfl, (add_zero _).symm, by rw [one_smul, add_zero]⟩,
    Relation.ReflTransGen.single ⟨torusCoreLoop, _, 0, 3, by norm_num,
      isSkeinReduction_torusCoreLoop, rfl, (add_zero _).symm, by
        rw [add_zero, Finsupp.smul_single]
        rfl⟩⟩

/-- Reductions run forwards only, and a multiple of the empty diagram is fully reduced: it
skein reduces to itself alone. -/
theorem skeinReducesTo_empty_iff (a : ℤ) (z : AmbientClass I S P →₀ ℤ) :
    SkeinReducesTo (Finsupp.single (empty I S P).ambientClass a) z ↔
      z = Finsupp.single (empty I S P).ambientClass a := by
  constructor
  · intro h
    rcases Relation.ReflTransGen.cases_head h with h | ⟨w, hw, -⟩
    · exact h.symm
    · exact absurd hw (not_elementarySkeinReduction_empty a w)
  · rintro rfl
    exact Relation.ReflTransGen.refl

/-- The direction of a chain: the arc that bounds a monogon at the marked point `2` of the plane
skein reduces to `0`, by one step (M), and `0` does not skein reduce to it. -/
theorem skeinReducesTo_monogonArc_zero :
    SkeinReducesTo (Finsupp.single monogonArc.ambientClass 1) 0 ∧
      ¬ SkeinReducesTo 0 (Finsupp.single monogonArc.ambientClass 1) := by
  refine ⟨Relation.ReflTransGen.single ⟨monogonArc, 0, 0, 1, one_ne_zero,
    isSkeinReduction_monogonArc, rfl, (add_zero _).symm, by rw [smul_zero, add_zero]⟩,
    fun h ↦ ?_⟩
  rcases Relation.ReflTransGen.cases_head h with h | ⟨w, hw, -⟩
  · exact one_ne_zero (Finsupp.single_eq_zero.1 h.symm)
  · exact not_elementarySkeinReduction_zero w hw

/-! ### The skein algebra -/

/-- The difference of a diagram and a skein reduction of it is a skein relation. -/
theorem sub_mem_curveSkeinRelations {D : CurveDiagram I S P} {z : AmbientClass I S P →₀ ℤ}
    (h : IsSkeinReduction D z) :
    Finsupp.single D.ambientClass 1 - z ∈ curveSkeinRelations I S P :=
  Submodule.subset_span ⟨D, z, h, rfl⟩

/-- In the skein algebra a diagram equals each of its skein reductions. -/
theorem diagramSkeinClass_eq_of_isSkeinReduction {D : CurveDiagram I S P}
    {z : AmbientClass I S P →₀ ℤ} (h : IsSkeinReduction D z) :
    diagramSkeinClass D = Submodule.Quotient.mk z :=
  (Submodule.Quotient.eq _).2 (sub_mem_curveSkeinRelations h)

/-- An elementary skein reduction, with any coefficient, does not change the class in the skein
algebra. -/
theorem mk_eq_of_elementarySkeinReduction {z₁ z₂ : AmbientClass I S P →₀ ℤ}
    (h : ElementarySkeinReduction z₁ z₂) :
    (Submodule.Quotient.mk z₁ : DiagramSkeinAlgebra I S P) = Submodule.Quotient.mk z₂ := by
  obtain ⟨D, z, z₃, a, -, hz, -, rfl, rfl⟩ := h
  have h1 : (Finsupp.single D.ambientClass a : AmbientClass I S P →₀ ℤ) =
      a • Finsupp.single D.ambientClass 1 := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [h1, Submodule.Quotient.mk_add, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_smul]
  exact congrArg (fun x : DiagramSkeinAlgebra I S P ↦ a • x + Submodule.Quotient.mk z₃)
    (diagramSkeinClass_eq_of_isSkeinReduction hz)

/-- Skein reduction does not change the class in the skein algebra: if `z₁` skein reduces to
`z₂`, then the two combinations are equal there. -/
theorem mk_eq_of_skeinReducesTo {z₁ z₂ : AmbientClass I S P →₀ ℤ} (h : SkeinReducesTo z₁ z₂) :
    (Submodule.Quotient.mk z₁ : DiagramSkeinAlgebra I S P) = Submodule.Quotient.mk z₂ := by
  induction h with
  | refl => rfl
  | tail _ h2 ih => exact ih.trans (mk_eq_of_elementarySkeinReduction h2)

/-- Ambient isotopic diagrams have the same class in the skein algebra. -/
theorem diagramSkeinClass_eq_of_ambientIsotopic {D D' : CurveDiagram I S P}
    (h : D.AmbientIsotopic D') : diagramSkeinClass D = diagramSkeinClass D' := by
  rw [diagramSkeinClass, diagramSkeinClass, ambientClass_eq_of_ambientIsotopic h]

/-- (U) In the skein algebra of the once-punctured plane, the far loop is `-2`. -/
theorem diagramSkeinClass_farLoop :
    diagramSkeinClass farLoop = (-2 : ℤ) • diagramSkeinClass (empty 𝓘(ℝ, ℂ) ℂ {1}) := by
  rw [diagramSkeinClass_eq_of_isSkeinReduction isSkeinReduction_farLoop, diagramSkeinClass,
    ← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- (P) In the skein algebra of the once-punctured plane, the core loop is `2`. -/
theorem diagramSkeinClass_coreLoop :
    diagramSkeinClass coreLoop = (2 : ℤ) • diagramSkeinClass (empty 𝓘(ℝ, ℂ) ℂ {1}) := by
  rw [diagramSkeinClass_eq_of_isSkeinReduction isSkeinReduction_coreLoop, diagramSkeinClass,
    ← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- (U) In the skein algebra of the torus with one marked point, the far loop is `-2`. -/
theorem diagramSkeinClass_torusFarLoop :
    diagramSkeinClass torusFarLoop = (-2 : ℤ) • diagramSkeinClass
      (empty ((𝓡 1).prod (𝓡 1)) (Circle × Circle) {(1, 1)}) := by
  rw [diagramSkeinClass_eq_of_isSkeinReduction isSkeinReduction_torusFarLoop, diagramSkeinClass,
    ← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- (P) In the skein algebra of the torus with one marked point, the core loop is `2`. -/
theorem diagramSkeinClass_torusCoreLoop :
    diagramSkeinClass torusCoreLoop = (2 : ℤ) • diagramSkeinClass
      (empty ((𝓡 1).prod (𝓡 1)) (Circle × Circle) {(1, 1)}) := by
  rw [diagramSkeinClass_eq_of_isSkeinReduction isSkeinReduction_torusCoreLoop,
    diagramSkeinClass, ← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- On the torus with one marked point, the relation (U) of the far loop is one of the skein
relations: `⟨far loop⟩ + 2⟨∅⟩`. -/
theorem single_torusFarLoop_add_mem_curveSkeinRelations :
    Finsupp.single torusFarLoop.ambientClass 1 + Finsupp.single
        (empty ((𝓡 1).prod (𝓡 1)) (Circle × Circle) {(1, 1)}).ambientClass 2 ∈
      curveSkeinRelations ((𝓡 1).prod (𝓡 1)) (Circle × Circle) {(1, 1)} := by
  have h := sub_mem_curveSkeinRelations isSkeinReduction_torusFarLoop
  rwa [sub_eq_add_neg, ← Finsupp.single_neg, neg_neg] at h

/-- (U) In the skein algebra of the plane, two nested circles are `-2` times one circle. -/
theorem diagramSkeinClass_nestedCircles :
    diagramSkeinClass nestedCircles = (-2 : ℤ) • diagramSkeinClass outerCircle := by
  rw [diagramSkeinClass_eq_of_isSkeinReduction isSkeinReduction_nestedCircles, diagramSkeinClass,
    ← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- (M) In the skein algebra of the plane with the marked point `2`, the monogon is `0`. -/
theorem diagramSkeinClass_monogonArc : diagramSkeinClass monogonArc = 0 := by
  rw [diagramSkeinClass_eq_of_isSkeinReduction isSkeinReduction_monogonArc,
    Submodule.Quotient.mk_zero]

/-- (C) In the skein algebra of the plane with the marked points `1`, `-1`, `i`, `-i`, the
crossed arcs are the sum of their two resolutions. -/
theorem diagramSkeinClass_crossedArcs :
    diagramSkeinClass crossedArcs = diagramSkeinClass (resolvedArcs Complex.I (Or.inl rfl)) +
      diagramSkeinClass (resolvedArcs (-Complex.I) (Or.inr rfl)) := by
  rw [diagramSkeinClass_eq_of_isSkeinReduction isSkeinReduction_crossedArcs,
    Submodule.Quotient.mk_add]
  rfl

/-- The universal property of the skein algebra: an additive map on the formal combinations of
diagrams which gives a diagram and each of its skein reductions the same value factors through
the skein algebra, in one way. -/
theorem existsUnique_lift {M : Type*} [AddCommGroup M]
    (f : (AmbientClass I S P →₀ ℤ) →ₗ[ℤ] M)
    (hf : ∀ (D : CurveDiagram I S P) (z : AmbientClass I S P →₀ ℤ), IsSkeinReduction D z →
      f (Finsupp.single D.ambientClass 1) = f z) :
    ∃! g : DiagramSkeinAlgebra I S P →ₗ[ℤ] M,
      ∀ D : CurveDiagram I S P, g (diagramSkeinClass D) = f (Finsupp.single D.ambientClass 1) := by
  have hker : curveSkeinRelations I S P ≤ LinearMap.ker f := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨D, z, hz, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hf D z hz, sub_self]
  refine ⟨(curveSkeinRelations I S P).liftQ f hker, fun D ↦ rfl, fun g hg ↦ ?_⟩
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext fun x a ↦ ?_)
  induction x using Quot.ind with
  | _ D =>
    have h1 : (Finsupp.single (Quot.mk _ D) a : AmbientClass I S P →₀ ℤ) =
        a • Finsupp.single D.ambientClass 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rfl
    rw [h1, map_smul, map_smul]
    exact congrArg (a • ·) (hg D)

/-- The parity of the coefficient of the empty diagram passes to the skein algebra: an additive
map from the skein algebra to the integers modulo `2` sends the class of the empty diagram
to `1`. -/
theorem exists_parity :
    ∃ g : DiagramSkeinAlgebra I S P →ₗ[ℤ] ZMod 2, g (diagramSkeinClass (empty I S P)) = 1 := by
  classical
  have hf : ∀ (D : CurveDiagram I S P) (z : AmbientClass I S P →₀ ℤ), IsSkeinReduction D z →
      ((Int.castAddHom (ZMod 2)).toIntLinearMap ∘ₗ
        Finsupp.lapply (empty I S P).ambientClass) (Finsupp.single D.ambientClass 1) =
      ((Int.castAddHom (ZMod 2)).toIntLinearMap ∘ₗ
        Finsupp.lapply (empty I S P).ambientClass) z := by
    intro D z hz
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lapply_apply,
      AddMonoidHom.coe_toIntLinearMap, Int.coe_castAddHom,
      Finsupp.single_eq_of_ne hz.ambientClass_ne_empty.symm, Int.cast_zero]
    exact ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 hz.even_apply_empty.two_dvd).symm
  obtain ⟨g, hg, -⟩ := existsUnique_lift _ hf
  refine ⟨g, ?_⟩
  rw [hg (empty I S P)]
  simp

/-- In the skein algebra of the once-punctured plane, the class of the empty diagram has odd
parity. -/
theorem exists_parity_puncturedPlane :
    ∃ g : DiagramSkeinAlgebra 𝓘(ℝ, ℂ) ℂ ({1} : Finset ℂ) →ₗ[ℤ] ZMod 2,
      g (diagramSkeinClass (empty 𝓘(ℝ, ℂ) ℂ {1})) = 1 :=
  exists_parity

/-- The skein algebra is not zero: the class of the empty diagram, its unit, is not `0`. -/
theorem diagramSkeinClass_empty_ne_zero : diagramSkeinClass (empty I S P) ≠ 0 := fun h0 ↦ by
  obtain ⟨g, hg⟩ := exists_parity (I := I) (S := S) (P := P)
  rw [h0, map_zero] at hg
  exact zero_ne_one hg

/-- The unit of the skein algebra is the class of the empty diagram, and it is not `0`. -/
theorem one_ne_zero' : (1 : DiagramSkeinAlgebra I S P) ≠ 0 :=
  diagramSkeinClass_empty_ne_zero

/-- The skein algebra does not collapse: in the plane with the marked point `2`, the class of the
monogon, which is `0`, is not the class of the empty diagram, which is the unit. -/
theorem diagramSkeinClass_empty_ne_monogonArc :
    diagramSkeinClass (empty 𝓘(ℝ, ℂ) ℂ {2}) ≠ diagramSkeinClass monogonArc := by
  rw [diagramSkeinClass_monogonArc]
  exact diagramSkeinClass_empty_ne_zero

/-- In the skein algebra of the torus with one marked point, the far loop, which is `-2`, is not
the class of the empty diagram, which is the unit: `3` is not `0` there. -/
theorem diagramSkeinClass_torusFarLoop_ne_empty :
    diagramSkeinClass torusFarLoop ≠
      diagramSkeinClass (empty ((𝓡 1).prod (𝓡 1)) (Circle × Circle) {(1, 1)}) := fun h ↦ by
  obtain ⟨g, hg⟩ := exists_parity (I := (𝓡 1).prod (𝓡 1)) (S := Circle × Circle)
    (P := {(1, 1)})
  have h1 := congrArg g h
  rw [diagramSkeinClass_torusFarLoop, map_smul, hg] at h1
  revert h1
  decide

/-- The classes of the diagrams span the skein algebra. -/
theorem span_range_diagramSkeinClass :
    Submodule.span ℤ (range (diagramSkeinClass (I := I) (S := S) (P := P))) = ⊤ := by
  refine eq_top_iff.2 ?_
  rintro x -
  induction x using Submodule.Quotient.induction_on with
  | _ z =>
    induction z using Finsupp.induction_linear with
    | zero => exact Submodule.zero_mem _
    | add z₁ z₂ h1 h2 => exact Submodule.add_mem _ h1 h2
    | single x a =>
      induction x using Quot.ind with
      | _ D =>
        have h1 : (Finsupp.single (Quot.mk _ D) a : AmbientClass I S P →₀ ℤ) =
            a • Finsupp.single D.ambientClass 1 := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
          rfl
        rw [h1, Submodule.Quotient.mk_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨D, rfl⟩)

end Kauffman

namespace IntegerLamination

open Set CurveDiagram
open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S}

/-! ### Integer laminations -/

/-- There is an empty integer lamination. -/
theorem exists_pairs_eq_empty : ∃ L : IntegerLamination I S P, L.pairs = ∅ :=
  ⟨⟨∅, fun _ h ↦ absurd h (Finset.notMem_empty _), fun _ h ↦ absurd h (Finset.notMem_empty _),
    by simp, by simp⟩, rfl⟩

/-- A positive multiple of one irreducible diagram with one component is an integer
lamination. -/
theorem exists_pairs_eq_singleton (a : ℕ+) (D : CurveDiagram I S P) (hc : D.Connected)
    (hD : D.IsIrreducible) : ∃ L : IntegerLamination I S P, L.pairs = {(a, D)} :=
  ⟨⟨{(a, D)}, fun p hp ↦ by rw [Finset.mem_singleton.1 hp]; exact hc,
    fun p hp ↦ by rw [Finset.mem_singleton.1 hp]; exact hD, by simp, by simp⟩, rfl⟩

/-- In the plane with the marks `0` and `1`, the arc from the mark `0` to the mark `1`, taken
twice, is an integer lamination. -/
theorem exists_pairs_eq_unitArc :
    ∃ L : IntegerLamination 𝓘(ℝ, ℂ) ℂ ({0, 1} : Finset ℂ), L.pairs = {(2, unitArc)} :=
  exists_pairs_eq_singleton 2 unitArc connected_unitArc isIrreducible_unitArc

/-- An integer lamination on a compact surface: on the torus with the marked points `(1, 1)` and
`(-1, 1)`, each positive multiple of the arc from the first mark to the second is an integer
lamination. -/
theorem exists_pairs_eq_torusArc (a : ℕ+) :
    ∃ L : IntegerLamination ((𝓡 1).prod (𝓡 1)) (Circle × Circle) torusArcMarks,
      L.pairs = {(a, torusArc)} :=
  exists_pairs_eq_singleton a torusArc connected_torusArc isIrreducible_torusArc

/-- An arc with both ends at one mark may be a curve of an integer lamination: in the plane
with the marks `0` and `1`, the lasso from the mark `1` back to it round the mark `0`, taken
three times, is an integer lamination. -/
theorem exists_pairs_eq_lassoArc :
    ∃ L : IntegerLamination 𝓘(ℝ, ℂ) ℂ ({0, 1} : Finset ℂ), L.pairs = {(3, lassoArc)} :=
  exists_pairs_eq_singleton 3 lassoArc connected_lassoArc isIrreducible_lassoArc_not_monogonArc.1

/-- Agreement with `MarkedSurface.IsIntegerLamination`, the notion of an integer lamination for
diagrams taken as subsets of the surface, where a lamination is the function that takes each of
its curves to its weight: twice the arc from the mark `0` to the mark `1` is an integer
lamination in both senses. -/
theorem exists_pairs_eq_unitArc_and_isIntegerLamination :
    (∃ L : IntegerLamination 𝓘(ℝ, ℂ) ℂ ({0, 1} : Finset ℂ), L.pairs = {(2, unitArc)}) ∧
      MarkedSurface.IsIntegerLamination (↑({0, 1} : Finset ℂ))
        (Finsupp.single unitArc.support 2) :=
  ⟨exists_pairs_eq_unitArc, isIntegerLamination_single_support_unitArc two_ne_zero⟩

open scoped Classical in
/-- Two irreducible diagrams with one component each, which meet at marked points only and are
not ambient isotopic, form an integer lamination, with any two multiplicities. -/
theorem exists_pairs_eq_pair (a b : ℕ+) {D D' : CurveDiagram I S P} (hc : D.Connected)
    (hc' : D'.Connected) (hD : D.IsIrreducible) (hD' : D'.IsIrreducible)
    (hdis : D.support ∩ D'.support ⊆ ↑P) (h : ¬ D.AmbientIsotopic D')
    (h' : ¬ D'.AmbientIsotopic D) :
    ∃ L : IntegerLamination I S P, L.pairs = {(a, D), (b, D')} := by
  refine ⟨⟨{(a, D), (b, D')}, fun p hp ↦ ?_, fun p hp ↦ ?_, ?_, ?_⟩, rfl⟩
  · rcases Finset.mem_insert.1 hp with rfl | hp
    · exact hc
    · rw [Finset.mem_singleton.1 hp]
      exact hc'
  · rcases Finset.mem_insert.1 hp with rfl | hp
    · exact hD
    · rw [Finset.mem_singleton.1 hp]
      exact hD'
  · rw [Finset.coe_pair, Set.pairwise_pair]
    exact fun _ ↦ ⟨hdis, by rwa [inter_comm]⟩
  · rw [Finset.coe_pair, Set.pairwise_pair]
    exact fun _ ↦ ⟨h, h'⟩

open scoped Classical in
/-- An integer lamination with two curves: in the plane with the marks `0` and `1`, the arc from
`0` to `1`, taken twice, and the loop round both marks, taken three times. The two curves do
not meet, and an arc is not ambient isotopic to a loop. -/
theorem exists_pairs_eq_unitArc_pairLoop :
    ∃ L : IntegerLamination 𝓘(ℝ, ℂ) ℂ ({0, 1} : Finset ℂ),
      L.pairs = {(2, unitArc), (3, pairLoop)} :=
  exists_pairs_eq_pair 2 3 connected_unitArc connected_pairLoop isIrreducible_unitArc
    isIrreducible_pairLoop_not_markLoop.1
    (by rw [support_unitArc_inter_pairLoop]; exact empty_subset _)
    (fun h ↦ one_ne_zero h.nA_eq) fun h ↦ zero_ne_one h.nA_eq

open scoped Classical in
/-- Two curves of an integer lamination may share a marked end point: in the plane with the
marks `-2`, `0` and `1`, the arc from `-2` to `0` and the arc from `0` to `1`, taken twice, form
an integer lamination. They meet at the mark `0` only, and they are not ambient isotopic, since
an ambient isotopy fixes the marks. -/
theorem exists_pairs_eq_leftArc_rightArc :
    ∃ L : IntegerLamination 𝓘(ℝ, ℂ) ℂ ({-2, 0, 1} : Finset ℂ),
      L.pairs = {(1, leftArc), (2, rightArc)} :=
  exists_pairs_eq_pair 1 2 (connected_lineArc _ _ _ _ _ _ _) (connected_lineArc _ _ _ _ _ _ _)
    isIrreducible_leftArc_rightArc_roundLoop.1 isIrreducible_leftArc_rightArc_roundLoop.2.1
    (by rw [support_leftArc_inter_rightArc]; simp)
    not_ambientIsotopic_leftArc_rightArc.1 not_ambientIsotopic_leftArc_rightArc.2

open scoped Classical in
/-- Curves which cross do not form an integer lamination: in the plane with the marks `-2`, `0`
and `1`, the arc from `-2` to `0` and the loop round the marks `0` and `1` are irreducible, each
has one component, and they are not ambient isotopic, but they cross at the point `-3 / 2`,
which is not a mark. -/
theorem not_exists_pairs_eq_leftArc_roundLoop :
    ¬ ∃ L : IntegerLamination 𝓘(ℝ, ℂ) ℂ ({-2, 0, 1} : Finset ℂ),
      L.pairs = {(1, leftArc), (1, roundLoop)} := by
  rintro ⟨L, hL⟩
  have h1 : ((1 : ℕ+), leftArc) ∈ L.pairs := by
    rw [hL]
    exact Finset.mem_insert_self _ _
  have h2 : ((1 : ℕ+), roundLoop) ∈ L.pairs := by
    rw [hL]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hne : ((1 : ℕ+), leftArc) ≠ (1, roundLoop) := fun h ↦
    one_ne_zero (congrArg (fun p : ℕ+ × CurveDiagram 𝓘(ℝ, ℂ) ℂ ({-2, 0, 1} : Finset ℂ) ↦ p.2.nA) h)
  exact neg_three_halves_mem_support.2
    (L.disjoint h1 h2 hne neg_three_halves_mem_support.1)

/-- The bent arc, the parabola arc `t ↦ t + t (1 - t) i` from the mark `0` to the mark `1`, is
an integer lamination by itself, as the unit arc is: it has one component, no crossing and no
reducible component. -/
theorem exists_pairs_eq_bentArc :
    ∃ L : IntegerLamination 𝓘(ℝ, ℂ) ℂ ({0, 1} : Finset ℂ), L.pairs = {(1, bentArc)} :=
  exists_pairs_eq_singleton 1 bentArc connected_bentArc complexity_bentArc

open scoped Classical in
/-- The curves of an integer lamination are pairwise not ambient isotopic, which asks more than
distinct diagrams. In the plane with the marks `0` and `1`, the unit arc and the bent arc are two
different diagrams, each is an integer lamination by itself, and they meet at the two marks
only; but the bent arc is ambient isotopic to the unit arc, so the two arcs together do not form
an integer lamination. -/
theorem not_exists_pairs_eq_unitArc_bentArc :
    ¬ ∃ L : IntegerLamination 𝓘(ℝ, ℂ) ℂ ({0, 1} : Finset ℂ),
      L.pairs = {(1, unitArc), (1, bentArc)} := by
  rintro ⟨L, hL⟩
  have h1 : ((1 : ℕ+), unitArc) ∈ L.pairs := by
    rw [hL]
    exact Finset.mem_insert_self _ _
  have h2 : ((1 : ℕ+), bentArc) ∈ L.pairs := by
    rw [hL]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  exact L.not_ambientIsotopic h1 h2 (fun h ↦ unitArc_ne_bentArc (congrArg Prod.snd h))
    ambientIsotopic_unitArc_bentArc

/-- A diagram enters an integer lamination with one multiplicity only: it is ambient isotopic
to itself. -/
theorem eq_of_mem_pairs (L : IntegerLamination I S P) {a b : ℕ+} {D : CurveDiagram I S P}
    (ha : (a, D) ∈ L.pairs) (hb : (b, D) ∈ L.pairs) : a = b := by
  by_contra hab
  exact L.not_ambientIsotopic ha hb (fun h ↦ hab (congrArg Prod.fst h)) (ambientIsotopic_refl D)

/-- The diagrams of an integer lamination have no crossing. -/
theorem cross_eq_empty (L : IntegerLamination I S P) {p : ℕ+ × CurveDiagram I S P}
    (hp : p ∈ L.pairs) : p.2.cross.ncard = 0 :=
  IsIrreducible.cross_ncard_eq_zero (L.isIrreducible p hp)

/-- The core loop of the once-punctured plane, a loop round the puncture, enters no integer
lamination. -/
theorem ne_coreLoop_of_mem_pairs (L : IntegerLamination 𝓘(ℝ, ℂ) ℂ ({1} : Finset ℂ))
    {p : ℕ+ × CurveDiagram 𝓘(ℝ, ℂ) ℂ ({1} : Finset ℂ)} (hp : p ∈ L.pairs) : p.2 ≠ coreLoop :=
  fun h ↦ isSimple_coreLoop_not_isIrreducible.2 (h ▸ L.isIrreducible p hp)

/-- The empty diagram, which has no component, enters no integer lamination. -/
theorem ne_empty_of_mem_pairs (L : IntegerLamination 𝓘(ℝ, ℂ) ℂ ({1} : Finset ℂ))
    {p : ℕ+ × CurveDiagram 𝓘(ℝ, ℂ) ℂ ({1} : Finset ℂ)} (hp : p ∈ L.pairs) :
    p.2 ≠ empty 𝓘(ℝ, ℂ) ℂ {1} := fun h ↦ by
  have h1 : p.2.nA + p.2.nL = 1 := L.connected p hp
  rw [h] at h1
  exact zero_ne_one h1

end IntegerLamination
