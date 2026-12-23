/-
Tests for homotopy of curve diagrams.
-/
import Canon.Skein.Diagram.HomotopyOfDiagrams
import Canon.Lemmas.CurveDiagram.Homotopic
import Canon.Lemmas.CurveDiagram.PuncturedPlane

/-!
# Tests for `CurveDiagram.HomotopicDiagrams`

The first part gives the properties of homotopy of diagrams on every marked surface: it agrees
with `CurveDiagram.Homotopic` of the library; every diagram is homotopic to itself; and
homotopic diagrams have the same number of arcs and the same number of loops.

The second part gives examples on the plane. On the once-punctured plane the kinked loop, a
limaçon with one crossing, and the core loop, which has no crossing, are homotopic to each
other, so that the number of crossings is not kept along a homotopy; the core loop is not
homotopic to the far loop, a circle that does not surround the marked point, nor to the empty
diagram. On the plane without marked points the two circles are homotopic: it is the marked
point which keeps them apart.
-/

namespace CurveDiagram

open Set
open scoped Manifold

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S} {D D' : CurveDiagram I S P}

/-- Two diagrams are homotopic exactly when they are homotopic in the sense of the library. -/
theorem homotopicDiagrams_iff_homotopic : D.HomotopicDiagrams D' ↔ D.Homotopic D' := by
  constructor
  · rintro ⟨F, hF, hpair, h0, h1⟩
    have hcl : ∀ t : ℝ, max 0 (min 1 t) ∈ Icc (0 : ℝ) 1 := fun t ↦
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hid : ∀ t ∈ Icc (0 : ℝ) 1, max 0 (min 1 t) = t := fun t ht ↦ by
      rw [min_eq_right ht.2, max_eq_right ht.1]
    have hone : (fun c s ↦ F (max 0 (min 1 (1 : ℝ))) c s) = F 1 := by
      rw [hid 1 ⟨zero_le_one, le_rfl⟩]
    exact ⟨{ F := fun c q ↦ F (max 0 (min 1 q.1)) c q.2
             continuousOn := fun c ↦ (hF c).congr fun q hq ↦ by
               change F (max 0 (min 1 q.1)) c q.2 = F q.1 c q.2
               rw [hid q.1 hq.1]
             zero := fun c s hs ↦ by
               change F (max 0 (min 1 (0 : ℝ))) c s = D.path c s
               rw [hid 0 ⟨le_rfl, zero_le_one⟩]
               exact h0 c s hs
             one := by
               change D.IsReparam (fun c s ↦ F (max 0 (min 1 (1 : ℝ))) c s) D'
               rw [hone]
               exact h1
             periodic := fun j t ↦ (hpair _ (hcl t)).2.1 j
             end_mem := fun i t ht ↦ by
               change F (max 0 (min 1 t)) (.inl i) 0 ∈ P ∧ F (max 0 (min 1 t)) (.inl i) 1 ∈ P
               rw [hid t ht]
               exact (hpair t ht).2.2.1 i
             notMem := fun c t ht s hs ↦ by
               change F (max 0 (min 1 t)) c s ∉ P
               rw [hid t ht]
               exact (hpair t ht).2.2.2 c s hs }⟩
  · rintro ⟨d⟩
    exact ⟨fun t c s ↦ d.F c (t, s), d.continuousOn, fun t ht ↦
      ⟨fun c ↦ (d.continuousOn c).comp (continuous_const.prodMk continuous_id).continuousOn
        fun s hs ↦ ⟨ht, hs⟩, fun j ↦ d.periodic j t, fun i ↦ d.end_mem i t ht,
        fun c ↦ d.notMem c t ht⟩, d.zero, d.one⟩

/-- Every diagram is homotopic to itself. -/
theorem homotopicDiagrams_refl (D : CurveDiagram I S P) : D.HomotopicDiagrams D :=
  homotopicDiagrams_iff_homotopic.2 (homotopic_refl D)

/-- Homotopic diagrams have the same number of arcs. -/
theorem HomotopicDiagrams.nA_eq (h : D.HomotopicDiagrams D') : D.nA = D'.nA :=
  (homotopicDiagrams_iff_homotopic.1 h).nA_eq

/-- Homotopic diagrams have the same number of loops. -/
theorem HomotopicDiagrams.nL_eq (h : D.HomotopicDiagrams D') : D.nL = D'.nL :=
  (homotopicDiagrams_iff_homotopic.1 h).nL_eq

end General

/-! ### The once-punctured plane -/

/-- The kinked loop is homotopic to the core loop, and the two have different numbers of
crossings: one and none. -/
theorem homotopicDiagrams_kinkedLoop_coreLoop :
    kinkedLoop.HomotopicDiagrams coreLoop ∧ kinkedLoop.cross.ncard = 1 ∧
      coreLoop.cross.ncard = 0 :=
  ⟨homotopicDiagrams_iff_homotopic.2 homotopic_kinkedLoop_coreLoop,
    by rw [cross_kinkedLoop, ncard_singleton], by rw [cross_coreLoop, ncard_empty]⟩

/-- The core loop is homotopic to the kinked loop. -/
theorem homotopicDiagrams_coreLoop_kinkedLoop : coreLoop.HomotopicDiagrams kinkedLoop :=
  homotopicDiagrams_iff_homotopic.2 homotopic_coreLoop_kinkedLoop

/-- The core loop, which surrounds the marked point, is not homotopic to the far loop, which
does not: a homotopy of diagrams never passes over a marked point. -/
theorem not_homotopicDiagrams_coreLoop_farLoop : ¬ coreLoop.HomotopicDiagrams farLoop :=
  fun h ↦ not_homotopic_coreLoop_farLoop (homotopicDiagrams_iff_homotopic.1 h)

/-- The core loop is not homotopic to the empty diagram. -/
theorem not_homotopicDiagrams_coreLoop_empty :
    ¬ coreLoop.HomotopicDiagrams (empty 𝓘(ℝ, ℂ) ℂ ({1} : Finset ℂ)) :=
  fun h ↦ one_ne_zero h.nL_eq

/-- On the plane without marked points, the unit circle round `1` is homotopic to the circle of
radius `1 / 2` round `-1`. -/
theorem homotopicDiagrams_circleLoop_of_empty :
    (circleLoop ∅ 1 1 one_ne_zero fun _ ↦ Finset.notMem_empty _).toCurveDiagram.HomotopicDiagrams
      (circleLoop ∅ (-1) (1 / 2) (by norm_num) fun _ ↦ Finset.notMem_empty _).toCurveDiagram :=
  homotopicDiagrams_iff_homotopic.2 <| PlaneLoop.homotopic _ _
    (fun q ↦ ((1 - q.1 : ℝ) : ℂ) * (1 + 1 * Complex.exp (2 * Real.pi * Complex.I * q.2)) +
      (q.1 : ℂ) * (-1 + 1 / 2 * Complex.exp (2 * Real.pi * Complex.I * q.2)))
    (by fun_prop) (fun s ↦ by simp [circleLoop]) (fun s ↦ by simp [circleLoop])
    (fun t s ↦ by simp only [exp_two_pi_I_mul_add_one]) fun _ _ _ ↦ Finset.notMem_empty _

end CurveDiagram
