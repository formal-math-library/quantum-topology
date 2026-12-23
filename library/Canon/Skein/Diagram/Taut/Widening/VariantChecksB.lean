import Canon.Skein.Diagram.Taut
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Topology.Subpath
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

namespace CurveDiagram.VariantChecks

open Set Topology
open scoped Manifold ContDiff

/-- As it stood:
The plane `ℂ` is a surface. -/
instance : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩

/-- As it stood:
Two interior points of the one-arc parameter space with the same image `s ↦ (s : ℂ)` are
equal. -/
theorem eq_of_ofReal_eq (a b : (Fin 1 ⊕ Fin 0) × ℝ) (h : (a.2 : ℂ) = b.2) : a = b := by
  obtain ⟨i | i, s⟩ := a
  · obtain ⟨j | j, t⟩ := b
    · obtain rfl := Subsingleton.elim i j
      rw [show s = t from Complex.ofReal_inj.1 h]
    · exact j.elim0
  · exact i.elim0

/-- As it stood:
The straight arc `s ↦ (s : ℂ)` from `0` to `1` in `ℂ` with the marks `{0, 1}`, a one-arc
diagram. -/
noncomputable def straightArc : CurveDiagram 𝓘(ℝ, ℂ) ℂ ({0, 1} : Finset ℂ) where
  nA := 1
  nL := 0
  path _ s := s
  contMDiffOn _ := Complex.ofRealCLM.contDiff.contMDiff.contMDiffOn
  mfderivWithin_ne_zero c s hs := by
    rcases c with i | j
    · change mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) Complex.ofRealCLM (Icc 0 1) s ≠ 0 at *
      rw [mfderivWithin_eq_fderivWithin,
        Complex.ofRealCLM.fderivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
      intro h
      have := congrArg (fun L ↦ L (1 : ℝ)) h
      exact Complex.ofReal_ne_zero.2 one_ne_zero this
    · exact j.elim0
  periodic j := j.elim0
  end_mem _ := by simp
  notMem c s hs := by
    rcases c with i | j
    · have hs : s ∈ Ioo (0 : ℝ) 1 := hs
      simp [ModelWithCorners.Boundaryless.boundary_eq_empty, hs.1.ne', hs.2.ne]
    · exact j.elim0
  simple a b _ _ _ _ hab _ := Or.inl (eq_of_ofReal_eq a b hab)
  transverse a b _ _ hne hab := absurd (eq_of_ofReal_eq a b hab) hne
  doublePoints_finite := finite_empty.subset fun _ ⟨a, b, hne, _, _, hxa, hxb⟩ ↦
    hne (eq_of_ofReal_eq a b (hxa.trans hxb.symm))

/-- As it stood:
On `[0, 1]` the straight arc, as a continuous map `ℝ → ℂ`, is `s ↦ (s : ℂ)`. -/
theorem curve_straightArc {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (i : Fin 1) :
    straightArc.curve (.inl i) s = s := by
  simp [curve, straightArc, projIcc_of_mem _ hs]

/-- As it stood:
The whole straight arc, run forwards from `0` to `1`. -/
noncomputable def straightArcFwd : straightArc.WeakSegment :=
  ⟨.inl (0 : Fin 1), 0, 1, left_mem_Icc.2 zero_le_one, right_mem_Icc.2 zero_le_one, zero_ne_one,
    .inr ⟨rfl, .inl rfl⟩, .inr ⟨rfl, .inr rfl⟩⟩

/-- As it stood:
The whole straight arc, run backwards from `1` to `0`. -/
noncomputable def straightArcBwd : straightArc.WeakSegment :=
  ⟨.inl (0 : Fin 1), 1, 0, right_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one, one_ne_zero,
    .inr ⟨rfl, .inr rfl⟩, .inr ⟨rfl, .inl rfl⟩⟩

/-- As it stood:
The straight arc starts at the mark `0`. -/
theorem curve_straightArc_zero : straightArc.curve (.inl (0 : Fin 1)) 0 = 0 := by
  rw [curve_straightArc (left_mem_Icc.2 zero_le_one), Complex.ofReal_zero]

/-- As it stood:
The straight arc ends at the mark `1`. -/
theorem curve_straightArc_one : straightArc.curve (.inl (0 : Fin 1)) 1 = 1 := by
  rw [curve_straightArc (right_mem_Icc.2 zero_le_one), Complex.ofReal_one]

/-- As it stood:
The tail `[3/4, 1]` of the straight arc lies in the disc of radius `1/2` about the mark `1`. -/
theorem curve_straightArc_mem_closedBall_one {s : ℝ} (hs : s ∈ Icc (3 / 4 : ℝ) 1) :
    straightArc.curve (.inl (0 : Fin 1)) s ∈ Metric.closedBall (1 : ℂ) (1 / 2) := by
  rw [curve_straightArc ⟨by linarith [hs.1], hs.2⟩, Metric.mem_closedBall, dist_eq_norm,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (by linarith [hs.2])]
  linarith [hs.1]

/-- As it stood:
The head `[0, 1/4]` of the straight arc lies in the disc of radius `1/2` about the mark `0`. -/
theorem curve_straightArc_mem_closedBall_zero {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 4)) :
    straightArc.curve (.inl (0 : Fin 1)) s ∈ Metric.closedBall (0 : ℂ) (1 / 2) := by
  rw [curve_straightArc ⟨hs.1, by linarith [hs.2]⟩, Metric.mem_closedBall, dist_zero_right,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
  linarith [hs.2]

/-- As it stood:
The closed disc of radius `1/2` about `c ∈ ℂ` is a closed disc: the image of the unit disc
under `z ↦ c + z / 2`. -/
theorem isClosedDisc_closedBall_half (c : ℂ) : IsClosedDisc ℂ (Metric.closedBall c (1 / 2)) := by
  refine ⟨fun z ↦ c + z / 2, ?_, ?_⟩
  · convert ((Homeomorph.addLeft c).isEmbedding.comp
      (Homeomorph.mulRight₀ (1 / 2 : ℂ) (by norm_num)).isEmbedding).comp IsEmbedding.subtypeVal
      using 1
    funext z
    simp [div_eq_mul_inv]
  · ext w
    simp only [mem_range, Subtype.exists, Metric.mem_closedBall, dist_eq_norm, sub_zero]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [add_sub_cancel_left, norm_div, Complex.norm_two]
      linarith
    · intro hw
      refine ⟨2 * (w - c), ?_, by ring⟩
      rw [norm_mul, Complex.norm_two]
      linarith

end CurveDiagram.VariantChecks

