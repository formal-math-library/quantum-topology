/-
Tests of `FramedTangleB` and `FramedTangleB.IsBlackboard`: the framing is a nowhere-zero field
that projects to a nowhere-zero normal field; its values at the end points; the framed tangles
that meet the faces of the box orthogonally; explicit framed tangles with their framing
vectors; data that are not framings; which tangles carry the blackboard framing; the framings
of a tangle are counted by integers; framed tangles without arcs are the framed links of
`Canon.Knot.Framed` in the open box; framed tangles are the framed tangles with a skeleton of
`Canon.Topology.Knot.Tangle.Basic` with the opposite framing; up to isotopy the framed tangles are
those with orthogonal ends.
-/
import Canon.Tangle.Framed
import Canon.Tangle.Diagram
import Canon.Lemmas.Supplements.Tangle.OrthogonalEnds
import Canon.Lemmas.Tangle.FramedExamples
import Canon.Lemmas.Tangle.FramedNormalForm
import Canon.Lemmas.Tangle.FramedTurn
import Canon.Lemmas.Tangle.LinkingExamples
import Canon.Lemmas.Tangle.RoughFrame
import Canon.Lemmas.Tangle.SkeletonLink
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

namespace FramedTangleB

open Set
open scoped ContDiff

variable {a c : ℕ}

/-! ### The framing is nowhere zero and nowhere tangent -/

/-- The framing vector of an arc never vanishes. -/
theorem arcFrame_ne_zero (F : FramedTangleB a c) (i : Fin a) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    F.arcFrame i t ≠ 0 := by
  simpa using F.arcFrame_not_tangent i t ht 0

/-- The framing vector of a closed component never vanishes. -/
theorem circleFrame_ne_zero (F : FramedTangleB a c) (j : Fin c) (t : ℝ) :
    F.circleFrame j t ≠ 0 := by
  simpa using F.circleFrame_not_tangent j t 0

/-- Along an arc, the velocity vector and the framing vector are linearly independent. -/
theorem arc_linearIndependent (F : FramedTangleB a c) (i : Fin a) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![deriv (F.arc i) t, F.arcFrame i t] := by
  rw [LinearIndependent.pair_iff' (F.arc_deriv_ne_zero i t ht)]
  intro r hr
  exact F.arcFrame_not_tangent i t ht r hr.symm

/-- Along a closed component, the velocity vector and the framing vector are linearly
independent. -/
theorem circle_linearIndependent (F : FramedTangleB a c) (j : Fin c) (t : ℝ) :
    LinearIndependent ℝ ![deriv (F.circle j) t, F.circleFrame j t] := by
  rw [LinearIndependent.pair_iff' (F.circle_deriv_ne_zero j t)]
  intro r hr
  exact F.circleFrame_not_tangent j t r hr.symm

/-- A vector that is not a multiple of a non-zero vector `v` is the sum of a non-zero vector
perpendicular to `v` and of a multiple of `v`. -/
theorem exists_normal_part {v ν : ℝ × ℝ × ℝ} (hv : v ≠ 0) (hν : ∀ r : ℝ, ν ≠ r • v) :
    ∃ n : ℝ × ℝ × ℝ, n ≠ 0 ∧ (∃ r : ℝ, ν = n + r • v) ∧
      n.1 * v.1 + n.2.1 * v.2.1 + n.2.2 * v.2.2 = 0 := by
  have hq : v.1 * v.1 + v.2.1 * v.2.1 + v.2.2 * v.2.2 ≠ 0 := by
    intro hq
    have h1 := mul_self_nonneg v.1
    have h2 := mul_self_nonneg v.2.1
    have h3 := mul_self_nonneg v.2.2
    exact hv (Prod.ext (mul_self_eq_zero.1 (by linarith))
      (Prod.ext (mul_self_eq_zero.1 (by linarith)) (mul_self_eq_zero.1 (by linarith))))
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r * (v.1 * v.1 + v.2.1 * v.2.1 + v.2.2 * v.2.2) =
      ν.1 * v.1 + ν.2.1 * v.2.1 + ν.2.2 * v.2.2 :=
    ⟨_, div_mul_cancel₀ _ hq⟩
  refine ⟨ν - r • v, fun h0 => hν r (sub_eq_zero.1 h0), ⟨r, by simp⟩, ?_⟩
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination (-1 : ℝ) * hr

/-- The framing vector of an arc is the sum of a non-zero vector perpendicular to the velocity
and of a multiple of the velocity: the framing projects to a nowhere-zero normal field. -/
theorem arcFrame_normal_part (F : FramedTangleB a c) (i : Fin a) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ n : ℝ × ℝ × ℝ, n ≠ 0 ∧ (∃ r : ℝ, F.arcFrame i t = n + r • deriv (F.arc i) t) ∧
      n.1 * (deriv (F.arc i) t).1 + n.2.1 * (deriv (F.arc i) t).2.1 +
        n.2.2 * (deriv (F.arc i) t).2.2 = 0 :=
  exists_normal_part (F.arc_deriv_ne_zero i t ht) (F.arcFrame_not_tangent i t ht)

/-- The framing vector of a closed component is the sum of a non-zero vector perpendicular to
the velocity and of a multiple of the velocity. -/
theorem circleFrame_normal_part (F : FramedTangleB a c) (j : Fin c) (t : ℝ) :
    ∃ n : ℝ × ℝ × ℝ, n ≠ 0 ∧ (∃ r : ℝ, F.circleFrame j t = n + r • deriv (F.circle j) t) ∧
      n.1 * (deriv (F.circle j) t).1 + n.2.1 * (deriv (F.circle j) t).2.1 +
        n.2.2 * (deriv (F.circle j) t).2.2 = 0 :=
  exists_normal_part (F.circle_deriv_ne_zero j t) (F.circleFrame_not_tangent j t)

/-! ### The framing at the end points -/

/-- The framing vectors at the initial point of an arc of one framed tangle and at the final
point of an arc of another agree, as is needed for stacking framed tangles. -/
theorem arcFrame_zero_eq_arcFrame_one {a' c' : ℕ} (F : FramedTangleB a c) (G : FramedTangleB a' c')
    (i : Fin a) (j : Fin a') : F.arcFrame i 0 = G.arcFrame j 1 := by
  rw [F.arcFrame_zero, G.arcFrame_one]

/-- At the initial point of an arc the framing vector has `y`-coordinate `-1`: it points at
the viewer. -/
theorem arcFrame_zero_snd (F : FramedTangleB a c) (i : Fin a) : (F.arcFrame i 0).2.1 = -1 := by
  rw [F.arcFrame_zero]

/-- At the final point of an arc the framing vector has `y`-coordinate `-1`. -/
theorem arcFrame_one_snd (F : FramedTangleB a c) (i : Fin a) : (F.arcFrame i 1).2.1 = -1 := by
  rw [F.arcFrame_one]

/-- The framing vector at an end point is not the opposite normal `(0, 1, 0)` of the plane of
projection: every end of a ribbon shows the same side. -/
theorem arcFrame_zero_ne (F : FramedTangleB a c) (i : Fin a) : F.arcFrame i 0 ≠ (0, 1, 0) := by
  rw [F.arcFrame_zero]
  intro h
  have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  norm_num at this

/-- The framing vector at an end point is not along the line of the end points: it leaves the
plane of projection, as a blackboard framing does. -/
theorem arcFrame_zero_ne_horizontal (F : FramedTangleB a c) (i : Fin a) (ε : ℝ) :
    F.arcFrame i 0 ≠ (ε, 0, 0) := by
  rw [F.arcFrame_zero]
  intro h
  have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  norm_num at this

/-- An arc of a framed tangle does not leave its initial point in the direction of the
`y`-axis. -/
theorem deriv_arc_zero_not_depth (F : FramedTangleB a c) (i : Fin a) :
    (deriv (F.arc i) 0).1 ≠ 0 ∨ (deriv (F.arc i) 0).2.2 ≠ 0 := by
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  have h0 := F.arcFrame_not_tangent i 0 (by simp) (-((deriv (F.arc i) 0).2.1)⁻¹)
  rw [F.arcFrame_zero] at h0
  exact h0 (TangleB.depth_eq_smul (F.arc_deriv_ne_zero i 0 (by simp)) hcon.1 hcon.2)

/-- An arc of a framed tangle does not arrive at its final point in the direction of the
`y`-axis. -/
theorem deriv_arc_one_not_depth (F : FramedTangleB a c) (i : Fin a) :
    (deriv (F.arc i) 1).1 ≠ 0 ∨ (deriv (F.arc i) 1).2.2 ≠ 0 := by
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  have h0 := F.arcFrame_not_tangent i 1 (by simp) (-((deriv (F.arc i) 1).2.1)⁻¹)
  rw [F.arcFrame_one] at h0
  exact h0 (TangleB.depth_eq_smul (F.arc_deriv_ne_zero i 1 (by simp)) hcon.1 hcon.2)

/-! ### Tangles that meet the faces orthogonally -/

/-- For a framed tangle whose arcs meet the top and the bottom plane orthogonally the framing
vector at every end point of an arc is perpendicular to the arc: there the framing is a normal
vector in the strict sense. -/
theorem arcFrame_perp_of_orthogonal_ends (F : FramedTangleB a c)
    (hF : ∀ i, ∀ e : ℝ, e = 0 ∨ e = 1 →
      (deriv (F.arc i) e).1 = 0 ∧ (deriv (F.arc i) e).2.1 = 0)
    (i : Fin a) (e : ℝ) (he : e = 0 ∨ e = 1) :
    (F.arcFrame i e).1 * (deriv (F.arc i) e).1 + (F.arcFrame i e).2.1 * (deriv (F.arc i) e).2.1 +
      (F.arcFrame i e).2.2 * (deriv (F.arc i) e).2.2 = 0 := by
  have hν : F.arcFrame i e = (0, -1, 0) := by
    rcases he with rfl | rfl
    · exact F.arcFrame_zero i
    · exact F.arcFrame_one i
  rw [hν, (hF i e he).1, (hF i e he).2]
  simp

/-- Framed tangles that meet the faces orthogonally, given by formulas: the twisted strands are
vertical. -/
theorem twistedStrand_orthogonal_ends (h : ℝ) (hh : 0 < h) (k : ℤ) (i : Fin 1) (e : ℝ) :
    (deriv ((twistedStrand h hh k).arc i) e).1 = 0 ∧
      (deriv ((twistedStrand h hh k).arc i) e).2.1 = 0 := by
  have hd : deriv ((twistedStrand h hh k).arc i) e = (0, 0, h) :=
    TangleB.deriv_risingStrand_arc h hh i e
  rw [hd]
  exact ⟨rfl, rfl⟩

/-- As in the category of tangles the arcs may meet the faces at an angle: the straight strand
from `(x₀, 0, h)` to `(x₁, 0, 0)` with `x₀ ≠ x₁`, in the blackboard framing, is a framed tangle
that meets neither face orthogonally. -/
theorem slantedStrand_not_orthogonal_ends (w h : ℝ) (hw : 0 < w) (hh : 0 < h) (x₀ x₁ : ℝ)
    (h₀ : x₀ ∈ Ioo (0 : ℝ) w) (h₁ : x₁ ∈ Ioo (0 : ℝ) w) (hx : x₀ ≠ x₁) (i : Fin 1) (e : ℝ) :
    (deriv ((slantedStrand w h hw hh x₀ x₁ h₀ h₁).arc i) e).1 ≠ 0 := by
  have hd : deriv ((slantedStrand w h hw hh x₀ x₁ h₀ h₁).arc i) e = (x₁ - x₀, 0, -h) :=
    TangleB.deriv_slantCurve x₀ x₁ h e
  rw [hd]
  exact sub_ne_zero.2 hx.symm

/-- The angle at the faces does not affect the classes: every framed tangle can be deformed, with
fixed end points and within the framed tangles, into one that meets the two faces orthogonally. -/
theorem exists_fixedEndIsotopic_orthogonal_ends (T : FramedTangleB a c) :
    ∃ T' : FramedTangleB a c, T.FixedEndIsotopic T' ∧ ∀ i, ∀ e : ℝ, e = 0 ∨ e = 1 →
      (deriv (T'.arc i) e).1 = 0 ∧ (deriv (T'.arc i) e).2.1 = 0 := by
  obtain ⟨T', hiso, hv, -⟩ := T.exists_fixedEndIsotopic_normal
  refine ⟨T', hiso, fun i e he => ?_⟩
  obtain ⟨ε, hε, h⟩ := hv i
  rcases he with rfl | rfl
  · exact h 0 (Or.inl ⟨le_rfl, hε.le⟩)
  · exact h 1 (Or.inr ⟨by linarith, le_rfl⟩)

/-- A normal field of a tangle in the sense of Le and Murakami, smooth, nowhere tangent, with
period `1` on the closed components and with the value `(0, -1, 0)` at every end point, makes
the tangle exactly one framed tangle. On the tangles with vertical velocities at the end points
these are all their framed tangles, and by the test before there is one in every class. -/
theorem existsUnique_of_normalField (T : TangleB a c) (ν : Fin a → ℝ → ℝ × ℝ × ℝ)
    (μ : Fin c → ℝ → ℝ × ℝ × ℝ) (hν : ∀ i, ContDiff ℝ ∞ (ν i)) (hμ : ∀ j, ContDiff ℝ ∞ (μ j))
    (hp : ∀ j, Function.Periodic (μ j) 1)
    (hνt : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, ν i t ≠ r • deriv (T.arc i) t)
    (hμt : ∀ j t, ∀ r : ℝ, μ j t ≠ r • deriv (T.circle j) t)
    (h₀ : ∀ i, ν i 0 = (0, -1, 0)) (h₁ : ∀ i, ν i 1 = (0, -1, 0)) :
    ∃! F : FramedTangleB a c, F.toTangleB = T ∧ F.arcFrame = ν ∧ F.circleFrame = μ :=
  ⟨{ T with
      arcFrame := ν
      circleFrame := μ
      arcFrame_not_tangent := hνt
      arcFrame_zero := h₀
      arcFrame_one := h₁
      arcFrame_contDiff := hν
      circleFrame_not_tangent := hμt
      circleFrame_periodic := hp
      circleFrame_contDiff := hμ }, ⟨rfl, rfl, rfl⟩,
    fun F hF => ext_of hF.1 (fun i t => congrFun (congrFun hF.2.1 i) t)
      fun j t => congrFun (congrFun hF.2.2 j) t⟩

/-! ### Framed tangles with a skeleton: the normalisation of Bar-Natan, Le and Thurston -/

/-- **The link with `FramedTangle`.** A framed tangle with a skeleton carries the vector
`(0, 1, 0)` at its end points and, as here, may meet the faces of its box at any angle. Its box
and components, the circles run with period `1`, together with the negative of its framing are
those of exactly one framed tangle of `Canon.Tangle.Framed`. -/
theorem existsUnique_eq_framedTangle {X : TangleSkeleton} (L : FramedTangle X) :
    ∃! T : FramedTangleB X.arcs X.circles, T.width = L.width ∧ T.height = L.height ∧
      (∀ i t, T.arc i t = (L.arc i t 0, L.arc i t 1, L.arc i t 2)) ∧
      (∀ i t, T.arcFrame i t = -(L.arcFrame i t 0, L.arcFrame i t 1, L.arcFrame i t 2)) ∧
      (∀ j t, T.circle j t = (L.circ j (Circle.exp (2 * Real.pi * t)) 0,
        L.circ j (Circle.exp (2 * Real.pi * t)) 1, L.circ j (Circle.exp (2 * Real.pi * t)) 2)) ∧
      ∀ j t, T.circleFrame j t = -(L.circFrame j (Circle.exp (2 * Real.pi * t)) 0,
        L.circFrame j (Circle.exp (2 * Real.pi * t)) 1,
        L.circFrame j (Circle.exp (2 * Real.pi * t)) 2) :=
  ⟨L.toFramedTangleB, ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
    fun _ h => ext_of (TangleB.ext_of h.1 h.2.1 h.2.2.1 h.2.2.2.2.1) h.2.2.2.1 h.2.2.2.2.2⟩

/-- Conversely, every framed tangle of `Canon.Tangle.Framed` arises in this way: there is a
framed tangle with a skeleton, with as many arcs and circles, that has the same box and
components and the negative of its framing. -/
theorem exists_framedTangle_eq (T : FramedTangleB a c) :
    ∃ (X : TangleSkeleton) (L : FramedTangle X) (ha : X.arcs = a) (hc : X.circles = c),
      L.width = T.width ∧ L.height = T.height ∧
      (∀ i t, (L.arc i t 0, L.arc i t 1, L.arc i t 2) = T.arc (i.cast ha) t) ∧
      (∀ i t, (L.arcFrame i t 0, L.arcFrame i t 1, L.arcFrame i t 2) =
        -T.arcFrame (i.cast ha) t) ∧
      (∀ j t, (L.circ j (Circle.exp (2 * Real.pi * t)) 0,
        L.circ j (Circle.exp (2 * Real.pi * t)) 1, L.circ j (Circle.exp (2 * Real.pi * t)) 2) =
          T.circle (j.cast hc) t) ∧
      ∀ j t, (L.circFrame j (Circle.exp (2 * Real.pi * t)) 0,
        L.circFrame j (Circle.exp (2 * Real.pi * t)) 1,
        L.circFrame j (Circle.exp (2 * Real.pi * t)) 2) = -T.circleFrame (j.cast hc) t :=
  ⟨_, T.toSkeletonTangle, rfl, rfl, rfl, rfl,
    fun i t => T.toTangleB.toTangleB_toSkeletonTangle_arc i t,
    fun i t => neg_eq_iff_eq_neg.1 (T.toFramedTangleB_toSkeletonTangle_arcFrame i t),
    fun j t => T.toTangleB.toTangleB_toSkeletonTangle_circle j t,
    fun j t => neg_eq_iff_eq_neg.1 (T.toFramedTangleB_toSkeletonTangle_circleFrame j t)⟩

/-- In particular a slanted strand, which meets neither face orthogonally, is a framed tangle in
the normalisation of Bar-Natan, Le and Thurston as well: with the vector `(0, 1, 0)`. -/
theorem exists_framedTangle_slantedStrand (w h : ℝ) (hw : 0 < w) (hh : 0 < h) (x₀ x₁ : ℝ)
    (h₀ : x₀ ∈ Ioo (0 : ℝ) w) (h₁ : x₁ ∈ Ioo (0 : ℝ) w) :
    ∃ (X : TangleSkeleton) (L : FramedTangle X), X.arcs = 1 ∧
      ∀ i t, L.arcFrame i t 1 = 1 ∧
        L.arc i t 0 = ((slantedStrand w h hw hh x₀ x₁ h₀ h₁).arc 0 t).1 := by
  obtain ⟨X, L, ha, -, -, -, harc, hframe, -, -⟩ :=
    exists_framedTangle_eq (slantedStrand w h hw hh x₀ x₁ h₀ h₁)
  refine ⟨X, L, ha, fun i t => ⟨?_, ?_⟩⟩
  · have e := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) (hframe i t)
    simpa using e
  · have e := congrArg (fun p : ℝ × ℝ × ℝ => p.1) (harc i t)
    simpa [Subsingleton.elim (i.cast ha) 0] using e

/-! ### Regularity of the framing -/

/-- The framing of an arc is a differentiable function of the parameter. -/
theorem arcFrame_differentiable (F : FramedTangleB a c) (i : Fin a) :
    Differentiable ℝ (F.arcFrame i) :=
  (F.arcFrame_contDiff i).differentiable (by simp)

/-- The framing of a closed component is a differentiable function of the parameter. -/
theorem circleFrame_differentiable (F : FramedTangleB a c) (j : Fin c) :
    Differentiable ℝ (F.circleFrame j) :=
  (F.circleFrame_contDiff j).differentiable (by simp)

/-- The framing of a closed component takes the same value at the parameters `0` and `1`,
which give the same point. -/
theorem circleFrame_one (F : FramedTangleB a c) (j : Fin c) :
    F.circleFrame j 1 = F.circleFrame j 0 := by
  simpa using F.circleFrame_periodic j 0

/-! ### Explicit framed tangles -/

/-- A framed tangle given by formulas: the vertical strand over `(1/2, 0)` in the box of width
`1` and height `h`, directed upwards, with the horizontal unit field that makes `k` full turns
about it. This is `FramedTangleB.twistedStrand h hh k`. -/
theorem exists_eq_twistedStrand (h : ℝ) (hh : 0 < h) (k : ℤ) :
    ∃ F : FramedTangleB 1 0, F = twistedStrand h hh k ∧ F.width = 1 ∧ F.height = h ∧
      (∀ t, F.arc 0 t = (1 / 2, 0, h * t)) ∧
      ∀ t, F.arcFrame 0 t =
        (Real.sin (2 * Real.pi * k * t), -Real.cos (2 * Real.pi * k * t), 0) :=
  ⟨_, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

/-- A framed tangle with an arc and a closed component, given by formulas: in the box of width
`1` and height `h`, the vertical strand over `(1/4, 0)`, directed downwards and framed by
`(0, -1, 0)`, beside the horizontal round circle of radius `1/8` about `(3/4, 0, h/2)`, framed
by the vertical direction. This is `FramedTangleB.strandAndRing h hh`. -/
theorem exists_eq_strandAndRing (h : ℝ) (hh : 0 < h) :
    ∃ F : FramedTangleB 1 1, F = strandAndRing h hh ∧ F.width = 1 ∧ F.height = h ∧
      (∀ t, F.arc 0 t = (1 / 4, 0, h * (1 - t))) ∧ (∀ t, F.arcFrame 0 t = (0, -1, 0)) ∧
      (∀ t, F.circle 0 t = (3 / 4 + 1 / 8 * Real.cos (2 * Real.pi * t),
        1 / 8 * Real.sin (2 * Real.pi * t), h / 2)) ∧
      ∀ t, F.circleFrame 0 t = (0, 0, 1) :=
  ⟨_, rfl, rfl, rfl, fun t => TangleB.strandAndCircle_arc h hh 0 t, fun _ => rfl, fun _ => rfl,
    fun _ => rfl⟩

/-- A framed tangle without arcs, given by formulas: the round circle of radius `1/2` about
`(1, 0, 1)` in the plane `y = 0`, in the box of width and height `2`, with the field
`cos (2πkt) • (0, -1, 0) + sin (2πkt) • (cos 2πt, 0, sin 2πt)` that makes `k` full turns about
it. This is `FramedTangleB.twistedRing k`. -/
theorem exists_eq_twistedRing (k : ℤ) :
    ∃ F : FramedTangleB 0 1, F = twistedRing k ∧ F.width = 2 ∧ F.height = 2 ∧
      (∀ t, F.circle 0 t =
        (1 + 1 / 2 * Real.cos (2 * Real.pi * t), 0, 1 + 1 / 2 * Real.sin (2 * Real.pi * t))) ∧
      ∀ t, F.circleFrame 0 t =
        (Real.sin (2 * Real.pi * k * t) * Real.cos (2 * Real.pi * t),
          -Real.cos (2 * Real.pi * k * t),
          Real.sin (2 * Real.pi * k * t) * Real.sin (2 * Real.pi * t)) :=
  ⟨_, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

/-- The strand with one full turn: a quarter of the way up the framing vector points to the
right. -/
theorem twistedStrand_arcFrame_quarter (h : ℝ) (hh : 0 < h) (i : Fin 1) :
    (twistedStrand h hh 1).arcFrame i (1 / 4) = (1, 0, 0) := by
  rw [twistedStrand_arcFrame]
  have e : 2 * Real.pi * ((1 : ℤ) : ℝ) * (1 / 4) = Real.pi / 2 := by push_cast; ring
  rw [e]
  simp

/-- The strand with one full turn: half way up the framing vector points away from the
viewer. -/
theorem twistedStrand_arcFrame_half (h : ℝ) (hh : 0 < h) (i : Fin 1) :
    (twistedStrand h hh 1).arcFrame i (1 / 2) = (0, 1, 0) := by
  rw [twistedStrand_arcFrame]
  have e : 2 * Real.pi * ((1 : ℤ) : ℝ) * (1 / 2) = Real.pi := by push_cast; ring
  rw [e]
  simp

/-- The framing of a twisted strand is perpendicular to the strand: it is a normal field in the
strict sense. -/
theorem twistedStrand_arcFrame_perp (h : ℝ) (hh : 0 < h) (k : ℤ) (i : Fin 1) (t : ℝ) :
    ((twistedStrand h hh k).arcFrame i t).1 * (deriv ((twistedStrand h hh k).arc i) t).1 +
      ((twistedStrand h hh k).arcFrame i t).2.1 * (deriv ((twistedStrand h hh k).arc i) t).2.1 +
      ((twistedStrand h hh k).arcFrame i t).2.2 * (deriv ((twistedStrand h hh k).arc i) t).2.2
        = 0 := by
  have hd : deriv ((twistedStrand h hh k).arc i) t = (0, 0, h) :=
    TangleB.deriv_risingStrand_arc h hh i t
  rw [hd, twistedStrand_arcFrame]
  simp

/-- The framing of the ring beside the strand is perpendicular to the ring. -/
theorem strandAndRing_circleFrame_perp (h : ℝ) (hh : 0 < h) (j : Fin 1) (t : ℝ) :
    ((strandAndRing h hh).circleFrame j t).1 * (deriv ((strandAndRing h hh).circle j) t).1 +
      ((strandAndRing h hh).circleFrame j t).2.1 * (deriv ((strandAndRing h hh).circle j) t).2.1 +
      ((strandAndRing h hh).circleFrame j t).2.2 * (deriv ((strandAndRing h hh).circle j) t).2.2
        = 0 := by
  have hd := TangleB.deriv_strandAndCircle_circle h hh j t
  have hd' : deriv ((strandAndRing h hh).circle j) t = _ := hd
  rw [hd', strandAndRing_circleFrame]
  simp

/-- The round circle in the plane `y = 0` whose framing makes `k` full turns about it: the
framing vector is perpendicular to the circle, a normal field in the strict sense. -/
theorem twistedRing_circleFrame_perp (k : ℤ) (j : Fin 1) (t : ℝ) :
    ((twistedRing k).circleFrame j t).1 * (deriv ((twistedRing k).circle j) t).1 +
      ((twistedRing k).circleFrame j t).2.1 * (deriv ((twistedRing k).circle j) t).2.1 +
      ((twistedRing k).circleFrame j t).2.2 * (deriv ((twistedRing k).circle j) t).2.2
        = 0 := by
  have hd : deriv ((twistedRing k).circle j) t = _ := TangleB.Curve.deriv_circle 1 1 (1 / 2) t
  rw [hd, twistedRing_circleFrame]
  ring

/-! ### Data that are not framings -/

/-- A field along the vertical strand `s ↦ (1/2, 0, h s)` that is vertical at some point is not
a framing. -/
theorem not_exists_vertical_arcFrame (h : ℝ) (hh : 0 < h) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ¬ ∃ F : FramedTangleB 1 0, (∀ s, F.arc 0 s = (1 / 2, 0, h * s)) ∧
      F.arcFrame 0 t = (0, 0, 1) := by
  rintro ⟨F, hF, hν⟩
  have h0 := F.arcFrame_not_tangent 0 t ht h⁻¹
  have hd : deriv (F.arc 0) t = (0, 0, h) := by
    have : F.arc 0 = (TangleB.risingStrand h hh).arc 0 := funext fun s => hF s
    rw [this]
    exact TangleB.deriv_risingStrand_arc h hh 0 t
  rw [hν, hd] at h0
  apply h0
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp
  · simp
  · simp [hh.ne']

/-- A field along the horizontal ring of radius `1/8` about `(3/4, 0, h/2)` that is tangent to
it at the parameter `0`, where the ring runs in the direction of the `y`-axis, is not a
framing. -/
theorem not_exists_tangent_circleFrame (h : ℝ) (hh : 0 < h) :
    ¬ ∃ F : FramedTangleB 1 1,
      (∀ s, F.circle 0 s = (3 / 4 + 1 / 8 * Real.cos (2 * Real.pi * s),
        1 / 8 * Real.sin (2 * Real.pi * s), h / 2)) ∧
      F.circleFrame 0 0 = (0, -1, 0) := by
  rintro ⟨F, hF, hν⟩
  have hd : deriv (F.circle 0) 0 = (0, 1 / 8 * (2 * Real.pi), 0) := by
    have : F.circle 0 = (TangleB.strandAndCircle h hh).circle 0 := funext fun s => hF s
    rw [this, TangleB.deriv_strandAndCircle_circle]
    simp
  have hv : deriv (F.circle 0) 0 ≠ 0 := F.circle_deriv_ne_zero 0 0
  have h0 := F.circleFrame_not_tangent 0 0 (-((deriv (F.circle 0) 0).2.1)⁻¹)
  rw [hν] at h0
  exact h0 (TangleB.depth_eq_smul hv (by rw [hd]) (by rw [hd]))

/-- A field along an arc that has a continuous derivative but no second one at the parameter
`1/2` is not a framing, although it is nowhere vertical and is `(0, -1, 0)` at both ends: the
framing is infinitely differentiable. -/
theorem not_exists_rough_arcFrame :
    ¬ ∃ F : FramedTangleB 1 0, ∀ t, F.arcFrame 0 t =
      (Real.sin (2 * Real.pi * t) * |Real.sin (2 * Real.pi * t)|, -1, 0) := by
  rintro ⟨F, hF⟩
  have h : F.arcFrame 0 = TangleB.roughFrame := funext hF
  exact TangleB.not_contDiff_roughFrame (h ▸ F.arcFrame_contDiff 0)

/-- Nor is a field of period `1` along a closed component with a continuous derivative and no
second derivative at `1/2`. -/
theorem not_exists_rough_circleFrame :
    ¬ ∃ F : FramedTangleB 0 1, ∀ t, F.circleFrame 0 t =
      (Real.sin (2 * Real.pi * t) * |Real.sin (2 * Real.pi * t)|, -1, 0) := by
  rintro ⟨F, hF⟩
  have h : F.circleFrame 0 = TangleB.roughFrame := funext hF
  exact TangleB.not_contDiff_roughFrame (h ▸ F.circleFrame_contDiff 0)

/-! ### The blackboard framing -/

/-- The blackboard framing of a tangle whose velocity is nowhere parallel to the `y`-axis,
`FramedTangleB.blackboard`, is a framed tangle on that tangle in the blackboard framing. -/
theorem isBlackboard_blackboard (T : TangleB a c)
    (harc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (deriv (T.arc i) t).1 ≠ 0 ∨ (deriv (T.arc i) t).2.2 ≠ 0)
    (hcircle : ∀ j t, (deriv (T.circle j) t).1 ≠ 0 ∨ (deriv (T.circle j) t).2.2 ≠ 0) :
    (blackboard T harc hcircle).toTangleB = T ∧ (blackboard T harc hcircle).IsBlackboard :=
  ⟨rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- Vertical strands carry the blackboard framing: for `n` distinct points `p i` of the open
interval `(0, w)` there is a framed tangle in the box of width `w` and height `h` whose `i`-th
arc is the vertical strand `t ↦ (p i, 0, h (1 - t))` and whose framing is the blackboard
framing. -/
theorem exists_isBlackboard_verticalStrands (w h : ℝ) (hw : 0 < w) (hh : 0 < h) {n : ℕ}
    (p : Fin n → ℝ) (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) w) :
    ∃ F : FramedTangleB n 0, F.width = w ∧ F.height = h ∧
      (∀ i t, F.arc i t = (p i, 0, h * (1 - t))) ∧ F.IsBlackboard := by
  refine ⟨blackboard (TangleB.verticalStrands w h hw hh p hp hpw) (fun i t _ => Or.inr ?_)
    (fun j => j.elim0), rfl, rfl, fun i t => TangleB.verticalStrands_arc w h hw hh p hp hpw i t,
    (isBlackboard_blackboard _ _ _).2⟩
  have : deriv ((TangleB.verticalStrands w h hw hh p hp hpw).arc i) t = (0, 0, -h) := by
    show deriv (TangleB.helixStrand (p i) 0 h 0) t = _
    rw [TangleB.deriv_helixStrand]
    simp
  rw [this]
  simpa using hh.ne'

/-- Whether a framed tangle has the blackboard framing depends on the framing vectors at its
points alone, so on an arc on the parameters from `0` to `1`. The rising strand with the field
`(e (t - 1), -1, 0)`, for the smooth function `e = expNegInvGlue` that vanishes exactly on the
numbers `≤ 0`, has the blackboard framing, though the field turns away beyond the strand. -/
theorem exists_isBlackboard_arcFrame_two_ne (h : ℝ) (hh : 0 < h) :
    ∃ F : FramedTangleB 1 0, (∀ t, F.arc 0 t = (1 / 2, 0, h * t)) ∧
      F.arcFrame 0 2 ≠ (0, -1, 0) ∧ F.IsBlackboard := by
  have hv : ∀ t ≤ (1 : ℝ), ((expNegInvGlue (t - 1), -1, 0) : ℝ × ℝ × ℝ) = (0, -1, 0) :=
    fun t ht => by rw [expNegInvGlue.zero_of_nonpos (by linarith)]
  let F : FramedTangleB 1 0 :=
    { TangleB.risingStrand h hh with
      arcFrame := fun _ t => (expNegInvGlue (t - 1), -1, 0)
      circleFrame := fun j => j.elim0
      arcFrame_not_tangent := fun i t _ r => by
        rw [TangleB.deriv_risingStrand_arc]
        exact TangleB.ne_smul_vertical (Or.inr (by norm_num)) r _
      arcFrame_zero := fun _ => hv 0 zero_le_one
      arcFrame_one := fun _ => hv 1 le_rfl
      arcFrame_contDiff := fun _ =>
        (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).prodMk contDiff_const
      circleFrame_not_tangent := fun j => j.elim0
      circleFrame_periodic := fun j => j.elim0
      circleFrame_contDiff := fun j => j.elim0 }
  refine ⟨F, fun _ => rfl, fun h0 => ?_, fun _ t ht => hv t ht.2, fun j => j.elim0⟩
  exact absurd (congrArg (fun p : ℝ × ℝ × ℝ => p.1) h0)
    (expNegInvGlue.pos_of_pos (by norm_num)).ne'

/-- The twisted strand has the blackboard framing only when its framing makes no turn. -/
theorem twistedStrand_isBlackboard_iff (h : ℝ) (hh : 0 < h) (k : ℤ) :
    (twistedStrand h hh k).IsBlackboard ↔ k = 0 := by
  constructor
  · intro hB
    by_contra hk
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    have hmem : (1 / (4 * |(k : ℝ)|)) ∈ Icc (0 : ℝ) 1 := by
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
        exact_mod_cast this
      constructor
      · positivity
      · rw [div_le_one (by positivity)]
        linarith
    have hval := hB.1 0 _ hmem
    rw [twistedStrand_arcFrame] at hval
    have hx := congrArg (fun p : ℝ × ℝ × ℝ => p.1) hval
    simp only at hx
    have e : 2 * Real.pi * (k : ℝ) * (1 / (4 * |(k : ℝ)|)) = (k / |(k : ℝ)|) * (Real.pi / 2) := by
      have : |(k : ℝ)| ≠ 0 := abs_ne_zero.2 hk'
      field_simp
      norm_num
    rw [e] at hx
    rcases lt_or_gt_of_ne hk' with hneg | hpos
    · rw [abs_of_neg hneg, div_neg, div_self hk'] at hx
      simp at hx
    · rw [abs_of_pos hpos, div_self hk'] at hx
      simp at hx
  · rintro rfl
    refine ⟨fun i t _ => ?_, fun j => j.elim0⟩
    rw [twistedStrand_arcFrame]
    simp

/-- The round circle in the plane `y = 0` whose framing makes `k` full turns about it, with
framing vector `cos (2πkt) • (0, -1, 0) + sin (2πkt) • (cos 2πt, 0, sin 2πt)` at the parameter
`t`, has the blackboard framing only when `k = 0`. -/
theorem twistedRing_isBlackboard_iff (k : ℤ) :
    (∀ t, (twistedRing k).circleFrame 0 t =
      (Real.sin (2 * Real.pi * k * t) * Real.cos (2 * Real.pi * t),
        -Real.cos (2 * Real.pi * k * t),
        Real.sin (2 * Real.pi * k * t) * Real.sin (2 * Real.pi * t))) ∧
    ((twistedRing k).IsBlackboard ↔ k = 0) := by
  refine ⟨fun _ => rfl, fun hB => ?_, fun hk => hk ▸ twistedRing_zero_isBlackboard⟩
  by_contra hk
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have e := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) (hB.2 0 (1 / (2 * k)))
  simp only [twistedRing_circleFrame] at e
  have harg : 2 * Real.pi * (k : ℝ) * (1 / (2 * k)) = Real.pi := by
    field_simp
  rw [harg, Real.cos_pi] at e
  norm_num at e

/-- Under the blackboard framing no arc is anywhere parallel to the `y`-axis: the projection of
the arcs to the plane of the diagram has no cusp. -/
theorem IsBlackboard.deriv_arc {F : FramedTangleB a c} (hF : F.IsBlackboard) (i : Fin a) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) : (deriv (F.arc i) t).1 ≠ 0 ∨ (deriv (F.arc i) t).2.2 ≠ 0 := by
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  have h0 := F.arcFrame_not_tangent i t ht (-((deriv (F.arc i) t).2.1)⁻¹)
  rw [hF.1 i t ht] at h0
  exact h0 (TangleB.depth_eq_smul (F.arc_deriv_ne_zero i t ht) hcon.1 hcon.2)

/-- Under the blackboard framing no closed component is anywhere parallel to the `y`-axis. -/
theorem IsBlackboard.deriv_circle {F : FramedTangleB a c} (hF : F.IsBlackboard) (j : Fin c)
    (t : ℝ) : (deriv (F.circle j) t).1 ≠ 0 ∨ (deriv (F.circle j) t).2.2 ≠ 0 := by
  by_contra hcon
  rw [not_or, not_not, not_not] at hcon
  have h0 := F.circleFrame_not_tangent j t (-((deriv (F.circle j) t).2.1)⁻¹)
  rw [hF.2 j t] at h0
  exact h0 (TangleB.depth_eq_smul (F.circle_deriv_ne_zero j t) hcon.1 hcon.2)

/-- A tangle carries the blackboard framing exactly when its velocity is nowhere parallel to the
`y`-axis, the direction of the projection. -/
theorem exists_isBlackboard_iff (T : TangleB a c) :
    (∃ F : FramedTangleB a c, F.toTangleB = T ∧ F.IsBlackboard) ↔
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (deriv (T.arc i) t).1 ≠ 0 ∨ (deriv (T.arc i) t).2.2 ≠ 0) ∧
        ∀ j t, (deriv (T.circle j) t).1 ≠ 0 ∨ (deriv (T.circle j) t).2.2 ≠ 0 := by
  constructor
  · rintro ⟨F, rfl, hF⟩
    exact ⟨fun i t ht => hF.deriv_arc i t ht, fun j t => hF.deriv_circle j t⟩
  · rintro ⟨harc, hcircle⟩
    exact ⟨blackboard T harc hcircle, rfl, (isBlackboard_blackboard T harc hcircle).2⟩

/-- A tangle in generic position, that is, a tangle with a plane diagram, carries the blackboard
framing. -/
theorem exists_isBlackboard_of_hasGenericProjection (T : TangleB a c)
    (hT : T.HasGenericProjection) : ∃ F : FramedTangleB a c, F.toTangleB = T ∧ F.IsBlackboard := by
  rw [exists_isBlackboard_iff]
  have key : ∀ v : ℝ × ℝ × ℝ, TangleB.proj v ≠ 0 → v.1 ≠ 0 ∨ v.2.2 ≠ 0 := by
    intro v hv
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    exact hv (Prod.ext hcon.1 hcon.2)
  refine ⟨fun i t ht => key _ (hT.1 (T.arc i t, deriv (T.arc i) t) (Or.inl ⟨i, t, ht, rfl⟩)),
    fun j t => key _ (hT.1 (T.circle j t, deriv (T.circle j) t) (Or.inr ⟨j, t, rfl⟩))⟩

/-- The horizontal ring of radius `1/8` about `(3/4, 0, h/2)` runs in the direction of the
`y`-axis at two of its points, so a tangle with this closed component carries no blackboard
framing. -/
theorem not_exists_isBlackboard_strandAndCircle (h : ℝ) (hh : 0 < h) :
    ¬ ∃ F : FramedTangleB 1 1,
      (∀ s, F.circle 0 s = (3 / 4 + 1 / 8 * Real.cos (2 * Real.pi * s),
        1 / 8 * Real.sin (2 * Real.pi * s), h / 2)) ∧ F.IsBlackboard := by
  rintro ⟨F, hF, hB⟩
  exact not_exists_tangent_circleFrame h hh ⟨F, hF, hB.2 0 0⟩

/-- The framing of the ring by the vertical direction is not the blackboard framing. -/
theorem not_isBlackboard_strandAndRing (h : ℝ) (hh : 0 < h) :
    ¬ (strandAndRing h hh).IsBlackboard := by
  intro hB
  have := hB.2 0 0
  rw [strandAndRing_circleFrame] at this
  have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) this
  norm_num at this

/-- Two blackboard framings of one tangle have the same framing vectors along the tangle. -/
theorem IsBlackboard.arcFrame_eq {F G : FramedTangleB a c} (hF : F.IsBlackboard)
    (hG : G.IsBlackboard) (i : Fin a) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    F.arcFrame i t = G.arcFrame i t := by
  rw [hF.1 i t ht, hG.1 i t ht]

/-- The blackboard framing vector is perpendicular to the plane `y = 0` of the diagram and
points to the side of negative `y`, where the viewer stands. -/
theorem IsBlackboard.circleFrame_snd {F : FramedTangleB a c} (hF : F.IsBlackboard) (j : Fin c)
    (t : ℝ) : (F.circleFrame j t).1 = 0 ∧ (F.circleFrame j t).2.1 < 0 ∧
      (F.circleFrame j t).2.2 = 0 := by
  rw [hF.2 j t]
  norm_num

/-! ### The framings of a tangle are counted by integers -/

/-- On a given tangle the framing of every component can be changed by any number of full
turns: the framing numbers of the arcs and the self-linking numbers of the closed components
change by prescribed integers. -/
theorem exists_toTangle_eq_add_int (T : FramedTangleB a c) (n : Fin a → ℤ) (m : Fin c → ℤ) :
    ∃ T' : FramedTangleB a c, T'.toTangleB = T.toTangleB ∧
      (∀ i, T'.framingNumber i = T.framingNumber i + n i) ∧
      ∀ j, T'.selfLinking j = T.selfLinking j + m j := by
  have hpi := Real.pi_pos
  refine ⟨T.turn (fun i t => 2 * Real.pi * n i * t) (fun j t => 2 * Real.pi * m j * t)
    (fun i => contDiff_const.mul contDiff_id) (fun j => contDiff_const.mul contDiff_id)
    (fun i => ⟨0, by simp⟩) (fun i => ⟨n i, by ring⟩) (fun j => ⟨m j, fun t => by ring⟩),
    rfl, fun i => ?_, fun j => ?_⟩
  · rw [framingNumber_turn]
    field_simp
    ring
  · rw [selfLinking_turn]
    field_simp
    ring

/-- The integers of a framing determine it up to isotopy: two framings of one tangle with the
same framing numbers of the arcs and the same self-linking numbers of the closed components are
isotopic with fixed end points. -/
theorem fixedEndIsotopic_of_toTangle_eq_of_numbers_eq {T T' : FramedTangleB a c}
    (h : T.toTangleB = T'.toTangleB) (hfn : ∀ i, T.framingNumber i = T'.framingNumber i)
    (hsl : ∀ j, T.selfLinking j = T'.selfLinking j) : T.FixedEndIsotopic T' :=
  fixedEndIsotopic_of_framingNumber_eq_of_selfLinking_eq h hfn hsl

/-- The framings of the arcs of a tangle, up to isotopy with fixed end points, are told apart
by their framing numbers: among the framings of one tangle with given self-linking numbers of
the closed components, two are isotopic with fixed end points exactly when corresponding arcs
have the same framing numbers. With the test before, these classes correspond to the families
of integers indexed by the arcs. -/
theorem fixedEndIsotopic_iff_framingNumber_eq_of_toTangle_eq {T T' : FramedTangleB a c}
    (h : T.toTangleB = T'.toTangleB) (hsl : ∀ j, T.selfLinking j = T'.selfLinking j) :
    T.FixedEndIsotopic T' ↔ ∀ i, T.framingNumber i = T'.framingNumber i :=
  ⟨fun hiso i => hiso.framingNumber_eq h i,
    fun hfn => fixedEndIsotopic_of_framingNumber_eq_of_selfLinking_eq h hfn hsl⟩

/-- **A framing of a knot is determined, up to deformation, by one integer**, its self-linking
number, as Chmutov, Duzhin and Mostovoy say of framed knots: two framings of one closed curve
are isotopic exactly when they have the same self-linking number. -/
theorem fixedEndIsotopic_iff_selfLinking_eq_of_toTangle_eq {T T' : FramedTangleB 0 1}
    (h : T.toTangleB = T'.toTangleB) :
    T.FixedEndIsotopic T' ↔ T.selfLinking 0 = T'.selfLinking 0 := by
  constructor
  · intro hiso
    obtain ⟨τ, hτ⟩ := hiso.isotopic.freeEndIsotopic.exists_perm_selfLinking_eq
    rw [← hτ 0, Subsingleton.elim (τ 0) 0]
  · intro hsl
    exact fixedEndIsotopic_of_framingNumber_eq_of_selfLinking_eq h (fun i => i.elim0)
      fun j => by rw [Subsingleton.elim j 0, hsl]

/-- The integer of a framing counts its full turns: the vertical strand whose framing makes `k`
full turns has framing number `k`, and the round circle whose framing makes `k` full turns has
self-linking number `k`. -/
theorem framingNumber_twistedStrand_and_selfLinking_twistedRing (h : ℝ) (hh : 0 < h) (k : ℤ) :
    (twistedStrand h hh k).framingNumber 0 = k ∧ (twistedRing k).selfLinking 0 = k :=
  ⟨framingNumber_twistedStrand h hh k 0, selfLinking_twistedRing k⟩

/-! ### Framed tangles without arcs are the framed links in the open box -/

/-- **Framed tangles without arcs are the framed links in the open box.** Every framed link `L`
of `Canon.Knot.Framed` with `c` components that lies in the open box of width `w` and height `h`
is, up to the period of the parametrisation, exactly one framed tangle without arcs in that box:
its `j`-th closed curve is `t ↦ L j (2π t)`, and the framing vector at that point is the vector
of the field of `L` there. So the notion of a framed tangle, restricted to tangles without end
points, gives back the framed links. -/
theorem existsUnique_circle_eq_framedLink {w h : ℝ} (hw : 0 < w) (hh : 0 < h)
    (L : Knot.FramedLink (ℝ × ℝ × ℝ) c) (hL : ∀ j t, L.toFun j t ∈ TangleB.openBox w h) :
    ∃! T : FramedTangleB 0 c, T.width = w ∧ T.height = h ∧
      (∀ j t, T.circle j t = L.toFun j (2 * Real.pi * t)) ∧
      ∀ j t, T.circleFrame j t = L.framing j (2 * Real.pi * t) := by
  refine ⟨ofFramedLink w h hw hh L hL, ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩, ?_⟩
  rintro T ⟨hw', hh', hc, hf⟩
  exact ext_of (TangleB.ext_of hw' hh' (fun i => i.elim0) hc) (fun i => i.elim0) hf

/-- Conversely, the closed components of any framed tangle, run with period `2π` instead of
period `1` and with their framing vectors, are the components and the field of exactly one
framed link of `Canon.Knot.Framed`. -/
theorem existsUnique_framedLink_eq_circle (T : FramedTangleB a c) :
    ∃! L : Knot.FramedLink (ℝ × ℝ × ℝ) c,
      (∀ j t, L.toFun j t = T.circle j (t / (2 * Real.pi))) ∧
      ∀ j t, L.framing j t = T.circleFrame j (t / (2 * Real.pi)) :=
  ⟨T.circleFramedLink, ⟨fun _ _ => rfl, fun _ _ => rfl⟩,
    fun _ hL => Knot.FramedLink.ext' hL.1 hL.2⟩

/-- The two passages are inverse to each other: a framed tangle without arcs is the framed
tangle, in its own box, of the framed link of its closed components. -/
theorem eq_of_circle_eq_framedLink (T T' : FramedTangleB 0 c) (L : Knot.FramedLink (ℝ × ℝ × ℝ) c)
    (hL : ∀ j t, L.toFun j t = T.circle j (t / (2 * Real.pi)) ∧
      L.framing j t = T.circleFrame j (t / (2 * Real.pi)))
    (hT' : T'.width = T.width ∧ T'.height = T.height ∧
      ∀ j t, T'.circle j t = L.toFun j (2 * Real.pi * t) ∧
        T'.circleFrame j t = L.framing j (2 * Real.pi * t)) : T' = T := by
  have e : L = T.circleFramedLink :=
    Knot.FramedLink.ext' (fun j t => (hL j t).1) fun j t => (hL j t).2
  subst e
  refine Eq.trans ?_ (ofFramedLink_circleFramedLink T)
  exact ext_of (TangleB.ext_of hT'.1 hT'.2.1 (fun i => i.elim0) fun j t => (hT'.2.2 j t).1)
    (fun i => i.elim0) fun j t => (hT'.2.2 j t).2

/-- The round circle of radius `1/2` about `(1, 0, 1)` in the plane `y = 0`, run by its angle
`θ`, with the field `cos (kθ) • (0, -1, 0) + sin (kθ) • (cos θ, 0, sin θ)` that makes `k` turns
about it, is a framed link, and the framed tangles without arcs that it gives in the box of
width and height `2` are exactly the twisted ring with `k` turns. -/
theorem exists_framedLink_iff_eq_twistedRing (k : ℤ) :
    ∃ L : Knot.FramedLink (ℝ × ℝ × ℝ) 1,
      (∀ θ, L.toFun 0 θ = (1 + 1 / 2 * Real.cos θ, 0, 1 + 1 / 2 * Real.sin θ)) ∧
      (∀ θ, L.framing 0 θ =
        (Real.sin (k * θ) * Real.cos θ, -Real.cos (k * θ), Real.sin (k * θ) * Real.sin θ)) ∧
      ∀ T : FramedTangleB 0 1, T = twistedRing k ↔
        T.width = 2 ∧ T.height = 2 ∧ (∀ j t, T.circle j t = L.toFun j (2 * Real.pi * t)) ∧
          ∀ j t, T.circleFrame j t = L.framing j (2 * Real.pi * t) := by
  have hpi : ∀ t : ℝ, 2 * Real.pi * (t / (2 * Real.pi)) = t := fun t => by field_simp
  have hk : ∀ t : ℝ, 2 * Real.pi * k * (t / (2 * Real.pi)) = k * t := fun t => by field_simp
  have hc : ∀ j t, (twistedRing k).circle j t =
      (twistedRing k).circleFramedLink.toFun j (2 * Real.pi * t) := fun j t => by
    rw [circleFramedLink_toFun, show 2 * Real.pi * t / (2 * Real.pi) = t by field_simp]
  have hf : ∀ j t, (twistedRing k).circleFrame j t =
      (twistedRing k).circleFramedLink.framing j (2 * Real.pi * t) := fun j t => by
    rw [circleFramedLink_framing, show 2 * Real.pi * t / (2 * Real.pi) = t by field_simp]
  refine ⟨(twistedRing k).circleFramedLink, fun θ => ?_, fun θ => ?_, fun T => ⟨?_, ?_⟩⟩
  · rw [circleFramedLink_toFun, twistedRing_circle, hpi]
  · rw [circleFramedLink_framing, twistedRing_circleFrame, hpi, hk]
  · rintro rfl
    exact ⟨rfl, rfl, hc, hf⟩
  · rintro ⟨hw, hh, hc', hf'⟩
    refine ext_of (TangleB.ext_of hw hh (fun i => i.elim0) fun j t => ?_) (fun i => i.elim0)
      fun j t => ?_
    · rw [hc', ← hc]
    · rw [hf', ← hf]

end FramedTangleB

/-! ### Up to isotopy the framed tangles are those with orthogonal ends -/

namespace Supplements.FramedTangle

open FramedTangleB

variable {a c : ℕ}

/-- **The framed tangles of Le and Murakami, with their isotopies.** They require that the arcs meet
the two planes orthogonally at the end points, for every tangle and so for every stage of an
isotopy. Two framed tangles with this property are isotopic as framed tangles exactly when they are
isotopic through framed tangles with this property. -/
theorem freeEndIsotopic_iff_of_orthogonal_ends {T T' : FramedTangleB a c}
    (hT : ∀ i, ∀ e : ℝ, e = 0 ∨ e = 1 → (deriv (T.arc i) e).1 = 0 ∧ (deriv (T.arc i) e).2.1 = 0)
    (hT' : ∀ i, ∀ e : ℝ, e = 0 ∨ e = 1 →
      (deriv (T'.arc i) e).1 = 0 ∧ (deriv (T'.arc i) e).2.1 = 0) :
    T.FreeEndIsotopic T' ↔ ∃ T₁ : FramedTangleB a c, T.IsRescaling T₁ ∧
      ∃ F : ℝ → FramedTangleB a c, IsSmoothFamily F ∧
        (∀ s i, ∀ e : ℝ, e = 0 ∨ e = 1 →
          (deriv ((F s).arc i) e).1 = 0 ∧ (deriv ((F s).arc i) e).2.1 = 0) ∧
        T₁.IsReparam (F 0) ∧ (F 1).IsReparam T' :=
  IsOrthogonal.freeEndIsotopic_iff hT hT'

/-- The same for isotopies with fixed end points. With the test
`FramedTangleB.exists_fixedEndIsotopic_orthogonal_ends`, which finds a framed tangle with orthogonal
ends in every class, the classes of framed tangles are those of the framed tangles with orthogonal
ends. -/
theorem fixedEndIsotopic_iff_of_orthogonal_ends {T T' : FramedTangleB a c}
    (hT : ∀ i, ∀ e : ℝ, e = 0 ∨ e = 1 → (deriv (T.arc i) e).1 = 0 ∧ (deriv (T.arc i) e).2.1 = 0)
    (hT' : ∀ i, ∀ e : ℝ, e = 0 ∨ e = 1 →
      (deriv (T'.arc i) e).1 = 0 ∧ (deriv (T'.arc i) e).2.1 = 0) :
    T.FixedEndIsotopic T' ↔ ∃ F : ℝ → FramedTangleB a c, IsSmoothFamily F ∧
      (∀ s i, ∀ e : ℝ, e = 0 ∨ e = 1 →
        (deriv ((F s).arc i) e).1 = 0 ∧ (deriv ((F s).arc i) e).2.1 = 0) ∧
      TangleB.HasFixedEnds (fun s => (F s).toTangleB) ∧ T.IsReparam (F 0) ∧ (F 1).IsReparam T' :=
  IsOrthogonal.fixedEndIsotopic_iff hT hT'

end Supplements.FramedTangle
