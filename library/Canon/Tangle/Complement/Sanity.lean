/-
Tests of `TangleB.complement`: its base point, the points of the tangle and the points outside
the box, the front face, the empty tangle, the complement of the vertical strands, and, for a
strand beside a round circle, a point of the circle and the centre of the circle. The group of the
empty tangle is trivial, and that of vertical strands is not.
-/
import Canon.Tangle.Complement
import Canon.Lemmas.Tangle.ComplementPaths
import Canon.Lemmas.Tangle.LongitudeWordExamples
import Mathlib.Analysis.Convex.Contractible

namespace TangleB

open Set unitInterval

/-- The base point of the complement is the midpoint of the front edge of the top face. -/
theorem coe_basePoint {a c : ℕ} (T : TangleB a c) :
    (T.basePoint : ℝ × ℝ × ℝ) = (T.width / 2, -1, T.height) :=
  rfl

/-- The points of the arcs of a tangle do not lie in its complement. -/
theorem arc_notMem_complement {a c : ℕ} (T : TangleB a c) (i : Fin a) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : T.arc i t ∉ T.complement :=
  fun h => h.2 (Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩))

/-- The points of the closed components of a tangle do not lie in its complement. -/
theorem circle_notMem_complement {a c : ℕ} (T : TangleB a c) (j : Fin c) (t : ℝ) :
    T.circle j t ∉ T.complement :=
  fun h => h.2 (Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩))

/-- The complement does not reach beyond the box: it contains no point behind the back face,
none under the bottom face and none to the right of the box. -/
theorem notMem_complement_of_lt {a c : ℕ} (T : TangleB a c) {q : ℝ × ℝ × ℝ}
    (hq : 1 < q.2.1 ∨ q.2.2 < 0 ∨ T.width < q.1) : q ∉ T.complement := by
  rintro ⟨⟨h1, h2, h3⟩, -⟩
  rcases hq with hq | hq | hq
  · exact absurd h2.2 (not_le.2 hq)
  · exact absurd h3.1 (not_le.2 hq)
  · exact absurd h1.2 (not_le.2 hq)

/-- The complement of the vertical strands over the points `p i` in the box of height `h`: the
points of the box that do not lie in the plane `y = 0` over one of the points `p i`. -/
theorem mem_complement_verticalStrands {n : ℕ} (h : ℝ) (hh : 0 < h) (p : Fin n → ℝ)
    (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) 1) (q : ℝ × ℝ × ℝ) :
    q ∈ (verticalStrands 1 h one_pos hh p hp hpw).complement ↔
      (0 ≤ q.1 ∧ q.1 ≤ 1 ∧ -1 ≤ q.2.1 ∧ q.2.1 ≤ 1 ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ h) ∧
        ¬(q.2.1 = 0 ∧ ∃ i, q.1 = p i) := by
  rw [mem_complement_verticalStrands_iff]
  simp only [mem_prod, mem_Icc]
  tauto

/-- The point in the middle of a vertical strand is not in the complement, and the point in
front of it at the same height is. -/
theorem mid_verticalStrands_notMem_complement {n : ℕ} (h : ℝ) (hh : 0 < h) (p : Fin n → ℝ)
    (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) 1) (i : Fin n) :
    (p i, 0, h / 2) ∉ (verticalStrands 1 h one_pos hh p hp hpw).complement ∧
      (p i, -1 / 2, h / 2) ∈ (verticalStrands 1 h one_pos hh p hp hpw).complement := by
  rw [mem_complement_verticalStrands, mem_complement_verticalStrands]
  have h1 := (hpw i).1
  have h2 := (hpw i).2
  refine ⟨fun hq => hq.2 ⟨rfl, i, rfl⟩, ⟨h1.le, h2.le, ?_, ?_, ?_, ?_⟩, fun hq => ?_⟩
  · norm_num
  · norm_num
  · positivity
  · show h / 2 ≤ h
    linarith
  · have : (-1 / 2 : ℝ) = 0 := hq.1
    norm_num at this

/-- In the tangle formed by the vertical strand over `(1/4, 0)` and the horizontal round circle of
radius `1/8` around `(3/4, 0, 1/2)`, in the box of unit width and height, the point
`(7/8, 0, 1/2)` of the circle is not in the complement, and the centre `(3/4, 0, 1/2)` of the
circle is. -/
theorem strandAndCircle_complement :
    ((7 / 8 : ℝ), (0 : ℝ), (1 / 2 : ℝ)) ∉ (strandAndCircle 1 one_pos).complement ∧
      ((3 / 4 : ℝ), (0 : ℝ), (1 / 2 : ℝ)) ∈ (strandAndCircle 1 one_pos).complement := by
  constructor
  · have h : (strandAndCircle 1 one_pos).circle 0 0 = ((7 / 8 : ℝ), (0 : ℝ), (1 / 2 : ℝ)) := by
      show ringCurve (3 / 4) (1 / 8) (1 / 2) 0 = _
      simp only [ringCurve, mul_zero, Real.cos_zero, Real.sin_zero, mul_one]
      norm_num
    rw [← h]
    exact circle_notMem_complement _ 0 0
  · refine ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num,
      by norm_num⟩, ?_⟩
    rintro (hm | hm)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      obtain ⟨t, -, h'⟩ := hi
      rw [strandAndCircle_arc] at h'
      have := congrArg (fun q : ℝ × ℝ × ℝ => q.1) h'
      norm_num at this
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hm
      obtain ⟨t, h'⟩ := hj
      have h1 : (3 / 4 + 1 / 8 * Real.cos (2 * Real.pi * t) : ℝ) = 3 / 4 :=
        congrArg (fun q : ℝ × ℝ × ℝ => q.1) h'
      have h2 : (1 / 8 * Real.sin (2 * Real.pi * t) : ℝ) = 0 :=
        congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) h'
      have h3 := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
      have hc : Real.cos (2 * Real.pi * t) = 0 := by linarith
      have hs : Real.sin (2 * Real.pi * t) = 0 := by linarith
      rw [hc, hs] at h3
      norm_num at h3

/-- The tangle does not touch the front face of its box: every point of the face `y = -1` lies
in the complement. -/
theorem mem_complement_of_front {a c : ℕ} (T : TangleB a c) {x z : ℝ}
    (hx : x ∈ Icc (0 : ℝ) T.width) (hz : z ∈ Icc (0 : ℝ) T.height) :
    (x, -1, z) ∈ T.complement :=
  T.mem_complement_of_face ⟨hx, ⟨le_rfl, by norm_num⟩, hz⟩ (Or.inl rfl)

/-- The complement of a tangle with no component is the whole box. -/
theorem complement_eq_box_of_empty (T : TangleB 0 0) :
    T.complement = Icc (0 : ℝ) T.width ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) T.height) := by
  refine Set.ext fun q => ⟨fun hq => hq.1, fun hq => ⟨hq, ?_⟩⟩
  rintro (hm | hm)
  · obtain ⟨i, -⟩ := mem_iUnion.1 hm
    exact i.elim0
  · obtain ⟨j, -⟩ := mem_iUnion.1 hm
    exact j.elim0

/-- The complement of a tangle with an arc is not the whole box: the point in the middle of the
arc lies in the box and not in the complement. -/
theorem complement_ssubset_box {a c : ℕ} (T : TangleB a c) (i : Fin a) :
    T.complement ⊂ Icc (0 : ℝ) T.width ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) T.height) := by
  refine ⟨fun q hq => hq.1, fun hsub => ?_⟩
  have h1 := T.arc_mem_openBox i (1 / 2) ⟨by norm_num, by norm_num⟩
  refine arc_notMem_complement T i (t := 1 / 2) ⟨by norm_num, by norm_num⟩ (hsub ?_)
  exact ⟨⟨h1.1.le, h1.2.1.le⟩, ⟨h1.2.2.1.le, h1.2.2.2.1.le⟩, h1.2.2.2.2.1.le, h1.2.2.2.2.2.le⟩

/-- The complement of a tangle with no component is simply connected: the group is trivial. -/
theorem simplyConnectedSpace_complement_of_empty (T : TangleB 0 0) :
    SimplyConnectedSpace T.complement := by
  rw [complement_eq_box_of_empty]
  have h := ((convex_Icc (0 : ℝ) T.width).prod
    ((convex_Icc (-1 : ℝ) 1).prod (convex_Icc (0 : ℝ) T.height))).contractibleSpace
      ⟨(0, 0, 0), ⟨le_rfl, T.width_pos.le⟩, ⟨by norm_num, by norm_num⟩, le_rfl, T.height_pos.le⟩
  exact SimplyConnectedSpace.ofContractible _

/-- The complement of vertical strands is not simply connected: the loop around a strand turns
once around it. -/
theorem not_simplyConnectedSpace_complement_verticalStrands {n : ℕ} (h : ℝ) (hh : 0 < h)
    (p : Fin n → ℝ) (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) 1) (i : Fin n) :
    ¬ SimplyConnectedSpace (verticalStrands 1 h one_pos hh p hp hpw).complement := by
  intro hs
  have hL := IsStringLink.of_verticalStrands (hh := hh) (hp := hp) (hpw := hpw)
  have h₁ := hL.helixHom_meridianHom_of (verticalStrands_arc_eq 1 h one_pos hh p hp hpw i) i
  have h₂ : hL.meridianHom (FreeGroup.of i) = 1 :=
    MulOpposite.unop_injective (Subsingleton.elim _ _)
  rw [h₂, map_one, if_pos rfl] at h₁
  have h₃ : (0 : ℂ) = -(2 * Real.pi * Complex.I) := congrArg Multiplicative.toAdd h₁
  simp [Real.pi_ne_zero] at h₃

end TangleB
