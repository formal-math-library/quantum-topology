/-
Tests for framed string tangles in a ball.
-/
import Canon.Knot.BallTangle.Framed
import Canon.Lemmas.Links2.TangentHalfSpace
import Canon.Published2.StringTangle

/-!
# Tests for framed string tangles in a ball

In a round ball the framed string tangles are the framed tangles of Aiston and Morton without closed
components whose parallels start and end on the sphere.  In a cube the strings end inside the faces.
There are tangles with any number of parallel strings, and none in a space without boundary.
-/

namespace Published2.StringTangleSanity

noncomputable section

open Set Metric
open scoped ContDiff Topology

variable {B : Set (EuclideanSpace ℝ (Fin 3))} {k : ℕ} {c : EuclideanSpace ℝ (Fin 3)} {r : ℝ}

/-! ### Tangles in a round ball -/

/-- The tangent half-space of a round ball at an end of a string. -/
theorem exists_halfSpace_iff (hr : 0 < r) {p v f : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ sphere c r) :
    (∃ l : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
      posTangentConeAt (closedBall c r) p = {w | 0 ≤ l w} ∧ l v ≠ 0 ∧ l f = 0) ↔
      inner ℝ v (p - c) ≠ 0 ∧ inner ℝ f (p - c) = 0 := by
  rw [posTangentConeAt_closedBall hr hp]
  constructor
  · rintro ⟨l, hl, hv, hf⟩
    have h (w : EuclideanSpace ℝ (Fin 3)) : inner ℝ (p - c) w ≤ 0 ↔ 0 ≤ l w := Set.ext_iff.1 hl w
    refine ⟨fun h0 => hv (le_antisymm ?_ ((h v).1 ?_)), le_antisymm ?_ ?_⟩
    · have := (h (-v)).1 (by rw [inner_neg_right, real_inner_comm, h0, neg_zero])
      rwa [map_neg, neg_nonneg] at this
    · rw [real_inner_comm, h0]
    · rw [real_inner_comm]
      exact (h f).2 hf.ge
    · have := (h (-f)).2 (by rw [map_neg, hf, neg_zero])
      rwa [inner_neg_right, neg_nonpos, real_inner_comm] at this
  · rintro ⟨hv, hf⟩
    have hl (w : EuclideanSpace ℝ (Fin 3)) : (-innerSL ℝ (p - c)) w = -inner ℝ (p - c) w := rfl
    refine ⟨-innerSL ℝ (p - c), ?_, ?_, ?_⟩
    · exact Set.ext fun w => by rw [mem_ofPred_eq, mem_ofPred_eq, hl, neg_nonneg]
    · rwa [hl, neg_ne_zero, real_inner_comm]
    · rw [hl, real_inner_comm, hf, neg_zero]

/-- The ends of a string of a round ball lie on its sphere. -/
theorem string_mem_sphere (hr : 0 < r) (T : StringTangle (closedBall c r) k) (i : Fin k) {t : ℝ}
    (ht : t ∈ ({0, 1} : Set ℝ)) : T.string i t ∈ sphere c r := by
  obtain ⟨l, hl, hv, -⟩ := T.transverse i t ht
  have h1 := notMem_interior_of_posTangentConeAt_eq hl hv
  rw [interior_closedBall c hr.ne'] at h1
  rw [← closedBall_sdiff_ball]
  exact ⟨T.string_mem i t ht, h1⟩

/-- A framed string tangle in a round ball is a framed tangle without closed components. -/
def toBallTangle (hr : 0 < r) (T : StringTangle (closedBall c r) k) :
    Knot.FramedBallTangle c r (range fun i => T.string i 0) (range fun i => T.string i 1) where
  arcs := k
  circles := 0
  arc := T.string
  circle := Fin.elim0
  arc_contDiff := T.contDiff_string
  circle_contDiff j := j.elim0
  circle_periodic j := j.elim0
  arc_deriv_ne_zero i t ht := (T.linearIndependent i t ht).ne_zero 0
  circle_deriv_ne_zero j := j.elim0
  arc_injective i i' t ht t' ht' h := T.string_injective i i' t ht t' ht' h
  circle_injective j := j.elim0
  arc_ne_circle _ j := j.elim0
  arc_mem_ball i t ht := by
    have := T.string_mem_interior i t ht
    rwa [interior_closedBall c hr.ne'] at this
  circle_mem_ball j := j.elim0
  arc_zero_mem_sphere i := string_mem_sphere hr T i (by simp)
  arc_one_mem_sphere i := string_mem_sphere hr T i (by simp)
  arc_zero_transverse i :=
    ((exists_halfSpace_iff hr (string_mem_sphere hr T i (by simp))).1
      (T.transverse i 0 (by simp))).1
  arc_one_transverse i :=
    ((exists_halfSpace_iff hr (string_mem_sphere hr T i (by simp))).1
      (T.transverse i 1 (by simp))).1
  range_arc_zero := rfl
  range_arc_one := rfl
  arcFrame := T.framing
  circleFrame := Fin.elim0
  arcFrame_contDiff := T.contDiff_framing
  circleFrame_contDiff j := j.elim0
  circleFrame_periodic j := j.elim0
  arcFrame_ne_smul i t ht a h := by
    have h1 := LinearIndependent.pair_iff.1 (T.linearIndependent i t ht) a (-1) (by rw [h]; module)
    norm_num at h1
  circleFrame_ne_smul j := j.elim0

/-- A framed tangle in a round ball without closed components, whose framing is tangent to the
sphere at the ends, is a framed string tangle. -/
def ofBallTangle (hr : 0 < r) {PI PO : Set (EuclideanSpace ℝ (Fin 3))}
    (S : Knot.FramedBallTangle c r PI PO)
    (h : ∀ i, ∀ t ∈ ({0, 1} : Set ℝ), inner ℝ (S.arcFrame i t) (S.arc i t - c) = 0) :
    StringTangle (closedBall c r) S.arcs where
  string := S.arc
  framing := S.arcFrame
  contDiff_string := S.arc_contDiff
  contDiff_framing := S.arcFrame_contDiff
  string_injective := S.arc_injective
  linearIndependent i t ht := by
    rw [LinearIndependent.pair_iff' (S.arc_deriv_ne_zero i t ht)]
    exact fun a h => S.arcFrame_ne_smul i t ht a h.symm
  string_mem_interior i t ht := by
    rw [interior_closedBall c hr.ne']
    exact S.arc_mem_ball i t ht
  string_mem i t ht := by
    rcases ht with rfl | rfl
    · exact sphere_subset_closedBall (S.arc_zero_mem_sphere i)
    · exact sphere_subset_closedBall (S.arc_one_mem_sphere i)
  transverse i t ht := by
    rcases ht with rfl | rfl
    · exact (exists_halfSpace_iff hr (S.arc_zero_mem_sphere i)).2
        ⟨S.arc_zero_transverse i, h i 0 (by simp)⟩
    · exact (exists_halfSpace_iff hr (S.arc_one_mem_sphere i)).2
        ⟨S.arc_one_transverse i, h i 1 (by simp)⟩

/-- The two constructions are inverse to each other. -/
theorem ofBallTangle_toBallTangle (hr : 0 < r) (T : StringTangle (closedBall c r) k) :
    ofBallTangle hr (toBallTangle hr T) (fun i t ht => ((exists_halfSpace_iff hr
      (string_mem_sphere hr T i ht)).1 (T.transverse i t ht)).2) = T := rfl

/-! ### Tangles in a cube -/

/-- In a cube a string runs from the inside of a face to the inside of a face, it is not parallel to
the face at its end, and its framing is. -/
theorem exists_face (T : StringTangle Skein.standardBall k) (i : Fin k) {t : ℝ}
    (ht : t ∈ ({0, 1} : Set ℝ)) : ∃ a, |T.string i t a| = 3 ∧ (∀ b ≠ a, |T.string i t b| < 3) ∧
      deriv (T.string i) t a ≠ 0 ∧ T.framing i t a = 0 :=
  (exists_posTangentConeAt_standardBall_iff (T.string_mem i t ht)).1 (T.transverse i t ht)

/-- Different strings are disjoint. -/
theorem disjoint_strings (T : StringTangle B k) {i j : Fin k} (hij : i ≠ j) :
    Disjoint (T.string i '' Icc 0 1) (T.string j '' Icc 0 1) := by
  rw [disjoint_left]
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, h⟩
  exact hij (T.string_injective j i t ht s hs h).1.symm

/-! ### Examples -/

/-- The position of a string between `-1` and `1`. -/
theorem abs_position_lt (i : Fin k) : |((i : ℕ) : ℝ) / (k + 1)| < 3 := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hi : ((i : ℕ) : ℝ) < k := by exact_mod_cast i.2
  rw [abs_of_nonneg (by positivity), div_lt_iff₀ hk]
  linarith

/-- The velocity of a vertical string. -/
theorem deriv_vertical (x t : ℝ) :
    deriv (fun t => !₂[x, 0, 6 * t - 3] : ℝ → EuclideanSpace ℝ (Fin 3)) t = !₂[0, 0, 6] := by
  have h : (fun t => !₂[x, 0, 6 * t - 3] : ℝ → EuclideanSpace ℝ (Fin 3)) =
      fun t => t • !₂[0, 0, 6] + !₂[x, 0, -3] := by
    ext t a
    fin_cases a <;> simp
    ring
  rw [h]
  simpa using (((hasDerivAt_id t).smul_const !₂[(0 : ℝ), 0, 6]).add_const !₂[x, 0, -3]).deriv

/-- The trivial tangle with `k` parallel strings in the cube. -/
def parallelStrings (k : ℕ) : StringTangle Skein.standardBall k where
  string i t := !₂[((i : ℕ) : ℝ) / (k + 1), 0, 6 * t - 3]
  framing _ _ := !₂[1, 0, 0]
  contDiff_string i := by
    refine contDiff_euclidean.2 fun a => ?_
    fin_cases a
    exacts [contDiff_const, contDiff_const, (contDiff_const.mul contDiff_id).sub contDiff_const]
  contDiff_framing _ := contDiff_const
  string_injective i j s _ t _ h := by
    have h0 : ((i : ℕ) : ℝ) / (k + 1) = ((j : ℕ) : ℝ) / (k + 1) := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h2 : 6 * s - 3 = 6 * t - 3 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [div_left_inj' hk, Nat.cast_inj] at h0
    exact ⟨Fin.ext h0, by linarith⟩
  linearIndependent i t _ := by
    rw [deriv_vertical, LinearIndependent.pair_iff]
    intro a b h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    simp at h0 h2
    exact ⟨h2, h0⟩
  string_mem_interior i t ht := mem_interior_standardBall fun a => by
    fin_cases a
    · exact abs_position_lt i
    · simp
    · exact abs_lt.2 ⟨by simp; linarith [ht.1], by simp; linarith [ht.2]⟩
  string_mem i t ht a := by
    fin_cases a
    · exact (abs_position_lt i).le
    · simp
    · rcases ht with rfl | rfl <;> norm_num
  transverse i t ht := by
    have h3 : |6 * t - 3| = 3 := by rcases ht with rfl | rfl <;> norm_num
    refine (exists_posTangentConeAt_standardBall_iff fun a => ?_).2 ⟨2, h3, fun a ha => ?_, ?_, rfl⟩
    · fin_cases a
      exacts [(abs_position_lt i).le, by simp, h3.le]
    · fin_cases a
      exacts [abs_position_lt i, by simp, absurd rfl ha]
    · rw [deriv_vertical]
      simp

/-- There is no string in a space without boundary. -/
theorem isEmpty_univ : IsEmpty (StringTangle univ (k + 1)) := by
  refine ⟨fun T => ?_⟩
  obtain ⟨l, hl, hv, -⟩ := T.transverse 0 0 (by simp)
  exact notMem_interior_of_posTangentConeAt_eq hl hv (by simp)

end

end Published2.StringTangleSanity
