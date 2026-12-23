import Canon.Other.Proofs.Lemmas.Manifold.Surface.Orientation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Circle.LoopPaths
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.EmbeddedSquare
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.PartMap
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.StarMap
import Canon.Other.Proofs.QuantumInvariant.StringNet.CollarInsertion
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The net of a vertex with a loop round the annulus

For boundary values `V` and `W`, a colour `X` and a morphism from the unit to the colours around
the vertex, the graph has one vertex at the radius `√2` opposite to parameter one, legs to all
boundary points that do not pass parameter one and a loop coloured `X` round the annulus. From
the outer legs, listed by increasing angle, the half-edges are listed anticlockwise.
-/

open CategoryTheory MonoidalCategory Set Function
open scoped Real

noncomputable section

namespace Canon.StringNet.LoopNet

universe v u

variable {C : Type u}

/-- The edges: the outer legs, the inner legs and the loop. -/
abbrev Arc (V W : BoundaryValue Circle C) : Type := Fin W.size ⊕ Fin V.size ⊕ Unit

variable {V W : BoundaryValue Circle C}

variable (V W) in
/-- The half-edges at the vertex, anticlockwise: the loop leaving towards smaller angles, the
outer legs by increasing angle, the loop arriving, the inner legs by decreasing angle. -/
def halfList : List (TangleEnd (Arc V W)) :=
  (.inr (.inr ()), true) ::
    ((List.ofFn fun i => ((.inl (angleOrder W i), true) : TangleEnd (Arc V W))) ++
      (.inr (.inr ()), false) ::
        List.ofFn fun i => ((.inr (.inl (angleOrder V i.rev)), true) : TangleEnd (Arc V W)))

/-- The end of a piece in the strip. -/
def arcEnd : Arc V W → ℂ
  | .inl x => legEnd true (circleAngle (W.point x))
  | .inr (.inl x) => legEnd false (circleAngle (V.point x))
  | .inr (.inr _) => loopEnd

/-- The direction of a half-edge at the middle of the strip. -/
def direction : TangleEnd (Arc V W) → ℝ
  | (.inl x, _) => legAngle true (circleAngle (W.point x))
  | (.inr (.inl x), _) => legAngle false (circleAngle (V.point x))
  | (.inr (.inr _), true) => -(π / 2)
  | (.inr (.inr _), false) => π / 2

/-- The length of a half-edge in the strip. -/
def length : TangleEnd (Arc V W) → ℝ
  | (.inl x, _) => stripHalf * Real.sqrt (1 + ((circleAngle (W.point x) - π) / stripHalf) ^ 2)
  | (.inr (.inl x), _) =>
    stripHalf * Real.sqrt (1 + ((circleAngle (V.point x) - π) / stripHalf) ^ 2)
  | (.inr (.inr _), _) => 2 * π

/-- The half-edges listed are the outgoing ends of all pieces and the arriving end of the loop. -/
theorem mem_halfList {a : TangleEnd (Arc V W)} :
    a ∈ halfList V W ↔ a.2 = true ∨ a = (.inr (.inr ()), false) := by
  obtain ⟨(x | x | ⟨⟩), (_ | _)⟩ := a <;> simp [halfList, List.mem_ofFn']
  · exact ⟨_, (angleOrder W).apply_symm_apply x⟩
  · exact ⟨((angleOrder V).symm x).rev, by simp⟩

/-- No half-edge is listed twice. -/
theorem nodup_halfList : (halfList V W).Nodup := by
  simp only [halfList, List.nodup_append, List.nodup_cons, List.nodup_ofFn, List.mem_append,
    List.mem_ofFn', List.mem_cons]
  refine ⟨by simp, fun i j h => by simpa using h,
    ⟨by simp, fun i j h => by simpa [Fin.rev_inj] using h⟩, by simp⟩

/-- The directions increase along the list. -/
theorem pairwise_direction : (halfList V W).Pairwise fun a b => direction a < direction b := by
  have h₀ : ∀ u : ℝ, Real.arctan u ∈ Ioo (-(π / 2)) (π / 2) := fun u =>
    Real.arctan_mem_Ioo u
  have hW : ∀ i, direction ((.inl (angleOrder W i), true) : TangleEnd (Arc V W)) ∈
      Ioo (-(π / 2)) (π / 2) := fun i => h₀ _
  have hV : ∀ i, direction ((.inr (.inl (angleOrder V i)), true) : TangleEnd (Arc V W)) ∈
      Ioo (π / 2) (3 * π / 2) := fun i => by
    obtain ⟨h1, h2⟩ := h₀ ((circleAngle (V.point (angleOrder V i)) - π) / stripHalf)
    show π - _ ∈ _
    constructor <;> linarith
  simp only [halfList, List.pairwise_append, List.pairwise_ofFn, List.pairwise_cons,
    List.mem_append, List.mem_ofFn', List.mem_cons]
  refine ⟨?_, fun i j h => ?_, ⟨?_, fun i j h => ?_⟩, ?_⟩
  · rintro b (⟨i, rfl⟩ | rfl | ⟨i, rfl⟩)
    · exact (hW i).1
    · show -(π / 2) < π / 2
      linarith [Real.pi_pos]
    · show -(π / 2) < _
      linarith [(hV i.rev).1, Real.pi_pos]
  · exact Real.arctan_strictMono (div_lt_div_of_pos_right
      (sub_lt_sub_right (angleAt_strictMono W h) _) stripHalf_mem.1)
  · rintro b ⟨i, rfl⟩
    exact (hV i.rev).1
  · have := Real.arctan_strictMono (div_lt_div_of_pos_right
      (sub_lt_sub_right (angleAt_strictMono V (Fin.rev_lt_rev.2 h)) π) stripHalf_mem.1)
    show π - _ < π - _
    exact sub_lt_sub_left this π
  · rintro _ ⟨i, rfl⟩ b (rfl | ⟨j, rfl⟩)
    · exact (hW i).2
    · exact (hW i).2.trans (hV j.rev).1

/-- All directions lie within one turn. -/
theorem direction_mem (a : TangleEnd (Arc V W)) : direction a ∈ Ico (-(π / 2)) (3 * π / 2) := by
  have h₀ : ∀ u : ℝ, Real.arctan u ∈ Ioo (-(π / 2)) (π / 2) := fun u =>
    Real.arctan_mem_Ioo u
  obtain ⟨(x | x | ⟨⟩), b⟩ := a
  · obtain ⟨h1, h2⟩ := h₀ ((circleAngle (W.point x) - π) / stripHalf)
    constructor <;> simp only [direction, legAngle, cond_true] <;> linarith [Real.pi_pos]
  · obtain ⟨h1, h2⟩ := h₀ ((circleAngle (V.point x) - π) / stripHalf)
    constructor <;> simp only [direction, legAngle, cond_false] <;> linarith [Real.pi_pos]
  · cases b <;> constructor <;> simp only [direction] <;> linarith [Real.pi_pos]

/-- A half-edge is longer than the half width of the strip. -/
theorem stripHalf_le_length (a : TangleEnd (Arc V W)) : stripHalf ≤ length a := by
  obtain ⟨(x | x | ⟨⟩), b⟩ := a
  iterate 2
    exact le_mul_of_one_le_right stripHalf_mem.1.le
      (Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg _)))
  show stripHalf ≤ 2 * π
  linarith [stripHalf_mem.2, Real.pi_gt_three]

/-- An edge of the net. -/
def path (e : Arc V W) (t : ℝ) : ℂ := Complex.exp (stripPath (arcEnd e) t)

/-- Near the vertex a half-edge is the exponential of a ray. -/
theorem path_ray {a : TangleEnd (Arc V W)} (ha : a ∈ halfList V W) (s : ℝ) :
    path a.1 (cond a.2 s (1 - s)) = Complex.exp
      (stripCentre + ((s * length a : ℝ) : ℂ) * Complex.exp (direction a * Complex.I)) := by
  have key : ∀ (b : ℂ) (ρ β : ℝ), b - stripCentre = (ρ : ℂ) * Complex.exp (β * Complex.I) →
      Complex.exp (stripPath b s) =
        Complex.exp (stripCentre + ((s * ρ : ℝ) : ℂ) * Complex.exp (β * Complex.I)) := by
    intro b ρ β h
    rw [stripPath, h]
    push_cast
    ring_nf
  rcases mem_halfList.1 ha with h | rfl
  · obtain ⟨(x | x | ⟨⟩), b⟩ := a <;> cases h
    · exact key _ _ _ (legEnd_sub true _)
    · exact key _ _ _ (legEnd_sub false _)
    · exact key loopEnd _ _ (Complex.ext
        (by
          simp only [loopEnd, stripCentre, length, direction, Complex.sub_re, sub_self,
            Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
            Real.cos_pi_div_two, mul_zero])
        (by
          simp only [loopEnd, stripCentre, length, direction, Complex.sub_im,
            Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_neg,
            Real.sin_pi_div_two]
          ring))
  · refine exp_eq_iff_strip.2 ⟨?_, -1, ?_⟩
    · simp only [arcEnd, cond_false, stripPath_re, length, direction, Complex.add_re,
        Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      rw [Real.cos_pi_div_two]
      simp [loopEnd, stripCentre]
    · simp only [arcEnd, cond_false, stripPath_im, length, direction, Complex.add_im,
        Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      rw [Real.sin_pi_div_two]
      simp [loopEnd, stripCentre]
      ring

/-- The height of a piece lies within less than a turn above parameter one. -/
theorem im_stripPath_mem (e : Arc V W) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (e = .inr (.inr ()) ∧ (stripPath (arcEnd e) t).im = π - t * (2 * π)) ∨
      (stripPath (arcEnd e) t).im ∈ Ico 0 (2 * π) := by
  rcases e with x | x | ⟨⟩
  rotate_left 2
  · exact .inl ⟨rfl, by rw [stripPath_im]; simp only [arcEnd, loopEnd]; ring⟩
  all_goals
    right
    rw [stripPath_im]
  on_goal 1 => obtain ⟨h1, h2⟩ := circleAngle_mem (W.point x)
  on_goal 2 => obtain ⟨h1, h2⟩ := circleAngle_mem (V.point x)
  all_goals
    simp only [arcEnd, legEnd]
    rcases eq_or_lt_of_le ht.2 with rfl | ht'
    · constructor <;> linarith
    · constructor <;> nlinarith [ht.1, Real.pi_pos]

/-- The abscissa of a piece. -/
theorem re_stripPath (e : Arc V W) (t : ℝ) : (stripPath (arcEnd e) t).re =
    stripHalf + t * stripHalf * Sum.elim (fun _ => 1) (Sum.elim (fun _ => -1) fun _ => 0) e := by
  rcases e with x | x | ⟨⟩ <;> rw [stripPath_re] <;>
    simp only [arcEnd, legEnd, loopEnd, cond_true, cond_false, Sum.elim_inl, Sum.elim_inr] <;> ring

/-- A piece stays strictly between the sides before its end. -/
theorem re_stripPath_mem (e : Arc V W) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    (stripPath (arcEnd e) t).re ∈ Ioo 0 (2 * stripHalf) := by
  have := stripHalf_mem.1
  rcases e with x | x | ⟨⟩ <;> rw [re_stripPath] <;> constructor <;>
    simp only [Sum.elim_inl, Sum.elim_inr] <;> nlinarith [ht.1, ht.2]

/-- The edges meet away from their ends only trivially. -/
theorem path_inj {e e' : Arc V W} {t t' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Ioo (0 : ℝ) 1)
    (h : path e t = path e' t') : e = e' ∧ t = t' := by
  obtain ⟨hre, n, him⟩ := exp_eq_iff_strip.1 h
  rw [re_stripPath, re_stripPath] at hre
  have hs := stripHalf_mem.1
  have p1 : 0 < t * stripHalf := mul_pos ht.1 hs
  have p2 : 0 < t' * stripHalf := mul_pos ht'.1 hs
  have hT : 0 < t * (2 * π) ∧ t * (2 * π) < 2 * π :=
    ⟨mul_pos ht.1 Real.two_pi_pos, mul_lt_of_lt_one_left Real.two_pi_pos ht.2⟩
  rw [stripPath_im, stripPath_im] at him
  rcases e with x | x | ⟨⟩ <;> rcases e' with y | y | ⟨⟩ <;>
    simp only [Sum.elim_inl, Sum.elim_inr, mul_one, mul_neg, mul_zero] at hre <;>
    try (exfalso; linarith)
  · obtain rfl : t = t' := mul_right_cancel₀ hs.ne' (by linarith)
    refine ⟨?_, rfl⟩
    have hx := circleAngle_mem (W.point x)
    have hy := circleAngle_mem (W.point y)
    simp only [arcEnd, legEnd] at him
    have h1 : t * (circleAngle (W.point x) - circleAngle (W.point y)) = n * (2 * π) := by linarith
    obtain rfl : n = 0 := eq_zero_of_abs_lt h1 (by
      rw [abs_mul, abs_of_pos ht.1]
      calc t * |circleAngle (W.point x) - circleAngle (W.point y)| ≤ 1 * |_| :=
            mul_le_mul_of_nonneg_right ht.2.le (abs_nonneg _)
        _ < 2 * π := by
          rw [one_mul, abs_lt]
          constructor <;> linarith [hx.1, hx.2, hy.1, hy.2])
    simp only [Int.cast_zero, zero_mul, mul_eq_zero, sub_eq_zero, ht.1.ne', false_or] at h1
    rw [W.point_injective (circleAngle_injective h1)]
  · obtain rfl : t = t' := mul_right_cancel₀ hs.ne' (by linarith)
    refine ⟨?_, rfl⟩
    have hx := circleAngle_mem (V.point x)
    have hy := circleAngle_mem (V.point y)
    simp only [arcEnd, legEnd] at him
    have h1 : t * (circleAngle (V.point x) - circleAngle (V.point y)) = n * (2 * π) := by linarith
    obtain rfl : n = 0 := eq_zero_of_abs_lt h1 (by
      rw [abs_mul, abs_of_pos ht.1]
      calc t * |circleAngle (V.point x) - circleAngle (V.point y)| ≤ 1 * |_| :=
            mul_le_mul_of_nonneg_right ht.2.le (abs_nonneg _)
        _ < 2 * π := by
          rw [one_mul, abs_lt]
          constructor <;> linarith [hx.1, hx.2, hy.1, hy.2])
    simp only [Int.cast_zero, zero_mul, mul_eq_zero, sub_eq_zero, ht.1.ne', false_or] at h1
    rw [V.point_injective (circleAngle_injective h1)]
  · simp only [arcEnd, loopEnd] at him
    have h1 : (t' - t) * (2 * π) = n * (2 * π) := by linarith
    obtain rfl : n = 0 := eq_zero_of_abs_lt h1 (by
      rw [abs_mul, abs_of_pos Real.two_pi_pos]
      refine mul_lt_of_lt_one_left Real.two_pi_pos ?_
      rw [abs_lt]
      constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2])
    simp [sub_eq_zero, Real.pi_ne_zero] at h1
    exact ⟨rfl, h1.symm⟩

/-- An edge does not pass through the vertex. -/
theorem path_ne_centre (e : Arc V W) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    path e t ≠ Complex.exp stripCentre := fun h => by
  obtain ⟨hre, n, him⟩ := exp_eq_iff_strip.1 h
  rw [re_stripPath] at hre
  have hs := stripHalf_mem.1
  have p1 : 0 < t * stripHalf := mul_pos ht.1 hs
  rcases e with x | x | ⟨⟩ <;>
    simp only [Sum.elim_inl, Sum.elim_inr, mul_one, mul_neg, mul_zero, stripCentre] at hre <;>
    try linarith
  rw [stripPath_im] at him
  simp only [arcEnd, loopEnd, stripCentre] at him
  have h1 : -(t * (2 * π)) = n * (2 * π) := by linarith
  obtain rfl : n = 0 := eq_zero_of_abs_lt h1 (by
    rw [abs_neg, abs_of_pos (mul_pos ht.1 Real.two_pi_pos)]
    exact mul_lt_of_lt_one_left Real.two_pi_pos ht.2)
  simp [Real.pi_ne_zero, ht.1.ne'] at h1

/-- A point of an edge near the vertex is on a half-edge. -/
theorem exists_ray_of_path_eq {e : Arc V W} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {w : ℂ}
    (hw : ‖w‖ < stripHalf) (h : path e t = Complex.exp (stripCentre + w)) :
    ∃ a ∈ halfList V W, a.1 = e ∧ ∃ s ∈ Icc (0 : ℝ) 1, t = cond a.2 s (1 - s) ∧
      w = ((s * length a : ℝ) : ℂ) * Complex.exp (direction a * Complex.I) := by
  have hwi := abs_le.1 (Complex.abs_im_le_norm w)
  have hs := stripHalf_mem
  have hπ := Real.pi_gt_three
  have fin : ∀ a ∈ halfList V W, a.1 = e → ∀ s ∈ Icc (0 : ℝ) 1, t = cond a.2 s (1 - s) →
      |w.im - (((s * length a : ℝ) : ℂ) * Complex.exp (direction a * Complex.I)).im| < 2 * π →
      ∃ a ∈ halfList V W, a.1 = e ∧ ∃ s ∈ Icc (0 : ℝ) 1, t = cond a.2 s (1 - s) ∧
        w = ((s * length a : ℝ) : ℂ) * Complex.exp (direction a * Complex.I) := by
    intro a ha hae s hs hts hlt
    refine ⟨a, ha, hae, s, hs, hts, ?_⟩
    have := path_ray ha s
    rw [hae, ← hts, h] at this
    exact add_left_cancel (eq_of_exp_eq this (by simpa using hlt))
  obtain ⟨-, n, him⟩ := exp_eq_iff_strip.1 h
  rcases e with x | x | ⟨⟩
  rotate_left 2
  · rcases le_total t (1 / 2) with ht' | ht'
    · refine fin (.inr (.inr ()), true) (mem_halfList.2 (.inl rfl)) rfl t ht rfl ?_
      simp only [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, length, direction,
        Real.sin_neg, Real.sin_pi_div_two, abs_lt]
      constructor <;> nlinarith [ht.1, ht', hw, hwi.1, hwi.2, hs.2, hπ]
    · refine fin (.inr (.inr ()), false) (mem_halfList.2 (.inr rfl)) rfl (1 - t)
        ⟨by linarith [ht.2], by linarith [ht.1]⟩ (by simp) ?_
      simp only [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, length, direction, abs_lt]
      rw [Real.sin_pi_div_two]
      constructor <;> nlinarith [ht.2, ht', hw, hwi.1, hwi.2, hs.2, hπ]
  all_goals
    refine fin (_, true) (mem_halfList.2 (.inl rfl)) rfl t ht rfl ?_
  on_goal 1 =>
    rcases im_stripPath_mem (V := V) (W := W) (.inl x) ht with ⟨h', -⟩ | h'
    · simp at h'
    have hl := congrArg Complex.im (legEnd_sub true (circleAngle (W.point x)))
  on_goal 2 =>
    rcases im_stripPath_mem (V := V) (W := W) (.inr (.inl x)) ht with ⟨h', -⟩ | h'
    · simp at h'
    have hl := congrArg Complex.im (legEnd_sub false (circleAngle (V.point x)))
  all_goals
    rw [stripPath_im] at h'
    simp only [Complex.sub_im, Complex.im_ofReal_mul, arcEnd, legEnd, stripCentre] at hl h' ⊢
    simp only [length, direction, mul_assoc t] at hl ⊢
    rw [← hl, abs_lt]
    constructor <;> linarith [h'.1, h'.2, hw, hwi.1, hwi.2, hs.2, hπ]

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The colours of the edges. -/
def arcColour (X : C) : Arc V W → C :=
  Sum.elim W.colour (Sum.elim (fun x => (V.colour x)ᘁ) fun _ => X)

variable (V W) in
/-- The colours round the vertex. -/
abbrev loopEnds (X : C) : List (TangleEnd C) :=
  (halfList V W).map fun a => (arcColour X a.1, a.2)

variable (V W) in
/-- The data of the net. -/
def loopData (X : C) (φ : 𝟙_ C ⟶ endsObject id (loopEnds V W X)) :
    GraphData (annulusValue V W) :=
  GraphData.ofFintype (P := Unit) (fun _ => Complex.exp stripCentre) path (fun _ => ())
    (Sum.elim (fun x => .inr ((annulusEnd V W).symm (.inr x)))
      (Sum.elim (fun x => .inr ((annulusEnd V W).symm (.inl x))) fun _ => .inl ()))
    (arcColour X) (fun _ => halfList V W) fun _ => φ

variable (X : C) (φ : 𝟙_ C ⟶ endsObject id (loopEnds V W X))

/-- The number of an edge. -/
def arc : Arc V W ≃ Fin (loopData V W X φ).numEdges := Fintype.equivFin _

/-- The number of the vertex. -/
def node : Fin (loopData V W X φ).numVertices := Fintype.equivFin Unit ()

/-- There is one vertex. -/
theorem eq_node (v : Fin (loopData V W X φ).numVertices) : v = node X φ := by
  obtain ⟨⟨⟩, rfl⟩ := (Fintype.equivFin Unit).surjective v
  rfl

@[simp]
theorem vertex_node (v : Fin (loopData V W X φ).numVertices) :
    (loopData V W X φ).vertex v = Complex.exp stripCentre := rfl

@[simp]
theorem edge_arc (e : Arc V W) (t : ℝ) : (loopData V W X φ).edge (arc X φ e) t = path e t := by
  simp only [loopData, GraphData.ofFintype, arc]
  erw [Equiv.symm_apply_apply]

@[simp]
theorem colour_arc (e : Arc V W) :
    (loopData V W X φ).colour (arc X φ e) = arcColour X e := by
  simp only [loopData, GraphData.ofFintype, arc]
  erw [Equiv.symm_apply_apply]

@[simp]
theorem target_arc (e : Arc V W) : (loopData V W X φ).target (arc X φ e) =
    Sum.elim (fun x => Sum.inr ((annulusEnd V W).symm (.inr x)))
      (Sum.elim (fun x => Sum.inr ((annulusEnd V W).symm (.inl x))) fun _ => Sum.inl (node X φ))
      e := by
  simp only [loopData, GraphData.ofFintype, arc]
  erw [Equiv.symm_apply_apply]
  rcases e with x | x | ⟨⟩ <;> rfl

theorem halfEdges_node (v : Fin (loopData V W X φ).numVertices) :
    (loopData V W X φ).halfEdges v = (halfList V W).map fun a => (arc X φ a.1, a.2) := rfl

/-- The colours of the half-edges at the vertex. -/
theorem ends_node (v : Fin (loopData V W X φ).numVertices) :
    (loopData V W X φ).ends v = loopEnds V W X := by
  simp [GraphData.ends, halfEdges_node, Function.comp_def]

/-- The colour of the vertex. -/
theorem vertexColour_node (v : Fin (loopData V W X φ).numVertices) :
    (loopData V W X φ).vertexColour v ≫
      eqToHom (congrArg (endsObject id) (ends_node X φ v)) = φ := by
  exact eq_of_heq ((comp_eqToHom_heq _ _).trans (comp_eqToHom_heq _ _))

variable (V W) in
/-- The net of a vertex with a loop as a coloured graph. -/
def loopGraph :
    ColouredGraph SurfaceOrientation.plane annulus (annulusValue V W) where
  toGraphData := loopData V W X φ
  vertex_injective v w _ := (eq_node X φ v).trans (eq_node X φ w).symm
  continuousOn_edge e := by
    obtain ⟨e, rfl⟩ := (arc X φ).surjective e
    refine Continuous.continuousOn ?_
    rw [show (loopData V W X φ).edge (arc X φ e) = path e from funext (edge_arc X φ e)]
    unfold path stripPath
    fun_prop
  edge_zero e := by
    obtain ⟨e, rfl⟩ := (arc X φ).surjective e
    simp [path]
  edge_one e := by
    obtain ⟨e, rfl⟩ := (arc X φ).surjective e
    rw [edge_arc, target_arc, path, stripPath_one]
    rcases e with x | x | ⟨⟩
    · show _ = (annulusValue V W).point _
      rw [annulusValue_point, arcEnd, exp_legEnd_true, exp_circleAngle]
      simp [annulusPoint]
    · show _ = (annulusValue V W).point _
      rw [annulusValue_point, arcEnd, exp_legEnd_false, exp_circleAngle]
      norm_num [annulusPoint]
    · exact exp_eq_iff_strip.2 ⟨rfl, -1, by simp [arcEnd, loopEnd, stripCentre]; ring⟩
  edge_injOn e := by
    obtain ⟨e, rfl⟩ := (arc X φ).surjective e
    intro t ht t' ht' h
    rw [edge_arc, edge_arc] at h
    exact (path_inj ht ht' h).2
  edge_mem e t ht := by
    obtain ⟨e, rfl⟩ := (arc X φ).surjective e
    rw [edge_arc]
    have hn := norm_exp_mem (re_stripPath_mem e ⟨ht.1.le, ht.2⟩)
    refine ⟨⟨hn, (SurfaceOrientation.isPositiveAt_plane (by fun_prop)
      (isPlaneOrientationPreservingAt_id _)).1⟩, ?_⟩
    rintro (⟨v, hv⟩ | ⟨p, hp⟩)
    · exact path_ne_centre e ht hv.symm
    · obtain ⟨y, rfl⟩ := (annulusEnd V W).symm.surjective p
      rw [annulusValue_point] at hp
      have hh := congrArg norm hp
      rcases y with y | y <;>
        simp only [Sum.elim_inl, Sum.elim_inr, norm_annulusPoint _ (show (1 : ℝ) ≤ 2 by norm_num),
          norm_annulusPoint _ (show (0 : ℝ) ≤ 2 by norm_num)] at hh <;>
        simp only [path] at hh <;> linarith [hn.1, hn.2]
  edge_disjoint e e' hne t ht t' ht' h := by
    obtain ⟨e, rfl⟩ := (arc X φ).surjective e
    obtain ⟨e', rfl⟩ := (arc X φ).surjective e'
    rw [edge_arc, edge_arc] at h
    exact hne (congrArg _ (path_inj ht ht' h).1)
  existsUnique_leg p := by
    obtain ⟨y, rfl⟩ := (annulusEnd V W).symm.surjective p
    refine ⟨arc X φ (y.elim (fun x => .inr (.inl x)) .inl), by cases y <;> simp, fun e he => ?_⟩
    obtain ⟨e, rfl⟩ := (arc X φ).surjective e
    rcases e with x | x | ⟨⟩ <;> simp at he <;> subst he <;> rfl
  leg_colour e p h := by
    obtain ⟨e, rfl⟩ := (arc X φ).surjective e
    rcases e with x | x | ⟨⟩ <;> simp at h <;> subst h <;> simp [arcColour]
  nodup_halfEdges v := by
    rw [halfEdges_node]
    exact (nodup_halfList (V := V) (W := W)).map fun a b h => by simpa [Prod.ext_iff] using h
  mem_halfEdges v a := by
    obtain ⟨e, b⟩ := a
    obtain ⟨e, rfl⟩ := (arc X φ).surjective e
    have hv := eq_node X φ v
    simp only [halfEdges_node, List.mem_map, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq,
      Prod.exists]
    constructor
    · rintro ⟨a, b', h, rfl, rfl⟩
      cases b' with
      | true => exact (eq_node X φ _).trans hv.symm
      | false =>
        rcases mem_halfList.1 h with h' | h'
        · simp at h'
        · simp [(Prod.mk.inj h').1, hv]
    · intro h
      refine ⟨e, b, mem_halfList.2 ?_, rfl, rfl⟩
      cases b with
      | true => exact .inl rfl
      | false => rcases e with x | x | ⟨⟩ <;> simp at h ⊢
  star v := by
    let L := halfList V W
    let β : Fin L.length → ℝ := fun i => direction (L.get i)
    have hβ : StrictMono β := fun i j h => List.pairwise_iff_get.1 pairwise_direction i j h
    have hβ' : ∀ i j, β i < β j + 2 * π := fun i j => by
      linarith [(direction_mem (L.get i)).2, (direction_mem (L.get j)).1, Real.pi_pos]
    obtain ⟨g, hgc, hgi, hgo, hg0, hgb, hgray⟩ := exists_pictureMap β hβ hβ'
    choose R hR hRg using hgray
    have hr := stripHalf_mem
    let h : ℂ → ℂ := fun z => Complex.exp (stripCentre + (stripHalf : ℂ) * g z)
    have hlen : ((loopData V W X φ).ends v).length = L.length := by simp [ends_node, L]
    have hsmall : ∀ z ∈ unitSquare, ‖(stripHalf : ℂ) * g z‖ < stripHalf := fun z hz => by
      obtain ⟨h1, h2⟩ := Complex.mem_reProdIm.1 hz
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
      exact mul_lt_of_lt_one_right hr.1 (mem_ball_zero_iff.1 (hgb z h1 h2))
    have hinj : ∀ w w' : ℂ, ‖w‖ < stripHalf → ‖w'‖ < stripHalf →
        Complex.exp (stripCentre + w) = Complex.exp (stripCentre + w') → w = w' :=
      fun w w' hw hw' e => add_left_cancel (eq_of_exp_eq e (by
        rw [Complex.add_im, Complex.add_im, add_sub_add_left_eq_sub]
        exact (abs_sub _ _).trans_lt (by
          linarith [Complex.abs_im_le_norm w, Complex.abs_im_le_norm w', Real.pi_gt_three, hr.2])))
    let κ : Fin L.length → ℝ := fun i => stripHalf * R i / length (L.get i)
    have hpos : ∀ i, 0 < length (L.get i) := fun i => hr.1.trans_le (stripHalf_le_length _)
    have hκ : ∀ i, κ i ∈ Ioo (0 : ℝ) 1 := fun i => ⟨div_pos (mul_pos hr.1 (hR i).1) (hpos i),
      (div_lt_one (hpos i)).2 ((mul_lt_of_lt_one_right hr.1 (hR i).2).trans_le
        (stripHalf_le_length _))⟩
    have hray : ∀ (i : Fin L.length) (q : ℝ), 0 ≤ q →
        h ((1 - q : ℝ) * SlicedNet.eventPoint 0 0 0 L.length +
            (q : ℝ) * SlicedNet.bottomPoint L.length i) =
          path (L.get i).1 (cond (L.get i).2 (q * κ i) (1 - q * κ i)) := fun i q hq => by
      show Complex.exp (_ + _ * g _) = _
      rw [path_ray (List.get_mem _ _), hRg i q hq]
      congr 2
      have hc : ((q * κ i * length (L.get i) : ℝ) : ℂ) = ((q * R i * stripHalf : ℝ) : ℂ) :=
        congrArg _ (by
          simp only [κ]; rw [mul_assoc q, div_mul_cancel₀ _ (hpos i).ne']; ring)
      rw [hc]
      push_cast
      ring
    have hget : ∀ i : Fin ((loopData V W X φ).ends v).length,
        ((loopData V W X φ).ends v).get i =
          (arcColour X (L.get (Fin.cast hlen i)).1, (L.get (Fin.cast hlen i)).2) := fun i => by
      show ((loopData V W X φ).ends v)[i.1]'i.2 = _
      simp [GraphData.ends, halfEdges_node, L]
      exact ⟨rfl, rfl⟩
    have hseg : ∀ i : Fin ((loopData V W X φ).ends v).length,
        ∀ u, SlicedNet.Segment.path
          (SlicedNet.outgoing [] [] ((loopData V W X φ).ends v) i) u =
          ((1 - cond (L.get (Fin.cast hlen i)).2 u (1 - u) : ℝ) : ℂ) *
              SlicedNet.eventPoint 0 0 0 L.length +
            ((cond (L.get (Fin.cast hlen i)).2 u (1 - u) : ℝ) : ℂ) *
              SlicedNet.bottomPoint L.length i := fun i u => by
      simp only [SlicedNet.outgoing, SlicedNet.endSegment, hget i, List.length_nil, Nat.zero_add,
        Nat.add_zero, hlen]
      cases (L.get (Fin.cast hlen i)).2 <;> simp [SlicedNet.Segment.path]
      ring
    have hrun : ∀ i : Fin ((loopData V W X φ).ends v).length,
        (loopData V W X φ).RunsAlong h (SlicedNet.outgoing [] [] ((loopData V W X φ).ends v) i)
          (arc X φ (L.get (Fin.cast hlen i)).1) fun u =>
            cond (L.get (Fin.cast hlen i)).2 (u * κ (Fin.cast hlen i))
              (1 - (1 - u) * κ (Fin.cast hlen i)) := fun i => by
      obtain ⟨c0, c1⟩ := hκ (Fin.cast hlen i)
      refine ⟨?_, fun x _ y _ hxy => ?_, ?_, fun u hu => ?_, fun u hu => ?_⟩
      · simp only [SlicedNet.outgoing, SlicedNet.endSegment, hget i, colour_arc]
        cases (L.get (Fin.cast hlen i)).2 <;> rfl
      · cases (L.get (Fin.cast hlen i)).2 <;> simp only [cond_true, cond_false] <;> nlinarith
      · cases (L.get (Fin.cast hlen i)).2 <;> simp only [cond_true, cond_false] <;> fun_prop
      · cases (L.get (Fin.cast hlen i)).2 <;> simp only [cond_true, cond_false] <;>
          constructor <;> nlinarith [hu.1, hu.2]
      · rw [hseg, edge_arc]
        rcases hb : (L.get (Fin.cast hlen i)).2
        · have := hray (Fin.cast hlen i) (1 - u) (by linarith [hu.2])
          simp only [hb, cond_false, sub_sub_cancel] at this ⊢
          exact this.symm
        · have := hray (Fin.cast hlen i) u hu.1
          simp only [hb, cond_true] at this ⊢
          exact this.symm
    refine ⟨h, ⟨isEmbedding_domRestrict (by fun_prop) fun z hz z' hz' e => hgi (mul_left_cancel₀
      (Complex.ofReal_ne_zero.2 hr.1.ne') (hinj _ _ (hsmall z hz) (hsmall z' hz') e)),
      fun z hz => ?_, fun z hz => ?_⟩, ⟨SlicedNet.eventPoint 0 0 0 L.length, ?_, ?_⟩, ?_⟩
    · have hn : ‖h z‖ ∈ Ioo (1 : ℝ) 2 := norm_exp_mem (by
        have := abs_le.1 (Complex.abs_re_le_norm ((stripHalf : ℂ) * g z))
        have := hsmall z hz
        constructor <;> simp only [Complex.add_re, stripCentre] <;> linarith)
      refine ⟨hn, fun ⟨p, hp⟩ => ?_⟩
      obtain ⟨y, rfl⟩ := (annulusEnd V W).symm.surjective p
      rw [annulusValue_point] at hp
      have hh := congrArg norm hp
      rcases y with y | y <;>
        simp only [Sum.elim_inl, Sum.elim_inr, norm_annulusPoint _ (show (1 : ℝ) ≤ 2 by norm_num),
          norm_annulusPoint _ (show (0 : ℝ) ≤ 2 by norm_num)] at hh <;>
        linarith [hn.1, hn.2]
    · refine SurfaceOrientation.IsPositiveAt.comp
        (h := fun w => Complex.exp (stripCentre + (stripHalf : ℂ) * w)) (f := g)
        (SurfaceOrientation.isPositiveAt_plane (by fun_prop)
          (isPlaneOrientationPreservingAt_of_hasDerivAt
            ((((hasDerivAt_id (g z)).const_mul (stripHalf : ℂ)).const_add stripCentre).cexp)
            (by simp [Complex.exp_ne_zero, hr.1.ne'])
            (Filter.Eventually.of_forall fun w => by fun_prop)))
        (hgo z) hgc.continuousAt (Metric.ball_mem_nhds _ one_pos) (by fun_prop) fun w hw
            w' hw' e => ?_
      refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.1.ne') (add_left_cancel
        (eq_of_exp_eq e ?_))
      rw [Metric.mem_ball, Complex.dist_eq] at hw hw'
      have : ‖w - w'‖ < 2 := by
        calc ‖w - w'‖ = ‖(w - g z) - (w' - g z)‖ := by ring_nf
          _ ≤ ‖w - g z‖ + ‖w' - g z‖ := norm_sub_le _ _
          _ < 2 := by linarith
      have h2 := abs_le.1 (Complex.abs_im_le_norm (w - w'))
      rw [Complex.sub_im] at h2
      simp only [Complex.add_im, Complex.im_ofReal_mul, abs_lt]
      constructor <;> nlinarith [Real.pi_gt_three, hr.1, hr.2]
    · rw [eventPoint_single]
      constructor <;> norm_num
    · rw [vertex_node, show h _ = _ from congrArg Complex.exp (by rw [hg0, mul_zero, add_zero])]
    refine ⟨fun σ hσ => ?_, fun e t ht hm => ?_, fun x hx => ?_,
      fun v' _ => ⟨_, List.mem_singleton_self _, ?_⟩⟩
    · simp only [SlicedNet.segments, SlicedNet.passing, List.map_nil, List.mapIdx_nil,
        List.nil_append] at hσ
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hσ
      exact ⟨_, _, hrun i⟩
    · obtain ⟨e, rfl⟩ := (arc X φ).surjective e
      obtain ⟨z, hz, hze⟩ := hm
      rw [edge_arc] at hze ⊢
      obtain ⟨a, ha, rfl, s, hs, rfl, hw⟩ := exists_ray_of_path_eq ht (hsmall z hz) hze.symm
      obtain ⟨⟨j, hj⟩, rfl⟩ := List.get_of_mem ha
      obtain ⟨c0, c1⟩ := hκ ⟨j, hj⟩
      have hq0 : 0 ≤ s / κ ⟨j, hj⟩ := div_nonneg hs.1 c0.le
      have hz' : z = ((1 - s / κ ⟨j, hj⟩ : ℝ) : ℂ) * SlicedNet.eventPoint 0 0 0 L.length +
          ((s / κ ⟨j, hj⟩ : ℝ) : ℂ) * SlicedNet.bottomPoint L.length j := by
        refine hgi (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.1.ne') ?_)
        rw [hw, hRg ⟨j, hj⟩ _ hq0]
        have hz0 := (hpos ⟨j, hj⟩).ne'
        have hR0 := (hR ⟨j, hj⟩).1.ne'
        simp only [κ, β, L] at hz0 ⊢
        rw [show s / (stripHalf * R ⟨j, hj⟩ / length ((halfList V W).get ⟨j, hj⟩)) * R ⟨j, hj⟩ =
          s * length ((halfList V W).get ⟨j, hj⟩) / stripHalf from by field_simp]
        push_cast
        field_simp [hr.1.ne']
      have hq1 : s / κ ⟨j, hj⟩ ≤ 1 := by
        have him := (Complex.mem_reProdIm.1 hz).2.1
        rw [hz', eventPoint_single] at him
        generalize s / κ ⟨j, hj⟩ = q at him ⊢
        simp [SlicedNet.bottomPoint] at him
        linarith
      refine ⟨SlicedNet.outgoing [] [] ((loopData V W X φ).ends v) (Fin.cast hlen.symm ⟨j, hj⟩),
        ?_, cond (L.get ⟨j, hj⟩).2 (s / κ ⟨j, hj⟩) (1 - s / κ ⟨j, hj⟩), ?_, ?_⟩
      · simp only [SlicedNet.segments, SlicedNet.passing, List.map_nil, List.mapIdx_nil,
          List.nil_append]
        exact (List.mem_ofFn' _ _).2 ⟨_, rfl⟩
      · cases (L.get ⟨j, hj⟩).2 <;> simp only [cond_true, cond_false] <;> constructor <;> linarith
      · rw [← hze, hseg, hz']
        have hc : ∀ (b : Bool) (q : ℝ), cond b (cond b q (1 - q)) (1 - cond b q (1 - q)) = q :=
          fun b q => by cases b <;> simp
        simp only [Fin.cast_cast, Fin.cast_eq_self, hc]
        rfl
    · simp only [SlicedNet.vertices, List.map_nil, List.nil_append, List.mem_singleton] at hx
      subst hx
      refine ⟨v, ?_, rfl, by simp, fun i =>
        ⟨(arc X φ (L.get (Fin.cast hlen i)).1, (L.get (Fin.cast hlen i)).2), _, ?_, hrun i, ?_⟩⟩
      · rw [vertex_node]
        show _ = Complex.exp (_ + _ * g (SlicedNet.eventPoint 0 0 0 _))
        rw [hlen, hg0, mul_zero, add_zero]
      · rw [halfEdges_node, List.getElem?_map]
        simp [L, i.2.trans_eq hlen]
      · cases (L.get (Fin.cast hlen i)).2 <;> simp
    · rw [vertex_node]
      show _ = Complex.exp (_ + _ * g (SlicedNet.eventPoint 0 0 0 _))
      rw [hlen, hg0, mul_zero, add_zero]

end Canon.StringNet.LoopNet
