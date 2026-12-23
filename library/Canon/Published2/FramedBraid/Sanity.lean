/-
Tests for framed braids.
-/
import Canon.Published2.FramedBraid
import Canon.Lemmas.RibbonGraph.StructureDiagrams
import Canon.Lemmas.RibbonGraph.Diagrams

/-!
# Tests for framed braids

* Points that move in the square without collisions sweep out a framed braid.
* Two strands that turn half way round each other are a framed braid.
* Each strand of a framed braid crosses each horizontal plane once; the strands join the points on
  the bottom with those on the top one to one.
* Cups, caps and coupons are not framed braids.
* The figure of a ribbon diagram decides whether it is a framed braid.
-/

namespace Published2.FramedBraid.Sanity

open CategoryTheory MonoidalCategory RibbonGraphB Set
open scoped ContDiff

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B}

/-- An example. Finitely many framed points that move in the square without collisions sweep out a
framed braid. -/
theorem isBraid_movingPoints {n : ℕ} (W : MovingPoints (Fin n) C) : IsBraid W.diagram where
  coupons_eq_zero := rfl
  annular_eq_false _ := rfl
  deriv_ne_zero (r : Fin n) s _ := by
    have h : deriv (W.diagram.strand r) s = W.velocity r s := W.deriv_curve r s
    rw [h]
    exact one_ne_zero

/-- The height along a ribbon is differentiable, and its derivative is the vertical part of the
velocity. -/
private theorem hasDerivAt_height (D : Diagram A B) (r : Fin D.graph.ribbons) (s : ℝ) :
    HasDerivAt (fun s ↦ (D.strand r s).2.2) (deriv (D.strand r) s).2.2 s :=
  (((D.strand_contDiff r).differentiable (by simp)).differentiableAt.hasDerivAt).snd.snd

/-- Different points of a strand have different heights. -/
private theorem height_injOn (h : IsBraid D) (r : Fin D.graph.ribbons) :
    InjOn (fun s ↦ (D.strand r s).2.2) (Icc 0 1) := by
  have key : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a < b →
      (D.strand r a).2.2 ≠ (D.strand r b).2.2 := by
    intro a ha b hb hab e
    obtain ⟨c, hc, h0⟩ := exists_hasDerivAt_eq_zero hab
      (fun s _ ↦ (hasDerivAt_height D r s).continuousAt.continuousWithinAt) e
      fun s _ ↦ hasDerivAt_height D r s
    exact h.deriv_ne_zero r c ⟨ha.1.trans hc.1.le, hc.2.le.trans hb.2⟩ h0
  intro a ha b hb e
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd e (key a ha b hb hab)
  · exact hab
  · exact absurd e.symm (key b hb a ha hab)

/-- Both ends of a strand are free. -/
private theorem isFree (h : IsBraid D) (b : Fin D.graph.ribbons × Bool) : D.graph.IsFree b :=
  ⟨h.annular_eq_false _, fun c ↦ (Fin.cast h.coupons_eq_zero c).elim0⟩

/-- Every strand has an end on each of the two faces. -/
private theorem exists_end (h : IsBraid D) (r : Fin D.graph.ribbons) (top : Bool) :
    ∃ e : Bool, (D.strand r (level e)).2.2 = level top := by
  have hl : ∀ e, ∃ t, (D.strand r (level e)).2.2 = level t := fun e ↦ by
    obtain ⟨t, a, -, -, -, h1, -⟩ := D.free_end (r, e) (isFree h _)
    exact ⟨t, by rw [h1]⟩
  obtain ⟨t, ht⟩ := hl false
  obtain ⟨t', ht'⟩ := hl true
  have hne : t ≠ t' := by
    rintro rfl
    have := height_injOn h r (level_mem_Icc false) (level_mem_Icc true) (ht.trans ht'.symm)
    exact absurd (level_injective this) (by simp)
  cases top <;> cases t <;> cases t' <;>
    first | exact absurd rfl hne | exact ⟨_, ht⟩ | exact ⟨_, ht'⟩

/-- Value. Each strand of a framed braid has exactly one point in each horizontal plane between the
bottom and the top of the cube. -/
theorem existsUnique_height (h : IsBraid D) (r : Fin D.graph.ribbons) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : ∃! s, s ∈ Icc (0 : ℝ) 1 ∧ (D.strand r s).2.2 = t := by
  obtain ⟨e, he⟩ := exists_end h r false
  obtain ⟨e', he'⟩ := exists_end h r true
  have hc : ContinuousOn (fun s ↦ (D.strand r s).2.2) (uIcc (level e) (level e')) := fun s _ ↦
    (hasDerivAt_height D r s).continuousAt.continuousWithinAt
  have ht' : t ∈ uIcc (D.strand r (level e)).2.2 (D.strand r (level e')).2.2 := by
    rw [he, he', level_false, level_true, uIcc_of_le zero_le_one]
    exact ht
  obtain ⟨s, hs, hst⟩ := intermediate_value_uIcc hc ht'
  have hs' : s ∈ Icc (0 : ℝ) 1 :=
    (convex_Icc 0 1).ordConnected.uIcc_subset (level_mem_Icc e) (level_mem_Icc e') hs
  exact ⟨s, ⟨hs', hst⟩, fun s' h' ↦ height_injOn h r h'.1 hs' (h'.2.trans hst.symm)⟩

/-- The points on one of the two faces are the ends of the strands there, one of each strand. -/
private theorem exists_equiv (h : IsBraid D) (top : Bool) :
    ∃ e : (if top then B else A).pts ≃ Fin D.graph.ribbons, ∀ a, ∃ b : Bool,
      D.strand (e a) (level b) = (a.1.1.1, a.1.1.2, level top) := by
  choose b hb using fun a : (if top then B else A).pts ↦ D.boundary_covered top a.1 a.2
  have hinj : Function.Injective fun a ↦ (b a).1 := by
    intro a a' (e : (b a).1 = (b a').1)
    have h1 := (hb a).2
    have h2 := (hb a').2
    rw [← e] at h2
    have h3 := height_injOn h (b a).1 (level_mem_Icc _) (level_mem_Icc _)
      (show (D.strand (b a).1 (level (b a).2)).2.2 = (D.strand (b a).1 (level (b a').2)).2.2 by
        rw [h1, h2])
    rw [← h3, h1] at h2
    have h4 : a.1.1 = a'.1.1 := Prod.ext (congrArg (fun p : ℝ × ℝ × ℝ ↦ p.1) h2)
      (congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.1) h2)
    exact Subtype.ext ((if top then B else A).position_injective _ a.2 _ a'.2 h4)
  have hsurj : Function.Surjective fun a ↦ (b a).1 := by
    intro r
    obtain ⟨e, he⟩ := exists_end h r top
    obtain ⟨t, a, ha, -, -, h1, -⟩ := D.free_end (r, e) (isFree h _)
    have ht : t = top := level_injective (by rw [← he, h1])
    subst ht
    refine ⟨⟨a, ha⟩, ?_⟩
    exact (D.strand_injective _ _ _ _ (level_mem_Icc _) (level_mem_Icc _)
      ((hb ⟨a, ha⟩).2.trans h1.symm)).1
  exact ⟨Equiv.ofBijective _ ⟨hinj, hsurj⟩, fun a ↦ ⟨(b a).2, (hb a).2⟩⟩

/-- Value. A framed braid has as many strands as there are points on its bottom, and as many as
there are points on its top. -/
theorem ncard_eq (h : IsBraid D) :
    A.pts.ncard = D.graph.ribbons ∧ B.pts.ncard = D.graph.ribbons := by
  have key : ∀ top : Bool, (if top then B else A).pts.ncard = D.graph.ribbons := by
    intro top
    obtain ⟨e, -⟩ := exists_equiv h top
    rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_fin]
  exact ⟨key false, key true⟩

/-- Value. A framed braid has a permutation: its strands join each point `a` on the bottom with a
point `σ a` on the top, for a bijection `σ`, and each of them joins one pair of points. -/
theorem exists_permutation (h : IsBraid D) :
    ∃ (σ : A.pts ≃ B.pts) (e : A.pts ≃ Fin D.graph.ribbons), ∀ a, ∃ b : Bool,
      D.strand (e a) (level b) = (a.1.1.1, a.1.1.2, 0) ∧
        D.strand (e a) (level !b) = ((σ a).1.1.1, (σ a).1.1.2, 1) := by
  obtain ⟨e, he⟩ := exists_equiv h false
  obtain ⟨e', he'⟩ := exists_equiv h true
  refine ⟨e.trans e'.symm, e, fun a ↦ ?_⟩
  obtain ⟨b, hb⟩ := he a
  obtain ⟨b', hb'⟩ := he' (e'.symm (e a))
  rw [Equiv.apply_symm_apply] at hb'
  have hne : b ≠ b' := by
    rintro rfl
    have h1 : level false = level true :=
      congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) (hb.symm.trans hb')
    exact absurd (level_injective h1) (by simp)
  obtain rfl : b' = !b := by cases b <;> cases b' <;> simp_all
  rw [level_false] at hb
  rw [level_true] at hb'
  exact ⟨b, hb, hb'⟩

/-- Two points at the distance `1/2` that turn half way round the centre of the square. -/
private noncomputable def halfTurn (X : C) : MovingPoints (Fin 2) C where
  pos i t := (1 / 2 - (![1, -1] i) * Real.cos (Real.pi * Real.smoothTransition (3 * t - 1)) / 4,
    1 / 2 - (![1, -1] i) * Real.sin (Real.pi * Real.smoothTransition (3 * t - 1)) / 4)
  frame _ _ := (0, 1)
  colour _ := X
  dir _ := true
  pos_contDiff i := by
    have h : ContDiff ℝ ∞ fun t : ℝ ↦ Real.pi * Real.smoothTransition (3 * t - 1) :=
      contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))
    exact (contDiff_const.sub ((contDiff_const.mul h.cos).div_const 4)).prodMk
      (contDiff_const.sub ((contDiff_const.mul h.sin).div_const 4))
  frame_contDiff _ := contDiff_const
  pos_mem i t := by
    have h1 := Real.neg_one_le_cos (Real.pi * Real.smoothTransition (3 * t - 1))
    have h2 := Real.cos_le_one (Real.pi * Real.smoothTransition (3 * t - 1))
    have h3 := Real.neg_one_le_sin (Real.pi * Real.smoothTransition (3 * t - 1))
    have h4 := Real.sin_le_one (Real.pi * Real.smoothTransition (3 * t - 1))
    fin_cases i <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith
  frame_ne_zero _ _ := by simp
  pos_injective i j t h := by
    have h0 := Real.cos_sq_add_sin_sq (Real.pi * Real.smoothTransition (3 * t - 1))
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    by_contra hij
    have h3 : Real.cos (Real.pi * Real.smoothTransition (3 * t - 1)) = 0 ∧
        Real.sin (Real.pi * Real.smoothTransition (3 * t - 1)) = 0 := by
      fin_cases i <;> fin_cases j <;> simp at hij h1 h2 <;> constructor <;> linarith
    simp [h3.1, h3.2] at h0
  const_near := ⟨1 / 3, by norm_num, fun i t ↦ ⟨fun ht ↦ by
    simp [Real.smoothTransition.zero_of_nonpos (show 3 * t - 1 ≤ 0 by linarith),
      Real.smoothTransition.zero_of_nonpos (show (-1 : ℝ) ≤ 0 by norm_num)], fun ht ↦ by
    simp [Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * t - 1 by linarith),
      Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 3 - 1 by norm_num)]⟩⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
private theorem halfTurn_pos_zero (X : C) (i : Fin 2) :
    (halfTurn X).pos i 0 = (1 / 2 - (![1, -1] i) / 4, 1 / 2) := by
  simp [halfTurn, Real.smoothTransition.zero_of_nonpos (show (-1 : ℝ) ≤ 0 by norm_num)]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
private theorem halfTurn_pos_one (X : C) (i : Fin 2) :
    (halfTurn X).pos i 1 = (1 / 2 + (![1, -1] i) / 4, 1 / 2) := by
  simp [halfTurn, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 3 - 1 by norm_num), neg_div]

/-- An example. Two strands turn half way round each other: the first one runs from the left to the
right, the second one from the right to the left.  This is a framed braid whose permutation
exchanges the two points. -/
theorem exists_isBraid_halfTurn (X : C) : ∃ (A B : Boundary C) (D : Diagram A B), IsBraid D ∧
    A.pts = {((1 / 4, 1 / 2), (0, 1), X, true), ((3 / 4, 1 / 2), (0, 1), X, true)} ∧ B = A ∧
      ∃ r r' : Fin D.graph.ribbons, D.strand r 0 = (1 / 4, 1 / 2, 0) ∧
        D.strand r 1 = (3 / 4, 1 / 2, 1) ∧ D.strand r' 0 = (3 / 4, 1 / 2, 0) ∧
          D.strand r' 1 = (1 / 4, 1 / 2, 1) := by
  have hA : ((halfTurn X).boundary 0).pts =
      {((1 / 4, 1 / 2), (0, 1), X, true), ((3 / 4, 1 / 2), (0, 1), X, true)} := by
    ext z
    simp only [MovingPoints.boundary, mem_range, Fin.exists_fin_two, halfTurn_pos_zero]
    norm_num [halfTurn, eq_comm]
  have hB : ((halfTurn X).boundary 1).pts =
      {((1 / 4, 1 / 2), (0, 1), X, true), ((3 / 4, 1 / 2), (0, 1), X, true)} := by
    ext z
    simp only [MovingPoints.boundary, mem_range, Fin.exists_fin_two, halfTurn_pos_one]
    norm_num [halfTurn, eq_comm, or_comm]
  refine ⟨_, _, (halfTurn X).diagram, isBraid_movingPoints _, hA,
    Boundary.eq_of_pts_eq (hB.trans hA.symm), (0 : Fin 2), (1 : Fin 2), ?_, ?_, ?_, ?_⟩
  all_goals
    change (((halfTurn X).pos _ _).1, ((halfTurn X).pos _ _).2, _) = _
    simp only [halfTurn_pos_zero, halfTurn_pos_one]
    norm_num

/-- A failure. A ribbon diagram without points on the bottom and with some on the top, such as a
cup, is not a framed braid. -/
theorem not_isBraid_cup (D : Diagram (Boundary.empty : Boundary C) B) (hB : B.pts.Nonempty) :
    ¬ IsBraid D := by
  intro h
  have h1 := (ncard_eq h).1.trans (ncard_eq h).2.symm
  rw [show (Boundary.empty : Boundary C).pts = ∅ from rfl, ncard_empty] at h1
  exact (hB.ncard_pos B.finite).ne h1

/-- A failure. A single coupon without ribbons is not a framed braid. -/
theorem not_isBraid_floating (hA : A.pts = ∅) (hB : B.pts = ∅) (f : 𝟙_ C ⟶ 𝟙_ C) :
    ¬ IsBraid (Diagram.floating hA hB f : Diagram A B) :=
  fun h ↦ one_ne_zero h.coupons_eq_zero

/-- Value. Whether a ribbon diagram is a framed braid depends only on its figure: there are no
coupons in it, and no tangent vector is horizontal. Annuli are then excluded, since a closed curve
has a highest point. -/
theorem isBraid_iff_figure :
    IsBraid D ↔ D.figure.2 = ∅ ∧ ∀ z ∈ D.figure.1, z.2.1.2.2 ≠ 0 := by
  constructor
  · intro h
    refine ⟨range_eq_empty_iff.2 ⟨fun c ↦ (Fin.cast h.coupons_eq_zero c).elim0⟩, ?_⟩
    rintro z ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    have : outward (D.graph.dir r) ≠ 0 := by cases D.graph.dir r <;> simp [outward]
    exact mul_ne_zero (mul_ne_zero ha.ne' this) (h.deriv_ne_zero r s hs)
  · rintro ⟨h1, h2⟩
    have hd : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (D.strand r) s).2.2 ≠ 0 := fun r s hs h0 ↦
      h2 _ ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩
        (show 1 * outward (D.graph.dir r) * (deriv (D.strand r) s).2.2 = 0 by rw [h0, mul_zero])
    refine ⟨?_, fun r ↦ ?_, hd⟩
    · have := range_eq_empty_iff.1 h1
      by_contra h0
      exact this.elim ⟨0, Nat.pos_of_ne_zero h0⟩
    · by_contra hr
      have hp := (D.annular_periodic r (by simpa using hr)).1 0
      obtain ⟨c, hc, h0⟩ := exists_hasDerivAt_eq_zero (f := fun s ↦ (D.strand r s).2.2)
        zero_lt_one (fun s _ ↦ (hasDerivAt_height D r s).continuousAt.continuousWithinAt)
        (by simpa using congrArg (·.2.2) hp.symm) fun s _ ↦ hasDerivAt_height D r s
      exact hd r c ⟨hc.1.le, hc.2.le⟩ h0

end Published2.FramedBraid.Sanity
