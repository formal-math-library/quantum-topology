import Canon.Published.LongKnot.SingularDiagram
import Canon.Lemmas.Links.LongKnot.KinkCurve
import Canon.GaussDiagram.Formula.LongGaussDiagram.Sanity
import Canon.Published.GaussDiagram.GaussWord.Sanity
import Canon.Lemmas.Checks.GaussDiagram.SingularLongKnots
import Mathlib

/-!
# Tests for diagrams of long knots with double points

* Every diagram is the picture of a long knot with double points, and such a knot has a diagram,
  only one, exactly when its projection is immersed and crosses itself only in transversal double
  points.
* A diagram has finitely many self-intersections.
* The straight line is a diagram in one way, and the curve with one kink in three.
* Every diagram has a Gauss word, unique up to the names of the arrows and chords; for a long knot
  without double points it is the word of its Gauss diagram.
* Lifting the first passage through a double point gives a crossing with the sign of the double
  point. -/

namespace Published.LongKnot.SingularDiagram.Sanity

open Set Published.Diagram
open _root_.Diagram (vertProj vertProjL)
open scoped ContDiff Manifold

variable {D D' : SingularDiagram}

/-! ### Diagrams and knots in space -/

/-- The curve of a diagram lifted to a given height function. -/
noncomputable def lift (D : SingularDiagram) (h : ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[D t 0, D t 1, h t]

/-- The projection of a lift is the diagram. -/
theorem vertProj_lift (D : SingularDiagram) (h : ℝ → ℝ) (t : ℝ) :
    vertProj (lift D h t) = D t := by
  ext i
  fin_cases i <;> rfl

/-- The lift to a smooth height is smooth. -/
theorem contDiff_lift (D : SingularDiagram) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (lift D h) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_euclidean.1 D.contDiff' 0
  · exact contDiff_euclidean.1 D.contDiff' 1
  · exact hh

/-- The projection of the velocity of a lift is the velocity of the diagram. -/
theorem vertProj_deriv_lift (D : SingularDiagram) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (t : ℝ) :
    vertProj (deriv (lift D h) t) = deriv D t := by
  have h1 : HasDerivAt (fun t => vertProjL (lift D h t)) (vertProjL (deriv (lift D h) t)) t :=
    vertProjL.hasFDerivAt.comp_hasDerivAt t
      ((contDiff_lift D hh).differentiable (by simp) t).hasDerivAt
  have h2 : (fun t => vertProjL (lift D h t)) = D := funext fun t => vertProj_lift D h t
  rw [h2] at h1
  exact h1.deriv.symm

/-- There is a smooth function with compact support that takes given values at finitely many points.
-/
theorem exists_height {P : Set ℝ} (hP : P.Finite) (v : ℝ → ℝ) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∃ R : ℝ, ∀ t, R ≤ |t| → h t = 0) ∧ ∀ s ∈ P, h s = v s := by
  obtain ⟨R, hR⟩ := hP.isBounded.subset_closedBall 0
  let b : ContDiffBump (0 : ℝ) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  refine ⟨fun t => b t * (Lagrange.interpolate hP.toFinset id v).eval t,
    b.contDiff.mul (by simpa only [Polynomial.coe_aeval_eq_eval] using
      (Lagrange.interpolate hP.toFinset id v).contDiff_aeval (𝕜 := ℝ) ∞),
    ⟨|R| + 2, fun t ht => ?_⟩, fun s hs => ?_⟩
  · change b t * _ = 0
    rw [b.zero_of_le_dist (by simpa [Real.dist_eq] using ht), zero_mul]
  · change b s * _ = v s
    rw [b.one_of_mem_closedBall, one_mul]
    · exact Lagrange.eval_interpolate_at_node v (fun _ _ _ _ h => h) (hP.mem_toFinset.2 hs)
    · refine Metric.closedBall_subset_closedBall ?_ (hR hs)
      exact (le_abs_self R).trans (by simp [b])

/-- The velocities of a lift at two parameters over a self-intersection are linearly independent. -/
theorem linearIndependent_lift (D : SingularDiagram) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {s t : ℝ}
    (hst : s ≠ t) (e : D s = D t) :
    LinearIndependent ℝ ![deriv (lift D h) s, deriv (lift D h) t] := by
  refine LinearIndependent.of_comp
    (vertProjL : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ?_
  convert D.transversal' s t hst e using 1
  funext i
  fin_cases i
  · exact vertProj_deriv_lift D hh s
  · exact vertProj_deriv_lift D hh t

/-- A diagram has finitely many self-intersections. -/
theorem finite_selfIntersections (D : SingularDiagram) :
    {z : ℝ × ℝ | z.1 ≠ z.2 ∧ D z.1 = D z.2}.Finite := by
  have hc := contDiff_lift D (h := 0) contDiff_const
  have key (s t : ℝ) : lift D 0 s = lift D 0 t ↔ D s = D t := by
    refine ⟨fun h => by rw [← vertProj_lift D 0 s, h, vertProj_lift], fun h => ?_⟩
    rw [lift, lift, h]
    rfl
  have h := Checks.SingularLongKnots.finite_pairs hc (fun t h0 => D.deriv_ne_zero' t ?_)
    (fun s t hst h => ?_) ?_
  · simpa only [key] using h
  · rw [← vertProj_deriv_lift D (h := 0) contDiff_const t, h0]
    exact map_zero vertProjL
  · exact linearIndependent_lift D contDiff_const hst ((key s t).1 h)
  · obtain ⟨R, hR⟩ := D.eq_line'
    refine ⟨R, fun t ht => ?_⟩
    rw [lift, hR t ht]
    rfl

/-- Every diagram is the picture of a long knot with double points. -/
theorem exists_isProjectionOf (D : SingularDiagram) :
    ∃ (k : ℕ) (K : Knot.SingularLongKnot k), D.IsProjectionOf K := by
  classical
  obtain ⟨h, hh, ⟨R', hR'⟩, hv⟩ := exists_height ((finite_selfIntersections D).image Prod.fst)
    fun s => if ∃ t, D.IsOver s t then 1 else 0
  have hne {s t : ℝ} (hst : D.IsOver s t) : s ≠ t := by
    rintro rfl
    exact D.isOver_asymm' s s hst hst
  have hval {s t : ℝ} (hst : s ≠ t) (e : D s = D t) : h s = if ∃ t, D.IsOver s t then 1 else 0 :=
    hv s ⟨(s, t), ⟨hst, e⟩, rfl⟩
  -- the only branch through the point of a crossing parameter
  have huniq {s t u : ℝ} (hst : s ≠ t) (e : D s = D t) (hu : D.IsOver s u) : u = t := by
    rcases D.no_triple' u s t (D.eq_of_isOver' s u hu).symm e with h1 | h1 | h1
    · exact absurd h1.symm (hne hu)
    · exact absurd h1 hst
    · exact h1
  have hover {s t : ℝ} (hst : s ≠ t) (e : D s = D t) : D.IsOver s t ↔ h t < h s := by
    rw [hval hst e, hval hst.symm e.symm]
    constructor
    · intro h1
      have h2 : ¬ ∃ u, D.IsOver t u := by
        rintro ⟨u, hu⟩
        rw [huniq hst.symm e.symm hu] at hu
        exact D.isOver_asymm' s t h1 hu
      rw [if_neg h2, if_pos ⟨t, h1⟩]
      exact one_pos
    · intro h1
      by_contra h2
      have h3 : ¬ ∃ u, D.IsOver s u := by
        rintro ⟨u, hu⟩
        rw [huniq hst e hu] at hu
        exact h2 hu
      rw [if_neg h3] at h1
      split_ifs at h1 <;> linarith
  have hlift {s t : ℝ} (e : lift D h s = lift D h t) : D s = D t := by
    rw [← vertProj_lift D h s, e, vertProj_lift]
  have hex := (Checks.SingularLongKnots.exists_toFun_eq_iff (lift D h)).2
    ⟨contDiff_lift D hh, fun t h0 => D.deriv_ne_zero' t ?_, ?_, fun s t hst e => ?_⟩
  · obtain ⟨k, K, hK⟩ := hex
    refine ⟨k, K, fun t => by rw [hK, vertProj_lift], fun s t => ?_⟩
    rw [hK, IsCrossing, vertProj_lift, vertProj_lift]
    constructor
    · intro h1
      have e := D.eq_of_isOver' s t h1
      exact ⟨e, (hover (hne h1) e).1 h1⟩
    · rintro ⟨e, h1⟩
      refine (hover ?_ e).2 h1
      rintro rfl
      exact lt_irrefl _ h1
  · rw [← vertProj_deriv_lift D hh t, h0]
    exact map_zero vertProjL
  · obtain ⟨R, hR⟩ := D.eq_line'
    refine ⟨max R R', fun t ht => ?_⟩
    rw [lift, hR t ((le_max_left _ _).trans ht), hR' t ((le_max_right _ _).trans ht)]
    rfl
  · refine (Manifold.isDoublePoint_real_iff _ _).2
      ⟨s, t, hst, ?_, linearIndependent_lift D hh hst (hlift e)⟩
    ext u
    simp only [mem_preimage, mem_singleton_iff, mem_insert_iff]
    constructor
    · intro hu
      rcases D.no_triple' u s t (hlift hu) (hlift e) with h1 | h1 | h1
      · exact Or.inl h1
      · exact absurd h1 hst
      · exact Or.inr h1
    · rintro (rfl | rfl)
      · rfl
      · exact e.symm

/-- A long knot with double points has at most one diagram. -/
theorem eq_of_isProjectionOf {k : ℕ} {K : Knot.SingularLongKnot k} (h : D.IsProjectionOf K)
    (h' : D'.IsProjectionOf K) : D = D' :=
  ext (fun t => (h.1 t).trans (h'.1 t).symm) fun s t => (h.2 s t).trans (h'.2 s t).symm

/-- A long knot with double points has a diagram exactly when its projection is immersed and crosses
itself only in transversal double points. -/
theorem exists_isProjectionOf_iff {k : ℕ} (K : Knot.SingularLongKnot k) :
    (∃ D : SingularDiagram, D.IsProjectionOf K) ↔
      (∀ t, vertProj (deriv K.toFun t) ≠ 0) ∧
        (∀ s t, s ≠ t → vertProj (K.toFun s) = vertProj (K.toFun t) →
          LinearIndependent ℝ ![vertProj (deriv K.toFun s), vertProj (deriv K.toFun t)]) ∧
        ∀ s t u, vertProj (K.toFun s) = vertProj (K.toFun t) →
          vertProj (K.toFun t) = vertProj (K.toFun u) → s = t ∨ t = u ∨ s = u := by
  have hd (t : ℝ) : deriv (fun t => vertProj (K.toFun t)) t = vertProj (deriv K.toFun t) :=
    (vertProjL.hasFDerivAt.comp_hasDerivAt t
      (K.contDiff'.differentiable (by simp) t).hasDerivAt).deriv
  constructor
  · rintro ⟨D, hD, -⟩
    obtain hD' : D.toFun = fun t => vertProj (K.toFun t) := funext hD
    refine ⟨fun t => ?_, fun s t hst e => ?_, fun s t u => ?_⟩
    · rw [← hd, ← hD']
      exact D.deriv_ne_zero' t
    · rw [← hd, ← hd, ← hD']
      exact D.transversal' s t hst (by rw [hD']; exact e)
    · have := D.no_triple' s t u
      rw [hD'] at this
      exact this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨{ toFun := fun t => vertProj (K.toFun t)
              IsOver := IsCrossing K.toFun
              contDiff' := vertProjL.contDiff.comp K.contDiff'
              deriv_ne_zero' := fun t => by rw [hd]; exact h1 t
              transversal' := fun s t hst e => by rw [hd, hd]; exact h2 s t hst e
              no_triple' := h3
              eq_line' := ?_
              eq_of_isOver' := fun s t h => h.1
              isOver_asymm' := fun s t h h' => lt_asymm h.2 h'.2 },
      fun t => rfl, fun s t => Iff.rfl⟩
    obtain ⟨R, hR⟩ := K.eq_line'
    refine ⟨R, fun t ht => ?_⟩
    rw [hR t ht]
    ext i
    fin_cases i <;> rfl

/-- The self-intersections of a diagram are the crossings, where one branch passes over the other,
and the double points of the knot. -/
theorem eq_iff_of_isProjectionOf {k : ℕ} {K : Knot.SingularLongKnot k} (h : D.IsProjectionOf K)
    (s t : ℝ) : D s = D t ↔ D.IsOver s t ∨ D.IsOver t s ∨ K.toFun s = K.toFun t := by
  rw [h.1, h.1, h.2, h.2, IsCrossing, IsCrossing]
  constructor
  · intro e
    rcases lt_trichotomy (K.toFun s 2) (K.toFun t 2) with h1 | h1 | h1
    · exact Or.inr (Or.inl ⟨e.symm, h1⟩)
    · exact Or.inr (Or.inr (Diagram.eq_of_vertProj_eq_of_apply_two_eq e h1))
    · exact Or.inl ⟨e, h1⟩
  · rintro (h1 | h1 | h1)
    · exact h1.1
    · exact h1.1.symm
    · rw [h1]

/-! ### Examples -/

/-- The straight line is a diagram, without crossings and without double points, and it has only one
choice of crossings. -/
theorem existsUnique_line : ∃! D : SingularDiagram, ∀ t, D t = !₂[t, 0] := by
  have hline (t : ℝ) : Knot.LongKnot.Sanity.straight.proj t = !₂[t, 0] := by
    rw [Knot.LongKnot.proj, Knot.LongKnot.Sanity.straight_apply]
    ext i
    fin_cases i <;> rfl
  have hreg := Knot.LongKnot.Sanity.isRegular_straight
  refine ⟨{ toFun := Knot.LongKnot.Sanity.straight.proj
            IsOver := fun _ _ => False
            contDiff' := vertProjL.contDiff.comp Knot.LongKnot.Sanity.straight.contDiff'
            deriv_ne_zero' := hreg.1
            transversal' := hreg.2.1
            no_triple' := hreg.2.2
            eq_line' := ⟨0, fun t _ => hline t⟩
            eq_of_isOver' := fun _ _ h => h.elim
            isOver_asymm' := fun _ _ h => h.elim },
    hline, fun D hD => ext (fun t => (hD t).trans (hline t).symm) fun s t => ?_⟩
  refine iff_of_false (fun h => ?_) id
  have h1 := D.eq_of_isOver' s t h
  rw [hD, hD] at h1
  obtain rfl : s = t := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h1
  exact D.isOver_asymm' s s h h

/-- The line shifted off the axis is no diagram: far out a diagram is the axis itself. -/
theorem not_exists_shifted : ¬ ∃ D : SingularDiagram, ∀ t, D t = !₂[t, 1] := by
  rintro ⟨D, hD⟩
  obtain ⟨R, hR⟩ := D.eq_line'
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) ((hD |R|).symm.trans
    (hR |R| ((le_abs_self R).trans (abs_abs R).ge)))
  exact one_ne_zero h

/-- The curve with one kink with a choice of the upper branch at its self-intersection. -/
noncomputable def kink (o : ℝ → ℝ → Prop) (ho : ∀ s t, o s t → kinkCurve s = kinkCurve t)
    (ho' : ∀ s t, o s t → ¬ o t s) : SingularDiagram where
  toFun := kinkCurve
  IsOver := o
  contDiff' := contDiff_kinkCurve
  deriv_ne_zero' := deriv_kinkCurve_ne_zero
  transversal' := linearIndependent_kinkCurve
  no_triple' := no_triple_kinkCurve
  eq_line' := ⟨1, fun _ => kinkCurve_eq_line⟩
  eq_of_isOver' := ho
  isOver_asymm' := ho'

/-- The curve with one kink has three diagrams: either branch may pass over the other one, or the
knot has a double point there. -/
theorem exists_kinks : ∃ D : Fin 3 → SingularDiagram, (∀ i t, D i t = kinkCurve t) ∧
    (∀ s t, (D 0).IsOver s t ↔ s = -(1 / 2) ∧ t = 1 / 2) ∧
    (∀ s t, (D 1).IsOver s t ↔ s = 1 / 2 ∧ t = -(1 / 2)) ∧ (∀ s t, ¬ (D 2).IsOver s t) ∧
    ∀ D' : SingularDiagram, (∀ t, D' t = kinkCurve t) → ∃ i, D' = D i := by
  have hne : (1 / 2 : ℝ) ≠ -(1 / 2) := by norm_num
  let o : Fin 3 → ℝ → ℝ → Prop :=
    ![fun s t => s = -(1 / 2) ∧ t = 1 / 2, fun s t => s = 1 / 2 ∧ t = -(1 / 2), fun _ _ => False]
  have ho (i s t) (h : o i s t) : kinkCurve s = kinkCurve t := by
    fin_cases i
    · obtain ⟨rfl, rfl⟩ := h
      exact (kinkCurve_eq_iff hne.symm).2 (Or.inl ⟨rfl, rfl⟩)
    · obtain ⟨rfl, rfl⟩ := h
      exact (kinkCurve_eq_iff hne).2 (Or.inr ⟨rfl, rfl⟩)
    · exact h.elim
  have ho' (i s t) (h : o i s t) : ¬ o i t s := by
    intro h'
    fin_cases i
    · exact hne (h.2.symm.trans h'.1)
    · exact hne (h.1.symm.trans h'.2)
    · exact h.elim
  refine ⟨fun i => kink (o i) (ho i) (ho' i), fun _ _ => rfl, fun _ _ => Iff.rfl,
    fun _ _ => Iff.rfl, fun _ _ => id, fun D' hD' => ?_⟩
  have hover {s t : ℝ} (h : D'.IsOver s t) :
      (s = -(1 / 2) ∧ t = 1 / 2) ∨ (s = 1 / 2 ∧ t = -(1 / 2)) := by
    refine (kinkCurve_eq_iff ?_).1 ((hD' s).symm.trans ((D'.eq_of_isOver' s t h).trans (hD' t)))
    rintro rfl
    exact D'.isOver_asymm' s s h h
  by_cases h0 : D'.IsOver (-(1 / 2)) (1 / 2)
  · refine ⟨0, ext hD' fun s t => ⟨fun h => ?_, ?_⟩⟩
    · rcases hover h with h1 | ⟨rfl, rfl⟩
      · exact h1
      · exact absurd h0 (D'.isOver_asymm' _ _ h)
    · rintro ⟨rfl, rfl⟩
      exact h0
  by_cases h1 : D'.IsOver (1 / 2) (-(1 / 2))
  · refine ⟨1, ext hD' fun s t => ⟨fun h => ?_, ?_⟩⟩
    · rcases hover h with ⟨rfl, rfl⟩ | h2
      · exact absurd h h0
      · exact h2
    · rintro ⟨rfl, rfl⟩
      exact h1
  · refine ⟨2, ext hD' fun s t => iff_of_false (fun h => ?_) id⟩
    rcases hover h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h0 h
    · exact h1 h

/-- The long knot with one kink whose second passage is the higher one has the diagram in which that
passage is the upper one. -/
theorem isOver_kink (K : Knot.SingularLongKnot 0) (hK : K.toFun = Knot.LongKnot.Kink.curve 1 1 1)
    (h : D.IsProjectionOf K) : D.IsOver (1 / 2) (-(1 / 2)) := by
  refine (h.2 _ _).2 ⟨?_, ?_⟩
  · have h1 := congrFun (proj_eq_kinkCurve one_ne_zero)
    change vertProj (K.toFun (1 / 2)) = vertProj (K.toFun (-(1 / 2)))
    rw [hK]
    refine (h1 _).trans (Eq.trans ?_ (h1 _).symm)
    exact (kinkCurve_eq_iff (by norm_num)).2 (Or.inr ⟨rfl, rfl⟩)
  · rw [hK]
    simp [Knot.LongKnot.Kink.curve, Knot.LongKnot.Kink.bump_neg]
    have := Knot.LongKnot.Kink.bump_half
    norm_num at this ⊢
    linarith

/-! ### Gauss words -/

section Word

open GaussDiagram GaussDiagram.GaussWordSanity

variable {ι κ : Type*}

/-- The letters of a diagram have the given name. -/
theorem name_letter (D : SingularDiagram) (a : ι) (s t : ℝ) : (D.letter a s t).name = a := by
  unfold letter
  split_ifs <;> rfl

/-- The two letters of a crossing or double point are the two ends of one arrow or chord. -/
theorem letter_swap (D : SingularDiagram) (a : ι) (s t : ℝ) :
    D.letter a t s = (D.letter a s t).opposite := by
  have h := D.isOver_asymm' s t
  unfold letter
  split_ifs with h1 h2 h2
  · exact absurd h1 (h h2)
  · rfl
  · rfl
  · rw [min_comm, max_comm]
    rfl

/-- The diagram with a single self-intersection, at the parameters `p < q`, has two letters. -/
theorem hasGaussWord_iff_of_pair {D : SingularDiagram} {p q : ℝ} (hpq : p < q)
    (h : ∀ s t, s ≠ t → (D s = D t ↔ (s = p ∧ t = q) ∨ (s = q ∧ t = p))) (w : List (Letter ι)) :
    D.HasGaussWord w ↔ ∃ a, w = [D.letter a p q, D.letter a q p] := by
  have hpar (s : ℝ) : (∃ t, s ≠ t ∧ D s = D t) ↔ s = p ∨ s = q := by
    constructor
    · rintro ⟨t, hst, e⟩
      exact ((h s t hst).1 e).imp And.left And.left
    · rintro (rfl | rfl)
      · exact ⟨q, hpq.ne, (h _ _ hpq.ne).2 (Or.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨p, hpq.ne', (h _ _ hpq.ne').2 (Or.inr ⟨rfl, rfl⟩)⟩
  have hD : D p = D q := (h p q hpq.ne).2 (Or.inl ⟨rfl, rfl⟩)
  constructor
  · rintro ⟨θ, hθ, hr, hw⟩
    have hrange : range θ = {p, q} := Set.ext fun s => (hr s).trans (hpar s)
    have hlen : w.length = 2 := by
      have h1 : (range θ).ncard = w.length := by
        rw [← image_univ, ncard_image_of_injective _ hθ.injective, ncard_univ, Nat.card_fin]
      rw [← h1, hrange, ncard_pair hpq.ne]
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hlen
    have h01 : θ 0 < θ 1 := hθ (by simp)
    have h0 : θ 0 = p ∨ θ 0 = q := hrange.subset (mem_range_self 0)
    have h1 : θ 1 = p ∨ θ 1 = q := hrange.subset (mem_range_self 1)
    have h2 : θ 0 = p ∧ θ 1 = q := by
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rw [h0, h1] at h01
      · exact absurd h01 (lt_irrefl _)
      · exact ⟨h0, h1⟩
      · exact absurd h01 hpq.asymm
      · exact absurd h01 (lt_irrefl _)
    obtain ⟨h3, h4⟩ := hw 0 1 (by simp)
    obtain ⟨-, h5⟩ := hw 1 0 (by simp)
    rw [h2.1, h2.2] at h3 h4 h5
    refine ⟨x.name, ?_⟩
    have h6 : x.name = y.name := h3.2 hD
    have h7 : x = D.letter x.name p q := h4 hD
    have h8 : y = D.letter y.name q p := h5 hD.symm
    rw [← h7, h6, ← h8]
  · rintro ⟨a, rfl⟩
    refine ⟨(![p, q] : Fin 2 → ℝ), ?_, fun s => ?_, fun i j hij => ?_⟩
    · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
      fin_cases i
      exact hpq
    · rw [hpar]
      change s ∈ range (![p, q] : Fin 2 → ℝ) ↔ _
      simp [eq_comm, or_comm]
    · change Fin 2 at i j
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · refine ⟨iff_of_true ?_ hD, fun _ => ?_⟩
        · exact (name_letter D a p q).trans (name_letter D a q p).symm
        · change D.letter a p q = D.letter (D.letter a p q).name p q
          rw [name_letter]
      · refine ⟨iff_of_true ?_ hD.symm, fun _ => ?_⟩
        · exact (name_letter D a q p).trans (name_letter D a p q).symm
        · change D.letter a q p = D.letter (D.letter a q p).name q p
          rw [name_letter]
      · exact absurd rfl hij

/-- In the word of a diagram every position `i` has exactly one other position with the same name.
-/
theorem exists_partner {D : SingularDiagram} {w : List (Letter ι)} {θ : Fin w.length → ℝ}
    (hθ : StrictMono θ) (hr : ∀ s, s ∈ range θ ↔ ∃ t, s ≠ t ∧ D s = D t) (i : Fin w.length) :
    ∃ j, i ≠ j ∧ D (θ i) = D (θ j) ∧ ∀ k, D (θ k) = D (θ i) → k = i ∨ k = j := by
  obtain ⟨t, ht, e⟩ := (hr (θ i)).1 (mem_range_self i)
  obtain ⟨j, rfl⟩ := (hr t).2 ⟨θ i, ht.symm, e.symm⟩
  refine ⟨j, fun h => ht (congrArg θ h), e, fun k hk => ?_⟩
  rcases D.no_triple' (θ k) (θ i) (θ j) hk e with h | h | h
  · exact Or.inl (hθ.injective h)
  · exact absurd h ht
  · exact Or.inr (hθ.injective h)

/-- The word of a diagram is a Gauss word. -/
theorem isGaussWord_of_hasGaussWord [DecidableEq ι] {D : SingularDiagram} {w : List (Letter ι)}
    (h : D.HasGaussWord w) : IsGaussWord w := by
  obtain ⟨θ, hθ, hr, hw⟩ := h
  intro p hp
  obtain ⟨i, rfl⟩ := List.get_of_mem hp
  obtain ⟨j, hij, e, hj⟩ := exists_partner hθ hr i
  have hopp : w[j] = w[i].opposite := by
    have h1 := (hw j i hij.symm).2 e.symm
    have h2 := (hw i j hij).2 e
    rw [h1, letter_swap, (hw j i hij.symm).1.2 e.symm, ← h2]
  have hname (k : Fin w.length) : w[k].name = w[i].name ↔ k = i ∨ k = j := by
    constructor
    · intro hk
      by_cases hki : k = i
      · exact Or.inl hki
      · exact hj k ((hw k i hki).1.1 hk)
    · rintro (rfl | rfl)
      · rfl
      · exact (hw _ _ hij.symm).1.2 e.symm
  change (w.filter fun q => q.name = w[i].name).Perm [w[i], w[i].opposite]
  have hmap (P : Letter ι → Bool) :
      w.filter P = ((List.finRange w.length).filter fun k => P w[k]).map fun k => w[k] := by
    conv_lhs => rw [← List.ofFn_getElem (xs := w), List.ofFn_eq_map, List.filter_map]
    rfl
  rw [hmap, ← hopp]
  refine List.Perm.map (fun k : Fin w.length => w[k]) (l₂ := [i, j]) ?_
  refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (by simpa using hij)).2
    fun k => ?_
  simpa using hname k

/-- Every diagram has a Gauss word; the points of the plane may serve as the names. -/
theorem exists_hasGaussWord (D : SingularDiagram) :
    ∃ w : List (Letter (EuclideanSpace ℝ (Fin 2))), D.HasGaussWord w := by
  classical
  have hfin := (finite_selfIntersections D).image Prod.fst
  set F := hfin.toFinset with hF
  have hmem (s : ℝ) : s ∈ F ↔ ∃ t, s ≠ t ∧ D s = D t := by
    rw [hF, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨⟨s, t⟩, h, rfl⟩
      exact ⟨t, h⟩
    · rintro ⟨t, h⟩
      exact ⟨(s, t), h, rfl⟩
  let θ := F.orderEmbOfFin rfl
  have hθ (i) : ∃ t, θ i ≠ t ∧ D (θ i) = D t := (hmem _).1 (F.orderEmbOfFin_mem rfl i)
  choose q hq using hθ
  let w := List.ofFn fun i => D.letter (D (θ i)) (θ i) (q i)
  have hlen : w.length = F.card := List.length_ofFn
  have hw (i : Fin w.length) :
      w[i] = D.letter (D (θ (Fin.cast hlen i))) (θ (Fin.cast hlen i)) (q (Fin.cast hlen i)) := by
    simp [w]
    rfl
  refine ⟨w, fun i => θ (Fin.cast hlen i), fun i j hij => ?_, fun s => ?_, fun i j hij => ?_⟩
  · exact θ.strictMono hij
  · rw [← hmem]
    constructor
    · rintro ⟨i, rfl⟩
      exact F.orderEmbOfFin_mem rfl _
    · intro hs
      have h1 : s ∈ range θ := by
        rw [Finset.range_orderEmbOfFin]
        exact hs
      obtain ⟨i, rfl⟩ := h1
      exact ⟨Fin.cast hlen.symm i, rfl⟩
  · rw [hw, hw, name_letter, name_letter]
    refine ⟨Iff.rfl, fun e => ?_⟩
    have hne : θ (Fin.cast hlen i) ≠ θ (Fin.cast hlen j) := fun h => by
      have := θ.injective h
      exact hij (Fin.cast_injective _ this)
    obtain ⟨h1, h2⟩ := hq (Fin.cast hlen i)
    rcases D.no_triple' (θ (Fin.cast hlen j)) (θ (Fin.cast hlen i)) (q (Fin.cast hlen i)) e.symm h2
      with h | h | h
    · exact absurd h.symm hne
    · exact absurd h h1
    · rw [← h]

/-- The letters with another name. -/
theorem rename_letter (f : ι → κ) (D : SingularDiagram) (a : ι) (s t : ℝ) :
    rename f (D.letter a s t) = D.letter (f a) s t := by
  unfold letter
  split_ifs <;> rfl

/-- The Gauss word of a diagram is unique up to the names of the arrows and chords. -/
theorem exists_eq_map_of_hasGaussWord [Nonempty κ] {D : SingularDiagram} {w : List (Letter ι)}
    {w' : List (Letter κ)} (h : D.HasGaussWord w) (h' : D.HasGaussWord w') :
    ∃ f : ι → κ, InjOn f {a | ∃ p ∈ w, p.name = a} ∧ w' = w.map (rename f) := by
  classical
  obtain ⟨θ, hθ, hr, hw⟩ := h
  obtain ⟨θ', hθ', hr', hw'⟩ := h'
  have hrange : range θ = range θ' := Set.ext fun s => (hr s).trans (hr' s).symm
  have hlen : w.length = w'.length := by
    have h1 : (range θ).ncard = w.length := by
      rw [← image_univ, ncard_image_of_injective _ hθ.injective, ncard_univ, Nat.card_fin]
    have h2 : (range θ').ncard = w'.length := by
      rw [← image_univ, ncard_image_of_injective _ hθ'.injective, ncard_univ, Nat.card_fin]
    rw [← h1, hrange, h2]
  have hθθ' (i : Fin w.length) : θ' (Fin.cast hlen i) = θ i := by
    have h1 : StrictMono fun i => θ' (Fin.cast hlen i) := fun i j hij => hθ' hij
    refine congrFun ((StrictMono.range_inj h1 hθ).1 ?_) i
    rw [hrange]
    exact (finCongr hlen).surjective.range_comp θ'
  -- two positions have the same name in one word exactly when they have it in the other
  have hname (i j : Fin w.length) :
      w[i].name = w[j].name ↔ w'[Fin.cast hlen i].name = w'[Fin.cast hlen j].name := by
    by_cases hij : i = j
    · subst hij
      exact iff_of_true rfl rfl
    · rw [(hw i j hij).1, (hw' _ _ fun h => hij (Fin.cast_injective _ h)).1, hθθ', hθθ']
  let f : ι → κ := fun a => if h : ∃ i : Fin w.length, w[i].name = a
    then w'[Fin.cast hlen h.choose].name else Classical.arbitrary κ
  have hf (i : Fin w.length) : f w[i].name = w'[Fin.cast hlen i].name := by
    have h1 : ∃ j : Fin w.length, w[j].name = w[i].name := ⟨i, rfl⟩
    simp only [f, dif_pos h1]
    exact (hname _ _).1 h1.choose_spec
  refine ⟨f, ?_, List.ext_getElem (by rw [List.length_map, hlen]) fun k hk' hk => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    obtain ⟨i, rfl⟩ := List.get_of_mem ha
    obtain ⟨j, rfl⟩ := List.get_of_mem hb
    exact (hname i j).2 ((hf i).symm.trans (hab.trans (hf j)))
  · have hk : k < w.length := by rwa [← hlen] at hk'
    obtain ⟨j, hij, e, -⟩ := exists_partner hθ hr ⟨k, hk⟩
    have h1 := (hw ⟨k, hk⟩ j hij).2 e
    have h2 := (hw' (Fin.cast hlen ⟨k, hk⟩) (Fin.cast hlen j)
      fun h => hij (Fin.cast_injective _ h)).2 (by rwa [hθθ', hθθ'])
    rw [hθθ', hθθ', ← hf ⟨k, hk⟩, ← rename_letter, ← h1] at h2
    rw [List.getElem_map]
    exact h2

/-- The sign is positive when the second direction points to the left of the first. -/
theorem turn_eq_one {u v : EuclideanSpace ℝ (Fin 2)} (h : 0 < _root_.Diagram.planeDet u v) :
    turn u v = 1 :=
  if_pos h

/-- The sign is negative when the second direction points to the right of the first. -/
theorem turn_eq_neg_one {u v : EuclideanSpace ℝ (Fin 2)} (h : _root_.Diagram.planeDet u v < 0) :
    turn u v = -1 :=
  if_neg h.not_gt

/-- A double point with the sign `ε` becomes a crossing with the sign `ε` when the first passage is
lifted, and a crossing with the sign `-ε` when the second passage is lifted. -/
theorem letter_of_lift {D D' : SingularDiagram} (hD : ∀ u, D' u = D u) {s t : ℝ} (hst : s < t)
    (e : D s = D t) {a : ι} {ε : ℤˣ} (h : D.letter a s t = .chordEnd a ε) :
    (D'.IsOver s t → D'.letter a s t = .tail a ε ∧ D'.letter a t s = .head a ε) ∧
      (D'.IsOver t s → D'.letter a s t = .head a (-ε) ∧ D'.letter a t s = .tail a (-ε)) := by
  have hD' : D'.toFun = D.toFun := funext hD
  have hε : ε = turn (deriv D s) (deriv D t) := by
    unfold letter at h
    split_ifs at h
    rw [min_eq_left hst.le, max_eq_right hst.le] at h
    exact (Letter.chordEnd.inj h).2.symm
  have hneg : turn (deriv D t) (deriv D s) = -ε := by
    have h0 := _root_.Diagram.planeDet_ne_zero_of_linearIndependent (D.transversal' s t hst.ne e)
    rw [hε]
    rcases lt_or_gt_of_ne h0 with h1 | h1
    · rw [turn_eq_neg_one h1, turn_eq_one, neg_neg]
      rw [_root_.Diagram.planeDet_swap]
      linarith
    · rw [turn_eq_one h1, turn_eq_neg_one]
      rw [_root_.Diagram.planeDet_swap]
      linarith
  refine ⟨fun ho => ?_, fun ho => ?_⟩ <;> rw [letter_swap D' a s t]
  · rw [letter, if_pos ho, hD', ← hε]
    exact ⟨rfl, rfl⟩
  · rw [letter, if_neg (D'.isOver_asymm' _ _ ho), if_pos ho, hD', hneg]
    exact ⟨rfl, rfl⟩

/-- For a long knot without double points the Gauss word is the word of its Gauss diagram. -/
theorem hasGaussWord_of_hasGaussDiagram {K : Knot.LongKnot} {G : BasedGaussDiagram}
    (h : K.HasGaussDiagram G) (hD : ∀ t, D t = K.proj t)
    (hD' : ∀ s t, D.IsOver s t ↔ IsCrossing K s t) : D.HasGaussWord (gaussWord G) := by
  obtain ⟨hreg, θ, hθ, hpt, hsign, hall⟩ := h
  have hlen : (gaussWord G).length = 2 * G.arrows := by simp [gaussWord]
  have hDd : D.toFun = K.proj := funext hD
  have hw (i : Fin (gaussWord G).length) : (gaussWord G)[i] =
      if G.isHead (Fin.cast hlen i) then .head (Fin.cast hlen i : ℕ) (G.sign (Fin.cast hlen i))
      else .tail (G.partner (Fin.cast hlen i) : ℕ) (G.sign (Fin.cast hlen i)) :=
    List.getElem_ofFn i.isLt
  have hne (i) : θ i ≠ θ (G.partner i) := fun e =>
    BasedGaussDiagram.Tests.partner_ne G i (hθ.injective e).symm
  have hpart (i j) (hij : i ≠ j) : D (θ i) = D (θ j) ↔ j = G.partner i := by
    rw [hD, hD]
    constructor
    · intro e
      rcases hreg.2.2 (θ j) (θ i) (θ (G.partner i)) e.symm (hpt i).1 with h1 | h1 | h1
      · exact absurd (hθ.injective h1).symm hij
      · exact absurd h1 (hne i)
      · exact hθ.injective h1
    · rintro rfl
      exact (hpt i).1
  have hname (i j) (hij : i ≠ j) :
      (if G.isHead i then Letter.head (i : ℕ) (G.sign i)
        else .tail (G.partner i : ℕ) (G.sign i)).name =
      (if G.isHead j then Letter.head (j : ℕ) (G.sign j)
        else .tail (G.partner j : ℕ) (G.sign j)).name ↔ j = G.partner i := by
    cases hi : G.isHead i <;> cases hj : G.isHead j
    · refine iff_of_false (fun h => hij ?_) fun h => ?_
      · rw [← G.partner_partner i, Fin.ext (show (G.partner i : ℕ) = G.partner j from h),
          G.partner_partner]
      · rw [h, G.isHead_partner, hi] at hj
        exact absurd hj (by simp)
    · exact ⟨fun h => (Fin.ext h).symm, fun h => congrArg Fin.val h.symm⟩
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [Fin.ext (show (i : ℕ) = G.partner j from h), G.partner_partner]
      · change (i : ℕ) = G.partner j
        rw [h, G.partner_partner]
    · refine iff_of_false (fun h => hij (Fin.ext h)) fun h => ?_
      rw [h, G.isHead_partner, hi] at hj
      exact absurd hj (by simp)
  refine ⟨fun i => θ (Fin.cast hlen i), fun i j hij => hθ hij, fun s => ⟨?_, ?_⟩,
    fun i j hij => ⟨?_, fun e => ?_⟩⟩
  · rintro ⟨i, rfl⟩
    exact ⟨θ (G.partner (Fin.cast hlen i)), hne _, by rw [hD, hD]; exact (hpt _).1⟩
  · rintro ⟨t, hst, e⟩
    rw [hD, hD] at e
    obtain ⟨i, rfl⟩ := hall s t hst e
    exact ⟨Fin.cast hlen.symm i, rfl⟩
  · have hij' : Fin.cast hlen i ≠ Fin.cast hlen j := fun h => hij (Fin.cast_injective _ h)
    rw [hw, hw, hpart _ _ hij', hname _ _ hij']
  · have hij' : Fin.cast hlen i ≠ Fin.cast hlen j := fun h => hij (Fin.cast_injective _ h)
    have hj := (hpart _ _ hij').1 e
    have hsgn {k} (hk : G.isHead k = true) :
        G.sign k = turn (deriv D (θ (G.partner k))) (deriv D (θ k)) := by
      rw [hDd, turn]
      split_ifs with h0
      · exact (hsign k hk).2 h0
      · exact (Int.units_eq_one_or _).resolve_left fun h1 => h0 ((hsign k hk).1 h1)
    have hcr {k} (hk : G.isHead k = true) : D.IsOver (θ (G.partner k)) (θ k) :=
      (hD' _ _).2 ⟨(hpt k).1.symm, (hpt k).2.1 hk⟩
    rw [hw]
    simp only [hj]
    cases hi : G.isHead (Fin.cast hlen i)
    · have hp : G.isHead (G.partner (Fin.cast hlen i)) = true := by
        rw [G.isHead_partner, hi]
        rfl
      have h1 := hcr hp
      have h2 := hsgn hp
      rw [G.partner_partner] at h1 h2
      rw [letter, if_pos h1, ← h2, G.sign_partner]
      rfl
    · rw [letter, if_neg (D.isOver_asymm' _ _ (hcr hi)), if_pos (hcr hi), ← hsgn hi]
      rfl

/-- The words of the three diagrams with one kink. If the first passage through the
self-intersection is the upper one, then the crossing is negative; if it is the lower one, then the
crossing is positive; and a double point of the knot is negative. -/
theorem hasGaussWord_kink (D : SingularDiagram) (hD : ∀ t, D t = kinkCurve t) :
    (D.IsOver (-(1 / 2)) (1 / 2) → D.HasGaussWord [Letter.tail 0 (-1), Letter.head 0 (-1)]) ∧
      (D.IsOver (1 / 2) (-(1 / 2)) → D.HasGaussWord [Letter.head 0 1, Letter.tail 0 1]) ∧
      ((∀ s t, ¬ D.IsOver s t) →
        D.HasGaussWord [Letter.chordEnd 0 (-1), Letter.chordEnd 0 (-1)]) := by
  have hD' : D.toFun = kinkCurve := funext hD
  have hpq : (-(1 / 2) : ℝ) < 1 / 2 := by norm_num
  have hpair (s t : ℝ) (hst : s ≠ t) :
      D s = D t ↔ (s = -(1 / 2) ∧ t = 1 / 2) ∨ (s = 1 / 2 ∧ t = -(1 / 2)) := by
    rw [hD']
    exact kinkCurve_eq_iff hst
  have hpos : turn (deriv D (1 / 2)) (deriv D (-(1 / 2))) = 1 := by
    refine turn_eq_one ?_
    rw [hD', planeDet_kinkCurve]
    norm_num
  have hneg : turn (deriv D (-(1 / 2))) (deriv D (1 / 2)) = -1 := by
    refine turn_eq_neg_one ?_
    rw [hD', planeDet_kinkCurve_neg]
    norm_num
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    refine (hasGaussWord_iff_of_pair hpq hpair _).2 ⟨0, ?_⟩ <;>
    rw [letter_swap D _ (-(1 / 2)) (1 / 2)]
  · rw [letter, if_pos h, hneg]
    rfl
  · rw [letter, if_neg (D.isOver_asymm' _ _ h), if_pos h, hpos]
    rfl
  · rw [letter, if_neg (h _ _), if_neg (h _ _), min_eq_left hpq.le, max_eq_right hpq.le, hneg]
    rfl

end Word

end Published.LongKnot.SingularDiagram.Sanity
