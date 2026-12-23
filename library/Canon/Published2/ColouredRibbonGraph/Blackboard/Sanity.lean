/-
Tests for the blackboard framing of coloured ribbon graphs.
-/
import Canon.Published2.ColouredRibbonGraph.Blackboard
import Canon.RibbonGraph.ElementaryGraph
import Canon.RibbonGraph.Stack
import Canon.Lemmas.RibbonGraph.LoopFraming
import Canon.Tangle.Framed

/-!
# Tests for the blackboard framing

* A ribbon diagram has the blackboard framing exactly when its framing field is a positive multiple
  of the direction of the viewer, up to multiples of the velocity of the strands.
* Examples: an annulus framed towards the viewer, elementary ribbon graphs, vertical ribbons over a
  boundary that is framed towards the viewer.
* What fails: the annulus on the same circle framed away from the viewer; and a graph with a ribbon
  does not have the blackboard framing for a viewer in front and for one behind the page.
* The projection determines the framing: blackboard framed diagrams with the same points, tangent
  directions and colours have the same framings.
* The components of a framed tangle with blackboard framing, coloured in any way, have the
  blackboard framing for a viewer in the direction of the constant framing vector.
-/

namespace Published2.ColouredRibbonGraph.BlackboardSanity

open CategoryTheory MonoidalCategory RibbonGraphB Set

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {d : ℝ × ℝ × ℝ}

/-- Test. A ribbon diagram has the blackboard framing exactly when at every point of a ribbon its
framing vector is a positive multiple of `d` plus a multiple of the velocity. -/
theorem isBlackboardFramed_figure_iff (D : Diagram A B) :
    IsBlackboardFramed d D.figure ↔ ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b : ℝ,
      D.framing r s = a • d + b • deriv (D.strand r) s := by
  constructor
  · intro h r s hs
    obtain ⟨a, ha, b, hab⟩ := h _ ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩
    exact ⟨a, ha, b * (1 * outward (D.graph.dir r)), by simpa [smul_smul] using hab⟩
  · rintro h z ⟨r, s, hs, x, hx, y, hy, w, rfl⟩
    obtain ⟨a, ha, b, hab⟩ := h r s hs
    have ho : x * outward (D.graph.dir r) ≠ 0 :=
      mul_ne_zero hx.ne' (by cases D.graph.dir r <;> simp [outward])
    refine ⟨y * a, mul_pos hy ha, (y * b + w) / (x * outward (D.graph.dir r)), ?_⟩
    show y • D.framing r s + w • deriv (D.strand r) s = _
    rw [hab, smul_smul, div_mul_cancel₀ _ ho, smul_add, smul_smul, smul_smul, add_smul, add_assoc]

/-- Example. An annulus in a plane of constant first coordinate, framed towards the viewer, has the
blackboard framing. -/
theorem isBlackboardFramed_loop (hA : A.pts = ∅) (hB : B.pts = ∅) (X : C) (ε : Bool) :
    IsBlackboardFramed (1, 0, 0) (Diagram.loop hA hB X ε).figure :=
  (isBlackboardFramed_figure_iff _).2 fun _ _ _ => ⟨1, one_pos, 0, by
    rw [one_smul, zero_smul, add_zero]
    rfl⟩

/-- Non-example. The annulus on the same circle framed away from the viewer does not have the
blackboard framing. -/
theorem not_isBlackboardFramed_loopBack (hA : A.pts = ∅) (hB : B.pts = ∅) (X : C) (ε : Bool) :
    ¬ IsBlackboardFramed (1, 0, 0) (Diagram.loopBack hA hB X ε).figure := by
  intro h
  obtain ⟨a, ha, b, hab⟩ :=
    (isBlackboardFramed_figure_iff _).1 h (0 : Fin 1) 0 ⟨le_rfl, zero_le_one⟩
  have h1 : (-1 : ℝ) = a * 1 + b * (deriv Diagram.loopStrand 0).1 := congrArg Prod.fst hab
  rw [Diagram.deriv_loopStrand_fst, mul_zero, add_zero, mul_one] at h1
  linarith

/-- Example. Elementary ribbon graphs have the blackboard framing. -/
theorem isBlackboardFramed_of_isElementaryGraph {D : Diagram A B} {c : Fin D.graph.coupons}
    (h : D.IsElementaryGraph c) : IsBlackboardFramed (1, 0, 0) D.figure := by
  obtain ⟨-, -, x₀, h, -⟩ := h
  refine (isBlackboardFramed_figure_iff _).2 fun r s hs => ?_
  obtain ⟨y, hy⟩ := h r
  exact ⟨1, one_pos, 0, by rw [(hy s hs).2.2, one_smul, zero_smul, add_zero]⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Example. The vertical ribbons over a boundary whose points are framed towards the viewer have
the blackboard framing. -/
theorem isBlackboardFramed_cylinder (h : ∀ a ∈ A.pts, ∃ c > (0 : ℝ), a.2.1 = (c, 0)) :
    IsBlackboardFramed (1, 0, 0) A.cylinder := by
  rintro z ⟨a, ha, t, -, x, hx, y, hy, w, rfl⟩
  obtain ⟨c, hc, hac⟩ := h a ha
  have ho : x * outward a.2.2.2 ≠ 0 := mul_ne_zero hx.ne' (by cases a.2.2.2 <;> simp [outward])
  refine ⟨y * c, mul_pos hy hc, w / (x * outward a.2.2.2), ?_⟩
  simp [hac, div_mul_cancel₀ _ ho]

/-- Test. A diagram with a ribbon does not have the blackboard framing for two viewers who look at
the page from its two sides. -/
theorem not_isBlackboardFramed_neg (D : Diagram A B) (r : Fin D.graph.ribbons)
    (h : IsBlackboardFramed d D.figure) : ¬ IsBlackboardFramed (-d) D.figure := by
  intro h'
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨a, ha, b, hab⟩ := (isBlackboardFramed_figure_iff D).1 h r 0 h0
  obtain ⟨a', ha', b', hab'⟩ := (isBlackboardFramed_figure_iff D).1 h' r 0 h0
  have h1 := LinearIndependent.pair_iff.1 (D.framing_independent r 0 h0) (-(a' * b + a * b'))
    (a' + a) (by
      rw [add_smul]
      nth_rewrite 1 [hab]
      rw [hab']
      module)
  linarith [h1.2]

/-- Test. The projection determines the framing: if two blackboard framed diagrams have the same
points, tangent directions and colours, they have the same framings. -/
theorem figure_fst_subset {D D' : Diagram A B} (h : IsBlackboardFramed d D.figure)
    (h' : IsBlackboardFramed d D'.figure)
    (hD : ∀ p τ n X, (p, τ, n, X) ∈ D.figure.1 → ∃ n', (p, τ, n', X) ∈ D'.figure.1) :
    D.figure.1 ⊆ D'.figure.1 := by
  rintro ⟨p, τ, n, X⟩ hz
  obtain ⟨a, ha, b, hab⟩ := h _ hz
  obtain ⟨n', hz'⟩ := hD p τ n X hz
  obtain ⟨a', ha', b', hab'⟩ := h' _ hz'
  obtain ⟨r, s, hs, x, hx, y, hy, w, he⟩ := hz'
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  refine ⟨r, s, hs, x, hx, a / a' * y, by positivity,
    a / a' * w + (b - a / a' * b') * (x * outward (D'.graph.dir r)), ?_⟩
  simp only [Prod.mk.injEq, true_and, and_true]
  simp only at hab hab'
  rw [hab]
  have h1 : d = (1 / a') • (y • D'.framing r s + w • deriv (D'.strand r) s -
      b' • (x * outward (D'.graph.dir r)) • deriv (D'.strand r) s) := by
    rw [hab', add_sub_cancel_right, smul_smul, one_div, inv_mul_cancel₀ ha'.ne', one_smul]
  rw [h1]
  module

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Test. If a framed tangle has the blackboard framing of framed tangles, the constant framing by
`(0, -1, 0)`, then its arcs and circles, coloured in any way, have the blackboard framing for a
viewer in the direction of this vector. -/
theorem isBlackboardFramed_of_isBlackboard {a c : ℕ} {T : FramedTangleB a c} (h : T.IsBlackboard)
    (X : Fin a → C) (Y : Fin c → C) : IsBlackboardFramed (0, -1, 0)
      ({z | (∃ i, ∃ t ∈ Icc (0 : ℝ) 1,
          z = (T.arc i t, deriv (T.arc i) t, T.arcFrame i t, X i)) ∨
        ∃ j t, z = (T.circle j t, deriv (T.circle j) t, T.circleFrame j t, Y j)}, ∅) := by
  rintro z (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
  · exact ⟨1, one_pos, 0, by simp [h.1 i t ht]⟩
  · exact ⟨1, one_pos, 0, by simp [h.2 j t]⟩

end Published2.ColouredRibbonGraph.BlackboardSanity
