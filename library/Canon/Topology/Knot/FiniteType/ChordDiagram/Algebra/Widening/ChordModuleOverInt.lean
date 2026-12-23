import Canon.Topology.Knot.FiniteType.ChordDiagram.Algebra
import Mathlib.Algebra.Ring.Int.Field

noncomputable section

namespace ChordDiagramAlgebra.WideningChordModule

open JacobiDiagram JacobiDiagram.HalfEdge TangleSkeleton

def cap : TangleSkeleton where
  circles := 0
  arcs := 1
  top := 0
  bottom := 2
  ends := Fintype.equivOfCardEq (by simp)

def capArc : Fin cap.arcs := ⟨0, by decide⟩

def chordAt {X : TangleSkeleton} {Y : Type*} [DecidableEq Y] (a b : HalfEdge X Y) (hab : a ≠ b)
    (ha : a.isInner = false) (hb : b.isInner = false) : JacobiDiagram X Y where
  ends := {a, b}
  pair := Equiv.swap a b
  pair_pair := Equiv.swap_apply_self a b
  pair_eq_self e := by
    by_cases h1 : e = a
    · subst h1; simp [Equiv.swap_apply_left, Ne.symm hab]
    · by_cases h2 : e = b
      · subst h2; simp [Equiv.swap_apply_right, hab]
      · simp [Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]
  inner_mem v k k' h := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h <;> subst h <;> simp [HalfEdge.isInner] at ha hb

def chordOn (X : TangleSkeleton) (a : Fin X.arcs) : JacobiDiagram X Empty :=
  chordAt (foot (.inr a) 0) (foot (.inr a) 1) (by simp) rfl rfl

theorem chordOn_isChordDiagram (X : TangleSkeleton) (a : Fin X.arcs) :
    (chordOn X a).IsChordDiagram := fun e he => by
  simp only [chordOn, chordAt, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl <;> exact ⟨_, _, rfl⟩

theorem chordOn_degree (X : TangleSkeleton) (a : Fin X.arcs) : (chordOn X a).degree = 1 := by
  have he : (chordOn X a).ends = {foot (.inr a) 0, foot (.inr a) 1} := rfl
  have h1 : (chordOn X a).ends.filter (·.isInner) = ∅ := Finset.filter_eq_empty_iff.2 fun x hx => by
    rw [he, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [HalfEdge.isInner]
  have h2 : (chordOn X a).ends.filter (!·.isInner) = (chordOn X a).ends :=
    Finset.filter_true_of_mem fun x hx => by
      rw [he, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [HalfEdge.isInner]
  simp only [JacobiDiagram.degree, h1, h2, Finset.card_empty]
  rw [he, Finset.card_pair (by simp)]

def chordGen (X : TangleSkeleton) (a : Fin X.arcs) : X.ChordGenerator 1 :=
  ⟨chordOn X a, chordOn_isChordDiagram X a, chordOn_degree X a⟩

def coeffSum (R : Type*) [CommRing R] (X : TangleSkeleton) (n : ℕ) :
    X.ChordModule R n →ₗ[R] R :=
  (chordRelations R X n).liftQ (Finsupp.linearCombination R fun _ => 1) <| by
    unfold chordRelations
    exact Submodule.span_le.2 fun x hx => by
      rcases hx with ⟨D, D', -, rfl⟩ | ⟨D, -, rfl⟩ <;> simp

theorem mk_ne_zero (R : Type*) [CommRing R] [Nontrivial R] (X : TangleSkeleton) (n : ℕ)
    (D : X.ChordGenerator n) : (Submodule.Quotient.mk (.single D 1) : X.ChordModule R n) ≠ 0 :=
  fun h => by
    have := congrArg (coeffSum R X n) h
    rw [map_zero, coeffSum, Submodule.liftQ_apply, Finsupp.linearCombination_single,
      smul_eq_mul, mul_one] at this
    exact one_ne_zero this

theorem chordModule_int_cap_ne_zero :
    (Submodule.Quotient.mk (.single (chordGen cap capArc) 1) : cap.ChordModule ℤ 1) ≠ 0 :=
  mk_ne_zero ℤ cap 1 _

theorem int_not_isField_and_cap_ne_linesCircles :
    ¬ IsField ℤ ∧ ∀ p q : ℕ, cap ≠ linesCircles p q := by
  refine ⟨Int.not_isField, fun p q h => ?_⟩
  have h1 := congrArg TangleSkeleton.top h
  have h2 := congrArg TangleSkeleton.bottom h
  simp only [cap, linesCircles] at h1 h2
  omega

theorem widening_witness :
    (Submodule.Quotient.mk (.single (chordGen cap capArc) 1) : cap.ChordModule ℤ 1) ≠ 0 ∧
      ¬ IsField ℤ ∧ ∀ p q : ℕ, cap ≠ linesCircles p q :=
  ⟨chordModule_int_cap_ne_zero, int_not_isField_and_cap_ne_linesCircles⟩

theorem chordModule_rat_line_ne_zero :
    (Submodule.Quotient.mk (.single (chordGen (linesCircles 1 0) ⟨0, by decide⟩) 1) :
      (linesCircles 1 0).ChordModule ℚ 1) ≠ 0 ∧ IsField ℚ :=
  ⟨mk_ne_zero ℚ _ 1 _, Field.toIsField ℚ⟩

end ChordDiagramAlgebra.WideningChordModule
