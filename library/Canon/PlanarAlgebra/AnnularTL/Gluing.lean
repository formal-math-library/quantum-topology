import Canon.PlanarAlgebra.AnnularTL.Diagram

/-!
# Gluing two annular diagrams

For `D` from `n` to `p` points and `E` from `p` to `s` points, the outer circle of `D` is glued
to the inner circle of `E`. The curves of the glued annulus are followed in the universal cover,
alternately along `E` and along `D`, through the lifts of the `p` middle points. A curve that
starts at the boundary meets at most `2 * p` such states before it leaves.

## Main definitions

* `AnnularTL.Gluing.arc`: the other end of the curve through a boundary point of the glued
  annulus.
* `AnnularTL.Gluing.contractibleCircles`: the number of closed curves that bound a disc.
* `AnnularTL.Gluing.essentialCircles`: the number of new closed curves around the hole.
-/

namespace AnnularTL.Gluing

variable {n p s : ℕ}

/-- A middle point together with the side into which the curve continues: `true` for the outer
annulus, `false` for the inner one. -/
abbrev State (p : ℕ) : Type :=
  Point p × Bool

/-- The next stop of a curve: a boundary point of the glued annulus, or a middle point. -/
def step (E : Diagram p s) (D : Diagram n p) : State p → Boundary n s ⊕ State p
  | (u, true) =>
    match E.arc (Sum.inl u) with
    | Sum.inl v => Sum.inr (v, false)
    | Sum.inr t => Sum.inl (Sum.inr t)
  | (u, false) =>
    match D.arc (Sum.inr u) with
    | Sum.inl b => Sum.inl (Sum.inl b)
    | Sum.inr v => Sum.inr (v, true)

/-- The first stop of the curve that starts at a boundary point. -/
def start (E : Diagram p s) (D : Diagram n p) : Boundary n s → Boundary n s ⊕ State p
  | Sum.inl b =>
    match D.arc (Sum.inl b) with
    | Sum.inl b' => Sum.inl (Sum.inl b')
    | Sum.inr v => Sum.inr (v, true)
  | Sum.inr t =>
    match E.arc (Sum.inr t) with
    | Sum.inl v => Sum.inr (v, false)
    | Sum.inr t' => Sum.inl (Sum.inr t')

/-- The stop after `k` further steps; a boundary point, once reached, is kept. -/
def walk (E : Diagram p s) (D : Diagram n p) (k : ℕ) :
    Boundary n s ⊕ State p → Boundary n s ⊕ State p :=
  (Sum.elim Sum.inl (step E D))^[k]

/-- The other end of the curve through a boundary point of the glued annulus. -/
def arc (E : Diagram p s) (D : Diagram n p) (x : Boundary n s) : Boundary n s :=
  Sum.elim id (fun _ => x) (walk E D (2 * p) (start E D x))

/-- The middle point `i` lies on a closed curve: the curve through it never reaches the
boundary. -/
def IsClosedAt (E : Diagram p s) (D : Diagram n p) (i : Fin p) : Prop :=
  (walk E D (2 * p) (Sum.inr ((0, i), true))).isRight

/-- The curve through a lift of the middle point `i` returns to the same lift, as a curve that
bounds a disc does. -/
def ReturnsAt (E : Diagram p s) (D : Diagram n p) (i : Fin p) : Prop :=
  ∃ k : Fin (2 * p), walk E D (k + 1) (Sum.inr ((0, i), true)) = Sum.inr ((0, i), true)

/-- No middle point with a smaller number lies on the curve through the middle point `i`. -/
def IsFirstAt (E : Diagram p s) (D : Diagram n p) (i : Fin p) : Prop :=
  ∀ k : Fin (2 * p), Sum.elim (fun _ => True) (fun v => i ≤ v.1.2)
    (walk E D k (Sum.inr ((0, i), true)))

instance IsFirstAt.decidable (E : Diagram p s) (D : Diagram n p) (i : Fin p) :
    Decidable (IsFirstAt E D i) := by
  unfold IsFirstAt
  refine @Nat.decidableForallFin _ _ fun k => ?_
  rcases walk E D k (Sum.inr ((0, i), true)) with x | v
  · exact inferInstanceAs (Decidable True)
  · exact inferInstanceAs (Decidable (i ≤ v.1.2))

instance IsClosedAt.decidable (E : Diagram p s) (D : Diagram n p) (i : Fin p) :
    Decidable (IsClosedAt E D i) := by
  unfold IsClosedAt
  infer_instance

instance ReturnsAt.decidable (E : Diagram p s) (D : Diagram n p) (i : Fin p) :
    Decidable (ReturnsAt E D i) := by
  unfold ReturnsAt
  infer_instance

/-- The number of closed curves formed by the gluing that bound discs, each counted at its
middle point with the smallest number. -/
def contractibleCircles (E : Diagram p s) (D : Diagram n p) : ℕ :=
  (Finset.univ.filter fun i : Fin p =>
    IsClosedAt E D i ∧ ReturnsAt E D i ∧ IsFirstAt E D i).card

/-- The number of closed curves formed by the gluing that go around the hole. -/
def essentialCircles (E : Diagram p s) (D : Diagram n p) : ℕ :=
  (Finset.univ.filter fun i : Fin p =>
    IsClosedAt E D i ∧ ¬ ReturnsAt E D i ∧ IsFirstAt E D i).card

end AnnularTL.Gluing
