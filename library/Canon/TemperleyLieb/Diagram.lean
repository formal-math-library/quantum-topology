/-
Temperley–Lieb diagrams: crossingless pairings of points on the two sides of a strip,
and the raw operations on their pairing functions (stacking, identity, reflection, juxtaposition,
generators).
-/
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Range

namespace TemperleyLiebB

/-- Position of a boundary point of a strip with `m` bottom points (`Sum.inl`) and `n` top points
(`Sum.inr`), both numbered from the left: the boundary is read counterclockwise from the bottom
left corner, so the bottom points come first, from left to right, and then the top points, from
right to left. -/
def boundaryPos {m n : ℕ} : Fin m ⊕ Fin n → ℕ
  | Sum.inl i => i
  | Sum.inr j => m + (n - 1 - j)

/-- A function on the `m + n` boundary points is the pairing of a crossingless diagram when it
is an involution without fixed points and no two of its pairs interlace along the boundary. -/
def IsDiagram {m n : ℕ} (f : Fin m ⊕ Fin n → Fin m ⊕ Fin n) : Prop :=
  (∀ x, f (f x) = x) ∧ (∀ x, f x ≠ x) ∧
    ∀ x y, boundaryPos x < boundaryPos y → boundaryPos y < boundaryPos (f x) →
      boundaryPos (f x) < boundaryPos (f y) → False

instance IsDiagram.decidable {m n : ℕ} (f : Fin m ⊕ Fin n → Fin m ⊕ Fin n) :
    Decidable (IsDiagram f) := by
  unfold IsDiagram
  infer_instance

/-- A Temperley–Lieb `(m, n)`-diagram: `m` points on the bottom edge and `n` points on the top
edge of a strip, joined in pairs by arcs that do not cross. It is recorded by the function that
sends each boundary point to the other end of its arc.

See more: ridout-saint-aubin-temperley-lieb p.4
Convention: the source's `n`-diagrams are the case `m = n` with `n` positive; here the two edges may carry different numbers of points, also none. Bottom points are `Sum.inl i`, top points `Sum.inr j`, numbered from the left; the strip is horizontal, where Ridout and Saint-Aubin draw it vertical. -/
def Diagram (m n : ℕ) : Type :=
  {f : Fin m ⊕ Fin n → Fin m ⊕ Fin n // IsDiagram f}

instance Diagram.decidableEq (m n : ℕ) : DecidableEq (Diagram m n) := by
  unfold Diagram
  infer_instance

instance Diagram.fintype (m n : ℕ) : Fintype (Diagram m n) := by
  unfold Diagram
  infer_instance

/-- Join two points `y`, `y'` of a pairing `σ`: both leave the pairing (they become fixed
points) and the points that were paired with them are paired with each other. If `y` and `y'`
were paired with each other, nothing else changes. -/
def splice {W : Type*} [DecidableEq W] (σ : W → W) (y y' : W) : W → W := fun w =>
  if w = y ∨ w = y' then w
  else if σ w = y then σ y'
  else if σ w = y' then σ y
  else σ w

/-- One step of stacking: join `y` and `y'`, and count a closed loop if they were the two ends
of one arc. -/
def joinStep {W : Type*} [DecidableEq W] (s : (W → W) × ℕ) (y : W × W) : (W → W) × ℕ :=
  (splice s.1 y.1 y.2, if s.1 y.1 = y.2 then s.2 + 1 else s.2)

/-- Stack the pairing `τ` of a strip on top of the pairing `σ` of another one: the `j`-th top
point of the lower strip is joined to the `j`-th bottom point of the upper strip, for
`j = 0, 1, …` in turn. The result is the pairing induced on the bottom points of the lower strip
and the top points of the upper strip, together with the number of closed loops that were
formed in the middle.

See more: khovanov-functor-valued-tangles p.11
Convention: `stack σ τ` puts `τ` above `σ`: it is Khovanov's `ba` for `a = σ`, `b = τ`, as the pair of `ba` with its circles removed and the number of circles. The maps need not be matchings: there, outside the sources' domain, a point whose strand ends at a middle point is sent to itself. -/
def stack {l m p : ℕ} (σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m) (τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p) :
    (Fin l ⊕ Fin p → Fin l ⊕ Fin p) × ℕ :=
  let s := ((List.finRange m).map fun j => (Sum.inl (Sum.inr j), Sum.inr (Sum.inl j))).foldl
    joinStep (Sum.map σ τ, 0)
  (fun x => Sum.elim (Sum.elim Sum.inl fun _ => x) (Sum.elim (fun _ => x) Sum.inr)
    (s.1 (Sum.map Sum.inl Sum.inr x)), s.2)

/-- The pairing of the identity diagram on `n` strands: the `i`-th bottom point is joined to the
`i`-th top point. -/
def idPartner (n : ℕ) : Fin n ⊕ Fin n → Fin n ⊕ Fin n :=
  Sum.swap

/-- The pairing of a diagram reflected in a horizontal line: bottom and top change places. -/
def flipPartner {m n : ℕ} (f : Fin m ⊕ Fin n → Fin m ⊕ Fin n) : Fin n ⊕ Fin m → Fin n ⊕ Fin m :=
  fun x => Sum.swap (f (Sum.swap x))

/-- The boundary points of two strips placed side by side, the second to the right of the
first, as the boundary points of one strip. -/
def tensorEquiv (m n m' n' : ℕ) :
    (Fin m ⊕ Fin n) ⊕ (Fin m' ⊕ Fin n') ≃ Fin (m + m') ⊕ Fin (n + n') :=
  (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)

/-- The pairing of two diagrams placed side by side, `g` to the right of `f`. -/
def tensorPartner {m n m' n' : ℕ} (f : Fin m ⊕ Fin n → Fin m ⊕ Fin n)
    (g : Fin m' ⊕ Fin n' → Fin m' ⊕ Fin n') :
    Fin (m + m') ⊕ Fin (n + n') → Fin (m + m') ⊕ Fin (n + n') :=
  fun x => tensorEquiv m n m' n' (Sum.map f g ((tensorEquiv m n m' n').symm x))

/-- The pairing of the `i`-th generator on `n` strands, for `i + 1 < n`: the bottom points `i`
and `i + 1` are joined, the top points `i` and `i + 1` are joined, and every other bottom point
is joined to the top point above it. -/
def cupCapPartner {n : ℕ} (i : ℕ) (h : i + 1 < n) : Fin n ⊕ Fin n → Fin n ⊕ Fin n
  | Sum.inl j =>
    if (j : ℕ) = i then Sum.inl ⟨i + 1, h⟩
    else if (j : ℕ) = i + 1 then Sum.inl ⟨i, Nat.lt_of_succ_lt h⟩
    else Sum.inr j
  | Sum.inr j =>
    if (j : ℕ) = i then Sum.inr ⟨i + 1, h⟩
    else if (j : ℕ) = i + 1 then Sum.inr ⟨i, Nat.lt_of_succ_lt h⟩
    else Sum.inl j

end TemperleyLiebB
