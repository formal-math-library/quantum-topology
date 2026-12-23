import Canon.Published2.NormalCurve.Tracing
import Canon.Published2.Triangulation.CornerNumber
import Canon.Published3.CombinatorialMap.NormalMulticurve
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith

/-!
# Tests for the tracing of normal curves

* The numbers of points on the sides give back the weights of the edges from which the corner
  numbers are computed.  On a surface given by a combinatorial map they are the side weights.
* Every point on a side is an end of exactly one arc, the arc ends on another side, and arcs do not
  cross.
* On a closed surface every point has exactly one next point.
* On the torus with one puncture the curve with the corner numbers `2, 1, 0` in both triangles is
  connected: it is traced in six steps.
-/

namespace Published2.NormalCurve.TracingTest

/-- The sides have as many points as the edges, when the corner numbers come from the edges. -/
theorem sideNumber_cornerNumber {F E : Type*} (side : F → Fin 3 → E) (w : E → ℤ) (f : F)
    (c : Fin 3 → ℕ) (h : ∀ v, (c v : ℚ) = Triangulation.cornerNumber side w f (v + 2)) (k : Fin 3) :
    (sideNumber c k : ℤ) = w (side f k) := by
  have h1 := h k
  have h2 := h (k + 1)
  have e1 : k + 2 + 1 = k := by omega
  have e2 : k + 2 + 2 = k + 1 := by omega
  have e3 : k + 1 + 2 = k := by omega
  rw [Triangulation.cornerNumber, e1, e2] at h1
  rw [Triangulation.cornerNumber, e3] at h2
  have h3 : ((sideNumber c k : ℤ) : ℚ) = (w (side f k) : ℤ) := by
    push_cast [sideNumber]
    push_cast at h1 h2
    linarith
  exact_mod_cast h3

/-- **Combinatorial maps**: the corners of a triangle are those of the darts `d`, `rot d` and
`rot (rot d)` of the dual map, and the numbers of points on its sides are the side weights. -/
theorem sideNumber_eq_sideWeight {D V E F : Type*} [Finite D] (M : CombinatorialMapB D V E F)
    (hM : M.dual.IsTrivalent) (w : D → ℕ) (d : D) (k : Fin 3) :
    sideNumber (fun v => w ((M.dual.rot ^ (v : ℕ)) d)) k =
      Published3.CombinatorialMap.sideWeight M w ((M.dual.rot ^ (k : ℕ)) d) := by
  match k with
  | 0 | 1 => rfl
  | 2 => exact congrArg (w (M.dual.rot (M.dual.rot d)) + w ·) (hM d).1.symm

/-- A point on a side is an end of exactly one arc. -/
theorem existsUnique_isArc (c : Fin 3 → ℕ) (k : Fin 3) (x : ℕ) :
    x < sideNumber c k ↔ ∃! q, IsArc c (k, x) q := by
  constructor
  · intro hx
    by_cases h : x < c k
    · have hs : x < sideNumber c (k + 2) := by
        rw [sideNumber, show k + 2 + 1 = k by omega]; omega
      refine ⟨(k + 2, sideNumber c (k + 2) - 1 - x), ⟨k, x, h, _, by omega, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
      rintro q ⟨v, x', hx', y, hy, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
      · simp only [Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        simp only [Prod.mk.injEq, true_and]
        omega
      · simp only [Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        rw [sideNumber, show v + 2 + 1 = v by omega] at hy
        omega
    · have hs : sideNumber c k = c k + c (k + 1) := rfl
      refine ⟨(k + 1, sideNumber c k - 1 - x), ⟨k + 1, sideNumber c k - 1 - x, by omega, x, ?_,
        Or.inr ⟨by rw [show k + 1 + 2 = k by omega], rfl⟩⟩, ?_⟩
      · rw [show k + 1 + 2 = k by omega]; omega
      · rintro q ⟨v, x', hx', y, hy, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
        · simp only [Prod.mk.injEq] at h1
          obtain ⟨rfl, rfl⟩ := h1
          exact absurd hx' h
        · simp only [Prod.mk.injEq] at h1
          obtain ⟨rfl, rfl⟩ := h1
          rw [show v + 2 + 1 = v by omega]
          simp only [Prod.mk.injEq, true_and]
          omega
  · rintro ⟨q, ⟨v, x', hx', y, hy, ⟨h1, -⟩ | ⟨h1, -⟩⟩, -⟩
    · simp only [Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      rw [sideNumber]
      omega
    · simp only [Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      omega

theorem isArc_symm {c : Fin 3 → ℕ} {p q : Fin 3 × ℕ} (h : IsArc c p q) : IsArc c q p := by
  obtain ⟨v, x, hx, y, hy, h | h⟩ := h
  exacts [⟨v, x, hx, y, hy, Or.inr h.symm⟩, ⟨v, x, hx, y, hy, Or.inl h.symm⟩]

theorem isArc_lt' {c : Fin 3 → ℕ} {p q : Fin 3 × ℕ} (h : IsArc c p q) : p.2 < sideNumber c p.1 := by
  obtain ⟨v, x, hx, y, hy, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := h
  · simp only [sideNumber]
    omega
  · dsimp only
    omega

theorem isArc_lt {c : Fin 3 → ℕ} {p q : Fin 3 × ℕ} (h : IsArc c p q) : q.2 < sideNumber c q.1 :=
  isArc_lt' (isArc_symm h)

/-- An arc has its ends on two different sides. -/
theorem isArc_ne {c : Fin 3 → ℕ} {p q : Fin 3 × ℕ} (h : IsArc c p q) : p.1 ≠ q.1 := by
  obtain ⟨v, x, -, y, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h <;> dsimp only <;> omega

/-- Two arcs between the same sides do not cross: their ends follow each other in opposite
orders. -/
theorem isArc_order {c : Fin 3 → ℕ} {k l : Fin 3} {x x' y y' : ℕ} (h : IsArc c (k, x) (l, y))
    (h' : IsArc c (k, x') (l, y')) : x + y = x' + y' := by
  obtain ⟨v, a, -, b, hb, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h <;>
  obtain ⟨v', a', -, b', hb', ⟨h1', h2'⟩ | ⟨h1', h2'⟩⟩ := h' <;>
  · simp only [Prod.mk.injEq] at h1 h2 h1' h2'
    obtain ⟨h1, rfl⟩ := h1
    obtain ⟨h2, rfl⟩ := h2
    obtain ⟨h3, rfl⟩ := h1'
    obtain ⟨h4, rfl⟩ := h2'
    have : v = v' := by omega
    subst this
    omega

/-- If every side is glued to exactly one other side, then the curve has exactly one way to go
on. -/
theorem existsUnique_isStep {F E : Type*} (side : F → Fin 3 → E)
    (hs : ∀ p : F × Fin 3, ∃! q : F × Fin 3, p ≠ q ∧ side p.1 p.2 = side q.1 q.2)
    (c : F → Fin 3 → ℕ) (f : F) (k : Fin 3) (x : ℕ) :
    x < sideNumber (c f) k ↔ ∃! q, IsStep side c (f, k, x) q := by
  constructor
  · intro hx
    obtain ⟨⟨l, y⟩, hly, hu⟩ := (existsUnique_isArc (c f) k x).1 hx
    obtain ⟨⟨f', m⟩, hfm, hu'⟩ := hs (f, l)
    have hy : y < sideNumber (c f) l := isArc_lt hly
    refine ⟨(f', m, sideNumber (c f) l - 1 - y), ⟨l, y, hly, hfm.1, hfm.2, by dsimp only; omega⟩, ?_⟩
    rintro ⟨f'', m', z⟩ ⟨l', y', hl', h1, h2, h3⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hu _ hl')
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hu' (f'', m') ⟨h1, h2⟩)
    dsimp only at *
    simp only [Prod.mk.injEq, true_and]
    omega
  · rintro ⟨q, ⟨l, y, h, -⟩, -⟩
    exact isArc_lt' h

/-- On the torus with one puncture, glued from two triangles, the curve with the corner numbers `2`,
`1` and `0` in both triangles is connected: its six points on the edges are passed one after the
other. -/
theorem isStep_torus :
    List.IsChain (IsStep (fun (_ : Fin 2) k => k) fun _ => ![2, 1, 0])
      [(0, 0, 0), (1, 2, 0), (0, 0, 1), (1, 2, 1), (0, 0, 2), (1, 1, 0), (0, 0, 0)] := by
  simp only [List.isChain_cons_cons]
  exact ⟨⟨2, 1, ⟨0, 0, by decide, 1, by decide, by decide⟩, by decide, by decide, by decide⟩,
    ⟨0, 1, ⟨0, 1, by decide, 0, by decide, by decide⟩, by decide, by decide, by decide⟩,
    ⟨2, 0, ⟨0, 1, by decide, 0, by decide, by decide⟩, by decide, by decide, by decide⟩,
    ⟨0, 0, ⟨0, 0, by decide, 1, by decide, by decide⟩, by decide, by decide, by decide⟩,
    ⟨1, 0, ⟨1, 0, by decide, 2, by decide, by decide⟩, by decide, by decide, by decide⟩,
    ⟨0, 2, ⟨1, 0, by decide, 2, by decide, by decide⟩, by decide, by decide, by decide⟩, .singleton _⟩

end Published2.NormalCurve.TracingTest
