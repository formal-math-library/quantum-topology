/-
Tests of the composition of planar tangles.
-/
import Canon.PlanarAlgebra.PlanarOperad
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring

/-!
# Tests of the composition of planar tangles and of the planar operad

Two invariants of the moves tell tangles apart: the signed count of cups and caps, which sees the
closed strings and the shading of the regions they lie in, and the relation that a tangle induces
between rows of labels on its upper and lower points, which sees how the strings join the marked
points.
-/

namespace PlanarOperadB

variable {ι : Type}

/-! ### The signed count of cups and caps -/

/-- The signed count of the cups and caps of a list of slices: each contributes `(-1) ^ p`, where
`p` is the number of strings on its left. -/
def turning (w : List (Slice ι)) : ℤ :=
  (w.map fun g => Sum.elim (fun _ => (-1 : ℤ) ^ g.1) (fun _ => 0) g.2).sum

theorem turning_append (w w' : List (Slice ι)) : turning (w ++ w') = turning w + turning w' := by
  unfold turning
  rw [List.map_append, List.sum_append]

theorem turning_shiftW (q : ℕ) (w : List (Slice ι)) :
    turning (shiftW q w) = (-1) ^ q * turning w := by
  induction w with
  | nil => simp [turning, shiftW]
  | cons g w ih =>
    have e : shiftW q (g :: w) = [(q + g.1, g.2)] ++ shiftW q w := rfl
    have e' : g :: w = [g] ++ w := rfl
    rw [e, e', turning_append, turning_append, ih, mul_add]
    congr 1
    rcases g with ⟨p, b | i⟩
    · simp [turning, pow_add]
    · simp [turning]

theorem Valid.mod_two {X : ι → Colour} {s : Bool} {a b : ℕ} {w : List (Slice ι)}
    (h : Valid X s a w b) : a % 2 = b % 2 := by
  induction w generalizing a with
  | nil => exact congrArg (· % 2) h
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := h
    have htop := hg.top_le
    rw [← ih hw]
    rcases g with ⟨p, (_ | _) | i⟩
    · have : Slice.top X (p, Sum.inl false) = 2 := rfl
      have : Slice.bot X (p, Sum.inl false) = 0 := rfl
      omega
    · have : Slice.top X (p, Sum.inl true) = 0 := rfl
      have : Slice.bot X (p, Sum.inl true) = 2 := rfl
      omega
    · have : Slice.top X (p, Sum.inr i) = (X i).size := rfl
      have : Slice.bot X (p, Sum.inr i) = (X i).size := rfl
      omega

theorem turning_caps (p k : ℕ) : turning (caps p (2 * k) : List (Slice ι)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : (caps p (2 * (k + 1)) : List (Slice ι)) =
        caps p (2 * k) ++ [Slice.cap (p + 2 * k), Slice.cap (p + (2 * k + 1))] := by
      unfold caps
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 from rfl, List.range_succ, List.range_succ]
      simp
    rw [e, turning_append, ih]
    simp [turning, Slice.cap, pow_succ, pow_add]

theorem turning_cups (p k : ℕ) : turning (cups p (2 * k) : List (Slice ι)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : (cups p (2 * (k + 1)) : List (Slice ι)) =
        [Slice.cup (p + (2 * k + 1)), Slice.cup (p + 2 * k)] ++ cups p (2 * k) := by
      unfold cups
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 from rfl, List.range_succ, List.range_succ]
      simp
    rw [e, turning_append, ih]
    simp [turning, Slice.cup, pow_succ, pow_add]

theorem neg_one_pow_congr {a b : ℕ} (h : a % 2 = b % 2) : (-1 : ℤ) ^ a = (-1) ^ b := by
  rw [neg_one_pow_eq_pow_mod_two, h, ← neg_one_pow_eq_pow_mod_two]

/-- A move does not change the signed count of cups and caps. -/
theorem turning_eq_of_step {X : ι → Colour} {w w' : List (Slice ι)} (h : Step X w w') :
    turning w = turning w' := by
  obtain ⟨x, y, l, l', rfl, rfl, h⟩ := h
  rw [turning_append, turning_append, turning_append, turning_append]
  congr 2
  rcases h with ⟨⟨p, hp⟩, rfl⟩ | ⟨s, s', a, b, a', b', p, d, u, v, hu, hv, rfl, rfl⟩ |
    ⟨s, a, b, p, u, hu, rfl, hl'⟩
  · rcases hp with rfl | rfl <;> simp [turning, Slice.cap, Slice.cup, pow_succ]
  · have hab := hu.mod_two
    rw [turning_append, turning_append, turning_shiftW, turning_shiftW, turning_shiftW,
      neg_one_pow_congr (show (p + b + d) % 2 = (p + a + d) % 2 by omega)]
    ring
  · have hab := hu.mod_two
    obtain ⟨k, hk⟩ : ∃ k, a + b = 2 * k := ⟨(a + b) / 2, by omega⟩
    rcases hl' with rfl | rfl
    · rw [turning_append, turning_append, turning_shiftW, turning_shiftW, hk, turning_caps,
        turning_cups, neg_one_pow_congr (show (p + 2 * k) % 2 = p % 2 by omega)]
      ring
    · rw [turning_append, turning_append, turning_shiftW, turning_shiftW, hk, turning_caps,
        turning_cups, neg_one_pow_congr (show (p + 2 * k) % 2 = p % 2 by omega)]
      ring

/-- The signed count of cups and caps of a tangle. -/
def Tangle.turning {X : ι → Colour} {Y : Colour} : Tangle X Y → ℤ :=
  Quot.lift (fun w => PlanarOperadB.turning w.1) fun _ _ h => turning_eq_of_step h

/-! ### The relation between rows of labels

A row of strings carries labels; a cup joins two equal neighbours, a cap creates two equal
neighbours, and a disc relates the labels of its upper points to the labels of its lower points.
The relation that a list of slices induces between the rows above and below it does not change
under the moves. -/

section Rows

variable {S : Type}

/-- The action of one slice on rows of labels: `act X D g x y` says that the row `x` above the
slice and the row `y` below it are compatible. -/
def act (X : ι → Colour) (D : ι → List S → List S → Prop) : Slice ι → (ℕ → S) → (ℕ → S) → Prop
  | (p, Sum.inl false), x, y =>
      x p = x (p + 1) ∧ (∀ j, j < p → y j = x j) ∧ ∀ j, p ≤ j → y j = x (j + 2)
  | (p, Sum.inl true), x, y =>
      y p = y (p + 1) ∧ (∀ j, j < p → y j = x j) ∧ ∀ j, p ≤ j → y (j + 2) = x j
  | (p, Sum.inr i), x, y =>
      (∀ j, j < p → y j = x j) ∧ (∀ j, p + (X i).size ≤ j → y j = x j) ∧
        D i ((List.range (X i).size).map fun t => x (p + t))
          ((List.range (X i).size).map fun t => y (p + t))

/-- The rows above and below a list of slices that are compatible with it. -/
def relW (X : ι → Colour) (D : ι → List S → List S → Prop) :
    List (Slice ι) → (ℕ → S) → (ℕ → S) → Prop
  | [], x, y => x = y
  | g :: w, x, y => ∃ z, act X D g x z ∧ relW X D w z y

/-- The row that starts with the first `c` labels of `t` and goes on with `r`. -/
def glue (c : ℕ) (t r : ℕ → S) : ℕ → S :=
  fun j => if j < c then t j else r (j - c)

variable {X : ι → Colour} {D : ι → List S → List S → Prop}


/-- A list of slices followed by another acts as the composite of the two relations. -/
theorem relW_append (w w' : List (Slice ι)) (x y : ℕ → S) :
    relW X D (w ++ w') x y ↔ ∃ z, relW X D w x z ∧ relW X D w' z y := by
  induction w generalizing x with
  | nil =>
    constructor
    · exact fun h => ⟨x, rfl, h⟩
    · rintro ⟨z, rfl, h⟩
      exact h
  | cons g w ih =>
    constructor
    · rintro ⟨z, hg, h⟩
      obtain ⟨z', hw, hw'⟩ := (ih z).1 h
      exact ⟨z', ⟨z, hg, hw⟩, hw'⟩
    · rintro ⟨z', ⟨z, hg, hw⟩, hw'⟩
      exact ⟨z, hg, (ih z).2 ⟨z', hw, hw'⟩⟩

/-- A slice moved `p` strings to the right acts on the rows from the place `p` on. -/
theorem act_shift (p : ℕ) (g : Slice ι) (x z : ℕ → S) :
    act X D (p + g.1, g.2) x z ↔
      (∀ j, j < p → z j = x j) ∧ act X D g (fun j => x (p + j)) (fun j => z (p + j)) := by
  rcases g with ⟨q, (_ | _) | i⟩
  · constructor
    · rintro ⟨h₁, h₂, h₃⟩
      refine ⟨fun j hj => h₂ j (by omega), ?_, fun j hj => h₂ (p + j) (by omega),
        fun j hj => ?_⟩
      · show x (p + q) = x (p + (q + 1))
        exact h₁
      · show z (p + j) = x (p + (j + 2))
        exact h₃ (p + j) (by omega)
    · rintro ⟨h₀, h₁, h₂, h₃⟩
      refine ⟨h₁, fun j hj => ?_, fun j hj => ?_⟩
      · rcases Nat.lt_or_ge j p with hjp | hjp
        · exact h₀ j hjp
        · obtain ⟨k, rfl⟩ : ∃ k, j = p + k := ⟨j - p, by omega⟩
          exact h₂ k (by omega)
      · obtain ⟨k, rfl⟩ : ∃ k, j = p + k := ⟨j - p, by omega⟩
        exact h₃ k (by omega)
  · constructor
    · rintro ⟨h₁, h₂, h₃⟩
      refine ⟨fun j hj => h₂ j (by omega), ?_, fun j hj => h₂ (p + j) (by omega),
        fun j hj => ?_⟩
      · show z (p + q) = z (p + (q + 1))
        exact h₁
      · show z (p + (j + 2)) = x (p + j)
        exact h₃ (p + j) (by omega)
    · rintro ⟨h₀, h₁, h₂, h₃⟩
      refine ⟨h₁, fun j hj => ?_, fun j hj => ?_⟩
      · rcases Nat.lt_or_ge j p with hjp | hjp
        · exact h₀ j hjp
        · obtain ⟨k, rfl⟩ : ∃ k, j = p + k := ⟨j - p, by omega⟩
          exact h₂ k (by omega)
      · obtain ⟨k, rfl⟩ : ∃ k, j = p + k := ⟨j - p, by omega⟩
        exact h₃ k (by omega)
  · have e : ∀ f : ℕ → S, (fun t => f (p + q + t)) = fun t => f (p + (q + t)) := fun f =>
      funext fun t => congrArg f (Nat.add_assoc p q t)
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      refine ⟨fun j hj => h₁ j (by omega), fun j hj => h₁ (p + j) (by omega),
        fun j hj => h₂ (p + j) (by omega), ?_⟩
      show D i ((List.range (X i).size).map fun t => x (p + (q + t)))
        ((List.range (X i).size).map fun t => z (p + (q + t)))
      rw [← e x, ← e z]
      exact h₃
    · rintro ⟨h₀, h₁, h₂, h₃⟩
      refine ⟨fun j hj => ?_, fun j hj => ?_, ?_⟩
      · rcases Nat.lt_or_ge j p with hjp | hjp
        · exact h₀ j hjp
        · obtain ⟨k, rfl⟩ : ∃ k, j = p + k := ⟨j - p, by omega⟩
          exact h₁ k (by omega)
      · obtain ⟨k, rfl⟩ : ∃ k, j = p + k := ⟨j - p, by omega⟩
        exact h₂ k (by omega)
      · show D i ((List.range (X i).size).map fun t => x (p + q + t))
          ((List.range (X i).size).map fun t => z (p + q + t))
        rw [e x, e z]
        exact h₃

/-- A list of slices moved `p` strings to the right acts on the rows from the place `p` on. -/
theorem relW_shiftW (p : ℕ) (u : List (Slice ι)) (x y : ℕ → S) :
    relW X D (shiftW p u) x y ↔
      (∀ j, j < p → y j = x j) ∧ relW X D u (fun j => x (p + j)) (fun j => y (p + j)) := by
  induction u generalizing x with
  | nil =>
    constructor
    · rintro rfl
      exact ⟨fun j _ => rfl, rfl⟩
    · rintro ⟨h₁, h₂⟩
      funext j
      rcases Nat.lt_or_ge j p with hjp | hjp
      · exact (h₁ j hjp).symm
      · obtain ⟨k, rfl⟩ : ∃ k, j = p + k := ⟨j - p, by omega⟩
        exact congrFun h₂ k
  | cons g u ih =>
    constructor
    · rintro ⟨z, hg, h⟩
      obtain ⟨h₀, hg'⟩ := (act_shift p g x z).1 hg
      obtain ⟨h₁, h₂⟩ := (ih z).1 h
      exact ⟨fun j hj => (h₁ j hj).trans (h₀ j hj), fun j => z (p + j), hg', h₂⟩
    · rintro ⟨h₁, z', hg, h⟩
      have hz : (fun j => glue p x z' (p + j)) = z' := by
        funext j
        have hj : ¬ p + j < p := by omega
        simp only [glue, if_neg hj, Nat.add_sub_cancel_left]
      have hx : ∀ j, j < p → glue p x z' j = x j := fun j hj => by
        simp only [glue, if_pos hj]
      refine ⟨glue p x z', (act_shift p g x _).2 ⟨hx, ?_⟩,
        (ih _).2 ⟨fun j hj => ?_, ?_⟩⟩
      · rw [hz]
        exact hg
      · rw [hx j hj]
        exact h₁ j hj
      · rw [hz]
        exact h

/-- A slice that fits below `a` end points acts on the first `a` labels only. -/
theorem act_window {s : Bool} {a : ℕ} {g : Slice ι} (hg : g.Fits X s a) {x z : ℕ → S}
    (h : act X D g x z) :
    (∀ j, z (a - g.top X + g.bot X + j) = x (a + j)) ∧
      ∀ r, act X D g (glue a x r) (glue (a - g.top X + g.bot X) z r) := by
  rcases g with ⟨p, (_ | _) | i⟩
  · have hp : p + 2 ≤ a := hg
    obtain ⟨h₁, h₂, h₃⟩ := h
    refine ⟨fun j => ?_, fun r => ⟨?_, fun j hj => ?_, fun j hj => ?_⟩⟩
    · show z (a - 2 + 0 + j) = x (a + j)
      rw [h₃ (a - 2 + 0 + j) (by omega)]
      exact congrArg x (by omega)
    · show glue a x r p = glue a x r (p + 1)
      have e₁ : p < a := by omega
      have e₂ : p + 1 < a := by omega
      simp only [glue, if_pos e₁, if_pos e₂]
      exact h₁
    · show glue (a - 2 + 0) z r j = glue a x r j
      have e₁ : j < a := by omega
      have e₂ : j < a - 2 + 0 := by omega
      simp only [glue, if_pos e₁, if_pos e₂]
      exact h₂ j hj
    · show glue (a - 2 + 0) z r j = glue a x r (j + 2)
      rcases Nat.lt_or_ge (j + 2) a with hja | hja
      · have e₁ : j < a - 2 + 0 := by omega
        simp only [glue, if_pos hja, if_pos e₁]
        exact h₃ j hj
      · have e₁ : ¬ j < a - 2 + 0 := by omega
        have e₂ : ¬ j + 2 < a := by omega
        simp only [glue, if_neg e₁, if_neg e₂]
        exact congrArg r (by omega)
  · have hp : p ≤ a := hg
    obtain ⟨h₁, h₂, h₃⟩ := h
    refine ⟨fun j => ?_, fun r => ⟨?_, fun j hj => ?_, fun j hj => ?_⟩⟩
    · show z (a - 0 + 2 + j) = x (a + j)
      rw [← h₃ (a + j) (by omega)]
      exact congrArg z (by omega)
    · show glue (a - 0 + 2) z r p = glue (a - 0 + 2) z r (p + 1)
      have e₁ : p < a - 0 + 2 := by omega
      have e₂ : p + 1 < a - 0 + 2 := by omega
      simp only [glue, if_pos e₁, if_pos e₂]
      exact h₁
    · show glue (a - 0 + 2) z r j = glue a x r j
      have e₁ : j < a := by omega
      have e₂ : j < a - 0 + 2 := by omega
      simp only [glue, if_pos e₁, if_pos e₂]
      exact h₂ j hj
    · show glue (a - 0 + 2) z r (j + 2) = glue a x r j
      rcases Nat.lt_or_ge j a with hja | hja
      · have e₁ : j + 2 < a - 0 + 2 := by omega
        simp only [glue, if_pos hja, if_pos e₁]
        exact h₃ j hj
      · have e₁ : ¬ j + 2 < a - 0 + 2 := by omega
        have e₂ : ¬ j < a := by omega
        simp only [glue, if_neg e₁, if_neg e₂]
        exact congrArg r (by omega)
  · have hp : p + (X i).size ≤ a := hg.1
    obtain ⟨h₁, h₂, h₃⟩ := h
    have ha : a - Slice.top X (p, Sum.inr i) + Slice.bot X (p, Sum.inr i) = a := by
      show a - (X i).size + (X i).size = a
      omega
    rw [ha]
    refine ⟨fun j => h₂ (a + j) (by omega), fun r => ⟨fun j hj => ?_, fun j hj => ?_, ?_⟩⟩
    · have e₁ : j < a := by omega
      simp only [glue, if_pos e₁]
      exact h₁ j hj
    · rcases Nat.lt_or_ge j a with hja | hja
      · simp only [glue, if_pos hja]
        exact h₂ j hj
      · have e₁ : ¬ j < a := by omega
        simp only [glue, if_neg e₁]
    · have e : ∀ f : ℕ → S, ((List.range (X i).size).map fun t => glue a f r (p + t)) =
          (List.range (X i).size).map fun t => f (p + t) := fun f =>
        List.map_congr_left fun t ht => by
          have e₁ : p + t < a := by
            have := List.mem_range.1 ht
            omega
          simp only [glue, if_pos e₁]
      rw [e x, e z]
      exact h₃

/-- A valid list of slices from `a` to `b` end points acts on the first `a` labels only: the rest
of the row is carried along, and may be replaced by any other row. -/
theorem relW_window {s : Bool} {a b : ℕ} {u : List (Slice ι)} (hu : Valid X s a u b)
    {x y : ℕ → S} (h : relW X D u x y) :
    (∀ j, y (b + j) = x (a + j)) ∧ ∀ r, relW X D u (glue a x r) (glue b y r) := by
  induction u generalizing a x with
  | nil =>
    cases hu
    cases h
    exact ⟨fun j => rfl, fun r => rfl⟩
  | cons g u ih =>
    obtain ⟨hg, hu⟩ := hu
    obtain ⟨z, hz, h⟩ := h
    obtain ⟨h₁, h₂⟩ := act_window hg hz
    obtain ⟨h₃, h₄⟩ := ih hu h
    exact ⟨fun j => (h₃ j).trans (h₁ j), fun r => ⟨_, h₂ r, h₄ r⟩⟩


theorem relW_exchange {s : Bool} {a b : ℕ} {u : List (Slice ι)} (hu : Valid X s a u b)
    (v : List (Slice ι)) (p d : ℕ) (x y : ℕ → S) :
    relW X D (shiftW p u ++ shiftW (p + b + d) v) x y ↔
      relW X D (shiftW (p + a + d) v ++ shiftW p u) x y := by
  simp only [relW_append, relW_shiftW]
  constructor
  · rintro ⟨z, ⟨hz, hzu⟩, hy, hzv⟩
    obtain ⟨hwin, hglue⟩ := relW_window hu hzu
    have hwin' : ∀ j, z (p + b + j) = x (p + a + j) := fun j => by
      have := hwin j
      simpa only [← Nat.add_assoc] using this
    refine ⟨glue (p + a + d) x fun j => y (p + b + d + j), ⟨fun j hj => ?_, ?_⟩,
      fun j hj => ?_, ?_⟩
    · simp only [glue, if_pos hj]
    · have h₁ : (fun j => glue (p + a + d) x (fun j => y (p + b + d + j)) (p + a + d + j)) =
          fun j => y (p + b + d + j) := by
        funext j
        have h : ¬ (p + a + d + j < p + a + d) := by omega
        simp only [glue, if_neg h, Nat.add_sub_cancel_left]
      have h₂ : (fun j => x (p + a + d + j)) = fun j => z (p + b + d + j) := by
        funext j
        have := hwin' (d + j)
        simpa only [← Nat.add_assoc] using this.symm
      rw [h₁, h₂]
      exact hzv
    · have h : j < p + a + d := by omega
      simp only [glue, if_pos h]
      rw [hy j (by omega), hz j hj]
    · have h₁ : (fun j => glue (p + a + d) x (fun j => y (p + b + d + j)) (p + j)) =
          glue a (fun j => x (p + j)) fun i => if i < d then x (p + a + i) else y (p + b + i) := by
        funext j
        by_cases hja : j < a
        · have h : p + j < p + a + d := by omega
          simp only [glue, if_pos h, if_pos hja]
        · by_cases hjd : j - a < d
          · have h : p + j < p + a + d := by omega
            have e : p + a + (j - a) = p + j := by omega
            simp only [glue, if_pos h, if_neg hja, if_pos hjd, e]
          · have h : ¬ (p + j < p + a + d) := by omega
            have e : p + b + d + (p + j - (p + a + d)) = p + b + (j - a) := by omega
            simp only [glue, if_neg h, if_neg hja, if_neg hjd, e]
      have h₂ : (fun j => y (p + j)) =
          glue b (fun j => z (p + j)) fun i => if i < d then x (p + a + i) else y (p + b + i) := by
        funext j
        by_cases hjb : j < b
        · simp only [glue, if_pos hjb]
          exact hy (p + j) (by omega)
        · by_cases hjd : j - b < d
          · have e : p + j = p + b + (j - b) := by omega
            simp only [glue, if_neg hjb, if_pos hjd]
            rw [hy (p + j) (by omega), e, hwin']
          · have e : p + b + (j - b) = p + j := by omega
            simp only [glue, if_neg hjb, if_neg hjd, e]
      rw [h₁, h₂]
      exact hglue _
  · rintro ⟨w, ⟨hw, hwv⟩, hy, hwu⟩
    obtain ⟨hwin, hglue⟩ := relW_window hu hwu
    have hwin' : ∀ j, y (p + b + j) = w (p + a + j) := fun j => by
      have := hwin j
      simpa only [← Nat.add_assoc] using this
    have h₁ : glue a (fun j => w (p + j)) (fun i => x (p + a + i)) = fun j => x (p + j) := by
      funext j
      by_cases hja : j < a
      · simp only [glue, if_pos hja]
        exact hw (p + j) (by omega)
      · have e : p + a + (j - a) = p + j := by omega
        simp only [glue, if_neg hja, e]
    have hxu := hglue fun i => x (p + a + i)
    rw [h₁] at hxu
    refine ⟨glue p x (glue b (fun j => y (p + j)) fun i => x (p + a + i)),
      ⟨fun j hj => ?_, ?_⟩, fun j hj => ?_, ?_⟩
    · simp only [glue, if_pos hj]
    · have h₂ : (fun j => glue p x (glue b (fun j => y (p + j)) fun i => x (p + a + i))
          (p + j)) = glue b (fun j => y (p + j)) fun i => x (p + a + i) := by
        funext j
        have h : ¬ (p + j < p) := by omega
        simp only [glue, if_neg h, Nat.add_sub_cancel_left]
      rw [h₂]
      exact hxu
    · by_cases hjp : j < p
      · simp only [glue, if_pos hjp]
        rw [hy j hjp, hw j (by omega)]
      · by_cases hjb : j - p < b
        · have e : p + (j - p) = j := by omega
          simp only [glue, if_neg hjp, if_pos hjb, e]
        · have e : j = p + b + (j - p - b) := by omega
          simp only [glue, if_neg hjp, if_neg hjb]
          rw [e, hwin', hw _ (by omega)]
          congr 1
          omega
    · have h₂ : (fun j => glue p x (glue b (fun j => y (p + j)) fun i => x (p + a + i))
          (p + b + d + j)) = fun j => x (p + a + d + j) := by
        funext j
        have h : ¬ (p + b + d + j < p) := by omega
        have h' : ¬ (p + b + d + j - p < b) := by omega
        have e : p + a + (p + b + d + j - p - b) = p + a + d + j := by omega
        simp only [glue, if_neg h, if_neg h', e]
      have h₃ : (fun j => y (p + b + d + j)) = fun j => w (p + a + d + j) := by
        funext j
        have := hwin' (d + j)
        simpa only [← Nat.add_assoc] using this
      rw [h₂, h₃]
      exact hwv


/-- Nested caps, outermost first. -/
theorem caps_succ (p n : ℕ) :
    (caps p (n + 1) : List (Slice ι)) = Slice.cap p :: caps (p + 1) n := by
  unfold caps
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  exact congrArg _ (List.map_congr_left fun t _ => by
    show Slice.cap (p + (t + 1)) = Slice.cap (p + 1 + t)
    rw [Nat.add_right_comm p 1 t, Nat.add_assoc])

/-- Nested cups, outermost last. -/
theorem cups_succ (p n : ℕ) :
    (cups p (n + 1) : List (Slice ι)) = cups (p + 1) n ++ [Slice.cup p] := by
  unfold cups
  rw [List.range_succ_eq_map, List.reverse_cons, List.map_append, List.map_reverse, List.map_map,
    List.map_reverse]
  congr 2
  exact List.map_congr_left fun t _ => by
    show Slice.cup (p + (t + 1)) = Slice.cup (p + 1 + t)
    rw [Nat.add_right_comm p 1 t, Nat.add_assoc]

/-- Nested caps insert a block of `2 * n` labels that reads the same in both directions. -/
theorem relW_caps (p n : ℕ) (x y : ℕ → S) :
    relW X D (caps p n) x y ↔
      (∀ j, j < p → y j = x j) ∧ (∀ t, t < n → y (p + t) = y (p + 2 * n - 1 - t)) ∧
        ∀ j, p ≤ j → y (j + 2 * n) = x j := by
  induction n generalizing p x with
  | zero =>
    constructor
    · rintro rfl
      exact ⟨fun _ _ => rfl, fun t ht => absurd ht (Nat.not_lt_zero t), fun _ _ => rfl⟩
    · rintro ⟨h₁, -, h₃⟩
      funext j
      rcases Nat.lt_or_ge j p with hj | hj
      · exact (h₁ j hj).symm
      · exact (h₃ j hj).symm
  | succ n ih =>
    rw [caps_succ]
    constructor
    · rintro ⟨z, ⟨h₁, h₂, h₃⟩, hz⟩
      obtain ⟨k₁, k₂, k₃⟩ := (ih (p + 1) z).1 hz
      refine ⟨fun j hj => (k₁ j (by omega)).trans (h₂ j hj), fun t ht => ?_, fun j hj => ?_⟩
      · rcases t with _ | t
        · have e₁ := k₁ p (by omega)
          have e₂ := k₃ (p + 1) le_rfl
          rw [show p + 1 + 2 * n = p + 2 * (n + 1) - 1 - 0 by omega] at e₂
          rw [Nat.add_zero, e₁, h₁, ← e₂]
        · have e := k₂ t (by omega)
          rw [show p + 1 + t = p + (t + 1) by omega,
            show p + 1 + 2 * n - 1 - t = p + 2 * (n + 1) - 1 - (t + 1) by omega] at e
          exact e
      · have e := k₃ (j + 2) (by omega)
        rw [show j + 2 + 2 * n = j + 2 * (n + 1) by omega] at e
        exact e.trans (h₃ j hj)
    · rintro ⟨h₁, h₂, h₃⟩
      refine ⟨fun j => if j < p + 1 then y j else y (j + 2 * n),
        ⟨?_, fun j hj => ?_, fun j hj => ?_⟩,
        (ih (p + 1) _).2 ⟨fun j hj => ?_, fun t ht => ?_, fun j hj => ?_⟩⟩
      · have e := h₂ 0 (by omega)
        rw [Nat.add_zero, show p + 2 * (n + 1) - 1 - 0 = p + 1 + 2 * n by omega] at e
        have c₁ : p < p + 1 := by omega
        have c₂ : ¬ (p + 1 < p + 1) := by omega
        simp only [c₁, c₂, if_true, if_false]
        exact e
      · have c : j < p + 1 := by omega
        simp only [c, if_true]
        exact h₁ j hj
      · have c : ¬ (j + 2 < p + 1) := by omega
        simp only [c, if_false]
        rw [show j + 2 + 2 * n = j + 2 * (n + 1) by omega]
        exact h₃ j hj
      · simp only [hj, if_true]
      · have e := h₂ (t + 1) (by omega)
        rw [show p + (t + 1) = p + 1 + t by omega,
          show p + 2 * (n + 1) - 1 - (t + 1) = p + 1 + 2 * n - 1 - t by omega] at e
        exact e
      · have c : ¬ (j < p + 1) := by omega
        simp only [c, if_false]

/-- Nested cups remove a block of `2 * n` labels that reads the same in both directions. -/
theorem relW_cups (p n : ℕ) (x y : ℕ → S) :
    relW X D (cups p n) x y ↔
      (∀ j, j < p → y j = x j) ∧ (∀ t, t < n → x (p + t) = x (p + 2 * n - 1 - t)) ∧
        ∀ j, p ≤ j → y j = x (j + 2 * n) := by
  induction n generalizing p y with
  | zero =>
    constructor
    · rintro rfl
      exact ⟨fun _ _ => rfl, fun t ht => absurd ht (Nat.not_lt_zero t), fun _ _ => rfl⟩
    · rintro ⟨h₁, -, h₃⟩
      funext j
      rcases Nat.lt_or_ge j p with hj | hj
      · exact (h₁ j hj).symm
      · exact (h₃ j hj).symm
  | succ n ih =>
    rw [cups_succ, relW_append]
    constructor
    · rintro ⟨z, hz, y', ⟨h₁, h₂, h₃⟩, rfl⟩
      obtain ⟨k₁, k₂, k₃⟩ := (ih (p + 1) z).1 hz
      refine ⟨fun j hj => (h₂ j hj).trans (k₁ j (by omega)), fun t ht => ?_, fun j hj => ?_⟩
      · rcases t with _ | t
        · have e₁ := k₁ p (by omega)
          have e₂ := k₃ (p + 1) le_rfl
          rw [show p + 1 + 2 * n = p + 2 * (n + 1) - 1 - 0 by omega] at e₂
          rw [Nat.add_zero, ← e₁, h₁, e₂]
        · have e := k₂ t (by omega)
          rw [show p + 1 + t = p + (t + 1) by omega,
            show p + 1 + 2 * n - 1 - t = p + 2 * (n + 1) - 1 - (t + 1) by omega] at e
          exact e
      · have e := k₃ (j + 2) (by omega)
        rw [show j + 2 + 2 * n = j + 2 * (n + 1) by omega] at e
        exact (h₃ j hj).trans e
    · rintro ⟨h₁, h₂, h₃⟩
      refine ⟨fun j => if j < p + 1 then x j else x (j + 2 * n),
        (ih (p + 1) _).2 ⟨fun j hj => ?_, fun t ht => ?_, fun j hj => ?_⟩,
        y, ⟨?_, fun j hj => ?_, fun j hj => ?_⟩, rfl⟩
      · simp only [hj, if_true]
      · have e := h₂ (t + 1) (by omega)
        rw [show p + (t + 1) = p + 1 + t by omega,
          show p + 2 * (n + 1) - 1 - (t + 1) = p + 1 + 2 * n - 1 - t by omega] at e
        exact e
      · have c : ¬ (j < p + 1) := by omega
        simp only [c, if_false]
      · have e := h₂ 0 (by omega)
        rw [Nat.add_zero, show p + 2 * (n + 1) - 1 - 0 = p + 1 + 2 * n by omega] at e
        have c₁ : p < p + 1 := by omega
        have c₂ : ¬ (p + 1 < p + 1) := by omega
        simp only [c₁, c₂, if_true, if_false]
        exact e
      · have c : j < p + 1 := by omega
        simp only [c, if_true]
        exact h₁ j hj
      · have c : ¬ (j + 2 < p + 1) := by omega
        simp only [c, if_false]
        rw [show j + 2 + 2 * n = j + 2 * (n + 1) by omega]
        exact h₃ j hj


/-- The middle row of a full turn: it agrees with `z₁` before the place `q`, carries the first `b`
labels of `o` at the place `q`, and goes on with `z₁` from the place `q + a` on. -/
theorem exists_turn_row (q a b : ℕ) (z₁ o : ℕ → S) :
    ∃ z₂ : ℕ → S, (∀ j, j < q → z₂ j = z₁ j) ∧ (∀ t, t < b → z₂ (q + t) = o t) ∧
      ∀ j, z₂ (q + b + j) = z₁ (q + a + j) := by
  refine ⟨fun j => if j < q then z₁ j else if j < q + b then o (j - q) else z₁ (j - b + a),
    fun j hj => ?_, fun t ht => ?_, fun j => ?_⟩
  · dsimp only
    rw [if_pos hj]
  · dsimp only
    rw [if_neg (by omega), if_pos (by omega)]
    exact congrArg o (by omega)
  · dsimp only
    rw [if_neg (by omega), if_neg (by omega)]
    exact congrArg z₁ (by omega)

/-- A full turn to the left of a valid list of slices has the relation of the list itself. -/
theorem relW_turn_left {s : Bool} {a b : ℕ} {u : List (Slice ι)} (hu : Valid X s a u b)
    (p : ℕ) (x y : ℕ → S) :
    relW X D (caps p (a + b) ++ shiftW (p + (a + b)) u ++ cups (p + b) (a + b)) x y ↔
      relW X D (shiftW p u) x y := by
  constructor
  · intro h
    obtain ⟨z₂, h₁₂, hk⟩ := (relW_append _ _ _ _).1 h
    obtain ⟨z₁, hc, hs⟩ := (relW_append _ _ _ _).1 h₁₂
    obtain ⟨hc₁, hc₂, hc₃⟩ := (relW_caps _ _ _ _).1 hc
    obtain ⟨hs₁, hs₂⟩ := (relW_shiftW _ _ _ _).1 hs
    obtain ⟨hk₁, hk₂, hk₃⟩ := (relW_cups _ _ _ _).1 hk
    obtain ⟨hw, hg⟩ := relW_window hu hs₂
    have hw' : ∀ j, z₂ (p + (a + b) + (b + j)) = z₁ (p + (a + b) + (a + j)) := hw
    refine (relW_shiftW _ _ _ _).2 ⟨fun j hj => ?_, ?_⟩
    · rw [hk₁ j (by omega), hs₁ j (by omega), hc₁ j hj]
    · have e₁ : glue a (fun j => z₁ (p + (a + b) + j)) (fun j => x (p + a + j)) =
          fun j => x (p + j) := by
        funext j
        unfold glue
        split_ifs with h
        · calc z₁ (p + (a + b) + j)
              = z₁ (p + 2 * (a + b) - 1 - (b + (a - 1 - j))) := congrArg z₁ (by omega)
            _ = z₁ (p + (b + (a - 1 - j))) := (hc₂ _ (by omega)).symm
            _ = z₂ (p + (b + (a - 1 - j))) := (hs₁ _ (by omega)).symm
            _ = z₂ (p + b + (a - 1 - j)) := congrArg z₂ (by omega)
            _ = z₂ (p + b + 2 * (a + b) - 1 - (a - 1 - j)) := hk₂ _ (by omega)
            _ = z₂ (p + (a + b) + (b + (b + j))) := congrArg z₂ (by omega)
            _ = z₁ (p + (a + b) + (a + (b + j))) := hw' _
            _ = z₁ (p + j + 2 * (a + b)) := congrArg z₁ (by omega)
            _ = x (p + j) := hc₃ _ (by omega)
        · exact congrArg x (by omega)
      have e₂ : glue b (fun j => z₂ (p + (a + b) + j)) (fun j => x (p + a + j)) =
          fun j => y (p + j) := by
        funext j
        unfold glue
        split_ifs with h
        · calc z₂ (p + (a + b) + j) = z₂ (p + b + (a + j)) := congrArg z₂ (by omega)
            _ = z₂ (p + b + 2 * (a + b) - 1 - (a + j)) := hk₂ _ (by omega)
            _ = z₂ (p + (a + b) + (b + (b - 1 - j))) := congrArg z₂ (by omega)
            _ = z₁ (p + (a + b) + (a + (b - 1 - j))) := hw' _
            _ = z₁ (p + 2 * (a + b) - 1 - j) := congrArg z₁ (by omega)
            _ = z₁ (p + j) := (hc₂ _ (by omega)).symm
            _ = z₂ (p + j) := (hs₁ _ (by omega)).symm
            _ = y (p + j) := (hk₁ _ (by omega)).symm
        · calc x (p + a + (j - b))
              = z₁ (p + a + (j - b) + 2 * (a + b)) := (hc₃ _ (by omega)).symm
            _ = z₁ (p + (a + b) + (a + (a + j))) := congrArg z₁ (by omega)
            _ = z₂ (p + (a + b) + (b + (a + j))) := (hw' _).symm
            _ = z₂ (p + j + 2 * (a + b)) := congrArg z₂ (by omega)
            _ = y (p + j) := (hk₃ _ (by omega)).symm
      have key := hg (fun j => x (p + a + j))
      rw [e₁, e₂] at key
      exact key
  · intro h
    obtain ⟨h₀, hr⟩ := (relW_shiftW _ _ _ _).1 h
    obtain ⟨hw, hg⟩ := relW_window hu hr
    have hw' : ∀ j, y (p + (b + j)) = x (p + (a + j)) := hw
    obtain ⟨z₁, hz₁a, hz₁b, hz₁c, hz₁d, hz₁e, hz₁f⟩ : ∃ z₁ : ℕ → S,
        (∀ j, j < p → z₁ j = x j) ∧ (∀ t, t < b → z₁ (p + t) = y (p + t)) ∧
        (∀ t, t < a → z₁ (p + b + t) = x (p + a - 1 - t)) ∧
        (∀ t, t < a → z₁ (p + (a + b) + t) = x (p + t)) ∧
        (∀ t, t < b → z₁ (p + (a + b) + a + t) = y (p + b - 1 - t)) ∧
        ∀ j, z₁ (p + 2 * (a + b) + j) = x (p + j) := by
      refine ⟨fun j => if j < p then x j else if j < p + b then y j
        else if j < p + (a + b) then x (p + a - 1 - (j - (p + b)))
        else if j < p + (a + b) + a then x (j - (a + b))
        else if j < p + 2 * (a + b) then y (p + b - 1 - (j - (p + (a + b) + a)))
        else x (j - 2 * (a + b)), fun j hj => ?_, fun t ht => ?_, fun t ht => ?_,
        fun t ht => ?_, fun t ht => ?_, fun j => ?_⟩
      · dsimp only
        rw [if_pos hj]
      · dsimp only
        rw [if_neg (by omega), if_pos (by omega)]
      · dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        exact congrArg x (by omega)
      · dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        exact congrArg x (by omega)
      · dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_pos (by omega)]
        exact congrArg y (by omega)
      · dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega)]
        exact congrArg x (by omega)
    obtain ⟨z₂, hz₂a, hz₂b, hz₂c⟩ := exists_turn_row (p + (a + b)) a b z₁ fun t => y (p + t)
    refine (relW_append _ _ _ _).2 ⟨z₂, (relW_append _ _ _ _).2 ⟨z₁,
      (relW_caps _ _ _ _).2 ⟨hz₁a, fun t ht => ?_, fun j hj => ?_⟩,
      (relW_shiftW _ _ _ _).2 ⟨hz₂a, ?_⟩⟩, (relW_cups _ _ _ _).2
      ⟨fun j hj => ?_, fun t ht => ?_, fun j hj => ?_⟩⟩
    · rcases Nat.lt_or_ge t b with h | h
      · calc z₁ (p + t) = y (p + t) := hz₁b t h
          _ = y (p + b - 1 - (b - 1 - t)) := congrArg y (by omega)
          _ = z₁ (p + (a + b) + a + (b - 1 - t)) := (hz₁e _ (by omega)).symm
          _ = z₁ (p + 2 * (a + b) - 1 - t) := congrArg z₁ (by omega)
      · calc z₁ (p + t) = z₁ (p + b + (t - b)) := congrArg z₁ (by omega)
          _ = x (p + a - 1 - (t - b)) := hz₁c _ (by omega)
          _ = x (p + (a + b - 1 - t)) := congrArg x (by omega)
          _ = z₁ (p + (a + b) + (a + b - 1 - t)) := (hz₁d _ (by omega)).symm
          _ = z₁ (p + 2 * (a + b) - 1 - t) := congrArg z₁ (by omega)
    · calc z₁ (j + 2 * (a + b)) = z₁ (p + 2 * (a + b) + (j - p)) := congrArg z₁ (by omega)
        _ = x (p + (j - p)) := hz₁f _
        _ = x j := congrArg x (by omega)
    · have e₁ : glue a (fun j => x (p + j)) (fun j => z₁ (p + (a + b) + a + j)) =
          fun j => z₁ (p + (a + b) + j) := by
        funext j
        unfold glue
        split_ifs with h
        · exact (hz₁d j h).symm
        · exact congrArg z₁ (by omega)
      have e₂ : glue b (fun j => y (p + j)) (fun j => z₁ (p + (a + b) + a + j)) =
          fun j => z₂ (p + (a + b) + j) := by
        funext j
        unfold glue
        split_ifs with h
        · exact (hz₂b j h).symm
        · calc z₁ (p + (a + b) + a + (j - b)) = z₂ (p + (a + b) + b + (j - b)) := (hz₂c _).symm
            _ = z₂ (p + (a + b) + j) := congrArg z₂ (by omega)
      have key := hg (fun j => z₁ (p + (a + b) + a + j))
      rw [e₁, e₂] at key
      exact key
    · rcases Nat.lt_or_ge j p with h | h
      · calc y j = x j := h₀ j h
          _ = z₁ j := (hz₁a j h).symm
          _ = z₂ j := (hz₂a j (by omega)).symm
      · calc y j = y (p + (j - p)) := congrArg y (by omega)
          _ = z₁ (p + (j - p)) := (hz₁b _ (by omega)).symm
          _ = z₁ j := congrArg z₁ (by omega)
          _ = z₂ j := (hz₂a j (by omega)).symm
    · rcases Nat.lt_or_ge t a with h | h
      · calc z₂ (p + b + t) = z₁ (p + b + t) := hz₂a _ (by omega)
          _ = x (p + a - 1 - t) := hz₁c t h
          _ = x (p + (a - 1 - t)) := congrArg x (by omega)
          _ = z₁ (p + 2 * (a + b) + (a - 1 - t)) := (hz₁f _).symm
          _ = z₁ (p + (a + b) + a + (a + b - 1 - t)) := congrArg z₁ (by omega)
          _ = z₂ (p + (a + b) + b + (a + b - 1 - t)) := (hz₂c _).symm
          _ = z₂ (p + b + 2 * (a + b) - 1 - t) := congrArg z₂ (by omega)
      · calc z₂ (p + b + t) = z₂ (p + (a + b) + (t - a)) := congrArg z₂ (by omega)
          _ = y (p + (t - a)) := hz₂b _ (by omega)
          _ = y (p + b - 1 - (a + b - 1 - t)) := congrArg y (by omega)
          _ = z₁ (p + (a + b) + a + (a + b - 1 - t)) := (hz₁e _ (by omega)).symm
          _ = z₂ (p + (a + b) + b + (a + b - 1 - t)) := (hz₂c _).symm
          _ = z₂ (p + b + 2 * (a + b) - 1 - t) := congrArg z₂ (by omega)
    · calc y j = y (p + (b + (j - (p + b)))) := congrArg y (by omega)
        _ = x (p + (a + (j - (p + b)))) := hw' _
        _ = z₁ (p + 2 * (a + b) + (a + (j - (p + b)))) := (hz₁f _).symm
        _ = z₁ (p + (a + b) + a + (j - (p + b) + (a + b))) := congrArg z₁ (by omega)
        _ = z₂ (p + (a + b) + b + (j - (p + b) + (a + b))) := (hz₂c _).symm
        _ = z₂ (j + 2 * (a + b)) := congrArg z₂ (by omega)

/-- A full turn to the right of a valid list of slices has the relation of the list itself. -/
theorem relW_turn_right {s : Bool} {a b : ℕ} {u : List (Slice ι)} (hu : Valid X s a u b)
    (p : ℕ) (x y : ℕ → S) :
    relW X D (caps (p + a) (a + b) ++ shiftW (p + (a + b)) u ++ cups p (a + b)) x y ↔
      relW X D (shiftW p u) x y := by
  constructor
  · intro h
    obtain ⟨z₂, h₁₂, hk⟩ := (relW_append _ _ _ _).1 h
    obtain ⟨z₁, hc, hs⟩ := (relW_append _ _ _ _).1 h₁₂
    obtain ⟨hc₁, hc₂, hc₃⟩ := (relW_caps _ _ _ _).1 hc
    obtain ⟨hs₁, hs₂⟩ := (relW_shiftW _ _ _ _).1 hs
    obtain ⟨hk₁, hk₂, hk₃⟩ := (relW_cups _ _ _ _).1 hk
    obtain ⟨hw, hg⟩ := relW_window hu hs₂
    have hw' : ∀ j, z₂ (p + (a + b) + (b + j)) = z₁ (p + (a + b) + (a + j)) := hw
    refine (relW_shiftW _ _ _ _).2 ⟨fun j hj => ?_, ?_⟩
    · rw [hk₁ j hj, hs₁ j (by omega), hc₁ j (by omega)]
    · have e₁ : glue a (fun j => z₁ (p + (a + b) + j)) (fun j => x (p + a + j)) =
          fun j => x (p + j) := by
        funext j
        unfold glue
        split_ifs with h
        · calc z₁ (p + (a + b) + j) = z₁ (p + a + (b + j)) := congrArg z₁ (by omega)
            _ = z₁ (p + a + 2 * (a + b) - 1 - (b + j)) := hc₂ _ (by omega)
            _ = z₁ (p + (a + b) + (a + (a - 1 - j))) := congrArg z₁ (by omega)
            _ = z₂ (p + (a + b) + (b + (a - 1 - j))) := (hw' _).symm
            _ = z₂ (p + 2 * (a + b) - 1 - j) := congrArg z₂ (by omega)
            _ = z₂ (p + j) := (hk₂ _ (by omega)).symm
            _ = z₁ (p + j) := hs₁ _ (by omega)
            _ = x (p + j) := hc₁ _ (by omega)
        · exact congrArg x (by omega)
      have e₂ : glue b (fun j => z₂ (p + (a + b) + j)) (fun j => x (p + a + j)) =
          fun j => y (p + j) := by
        funext j
        unfold glue
        split_ifs with h
        · calc z₂ (p + (a + b) + j)
              = z₂ (p + 2 * (a + b) - 1 - (a + b - 1 - j)) := congrArg z₂ (by omega)
            _ = z₂ (p + (a + b - 1 - j)) := (hk₂ _ (by omega)).symm
            _ = z₁ (p + (a + b - 1 - j)) := hs₁ _ (by omega)
            _ = z₁ (p + a + (b - 1 - j)) := congrArg z₁ (by omega)
            _ = z₁ (p + a + 2 * (a + b) - 1 - (b - 1 - j)) := hc₂ _ (by omega)
            _ = z₁ (p + (a + b) + (a + (a + j))) := congrArg z₁ (by omega)
            _ = z₂ (p + (a + b) + (b + (a + j))) := (hw' _).symm
            _ = z₂ (p + j + 2 * (a + b)) := congrArg z₂ (by omega)
            _ = y (p + j) := (hk₃ _ (by omega)).symm
        · calc x (p + a + (j - b))
              = z₁ (p + a + (j - b) + 2 * (a + b)) := (hc₃ _ (by omega)).symm
            _ = z₁ (p + (a + b) + (a + (a + j))) := congrArg z₁ (by omega)
            _ = z₂ (p + (a + b) + (b + (a + j))) := (hw' _).symm
            _ = z₂ (p + j + 2 * (a + b)) := congrArg z₂ (by omega)
            _ = y (p + j) := (hk₃ _ (by omega)).symm
      have key := hg (fun j => x (p + a + j))
      rw [e₁, e₂] at key
      exact key
  · intro h
    obtain ⟨h₀, hr⟩ := (relW_shiftW _ _ _ _).1 h
    obtain ⟨hw, hg⟩ := relW_window hu hr
    have hw' : ∀ j, y (p + (b + j)) = x (p + (a + j)) := hw
    obtain ⟨z₁, hz₁a, hz₁b, hz₁c, hz₁d, hz₁e, hz₁f⟩ : ∃ z₁ : ℕ → S,
        (∀ j, j < p + a → z₁ j = x j) ∧ (∀ t, t < b → z₁ (p + a + t) = y (p + b - 1 - t)) ∧
        (∀ t, t < a → z₁ (p + (a + b) + t) = x (p + t)) ∧
        (∀ t, t < a → z₁ (p + (a + b) + a + t) = x (p + a - 1 - t)) ∧
        (∀ t, t < b → z₁ (p + (a + b) + 2 * a + t) = y (p + t)) ∧
        ∀ j, z₁ (p + a + 2 * (a + b) + j) = x (p + a + j) := by
      refine ⟨fun j => if j < p + a then x j
        else if j < p + (a + b) then y (p + b - 1 - (j - (p + a)))
        else if j < p + (a + b) + a then x (j - (a + b))
        else if j < p + (a + b) + 2 * a then x (p + a - 1 - (j - (p + (a + b) + a)))
        else if j < p + a + 2 * (a + b) then y (j - (a + b) - 2 * a)
        else x (j - 2 * (a + b)), fun j hj => ?_, fun t ht => ?_, fun t ht => ?_,
        fun t ht => ?_, fun t ht => ?_, fun j => ?_⟩
      · dsimp only
        rw [if_pos hj]
      · dsimp only
        rw [if_neg (by omega), if_pos (by omega)]
        exact congrArg y (by omega)
      · dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        exact congrArg x (by omega)
      · dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        exact congrArg x (by omega)
      · dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_pos (by omega)]
        exact congrArg y (by omega)
      · dsimp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega)]
        exact congrArg x (by omega)
    obtain ⟨z₂, hz₂a, hz₂b, hz₂c⟩ := exists_turn_row (p + (a + b)) a b z₁ fun t => y (p + t)
    refine (relW_append _ _ _ _).2 ⟨z₂, (relW_append _ _ _ _).2 ⟨z₁,
      (relW_caps _ _ _ _).2 ⟨hz₁a, fun t ht => ?_, fun j hj => ?_⟩,
      (relW_shiftW _ _ _ _).2 ⟨hz₂a, ?_⟩⟩, (relW_cups _ _ _ _).2
      ⟨fun j hj => ?_, fun t ht => ?_, fun j hj => ?_⟩⟩
    · rcases Nat.lt_or_ge t b with h | h
      · calc z₁ (p + a + t) = y (p + b - 1 - t) := hz₁b t h
          _ = y (p + (b - 1 - t)) := congrArg y (by omega)
          _ = z₁ (p + (a + b) + 2 * a + (b - 1 - t)) := (hz₁e _ (by omega)).symm
          _ = z₁ (p + a + 2 * (a + b) - 1 - t) := congrArg z₁ (by omega)
      · calc z₁ (p + a + t) = z₁ (p + (a + b) + (t - b)) := congrArg z₁ (by omega)
          _ = x (p + (t - b)) := hz₁c _ (by omega)
          _ = x (p + a - 1 - (a + b - 1 - t)) := congrArg x (by omega)
          _ = z₁ (p + (a + b) + a + (a + b - 1 - t)) := (hz₁d _ (by omega)).symm
          _ = z₁ (p + a + 2 * (a + b) - 1 - t) := congrArg z₁ (by omega)
    · calc z₁ (j + 2 * (a + b))
          = z₁ (p + a + 2 * (a + b) + (j - (p + a))) := congrArg z₁ (by omega)
        _ = x (p + a + (j - (p + a))) := hz₁f _
        _ = x j := congrArg x (by omega)
    · have e₁ : glue a (fun j => x (p + j)) (fun j => z₁ (p + (a + b) + a + j)) =
          fun j => z₁ (p + (a + b) + j) := by
        funext j
        unfold glue
        split_ifs with h
        · exact (hz₁c j h).symm
        · exact congrArg z₁ (by omega)
      have e₂ : glue b (fun j => y (p + j)) (fun j => z₁ (p + (a + b) + a + j)) =
          fun j => z₂ (p + (a + b) + j) := by
        funext j
        unfold glue
        split_ifs with h
        · exact (hz₂b j h).symm
        · calc z₁ (p + (a + b) + a + (j - b)) = z₂ (p + (a + b) + b + (j - b)) := (hz₂c _).symm
            _ = z₂ (p + (a + b) + j) := congrArg z₂ (by omega)
      have key := hg (fun j => z₁ (p + (a + b) + a + j))
      rw [e₁, e₂] at key
      exact key
    · calc y j = x j := h₀ j hj
        _ = z₁ j := (hz₁a j (by omega)).symm
        _ = z₂ j := (hz₂a j (by omega)).symm
    · rcases Nat.lt_or_ge t a with h | h
      · calc z₂ (p + t) = z₁ (p + t) := hz₂a _ (by omega)
          _ = x (p + t) := hz₁a _ (by omega)
          _ = x (p + a - 1 - (a - 1 - t)) := congrArg x (by omega)
          _ = z₁ (p + (a + b) + a + (a - 1 - t)) := (hz₁d _ (by omega)).symm
          _ = z₂ (p + (a + b) + b + (a - 1 - t)) := (hz₂c _).symm
          _ = z₂ (p + 2 * (a + b) - 1 - t) := congrArg z₂ (by omega)
      · calc z₂ (p + t) = z₁ (p + t) := hz₂a _ (by omega)
          _ = z₁ (p + a + (t - a)) := congrArg z₁ (by omega)
          _ = y (p + b - 1 - (t - a)) := hz₁b _ (by omega)
          _ = y (p + (a + b - 1 - t)) := congrArg y (by omega)
          _ = z₂ (p + (a + b) + (a + b - 1 - t)) := (hz₂b _ (by omega)).symm
          _ = z₂ (p + 2 * (a + b) - 1 - t) := congrArg z₂ (by omega)
    · rcases Nat.lt_or_ge j (p + b) with h | h
      · calc y j = y (p + (j - p)) := congrArg y (by omega)
          _ = z₁ (p + (a + b) + 2 * a + (j - p)) := (hz₁e _ (by omega)).symm
          _ = z₁ (p + (a + b) + a + (a + (j - p))) := congrArg z₁ (by omega)
          _ = z₂ (p + (a + b) + b + (a + (j - p))) := (hz₂c _).symm
          _ = z₂ (j + 2 * (a + b)) := congrArg z₂ (by omega)
      · calc y j = y (p + (b + (j - (p + b)))) := congrArg y (by omega)
          _ = x (p + (a + (j - (p + b)))) := hw' _
          _ = x (p + a + (j - (p + b))) := congrArg x (by omega)
          _ = z₁ (p + a + 2 * (a + b) + (j - (p + b))) := (hz₁f _).symm
          _ = z₁ (p + (a + b) + a + (a + (j - p))) := congrArg z₁ (by omega)
          _ = z₂ (p + (a + b) + b + (a + (j - p))) := (hz₂c _).symm
          _ = z₂ (j + 2 * (a + b)) := congrArg z₂ (by omega)


theorem relW_zigzag {l : List (Slice ι)} (h : Zigzag l) (x y : ℕ → S) :
    relW X D l x y ↔ x = y := by
  obtain ⟨p, rfl | rfl⟩ := h
  · constructor
    · rintro ⟨z, ⟨h₁, h₂, h₃⟩, z', ⟨h₄, h₅, h₆⟩, rfl⟩
      funext j
      rcases Nat.lt_trichotomy j p with hj | rfl | hj
      · rw [← h₂ j hj, h₅ j (by omega)]
      · rw [← h₃ j le_rfl, ← h₄, h₅ j (by omega), h₁]
      · rw [← h₃ j hj.le, h₆ j (by omega)]
    · rintro rfl
      refine ⟨fun j => if j < p then x j else if j < p + 2 then x p else x (j - 2),
        ⟨?_, ?_, ?_⟩, x, ⟨?_, ?_, ?_⟩, rfl⟩
      · simp
      · intro j hj
        simp [hj]
      · intro j hj
        have h₁ : ¬ (j + 2 < p) := by omega
        have h₂ : ¬ (j + 2 < p + 2) := by omega
        simp [h₁, h₂]
      · have h₁ : ¬ (p + 1 < p) := by omega
        have h₂ : ¬ (p + 1 + 1 < p) := by omega
        simp [h₁, h₂]
      · intro j hj
        by_cases h : j < p
        · simp [h]
        · have : j = p := by omega
          simp [this]
      · intro j hj
        have h₁ : ¬ (j + 2 < p) := by omega
        have h₂ : ¬ (j + 2 < p + 2) := by omega
        simp [h₁, h₂]
  · constructor
    · rintro ⟨z, ⟨h₁, h₂, h₃⟩, z', ⟨h₄, h₅, h₆⟩, rfl⟩
      funext j
      rcases Nat.lt_trichotomy j p with hj | rfl | hj
      · rw [← h₂ j (by omega), h₅ j hj]
      · rw [h₆ j le_rfl, ← h₁, ← h₄, h₂ j (by omega)]
      · rw [h₆ j hj.le, h₃ j (by omega)]
    · rintro rfl
      refine ⟨fun j => if j < p + 1 then x j else if j < p + 3 then x p else x (j - 2),
        ⟨?_, ?_, ?_⟩, x, ⟨?_, ?_, ?_⟩, rfl⟩
      · have h₁ : ¬ (p + 1 + 1 < p + 1) := by omega
        simp [h₁]
      · intro j hj
        simp [hj]
      · intro j hj
        have h₁ : ¬ (j + 2 < p + 1) := by omega
        have h₂ : ¬ (j + 2 < p + 3) := by omega
        simp [h₁, h₂]
      · simp
      · intro j hj
        have h₁ : j < p + 1 := by omega
        simp [h₁]
      · intro j hj
        have h₁ : ¬ (j + 2 < p + 1) := by omega
        by_cases h : j = p
        · simp [h]
        · have h₂ : ¬ (j + 2 < p + 3) := by omega
          simp [h₁, h₂]

/-- A move does not change the relation between the rows above and below. -/
theorem relW_iff_of_step (D : ι → List S → List S → Prop) {w w' : List (Slice ι)}
    (h : Step X w w') (x y : ℕ → S) : relW X D w x y ↔ relW X D w' x y := by
  obtain ⟨c, c', l, l', rfl, rfl, h⟩ := h
  have key : ∀ x y, relW X D l x y ↔ relW X D l' x y := by
    rcases h with ⟨hz, rfl⟩ | ⟨s, s', a, b, a', b', p, d, u, v, hu, hv, rfl, rfl⟩ |
      ⟨s, a, b, p, u, hu, rfl, rfl | rfl⟩
    · exact fun x y => relW_zigzag hz x y
    · exact relW_exchange hu v p d
    · exact fun x y => (relW_turn_left hu p x y).symm
    · exact fun x y => (relW_turn_right hu p x y).symm
  simp only [relW_append, key]

/-- The relation between the rows of labels above and below that a tangle induces, when the disc
`i` relates the labels of its upper points to the labels of its lower points by `D i`. -/
def Tangle.rel {X : ι → Colour} {Y : Colour} (D : ι → List S → List S → Prop) :
    Tangle X Y → (ℕ → S) → (ℕ → S) → Prop :=
  Quot.lift (fun w => relW X D w.1) fun _ _ h =>
    funext fun x => funext fun y => propext (relW_iff_of_step D h x y)

end Rows

/-! ### Composites of explicit tangles -/

/-- The multiplication tangle composed with itself at its first disc is the triple product. -/
theorem compAt_mult_mult_zero :
    ∃ (T S : Tangle ![some 2, some 2] (some 2))
      (R : Tangle (spliceColours ![some 2, some 2] 0 ![some 2, some 2]) (some 2)),
      Tangle.ofWord? ![some 2, some 2] (some 2) [Slice.disc 0 0, Slice.disc 0 1] = some T ∧
      Tangle.ofWord? ![some 2, some 2] (some 2) [Slice.disc 0 0, Slice.disc 0 1] = some S ∧
      Tangle.ofWord? (spliceColours ![some 2, some 2] 0 ![some 2, some 2]) (some 2)
        [Slice.disc 0 0, Slice.disc 0 1, Slice.disc 0 2] = some R ∧
      T.compAt 0 S = R := by
  have hT : IsPicture ![some 2, some 2] (some 2) [Slice.disc 0 0, Slice.disc 0 1] := by decide
  have hR : IsPicture (spliceColours ![some 2, some 2] 0 ![some 2, some 2]) (some 2)
      [Slice.disc 0 0, Slice.disc 0 1, Slice.disc 0 2] := by decide
  exact ⟨_, _, _, Tangle.ofWord?_eq_some hT, Tangle.ofWord?_eq_some hT,
    Tangle.ofWord?_eq_some hR, rfl⟩

/-- The multiplication tangle composed with itself at its second disc is the triple product, with
the same numbering: multiplication is associative. -/
theorem compAt_mult_mult_one :
    ∃ (T S : Tangle ![some 2, some 2] (some 2))
      (R : Tangle (spliceColours ![some 2, some 2] 1 ![some 2, some 2]) (some 2)),
      Tangle.ofWord? ![some 2, some 2] (some 2) [Slice.disc 0 0, Slice.disc 0 1] = some T ∧
      Tangle.ofWord? ![some 2, some 2] (some 2) [Slice.disc 0 0, Slice.disc 0 1] = some S ∧
      Tangle.ofWord? (spliceColours ![some 2, some 2] 1 ![some 2, some 2]) (some 2)
        [Slice.disc 0 0, Slice.disc 0 1, Slice.disc 0 2] = some R ∧
      T.compAt 1 S = R := by
  have hT : IsPicture ![some 2, some 2] (some 2) [Slice.disc 0 0, Slice.disc 0 1] := by decide
  have hR : IsPicture (spliceColours ![some 2, some 2] 1 ![some 2, some 2]) (some 2)
      [Slice.disc 0 0, Slice.disc 0 1, Slice.disc 0 2] := by decide
  exact ⟨_, _, _, Tangle.ofWord?_eq_some hT, Tangle.ofWord?_eq_some hT,
    Tangle.ofWord?_eq_some hR, rfl⟩

/-- The numbering and the colours of a composite: the tangle `T` has the discs `0`, `1`, `2` with
`4`, `2` and `0` marked points, the tangle `S` has a black disc `0` without marked points and a
disc `1` with `2` marked points, which lies above the disc `0`.  In `T ∘₁ S` the disc `0` of `T`
keeps its number, the discs of `S` get the numbers `1` and `2` and the last disc of `T` the
number `3`. -/
theorem compAt_numbering :
    ∃ (T : Tangle ![some 2, some 1, some 0] (some 2)) (S : Tangle ![none, some 1] (some 1))
      (R : Tangle (spliceColours ![some 2, some 1, some 0] 1 ![none, some 1]) (some 2)),
      Tangle.ofWord? ![some 2, some 1, some 0] (some 2)
        [Slice.disc 0 0, Slice.disc 0 1, Slice.disc 2 2] = some T ∧
      Tangle.ofWord? ![none, some 1] (some 1) [Slice.disc 0 1, Slice.disc 1 0] = some S ∧
      Tangle.ofWord? (spliceColours ![some 2, some 1, some 0] 1 ![none, some 1]) (some 2)
        [Slice.disc 0 0, Slice.disc 0 2, Slice.disc 1 1, Slice.disc 2 3] = some R ∧
      T.compAt 1 S = R ∧
      spliceColours ![some 2, some 1, some 0] 1 ![none, some 1] =
        ![some 2, none, some 1, some 0] := by
  have hT : IsPicture ![some 2, some 1, some 0] (some 2)
      [Slice.disc 0 0, Slice.disc 0 1, Slice.disc 2 2] := by decide
  have hS : IsPicture ![none, some 1] (some 1) [Slice.disc 0 1, Slice.disc 1 0] := by decide
  have hR : IsPicture (spliceColours ![some 2, some 1, some 0] 1 ![none, some 1]) (some 2)
      [Slice.disc 0 0, Slice.disc 0 2, Slice.disc 1 1, Slice.disc 2 3] := by decide
  exact ⟨_, _, _, Tangle.ofWord?_eq_some hT, Tangle.ofWord?_eq_some hS,
    Tangle.ofWord?_eq_some hR, rfl, by decide⟩

/-- The numbering when the first disc is filled: the tangle `T` is a string through the disc `0`
with a white disc `1` without marked points on its left, the tangle `S` is a string with a black
disc on its right.  In `T ∘₀ S` the disc of `S` gets the number `0` and the white disc of `T` the
number `1`. -/
theorem compAt_numbering_zero :
    ∃ (T : Tangle ![some 1, some 0] (some 1)) (S : Tangle ![none] (some 1))
      (R : Tangle (spliceColours ![some 1, some 0] 0 ![none]) (some 1)),
      Tangle.ofWord? ![some 1, some 0] (some 1) [Slice.disc 0 0, Slice.disc 0 1] = some T ∧
      Tangle.ofWord? ![none] (some 1) [Slice.disc 1 0] = some S ∧
      Tangle.ofWord? (spliceColours ![some 1, some 0] 0 ![none]) (some 1)
        [Slice.disc 1 0, Slice.disc 0 1] = some R ∧
      T.compAt 0 S = R := by
  have hT : IsPicture ![some 1, some 0] (some 1) [Slice.disc 0 0, Slice.disc 0 1] := by decide
  have hS : IsPicture ![none] (some 1) [Slice.disc 1 0] := by decide
  have hR : IsPicture (spliceColours ![some 1, some 0] 0 ![none]) (some 1)
      [Slice.disc 1 0, Slice.disc 0 1] := by decide
  exact ⟨_, _, _, Tangle.ofWord?_eq_some hT, Tangle.ofWord?_eq_some hS,
    Tangle.ofWord?_eq_some hR, rfl⟩

/-- Capping off the Jones projection: the tangle that closes the right string of a disc with four
marked points, composed with the cup over a cap, is a single string; two zigzags are removed. -/
theorem compAt_cap_jones :
    ∃ (T : Tangle ![some 2] (some 1)) (S : Tangle ![] (some 2))
      (R : Tangle (spliceColours ![some 2] 0 ![]) (some 1)),
      Tangle.ofWord? ![some 2] (some 1) [Slice.cap 1, Slice.disc 0 0, Slice.cup 1] = some T ∧
      Tangle.ofWord? ![] (some 2) [Slice.cup 0, Slice.cap 0] = some S ∧
      Tangle.ofWord? (spliceColours ![some 2] 0 ![]) (some 1) [] = some R ∧
      T.compAt 0 S = R := by
  have hT : IsPicture ![some 2] (some 1) [Slice.cap 1, Slice.disc 0 0, Slice.cup 1] := by decide
  have hS : IsPicture ![] (some 2) [Slice.cup 0, Slice.cap 0] := by decide
  have hR : IsPicture (spliceColours ![some 2] 0 ![]) (some 1) [] := by decide
  have h₁ : IsPicture (spliceColours ![some 2] 0 ![]) (some 1) [Slice.cap 0, Slice.cup 1] := by
    decide
  refine ⟨_, _, _, Tangle.ofWord?_eq_some hT, Tangle.ofWord?_eq_some hS,
    Tangle.ofWord?_eq_some hR, ?_⟩
  refine Eq.trans (Tangle.sound (isPicture_spliceWord hT hS) h₁ ⟨[], [Slice.cap 0, Slice.cup 1],
    [Slice.cap 1, Slice.cup 0], [], rfl, rfl, Or.inl ⟨⟨0, Or.inr rfl⟩, rfl⟩⟩) ?_
  exact Tangle.sound h₁ hR ⟨[], [], [Slice.cap 0, Slice.cup 1], [], rfl, rfl,
    Or.inl ⟨⟨0, Or.inl rfl⟩, rfl⟩⟩

/-- Capping off the identity: the same tangle composed with two parallel strings is a string with
a closed string on its right, and this is not the single string. -/
theorem compAt_cap_one :
    ∃ (T : Tangle ![some 2] (some 1)) (S : Tangle ![] (some 2))
      (R R' : Tangle (spliceColours ![some 2] 0 ![]) (some 1)),
      Tangle.ofWord? ![some 2] (some 1) [Slice.cap 1, Slice.disc 0 0, Slice.cup 1] = some T ∧
      Tangle.ofWord? ![] (some 2) [] = some S ∧
      Tangle.ofWord? (spliceColours ![some 2] 0 ![]) (some 1) [Slice.cap 1, Slice.cup 1] =
        some R ∧
      Tangle.ofWord? (spliceColours ![some 2] 0 ![]) (some 1) [] = some R' ∧
      T.compAt 0 S = R ∧ T.compAt 0 S ≠ R' := by
  have hT : IsPicture ![some 2] (some 1) [Slice.cap 1, Slice.disc 0 0, Slice.cup 1] := by decide
  have hS : IsPicture ![] (some 2) [] := by decide
  have hR : IsPicture (spliceColours ![some 2] 0 ![]) (some 1) [Slice.cap 1, Slice.cup 1] := by
    decide
  have hR' : IsPicture (spliceColours ![some 2] 0 ![]) (some 1) [] := by decide
  refine ⟨_, _, _, _, Tangle.ofWord?_eq_some hT, Tangle.ofWord?_eq_some hS,
    Tangle.ofWord?_eq_some hR, Tangle.ofWord?_eq_some hR', rfl, fun h => ?_⟩
  have : turning (spliceWord 0 [Slice.cap 1, Slice.disc 0 0, Slice.cup 1]
      ([] : List (Slice (Fin 0)))) = turning ([] : List (Slice (Fin (0 + 0)))) :=
    congrArg Tangle.turning h
  revert this
  decide

/-- Composition at a black disc without marked points: the tangle is a closed string around a
black disc.  Filled with a closed string in a black region it becomes two nested closed strings,
filled with the empty black tangle it becomes one closed string, and these differ.  A white disc
cannot take the place of the black one. -/
theorem compAt_black_disc :
    ∃ (T : Tangle ![none] (some 0)) (L E : Tangle ![] none)
      (R₂ R₁ : Tangle (spliceColours ![none] 0 ![]) (some 0)),
      Tangle.ofWord? ![none] (some 0) [Slice.cap 0, Slice.disc 1 0, Slice.cup 0] = some T ∧
      Tangle.ofWord? ![] none [Slice.cap 0, Slice.cup 0] = some L ∧
      Tangle.ofWord? ![] none [] = some E ∧
      Tangle.ofWord? (spliceColours ![none] 0 ![]) (some 0)
        [Slice.cap 0, Slice.cap 1, Slice.cup 1, Slice.cup 0] = some R₂ ∧
      Tangle.ofWord? (spliceColours ![none] 0 ![]) (some 0) [Slice.cap 0, Slice.cup 0] =
        some R₁ ∧
      T.compAt 0 L = R₂ ∧ T.compAt 0 E = R₁ ∧ R₂ ≠ R₁ ∧
      Tangle.ofWord? ![some 0] (some 0) [Slice.cap 0, Slice.disc 1 0, Slice.cup 0] = none := by
  have hT : IsPicture ![none] (some 0) [Slice.cap 0, Slice.disc 1 0, Slice.cup 0] := by decide
  have hL : IsPicture ![] none [Slice.cap 0, Slice.cup 0] := by decide
  have hE : IsPicture ![] none [] := by decide
  have hR₂ : IsPicture (spliceColours ![none] 0 ![]) (some 0)
      [Slice.cap 0, Slice.cap 1, Slice.cup 1, Slice.cup 0] := by decide
  have hR₁ : IsPicture (spliceColours ![none] 0 ![]) (some 0) [Slice.cap 0, Slice.cup 0] := by
    decide
  refine ⟨_, _, _, _, _, Tangle.ofWord?_eq_some hT, Tangle.ofWord?_eq_some hL,
    Tangle.ofWord?_eq_some hE, Tangle.ofWord?_eq_some hR₂, Tangle.ofWord?_eq_some hR₁, rfl, rfl,
    fun h => ?_, by decide⟩
  have : turning ([Slice.cap 0, Slice.cap 1, Slice.cup 1, Slice.cup 0] :
      List (Slice (Fin (0 + 0)))) = turning [Slice.cap 0, Slice.cup 0] :=
    congrArg Tangle.turning h
  revert this
  decide

/-- Two half turns of a disc with four marked points make a full turn, which is the identity
tangle: the half turn tangle composed with itself is the tangle of one disc in place. -/
theorem compAt_halfTurn_halfTurn :
    ∃ (T : Tangle ![some 2] (some 2)) (R : Tangle (spliceColours ![some 2] 0 ![some 2]) (some 2)),
      Tangle.ofWord? ![some 2] (some 2)
        [Slice.cap 0, Slice.cap 1, Slice.disc 2 0, Slice.cup 3, Slice.cup 2] = some T ∧
      Tangle.ofWord? (spliceColours ![some 2] 0 ![some 2]) (some 2) [Slice.disc 0 0] = some R ∧
      T.compAt 0 T = R := by
  have hT : IsPicture ![some 2] (some 2)
      [Slice.cap 0, Slice.cap 1, Slice.disc 2 0, Slice.cup 3, Slice.cup 2] := by decide
  have hR : IsPicture (spliceColours ![some 2] 0 ![some 2]) (some 2) [Slice.disc 0 0] := by decide
  have hu : Valid (spliceColours ![some 2] 0 ![some 2]) false 2 [Slice.disc 0 0] 2 := by decide
  refine ⟨_, _, Tangle.ofWord?_eq_some hT, Tangle.ofWord?_eq_some hR, ?_⟩
  exact (Tangle.sound hR (isPicture_spliceWord hT hT) ⟨[], [], [Slice.disc 0 0], _, rfl, rfl,
    Or.inr (Or.inr ⟨false, 2, 2, 0, [Slice.disc 0 0], hu, rfl, Or.inl rfl⟩)⟩).symm

/-- The order of stacked discs matters.  In the multiplication tangle the disc `0` lies above the
disc `1`, in the opposite multiplication tangle below it; composing either at the disc `0` with
the Jones projection gives two different tangles. -/
theorem compAt_mult_order :
    ∃ (M M' : Tangle ![some 2, some 2] (some 2)) (S : Tangle ![] (some 2)),
      Tangle.ofWord? ![some 2, some 2] (some 2) [Slice.disc 0 0, Slice.disc 0 1] = some M ∧
      Tangle.ofWord? ![some 2, some 2] (some 2) [Slice.disc 0 1, Slice.disc 0 0] = some M' ∧
      Tangle.ofWord? ![] (some 2) [Slice.cup 0, Slice.cap 0] = some S ∧
      M.compAt 0 S ≠ M'.compAt 0 S := by
  have hM : IsPicture ![some 2, some 2] (some 2) [Slice.disc 0 0, Slice.disc 0 1] := by decide
  have hM' : IsPicture ![some 2, some 2] (some 2) [Slice.disc 0 1, Slice.disc 0 0] := by decide
  have hS : IsPicture ![] (some 2) [Slice.cup 0, Slice.cap 0] := by decide
  refine ⟨_, _, _, Tangle.ofWord?_eq_some hM, Tangle.ofWord?_eq_some hM',
    Tangle.ofWord?_eq_some hS, fun h => ?_⟩
  -- the disc turns two labels `false` into two labels `true`
  let D : Fin (1 + 0) → List Bool → List Bool → Prop :=
    fun _ t t' => t = [false, false] ∧ t' = [true, true]
  have hsize : (spliceColours ![some 2, some 2] 0 ![] (0 : Fin (1 + 0))).size = 2 := by decide
  have key : ∀ x y : ℕ → Bool,
      relW (spliceColours ![some 2, some 2] 0 ![]) D
          [Slice.cup 0, Slice.cap 0, Slice.disc 0 (0 : Fin (1 + 0))] x y ↔
        relW (spliceColours ![some 2, some 2] 0 ![]) D
          [Slice.disc 0 (0 : Fin (1 + 0)), Slice.cup 0, Slice.cap 0] x y := fun x y =>
    iff_of_eq (congrFun (congrFun (congrArg (Tangle.rel D) h) x) y)
  -- below `e` above the disc the first label is `true`; below the disc above `e` it may be `false`
  have h₁ : relW (spliceColours ![some 2, some 2] 0 ![]) D
      [Slice.disc 0 (0 : Fin (1 + 0)), Slice.cup 0, Slice.cap 0] (fun _ => false)
      (fun _ => false) := by
    refine ⟨fun j => decide (j < 2), ⟨fun j hj => absurd hj (Nat.not_lt_zero j), fun j hj => ?_,
      ?_⟩, fun _ => false, ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j), fun j _ => ?_⟩,
      fun _ => false, ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j), fun j _ => rfl⟩, rfl⟩
    · rw [hsize] at hj
      simp only [decide_eq_false_iff_not]
      omega
    · rw [hsize]
      exact ⟨rfl, rfl⟩
    · simp
  obtain ⟨z₁, -, z₂, -, z₃, ⟨-, -, -, h₂⟩, rfl⟩ := (key _ _).2 h₁
  rw [hsize] at h₂
  exact absurd (List.cons.inj h₂).1 (by decide)

/-- A half turn is not the identity: the half turn tangle of a disc with four marked points and
the tangle of one disc in place, composed with the latter, give different tangles. -/
theorem compAt_halfTurn_ne :
    ∃ (T U : Tangle ![some 2] (some 2)),
      Tangle.ofWord? ![some 2] (some 2)
        [Slice.cap 0, Slice.cap 1, Slice.disc 2 0, Slice.cup 3, Slice.cup 2] = some T ∧
      Tangle.ofWord? ![some 2] (some 2) [Slice.disc 0 0] = some U ∧
      T.compAt 0 U ≠ U.compAt 0 U := by
  have hT : IsPicture ![some 2] (some 2)
      [Slice.cap 0, Slice.cap 1, Slice.disc 2 0, Slice.cup 3, Slice.cup 2] := by decide
  have hU : IsPicture ![some 2] (some 2) [Slice.disc 0 0] := by decide
  refine ⟨_, _, Tangle.ofWord?_eq_some hT, Tangle.ofWord?_eq_some hU, fun h => ?_⟩
  -- the disc turns two labels `true` above it into two labels `false` below it
  let D : Fin (0 + 1) → List Bool → List Bool → Prop :=
    fun _ t t' => t = [true, true] ∧ t' = [false, false]
  have hsize : (spliceColours ![some 2] 0 ![some 2] (0 : Fin (0 + 1))).size = 2 := by decide
  have key : ∀ x y : ℕ → Bool,
      relW (spliceColours ![some 2] 0 ![some 2]) D
          [Slice.cap 0, Slice.cap 1, Slice.disc 2 (0 : Fin (0 + 1)), Slice.cup 3, Slice.cup 2]
          x y ↔
        relW (spliceColours ![some 2] 0 ![some 2]) D [Slice.disc 0 (0 : Fin (0 + 1))] x y :=
    fun x y => iff_of_eq (congrFun (congrFun (congrArg (Tangle.rel D) h) x) y)
  -- the turned disc accepts the labels `false` above it, the disc in place does not
  have h₁ : relW (spliceColours ![some 2] 0 ![some 2]) D
      [Slice.cap 0, Slice.cap 1, Slice.disc 2 (0 : Fin (0 + 1)), Slice.cup 3, Slice.cup 2]
      (fun _ => false) (fun j => decide (j < 2)) := by
    refine ⟨fun j => decide (j < 2),
      ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j), fun j _ => ?_⟩,
      fun j => decide (j < 4), ⟨rfl, fun j hj => ?_, fun j hj => ?_⟩,
      fun j => decide (j < 2), ⟨fun j hj => ?_, fun j hj => ?_, ?_⟩,
      fun j => decide (j < 2), ⟨rfl, fun j hj => rfl, fun j hj => ?_⟩,
      fun j => decide (j < 2), ⟨rfl, fun j hj => rfl, fun j hj => ?_⟩, rfl⟩
    · simp
    · have : j = 0 := by omega
      subst this
      rfl
    · simp only [decide_eq_decide]
      omega
    · simp only [decide_eq_decide]
      omega
    · rw [hsize] at hj
      simp only [decide_eq_decide]
      omega
    · rw [hsize]
      exact ⟨rfl, rfl⟩
    · simp only [decide_eq_decide]
      omega
    · simp only [decide_eq_decide]
      omega
  obtain ⟨z, ⟨-, -, h₂⟩, -⟩ := (key _ _).1 h₁
  rw [hsize] at h₂
  exact absurd (List.cons.inj h₂.1).1 (by decide)

/-- The heights of discs that lie side by side do not matter.  The tensor tangle of two discs with
four marked points may be drawn with either disc above the other; composing either picture at the
disc `0` with the Jones projection gives the same tangle, by a height exchange. -/
theorem compAt_tensor_heights :
    ∃ (N N' : Tangle ![some 2, some 2] (some 4)) (S : Tangle ![] (some 2)),
      Tangle.ofWord? ![some 2, some 2] (some 4) [Slice.disc 0 0, Slice.disc 2 1] = some N ∧
      Tangle.ofWord? ![some 2, some 2] (some 4) [Slice.disc 2 1, Slice.disc 0 0] = some N' ∧
      Tangle.ofWord? ![] (some 2) [Slice.cup 0, Slice.cap 0] = some S ∧
      N = N' ∧ N.compAt 0 S = N'.compAt 0 S := by
  have hN : IsPicture ![some 2, some 2] (some 4) [Slice.disc 0 0, Slice.disc 2 1] := by decide
  have hN' : IsPicture ![some 2, some 2] (some 4) [Slice.disc 2 1, Slice.disc 0 0] := by decide
  have hS : IsPicture ![] (some 2) [Slice.cup 0, Slice.cap 0] := by decide
  have hu : Valid ![some 2, some 2] false 2 [Slice.disc 0 0] 2 := by decide
  have hv : Valid ![some 2, some 2] false 2 [Slice.disc 0 1] 2 := by decide
  have h : (Quot.mk _ ⟨_, hN⟩ : Tangle ![some 2, some 2] (some 4)) = Quot.mk _ ⟨_, hN'⟩ :=
    Tangle.sound hN hN' ⟨[], [], _, _, rfl, rfl, Or.inr (Or.inl ⟨false, false, 2, 2, 2, 2, 0, 0,
      [Slice.disc 0 0], [Slice.disc 0 1], hu, hv, rfl, rfl⟩)⟩
  exact ⟨_, _, _, Tangle.ofWord?_eq_some hN, Tangle.ofWord?_eq_some hN',
    Tangle.ofWord?_eq_some hS, h, congrArg (fun T => Tangle.compAt T 0 _) h⟩

/-! ### The unit laws -/

theorem Tangle.mk_heq_of_cast {n₁ n₂ : ℕ} (h : n₁ = n₂) {X₁ : Fin n₁ → Colour}
    {X₂ : Fin n₂ → Colour} {Y : Colour} (hX : ∀ k, X₁ k = X₂ (Fin.cast h k))
    {w₁ : List (Slice (Fin n₁))} {w₂ : List (Slice (Fin n₂))}
    (hw : substW (fun k => [Slice.disc 0 (Fin.cast h k)]) w₁ = w₂) (h₁ : IsPicture X₁ Y w₁)
    (h₂ : IsPicture X₂ Y w₂) :
    HEq (Quot.mk _ ⟨w₁, h₁⟩ : Tangle X₁ Y) (Quot.mk _ ⟨w₂, h₂⟩ : Tangle X₂ Y) := by
  subst h
  obtain rfl : X₁ = X₂ := funext hX
  obtain rfl : w₁ = w₂ := (substW_disc w₁).symm.trans hw
  rfl

theorem spliceEquiv_one_inl {n : ℕ} (i : Fin (n + 1)) (j : { j : Fin (n + 1) // j ≠ i }) :
    spliceEquiv i 1 (Sum.inl j) = j.1 := by
  have hne := Fin.val_ne_of_ne j.2
  apply Fin.ext
  show (if h : (j.1 : ℕ) < i then (⟨j.1, by omega⟩ : Fin (n + 1))
    else ⟨j.1 + 1 - 1, by omega⟩).1 = j.1
  split <;> simp

theorem spliceEquiv_one_inr {n : ℕ} (i : Fin (n + 1)) (j' : Fin 1) :
    spliceEquiv i 1 (Sum.inr j') = i :=
  Fin.ext (by show (i : ℕ) + j' = i; omega)

/-- Right unit law: composing a tangle at its disc `i` with the tangle of one disc in place
gives the tangle back, with the same numbering. -/
theorem compAt_one_right {n : ℕ} {X : Fin (n + 1) → Colour} {Y : Colour} (T : Tangle X Y)
    (i : Fin (n + 1)) :
    ∃ U : Tangle (fun _ : Fin 1 => X i) (X i),
      Tangle.ofWord? (fun _ : Fin 1 => X i) (X i) [Slice.disc 0 0] = some U ∧
        HEq (T.compAt i U) T := by
  have hU : IsPicture (fun _ : Fin 1 => X i) (X i) [Slice.disc 0 0] :=
    ⟨valid_disc rfl, List.nodup_singleton _, fun j => List.mem_singleton.2 (Subsingleton.elim _ _)⟩
  refine ⟨_, Tangle.ofWord?_eq_some hU, ?_⟩
  induction T using Quot.ind with
  | mk w =>
    refine Tangle.mk_heq_of_cast rfl (fun k => ?_) ?_ (isPicture_spliceWord w.2 hU) w.2
    · obtain ⟨x, rfl⟩ := (spliceEquiv i 1).surjective k
      unfold spliceColours
      rw [Equiv.symm_apply_apply]
      rcases x with j | j'
      · exact congrArg X (spliceEquiv_one_inl i j).symm
      · exact congrArg X (spliceEquiv_one_inr i j').symm
    · have hfam : spliceFamily i [Slice.disc 0 (0 : Fin 1)] = fun j => [Slice.disc 0 j] := by
        funext j
        unfold spliceFamily
        by_cases h : j = i
        · rw [dif_pos h, h]
          exact congrArg (fun k => [Slice.disc 0 k]) (spliceEquiv_one_inr i 0)
        · rw [dif_neg h]
          exact congrArg (fun k => [Slice.disc 0 k]) (spliceEquiv_one_inl i ⟨j, h⟩)
      unfold spliceWord
      rw [hfam, substW_disc]
      exact substW_disc w.1

/-- Left unit law: composing the tangle of one disc in place with a tangle gives that tangle
back, with the same numbering. -/
theorem compAt_one_left {m : ℕ} {X' : Fin m → Colour} {Y : Colour} (T : Tangle X' Y) :
    ∃ U : Tangle (fun _ : Fin 1 => Y) Y,
      Tangle.ofWord? (fun _ : Fin 1 => Y) Y [Slice.disc 0 0] = some U ∧
        HEq (U.compAt 0 T) T := by
  have hU : IsPicture (fun _ : Fin 1 => Y) Y [Slice.disc 0 0] :=
    ⟨valid_disc rfl, List.nodup_singleton _, fun j => List.mem_singleton.2 (Subsingleton.elim _ _)⟩
  refine ⟨_, Tangle.ofWord?_eq_some hU, ?_⟩
  induction T using Quot.ind with
  | mk z =>
    have hcast : ∀ j' : Fin m,
        Fin.cast (Nat.zero_add m) (spliceEquiv (0 : Fin (0 + 1)) m (Sum.inr j')) = j' := fun j' =>
      Fin.ext (by show (0 : ℕ) + j' = j'; omega)
    refine Tangle.mk_heq_of_cast (Nat.zero_add m) (fun k => ?_) ?_ (isPicture_spliceWord hU z.2) z.2
    · obtain ⟨x, rfl⟩ := (spliceEquiv (0 : Fin (0 + 1)) m).surjective k
      unfold spliceColours
      rw [Equiv.symm_apply_apply]
      rcases x with j | j'
      · exact absurd (Fin.ext (by have := j.1.isLt; show (j.1 : ℕ) = 0; omega)) j.2
      · exact congrArg X' (hcast j').symm
    · have hw : spliceWord (0 : Fin (0 + 1)) [Slice.disc 0 0] z.1 =
          substW (fun j' => [Slice.disc 0 (spliceEquiv (0 : Fin (0 + 1)) m (Sum.inr j'))]) z.1 := by
        show shiftW 0 (spliceFamily (0 : Fin (0 + 1)) z.1 0) ++ [] = _
        rw [List.append_nil, shiftW_zero]
        exact dif_pos rfl
      rw [hw, substW_substW]
      refine Eq.trans (substW_congr fun j' _ => ?_) (substW_disc z.1)
      exact congrArg (fun k => [Slice.disc 0 k]) (hcast j')

/-! ### Sequential associativity -/

/-- The number of a disc of the second tangle in a composite at the disc `i`. -/
theorem spliceEquiv_inr_val {n : ℕ} (i : Fin (n + 1)) (m : ℕ) (j' : Fin m) :
    (spliceEquiv i m (Sum.inr j') : ℕ) = i + j' :=
  rfl

/-- The number of a disc of the first tangle in a composite at the disc `i`. -/
theorem spliceEquiv_inl_val {n : ℕ} (i : Fin (n + 1)) (m : ℕ)
    (x : { j : Fin (n + 1) // j ≠ i }) :
    (spliceEquiv i m (Sum.inl x) : ℕ) = if (x.1 : ℕ) < i then (x.1 : ℕ) else x.1 + m - 1 := by
  show ((if h : (x.1 : ℕ) < i then (⟨x.1, by omega⟩ : Fin (n + m))
    else ⟨x.1 + m - 1, by have := Fin.val_ne_of_ne x.2; omega⟩) : Fin (n + m)).1 = _
  split <;> rfl

/-- In a composite at the disc `i`, that disc is replaced by the second picture, renumbered. -/
theorem spliceFamily_self {n m : ℕ} (i : Fin (n + 1)) (z : List (Slice (Fin m))) :
    spliceFamily i z i = substW (fun j' => [Slice.disc 0 (spliceEquiv i m (Sum.inr j'))]) z :=
  dif_pos rfl

/-- In a composite at the disc `i`, another disc stays one disc, with its new number. -/
theorem spliceFamily_of_ne {n m : ℕ} (i : Fin (n + 1)) (z : List (Slice (Fin m)))
    {j : Fin (n + 1)} (h : j ≠ i) :
    spliceFamily i z j = [Slice.disc 0 (spliceEquiv i m (Sum.inl ⟨j, h⟩))] :=
  dif_neg h

/-- The colour of a disc of the second tangle in a composite. -/
theorem spliceColours_inr {n m : ℕ} (X : Fin (n + 1) → Colour) (i : Fin (n + 1))
    (X' : Fin m → Colour) (j' : Fin m) :
    spliceColours X i X' (spliceEquiv i m (Sum.inr j')) = X' j' := by
  unfold spliceColours
  rw [Equiv.symm_apply_apply]
  rfl

/-- The colour of a disc of the first tangle in a composite. -/
theorem spliceColours_inl {n m : ℕ} (X : Fin (n + 1) → Colour) (i : Fin (n + 1))
    (X' : Fin m → Colour) (x : { j : Fin (n + 1) // j ≠ i }) :
    spliceColours X i X' (spliceEquiv i m (Sum.inl x)) = X x.1 := by
  unfold spliceColours
  rw [Equiv.symm_apply_apply]
  rfl

/-- The class of a picture does not depend on how the outer colour is written. -/
theorem Tangle.mk_heq_of_colour {ι : Type} {X : ι → Colour} {Y₁ Y₂ : Colour} (hY : Y₁ = Y₂)
    {w : List (Slice ι)} (h₁ : IsPicture X Y₁ w) (h₂ : IsPicture X Y₂ w) :
    HEq (Quot.mk _ ⟨w, h₁⟩ : Tangle X Y₁) (Quot.mk _ ⟨w, h₂⟩ : Tangle X Y₂) := by
  subst hY
  rfl

/-- In `T ∘ᵢ S` a disc of `S` other than `j` does not have the number `i + j`. -/
theorem spliceEquiv_inr_ne {n m : ℕ} (i : Fin (n + 1)) {j j' : Fin (m + 1)} (h : j' ≠ j) :
    spliceEquiv i (m + 1) (Sum.inr j') ≠ (⟨i + j, by omega⟩ : Fin (n + m + 1)) := by
  intro e
  have e' : (i : ℕ) + j' = i + j := congrArg Fin.val e
  exact h (Fin.ext (by omega))

/-- In `T ∘ᵢ S` a disc of `T` does not have the number `i + j` of the disc `j` of `S`. -/
theorem spliceEquiv_inl_ne {n m : ℕ} (i : Fin (n + 1)) (j : Fin (m + 1))
    (x : { a : Fin (n + 1) // a ≠ i }) :
    spliceEquiv i (m + 1) (Sum.inl x) ≠ (⟨i + j, by omega⟩ : Fin (n + m + 1)) := by
  intro e
  have e' := congrArg Fin.val e
  rw [spliceEquiv_inl_val] at e'
  have hne := Fin.val_ne_of_ne x.2
  have hj := j.isLt
  by_cases h : (x.1 : ℕ) < i
  · rw [if_pos h] at e'
    have e'' : (x.1 : ℕ) = i + j := e'
    omega
  · rw [if_neg h] at e'
    have e'' : (x.1 : ℕ) + (m + 1) - 1 = i + j := e'
    omega

/-- The two numberings of a disc of the third tangle agree. -/
theorem cast_spliceEquiv_inr {n m l : ℕ} (i : Fin (n + 1)) (j : Fin (m + 1)) (l' : Fin l) :
    Fin.cast (Nat.add_assoc n m l)
        (spliceEquiv (⟨i + j, by omega⟩ : Fin (n + m + 1)) l (Sum.inr l')) =
      spliceEquiv i (m + l) (Sum.inr (spliceEquiv j l (Sum.inr l'))) := by
  apply Fin.ext
  show (i : ℕ) + j + l' = i + (j + l')
  omega

/-- The two numberings of a disc of the second tangle other than `j` agree. -/
theorem cast_spliceEquiv_inl_inr {n m l : ℕ} (i : Fin (n + 1)) {j j' : Fin (m + 1)}
    (hj : j' ≠ j)
    (hb : spliceEquiv i (m + 1) (Sum.inr j') ≠ (⟨i + j, by omega⟩ : Fin (n + m + 1))) :
    Fin.cast (Nat.add_assoc n m l)
        (spliceEquiv (⟨i + j, by omega⟩ : Fin (n + m + 1)) l
          (Sum.inl ⟨spliceEquiv i (m + 1) (Sum.inr j'), hb⟩)) =
      spliceEquiv i (m + l) (Sum.inr (spliceEquiv j l (Sum.inl ⟨j', hj⟩))) := by
  apply Fin.ext
  have hne := Fin.val_ne_of_ne hj
  rw [Fin.val_cast, spliceEquiv_inl_val, spliceEquiv_inr_val, spliceEquiv_inr_val,
    spliceEquiv_inl_val]
  dsimp only
  by_cases h : (j' : ℕ) < j
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]
    omega

/-- The two numberings of a disc of the first tangle other than `i` agree. -/
theorem cast_spliceEquiv_inl_inl {n m l : ℕ} (i : Fin (n + 1)) (j : Fin (m + 1))
    (x : { a : Fin (n + 1) // a ≠ i })
    (hb : spliceEquiv i (m + 1) (Sum.inl x) ≠ (⟨i + j, by omega⟩ : Fin (n + m + 1))) :
    Fin.cast (Nat.add_assoc n m l)
        (spliceEquiv (⟨i + j, by omega⟩ : Fin (n + m + 1)) l
          (Sum.inl ⟨spliceEquiv i (m + 1) (Sum.inl x), hb⟩)) =
      spliceEquiv i (m + l) (Sum.inl x) := by
  apply Fin.ext
  have hne := Fin.val_ne_of_ne x.2
  have hj := j.isLt
  rw [Fin.val_cast, spliceEquiv_inl_val, spliceEquiv_inl_val, spliceEquiv_inl_val]
  dsimp only
  by_cases h : (x.1 : ℕ) < i
  · rw [if_pos h, if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg h, if_neg (by omega)]
    omega

/-- The disc `i + j` of `T ∘ᵢ S` has the colour of the disc `j` of `S`. -/
theorem spliceColours_add {n m : ℕ} (X : Fin (n + 1) → Colour) (i : Fin (n + 1))
    (X' : Fin (m + 1) → Colour) (j : Fin (m + 1)) :
    spliceColours X i X' (⟨i + j, by omega⟩ : Fin (n + m + 1)) = X' j :=
  spliceColours_inr X i X' j

/-- The colours of the discs of the two iterated composites agree. -/
theorem spliceColours_spliceColours {n m l : ℕ} (X : Fin (n + 1) → Colour) (i : Fin (n + 1))
    (X' : Fin (m + 1) → Colour) (j : Fin (m + 1)) (X'' : Fin l → Colour) (k : Fin (n + m + l)) :
    spliceColours (n := n + m) (spliceColours (n := n) (m := m + 1) X i X') ⟨i + j, by omega⟩
        X'' k =
      spliceColours X i (spliceColours X' j X'') (Fin.cast (Nat.add_assoc n m l) k) := by
  obtain ⟨x, rfl⟩ := (spliceEquiv (⟨i + j, by omega⟩ : Fin (n + m + 1)) l).surjective k
  rcases x with ⟨b, hb⟩ | l'
  · rw [spliceColours_inl]
    obtain ⟨y, rfl⟩ := (spliceEquiv i (m + 1)).surjective b
    rcases y with x | j'
    · rw [cast_spliceEquiv_inl_inl, spliceColours_inl, spliceColours_inl]
    · have hj : j' ≠ j := fun e => hb (by subst e; rfl)
      rw [cast_spliceEquiv_inl_inr i hj, spliceColours_inr, spliceColours_inr,
        spliceColours_inl]
  · rw [cast_spliceEquiv_inr, spliceColours_inr, spliceColours_inr, spliceColours_inr]

/-- The pictures of the two iterated composites agree, after renaming the discs. -/
theorem spliceWord_spliceWord {n m l : ℕ} (i : Fin (n + 1)) (j : Fin (m + 1))
    (w : List (Slice (Fin (n + 1)))) (z : List (Slice (Fin (m + 1)))) (r : List (Slice (Fin l))) :
    substW (fun k => [Slice.disc 0 (Fin.cast (Nat.add_assoc n m l) k)])
        (spliceWord (n := n + m) ⟨i + j, by omega⟩
          (spliceWord (n := n) (m := m + 1) i w z) r) =
      spliceWord i w (spliceWord j z r) := by
  unfold spliceWord
  rw [substW_substW, substW_substW]
  refine substW_congr fun a _ => ?_
  by_cases ha : a = i
  · subst ha
    rw [spliceFamily_self, spliceFamily_self, substW_substW, substW_substW]
    refine substW_congr fun j' _ => ?_
    rw [substW_singleton_disc]
    by_cases hj : j' = j
    · subst hj
      have e : spliceFamily (⟨a + j', by omega⟩ : Fin (n + m + 1)) r
          (spliceEquiv a (m + 1) (Sum.inr j')) =
          substW (fun l' => [Slice.disc 0
            (spliceEquiv (⟨a + j', by omega⟩ : Fin (n + m + 1)) l (Sum.inr l'))]) r :=
        spliceFamily_self _ r
      rw [e, spliceFamily_self, substW_substW, substW_substW]
      refine substW_congr fun l' _ => ?_
      rw [substW_singleton_disc, substW_singleton_disc]
      exact congrArg (fun k => [Slice.disc 0 k]) (cast_spliceEquiv_inr a j' l')
    · have hb := spliceEquiv_inr_ne a hj
      rw [spliceFamily_of_ne _ _ hb, spliceFamily_of_ne _ _ hj, substW_singleton_disc,
        substW_singleton_disc]
      exact congrArg (fun k => [Slice.disc 0 k]) (cast_spliceEquiv_inl_inr a hj hb)
  · have hb := spliceEquiv_inl_ne i j ⟨a, ha⟩
    rw [spliceFamily_of_ne _ _ ha, substW_singleton_disc, spliceFamily_of_ne _ _ hb,
      substW_singleton_disc, spliceFamily_of_ne _ _ ha]
    exact congrArg (fun k => [Slice.disc 0 k]) (cast_spliceEquiv_inl_inl i j ⟨a, ha⟩ hb)

/-- Sequential associativity of the composition of planar tangles: composing `T` at its disc `i`
with `S` and the result at its disc `i + j`, which is the disc `j` of `S`, with `R` is composing
`T` at its disc `i` with the composite of `S` at its disc `j` with `R`. -/
theorem compAt_compAt {n m l : ℕ} {X : Fin (n + 1) → Colour} {Y : Colour}
    {X' : Fin (m + 1) → Colour} {X'' : Fin l → Colour} (T : Tangle X Y) (i : Fin (n + 1))
    (S : Tangle X' (X i)) (j : Fin (m + 1)) (R : Tangle X'' (X' j))
    (R' : Tangle X'' (spliceColours X i X' (⟨i + j, by omega⟩ : Fin (n + m + 1))))
    (hR : HEq R R') :
    HEq (Tangle.compAt (n := n + m) (T.compAt i S) ⟨i + j, by omega⟩ R')
      (T.compAt i (S.compAt j R)) := by
  have hc := spliceColours_add X i X' j
  induction T using Quot.ind with
  | mk w =>
    induction S using Quot.ind with
    | mk z =>
      induction R' using Quot.ind with
      | mk r =>
        have e : R = Quot.mk _ ⟨r.1, hc ▸ r.2⟩ :=
          eq_of_heq (hR.trans (Tangle.mk_heq_of_colour hc r.2 (hc ▸ r.2)))
        subst e
        exact Tangle.mk_heq_of_cast (Nat.add_assoc n m l)
          (spliceColours_spliceColours X i X' j X'') (spliceWord_spliceWord i j w.1 z.1 r.1) _ _

/-! ### The planar operad -/

/-- The composite of the planar operad on classes of pictures is the class of the composite
picture, whatever pictures represent the tangles. -/
theorem planarOperad_comp_mk {J : Type} [Finite J] {I : J → Type} [∀ j, Finite (I j)]
    {X : ∀ j, I j → Colour} {Y : J → Colour} {Z : Colour} {z : ∀ j, List (Slice (I j))}
    (hz : ∀ j, IsPicture (X j) (Y j) (z j)) {w : List (Slice J)} (hw : IsPicture Y Z w) :
    planarOperad.str.comp (fun j => (Quot.mk _ ⟨z j, hz j⟩ : Tangle (X j) (Y j)))
        (Quot.mk _ ⟨w, hw⟩ : Tangle Y Z) =
      (Quot.mk _ ⟨compWord z w, isPicture_compWord hz hw⟩ :
        Tangle (fun p : Σ j, I j => X p.1 p.2) Z) :=
  Tangle.comp_mk hz hw

/-- The half turn of a disc with four marked points, as an operation with one input of the planar
operad, composed with itself is the identity operation: a full turn is a move. -/
theorem planarOperad_halfTurn_comp :
    ∃ ρ : planarOperad.Mul PUnit (fun _ => some 2) (some 2),
      Tangle.ofWord? (fun _ : PUnit => some 2) (some 2)
        [Slice.cap 0, Slice.cap 1, Slice.disc 2 PUnit.unit, Slice.cup 3, Slice.cup 2] = some ρ ∧
      planarOperad.str.relabel (Equiv.sigmaPUnit PUnit).symm
          (planarOperad.str.comp (fun _ : PUnit => ρ) ρ) =
        planarOperad.str.id (some 2) := by
  have hρ : IsPicture (fun _ : PUnit => some 2) (some 2)
      [Slice.cap 0, Slice.cap 1, Slice.disc 2 PUnit.unit, Slice.cup 3, Slice.cup 2] := by decide
  have hu : Valid (fun _ : PUnit => some 2) false 2 [Slice.disc 0 PUnit.unit] 2 := by decide
  refine ⟨_, Tangle.ofWord?_eq_some hρ, ?_⟩
  refine Eq.trans (congrArg (Tangle.relabel (Equiv.sigmaPUnit PUnit).symm)
    (Tangle.comp_mk (fun _ : PUnit => hρ) hρ)) ?_
  exact (Quot.sound ⟨[], [], [Slice.disc 0 PUnit.unit], _, rfl, rfl,
    Or.inr (Or.inr ⟨false, 2, 2, 0, [Slice.disc 0 PUnit.unit], hu, rfl, Or.inl rfl⟩)⟩).symm

/-- Operations without inputs, and the black colour: the closed string around a black disc is an
operation with one black input and white output.  Composed with the closed string in a black
region it gives two nested closed strings, composed with the empty black tangle one closed
string, and these two operations without inputs are different. -/
theorem planarOperad_comp_black :
    ∃ (P : planarOperad.Mul PUnit (fun _ => none) (some 0))
      (L E : planarOperad.Mul PEmpty (fun e => e.elim) none),
      Tangle.ofWord? (fun _ : PUnit => none) (some 0)
        [Slice.cap 0, Slice.disc 1 PUnit.unit, Slice.cup 0] = some P ∧
      Tangle.ofWord? (fun e : PEmpty => e.elim) none [Slice.cap 0, Slice.cup 0] = some L ∧
      Tangle.ofWord? (fun e : PEmpty => e.elim) none [] = some E ∧
      planarOperad.str.comp (fun _ : PUnit => L) P ≠
        planarOperad.str.comp (fun _ : PUnit => E) P := by
  have hP : IsPicture (fun _ : PUnit => none) (some 0)
      [Slice.cap 0, Slice.disc 1 PUnit.unit, Slice.cup 0] := by decide
  have hL : IsPicture (fun e : PEmpty => e.elim) none [Slice.cap 0, Slice.cup 0] := by decide
  have hE : IsPicture (fun e : PEmpty => e.elim) none [] := by decide
  refine ⟨_, _, _, Tangle.ofWord?_eq_some hP, Tangle.ofWord?_eq_some hL,
    Tangle.ofWord?_eq_some hE, fun h => ?_⟩
  have h' := (Tangle.comp_mk (fun _ : PUnit => hL) hP).symm.trans
    (h.trans (Tangle.comp_mk (fun _ : PUnit => hE) hP))
  have : turning (compWord (fun _ : PUnit => ([Slice.cap 0, Slice.cup 0] : List (Slice PEmpty)))
      [Slice.cap 0, Slice.disc 1 PUnit.unit, Slice.cup 0]) =
      turning (compWord (fun _ : PUnit => ([] : List (Slice PEmpty)))
        [Slice.cap 0, Slice.disc 1 PUnit.unit, Slice.cup 0]) :=
    congrArg Tangle.turning h'
  revert this
  decide

/-- The multiplication is not commutative in the planar operad: the multiplication tangle, two
discs with four marked points one above the other, differs from itself with its two inputs
exchanged. -/
theorem planarOperad_mult_swap_ne :
    ∃ M : planarOperad.Mul (Fin 2) (fun _ => some 2) (some 2),
      Tangle.ofWord? (fun _ : Fin 2 => some 2) (some 2) [Slice.disc 0 0, Slice.disc 0 1] = some M ∧
      planarOperad.str.relabel (Equiv.swap 0 1) M ≠ M := by
  have hM : IsPicture (fun _ : Fin 2 => some 2) (some 2) [Slice.disc 0 0, Slice.disc 0 1] := by
    decide
  refine ⟨_, Tangle.ofWord?_eq_some hM, fun h => ?_⟩
  -- the disc `0` turns two labels `false` into `true`, the disc `1` two labels `true` into `false`
  let D : Fin 2 → List Bool → List Bool → Prop := fun i t t' =>
    if i = 0 then t = [false, false] ∧ t' = [true, true] else t = [true, true] ∧ t' = [false, false]
  have hw : renameW (Equiv.swap (0 : Fin 2) 1).symm [Slice.disc 0 0, Slice.disc 0 1] =
      [Slice.disc 0 1, Slice.disc 0 0] := by decide
  have key : ∀ x y : ℕ → Bool,
      relW (fun _ : Fin 2 => some 2) D [Slice.disc 0 1, Slice.disc 0 0] x y ↔
        relW (fun _ : Fin 2 => some 2) D [Slice.disc 0 0, Slice.disc 0 1] x y := fun x y => by
    have := congrFun (congrFun (congrArg (Tangle.rel D) h) x) y
    rw [← hw]
    exact iff_of_eq this
  have h₁ : relW (fun _ : Fin 2 => some 2) D [Slice.disc 0 0, Slice.disc 0 1] (fun _ => false)
      (fun _ => false) := by
    refine ⟨fun j => decide (j < 2), ⟨fun j hj => absurd hj (Nat.not_lt_zero j), fun j hj => ?_,
      ?_⟩, fun _ => false, ⟨fun j hj => absurd hj (Nat.not_lt_zero j), fun j hj => ?_, ?_⟩, rfl⟩
    · have hj' : 2 ≤ j := hj
      simp only [decide_eq_false_iff_not]
      omega
    · exact ⟨rfl, rfl⟩
    · have hj' : 2 ≤ j := hj
      exact (decide_eq_false (by omega)).symm
    · exact ⟨rfl, rfl⟩
  obtain ⟨z, ⟨-, -, h₂⟩, -⟩ := (key _ _).2 h₁
  exact absurd (List.cons.inj h₂.1).1 (by decide)

/-- The half turn of a disc with four marked points is not the identity operation of the planar
operad. -/
theorem planarOperad_halfTurn_ne :
    ∃ ρ : planarOperad.Mul PUnit (fun _ => some 2) (some 2),
      Tangle.ofWord? (fun _ : PUnit => some 2) (some 2)
        [Slice.cap 0, Slice.cap 1, Slice.disc 2 PUnit.unit, Slice.cup 3, Slice.cup 2] = some ρ ∧
      ρ ≠ planarOperad.str.id (some 2) := by
  have hρ : IsPicture (fun _ : PUnit => some 2) (some 2)
      [Slice.cap 0, Slice.cap 1, Slice.disc 2 PUnit.unit, Slice.cup 3, Slice.cup 2] := by decide
  refine ⟨_, Tangle.ofWord?_eq_some hρ, fun h => ?_⟩
  -- the disc turns two labels `true` above it into two labels `false` below it
  let D : PUnit → List Bool → List Bool → Prop :=
    fun _ t t' => t = [true, true] ∧ t' = [false, false]
  have key : ∀ x y : ℕ → Bool,
      relW (fun _ : PUnit => some 2) D
          [Slice.cap 0, Slice.cap 1, Slice.disc 2 PUnit.unit, Slice.cup 3, Slice.cup 2] x y ↔
        relW (fun _ : PUnit => some 2) D [Slice.disc 0 PUnit.unit] x y :=
    fun x y => iff_of_eq (congrFun (congrFun (congrArg (Tangle.rel D) h) x) y)
  have h₁ : relW (fun _ : PUnit => some 2) D
      [Slice.cap 0, Slice.cap 1, Slice.disc 2 PUnit.unit, Slice.cup 3, Slice.cup 2]
      (fun _ => false) (fun j => decide (j < 2)) := by
    refine ⟨fun j => decide (j < 2),
      ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j), fun j _ => ?_⟩,
      fun j => decide (j < 4), ⟨rfl, fun j hj => ?_, fun j hj => ?_⟩,
      fun j => decide (j < 2), ⟨fun j hj => ?_, fun j hj => ?_, ?_⟩,
      fun j => decide (j < 2), ⟨rfl, fun j hj => rfl, fun j hj => ?_⟩,
      fun j => decide (j < 2), ⟨rfl, fun j hj => rfl, fun j hj => ?_⟩, rfl⟩
    · simp
    · have : j = 0 := by omega
      subst this
      rfl
    · simp only [decide_eq_decide]
      omega
    · simp only [decide_eq_decide]
      omega
    · have hj' : 4 ≤ j := hj
      simp only [decide_eq_decide]
      omega
    · exact ⟨rfl, rfl⟩
    · simp only [decide_eq_decide]
      omega
    · simp only [decide_eq_decide]
      omega
  obtain ⟨z, ⟨-, -, h₂⟩, -⟩ := (key _ _).1 h₁
  exact absurd (List.cons.inj h₂.1).1 (by decide)

theorem Tangle.mk_heq_of_eq {ι : Type} {X₁ X₂ : ι → Colour} {Y : Colour} (hX : X₁ = X₂)
    {w₁ w₂ : List (Slice ι)} (hw : w₁ = w₂) (h₁ : IsPicture X₁ Y w₁) (h₂ : IsPicture X₂ Y w₂) :
    HEq (Quot.mk _ ⟨w₁, h₁⟩ : Tangle X₁ Y) (Quot.mk _ ⟨w₂, h₂⟩ : Tangle X₂ Y) := by
  subst hX
  subst hw
  rfl

/-- For a tangle with one inner disc the composite at that disc is the composite of the planar
operad: composing `T`, with its disc named by the one-point type, with the one-member family `S`
gives `T ∘₀ S` with its discs renamed along the evident bijection. -/
theorem compAt_eq_planarOperad_comp {m : ℕ} {c Y : Colour} {X' : Fin m → Colour}
    (T : Tangle (fun _ : Fin 1 => c) Y) (S : Tangle X' c) :
    HEq (planarOperad.str.comp (fun _ : PUnit => S)
        (planarOperad.str.relabel (Equiv.ofUnique PUnit (Fin 1)) T))
      (planarOperad.str.relabel
        ((Equiv.uniqueSigma fun _ : PUnit => Fin m).trans (finCongr (Nat.zero_add m).symm))
        (T.compAt 0 S)) := by
  induction T using Quot.ind with
  | mk w =>
  induction S using Quot.ind with
  | mk z =>
    have hcast : ∀ j' : Fin m,
        ((Equiv.uniqueSigma fun _ : PUnit => Fin m).trans (finCongr (Nat.zero_add m).symm)).symm
          (spliceEquiv (0 : Fin (0 + 1)) m (Sum.inr j')) = ⟨PUnit.unit, j'⟩ := fun j' => by
      rw [Equiv.symm_apply_eq]
      exact Fin.ext (by show (0 : ℕ) + j' = j'; omega)
    refine HEq.trans (heq_of_eq (Tangle.comp_mk (fun _ : PUnit => z.2)
      (isPicture_renameW (Equiv.ofUnique PUnit (Fin 1)) w.2))) ?_
    refine Tangle.mk_heq_of_eq (funext fun p => ?_) ?_ _ _
    · show X' p.2 = spliceColours (fun _ : Fin (0 + 1) => c) 0 X' _
      unfold spliceColours
      have : ((Equiv.uniqueSigma fun _ : PUnit => Fin m).trans
          (finCongr (Nat.zero_add m).symm)) p = spliceEquiv (0 : Fin (0 + 1)) m (Sum.inr p.2) :=
        Fin.ext (by show (p.2 : ℕ) = 0 + p.2; omega)
      rw [this, Equiv.symm_apply_apply]
      rfl
    · unfold compWord spliceWord
      rw [substW_renameW, renameW_substW]
      refine substW_congr fun j _ => ?_
      have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      have hfam : spliceFamily (0 : Fin (0 + 1)) z.1 0 =
          renameW (fun j' => spliceEquiv (0 : Fin (0 + 1)) m (Sum.inr j')) z.1 := dif_pos rfl
      rw [hfam, renameW_renameW]
      exact congrArg (fun f => renameW f z.1) (funext fun j' => (hcast j').symm)

end PlanarOperadB
