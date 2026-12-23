/-
Tests for colourings of banded graphs.
-/
import Canon.WRT.Colouring
import Canon.TuraevViro.Coefficient
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Data.Set.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Tests for `WRT.colourings`

The graphs of the tests are written out by their incidences:

* the circle `![]`: one edge, no vertex;
* the theta graph `fun _ i => i`: two vertices joined by three edges;
* the dumbbell graph `![![0, 0, 2], ![1, 1, 2]]`: a loop at each of two vertices and an edge `2`
  joining them;
* the complete graph on four vertices `![![0, 1, 2], ![0, 3, 4], ![1, 3, 5], ![2, 4, 5]]`;
* the tripod: one vertex whose three edges end at three banded points;
* the tadpole `![![0, 0, 1]]`: a loop `0` at the only vertex and an edge `1` from it to a banded
  point;
* the segment: one edge between two banded points;
* the tree with two vertices, each carrying two banded points, joined by the edge `4`.

The first four are spines of handlebodies of genus one, two, two and three, without banded
points, and their numbers of colourings are the dimensions which the Verlinde formula gives in
these genera: for the `SO(3)` theory at an odd level, for the `SU(2)` theory at an even one.  The
others belong to the sphere with three banded points, the torus with one, the sphere with two and
the sphere with four.
-/

namespace WRT

section Properties

variable {V E P : Type*}

/-- At an odd level the bound is the level. -/
theorem colourLevel_of_odd {N : ℕ} (hN : Odd N) : colourLevel N = N := if_pos hN

/-- At the level `2 r` the bound is `r`. -/
theorem colourLevel_two_mul (r : ℕ) : colourLevel (2 * r) = r := by
  simp [colourLevel, Nat.not_odd_iff_even]

/-- The bound on the colours does not exceed the level. -/
theorem colourLevel_le (N : ℕ) : colourLevel N ≤ N := by
  unfold colourLevel
  split <;> omega

/-- At an odd level: even colours with the three triangle inequalities and the bound `2 N - 4` on
their sum at each vertex. -/
theorem mem_colourings_odd (N : ℕ) (hN : Odd N) (ends : V → Fin 3 → E) (leg : P → E)
    (colour : P → ℕ) (σ : E → ℕ) :
    σ ∈ colourings N ends leg colour ↔ (∀ e, Even (σ e) ∧ σ e + 2 ≤ N) ∧
      (∀ v, σ (ends v 0) ≤ σ (ends v 1) + σ (ends v 2) ∧
        σ (ends v 1) ≤ σ (ends v 0) + σ (ends v 2) ∧
        σ (ends v 2) ≤ σ (ends v 0) + σ (ends v 1) ∧
        σ (ends v 0) + σ (ends v 1) + σ (ends v 2) + 4 ≤ 2 * N) ∧
      ∀ x, σ (leg x) = colour x := by
  simp only [colourings, colourLevel_of_odd hN, Set.mem_ofPred_eq, hN, true_implies]
  constructor
  · rintro ⟨hI, hv, hl⟩
    refine ⟨fun e => ⟨(hI e).2, (hI e).1⟩, fun v => ?_, hl⟩
    have := hv v
    unfold TuraevViro.Admissible at this
    omega
  · rintro ⟨hI, hv, hl⟩
    refine ⟨fun e => ⟨(hI e).2, (hI e).1⟩, fun v => ?_, hl⟩
    have h0 := hI (ends v 0)
    have h1 := hI (ends v 1)
    have h2 := hI (ends v 2)
    have := hv v
    exact ⟨h0.2, h1.2, h2.2, by omega, by omega, by omega, (h0.1.add h1.1).add h2.1, by omega⟩

/-- At the level `2 r` the definition gives back the labellings of the `SU(2)` theory: every
colour between `0` and `r - 2`, of either parity, and at every vertex the triangle inequalities,
an even sum and at most `2 r - 4`. -/
theorem mem_colourings_two_mul (r : ℕ) (h2 : 2 ≤ r) (ends : V → Fin 3 → E) (leg : P → E)
    (colour : P → ℕ) (σ : E → ℕ) :
    σ ∈ colourings (2 * r) ends leg colour ↔ (∀ e, σ e ≤ r - 2) ∧
      (∀ v, (σ (ends v 0) ≤ σ (ends v 1) + σ (ends v 2) ∧
        σ (ends v 1) ≤ σ (ends v 0) + σ (ends v 2) ∧
        σ (ends v 2) ≤ σ (ends v 0) + σ (ends v 1)) ∧
        Even (σ (ends v 0) + σ (ends v 1) + σ (ends v 2)) ∧
        σ (ends v 0) + σ (ends v 1) + σ (ends v 2) ≤ 2 * r - 4) ∧
      ∀ x, σ (leg x) = colour x := by
  simp only [colourings, colourLevel_two_mul, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hI, hv, hl⟩
    refine ⟨fun e => by have := (hI e).1; omega, fun v => ?_, hl⟩
    obtain ⟨-, -, -, h1, h2, h3, h4, h5⟩ := hv v
    exact ⟨by omega, h4, by omega⟩
  · rintro ⟨hI, hv, hl⟩
    refine ⟨fun e => ⟨by have := hI e; omega, fun h => ?_⟩, fun v => ?_, hl⟩
    · exact absurd (even_two_mul r) (Nat.not_even_iff_odd.2 h)
    · obtain ⟨h1, h2, h3⟩ := hv v
      have := hI (ends v 0)
      have := hI (ends v 1)
      have := hI (ends v 2)
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, h2, by omega⟩

/-- At an odd level `N ≥ 3` the definition gives back the colourings of the source that index the
basis: each colour is even and lies between `0` and `N - 2`, the colours `a`, `b`, `c` at a vertex
satisfy `|a - c| ≤ b ≤ a + c` and have sum at most `2 N - 4`, and the edges at the banded points
have their colours. -/
theorem mem_colourings_iff_of_odd (N : ℕ) (hN : Odd N) (h3 : 3 ≤ N) (ends : V → Fin 3 → E)
    (leg : P → E) (colour : P → ℕ) (σ : E → ℕ) :
    σ ∈ colourings N ends leg colour ↔ (∀ e, Even (σ e) ∧ σ e ≤ N - 2) ∧
      (∀ v, |(σ (ends v 0) : ℤ) - σ (ends v 2)| ≤ σ (ends v 1) ∧
        σ (ends v 1) ≤ σ (ends v 0) + σ (ends v 2) ∧
        σ (ends v 0) + σ (ends v 1) + σ (ends v 2) ≤ 2 * N - 4) ∧
      ∀ x, σ (leg x) = colour x := by
  rw [mem_colourings_odd N hN]
  constructor
  · rintro ⟨hI, hv, hl⟩
    refine ⟨fun e => ⟨(hI e).1, by have := (hI e).2; omega⟩, fun v => ?_, hl⟩
    have := hv v
    rw [abs_le]
    omega
  · rintro ⟨hI, hv, hl⟩
    refine ⟨fun e => ⟨(hI e).1, by have := (hI e).2; omega⟩, fun v => ?_, hl⟩
    obtain ⟨h, h', h''⟩ := hv v
    rw [abs_le] at h
    omega

/-- The largest colour at an odd level `N ≥ 3` is `N - 3`. -/
theorem apply_le_of_mem_colourings {N : ℕ} (hN : Odd N) {ends : V → Fin 3 → E} {leg : P → E}
    {colour : P → ℕ} {σ : E → ℕ} (hσ : σ ∈ colourings N ends leg colour) (e : E) :
    σ e + 3 ≤ N := by
  obtain ⟨⟨k, hk⟩, hle⟩ := ((mem_colourings_odd N hN ends leg colour σ).1 hσ).1 e
  obtain ⟨m, hm⟩ := hN
  omega

/-- Without banded points, at an odd level `N ≥ 3`: the colourings are the maps from the edges to
the even numbers `0, 2, …, N - 3` whose three values at each vertex satisfy the triangle
inequalities and have sum at most `2 N - 4`. -/
theorem mem_colourings_iff_of_isEmpty [IsEmpty P] (N : ℕ) (hN : Odd N) (h3 : 3 ≤ N)
    (ends : V → Fin 3 → E) (leg : P → E) (colour : P → ℕ) (σ : E → ℕ) :
    σ ∈ colourings N ends leg colour ↔ (∀ e, Even (σ e) ∧ σ e ≤ N - 3) ∧
      ∀ v, σ (ends v 0) ≤ σ (ends v 1) + σ (ends v 2) ∧
        σ (ends v 1) ≤ σ (ends v 0) + σ (ends v 2) ∧
        σ (ends v 2) ≤ σ (ends v 0) + σ (ends v 1) ∧
        σ (ends v 0) + σ (ends v 1) + σ (ends v 2) ≤ 2 * N - 4 := by
  rw [mem_colourings_odd N hN]
  obtain ⟨m, rfl⟩ := hN
  constructor
  · rintro ⟨hI, hv, -⟩
    refine ⟨fun e => ⟨(hI e).1, ?_⟩, fun v => ?_⟩
    · obtain ⟨⟨k, hk⟩, hle⟩ := hI e
      omega
    · have := hv v
      omega
  · rintro ⟨hI, hv⟩
    refine ⟨fun e => ⟨(hI e).1, ?_⟩, fun v => ?_, fun x => isEmptyElim x⟩
    · obtain ⟨⟨k, hk⟩, hle⟩ := hI e
      omega
    · have := hv v
      obtain ⟨⟨k, hk⟩, hle⟩ := hI (ends v 0)
      omega

/-- At an odd level `N` the colourings are the even ones among all the admissible colourings for
the same bound, which are those at the level `2 N`. -/
theorem mem_colourings_iff_even_of_odd {N : ℕ} (hN : Odd N) (ends : V → Fin 3 → E) (leg : P → E)
    (colour : P → ℕ) (σ : E → ℕ) :
    σ ∈ colourings N ends leg colour ↔
      σ ∈ colourings (2 * N) ends leg colour ∧ ∀ e, Even (σ e) := by
  simp only [colourings, colourLevel_of_odd hN, colourLevel_two_mul, Set.mem_ofPred_eq, hN,
    true_implies]
  exact ⟨fun ⟨h, hv, hl⟩ => ⟨⟨fun e => ⟨(h e).1, fun _ => (h e).2⟩, hv, hl⟩, fun e => (h e).2⟩,
    fun ⟨⟨h, hv, hl⟩, he⟩ => ⟨fun e => ⟨(h e).1, he e⟩, hv, hl⟩⟩

/-- **Odd colours at an odd level.**  An admissible colouring with colours of both parities
becomes one of the colourings at the odd level `N` when each odd colour `c` is replaced by
`N - 2 - c`, also at the banded points; what is lost is the set of the edges of odd colours, any
set of edges that is closed at the vertices: a colouring by `0` and `1` at the level `6`. -/
theorem mem_colourings_two_mul_iff_of_odd {N : ℕ} (hN : Odd N) (ends : V → Fin 3 → E)
    (leg : P → E) (colour : P → ℕ) (hc : ∀ x, colour x + 2 ≤ N) (σ : E → ℕ)
    (hσ : ∀ e, σ e + 2 ≤ N) :
    σ ∈ colourings (2 * N) ends leg colour ↔
      (fun e => if Even (σ e) then σ e else N - 2 - σ e) ∈ colourings N ends leg
        (fun x => if Even (colour x) then colour x else N - 2 - colour x) ∧
      (fun e => σ e % 2) ∈ colourings 6 ends leg fun x => colour x % 2 := by
  have h6 : colourLevel 6 = 3 := colourLevel_two_mul 3
  have hn : ¬Odd 6 := by decide
  have key : ∀ a b c : ℕ, a + 2 ≤ N → b + 2 ≤ N → c + 2 ≤ N →
      (TuraevViro.Admissible N a b c ↔
        TuraevViro.Admissible N (if Even a then a else N - 2 - a) (if Even b then b else N - 2 - b)
          (if Even c then c else N - 2 - c) ∧
        TuraevViro.Admissible 3 (a % 2) (b % 2) (c % 2)) := by
    intro a b c ha hb hc
    obtain ⟨m, rfl⟩ := hN
    unfold TuraevViro.Admissible
    simp only [Nat.even_iff]
    split_ifs <;> omega
  simp only [colourings, colourLevel_of_odd hN, colourLevel_two_mul, Set.mem_ofPred_eq, hN,
    true_implies, h6, hn, false_implies, and_true]
  constructor
  · rintro ⟨-, hv, hl⟩
    refine ⟨⟨fun e => ?_, fun v => ((key _ _ _ (hσ _) (hσ _) (hσ _)).1 (hv v)).1, fun x => ?_⟩,
      fun e => ?_, fun v => ((key _ _ _ (hσ _) (hσ _) (hσ _)).1 (hv v)).2, fun x => ?_⟩
    · have := hσ e
      obtain ⟨m, rfl⟩ := hN
      simp only [Nat.even_iff]
      split_ifs <;> omega
    · rw [hl x]
    · omega
    · rw [hl x]
  · rintro ⟨⟨-, hv, hl⟩, -, hv', hl'⟩
    refine ⟨fun e => ⟨hσ e, fun h => absurd (even_two_mul N) (Nat.not_even_iff_odd.2 h)⟩,
      fun v => (key _ _ _ (hσ _) (hσ _) (hσ _)).2 ⟨hv v, hv' v⟩, fun x => ?_⟩
    have h1 := hl x
    have h2 := hl' x
    have := hσ (leg x)
    have := hc x
    simp only [Nat.even_iff] at h1
    split_ifs at h1 <;> omega

/-- At an odd level `N` there are more admissible colourings with colours of both parities than
vectors in a basis, by the factor that belongs to the level `6`, which is `2 ^ g` for a closed
surface of genus `g`.  Banded points may have odd colours at the level `2 N`; such a colour `c`
stands for `N - 2 - c` at the level `N`. -/
theorem ncard_colourings_two_mul_of_odd {N : ℕ} (hN : Odd N) (ends : V → Fin 3 → E)
    (leg : P → E) (colour : P → ℕ) (hc : ∀ x, colour x + 2 ≤ N) :
    (colourings (2 * N) ends leg colour).ncard =
      (colourings N ends leg fun x =>
          if Even (colour x) then colour x else N - 2 - colour x).ncard *
        (colourings 6 ends leg fun x => colour x % 2).ncard := by
  have hle : ∀ σ ∈ colourings (2 * N) ends leg colour, ∀ e, σ e + 2 ≤ N := fun σ hσ e => by
    have := (hσ.1 e).1
    rwa [colourLevel_two_mul] at this
  rw [← Set.ncard_prod]
  refine Set.ncard_congr
    (fun σ _ => (fun e => if Even (σ e) then σ e else N - 2 - σ e, fun e => σ e % 2))
    (fun σ hσ => (mem_colourings_two_mul_iff_of_odd hN ends leg colour hc σ (hle σ hσ)).1 hσ)
    (fun σ τ hσ hτ h => ?_) fun ⟨τ, z⟩ ⟨hτ, hz⟩ => ?_
  · funext e
    have h1 := congrFun (Prod.ext_iff.1 h).1 e
    have h2 := congrFun (Prod.ext_iff.1 h).2 e
    have := hle σ hσ e
    have := hle τ hτ e
    simp only [Nat.even_iff] at h1 h2
    split_ifs at h1 <;> omega
  · have hτ' : ∀ e, _ := fun e => hτ.1 e
    have hz' : ∀ e, z e + 2 ≤ colourLevel 6 := fun e => (hz.1 e).1
    rw [show colourLevel 6 = 3 from colourLevel_two_mul 3] at hz'
    simp only [colourLevel_of_odd hN, hN, true_implies, Nat.even_iff] at hτ'
    obtain ⟨m, rfl⟩ := hN
    have key : ∀ e, (if Even (if z e = 0 then τ e else 2 * m + 1 - 2 - τ e) then
        (if z e = 0 then τ e else 2 * m + 1 - 2 - τ e) else
        2 * m + 1 - 2 - (if z e = 0 then τ e else 2 * m + 1 - 2 - τ e)) = τ e ∧
        (if z e = 0 then τ e else 2 * m + 1 - 2 - τ e) % 2 = z e ∧
        (if z e = 0 then τ e else 2 * m + 1 - 2 - τ e) + 2 ≤ 2 * m + 1 := fun e => by
      have := hτ' e
      have := hz' e
      simp only [Nat.even_iff]
      split_ifs <;> omega
    refine ⟨fun e => if z e = 0 then τ e else 2 * m + 1 - 2 - τ e,
      (mem_colourings_two_mul_iff_of_odd (odd_two_mul_add_one m) ends leg colour hc _
        fun e => (key e).2.2).2 ⟨?_, ?_⟩, ?_⟩
    · simpa only [fun e => (key e).1] using hτ
    · simpa only [fun e => (key e).2.1] using hz
    · exact Prod.ext (funext fun e => (key e).1) (funext fun e => (key e).2.1)

/-- The zero colouring is a colouring at every level at which there is a colour, on every graph
whose banded points have the colour zero. -/
theorem zero_mem_colourings (N : ℕ) (hN : 2 ≤ colourLevel N) (ends : V → Fin 3 → E)
    (leg : P → E) : (fun _ => 0) ∈ colourings N ends leg fun _ => 0 :=
  ⟨fun _ => ⟨by omega, fun _ => ⟨0, rfl⟩⟩,
    fun _ => ⟨by omega, by omega, by omega, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, ⟨0, rfl⟩,
      by dsimp only; omega⟩,
    fun _ => rfl⟩

/-- Below the level `2` a graph with at least one edge has no colouring. -/
theorem colourings_eq_empty [Nonempty E] (N : ℕ) (hN : N < 2) (ends : V → Fin 3 → E)
    (leg : P → E) (colour : P → ℕ) : colourings N ends leg colour = ∅ := by
  ext σ
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hI, -⟩
  have := (hI (Classical.arbitrary E)).1
  have := colourLevel_le N
  omega

/-- An edge that ends at a banded point carries the colour of that point, so this colour is at
most the bound less two, and even at an odd level, as soon as there is a colouring. -/
theorem apply_leg_of_mem_colourings {N : ℕ} {ends : V → Fin 3 → E} {leg : P → E}
    {colour : P → ℕ} {σ : E → ℕ} (hσ : σ ∈ colourings N ends leg colour) (x : P) :
    σ (leg x) = colour x ∧ colour x + 2 ≤ colourLevel N ∧ (Odd N → Even (colour x)) := by
  have h := hσ.2.2 x
  have h' := hσ.1 (leg x)
  rw [h] at h'
  exact ⟨h, h'⟩

/-- An edge between two banded points of different colours has no colouring. -/
theorem colourings_eq_empty_of_leg_eq (N : ℕ) (ends : V → Fin 3 → E) (leg : P → E)
    (colour : P → ℕ) {x y : P} (hxy : leg x = leg y) (hc : colour x ≠ colour y) :
    colourings N ends leg colour = ∅ := by
  ext σ
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hσ
  apply hc
  rw [← hσ.2.2 x, ← hσ.2.2 y, hxy]

/-- If every edge ends at a banded point there is at most one colouring. -/
theorem eq_of_mem_colourings_of_surjective {N : ℕ} {ends : V → Fin 3 → E} {leg : P → E}
    {colour : P → ℕ} (hleg : Function.Surjective leg) {σ τ : E → ℕ}
    (hσ : σ ∈ colourings N ends leg colour) (hτ : τ ∈ colourings N ends leg colour) : σ = τ := by
  funext e
  obtain ⟨x, rfl⟩ := hleg e
  rw [hσ.2.2 x, hτ.2.2 x]

/-- The colourings do not depend on the order in which the three half-edges at a vertex are
listed. -/
theorem colourings_comp_perm (N : ℕ) (ends : V → Fin 3 → E) (leg : P → E) (colour : P → ℕ)
    (π : V → Equiv.Perm (Fin 3)) :
    colourings N (fun v i => ends v (π v i)) leg colour = colourings N ends leg colour := by
  have key : ∀ (τ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℕ),
      TuraevViro.Admissible (colourLevel N) (x 0) (x 1) (x 2) →
      TuraevViro.Admissible (colourLevel N) (x (τ 0)) (x (τ 1)) (x (τ 2)) := by
    intro τ x h
    unfold TuraevViro.Admissible at h ⊢
    have hτ : ∀ i j : Fin 3, τ i = τ j → i = j := fun i j h => τ.injective h
    have e0 := hτ 0 1
    have e1 := hτ 0 2
    have e2 := hτ 1 2
    rw [Nat.even_iff] at h ⊢
    generalize τ 0 = a at e0 e1 e2 ⊢
    generalize τ 1 = b at e0 e1 e2 ⊢
    generalize τ 2 = c at e0 e1 e2 ⊢
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      first
      | exact absurd (e0 rfl) (by decide)
      | exact absurd (e1 rfl) (by decide)
      | exact absurd (e2 rfl) (by decide)
      | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; omega)
  ext σ
  constructor
  · rintro ⟨hI, hv, hl⟩
    refine ⟨hI, fun v => ?_, hl⟩
    have := key (π v).symm (fun i => σ (ends v (π v i))) (hv v)
    simpa using this
  · rintro ⟨hI, hv, hl⟩
    exact ⟨hI, fun v => key (π v) (fun i => σ (ends v i)) (hv v), hl⟩

/-- Relabelling the edges by a bijection transports the colourings. -/
theorem mem_colourings_comp_equiv {E' : Type*} (N : ℕ) (ends : V → Fin 3 → E) (leg : P → E)
    (colour : P → ℕ) (f : E ≃ E') (σ : E' → ℕ) :
    σ ∈ colourings N (fun v i => f (ends v i)) (fun x => f (leg x)) colour ↔
      (σ ∘ f) ∈ colourings N ends leg colour := by
  constructor
  · rintro ⟨hI, hv, hl⟩
    exact ⟨fun e => hI (f e), hv, hl⟩
  · rintro ⟨hI, hv, hl⟩
    refine ⟨fun e => ?_, hv, hl⟩
    have := hI (f.symm e)
    simpa using this

/-- A finite graph has finitely many colourings. -/
theorem finite_colourings [Finite E] (N : ℕ) (ends : V → Fin 3 → E) (leg : P → E)
    (colour : P → ℕ) : (colourings N ends leg colour).Finite := by
  refine (Set.Finite.pi' (fun _ : E => Set.finite_Iio N)).subset ?_
  intro σ hσ e
  have := (hσ.1 e).1
  have := colourLevel_le N
  simp only [Set.mem_Iio]
  omega

/-- A colouring at an odd level is a colouring at every higher odd level. -/
theorem colourings_mono {N M : ℕ} (h : N ≤ M) (hN : Odd N) (hM : Odd M) (ends : V → Fin 3 → E)
    (leg : P → E) (colour : P → ℕ) :
    colourings N ends leg colour ⊆ colourings M ends leg colour := by
  intro σ hσ
  obtain ⟨hI, hv, hl⟩ := (mem_colourings_odd N hN ends leg colour σ).1 hσ
  refine (mem_colourings_odd M hM ends leg colour σ).2
    ⟨fun e => ⟨(hI e).1, by have := (hI e).2; omega⟩, fun v => ?_, hl⟩
  have := hv v
  omega

end Properties

section Counting

variable {V E P : Type*} [Fintype V] [Fintype E] [Fintype P] [DecidableEq E]

/-- The colours at an odd level `N` are the doubles of the numbers below `n` as soon as
`N ≤ 2 n + 1`, so the colourings are counted by a finite search over the maps from the edges to
`Fin n`. -/
theorem ncard_colourings_eq_card_filter (N : ℕ) (ends : V → Fin 3 → E) (leg : P → E)
    (colour : P → ℕ) (n : ℕ) (hN : Odd N) (hn : N ≤ 2 * n + 1) :
    (colourings N ends leg colour).ncard =
      (Finset.univ.filter fun τ : E → Fin n =>
        (fun e => 2 * (τ e : ℕ)) ∈ colourings N ends leg colour).card := by
  have hinj : Function.Injective fun (τ : E → Fin n) (e : E) => 2 * (τ e : ℕ) := by
    intro τ τ' h
    funext e
    have := congrFun h e
    simp only at this
    exact Fin.ext (by omega)
  have himg : colourings N ends leg colour =
      (fun (τ : E → Fin n) (e : E) => 2 * (τ e : ℕ)) ''
        ((Finset.univ.filter fun τ : E → Fin n =>
          (fun e => 2 * (τ e : ℕ)) ∈ colourings N ends leg colour : Finset (E → Fin n)) :
          Set (E → Fin n)) := by
    ext σ
    constructor
    · intro hσ
      have hk : ∀ e, σ e / 2 < n ∧ 2 * (σ e / 2) = σ e := by
        intro e
        obtain ⟨⟨k, hk⟩, hle⟩ := ((mem_colourings_odd N hN ends leg colour σ).1 hσ).1 e
        omega
      have hσ' : (fun e => 2 * (σ e / 2)) = σ := funext fun e => (hk e).2
      refine ⟨fun e => ⟨σ e / 2, (hk e).1⟩, ?_, hσ'⟩
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      rw [hσ']
      exact hσ
    · rintro ⟨τ, hτ, rfl⟩
      simpa using hτ
  have hcard := congrArg Set.ncard himg
  rw [Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset] at hcard
  exact hcard

/-- The colours at the level `2 r` are below `n` as soon as `r ≤ n + 1`, so the colourings are
counted by a finite search over the maps from the edges to `Fin n`. -/
theorem ncard_colourings_two_mul_eq_card_filter (r : ℕ) (ends : V → Fin 3 → E) (leg : P → E)
    (colour : P → ℕ) (n : ℕ) (hn : r ≤ n + 1) :
    (colourings (2 * r) ends leg colour).ncard =
      (Finset.univ.filter fun τ : E → Fin n =>
        (fun e => (τ e : ℕ)) ∈ colourings (2 * r) ends leg colour).card := by
  have hinj : Function.Injective fun (τ : E → Fin n) (e : E) => (τ e : ℕ) :=
    fun τ τ' h => funext fun e => Fin.ext (congrFun h e)
  have himg : colourings (2 * r) ends leg colour =
      (fun (τ : E → Fin n) (e : E) => (τ e : ℕ)) ''
        ((Finset.univ.filter fun τ : E → Fin n =>
          (fun e => (τ e : ℕ)) ∈ colourings (2 * r) ends leg colour : Finset (E → Fin n)) :
          Set (E → Fin n)) := by
    ext σ
    constructor
    · intro hσ
      have hk : ∀ e, σ e < n := by
        intro e
        have := (hσ.1 e).1
        rw [colourLevel_two_mul] at this
        omega
      refine ⟨fun e => ⟨σ e, hk e⟩, ?_, rfl⟩
      simpa using hσ
    · rintro ⟨τ, hτ, rfl⟩
      simpa using hτ
  have hcard := congrArg Set.ncard himg
  rw [Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset] at hcard
  exact hcard

end Counting

section Values

/-- On the circle there is no condition at vertices: a colouring is the choice of one colour. -/
theorem colourings_circle (N : ℕ) :
    colourings N (![] : Fin 0 → Fin 3 → Fin 1) Empty.elim Empty.elim =
      {σ | σ 0 + 2 ≤ colourLevel N ∧ (Odd N → Even (σ 0))} := by
  ext σ
  constructor
  · rintro ⟨hI, -⟩
    exact hI 0
  · intro h
    refine ⟨fun e => ?_, fun v => v.elim0, fun x => x.elim⟩
    rw [Subsingleton.elim e 0]
    exact h

/-- Genus one: at every odd level `N` the circle has `(N - 1) / 2` colourings, one for each
colour, as many as the dimension of the space of the torus. -/
theorem ncard_colourings_circle (N : ℕ) (hN : Odd N) :
    (colourings N (![] : Fin 0 → Fin 3 → Fin 1) Empty.elim Empty.elim).ncard = (N - 1) / 2 := by
  obtain ⟨m, rfl⟩ := hN
  have himg : colourings (2 * m + 1) (![] : Fin 0 → Fin 3 → Fin 1) Empty.elim Empty.elim =
      (fun (k : ℕ) (_ : Fin 1) => 2 * k) '' (Finset.range m : Set ℕ) := by
    rw [colourings_circle, colourLevel_of_odd (odd_two_mul_add_one m)]
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_range, Set.mem_Iio]
    constructor
    · rintro ⟨hle, hev⟩
      obtain ⟨k, hk⟩ := hev (odd_two_mul_add_one m)
      refine ⟨k, by omega, ?_⟩
      funext e
      rw [Subsingleton.elim e 0, hk]
      omega
    · rintro ⟨k, hk, rfl⟩
      exact ⟨show 2 * k + 2 ≤ 2 * m + 1 by omega, fun _ => ⟨k, two_mul k⟩⟩
  have hinj : Function.Injective fun (k : ℕ) (_ : Fin 1) => 2 * k := by
    intro k l h
    have := congrFun h 0
    simpa using this
  rw [himg, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, Finset.card_range]
  omega

/-- Genus one at an even level `2 r`: the circle has `r - 1` colourings, the colours `0, …, r - 2`
of both parities, as many as the dimension of the space of the torus. -/
theorem ncard_colourings_circle_two_mul (r : ℕ) :
    (colourings (2 * r) (![] : Fin 0 → Fin 3 → Fin 1) Empty.elim Empty.elim).ncard = r - 1 := by
  have himg : colourings (2 * r) (![] : Fin 0 → Fin 3 → Fin 1) Empty.elim Empty.elim =
      (fun (k : ℕ) (_ : Fin 1) => k) '' (Finset.range (r - 1) : Set ℕ) := by
    rw [colourings_circle, colourLevel_two_mul]
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_range, Set.mem_Iio]
    constructor
    · rintro ⟨hle, -⟩
      refine ⟨σ 0, by omega, ?_⟩
      funext e
      rw [Subsingleton.elim e 0]
    · rintro ⟨k, hk, rfl⟩
      exact ⟨show k + 2 ≤ r by omega,
        fun h => absurd (even_two_mul r) (Nat.not_even_iff_odd.2 h)⟩
  have hinj : Function.Injective fun (k : ℕ) (_ : Fin 1) => k := fun k l h => congrFun h 0
  rw [himg, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, Finset.card_range]

/-- The torus with one banded point: at the level `2 m + 1`, for the colour `2 c` of the point, the
tadpole has `m - c` colourings, the colours of the loop running from `c` to `2 m - 2 - c` in
steps of two, for even and for odd `c` alike. -/
theorem ncard_colourings_tadpole (m c : ℕ) :
    (colourings (2 * m + 1) (![![0, 0, 1]] : Fin 1 → Fin 3 → Fin 2) (fun _ : Fin 1 => 1)
      fun _ => 2 * c).ncard = m - c := by
  have himg : colourings (2 * m + 1) (![![0, 0, 1]] : Fin 1 → Fin 3 → Fin 2)
      (fun _ : Fin 1 => 1) (fun _ => 2 * c) =
      (fun k : ℕ => ![2 * k, 2 * c]) '' (Finset.Ico ((c + 1) / 2) ((c + 1) / 2 + (m - c)) : Set ℕ) := by
    ext σ
    rw [mem_colourings_odd _ (odd_two_mul_add_one m)]
    simp only [Set.mem_image, Finset.coe_Ico, Set.mem_Ico]
    constructor
    · rintro ⟨hI, hv, hl⟩
      obtain ⟨⟨k, hk⟩, hle⟩ := hI 0
      have h1 : σ 1 = 2 * c := hl 0
      have h1' := (hI 1).2
      have h0 := hv 0
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0
      refine ⟨k, by omega, ?_⟩
      funext e
      fin_cases e
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        omega
      · exact h1.symm
    · rintro ⟨k, hk, rfl⟩
      refine ⟨fun e => ?_, fun v => ?_, fun _ => rfl⟩
      · fin_cases e <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
          Matrix.cons_val_one] <;> exact ⟨even_two_mul _, by omega⟩
      · rw [Subsingleton.elim v 0]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        omega
  have hinj : Function.Injective fun k : ℕ => ![2 * k, 2 * c] := by
    intro k l h
    have := congrFun h 0
    simpa using this
  rw [himg, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, Nat.card_Ico]
  omega

/-- Genus two at the level `3`: the zero colouring is the only colouring of the theta graph. -/
theorem ncard_colourings_theta_three :
    (colourings 3 (fun _ i => i : Fin 2 → Fin 3 → Fin 3) Empty.elim Empty.elim).ncard = 1 := by
  rw [ncard_colourings_eq_card_filter 3 _ _ _ 1 (by decide) (by omega)]
  decide

/-- Genus two at the level `5`: the theta graph has five colourings, the Verlinde dimension. -/
theorem ncard_colourings_theta_five :
    (colourings 5 (fun _ i => i : Fin 2 → Fin 3 → Fin 3) Empty.elim Empty.elim).ncard = 5 := by
  rw [ncard_colourings_eq_card_filter 5 _ _ _ 2 (by decide) (by omega)]
  decide

/-- Genus two at the level `5`: the dumbbell graph has five colourings as well. -/
theorem ncard_colourings_dumbbell_five :
    (colourings 5 (![![0, 0, 2], ![1, 1, 2]] : Fin 2 → Fin 3 → Fin 3)
      Empty.elim Empty.elim).ncard = 5 := by
  rw [ncard_colourings_eq_card_filter 5 _ _ _ 2 (by decide) (by omega)]
  decide

/-- Genus two at the level `7`: the theta graph has fourteen colourings. -/
theorem ncard_colourings_theta_seven :
    (colourings 7 (fun _ i => i : Fin 2 → Fin 3 → Fin 3) Empty.elim Empty.elim).ncard = 14 := by
  rw [ncard_colourings_eq_card_filter 7 _ _ _ 3 (by decide) (by omega)]
  decide

/-- Genus two at the level `7`: the dumbbell graph has fourteen colourings. -/
theorem ncard_colourings_dumbbell_seven :
    (colourings 7 (![![0, 0, 2], ![1, 1, 2]] : Fin 2 → Fin 3 → Fin 3)
      Empty.elim Empty.elim).ncard = 14 := by
  rw [ncard_colourings_eq_card_filter 7 _ _ _ 3 (by decide) (by omega)]
  decide

/-- Genus two at the level `9`: the theta graph has thirty colourings. -/
theorem ncard_colourings_theta_nine :
    (colourings 9 (fun _ i => i : Fin 2 → Fin 3 → Fin 3) Empty.elim Empty.elim).ncard = 30 := by
  rw [ncard_colourings_eq_card_filter 9 _ _ _ 4 (by decide) (by omega)]
  decide

/-- Genus three at the level `5`: the complete graph on four vertices has fifteen colourings. -/
theorem ncard_colourings_tetrahedron_five :
    (colourings 5 (![![0, 1, 2], ![0, 3, 4], ![1, 3, 5], ![2, 4, 5]] : Fin 4 → Fin 3 → Fin 6)
      Empty.elim Empty.elim).ncard = 15 := by
  rw [ncard_colourings_eq_card_filter 5 _ _ _ 2 (by decide) (by omega)]
  decide

/-- The sphere with three banded points of colours `2`, `2`, `4` at the level `7`: the tripod has
exactly one colouring. -/
theorem ncard_colourings_tripod_seven :
    (colourings 7 (fun _ i => i : Fin 1 → Fin 3 → Fin 3) id ![2, 2, 4]).ncard = 1 := by
  rw [ncard_colourings_eq_card_filter 7 _ _ _ 3 (by decide) (by omega)]
  decide

/-- The sphere with three banded points of colours `4`, `4`, `4` at the level `7`: the sum of the
colours exceeds `2 N - 4`, and the tripod has no colouring. -/
theorem colourings_tripod_seven_eq_empty :
    colourings 7 (fun _ i => i : Fin 1 → Fin 3 → Fin 3) id ![4, 4, 4] = ∅ := by
  ext σ
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hσ
  obtain ⟨-, hv, hl⟩ := (mem_colourings_odd 7 (by decide) _ _ _ σ).1 hσ
  have h0 := hl 0
  have h1 := hl 1
  have h2 := hl 2
  have := hv 0
  simp only [id, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 this
  omega

/-- The sphere with two banded points of colours `a` and `b`: at an odd level the segment has a
colouring exactly when `a = b` is even and at most `N - 2`. -/
theorem colourings_segment_nonempty_iff (N a b : ℕ) (hN : Odd N) :
    (colourings N (![] : Fin 0 → Fin 3 → Fin 1) (fun _ : Fin 2 => 0) ![a, b]).Nonempty ↔
      a = b ∧ Even a ∧ a + 2 ≤ N := by
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨hI, -, hl⟩ := (mem_colourings_odd N hN _ _ _ σ).1 hσ
    have h0 := hl 0
    have h1 := hl 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have := hI 0
    rw [h0] at this
    exact ⟨h0.symm.trans h1, this⟩
  · rintro ⟨rfl, ha, hle⟩
    refine ⟨fun _ => a, (mem_colourings_odd N hN _ _ _ _).2
      ⟨fun _ => ⟨ha, hle⟩, fun v => v.elim0, fun x => ?_⟩⟩
    fin_cases x <;> rfl

/-- Genus two at the levels `6`, `8` and `10`: the theta graph has `4`, `10` and `20` colourings,
the dimensions `(r - 1) r (r + 1) / 6` of the `SU(2)` theory, in which odd colours occur. -/
theorem ncard_colourings_theta_even :
    (colourings (2 * 3) (fun _ i => i : Fin 2 → Fin 3 → Fin 3) Empty.elim Empty.elim).ncard = 4 ∧
    (colourings (2 * 4) (fun _ i => i : Fin 2 → Fin 3 → Fin 3) Empty.elim Empty.elim).ncard = 10 ∧
    (colourings (2 * 5) (fun _ i => i : Fin 2 → Fin 3 → Fin 3) Empty.elim Empty.elim).ncard = 20 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [ncard_colourings_two_mul_eq_card_filter 3 _ _ _ 2 (by omega)]
    decide
  · rw [ncard_colourings_two_mul_eq_card_filter 4 _ _ _ 3 (by omega)]
    decide
  · rw [ncard_colourings_two_mul_eq_card_filter 5 _ _ _ 4 (by omega)]
    decide

/-- Genus two at the level `8`: the dumbbell graph has as many colourings as the theta graph. -/
theorem ncard_colourings_dumbbell_eight :
    (colourings (2 * 4) (![![0, 0, 2], ![1, 1, 2]] : Fin 2 → Fin 3 → Fin 3)
      Empty.elim Empty.elim).ncard = 10 := by
  rw [ncard_colourings_two_mul_eq_card_filter 4 _ _ _ 3 (by omega)]
  decide

/-- Genus three at the level `6`: eight colourings, the dimension of the theory of level one. -/
theorem ncard_colourings_tetrahedron_six :
    (colourings (2 * 3) (![![0, 1, 2], ![0, 3, 4], ![1, 3, 5], ![2, 4, 5]] : Fin 4 → Fin 3 → Fin 6)
      Empty.elim Empty.elim).ncard = 8 := by
  rw [ncard_colourings_two_mul_eq_card_filter 3 _ _ _ 2 (by omega)]
  decide

/-- The incidences of the tree with four banded points: `0`, `1` meet at one vertex and `2`,
`3` at the other, and `4` joins the two vertices. -/
private def fourPointed : Fin 2 → Fin 3 → Fin 5 := ![![0, 1, 4], ![2, 3, 4]]

/-- The sphere with banded points of colours `1, 1, 2, 2` at a level `2 r ≥ 10`: exactly two
colourings, the middle edge having the colour `0` or `2`. -/
theorem colourings_fourPointed_two_mul (r : ℕ) (hr : 5 ≤ r) :
    colourings (2 * r) fourPointed (Fin.castSucc : Fin 4 → Fin 5) ![1, 1, 2, 2] =
      {![1, 1, 2, 2, 0], ![1, 1, 2, 2, 2]} := by
  ext σ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hσ
    obtain ⟨-, hv, hl⟩ :=
      (mem_colourings_two_mul r (by omega) fourPointed Fin.castSucc ![1, 1, 2, 2] σ).1 hσ
    have h0 : σ 0 = 1 := hl 0
    have h1 : σ 1 = 1 := hl 1
    have h2 : σ 2 = 2 := hl 2
    have h3 : σ 3 = 2 := hl 3
    obtain ⟨⟨-, -, h⟩, he, -⟩ := hv 0
    change σ 4 ≤ σ 0 + σ 1 at h
    change Even (σ 0 + σ 1 + σ 4) at he
    rw [Nat.even_iff] at he
    have h4 : σ 4 = 0 ∨ σ 4 = 2 := by omega
    refine h4.imp ?_ ?_ <;> intro h4 <;> funext e <;> fin_cases e <;> assumption
  · intro hσ
    refine (mem_colourings_two_mul r (by omega) fourPointed Fin.castSucc ![1, 1, 2, 2] σ).2
      ⟨fun e => ?_, fun v => ?_, fun x => ?_⟩
    · rcases hσ with rfl | rfl <;> fin_cases e <;> simp <;> omega
    · rcases hσ with rfl | rfl <;> fin_cases v <;> simp [fourPointed, Nat.even_iff] <;> omega
    · rcases hσ with rfl | rfl <;> fin_cases x <;> rfl

/-- The sphere with banded points of colours `p - 3, p - 3, 2, 2` at an odd level `p = 2 m + 1 ≥ 5`:
again exactly two colourings, the middle edge having the colour `0` or `2`.  At such a level all
colours are even, also those of the banded points. -/
theorem colourings_fourPointed_odd (m : ℕ) (hm : 2 ≤ m) :
    colourings (2 * m + 1) fourPointed (Fin.castSucc : Fin 4 → Fin 5)
        ![2 * m - 2, 2 * m - 2, 2, 2] =
      {![2 * m - 2, 2 * m - 2, 2, 2, 0], ![2 * m - 2, 2 * m - 2, 2, 2, 2]} := by
  ext σ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [mem_colourings_odd _ (odd_two_mul_add_one m)]
  constructor
  · rintro ⟨hI, hv, hl⟩
    have h0 : σ 0 = 2 * m - 2 := hl 0
    have h1 : σ 1 = 2 * m - 2 := hl 1
    have h2 : σ 2 = 2 := hl 2
    have h3 : σ 3 = 2 := hl 3
    obtain ⟨-, -, -, h⟩ := hv 0
    change σ 0 + σ 1 + σ 4 + 4 ≤ 2 * (2 * m + 1) at h
    obtain ⟨⟨k, hk⟩, -⟩ := hI 4
    have h4 : σ 4 = 0 ∨ σ 4 = 2 := by omega
    refine h4.imp ?_ ?_ <;> intro h4 <;> funext e <;> fin_cases e <;> assumption
  · intro hσ
    refine ⟨fun e => ?_, fun v => ?_, fun x => ?_⟩
    · rcases hσ with rfl | rfl <;> fin_cases e <;> simp [Nat.even_iff] <;> omega
    · rcases hσ with rfl | rfl <;> fin_cases v <;> simp [fourPointed] <;> omega
    · rcases hσ with rfl | rfl <;> fin_cases x <;> rfl

end Values

section Members

/-- At the level `5` the colours `2, 2, 2` reach the bound `2 N - 4` on the sum and form a
colouring of the theta graph. -/
theorem mem_colourings_theta_five :
    ![2, 2, 2] ∈ colourings 5 (fun _ i => i : Fin 2 → Fin 3 → Fin 3) Empty.elim Empty.elim := by
  decide

/-- A triple with equality in a triangle inequality is admissible. -/
theorem mem_colourings_theta_five_flat :
    ![2, 2, 0] ∈ colourings 5 (fun _ i => i : Fin 2 → Fin 3 → Fin 3) Empty.elim Empty.elim := by
  decide

/-- At the level `9` the colours `2, 6, 4` on the three edges of the theta graph form a
colouring. -/
theorem mem_colourings_theta_nine :
    ![2, 6, 4] ∈ colourings 9 (fun _ i => i : Fin 2 → Fin 3 → Fin 3) Empty.elim Empty.elim := by
  decide

/-- The colours `6, 2, 2` on the theta graph violate the first triangle inequality. -/
theorem not_mem_colourings_theta_nine_first :
    ![6, 2, 2] ∉ colourings 9 (fun _ i => i : Fin 2 → Fin 3 → Fin 3) Empty.elim Empty.elim := by
  decide

/-- The colours `2, 6, 2` on the theta graph violate the second triangle inequality. -/
theorem not_mem_colourings_theta_nine_second :
    ![2, 6, 2] ∉ colourings 9 (fun _ i => i : Fin 2 → Fin 3 → Fin 3) Empty.elim Empty.elim := by
  decide

/-- The colours `2, 2, 6` on the theta graph violate the third triangle inequality. -/
theorem not_mem_colourings_theta_nine_third :
    ![2, 2, 6] ∉ colourings 9 (fun _ i => i : Fin 2 → Fin 3 → Fin 3) Empty.elim Empty.elim := by
  decide

/-- At the level `7` the colours `4, 4, 2` reach the bound on the sum. -/
theorem mem_colourings_theta_seven :
    ![4, 4, 2] ∈ colourings 7 (fun _ i => i : Fin 2 → Fin 3 → Fin 3) Empty.elim Empty.elim := by
  decide

/-- At the level `7` the colours `4, 4, 4` exceed the bound on the sum. -/
theorem not_mem_colourings_theta_seven :
    ![4, 4, 4] ∉ colourings 7 (fun _ i => i : Fin 2 → Fin 3 → Fin 3) Empty.elim Empty.elim := by
  decide

/-- Odd colours are excluded. -/
theorem not_mem_colourings_theta_odd :
    ![1, 1, 2] ∉ colourings 7 (fun _ i => i : Fin 2 → Fin 3 → Fin 3) Empty.elim Empty.elim := by
  decide

/-- The colour `1` of the circle is admissible at the level `5`, and stands for the colour `2`: it
is one of the colourings at the level `10` and not at the level `5`. -/
theorem not_mem_colourings_circle_one :
    ![1] ∈ colourings (2 * 5) (![] : Fin 0 → Fin 3 → Fin 1) Empty.elim Empty.elim ∧
      ![1] ∉ colourings 5 (![] : Fin 0 → Fin 3 → Fin 1) Empty.elim Empty.elim ∧
      ![5 - 2 - 1] ∈ colourings 5 (![] : Fin 0 → Fin 3 → Fin 1) Empty.elim Empty.elim := by
  decide

/-- The colour `N - 1` is excluded. -/
theorem not_mem_colourings_circle_large :
    ![4] ∉ colourings 5 (![] : Fin 0 → Fin 3 → Fin 1) Empty.elim Empty.elim := by
  decide

/-- The colour `2` is a colour at the odd level `5`, and no colour at the even level `4`, whose
only colour is `0`, although it is at most `4 - 2`. -/
theorem mem_colourings_circle_five_not_four :
    ![2] ∈ colourings 5 (![] : Fin 0 → Fin 3 → Fin 1) Empty.elim Empty.elim ∧
      ![2] ∉ colourings 4 (![] : Fin 0 → Fin 3 → Fin 1) Empty.elim Empty.elim := by
  decide

/-- At the level `8` the odd colours `1, 1, 2` form a colouring of the theta graph, while `1, 1, 1`
have an odd sum and `2, 2, 2` exceed the bound on the sum. -/
theorem mem_colourings_theta_eight :
    ![1, 1, 2] ∈ colourings 8 (fun _ i => i : Fin 2 → Fin 3 → Fin 3) Empty.elim Empty.elim ∧
      ![1, 1, 1] ∉ colourings 8 (fun _ i => i : Fin 2 → Fin 3 → Fin 3) Empty.elim Empty.elim ∧
      ![2, 2, 2] ∉ colourings 8 (fun _ i => i : Fin 2 → Fin 3 → Fin 3) Empty.elim Empty.elim := by
  decide

/-- On the dumbbell graph the two loops may carry different colours. -/
theorem mem_colourings_dumbbell_nine :
    ![2, 4, 4] ∈ colourings 9 (![![0, 0, 2], ![1, 1, 2]] : Fin 2 → Fin 3 → Fin 3)
      Empty.elim Empty.elim := by
  decide

/-- The colours `0, 2, 0` form a colouring of the dumbbell graph and not of the theta graph: the
two graphs of genus two have different colourings, though equally many. -/
theorem mem_colourings_dumbbell_not_theta :
    ![0, 2, 0] ∈ colourings 7 (![![0, 0, 2], ![1, 1, 2]] : Fin 2 → Fin 3 → Fin 3)
        Empty.elim Empty.elim ∧
      ![0, 2, 0] ∉ colourings 7 (fun _ i => i : Fin 2 → Fin 3 → Fin 3) Empty.elim Empty.elim := by
  decide

/-- On the dumbbell graph the colour of the bridge is at most twice the colour of each loop. -/
theorem dumbbell_bridge_le (N : ℕ) (σ : Fin 3 → ℕ)
    (hσ : σ ∈ colourings N (![![0, 0, 2], ![1, 1, 2]] : Fin 2 → Fin 3 → Fin 3)
      Empty.elim Empty.elim) :
    σ 2 ≤ 2 * σ 0 ∧ σ 2 ≤ 2 * σ 1 := by
  have h0 := hσ.2.1 0
  have h1 := hσ.2.1 1
  simp only [TuraevViro.Admissible, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at h0 h1
  omega

/-- On the tripod the colours of the three edges are those of the banded points. -/
theorem mem_colourings_tripod :
    ![2, 2, 4] ∈ colourings 7 (fun _ i => i : Fin 1 → Fin 3 → Fin 3) id ![2, 2, 4] := by
  decide

/-- A colouring of the tripod that differs from the colours of the banded points is excluded,
though its three colours form an admissible triple. -/
theorem not_mem_colourings_tripod :
    ![2, 2, 2] ∉ colourings 7 (fun _ i => i : Fin 1 → Fin 3 → Fin 3) id ![2, 2, 4] := by
  decide

/-- On the tadpole with a banded point of colour `2` the loop cannot have the colour `0`. -/
theorem not_mem_colourings_tadpole :
    ![0, 2] ∉ colourings 5 (![![0, 0, 1]] : Fin 1 → Fin 3 → Fin 2) (fun _ : Fin 1 => 1)
      fun _ => 2 := by
  decide

end Members

end WRT
