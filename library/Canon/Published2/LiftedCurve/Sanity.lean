/-
Tests for `Canon.Published2.LiftedCurve`.
-/
import Canon.Published2.Covering.DeckClass.Sanity
import Canon.Published2.LiftedCurve

/-!
# Tests for lifts of closed curves

* In a normal covering with connected total space, such as a universal covering, a closed curve has
  exactly one lift which starts at a given point over its start.
* The deck transformations of the lifts of the curves in one free homotopy class are those of
  `Published2.Covering.deckClass`.
* The lifts of a simple closed curve are disjoint or differ by a shift of the parameter.
* After `n` periods the lift has moved by the `n`-th power of the deck transformation.
* The curve `z ↦ z ^ n` on the circle lifts to the line with the translation by `2πn`.  The lift of
  the circle to its double covering does not close up after one period.
-/

namespace Published2.LiftedCurve.Sanity

open Real Set

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X} {γ : C(Circle, X)}

private theorem exp_add_one (t : ℝ) :
    Circle.exp (2 * π * (t + 1)) = Circle.exp (2 * π * t) := by
  rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]

/-- Two lifts of one curve which agree at one time are equal. -/
theorem ext_of_line_eq [ConnectedSpace E] (cov : IsCoveringMap p) {L L' : LiftedCurve p γ} {t : ℝ}
    (h : L.line t = L'.line t) : L = L' := by
  have hl : L.line = L'.line := ContinuousMap.ext (congrFun (cov.eq_of_comp_eq L.line.continuous
    L'.line.continuous (funext fun s => (L.proj_line s).trans (L'.proj_line s).symm) t h))
  have hd : L.deck = L'.deck := Subtype.ext (DeckTransformationsSanity.eq_of_apply_eq cov L.deck.2
    L'.deck.2 (L.line 0) (by rw [← L.line_add_one, hl, L'.line_add_one]))
  cases L
  cases L'
  simp_all

/-- **Lifts exist and are unique.**  In a normal covering with connected total space a closed curve
has exactly one lift which starts at a given point over its start. -/
theorem existsUnique [ConnectedSpace E] (hn : IsNormalCovering p) (γ : C(Circle, X)) (e : E)
    (he : p e = γ 1) : ∃! L : LiftedCurve p γ, L.line 0 = e := by
  have cov := hn.isCoveringMap
  obtain ⟨δ, ⟨h0, hδ⟩, -⟩ := cov.existsUnique_continuousMap_lifts
    (A := ℝ) ⟨fun t : ℝ => γ (Circle.exp (2 * π * t)), by fun_prop⟩ 0 e (by simpa using he)
  have hδ' : ∀ t, p (δ t) = γ (Circle.exp (2 * π * t)) := congrFun hδ
  have hper : ∀ t, p (δ t) = p (δ (t + 1)) := fun t => by rw [hδ', hδ', exp_add_one]
  obtain ⟨g, hg, hg0⟩ := hn.exists_deck _ _ (hper 0)
  have hgt := cov.eq_of_comp_eq (g₁ := fun t => g (δ t)) (g₂ := fun t => δ (t + 1)) (by fun_prop)
    (by fun_prop) (funext fun t => (congrFun hg _).trans (hper t)) 0 hg0
  exact ⟨⟨δ, ⟨g, hg⟩, hδ', fun t => (congrFun hgt t).symm⟩, h0,
    fun L hL => ext_of_line_eq cov (t := 0) (hL.trans h0.symm)⟩

/-- **The deck transformations of a free homotopy class** are those of the lifts of its curves. -/
theorem mem_deckClass_iff {c : Goldman.FreeLoopClass X} {D : deckTransformations p} :
    D ∈ Covering.deckClass p c ↔
      ∃ (γ : C(Circle, X)) (L : LiftedCurve p γ), Goldman.FreeLoopClass.mk γ = c ∧ L.deck = D := by
  constructor
  · rintro ⟨γ, δ, hγ, hδ, hD⟩
    exact ⟨γ, ⟨δ, D, hδ, hD⟩, hγ, rfl⟩
  · rintro ⟨γ, L, hγ, rfl⟩
    exact ⟨γ, L.line, hγ, L.proj_line, L.line_add_one⟩

/-- After `n` periods the lift has moved by the `n`-th power of the deck transformation. -/
theorem line_add_natCast (L : LiftedCurve p γ) (t : ℝ) (n : ℕ) :
    L.line (t + n) = ((L.deck ^ n : deckTransformations p) : E ≃ₜ E) (L.line t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, L.line_add_one, ih, pow_succ']
    rfl

/-- **Simple closed curves.**  The lifts of a simple closed curve to a connected covering are
disjoint, or they are the same line up to a shift of the parameter by a whole number of periods. -/
theorem disjoint_or_exists_shift [ConnectedSpace E] (cov : IsCoveringMap p)
    (hγ : Function.Injective γ) (L L' : LiftedCurve p γ) :
    Disjoint (range L.line) (range L'.line) ∨ ∃ n : ℤ, ∀ t, L'.line t = L.line (t + n) := by
  refine or_iff_not_imp_left.2 fun h => ?_
  obtain ⟨_, ⟨s, rfl⟩, t, ht⟩ := not_disjoint_iff.1 h
  have h1 : Circle.exp (2 * π * s) = Circle.exp (2 * π * t) :=
    hγ (by rw [← L.proj_line, ← L'.proj_line, ht])
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h1
  have hs : s = t + n := by
    have := pi_pos
    have h2 : 2 * π * s = 2 * π * (t + n) := by linarith
    exact mul_left_cancel₀ (by positivity) h2
  refine ⟨n, congrFun (cov.eq_of_comp_eq (g₂ := fun t => L.line (t + n)) L'.line.continuous
    (by fun_prop) (funext fun u => ?_) t (ht.trans (by rw [hs])))⟩
  change p (L'.line u) = p (L.line (u + n))
  rw [L'.proj_line, L.proj_line, mul_add, mul_comm (2 * π) (n : ℝ), Circle.exp_add,
    Circle.exp_int_mul_two_pi, mul_one]

/-! ### Curves on the circle -/

/-- **Example.**  For the covering of the circle by the line, the deck transformation of every lift
of the curve `z ↦ z ^ n` is the translation by `2πn`. -/
theorem deck_exp (n : ℤ) (L : LiftedCurve Circle.exp ⟨fun z => z ^ n, by fun_prop⟩) (x : ℝ) :
    (L.deck : ℝ ≃ₜ ℝ) x = x + n * (2 * π) := by
  obtain ⟨m, hm⟩ := DeckTransformationsSanity.mem_deckTransformations_exp_iff.1 L.deck.2
  have h := (Covering.DeckClassSanity.mem_deckClass_exp_iff n L.deck).1
    (mem_deckClass_iff.2 ⟨_, L, rfl, rfl⟩)
  rw [hm] at h ⊢
  change 0 + (m * (2 * π) : ℝ) = _ at h
  rw [zero_add] at h
  exact congrArg (x + ·) h

/-- There is such a lift. -/
theorem nonempty_exp (n : ℤ) :
    Nonempty (LiftedCurve Circle.exp ⟨fun z => z ^ n, by fun_prop⟩) :=
  (existsUnique DeckTransformationsSanity.isNormalCovering_exp _ 0 (by simp)).exists.nonempty

/-- **Example.**  The lift of the circle to its double covering does not close up after one period:
its deck transformation is the antipodal map. -/
theorem deck_sq (L : LiftedCurve (fun z : Circle => z ^ 2) (.id Circle)) (z : Circle) :
    (L.deck : Circle ≃ₜ Circle) z = -z := by
  have hc : L.line 0 ^ 2 = 1 := by simpa using L.proj_line 0
  have hπ : Circle.exp π = -1 := Circle.ext (by simp)
  let M : LiftedCurve (fun z : Circle => z ^ 2) (.id Circle) :=
    { line := ⟨fun t => L.line 0 * Circle.exp (π * t), by fun_prop⟩
      deck := ⟨Homeomorph.mulLeft (-1), DeckTransformationsSanity.mem_deckTransformations_sq_iff.2
        (Or.inr rfl)⟩
      proj_line := fun t => by
        change (L.line 0 * Circle.exp (π * t)) ^ 2 = Circle.exp (2 * π * t)
        rw [mul_pow, hc, one_mul, sq, ← Circle.exp_add]
        congr 1
        ring
      line_add_one := fun t => by
        change L.line 0 * Circle.exp (π * (t + 1)) = -1 * (L.line 0 * Circle.exp (π * t))
        rw [mul_add, mul_one, Circle.exp_add, hπ, ← mul_assoc, mul_comm] }
  have : L = M := ext_of_line_eq (DeckTransformationsSanity.isCoveringMap_pow two_ne_zero) (t := 0)
    (by simp [M])
  rw [this]
  exact neg_one_mul z

end Published2.LiftedCurve.Sanity
