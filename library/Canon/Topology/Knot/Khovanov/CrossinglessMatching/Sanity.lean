/-
Tests for crossingless matchings of points on the unit circle.
-/
import Canon.Topology.Knot.Khovanov.CrossinglessMatching
import Canon.Lemmas.Topology.DiscChords
import Canon.Topology.Knot.Khovanov.TemperleyLieb.Flat
import Canon.Skein.Spider.TemperleyLieb
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for crossingless matchings of points on the unit circle

* General facts: a matching is determined by its pairs; a pairing whose pairs lie on different
  level lines of a linear form (parallel chords) is a crossingless matching.
* Four points `1, i, -1, -i`: the pairings `(0 1)(2 3)` and `(0 3)(1 2)` are crossingless
  matchings, `(0 2)(1 3)` is not (two paths in the disc joining opposite points meet), and there
  are exactly two crossingless matchings.
* No point and two points: exactly one crossingless matching each.
* Six points: the nested pairing `(0 3)(1 2)(4 5)`, with a pair of non-neighbours.
* Link: for the four points, the pairings of crossingless matchings are those of the combinatorial
  descriptions `CrossinglessMatching 2` and `Spider.CrossinglessMatching 4`.
-/

namespace Circle.CrossinglessMatchingSanity

open Complex Set Metric

section General

variable {n : ℕ} {p : Fin (2 * n) ↪ Circle}

/-- A crossingless matching is determined by its pairs. -/
theorem partner_injective :
    Function.Injective (Circle.CrossinglessMatching.partner : Circle.CrossinglessMatching p → _) :=
  fun _ _ h => Circle.CrossinglessMatching.ext h

/-- The pairs of a crossingless matching split the points: `partner` is a bijection. -/
theorem partner_bijective (m : Circle.CrossinglessMatching p) : Function.Bijective m.partner :=
  Function.Involutive.bijective m.partner_partner

/-- Parallel chords: a pairing of the points, without fixed points, such that a real linear form
is constant on each pair and takes different values on different pairs, is a crossingless
matching. -/
theorem exists_partner_eq_of_level (p : Fin (2 * n) ↪ Circle) (σ : Fin (2 * n) → Fin (2 * n))
    (hσ : ∀ i, σ (σ i) = i) (hne : ∀ i, σ i ≠ i) (f : ℂ →ₗ[ℝ] ℝ)
    (hf : ∀ i, f (p (σ i)) = f (p i)) (hlev : ∀ i j, j ≠ i → j ≠ σ i → f (p j) ≠ f (p i)) :
    ∃ m : Circle.CrossinglessMatching p, m.partner = σ := by
  have hconst : ∀ i, ∀ z ∈ segment ℝ (p i : ℂ) (p (σ i)), f z = f (p i) := by
    rintro i z ⟨u, v, -, -, huv, rfl⟩
    rw [map_add, map_smul, map_smul, hf i, smul_eq_mul, smul_eq_mul, ← add_mul, huv, one_mul]
  refine ⟨⟨σ, hσ, hne, fun i => Path.segment _ _, Circle.chord_spec p σ hσ hne,
    fun i j h1 h2 => ?_⟩, rfl⟩
  rw [Path.range_segment, Path.range_segment, Set.disjoint_left]
  intro z hz hz'
  exact hlev i j h1 h2 ((hconst j z hz').symm.trans (hconst i z hz))

/-- A crossingless matching never pairs `-1` with `1` and `-i` with `i`, whatever the other
points are: arcs in the disc from `-1` to `1` and from `-i` to `i` meet. -/
theorem partner_ne_of_crossing (m : Circle.CrossinglessMatching p) {a b c d : Fin (2 * n)}
    (ha : (p a : ℂ) = -1) (hc : (p c : ℂ) = 1) (hb : (p b : ℂ) = -I) (hd : (p d : ℂ) = I)
    (hac : m.partner a = c) : m.partner b ≠ d := by
  intro hbd
  obtain ⟨γ, hγ, hdis⟩ := m.exists_arcs
  obtain ⟨s, t, hst⟩ := exists_eq_of_crossing_closedBall (γ := γ a) (δ := γ b)
    (γ a).continuous (γ b).continuous ((γ a).source.trans ha)
    ((γ a).target.trans (by rw [hac, hc])) ((γ b).source.trans hb)
    ((γ b).target.trans (by rw [hbd, hd]))
    (fun t => mem_closedBall_zero_iff.1 ((hγ a).2.1 (mem_range_self t)))
    (fun t => mem_closedBall_zero_iff.1 ((hγ b).2.1 (mem_range_self t)))
  have hba : b ≠ a := fun e => by
    rw [e, ha] at hb
    simp [Complex.ext_iff] at hb
  have hbc : b ≠ m.partner a := fun e => by
    rw [e, hac, hc] at hb
    simp [Complex.ext_iff] at hb
  exact Set.disjoint_left.1 (hdis a b hba hbc) (mem_range_self s) (hst ▸ mem_range_self t)

end General

section FourPoints

/-- The pairing `(0 1)(2 3)` of the four points `1, i, -1, -i` is a crossingless matching: the
chords lie on the lines `x + y = 1` and `x + y = -1`. -/
theorem exists_partner_eq_01_23 :
    ∃ m : Circle.CrossinglessMatching Circle.fourPoints, m.partner = ![1, 0, 3, 2] := by
  have hval : ∀ i, (reLm + imLm) (Circle.fourPoints i : ℂ) = ![1, 1, -1, -1] i := by
    intro i
    rw [Circle.coe_fourPoints]
    fin_cases i <;> simp
  refine exists_partner_eq_of_level _ _ (by decide) (by decide) (reLm + imLm) (fun i => ?_)
    (fun i j h1 h2 => ?_)
  · rw [hval, hval]
    fin_cases i <;> rfl
  · rw [hval, hval]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h1 | exact absurd rfl h2 | norm_num

/-- The pairing `(0 3)(1 2)` of the four points `1, i, -1, -i` is a crossingless matching: the
chords lie on the lines `x - y = 1` and `x - y = -1`. -/
theorem exists_partner_eq_03_12 :
    ∃ m : Circle.CrossinglessMatching Circle.fourPoints, m.partner = ![3, 2, 1, 0] := by
  have hval : ∀ i, (reLm - imLm) (Circle.fourPoints i : ℂ) = ![1, -1, -1, 1] i := by
    intro i
    rw [Circle.coe_fourPoints]
    fin_cases i <;> simp
  refine exists_partner_eq_of_level _ _ (by decide) (by decide) (reLm - imLm) (fun i => ?_)
    (fun i j h1 h2 => ?_)
  · rw [hval, hval]
    fin_cases i <;> rfl
  · rw [hval, hval]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h1 | exact absurd rfl h2 | norm_num

/-- The pairing `(0 2)(1 3)` of the four points `1, i, -1, -i` is not a crossingless matching:
arcs in the disc from `-1` to `1` and from `-i` to `i` meet. -/
theorem partner_zero_ne_two (m : Circle.CrossinglessMatching Circle.fourPoints) :
    m.partner 0 ≠ 2 := by
  intro h
  have h2 : m.partner 2 = 0 := by rw [← h, m.partner_partner]
  refine partner_ne_of_crossing m (a := 2) (b := 3) (c := 0) (d := 1) rfl rfl rfl rfl h2 ?_
  have a := m.partner_ne 3
  have b : m.partner 3 ≠ 0 := fun e => by
    have := m.partner_partner 3
    rw [e, h] at this
    exact absurd this (by decide)
  have c : m.partner 3 ≠ 2 := fun e => by
    have := m.partner_partner 3
    rw [e, h2] at this
    exact absurd this (by decide)
  generalize m.partner 3 = x at a b c
  revert x
  decide

set_option maxRecDepth 8000 in
/-- The four points `1, i, -1, -i` have exactly two crossingless matchings (the Catalan number
`C₂`). -/
theorem card_fourPoints : Nat.card (Circle.CrossinglessMatching Circle.fourPoints) = 2 := by
  obtain ⟨a, ha⟩ := exists_partner_eq_01_23
  obtain ⟨b, hb⟩ := exists_partner_eq_03_12
  refine Nat.card_eq_two_iff.2 ⟨a, b, fun hab => ?_, ?_⟩
  · have := congrFun (ha.symm.trans ((congrArg _ hab).trans hb)) 0
    exact absurd this (by decide)
  · refine Set.eq_univ_of_forall fun m => ?_
    have key : ∀ f : Fin (2 * 2) → Fin (2 * 2), (∀ i, f (f i) = i) → (∀ i, f i ≠ i) → f 0 ≠ 2 →
        f = ![1, 0, 3, 2] ∨ f = ![3, 2, 1, 0] := by decide
    rcases key m.partner m.partner_partner m.partner_ne (partner_zero_ne_two m) with h | h
    · exact Or.inl (partner_injective (h.trans ha.symm))
    · exact Or.inr (partner_injective (h.trans hb.symm))

set_option maxRecDepth 8000 in
/-- The pairings of the crossingless matchings of `1, i, -1, -i` are `(0 1)(2 3)` and
`(0 3)(1 2)`, and no others. -/
theorem exists_partner_eq_iff (σ : Fin (2 * 2) → Fin (2 * 2)) :
    (∃ m : Circle.CrossinglessMatching Circle.fourPoints, m.partner = σ) ↔
      σ = ![1, 0, 3, 2] ∨ σ = ![3, 2, 1, 0] := by
  constructor
  · rintro ⟨m, rfl⟩
    have key : ∀ f : Fin (2 * 2) → Fin (2 * 2), (∀ i, f (f i) = i) → (∀ i, f i ≠ i) → f 0 ≠ 2 →
        f = ![1, 0, 3, 2] ∨ f = ![3, 2, 1, 0] := by decide
    exact key m.partner m.partner_partner m.partner_ne (partner_zero_ne_two m)
  · rintro (rfl | rfl)
    exacts [exists_partner_eq_01_23, exists_partner_eq_03_12]

set_option maxRecDepth 8000 in
/-- Link with the combinatorial crossingless matchings of `2n = 4` points used for the arc
algebra: the same pairings occur. -/
theorem exists_partner_eq_iff_exists_pair_eq (σ : Fin (2 * 2) → Fin (2 * 2)) :
    (∃ m : Circle.CrossinglessMatching Circle.fourPoints, m.partner = σ) ↔
      ∃ c : _root_.CrossinglessMatching 2, c.pair = σ := by
  rw [exists_partner_eq_iff]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨⟨![1, 0, 3, 2], by intro i; fin_cases i <;> rfl, by decide, by decide⟩, rfl⟩
    · exact ⟨⟨![3, 2, 1, 0], by intro i; fin_cases i <;> rfl, by decide, by decide⟩, rfl⟩
  · rintro ⟨c, rfl⟩
    have key : ∀ f : Fin (2 * 2) → Fin (2 * 2), (∀ i, f (f i) = i) → (∀ i, f i ≠ i) →
        (∀ i j, i < j → j < f i → f i < f j → False) →
        f = ![1, 0, 3, 2] ∨ f = ![3, 2, 1, 0] := by decide
    exact key c.pair c.involutive c.pair_ne c.noncrossing

set_option maxRecDepth 8000 in
/-- Link with the basis webs of the `A₁` spider on four points: the same pairings occur. -/
theorem exists_partner_eq_iff_exists_spider (σ : Fin (2 * 2) → Fin (2 * 2)) :
    (∃ m : Circle.CrossinglessMatching Circle.fourPoints, m.partner = σ) ↔
      ∃ c : Spider.CrossinglessMatching (2 * 2), c.partner = σ := by
  rw [exists_partner_eq_iff]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨⟨![1, 0, 3, 2], by intro i; fin_cases i <;> rfl, by decide, by decide⟩, rfl⟩
    · exact ⟨⟨![3, 2, 1, 0], by intro i; fin_cases i <;> rfl, by decide, by decide⟩, rfl⟩
  · rintro ⟨c, rfl⟩
    have key : ∀ f : Fin (2 * 2) → Fin (2 * 2), (∀ i, f (f i) = i) → (∀ i, f i ≠ i) →
        (∀ i j, ¬ (i < j ∧ j < f i ∧ f i < f j)) →
        f = ![1, 0, 3, 2] ∨ f = ![3, 2, 1, 0] := by decide
    exact key c.partner c.involutive c.ne_self c.noncrossing

end FourPoints

section Small

/-- No points: there is exactly one crossingless matching, the empty one (`C₀ = 1`). -/
theorem card_of_zero (p : Fin (2 * 0) ↪ Circle) :
    Nat.card (Circle.CrossinglessMatching p) = 1 := by
  have : Subsingleton (Circle.CrossinglessMatching p) :=
    ⟨fun a b => Circle.CrossinglessMatching.ext (funext fun i => i.elim0)⟩
  have : Nonempty (Circle.CrossinglessMatching p) :=
    ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩⟩
  exact Nat.card_unique

/-- Two distinct points of the circle, wherever they are, have exactly one crossingless matching:
the chord joining them (`C₁ = 1`). -/
theorem card_of_one (p : Fin (2 * 1) ↪ Circle) :
    Nat.card (Circle.CrossinglessMatching p) = 1 := by
  obtain ⟨a, ha⟩ := exists_partner_eq_of_level p ![1, 0] (by decide) (by decide) 0
    (fun _ => rfl) (fun i j h1 h2 => absurd h2 (by revert i j; decide))
  have : Nonempty (Circle.CrossinglessMatching p) := ⟨a⟩
  have : Subsingleton (Circle.CrossinglessMatching p) := by
    refine ⟨fun x y => Circle.CrossinglessMatching.ext ?_⟩
    have key : ∀ f : Fin (2 * 1) → Fin (2 * 1), (∀ i, f i ≠ i) → f = ![1, 0] := by decide
    rw [key x.partner x.partner_ne, key y.partner y.partner_ne]
  exact Nat.card_unique

/-- Six points: the nested pairing `(0 3)(1 2)(4 5)`, in which the paired points `0` and `3` are
not neighbours on the circle, is a crossingless matching (three horizontal chords). -/
theorem exists_partner_eq_03_12_45 :
    ∃ m : Circle.CrossinglessMatching Circle.sixPoints, m.partner = ![3, 2, 1, 0, 5, 4] := by
  have hval : ∀ i, imLm (Circle.sixPoints i : ℂ) = ![0, 4 / 5, 4 / 5, 0, -4 / 5, -4 / 5] i := by
    intro i
    rw [Circle.coe_sixPoints]
    fin_cases i <;> simp
  refine exists_partner_eq_of_level _ _ (by decide) (by decide) imLm (fun i => ?_)
    (fun i j h1 h2 => ?_)
  · rw [hval, hval]
    fin_cases i <;> rfl
  · rw [hval, hval]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h1 | exact absurd rfl h2 | norm_num

end Small

end Circle.CrossinglessMatchingSanity
