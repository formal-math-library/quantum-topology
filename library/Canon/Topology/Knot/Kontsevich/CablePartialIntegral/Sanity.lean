/-
Tests for `Canon.Topology.Knot.Kontsevich.CablePartialIntegral`: a cable with one winding, the
windings, the terms of degree zero and one, the framing of a cable, an arc with both ends at the
top, the round circle in all degrees, and the restriction of the chords.
-/
import Canon.Topology.Knot.Kontsevich.CablePartialIntegral
import Canon.Kontsevich.FinalFramedTangle.Sanity

/-!
# Tests for the partial Kontsevich integral of a cable

* With one winding the part `T'` is the whole tangle, and the partial integral is the framed
  Kontsevich integral of the tangle, before the normalisation at the maxima.
* The `p` windings cover the cabled component once.
* The integral begins with the diagram without chords. In degree one the isolated chord on a
  component has half the framing number as its coefficient, and on the cabled component the part
  `1 / p ^ 2` of it. This holds for all tangles, also for components with both ends at the top.
* For the `(p, q)`-cable of a component with the framing number `v`, which has the framing number
  `p ^ 2 v + p q`, the series of isolated chords on the component is
  `exp (v Θ / 2) · exp (q Θ / (2 p))`, as in the formula for cables.
* An arc with both ends at the top above a circle: the partial integral in degree one.
* The round circle in all degrees.
* Only the chords with both feet on the given part count: the chords between the strands of a twist
  have a coefficient that disappears if one strand is left out.
-/

noncomputable section

namespace ComplementaryLemmas

namespace CablePartialIntegralSanity

open Jacobi MeasureTheory Set ChordDiagram Kontsevich cablePartialIntegral
open Kontsevich.finalFramedTangleIntegral (kind kind_eq parameters act deframed IsChord height)
open Kontsevich.stringLinkIntegral (IsFeetOf IsFeetCode framingFactor)
open Kontsevich.FinalFramedTangleSanity

variable {a c : ℕ}

/-! ### The whole tangle -/

/-- If the part is the whole tangle, the coefficients are those of the Kontsevich integral. -/
theorem coefficient_parameters (K : TangleB a c) (d : ℕ) (W : Fin (a + c) → List (Fin d × Bool)) :
    coefficient K (parameters a c) d W = finalFramedTangleIntegral.coefficient K d W := by
  unfold coefficient finalFramedTangleIntegral.coefficient
  have h : ∀ τ : Fin d → ℝ, {P : Fin d → (Fin (a + c) × ℝ) × (Fin (a + c) × ℝ) |
      (∀ j, IsChord K (τ j) (P j) ∧ (P j).1.2 ∈ parameters a c (P j).1.1 ∧
        (P j).2.2 ∈ parameters a c (P j).2.1) ∧ IsFeetOf P W} =
      {P | (∀ j, IsChord K (τ j) (P j)) ∧ IsFeetOf P W} := fun τ => by
    ext P
    exact ⟨fun h => ⟨fun j => (h.1 j).1, h.2⟩,
      fun h => ⟨fun j => ⟨h.1 j, (h.1 j).1, (h.1 j).2.1⟩, h.2⟩⟩
  simp only [h]

/-- With one winding the part `T'` is the whole tangle. -/
theorem part_one (a : ℕ) (y : Fin c) : part a y 1 = parameters a c := by
  unfold part
  rw [Function.update_eq_self_iff, (parameters_natAdd a c y).1]
  simp

/-- With one winding the partial integral is the framed Kontsevich integral of the tangle, before
the normalisation at the maxima. -/
theorem cablePartialIntegral_one (K : TangleB a c) (w : Fin (a + c) → ℤ) (y : Fin c) :
    (cablePartialIntegral K w y 1).1 = finalFramedTangleIntegral.framedTerm K w := by
  have hx : ∀ i, exponent w y 1 i = (w i : ℂ) / 2 := fun i => by
    unfold exponent
    split_ifs <;> simp
  have hu : unframedTerm K (part a y 1) = finalFramedTangleIntegral.unframedTerm K := by
    funext d
    unfold unframedTerm finalFramedTangleIntegral.unframedTerm
    simp only [part_one, coefficient_parameters]
  change term K w y 1 = _
  unfold term finalFramedTangleIntegral.framedTerm
  rw [hu]
  simp only [hx]
  rfl

/-! ### The windings -/

/-- The `p` windings of the cabled component cover it once: for every point of it there is exactly
one `k < p` such that the point of parameter smaller by `k / p` lies on the part `T'`. -/
theorem existsUnique_winding (a : ℕ) (y : Fin c) (p : ℕ+) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    ∃! k : ℕ, k < (p : ℕ) ∧ s - k / (p : ℝ) ∈ part a y p (Fin.natAdd a y) := by
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.pos
  have key : ∀ k : ℕ, s - k / (p : ℝ) ∈ part a y p (Fin.natAdd a y) ↔
      (k : ℝ) ≤ s * p ∧ s * p < k + 1 := fun k => by
    unfold part
    rw [Function.update_self, mem_Ico, sub_nonneg, div_le_iff₀ hp, sub_lt_iff_lt_add,
      ← add_div, lt_div_iff₀ hp, add_comm (1 : ℝ)]
  have h0 : 0 ≤ s * p := mul_nonneg hs.1 hp.le
  refine ⟨⌊s * p⌋₊, ⟨?_, (key _).2 ⟨Nat.floor_le h0, Nat.lt_floor_add_one _⟩⟩, ?_⟩
  · rw [Nat.floor_lt h0]
    nlinarith [hs.2]
  · rintro k ⟨-, hk⟩
    exact ((Nat.floor_eq_iff h0).2 ((key k).1 hk)).symm

/-! ### Degrees zero and one -/

/-- The series `exp (x Θ)` of diagrams on a circle begins with the unit. -/
theorem ofChordSpace_expTheta_zero (x : ℂ) :
    ofChordSpace ℂ (framedIntegral.expTheta x 0 : ChordDiagram.Space ℂ 1) = 1 := by
  rw [FramedSanity.expTheta_apply_zero, ChordSpaceSanity.ofChordSpace_one ℂ]

/-- The term of degree one of the series `exp (x Θ)` is `x` times the circle with one chord. -/
theorem ofChordSpace_expTheta_one (x : ℂ) :
    ofChordSpace ℂ (framedIntegral.expTheta x 1 : ChordDiagram.Space ℂ 1) =
      x • TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.strut := by
  rw [FramedSanity.expTheta_apply_one, map_smul, ChordSpaceSanity.ofChordSpace_theta]

/-- In degree zero every part of a tangle gives the coefficient one. -/
theorem coefficient_zero (K : TangleB a c) (S : Fin (a + c) → Set ℝ)
    (W : Fin (a + c) → List (Fin 0 × Bool)) : coefficient K S 0 W = 1 := by
  rw [← FinalFramedTangleSanity.coefficient_zero K W]
  unfold coefficient finalFramedTangleIntegral.coefficient
  have h : ∀ τ : Fin 0 → ℝ, {P : Fin 0 → (Fin (a + c) × ℝ) × (Fin (a + c) × ℝ) |
      (∀ j, IsChord K (τ j) (P j) ∧ (P j).1.2 ∈ S (P j).1.1 ∧ (P j).2.2 ∈ S (P j).2.1) ∧
        IsFeetOf P W} = {P | (∀ j, IsChord K (τ j) (P j)) ∧ IsFeetOf P W} := fun τ => by
    ext P
    exact ⟨fun h => ⟨fun j => j.elim0, h.2⟩, fun h => ⟨fun j => j.elim0, h.2⟩⟩
  simp only [h]

/-- The integral over the chords on a part of a tangle begins with the diagram without chords. -/
theorem unframedTerm_zero (K : TangleB a c) (S : Fin (a + c) → Set ℝ) :
    unframedTerm K S 0 = TangleSpace.of ℂ (kind a c) (TangleDiagram.empty (Fin (a + c))) := by
  unfold unframedTerm
  rw [finsum_eq_single _ (fun _ : Fin (a + c) => ([] : List (Fin 0 × Bool)))]
  · rw [coefficient_zero, one_smul, deframed_degree_zero]
  · intro W hW
    exact absurd (StringLinkSanity.eq_nil_of_degree_zero W) hW

/-- The partial integral of a cable in the degrees zero and one. It begins with the diagram without
chords. In degree one the isolated chord on a component has half the framing number as its
coefficient, and on the cabled component this number divided by `p ^ 2`; the other chords join
different components. -/
theorem cablePartialIntegral_zero_one (K : TangleB a c) (w : Fin (a + c) → ℤ) (y : Fin c)
    (p : ℕ+) :
    (cablePartialIntegral K w y p).1 0 =
        TangleSpace.of ℂ (kind a c) (TangleDiagram.empty (Fin (a + c))) ∧
      (cablePartialIntegral K w y p).1 1 = unframedTerm K (part a y p) 1 +
        ∑ i, exponent w y p i • TangleSpace.of ℂ (kind a c) (SmallDiagram.strandChord i i) := by
  have key : ∀ l : List (Fin (a + c)),
      l.foldr (fun i z => act (kind a c) i (kind_eq a c i) (fun e => ofChordSpace ℂ
          (framedIntegral.expTheta (exponent w y p i) e : ChordDiagram.Space ℂ 1)) z)
          (unframedTerm K (part a y p)) 0 =
        TangleSpace.of ℂ (kind a c) (TangleDiagram.empty (Fin (a + c))) ∧
      l.foldr (fun i z => act (kind a c) i (kind_eq a c i) (fun e => ofChordSpace ℂ
          (framedIntegral.expTheta (exponent w y p i) e : ChordDiagram.Space ℂ 1)) z)
          (unframedTerm K (part a y p)) 1 =
        unframedTerm K (part a y p) 1 + (l.map fun i => exponent w y p i •
          TangleSpace.of ℂ (kind a c) (SmallDiagram.strandChord i i)).sum := by
    intro l
    induction l with
    | nil =>
      exact ⟨unframedTerm_zero K _, by rw [List.foldr_nil, List.map_nil, List.sum_nil, add_zero]⟩
    | cons i l ih =>
      refine ⟨by rw [List.foldr_cons, act_apply_zero _ i _ (ofChordSpace_expTheta_zero _), ih.1], ?_⟩
      rw [List.foldr_cons, act_apply_one _ i _ (ofChordSpace_expTheta_zero _), ih.1, ih.2,
        ofChordSpace_expTheta_one, map_smul, LinearMap.smul_apply, connSum_strut_empty,
        List.map_cons, List.sum_cons]
      abel
  refine ⟨(key _).1, ?_⟩
  change term K w y p 1 = _
  unfold term
  rw [(key _).2, Fin.sum_univ_def]

/-- The partial integral of a cable tells the framings of the cable apart: two families of framing
numbers with the same partial integral are equal. -/
theorem cablePartialIntegral_injective (K : TangleB a c) (y : Fin c) (p : ℕ+) :
    Function.Injective fun w => cablePartialIntegral K w y p := by
  intro w w' h
  have h1 : (cablePartialIntegral K w y p).1 1 = (cablePartialIntegral K w' y p).1 1 :=
    congrArg (fun z => z.1 1) h
  rw [(cablePartialIntegral_zero_one K w y p).2, (cablePartialIntegral_zero_one K w' y p).2] at h1
  have h' := add_left_cancel h1
  funext j
  have hj := congrArg (TangleSpace.legCount ℂ (kind a c)
    (fun n => if n j = 2 then (1 : ℂ) else 0)) h'
  have key : ∀ x : Fin (a + c) → ℂ,
      TangleSpace.legCount ℂ (kind a c) (fun n => if n j = 2 then (1 : ℂ) else 0)
        (∑ i, x i • TangleSpace.of ℂ (kind a c) (SmallDiagram.strandChord i i)) = x j := by
    intro x
    have hc : ∀ i : Fin (a + c), Fintype.card (SmallDiagram.strandChord i i).V = 0 :=
      fun _ => Fintype.card_empty
    rw [map_sum, Finset.sum_eq_single j]
    · rw [map_smul, TangleSpace.legCount_of, if_pos (hc j),
        StringLinkSanity.numLegs_strandChord_self]
      simp
    · intro i _ hij
      rw [map_smul, TangleSpace.legCount_of, if_pos (hc i),
        StringLinkSanity.numLegs_strandChord_self]
      simp [Ne.symm hij]
    · intro hj'
      exact absurd (Finset.mem_univ j) hj'
  rw [key, key] at hj
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast p.ne_zero
  have h2 : (w j : ℂ) = (w' j : ℂ) := by
    unfold exponent at hj
    split_ifs at hj
    · rwa [div_left_inj' (mul_ne_zero two_ne_zero (pow_ne_zero 2 hp))] at hj
    · rwa [div_left_inj' two_ne_zero] at hj
  exact_mod_cast h2

/-! ### The framing of a cable -/

/-- The isolated chords in the formula for cables. If a component has the framing number `v`, its
`(p, q)`-cable has the framing number `p ^ 2 v + p q`, and the coefficient of the isolated chord on
one winding of the cable is `v / 2 + q / (2 p)`: the share of the component that was cabled and the
share of the twist. -/
theorem expTheta_exponent_cable (w : Fin (a + c) → ℤ) (y : Fin c) (p : ℕ+) (v q : ℤ)
    (hw : w (Fin.natAdd a y) = (p : ℤ) ^ 2 * v + p * q) :
    framedIntegral.expTheta (exponent w y p (Fin.natAdd a y)) =
      framedIntegral.expTheta ((v : ℂ) / 2) *
        framedIntegral.expTheta ((q : ℂ) / (2 * (p : ℂ))) := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast p.ne_zero
  rw [← FramedSanity.expTheta_add]
  congr 1
  unfold exponent
  rw [if_pos rfl, hw]
  push_cast
  field_simp

/-! ### An arc with both ends at the top -/

/-- If no pairing of chords on the part `S` has the feet `W`, the coefficient of `W` is zero. -/
theorem coefficient_eq_zero {K : TangleB a c} {S : Fin (a + c) → Set ℝ} {d : ℕ}
    {W : Fin (a + c) → List (Fin d × Bool)}
    (h : ∀ (τ : Fin d → ℝ) (P : Fin d → (Fin (a + c) × ℝ) × (Fin (a + c) × ℝ)),
      (∀ j, IsChord K (τ j) (P j) ∧ (P j).1.2 ∈ S (P j).1.1 ∧ (P j).2.2 ∈ S (P j).2.1) →
        ¬ IsFeetOf P W) : coefficient K S d W = 0 := by
  unfold coefficient
  rw [setIntegral_eq_zero_of_forall_eq_zero, mul_zero]
  intro τ _
  refine finsum_mem_of_eqOn_zero fun P hP => absurd hP.2 (h τ P hP.1)

/-- A chord diagram with one chord, both of whose feet lie on one component, has an isolated
chord. -/
theorem deframed_one_eq_zero {P : Fin 1 → (Fin (a + c) × ℝ) × (Fin (a + c) × ℝ)}
    {W : Fin (a + c) → List (Fin 1 × Bool)} (hW : IsFeetOf P W) (h1 : (P 0).1.1 = (P 0).2.1)
    (h2 : (P 0).1.2 < (P 0).2.2) : deframed (kind a c) W = 0 := by
  have hperm : (W (P 0).1.1).Perm [(0, false), (0, true)] := by
    refine (List.perm_ext_iff_of_nodup
      ((hW _).1.imp fun h => by rintro rfl; exact lt_irrefl _ h) (by decide)).2 fun f => ?_
    rw [(hW _).2]
    obtain ⟨j, b⟩ := f
    obtain rfl := Subsingleton.elim j 0
    cases b
    · simp [stringLinkIntegral.foot]
    · simp [stringLinkIntegral.foot, h1]
  have heq : W (P 0).1.1 = [(0, false), (0, true)] :=
    hperm.eq_of_pairwise (fun f g _ _ h h' => absurd h (not_lt.2 h'.le)) (hW _).1
      (by simpa [stringLinkIntegral.foot] using h2)
  exact deframed_eq_zero_of_adjacent_feet (kind a c) (kind_eq a c)
    (StringLinkSanity.isFeetCode_of_isFeetOf hW) (l₁ := []) (l₂ := []) heq

/-- If every horizontal chord of a tangle joins two points of one component, the integral over the
chords on a part of the tangle, without framing, has no term of degree one. -/
theorem unframedTerm_one_eq_zero {K : TangleB a c} (S : Fin (a + c) → Set ℝ)
    (h : ∀ τ q, IsChord K τ q → q.1.1 = q.2.1) : unframedTerm K S 1 = 0 := by
  unfold unframedTerm
  refine finsum_eq_zero_of_forall_eq_zero fun W => ?_
  by_cases hex : ∃ (τ : Fin 1 → ℝ) (P : Fin 1 → (Fin (a + c) × ℝ) × (Fin (a + c) × ℝ)),
      (∀ j, IsChord K (τ j) (P j)) ∧ IsFeetOf P W
  · obtain ⟨τ, P, hP, hW⟩ := hex
    have hlt : toLex (P 0).1 < toLex (P 0).2 := (hP 0).2.2.2.2
    have h1 := h _ _ (hP 0)
    rw [Prod.Lex.toLex_lt_toLex] at hlt
    rw [deframed_one_eq_zero hW h1 (hlt.resolve_left fun h2 => h2.ne h1).2, smul_zero]
  · rw [coefficient_eq_zero fun τ P hP hW => hex ⟨τ, P, fun j => (hP j).1, hW⟩, zero_smul]

/-- A tangle with an arc that has both ends at the top, and below it a round circle. -/
def cupAndCircle : TangleB 1 1 where
  width := 4
  height := 3
  width_pos := by norm_num
  height_pos := by norm_num
  arc := fun _ => TangleB.Curve.arch 2 3 1 (-1)
  circle := fun _ => TangleB.Curve.circle 2 1 (1 / 2)
  arc_contDiff := fun _ => TangleB.Curve.contDiff_arch _ _ _ _
  circle_contDiff := fun _ => TangleB.Curve.contDiff_circle _ _ _
  circle_periodic := fun _ => TangleB.Curve.circle_periodic _ _ _
  arc_deriv_ne_zero := fun _ t _ =>
    TangleB.Curve.deriv_arch_ne_zero _ _ one_ne_zero (by norm_num) t
  circle_deriv_ne_zero := fun _ t => TangleB.Curve.deriv_circle_ne_zero _ _ (by norm_num) t
  arc_injective := fun i i' _ ht _ ht' e =>
    ⟨Subsingleton.elim i i', TangleB.Curve.arch_injOn _ _ one_ne_zero _ ht ht' e⟩
  circle_injective := fun j j' _ ht _ ht' e =>
    ⟨Subsingleton.elim j j', TangleB.Curve.circle_injOn _ _ (by norm_num) ht ht' e⟩
  arc_ne_circle := fun _ _ t _ t' e => by
    have h1 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
    have h2 := TangleB.Curve.circle_snd_snd_mem_Icc 2 1 (1 / 2) t'
    have h3 := Real.sin_le_one (Real.pi * t)
    rw [abs_of_pos (by norm_num)] at h2
    simp only [TangleB.Curve.arch_snd_snd] at h1
    linarith [h2.2]
  arc_mem_openBox := fun _ t ht => by
    obtain ⟨h1, h2⟩ := TangleB.Curve.arch_fst_mem_Ioo 2 3 one_pos (-1) ht
    obtain ⟨h3, h4⟩ := TangleB.Curve.arch_snd_snd_mem_Ico 2 3 1 (neg_lt_zero.2 one_pos) ht
    exact ⟨by linarith, by linarith, by simp, by simp, by linarith, h4⟩
  circle_mem_openBox := fun _ t => by
    obtain ⟨h1, h2⟩ := TangleB.Curve.circle_fst_mem_Icc 2 1 (1 / 2) t
    obtain ⟨h3, h4⟩ := TangleB.Curve.circle_snd_snd_mem_Icc 2 1 (1 / 2) t
    rw [abs_of_pos (by norm_num)] at h1 h2 h3 h4
    exact ⟨by linarith, by linarith, by simp, by simp, by linarith, by linarith⟩
  arc_zero_mem := fun _ => by
    rw [TangleB.Curve.arch_zero]
    exact ⟨by norm_num, by norm_num, rfl, Or.inr rfl⟩
  arc_one_mem := fun _ => by
    rw [TangleB.Curve.arch_one]
    exact ⟨by norm_num, by norm_num, rfl, Or.inr rfl⟩

/-- On the tangle with an arc that has both ends at the top, above a circle, every horizontal chord
joins two points of one component. -/
theorem isChord_cupAndCircle {τ : ℝ} {q : (Fin (1 + 1) × ℝ) × (Fin (1 + 1) × ℝ)}
    (hq : IsChord cupAndCircle τ q) : q.1.1 = q.2.1 := by
  have h0 : ∀ s ∈ parameters 1 1 0, 2 ≤ height cupAndCircle 0 s := fun s _ => by
    change 2 ≤ 3 + -1 * Real.sin (Real.pi * s)
    linarith [Real.sin_le_one (Real.pi * s)]
  have h1 : ∀ s ∈ parameters 1 1 1, height cupAndCircle 1 s < 2 := fun s _ => by
    change 1 + 1 / 2 * Real.sin (2 * Real.pi * s) < 2
    linarith [Real.sin_le_one (2 * Real.pi * s)]
  obtain ⟨⟨i, s⟩, ⟨i', s'⟩⟩ := q
  obtain ⟨hs, hs', e, e', -⟩ := hq
  dsimp only at hs hs' e e' ⊢
  fin_cases i <;> fin_cases i'
  · rfl
  · exact absurd ((h0 s hs).trans_eq (e.trans e'.symm)) (not_le.2 (h1 s' hs'))
  · exact absurd ((h0 s' hs').trans_eq (e'.trans e.symm)) (not_le.2 (h1 s hs))
  · rfl

/-- A component with both ends at the top has a definite isolated chord in the partial integral of a
cable: for an arc with the framing number `w 0` above a circle that runs `p` times along the curve
that was cabled, the term of degree one is `w 0 / 2` times the isolated chord on the arc plus
`w 1 / (2 p ^ 2)` times the isolated chord on the circle. -/
theorem cablePartialIntegral_cupAndCircle_one (w : Fin (1 + 1) → ℤ) (p : ℕ+) :
    (cablePartialIntegral cupAndCircle w 0 p).1 1 =
      ((w 0 : ℂ) / 2) • TangleSpace.of ℂ (kind 1 1) (SmallDiagram.strandChord 0 0) +
        ((w 1 : ℂ) / (2 * (p : ℂ) ^ 2)) •
          TangleSpace.of ℂ (kind 1 1) (SmallDiagram.strandChord 1 1) := by
  rw [(cablePartialIntegral_zero_one _ _ _ _).2,
    unframedTerm_one_eq_zero _ fun _ _ => isChord_cupAndCircle, zero_add]
  refine (Fin.sum_univ_two _).trans ?_
  congr 1

/-! ### The round circle -/

section RoundCircle

variable (u h x z r : ℝ) (hr : 0 < r) (hx : r < x) (hxu : x + r < u) (hz : r < z) (hzh : z + r < h)

/-- The round circle as a curve that runs `p` times along another one, with the framing number
`w 0`: the partial integral is `exp (w 0 Θ / (2 p ^ 2))` in all degrees. -/
theorem cablePartialIntegral_roundCircle (w : Fin (0 + 1) → ℤ) (p : ℕ+) :
    (cablePartialIntegral (TangleB.roundCircle u h x z r hr hx hxu hz hzh) w 0 p).1 =
      act (kind 0 1) 0 (kind_eq 0 1 0) (fun e => ofChordSpace ℂ (framedIntegral.expTheta
          ((w 0 : ℂ) / (2 * (p : ℂ) ^ 2)) e : ChordDiagram.Space ℂ 1))
        (Pi.single 0 (TangleSpace.of ℂ (kind 0 1) (TangleDiagram.empty (Fin (0 + 1))))) := by
  have hu : unframedTerm (TangleB.roundCircle u h x z r hr hx hxu hz hzh) (part 0 0 p) =
      Pi.single 0 (TangleSpace.of ℂ (kind 0 1) (TangleDiagram.empty (Fin (0 + 1)))) := by
    funext d
    cases d with
    | zero => rw [unframedTerm_zero, Pi.single_eq_same]
    | succ d =>
      rw [Pi.single_eq_of_ne (Nat.succ_ne_zero d)]
      unfold unframedTerm
      refine finsum_eq_zero_of_forall_eq_zero fun W => ?_
      by_cases hex : ∃ (τ : Fin (d + 1) → ℝ) (P : Fin (d + 1) → (Fin 1 × ℝ) × (Fin 1 × ℝ)),
          (∀ j, IsChord (TangleB.roundCircle u h x z r hr hx hxu hz hzh) (τ j) (P j)) ∧
            IsFeetOf P W
      · obtain ⟨τ, P, hP, hW⟩ := hex
        rw [deframed_eq_zero_of_isFeetOf_roundCircle u h x z r hr hx hxu hz hzh hP hW, smul_zero]
      · rw [coefficient_eq_zero fun τ P hP hW => hex ⟨τ, P, fun j => (hP j).1, hW⟩, zero_smul]
  change term _ w 0 p = _
  unfold term
  rw [hu]
  rfl

end RoundCircle

/-! ### The chords on a part -/

/-- Only the chords with both feet on the part count. The chords between the two strands of the
twist through the angle `a` have the coefficient `-a / (2π)` if the part is the whole tangle, and
zero if the part leaves out the second strand. -/
theorem coefficient_twoHelix_one (h : ℝ) (hh : 0 < h) (a : ℝ) (ha : Real.sin a = 0) :
    coefficient (TangleB.twoHelix h hh a ha) (parameters 2 0) 1 ![[(0, false)], [(0, true)]] =
        -(a : ℂ) / (2 * (Real.pi : ℂ)) ∧
      coefficient (TangleB.twoHelix h hh a ha) (Function.update (parameters 2 0) 1 ∅) 1
        ![[(0, false)], [(0, true)]] = 0 := by
  refine ⟨?_, coefficient_eq_zero fun τ P hP hW => ?_⟩
  · rw [coefficient_parameters]
    exact (FinalFramedTangleSanity.coefficient_twoHelix_one h hh a ha _).trans (if_pos rfl)
  · have h1 : (P 0).2.1 = 1 := ((hW 1).2 (0, true)).1 (by simp)
    have h2 := (hP 0).2.2
    rw [h1, Function.update_self] at h2
    exact h2

end CablePartialIntegralSanity

end ComplementaryLemmas

end
