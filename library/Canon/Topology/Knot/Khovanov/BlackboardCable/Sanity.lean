/-
Tests of the blackboard `m`-cable of a plane diagram, as a relation between plane diagrams.
-/
import Canon.Topology.Knot.Khovanov.BlackboardCable
import Canon.Models.CableFamilyModels
import Canon.Models.ConcentricCircles
import Canon.Models.KinkedUnknot
import Canon.Models.OverlappingCircles
import Canon.Lemmas.Khovanov.RaisedCircle
import Canon.Lemmas.LinkPoly.ChebyshevCable

/-!
# Tests of the blackboard `m`-cable of a plane diagram

`D.IsBlackboardCable m D'` says that the plane diagram `D'` consists of `m` parallel copies of
every curve of `D`.

* No copy and one copy: `D^0` is the diagram without curves, `D^1` is `D` and nothing else (for
  the diagram with one positive crossing, not its mirror image).
* Counts and shape: `D^m` has `m` curves for every curve of `D`; for `m ≥ 1` the curves of `D`
  are among them and the crossings of `D` are crossings of `D^m`, with the same signs; every copy
  runs at the height of the strand it copies.
* The unit circle, run through counterclockwise: its copies are counterclockwise circles inside
  it, never through the centre; the unit circle with the circle of radius `1 / 2` is a `2`-cable,
  the unit circle with the circle of radius `2` is not.
* Two unit circles that cross twice, one over the other: they have an `m`-cable for every `m`,
  with `2 m²` crossings, `m²` positive and `m²` negative, each with the sign of the crossing of
  the two circles on its side of the line of centres, and with the copies of the upper circle over.
* Values: the Kauffman bracket of any `m`-cable of the round circle is `(-A ^ 2 - A ^ (-2)) ^ m`,
  the bracket of the cable `Diagram.PD.cable` of the round circle with `m` copies among the
  diagrams given by crossings; the brackets of `D^0` and `D^1` are `1` and the bracket of `D`.
-/

namespace Khovanov

namespace PlaneDiagram

namespace BlackboardCableSanity

open Real LaurentPolynomial RoundUnknotModel ConcentricCirclesModel

/-! ### No copy and one copy -/

/-- `D^0` is the diagram without curves. -/
theorem isBlackboardCable_zero_iff (D D' : PlaneDiagram) :
    D.IsBlackboardCable 0 D' ↔ D'.n = 0 := by
  constructor
  · rintro ⟨_, _, e, _, _⟩
    simpa using Fintype.card_congr e
  · intro h
    have h1 : IsEmpty (Fin D'.n) := by
      rw [h]
      infer_instance
    have h2 : IsEmpty (Fin D.n × Fin 0) := ⟨fun a => a.2.elim0⟩
    exact ⟨1, one_pos, Equiv.equivOfIsEmpty _ _, fun k => isEmptyElim k,
      fun _ _ _ => ⟨D', rfl, fun k => isEmptyElim k⟩⟩

/-- `D^1 = D`. -/
theorem isBlackboardCable_one_self : ∀ D : PlaneDiagram, D.IsBlackboardCable 1 D :=
  CableModels.isBlackboardCable_one

/-- `D^1` is `D` and nothing else: the same curves, numbered in any order. -/
theorem isBlackboardCable_one_iff (D D' : PlaneDiagram) :
    D.IsBlackboardCable 1 D' ↔ ∃ σ : Fin D'.n ≃ Fin D.n, ∀ k, D'.toFun k = D.toFun (σ k) :=
  CableModels.isBlackboardCable_one_iff D D'

/-- The diagram of the unknot with one positive crossing: its mirror image, the diagram with one
negative crossing, is not its `1`-cable. -/
theorem not_isBlackboardCable_one_posKink_negKink :
    ¬ KinkedUnknotModel.posKink.IsBlackboardCable 1 KinkedUnknotModel.negKink := by
  intro h
  obtain ⟨σ, hσ⟩ := (isBlackboardCable_one_iff _ _).1 h
  have h0 : KinkedUnknotModel.kinkFun 1 0 = KinkedUnknotModel.kinkFun (-1) 0 :=
    congrFun (hσ ⟨0, Nat.one_pos⟩) 0
  rw [(KinkedUnknotModel.kinkFun_zero_half 1).1, (KinkedUnknotModel.kinkFun_zero_half (-1)).1]
    at h0
  have h1 := congrArg Prod.snd h0
  norm_num at h1

/-! ### Counts and the shape of the copies -/

/-- `D^m` has `m` curves for every curve of `D`. -/
theorem n_eq_of_isBlackboardCable :
    ∀ (D D' : PlaneDiagram) (m : ℕ), D.IsBlackboardCable m D' → D'.n = D.n * m := by
  rintro D D' m ⟨_, _, e, _, _⟩
  simpa using Fintype.card_congr e

/-- For `m ≥ 1` every curve of `D` is a curve of `D^m`: the first of its `m` copies is the curve
itself. -/
theorem exists_toFun_eq_of_isBlackboardCable {D D' : PlaneDiagram} {m : ℕ}
    (h : D.IsBlackboardCable m D') (hm : 0 < m) (i : Fin D.n) : ∃ k, D'.toFun k = D.toFun i := by
  obtain ⟨ε, _, e, hA, _⟩ := h
  refine ⟨e.symm (i, ⟨0, hm⟩), funext fun t => ?_⟩
  rw [hA]
  simp

/-- For `m ≥ 1` the crossings of `D` are crossings of `D^m`. -/
theorem crossings_subset_of_isBlackboardCable {D D' : PlaneDiagram} {m : ℕ}
    (h : D.IsBlackboardCable m D') (hm : 0 < m) : D.crossings ⊆ D'.crossings := by
  rintro x ⟨i, j, s, t, hs, ht, hne⟩
  obtain ⟨k, hk⟩ := exists_toFun_eq_of_isBlackboardCable h hm i
  obtain ⟨l, hl⟩ := exists_toFun_eq_of_isBlackboardCable h hm j
  exact ⟨k, l, s, t, by rw [hk]; exact hs, by rw [hl]; exact ht, by rw [hk, hl]; exact hne⟩

/-- For `m ≥ 1` a crossing of `D` is a crossing of `D^m` with the same sign: the strands keep
their directions, and the one that passes over still passes over. -/
theorem hasSign_of_isBlackboardCable {D D' : PlaneDiagram} {m : ℕ}
    (h : D.IsBlackboardCable m D') (hm : 0 < m) {x : ℝ × ℝ} {s : SignType}
    (hx : D.HasSign x s) : D'.HasSign x s := by
  obtain ⟨i, p, j, q, ⟨h1, h2, h3⟩, hs⟩ := hx
  obtain ⟨k, hk⟩ := exists_toFun_eq_of_isBlackboardCable h hm i
  obtain ⟨l, hl⟩ := exists_toFun_eq_of_isBlackboardCable h hm j
  refine ⟨k, p, l, q, ⟨by rw [hk]; exact h1, by rw [hl]; exact h2, by rw [hk, hl]; exact h3⟩,
    ?_⟩
  rw [← hs]
  simp only [crossingSign, velocity, hk, hl]

/-- Over and under: every copy runs at the height of the strand that it copies. -/
theorem exists_height_eq_of_isBlackboardCable {D D' : PlaneDiagram} {m : ℕ}
    (h : D.IsBlackboardCable m D') (k : Fin D'.n) :
    ∃ i, ∀ t, (D'.toFun k t).2 = (D.toFun i t).2 := by
  obtain ⟨ε, _, e, hA, _⟩ := h
  exact ⟨(e k).1, fun t => by rw [hA]⟩

/-! ### The round circle -/

/-- The copies of the unit circle, run through counterclockwise, are circles about the same
centre, run through counterclockwise, of radius at most `1` (they lie to the left of the
direction of travel) and never `0` or less (no copy is pushed through the centre). -/
theorem exists_radius_of_isBlackboardCable_unitCircle :
    ∀ (D D' : PlaneDiagram) (m : ℕ),
      (∀ i t, (D.toFun i t).1 = (cos (2 * π * t), sin (2 * π * t))) →
      D.IsBlackboardCable m D' →
        ∀ k : Fin D'.n, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
          ∀ t, (D'.toFun k t).1 = (r * cos (2 * π * t), r * sin (2 * π * t)) := by
  rintro D D' m hD ⟨ε, hε, e, hA, hB⟩ k
  have hv : ∀ i t,
      D.velocity i t = (-sin (2 * π * t) * (2 * π), cos (2 * π * t) * (2 * π)) := by
    intro i t
    have hf : (fun t => (D.toFun i t).1) = fun t : ℝ => (cos (2 * π * t), sin (2 * π * t)) :=
      funext (hD i)
    show deriv (fun t => (D.toFun i t).1) t = _
    rw [hf]
    exact (hasDerivAt_cos_sin_two_pi t).deriv
  have push : ∀ i (c t : ℝ),
      (D.toFun i t).1 + c • (-(D.velocity i t).2, (D.velocity i t).1) =
        ((1 - 2 * π * c) * cos (2 * π * t), (1 - 2 * π * c) * sin (2 * π * t)) := by
    intro i c t
    rw [hv, hD]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      ring
  have hj : (0 : ℝ) ≤ ((e k).2 : ℕ) := Nat.cast_nonneg _
  refine ⟨1 - 2 * π * (ε * ((e k).2 : ℕ)), ?_, ?_, fun t => ?_⟩
  · by_contra hneg
    have hle : 1 - 2 * π * (ε * ((e k).2 : ℕ)) ≤ 0 := not_lt.1 hneg
    have hjpos : (0 : ℝ) < ((e k).2 : ℕ) := by
      rcases hj.lt_or_eq with h1 | h1
      · exact h1
      · rw [← h1] at hle
        norm_num at hle
    have hδ : 0 < 1 / (2 * π * ((e k).2 : ℕ)) := by positivity
    have hδε : 1 / (2 * π * ((e k).2 : ℕ)) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    obtain ⟨P, hn, hP⟩ := hB _ hδ hδε
    have hconst : (fun t => (P.toFun (Fin.cast hn.symm k) t).1) =
        fun _ => ((0 : ℝ), (0 : ℝ)) := by
      funext t
      rw [hP k t]
      show (D.toFun (e k).1 t).1 + _ • _ = _
      rw [push]
      have h0 : 1 - 2 * π * (1 / (2 * π * ((e k).2 : ℕ)) * ((e k).2 : ℕ)) = 0 := by
        field_simp
        ring
      rw [h0, zero_mul, zero_mul]
    have hd := P.deriv_ne_zero (Fin.cast hn.symm k) 0
    rw [hconst] at hd
    simp at hd
  · have : 0 ≤ 2 * π * (ε * ((e k).2 : ℕ)) := by positivity
    linarith
  · rw [hA k t]
    exact push _ _ t

/-- Two parallel copies of the unit circle: the unit circle and the circle of radius `1 / 2`. -/
theorem isBlackboardCable_two_circle :
    ∀ (hr : ∀ i, 0 < ![(1 : ℝ), 1 / 2] i) (hinj : Function.Injective ![(1 : ℝ), 1 / 2]),
      (circleDiagram 1 one_pos).IsBlackboardCable 2 (concentricDiagram 2 ![1, 1 / 2] hr hinj) := by
  intro hr hinj
  have hπ : 0 < π := pi_pos
  refine CableModels.isBlackboardCable_of_circ (m := 2) (circleDiagram 1 one_pos)
    (concentricDiagram 2 ![1, 1 / 2] hr hinj) (fun _ => 1) (fun _ => rfl) (1 / (4 * π))
    (by positivity) (Equiv.uniqueProd (Fin 2) (Fin 1)).symm (fun k => ?_)
    (fun δ hδ hδε => ⟨fun k => ?_, ?_⟩)
  · show CableModels.circ (![(1 : ℝ), 1 / 2] k) = CableModels.circ _
    congr 1
    fin_cases k
    · show (1 : ℝ) = 1 * (1 - 2 * π * (1 / (4 * π) * ((0 : ℕ) : ℝ)))
      simp
    · show (1 / 2 : ℝ) = 1 * (1 - 2 * π * (1 / (4 * π) * ((1 : ℕ) : ℝ)))
      field_simp
      norm_num
  · have key : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → 0 < 1 * (1 - 2 * π * (δ * a)) := by
      intro a ha0 ha1
      have h4 : δ * (4 * π) ≤ 1 := by
        rwa [le_div_iff₀ (by positivity)] at hδε
      have h5 : π * (δ * a) ≤ π * δ :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hδ.le ha1) hπ.le
      linarith
    exact key _ (Nat.cast_nonneg _) (by exact_mod_cast Nat.lt_succ_iff.1 (Fin.is_lt _))
  · have key : ∀ a b : ℝ, 1 * (1 - 2 * π * (δ * a)) = 1 * (1 - 2 * π * (δ * b)) → a = b := by
      intro a b hab
      have h2 : (2 * π * δ) * a = (2 * π * δ) * b := by linarith
      exact mul_left_cancel₀ (by positivity) h2
    intro k l hkl
    exact (Equiv.uniqueProd (Fin 2) (Fin 1)).symm.injective
      (Prod.ext (Subsingleton.elim _ _) (Fin.ext (Nat.cast_injective (key _ _ hkl))))

/-- The copies lie to the left of the direction of travel: the unit circle with the circle of
radius `2`, which lies to its right, is not a `2`-cable of the unit circle. -/
theorem not_isBlackboardCable_two_circle_outside (hr : ∀ i, 0 < ![(1 : ℝ), 2] i)
    (hinj : Function.Injective ![(1 : ℝ), 2]) :
    ¬ (circleDiagram 1 one_pos).IsBlackboardCable 2 (concentricDiagram 2 ![1, 2] hr hinj) := by
  intro h
  have hD : ∀ i t,
      ((circleDiagram 1 one_pos).toFun i t).1 = (cos (2 * π * t), sin (2 * π * t)) := by
    intro i t
    show (1 * cos (2 * π * t), 1 * sin (2 * π * t)) = _
    rw [one_mul, one_mul]
  obtain ⟨r, -, hr1, hf⟩ :=
    exists_radius_of_isBlackboardCable_unitCircle _ _ 2 hD h (show Fin 2 from 1)
  have h1 : (2 : ℝ) * cos (2 * π * 0) = r * cos (2 * π * 0) := congrArg Prod.fst (hf 0)
  simp only [mul_zero, cos_zero, mul_one] at h1
  linarith

/-- One circle is not two parallel copies of itself. -/
theorem not_isBlackboardCable_two_self (ρ : ℝ) (hρ : 0 < ρ) :
    ¬ (circleDiagram ρ hρ).IsBlackboardCable 2 (circleDiagram ρ hρ) := fun h => by
  have := n_eq_of_isBlackboardCable _ _ _ h
  revert this
  show ¬ (1 = 1 * 2)
  decide

/-! ### A diagram with crossings -/

open OverlappingCirclesModel in
/-- Two unit circles that cross in two points, the one about `(1, 0)` over, have an `m`-cable for
every `m`: the cable has `2 m²` crossings, so every crossing of the diagram gives `m²`. -/
theorem exists_isBlackboardCable_crossingCircles (m : ℕ) :
    twoCircles.crossings.ncard = 2 ∧
      ∃ D', twoCircles.IsBlackboardCable m D' ∧ D'.crossings.ncard = 2 * (m * m) := by
  refine ⟨?_, parallels m, parallels_isBlackboardCable m, ?_⟩
  · exact ncard_crossings.trans (by decide)
  · exact ncard_crossings_parallels m

open OverlappingCirclesModel in
/-- Signs: in the cable of the two circles, as in the diagram itself, the crossings above the
line of centres are negative and those below it positive, and every crossing is one of these. -/
theorem hasSign_crossingCircles_cable (m : ℕ) (x : ℝ × ℝ) :
    (twoCircles.HasSign x 1 ↔ x ∈ twoCircles.crossings ∧ x.2 < 0) ∧
    ((parallels m).HasSign x 1 ↔ x ∈ (parallels m).crossings ∧ x.2 < 0) ∧
    ((parallels m).HasSign x (-1) ↔ x ∈ (parallels m).crossings ∧ 0 < x.2) := by
  refine ⟨hasSign_twoCircles_iff.trans (and_congr_right fun _ => ?_),
    (hasSign_parallels_iff m).trans (and_congr_right fun _ => ?_),
    (hasSign_parallels_iff m).trans (and_congr_right fun _ => ?_)⟩
  · rw [eq_comm, sign_eq_one_iff]
    exact neg_pos
  · rw [eq_comm, sign_eq_one_iff]
    exact neg_pos
  · rw [eq_comm, sign_eq_neg_one_iff]
    exact neg_lt_zero

open OverlappingCirclesModel in
/-- The `m`-cable of the two circles has `m²` positive and `m²` negative crossings, as the
diagram itself has one of each. -/
theorem numPos_numNeg_crossingCircles_cable (m : ℕ) :
    (parallels m).numPos = m * m ∧ (parallels m).numNeg = m * m :=
  numPos_numNeg_parallels m

/-! ### Values -/

/-- The round circle has an `m`-cable for every `m`. -/
theorem exists_isBlackboardCable_round (m : ℕ) :
    ∃ D', CableModels.roundDiagram.IsBlackboardCable m D' :=
  ⟨_, CableModels.roundCable_isBlackboardCable m⟩

/-- The Kauffman bracket of `m` parallel copies of the round circle is `(-A ^ 2 - A ^ (-2)) ^ m`,
whichever diagram `D'` draws them. -/
theorem kauffmanBracket_of_round_isBlackboardCable (m : ℕ) (D' : PlaneDiagram)
    (h : CableModels.roundDiagram.IsBlackboardCable m D') :
    D'.kauffmanBracket = (-T 2 - T (-2)) ^ m :=
  CableFamilyModels.kauffmanBracket_of_round_isBlackboardCable m D' h

/-- The same value as for the round circle cabled with `m` copies of its component among the
diagrams given by their crossings, `Diagram.PD.cable`. -/
theorem kauffmanBracket_eq_cable_roundCircle (m : ℕ) (D' : PlaneDiagram)
    (h : CableModels.roundDiagram.IsBlackboardCable m D') :
    D'.kauffmanBracket =
      LinkPoly.kauffmanBracket (LinkPoly.roundCircle.cable fun _ => m) := by
  rw [kauffmanBracket_of_round_isBlackboardCable m D' h]
  exact (LinkPoly.kauffmanBracket_cable_roundCircle m).symm

/-- The bracket of `D^0` is `1`, the bracket of the diagram without curves. -/
theorem kauffmanBracket_of_isBlackboardCable_zero (D D' : PlaneDiagram)
    (h : D.IsBlackboardCable 0 D') : D'.kauffmanBracket = 1 :=
  CableFamilyModels.kauffmanBracket_of_isBlackboardCable_zero D D' h

/-- The bracket of `D^1` is the bracket of `D`. -/
theorem kauffmanBracket_of_isBlackboardCable_one (D D' : PlaneDiagram)
    (h : D.IsBlackboardCable 1 D') : D'.kauffmanBracket = D.kauffmanBracket :=
  CableFamilyModels.kauffmanBracket_of_isBlackboardCable_one D D' h

end BlackboardCableSanity

end PlaneDiagram

end Khovanov
