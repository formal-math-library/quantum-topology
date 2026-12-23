import Canon.Topology.ThreeManifold.QuantumInvariant.SpinNetwork
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

noncomputable section

open Real Relation CrossinglessMatching

namespace QuantumGroup.SpinNetworkSanity

/-- The empty q-spin net: no darts. -/
def emptyNet : PlanarSpinNetwork Empty where
  edgeInv := Equiv.refl _
  edgeInv_edgeInv h := h.elim
  edgeInv_ne h := h.elim
  rotation := Equiv.refl _
  rotation_three h := h.elim
  rotation_ne h := h.elim
  label h := h.elim
  label_edgeInv h := h.elim
  band h := h.elim
  band_eq_iff x := x.1.elim

/-- The empty graph is a q-spin net. -/
theorem planarSpinNetwork_nonempty_empty : Nonempty (PlanarSpinNetwork Empty) := ⟨emptyNet⟩

/-- There is no trivalent graph on three darts (the edge involution has no fixed point). -/
theorem spinRibbonGraph_not_fin_three (G : SpinRibbonGraph (Fin 3)) : False := by
  have key : ∀ f : Fin 3 → Fin 3, (∀ h, f (f h) = h) → (∀ h, f h ≠ h) → False := by decide
  exact key G.edgeInv G.edgeInv_edgeInv G.edgeInv_ne

/-- There is no trivalent graph on two darts (vertices have three darts, not two). -/
theorem spinRibbonGraph_not_fin_two (G : SpinRibbonGraph (Fin 2)) : False := by
  have key : ∀ f : Fin 2 → Fin 2, (∀ h, f (f (f h)) = h) → (∀ h, f h ≠ h) → False := by decide
  exact key G.rotation G.rotation_three G.rotation_ne

/-- The embedding is injective on the interior of each half-band. -/
theorem planarSpinNetwork_band_injective {H : Type*} (N : PlanarSpinNetwork H) (h : H)
    (x y : unitInterval × unitInterval) (hx₀ : 0 < (x.1 : ℝ)) (hx₁ : (x.1 : ℝ) < 1)
    (hxy : N.band h x = N.band h y) : x = y := by
  rcases (N.band_eq_iff (h, x) (h, y)).1 hxy with hxy | ⟨-, h1, -⟩ | ⟨h0, -⟩
  · exact (Prod.mk.inj hxy).2
  · exact absurd h1 hx₁.ne
  · exact absurd h0 hx₀.ne'

/-- The planar theta graph: vertices `{0, 1, 2}`, `{3, 4, 5}`, edges `{0, 3}`, `{1, 5}`, `{2, 4}`
labelled `a`, `b`, `c`. -/
def thetaGraph (a b c : ℕ) : SpinRibbonGraph (Fin 6) where
  edgeInv := ⟨![3, 5, 4, 0, 2, 1], ![3, 5, 4, 0, 2, 1], by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩
  edgeInv_edgeInv := by decide
  edgeInv_ne := by decide
  rotation := ⟨![1, 2, 0, 4, 5, 3], ![2, 0, 1, 5, 3, 4], by intro i; fin_cases i <;> rfl,
    by intro i; fin_cases i <;> rfl⟩
  rotation_three := by decide
  rotation_ne := by decide
  label := ![a, b, c, a, c, b]
  label_edgeInv := by intro i; fin_cases i <;> rfl

/-- The theta net `θ(2, 2, 2)` of Kauffman–Lins: two vertices joined by three edges labelled `2`
(`V_2`, the adjoint representation). -/
def thetaNet : SpinRibbonGraph (Fin 6) := thetaGraph 2 2 2

/-- The state with the identity diagram in every box. -/
def identityState {H : Type*} (G : SpinRibbonGraph H) : ∀ h, CrossinglessMatching (G.label h) :=
  fun _ => CrossinglessMatching.identity _

/-- On at most one strand, every diagram is the identity. -/
theorem matching_eq_of_le_one {n : ℕ} (hn : n ≤ 1) (M N : CrossinglessMatching n) : M = N := by
  apply CrossinglessMatching.ext; funext i; apply Fin.ext
  have h1 : (M.pair i : ℕ) ≠ i := fun h => M.pair_ne i (Fin.ext h)
  have h2 : (N.pair i : ℕ) ≠ i := fun h => N.pair_ne i (Fin.ext h)
  have := (M.pair i).isLt; have := (N.pair i).isLt; have := i.isLt
  omega

/-- The empty net evaluates to `1`. -/
theorem evaluation_empty {R : Type*} [CommRing R] {δ : R} (J : JonesWenzlSystem R δ) :
    emptyNet.toSpinRibbonGraph.evaluation J = 1 := by
  have hadm : emptyNet.toSpinRibbonGraph.IsAdmissible := by intro h; exact h.elim
  rw [SpinRibbonGraph.evaluation, if_pos hadm, finsum_unique, finprod_of_isEmpty, one_mul,
    SpinRibbonGraph.numLoops, Nat.card_of_isEmpty, pow_zero]

/-- A theta net with labels `(1, 0, 0)` is not admissible and evaluates to `0`. -/
theorem evaluation_theta_one_zero_zero {R : Type*} [CommRing R] {δ : R}
    (J : JonesWenzlSystem R δ) : (thetaGraph 1 0 0).evaluation J = 0 := by
  have hn : ¬ (thetaGraph 1 0 0).IsAdmissible := by unfold SpinRibbonGraph.IsAdmissible; decide
  rw [SpinRibbonGraph.evaluation, if_neg hn]

/-- The theta net `(1, 1, 1)` satisfies the triangle inequalities but not the parity condition
(the label sum `3` is odd): it is not admissible. -/
theorem not_isAdmissible_theta_one_one_one : ¬ (thetaGraph 1 1 1).IsAdmissible := by
  unfold SpinRibbonGraph.IsAdmissible; decide

/-- The theta net `(1, 1, 0)` with the identity state closes into one loop. -/
theorem numLoops_theta_one_one_zero :
    (thetaGraph 1 1 0).numLoops (identityState _) = 1 := by
  let G := thetaGraph 1 1 0
  let r := fun p q : {p : Fin 6 × Bool × ℕ // p.2.2 < G.label p.1} =>
    G.strandStep (identityState G) p.1 q.1
  have st : ∀ (h h' : Fin 6) (b b' : Bool) (hh : 0 < G.label h) (hh' : 0 < G.label h'),
      G.strandStep (identityState G) (h, b, 0) (h', b', 0) →
        EqvGen r ⟨(h, b, 0), hh⟩ ⟨(h', b', 0), hh'⟩ := fun _ _ _ _ _ _ s => .rel _ _ s
  have e7 := st 0 0 true false (by decide) (by decide)
    (by unfold SpinRibbonGraph.strandStep; decide)
  have e6 := (st 3 0 true true (by decide) (by decide)
    (by unfold SpinRibbonGraph.strandStep; decide)).trans _ _ _ e7
  have e5 := (st 3 3 false true (by decide) (by decide)
    (by unfold SpinRibbonGraph.strandStep; decide)).trans _ _ _ e6
  have e4 := (st 5 3 false false (by decide) (by decide)
    (by unfold SpinRibbonGraph.strandStep; decide)).trans _ _ _ e5
  have e3 := (st 5 5 true false (by decide) (by decide)
    (by unfold SpinRibbonGraph.strandStep; decide)).trans _ _ _ e4
  have e2 := (st 1 5 true true (by decide) (by decide)
    (by unfold SpinRibbonGraph.strandStep; decide)).trans _ _ _ e3
  have e1 := (st 1 1 false true (by decide) (by decide)
    (by unfold SpinRibbonGraph.strandStep; decide)).trans _ _ _ e2
  have e0 : EqvGen r ⟨(0, false, 0), by decide⟩ ⟨(0, false, 0), by decide⟩ := .refl _
  have key : ∀ p, EqvGen r p ⟨(0, false, 0), by decide⟩ := by
    rintro ⟨⟨h, b, k⟩, hk⟩
    have hle : G.label h ≤ 1 := by fin_cases h <;> decide
    obtain rfl : k = 0 := by have : k < G.label h := hk; omega
    fin_cases h <;> cases b
    all_goals first
      | exact absurd hk (by decide)
      | exact e0 | exact e1 | exact e2 | exact e3 | exact e4 | exact e5 | exact e6 | exact e7
  rw [SpinRibbonGraph.numLoops, Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun x y => Quotient.inductionOn₂ x y fun p q =>
    Quotient.sound ((key p).trans _ _ _ (key q).symm)⟩, ⟨Quotient.mk _ ⟨(0, false, 0), by decide⟩⟩⟩

/-- The loop of each strand point of `θ(2, 2, 2)` with the identity state. -/
def thetaNetLoop (p : Fin 6 × Bool × ℕ) : Fin 3 :=
  if p.2.2 = 0 then ![0, 1, 2, 2, 1, 0] p.1 else ![2, 0, 1, 0, 2, 1] p.1

/-- The theta net `θ(2, 2, 2)` with the identity state closes into three loops: at each vertex one
strand joins each pair of adjacent edges (`(2 + 2 - 2)/2 = 1`), and each loop runs once around one
face of the theta graph. -/
theorem numLoops_thetaNet_identityState : thetaNet.numLoops (identityState _) = 3 := by
  let S := {p : Fin 6 × Bool × ℕ // p.2.2 < thetaNet.label p.1}
  let r := fun p q : S => thetaNet.strandStep (identityState thetaNet) p.1 q.1
  have hg : ∀ p q : S, EqvGen r p q → thetaNetLoop p.1 = thetaNetLoop q.1 := by
    intro p q h
    induction h with
    | rel x y hxy =>
      obtain ⟨⟨h, b, k⟩, hk⟩ := x
      obtain ⟨⟨h', b', k'⟩, hk'⟩ := y
      have hl : ∀ h, thetaNet.label h = 2 := by decide
      have hk2 : k < 2 := hl h ▸ hk
      have hk2' : k' < 2 := hl h' ▸ hk'
      have key : ∀ (h h' : Fin 6) (b b' : Bool) (k k' : Fin 2),
          thetaNet.strandStep (identityState thetaNet) (h, b, k) (h', b', k') →
            thetaNetLoop (h, b, k) = thetaNetLoop (h', b', k') := by
        unfold SpinRibbonGraph.strandStep; decide
      exact key h h' b b' ⟨k, hk2⟩ ⟨k', hk2'⟩ hxy
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hl : ∀ h, thetaNet.label h = 2 := by decide
  let mk : Fin 6 → Bool → Fin 2 → S := fun h b k => ⟨(h, b, k), (hl h).symm ▸ k.isLt⟩
  have adj : ∀ (h : Fin 6) (b : Bool) (k : Fin 2) (h' : Fin 6) (b' : Bool)
      (k' : Fin 2),
      (thetaNet.strandStep (identityState thetaNet) (h, b, (k : ℕ)) (h', b', (k' : ℕ)) ∨
        thetaNet.strandStep (identityState thetaNet) (h', b', (k' : ℕ)) (h, b, (k : ℕ))) →
        EqvGen r (mk h b k) (mk h' b' k') := by
    rintro h b k h' b' k' (s | s)
    · exact .rel _ _ s
    · exact .symm _ _ (.rel _ _ s)
  have a1 := adj 1 false 1 0 false 0 (by unfold SpinRibbonGraph.strandStep; decide)
  have a2 := (adj 1 true 1 1 false 1 (by unfold SpinRibbonGraph.strandStep; decide)).trans _ _ _ a1
  have a3 := (adj 5 true 0 1 true 1 (by unfold SpinRibbonGraph.strandStep; decide)).trans _ _ _ a2
  have a4 := (adj 5 false 0 5 true 0 (by unfold SpinRibbonGraph.strandStep; decide)).trans _ _ _ a3
  have a5 := (adj 3 false 1 5 false 0 (by unfold SpinRibbonGraph.strandStep; decide)).trans _ _ _ a4
  have a6 := (adj 3 true 1 3 false 1 (by unfold SpinRibbonGraph.strandStep; decide)).trans _ _ _ a5
  have a7 := (adj 0 true 0 3 true 1 (by unfold SpinRibbonGraph.strandStep; decide)).trans _ _ _ a6
  have b1 := adj 2 false 1 1 false 0 (by unfold SpinRibbonGraph.strandStep; decide)
  have b2 := (adj 2 true 1 2 false 1 (by unfold SpinRibbonGraph.strandStep; decide)).trans _ _ _ b1
  have b3 := (adj 4 true 0 2 true 1 (by unfold SpinRibbonGraph.strandStep; decide)).trans _ _ _ b2
  have b4 := (adj 4 false 0 4 true 0 (by unfold SpinRibbonGraph.strandStep; decide)).trans _ _ _ b3
  have b5 := (adj 5 false 1 4 false 0 (by unfold SpinRibbonGraph.strandStep; decide)).trans _ _ _ b4
  have b6 := (adj 5 true 1 5 false 1 (by unfold SpinRibbonGraph.strandStep; decide)).trans _ _ _ b5
  have b7 := (adj 1 true 0 5 true 1 (by unfold SpinRibbonGraph.strandStep; decide)).trans _ _ _ b6
  have c1 := adj 0 false 1 2 false 0 (by unfold SpinRibbonGraph.strandStep; decide)
  have c2 := (adj 0 true 1 0 false 1 (by unfold SpinRibbonGraph.strandStep; decide)).trans _ _ _ c1
  have c3 := (adj 3 true 0 0 true 1 (by unfold SpinRibbonGraph.strandStep; decide)).trans _ _ _ c2
  have c4 := (adj 3 false 0 3 true 0 (by unfold SpinRibbonGraph.strandStep; decide)).trans _ _ _ c3
  have c5 := (adj 4 false 1 3 false 0 (by unfold SpinRibbonGraph.strandStep; decide)).trans _ _ _ c4
  have c6 := (adj 4 true 1 4 false 1 (by unfold SpinRibbonGraph.strandStep; decide)).trans _ _ _ c5
  have c7 := (adj 2 true 0 4 true 1 (by unfold SpinRibbonGraph.strandStep; decide)).trans _ _ _ c6
  let rep : Fin 3 → S := ![mk 0 false 0, mk 1 false 0, mk 2 false 0]
  have key : ∀ h b k, EqvGen r (mk h b k) (rep (thetaNetLoop (h, b, k))) := by
    intro h b k
    fin_cases h <;> cases b <;> fin_cases k
    all_goals first
      | exact .refl _ | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6
      | exact a7 | exact b1 | exact b2 | exact b3 | exact b4 | exact b5 | exact b6 | exact b7
      | exact c1 | exact c2 | exact c3 | exact c4 | exact c5 | exact c6 | exact c7
  have key' : ∀ p : S, EqvGen r p (rep (thetaNetLoop p.1)) := by
    rintro ⟨⟨h, b, k⟩, hk⟩
    exact key h b ⟨k, hl h ▸ hk⟩
  have e : Quotient (EqvGen.setoid r) ≃ Fin 3 :=
    { toFun := Quotient.lift (fun p => thetaNetLoop p.1) hg
      invFun := fun i => Quotient.mk _ (rep i)
      left_inv := fun x => Quotient.inductionOn x fun p => Quotient.sound (key' p).symm
      right_inv := by intro i; fin_cases i <;> rfl }
  rw [SpinRibbonGraph.numLoops, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The theta net `(1, 1, 0)` is the loop labelled `1`, evaluating to `Δ₁ = δ`. -/
theorem evaluation_theta_one_one_zero {R : Type*} [CommRing R] {δ : R}
    (J : JonesWenzlSystem R δ) : (thetaGraph 1 1 0).evaluation J = δ := by
  have hadm : (thetaGraph 1 1 0).IsAdmissible := by unfold SpinRibbonGraph.IsAdmissible; decide
  have hD : ∀ D : (∀ h, CrossinglessMatching ((thetaGraph 1 1 0).label h)),
      D = identityState _ :=
    fun D => funext fun h => matching_eq_of_le_one (by fin_cases h <;> decide) _ _
  rw [SpinRibbonGraph.evaluation, if_pos hadm,
    finsum_eq_single _ (identityState _) (fun D hne => absurd (hD D) hne),
    numLoops_theta_one_one_zero, pow_one]
  simp only [identityState, J.coeff_identity, finprod_one, one_mul]

/-- The cup-cap diagram `e₁` of `TL₂`: pairs `0–1` and `2–3`. -/
def cupCap : CrossinglessMatching 2 where
  pair := ![1, 0, 3, 2]
  involutive := by unfold Function.Involutive; decide
  pair_ne := by decide
  noncrossing := by decide

/-- `TL₂` has exactly two diagrams: the identity and `e₁`. -/
theorem matching_two (M : CrossinglessMatching 2) : M = identity 2 ∨ M = cupCap := by
  have hM : M.pair = ![M.pair 0, M.pair 1, M.pair 2, M.pair 3] := by
    funext i; fin_cases i <;> rfl
  have hi : ∀ i, M.pair (M.pair i) = i := M.involutive
  have hn := M.pair_ne
  have hc := M.noncrossing
  rw [CrossinglessMatching.ext_iff, CrossinglessMatching.ext_iff]
  rw [hM] at hi hn hc ⊢
  generalize M.pair 0 = a at hi hn hc ⊢
  generalize M.pair 1 = b at hi hn hc ⊢
  generalize M.pair 2 = c at hi hn hc ⊢
  generalize M.pair 3 = d at hi hn hc ⊢
  revert a b c d
  decide

/-- Gluing the identity of `TL₂` to `e₁` closes one circle. -/
theorem numCircles_identity_cupCap : (identity 2).numCircles cupCap = 1 := by
  rw [CrossinglessMatching.numCircles, Nat.card_eq_one_iff_unique]
  have key : ∀ i, EqvGen (fun i j : Fin (2 * 2) => (identity 2).pair i = j ∨ cupCap.pair i = j)
      i 0 := by
    intro i
    fin_cases i
    · exact .refl _
    · exact .trans 1 2 0 (.rel 1 2 (Or.inl (by decide)))
        (.trans 2 3 0 (.rel 2 3 (Or.inr (by decide))) (.rel 3 0 (Or.inl (by decide))))
    · exact .trans 2 3 0 (.rel 2 3 (Or.inr (by decide))) (.rel 3 0 (Or.inl (by decide)))
    · exact .rel 3 0 (Or.inl (by decide))
  exact ⟨⟨fun x y => Quotient.inductionOn₂ x y fun i j =>
    Quotient.sound ((key i).trans _ _ _ (key j).symm)⟩, ⟨Quotient.mk _ 0⟩⟩

/-- Gluing `e₁` to itself closes two circles. -/
theorem numCircles_cupCap_cupCap : cupCap.numCircles cupCap = 2 := by
  let g : Fin (2 * 2) → Bool := fun i => decide ((i : ℕ) < 2)
  have hg : ∀ a b, EqvGen (fun i j : Fin (2 * 2) => cupCap.pair i = j ∨ cupCap.pair i = j) a b →
      g a = g b := by
    intro a b h
    induction h with
    | rel x y hxy => rcases hxy with rfl | rfl <;> (fin_cases x <;> rfl)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have e : Quotient (cupCap.circles cupCap) ≃ Bool :=
    { toFun := Quotient.lift g hg
      invFun := fun b => if b then Quotient.mk _ 0 else Quotient.mk _ 2
      left_inv := by
        intro x
        induction x using Quotient.inductionOn with
        | h i =>
          fin_cases i
          · rfl
          · exact Quotient.sound (show EqvGen (fun i j : Fin (2 * 2) =>
              cupCap.pair i = j ∨ cupCap.pair i = j) 0 1 from .rel 0 1 (Or.inl (by decide)))
          · rfl
          · exact Quotient.sound (show EqvGen (fun i j : Fin (2 * 2) =>
              cupCap.pair i = j ∨ cupCap.pair i = j) 2 3 from .rel 2 3 (Or.inl (by decide)))
      right_inv := by intro b; cases b <;> rfl }
  rw [CrossinglessMatching.numCircles, Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_bool]

section ThetaTwoOneOne

/-- The loop value of a Jones–Wenzl system is not a zero divisor: the trace form of `TL₁` is a
power `δ ^ k` with `0 < k`, and it is nondegenerate. -/
lemma eq_zero_of_mul_loopValue {R : Type*} [CommRing R] {δ : R} (J : JonesWenzlSystem R δ) {x : R}
    (hx : x * δ = 0) : x = 0 := by
  have hc := J.trace_nondegenerate 1 (fun _ => x) fun E =>
    finsum_eq_zero_of_forall_eq_zero fun D => by
      have hpos : 0 < D.numCircles E := by
        have : Nonempty (Quotient (D.circles E)) := ⟨Quotient.mk _ ⟨0, by decide⟩⟩
        exact Nat.card_pos
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [hk, pow_succ', ← mul_assoc, hx, zero_mul]
  exact congrFun hc (identity 1)

/-- In `f₂ = 1 - δ⁻¹ e₁` the coefficient `c` of `e₁` satisfies `c δ = -1`, over any commutative
ring. -/
lemma jonesWenzl_coeff_cupCap_mul {R : Type*} [CommRing R] {δ : R} (J : JonesWenzlSystem R δ) :
    J.coeff 2 cupCap * δ = -1 := by
  classical
  have hne : cupCap ≠ identity 2 := fun h =>
    absurd (congrArg (fun M : CrossinglessMatching 2 => M.pair 0) h) (by decide)
  have h := J.trace_eq_zero 2 cupCap hne
  rw [finsum_eq_sum_of_support_subset _ (s := {identity 2, cupCap}) ?_] at h
  · rw [Finset.sum_pair hne.symm, J.coeff_identity, numCircles_identity_cupCap,
      numCircles_cupCap_cupCap] at h
    have h2 : (J.coeff 2 cupCap * δ + 1) * δ = 0 := by linear_combination h
    exact eq_neg_of_add_eq_zero_left (eq_zero_of_mul_loopValue J h2)
  · intro D _
    rcases matching_two D with rfl | rfl <;>
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, true_or, or_true]

/-- The steps between strand points are decidable. Local to this block. -/
local instance strandStepDecidable {H : Type*} [DecidableEq H] (G : SpinRibbonGraph H)
    (D : ∀ h, CrossinglessMatching (G.label h)) (p q : H × Bool × ℕ) :
    Decidable (G.strandStep D p q) := by
  unfold SpinRibbonGraph.strandStep
  infer_instance

/-- The other end of the box arc at a strand point. -/
def boxPartner {H : Type*} (G : SpinRibbonGraph H) (D : ∀ h, CrossinglessMatching (G.label h))
    (p : H × Bool × ℕ) : H × Bool × ℕ :=
  if hi : (if p.2.1 then 2 * G.label p.1 - 1 - p.2.2 else p.2.2) < 2 * G.label p.1 then
    G.boxPoint p.1 ((D p.1).pair ⟨_, hi⟩)
  else p

/-- The other end of the vertex arc (on the vertex side) or of the midpoint junction (on the
midpoint side) at a strand point. -/
def arcPartner {H : Type*} (G : SpinRibbonGraph H) (p : H × Bool × ℕ) : H × Bool × ℕ :=
  if p.2.1 then (G.edgeInv p.1, true, G.label p.1 - 1 - p.2.2)
  else if p.2.2 < (G.label p.1 + G.label (G.rotation p.1) -
      G.label (G.rotation (G.rotation p.1))) / 2 then
    (G.rotation p.1, false, G.label (G.rotation p.1) - 1 - p.2.2)
  else (G.rotation (G.rotation p.1), false, G.label p.1 - 1 - p.2.2)

/-- Walking along the loop through a strand point: box arcs alternate with vertex arcs and midpoint
junctions. -/
def strandWalk {H : Type*} (G : SpinRibbonGraph H) (D : ∀ h, CrossinglessMatching (G.label h)) :
    ℕ → H × Bool × ℕ → H × Bool × ℕ
  | 0, p => p
  | j + 1, p =>
    if j % 2 = 0 then boxPartner G D (strandWalk G D j p) else arcPartner G (strandWalk G D j p)

/-- Counting the loops of a state from a certificate: a loop index `f` that is constant along the
steps, and for each index `i` a strand point `rep i` of that index which the walk from every
strand point of index `i` reaches in fewer than `N` steps. -/
lemma numLoops_eq_of_walk {H : Type*} (G : SpinRibbonGraph H)
    (D : ∀ h, CrossinglessMatching (G.label h)) {m : ℕ} (N : ℕ)
    (f : H × Bool × ℕ → Fin m) (rep : Fin m → H × Bool × ℕ)
    (hrep : ∀ i, (rep i).2.2 < G.label (rep i).1 ∧ f (rep i) = i)
    (hf : ∀ (h : H) (b : Bool) (k : Fin (G.label h)) (h' : H) (b' : Bool) (k' : Fin (G.label h')),
      G.strandStep D (h, b, k) (h', b', k') → f (h, b, k) = f (h', b', k'))
    (hstep : ∀ (h : H) (b : Bool) (k : Fin (G.label h)),
      ((boxPartner G D (h, b, k)).2.2 < G.label (boxPartner G D (h, b, k)).1 ∧
        G.strandStep D (h, b, k) (boxPartner G D (h, b, k))) ∧
      (arcPartner G (h, b, k)).2.2 < G.label (arcPartner G (h, b, k)).1 ∧
        (G.strandStep D (h, b, k) (arcPartner G (h, b, k)) ∨
          G.strandStep D (arcPartner G (h, b, k)) (h, b, k)))
    (hwalk : ∀ (h : H) (b : Bool) (k : Fin (G.label h)),
      ∃ j < N, strandWalk G D j (h, b, k) = rep (f (h, b, k))) :
    G.numLoops D = m := by
  let S := {p : H × Bool × ℕ // p.2.2 < G.label p.1}
  let r := fun p q : S => G.strandStep D p.1 q.1
  have hg : ∀ p q : S, EqvGen r p q → f p.1 = f q.1 := by
    intro p q h
    induction h with
    | rel x y hxy =>
      obtain ⟨⟨h, b, k⟩, hk⟩ := x
      obtain ⟨⟨h', b', k'⟩, hk'⟩ := y
      exact hf h b ⟨k, hk⟩ h' b' ⟨k', hk'⟩ hxy
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hs : ∀ x : H × Bool × ℕ, ∀ hx : x.2.2 < G.label x.1,
      (∃ hq, EqvGen r ⟨x, hx⟩ ⟨boxPartner G D x, hq⟩) ∧
        ∃ hq, EqvGen r ⟨x, hx⟩ ⟨arcPartner G x, hq⟩ := by
    rintro ⟨h, b, k⟩ hk
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hstep h b ⟨k, hk⟩
    refine ⟨⟨h1, .rel _ _ h2⟩, h3, ?_⟩
    rcases h4 with h4 | h4
    · exact .rel _ _ h4
    · exact .symm _ _ (.rel _ _ h4)
  have hw : ∀ (j : ℕ) (p : S),
      ∃ hq : (strandWalk G D j p.1).2.2 < G.label (strandWalk G D j p.1).1,
        EqvGen r p ⟨strandWalk G D j p.1, hq⟩ := by
    intro j p
    induction j with
    | zero => exact ⟨p.2, .refl _⟩
    | succ j ih =>
      obtain ⟨hq, hpq⟩ := ih
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hs _ hq
      by_cases hj : j % 2 = 0
      · have e : strandWalk G D (j + 1) p.1 = boxPartner G D (strandWalk G D j p.1) := by
          rw [strandWalk, if_pos hj]
        exact ⟨e ▸ h1, by
          have := hpq.trans _ _ _ h2
          convert this using 2⟩
      · have e : strandWalk G D (j + 1) p.1 = arcPartner G (strandWalk G D j p.1) := by
          rw [strandWalk, if_neg hj]
        exact ⟨e ▸ h3, by
          have := hpq.trans _ _ _ h4
          convert this using 2⟩
  have key : ∀ p : S, EqvGen r p ⟨rep (f p.1), (hrep (f p.1)).1⟩ := by
    rintro ⟨⟨h, b, k⟩, hk⟩
    obtain ⟨j, -, hj⟩ := hwalk h b ⟨k, hk⟩
    obtain ⟨hq, hpq⟩ := hw j ⟨(h, b, k), hk⟩
    convert hpq using 2
    exact hj.symm
  have e : Quotient (EqvGen.setoid r) ≃ Fin m :=
    { toFun := Quotient.lift (fun p => f p.1) hg
      invFun := fun i => Quotient.mk _ ⟨rep i, (hrep i).1⟩
      left_inv := fun x => Quotient.inductionOn x fun p => Quotient.sound (key p).symm
      right_inv := fun i => (hrep i).2 }
  rw [SpinRibbonGraph.numLoops, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The state of the theta net `θ(2, 1, 1)` with the diagrams `x`, `y` in the boxes of the two
halves `0`, `3` of the edge labelled `2`; the other four boxes have one strand. -/
def thetaState (x y : CrossinglessMatching 2) :
    ∀ h, CrossinglessMatching ((thetaGraph 2 1 1).label h)
  | 0 => x
  | 1 => identity 1
  | 2 => identity 1
  | 3 => y
  | 4 => identity 1
  | 5 => identity 1

/-- With the identity in both boxes, `θ(2, 1, 1)` closes into two loops, one around each of the two
faces next to the edge labelled `2`. -/
lemma numLoops_thetaState_identity_identity :
    (thetaGraph 2 1 1).numLoops (thetaState (identity 2) (identity 2)) = 2 := by
  refine numLoops_eq_of_walk _ _ 8
    (fun p => if p.2.2 = 0 then ![0, 0, 1, 1, 1, 0] p.1 else ![1, 0, 0, 0, 0, 0] p.1)
    ![(0, false, 0), (0, false, 1)] ?_ ?_ ?_ ?_ <;> decide

/-- With `e₁` in the box of dart `0` only, `θ(2, 1, 1)` closes into one loop. -/
lemma numLoops_thetaState_cupCap_identity :
    (thetaGraph 2 1 1).numLoops (thetaState cupCap (identity 2)) = 1 := by
  refine numLoops_eq_of_walk _ _ 16 (fun _ => 0) (fun _ => (0, false, 0)) ?_ ?_ ?_ ?_ <;> decide

/-- With `e₁` in the box of dart `3` only, `θ(2, 1, 1)` closes into one loop. -/
lemma numLoops_thetaState_identity_cupCap :
    (thetaGraph 2 1 1).numLoops (thetaState (identity 2) cupCap) = 1 := by
  refine numLoops_eq_of_walk _ _ 16 (fun _ => 0) (fun _ => (0, false, 0)) ?_ ?_ ?_ ?_ <;> decide

/-- With `e₁` in both boxes, `θ(2, 1, 1)` closes into two loops: the circle between the two boxes
and the loop through the two edges labelled `1`. -/
lemma numLoops_thetaState_cupCap_cupCap :
    (thetaGraph 2 1 1).numLoops (thetaState cupCap cupCap) = 2 := by
  refine numLoops_eq_of_walk _ _ 12
    (fun p => if p.2.1 then ![1, 0, 0, 1, 0, 0] p.1 else 0)
    ![(0, false, 0), (0, true, 0)] ?_ ?_ ?_ ?_ <;> decide

/-- Every state of `θ(2, 1, 1)` is given by its diagrams in the boxes of the darts `0` and `3`. -/
lemma eq_thetaState (D : ∀ h, CrossinglessMatching ((thetaGraph 2 1 1).label h)) :
    D = thetaState (D 0) (D 3) := by
  funext h
  fin_cases h
  · rfl
  · exact matching_eq_of_le_one (by decide) _ _
  · exact matching_eq_of_le_one (by decide) _ _
  · rfl
  · exact matching_eq_of_le_one (by decide) _ _
  · exact matching_eq_of_le_one (by decide) _ _

/-- A sum over the states of `θ(2, 1, 1)` has four terms. -/
lemma finsum_thetaState {M : Type*} [AddCommMonoid M]
    (F : (∀ h, CrossinglessMatching ((thetaGraph 2 1 1).label h)) → M) :
    ∑ᶠ D, F D = F (thetaState (identity 2) (identity 2)) + F (thetaState cupCap (identity 2)) +
      F (thetaState (identity 2) cupCap) + F (thetaState cupCap cupCap) := by
  classical
  have hne : cupCap ≠ identity 2 := fun h =>
    absurd (congrArg (fun M : CrossinglessMatching 2 => M.pair 0) h) (by decide)
  have hinj : ∀ x y x' y', thetaState x y = thetaState x' y' → x = x' ∧ y = y' :=
    fun x y x' y' h => ⟨congrFun h 0, congrFun h 3⟩
  rw [finsum_eq_sum_of_support_subset F (s := {thetaState (identity 2) (identity 2),
    thetaState cupCap (identity 2), thetaState (identity 2) cupCap, thetaState cupCap cupCap})]
  · rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_pair, add_assoc, add_assoc]
    · exact fun h => hne (hinj _ _ _ _ h).1.symm
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hne (hinj _ _ _ _ h).1, fun h => hne (hinj _ _ _ _ h).2.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hne (hinj _ _ _ _ h).1.symm, fun h => hne (hinj _ _ _ _ h).2.symm,
        fun h => hne (hinj _ _ _ _ h).1.symm⟩
  · intro D _
    rw [eq_thetaState D]
    rcases matching_two (D 0) with h0 | h0 <;> rcases matching_two (D 3) with h3 | h3 <;>
      rw [h0, h3] <;>
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, true_or, or_true]

/-- The coefficient of a state of `θ(2, 1, 1)`: the boxes with one strand contribute `1`. -/
lemma finprod_coeff_thetaState {R : Type*} [CommRing R] {δ : R} (J : JonesWenzlSystem R δ)
    (x y : CrossinglessMatching 2) :
    ∏ᶠ h, J.coeff ((thetaGraph 2 1 1).label h) (thetaState x y h) = J.coeff 2 x * J.coeff 2 y := by
  rw [finprod_eq_prod_of_fintype, Fin.prod_univ_six]
  have h1 := J.coeff_identity 1
  show J.coeff 2 x * J.coeff 1 (identity 1) * J.coeff 1 (identity 1) * J.coeff 2 y *
    J.coeff 1 (identity 1) * J.coeff 1 (identity 1) = _
  rw [h1]
  ring

/-- The theta net with labels `(2, 1, 1)` has the `evaluation` `θ(2, 1, 1) = Δ₂ = δ² - 1` of
Kauffman–Lins for every Jones–Wenzl system: a sum over four states in which the coefficient `-δ⁻¹`
of `e₁` in `f₂` and the steps of `strandStep` across the boxes with `e₁` enter. -/
theorem evaluation_theta_two_one_one {R : Type*} [CommRing R] {δ : R} (J : JonesWenzlSystem R δ) :
    (thetaGraph 2 1 1).evaluation J = δ ^ 2 - 1 := by
  have hc := jonesWenzl_coeff_cupCap_mul J
  have hadm : (thetaGraph 2 1 1).IsAdmissible := by
    unfold SpinRibbonGraph.IsAdmissible; decide
  rw [SpinRibbonGraph.evaluation, if_pos hadm, finsum_thetaState,
    numLoops_thetaState_identity_identity, numLoops_thetaState_cupCap_identity,
    numLoops_thetaState_identity_cupCap, numLoops_thetaState_cupCap_cupCap,
    finprod_coeff_thetaState, finprod_coeff_thetaState, finprod_coeff_thetaState,
    finprod_coeff_thetaState, J.coeff_identity]
  linear_combination (J.coeff 2 cupCap * δ + 1) * hc

end ThetaTwoOneOne

/-- In `f₂ = 1 - δ⁻¹ e₁` the coefficient of `e₁` is `-δ⁻¹`. -/
theorem jonesWenzl_coeff_cupCap {K : Type*} [Field K] {δ : K} (hδ : δ ≠ 0)
    (J : JonesWenzlSystem K δ) : J.coeff 2 cupCap = -δ⁻¹ := by
  classical
  have hne : cupCap ≠ identity 2 := fun h =>
    absurd (congrArg (fun M : CrossinglessMatching 2 => M.pair 0) h) (by decide)
  have h := J.trace_eq_zero 2 cupCap hne
  rw [finsum_eq_sum_of_support_subset _ (s := {identity 2, cupCap}) ?_] at h
  · rw [Finset.sum_pair hne.symm, J.coeff_identity, numCircles_identity_cupCap,
      numCircles_cupCap_cupCap] at h
    have h2 : δ * (J.coeff 2 cupCap * δ + 1) = 0 := by linear_combination h
    have h3 := (mul_eq_zero.mp h2).resolve_left hδ
    calc J.coeff 2 cupCap = J.coeff 2 cupCap * δ * δ⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hδ, mul_one]
      _ = -δ⁻¹ := by rw [show J.coeff 2 cupCap * δ = -1 by linear_combination h3, neg_one_mul]
  · intro D _
    rcases matching_two D with rfl | rfl <;>
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, true_or, or_true]

/-- At `δ = 0` over `ℚ` there is no Jones–Wenzl system (`f₂` does not exist): on `TL₁` the trace
form is `0¹ = 0`, which is degenerate. -/
theorem isEmpty_jonesWenzlSystem_zero : IsEmpty (JonesWenzlSystem ℚ 0) := by
  refine ⟨fun J => ?_⟩
  have hc := J.trace_nondegenerate 1 (fun _ => 1) fun E =>
    finsum_eq_zero_of_forall_eq_zero fun D => by
      have hpos : 0 < D.numCircles E := by
        have : Nonempty (Quotient (D.circles E)) := ⟨Quotient.mk _ ⟨0, by decide⟩⟩
        exact Nat.card_pos
      rw [zero_pow hpos.ne', mul_zero]
  exact one_ne_zero (congrFun hc (identity 1))

/-- A Jones–Wenzl system is unique, as the docstring of `JonesWenzlSystem` says: two systems over
the same ring with the same loop value are equal, because the coefficient `1` on the identity, the
vanishing traces and the nondegenerate trace form determine every `f_n`.
What this statement is worth: it is the word ⸤unique⸥ of the docstring, on the structure as declared.
It is trivial over the zero ring, and vacuous at a pair `(R, δ)` with no system (`ℚ`, `δ = 0`);
its content is at a pair where a system exists (the one constructed in this file is over `ℚ(t)` at
`δ = t⁻¹`). -/
theorem jonesWenzlSystem_unique {R : Type*} [CommRing R] {δ : R} (J J' : JonesWenzlSystem R δ) :
    J = J' := by
  classical
  have key : J.coeff = J'.coeff := by
    funext n
    have : Finite (CrossinglessMatching n) :=
      Finite.of_injective CrossinglessMatching.pair fun _ _ h => CrossinglessMatching.ext h
    let _ : Fintype (CrossinglessMatching n) := Fintype.ofFinite _
    let F : (CrossinglessMatching n → R) → CrossinglessMatching n → R :=
      fun x E => ∑ D, x D * δ ^ D.numCircles E
    have hJ : ∀ E, E ≠ identity n → F (J.coeff n) E = 0 := fun E hE => by
      have := J.trace_eq_zero n E hE
      rwa [finsum_eq_sum_of_fintype] at this
    have hJ' : ∀ E, E ≠ identity n → F (J'.coeff n) E = 0 := fun E hE => by
      have := J'.trace_eq_zero n E hE
      rwa [finsum_eq_sum_of_fintype] at this
    have hnd : ∀ x : CrossinglessMatching n → R, (∀ E, F x E = 0) → x = 0 := fun x hx =>
      J.trace_nondegenerate n x fun E => by rw [finsum_eq_sum_of_fintype]; exact hx E
    set t := F (J.coeff n) (identity n) with ht
    set t' := F (J'.coeff n) (identity n) with ht'
    have h1 : (fun D => t' * J.coeff n D - t * J'.coeff n D) = 0 := by
      apply hnd
      intro E
      have hE : F (fun D => t' * J.coeff n D - t * J'.coeff n D) E =
          t' * F (J.coeff n) E - t * F (J'.coeff n) E := by
        simp only [F, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun D _ => by ring
      rw [hE]
      by_cases h : E = identity n
      · subst h; rw [← ht, ← ht']; ring
      · rw [hJ E h, hJ' E h]; ring
    have htt : t' = t := by
      have := congrFun h1 (identity n)
      simp only [Pi.zero_apply, J.coeff_identity, J'.coeff_identity, mul_one] at this
      exact sub_eq_zero.mp this
    have h2 : (fun D => J.coeff n D - J'.coeff n D) = 0 := by
      apply hnd
      intro E
      have hE : F (fun D => J.coeff n D - J'.coeff n D) E =
          F (J.coeff n) E - F (J'.coeff n) E := by
        simp only [F, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun D _ => by ring
      rw [hE]
      by_cases h : E = identity n
      · subst h; rw [← ht, ← ht', htt]; ring
      · rw [hJ E h, hJ' E h]; ring
    funext D
    exact sub_eq_zero.mp (congrFun h2 D)
  cases J; cases J'
  simp only at key
  subst key
  rfl

/-- The face sum of a tuple of naturals. -/
def faceSumN (n : Fin 6 → ℕ) (f : Fin 4) : ℕ :=
  n (tetrahedronFace f 0) + n (tetrahedronFace f 1) + n (tetrahedronFace f 2)

/-- The face sums of `n / 10` are those of `n`, divided by `10`. -/
theorem sixTupleFaceSum_div_ten (n : Fin 6 → ℕ) (f : Fin 4) :
    sixTupleFaceSum (fun i => (n i : ℝ) / 10) f = (faceSumN n f : ℝ) / 10 := by
  rw [sixTupleFaceSum, Fin.sum_univ_three, faceSumN]; push_cast; ring

/-- `(6, 6, 2, 1, 2, 6)`, i.e. `θ = (0.6, 0.6, 0.2, 0.1, 0.2, 0.6)` after dividing by `10`. -/
def tupleA : Fin 6 → ℕ := ![6, 6, 2, 1, 2, 6]

/-- R-admissible with the faces `(0,1,2)`, `(0,4,5)`, `(3,1,5)`, `(3,4,2)`, although `(θ₃, θ₂, θ₅)`
violates the triangle inequality. -/
theorem isRAdmissible_example : IsRAdmissibleSixTuple fun i => (tupleA i : ℝ) / 10 := by
  have h₁ : ∀ i, tupleA i ≤ 10 := by decide
  have h₂ : ∀ f k, 2 * tupleA (tetrahedronFace f k) < faceSumN tupleA f := by decide
  refine ⟨fun i => ⟨?_, ?_⟩, fun f k => ?_⟩
  · show (0 : ℝ) ≤ (tupleA i : ℝ) / 10
    positivity
  · show (tupleA i : ℝ) / 10 ≤ 1
    have : (tupleA i : ℝ) ≤ 10 := by exact_mod_cast h₁ i
    linarith
  · rw [sixTupleFaceSum_div_ten]
    show 2 * ((tupleA (tetrahedronFace f k) : ℝ) / 10) < (faceSumN tupleA f : ℝ) / 10
    have : (2 : ℝ) * (tupleA (tetrahedronFace f k) : ℝ) < (faceSumN tupleA f : ℝ) := by
      exact_mod_cast h₂ f k
    linarith

/-- `(5, 5, 10, 5, 5, 10)`, i.e. `θ = (1/2, 1/2, 1, 1/2, 1/2, 1)` after dividing by `10`. -/
def tupleB : Fin 6 → ℕ := ![5, 5, 10, 5, 5, 10]

/-- A degenerate triangle `(1/2, 1/2, 1)` is not R-admissible: the inequalities are strict. -/
theorem not_isRAdmissible_degenerate : ¬ IsRAdmissibleSixTuple fun i => (tupleB i : ℝ) / 10 := by
  intro h
  have h' := h.2 0 2
  rw [sixTupleFaceSum_div_ten] at h'
  replace h' : 2 * ((tupleB (tetrahedronFace 0 2) : ℝ) / 10) < (faceSumN tupleB 0 : ℝ) / 10 := h'
  have h'' : 2 * tupleB (tetrahedronFace 0 2) < faceSumN tupleB 0 := by
    have : (2 : ℝ) * (tupleB (tetrahedronFace 0 2) : ℝ) < (faceSumN tupleB 0 : ℝ) := by linarith
    exact_mod_cast this
  revert h''
  decide

/-- A tuple outside `[0,1]^6` is not R-admissible, though its triangles are fine. -/
theorem not_isRAdmissible_two : ¬ IsRAdmissibleSixTuple fun _ => 2 := by
  intro h
  have := h.1 0
  norm_num at this

/-- The regular tuple `θᵢ = 1/2` is of hyperbolic type. -/
theorem isHyperbolic_half : IsHyperbolicSixTuple fun _ => 1 / 2 := by
  refine ⟨⟨fun i => ?_, fun f k => ?_⟩, fun f => ?_⟩ <;>
    norm_num [sixTupleFaceSum, Fin.sum_univ_three]

/-- `(9, 9, 1, 9, 9, 1)`, i.e. `θ = (0.9, 0.9, 0.1, 0.9, 0.9, 0.1)` after dividing by `10`. -/
def tupleH : Fin 6 → ℕ := ![9, 9, 1, 9, 9, 1]

/-- `(0.9, 0.9, 0.1, 0.9, 0.9, 0.1)` is R-admissible with face sums in `(1, 2)` but
`0.9 + 0.9 - 0.1 ≥ 1`: not of hyperbolic type. -/
theorem not_isHyperbolic_example : ¬ IsHyperbolicSixTuple fun i => (tupleH i : ℝ) / 10 := by
  intro h
  have h' := (h.2 0).2 2
  rw [sixTupleFaceSum_div_ten] at h'
  replace h' :
    (faceSumN tupleH 0 : ℝ) / 10 - 2 * ((tupleH (tetrahedronFace 0 2) : ℝ) / 10) < 1 := h'
  have h'' : faceSumN tupleH 0 < 10 + 2 * tupleH (tetrahedronFace 0 2) := by
    have : (faceSumN tupleH 0 : ℝ) < 10 + 2 * (tupleH (tetrahedronFace 0 2) : ℝ) := by linarith
    exact_mod_cast this
  revert h''
  decide

/-- The tuple `θᵢ = 1/4` is of Reshetikhin–Turaev type. -/
theorem isReshetikhinTuraev_quarter : IsReshetikhinTuraevSixTuple fun _ => 1 / 4 := by
  refine ⟨⟨fun i => ?_, fun f k => ?_⟩, fun f => ?_⟩ <;>
    norm_num [sixTupleFaceSum, Fin.sum_univ_three]

/-- `θᵢ = 0.45` has every entry below `1/2` but face sums `1.35 ≥ 1`: not of RT type. -/
theorem not_isReshetikhinTuraev_example : ¬ IsReshetikhinTuraevSixTuple fun _ => 9 / 20 := by
  intro h
  have := (h.2 0).2
  norm_num [sixTupleFaceSum, Fin.sum_univ_three] at this

/-- No tuple is of both hyperbolic and Reshetikhin–Turaev type. -/
theorem not_isHyperbolic_and_isReshetikhinTuraev (θ : Fin 6 → ℝ) :
    ¬ (IsHyperbolicSixTuple θ ∧ IsReshetikhinTuraevSixTuple θ) := by
  rintro ⟨h, r⟩
  have := (h.2 0).1.1
  have := (r.2 0).2
  linarith

/-- The 6-tuple `(1, 2, 4, 8, 16, 32)`: a sum of its entries determines the indices summed. -/
def binaryTuple : Fin 6 → ℝ := ![1, 2, 4, 8, 16, 32]

/-- The squares of `(1, 2, 4, 8, 16, 32)`: `Q₁ = 27π`, `Q₂ = 45π`, `Q₃ = 54π`. -/
theorem sixTupleSquare_binary : sixTupleSquare binaryTuple 0 = π * 27 ∧
    sixTupleSquare binaryTuple 1 = π * 45 ∧ sixTupleSquare binaryTuple 2 = π * 54 := by
  refine ⟨?_, ?_, ?_⟩
  · show π * ((1 : ℝ) + 2 + 8 + 16) = π * 27
    norm_num
  · show π * ((1 : ℝ) + 8 + 4 + 32) = π * 45
    norm_num
  · show π * ((2 : ℝ) + 16 + 4 + 32) = π * 54
    norm_num

/-- The triangles of `(1, 2, 4, 8, 16, 32)`: `T₀ = 7π`, `T₁ = 49π`, `T₂ = 42π`, `T₃ = 28π`, and
`T = 49π`. -/
theorem sixTupleTriangle_binary :
    (sixTupleTriangle binaryTuple 0 = π * 7 ∧ sixTupleTriangle binaryTuple 1 = π * 49 ∧
      sixTupleTriangle binaryTuple 2 = π * 42 ∧ sixTupleTriangle binaryTuple 3 = π * 28) ∧
      sixTupleTriangleMax binaryTuple = π * 49 := by
  have h0 : sixTupleTriangle binaryTuple 0 = π * 7 := by
    rw [sixTupleTriangle, sixTupleFaceSum, Fin.sum_univ_three]
    show π * ((1 : ℝ) + 2 + 4) = π * 7
    norm_num
  have h1 : sixTupleTriangle binaryTuple 1 = π * 49 := by
    rw [sixTupleTriangle, sixTupleFaceSum, Fin.sum_univ_three]
    show π * ((1 : ℝ) + 16 + 32) = π * 49
    norm_num
  have h2 : sixTupleTriangle binaryTuple 2 = π * 42 := by
    rw [sixTupleTriangle, sixTupleFaceSum, Fin.sum_univ_three]
    show π * ((8 : ℝ) + 2 + 32) = π * 42
    norm_num
  have h3 : sixTupleTriangle binaryTuple 3 = π * 28 := by
    rw [sixTupleTriangle, sixTupleFaceSum, Fin.sum_univ_three]
    show π * ((8 : ℝ) + 16 + 4) = π * 28
    norm_num
  refine ⟨⟨h0, h1, h2, h3⟩, ?_⟩
  have hπ := Real.pi_pos
  rw [sixTupleTriangleMax, h0, h1, h2, h3, max_eq_right (show π * 7 ≤ π * 49 by linarith),
    max_eq_left (show π * 28 ≤ π * 42 by linarith), max_eq_left (show π * 42 ≤ π * 49 by linarith)]

/-- A 6-tuple in `[0,1]^6` is R-admissible (`IsRAdmissibleSixTuple`) exactly when its largest
triangle `sixTupleTriangleMax` is smaller than each of its three squares `sixTupleSquare`,
`T < Q_j`.
It is a consequence of the module's own definitions (the twelve triangle
inequalities are, one for one, the twelve inequalities `T_f < Q_j`), stated at the declared width:
every `θ : Fin 6 → ℝ`, the squares and triangles being linear forms with no conventional value.
It discharges nothing of Theorem 3.9 of the source: its forward half is one line of the first
sentence of the printed proof, not the proof. -/
theorem isRAdmissibleSixTuple_iff_triangleMax_lt_square (θ : Fin 6 → ℝ) :
    IsRAdmissibleSixTuple θ ↔
      (∀ i, θ i ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ j, sixTupleTriangleMax θ < sixTupleSquare θ j := by
  have hπ := Real.pi_pos
  have hF : ∀ f, sixTupleFaceSum θ f =
      θ (tetrahedronFace f 0) + θ (tetrahedronFace f 1) + θ (tetrahedronFace f 2) := fun f => by
    rw [sixTupleFaceSum, Fin.sum_univ_three]
  have hT : ∀ f, sixTupleTriangle θ f =
      π * (θ (tetrahedronFace f 0) + θ (tetrahedronFace f 1) + θ (tetrahedronFace f 2)) :=
    fun f => by rw [sixTupleTriangle, hF]
  have hT0 : sixTupleTriangle θ 0 = π * (θ 0 + θ 1 + θ 2) := hT 0
  have hT1 : sixTupleTriangle θ 1 = π * (θ 0 + θ 4 + θ 5) := hT 1
  have hT2 : sixTupleTriangle θ 2 = π * (θ 3 + θ 1 + θ 5) := hT 2
  have hT3 : sixTupleTriangle θ 3 = π * (θ 3 + θ 4 + θ 2) := hT 3
  have hmax : ∀ x, sixTupleTriangleMax θ < π * x ↔
      (θ 0 + θ 1 + θ 2 < x ∧ θ 0 + θ 4 + θ 5 < x) ∧ θ 3 + θ 1 + θ 5 < x ∧ θ 3 + θ 4 + θ 2 < x :=
    fun x => by
      rw [sixTupleTriangleMax, hT0, hT1, hT2, hT3, max_lt_iff, max_lt_iff, max_lt_iff,
        mul_lt_mul_iff_right₀ hπ, mul_lt_mul_iff_right₀ hπ, mul_lt_mul_iff_right₀ hπ,
        mul_lt_mul_iff_right₀ hπ]
  have hQ : (∀ j, sixTupleTriangleMax θ < sixTupleSquare θ j) ↔
      sixTupleTriangleMax θ < π * (θ 0 + θ 1 + θ 3 + θ 4) ∧
        sixTupleTriangleMax θ < π * (θ 0 + θ 3 + θ 2 + θ 5) ∧
          sixTupleTriangleMax θ < π * (θ 1 + θ 4 + θ 2 + θ 5) :=
    ⟨fun h => ⟨h 0, h 1, h 2⟩, fun h j => by
      fin_cases j
      exacts [h.1, h.2.1, h.2.2]⟩
  rw [hQ, hmax, hmax, hmax, IsRAdmissibleSixTuple]
  refine and_congr Iff.rfl ?_
  simp only [hF]
  constructor
  · intro h
    have h00 : 2 * θ 0 < θ 0 + θ 1 + θ 2 := h 0 0
    have h01 : 2 * θ 1 < θ 0 + θ 1 + θ 2 := h 0 1
    have h02 : 2 * θ 2 < θ 0 + θ 1 + θ 2 := h 0 2
    have h10 : 2 * θ 0 < θ 0 + θ 4 + θ 5 := h 1 0
    have h11 : 2 * θ 4 < θ 0 + θ 4 + θ 5 := h 1 1
    have h12 : 2 * θ 5 < θ 0 + θ 4 + θ 5 := h 1 2
    have h20 : 2 * θ 3 < θ 3 + θ 1 + θ 5 := h 2 0
    have h21 : 2 * θ 1 < θ 3 + θ 1 + θ 5 := h 2 1
    have h22 : 2 * θ 5 < θ 3 + θ 1 + θ 5 := h 2 2
    have h30 : 2 * θ 3 < θ 3 + θ 4 + θ 2 := h 3 0
    have h31 : 2 * θ 4 < θ 3 + θ 4 + θ 2 := h 3 1
    have h32 : 2 * θ 2 < θ 3 + θ 4 + θ 2 := h 3 2
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨⟨a0, a1⟩, a2, a3⟩, ⟨⟨b0, b1⟩, b2, b3⟩, ⟨c0, c1⟩, c2, c3⟩ f k
    fin_cases f <;> fin_cases k
    · show 2 * θ 0 < θ 0 + θ 1 + θ 2
      linarith
    · show 2 * θ 1 < θ 0 + θ 1 + θ 2
      linarith
    · show 2 * θ 2 < θ 0 + θ 1 + θ 2
      linarith
    · show 2 * θ 0 < θ 0 + θ 4 + θ 5
      linarith
    · show 2 * θ 4 < θ 0 + θ 4 + θ 5
      linarith
    · show 2 * θ 5 < θ 0 + θ 4 + θ 5
      linarith
    · show 2 * θ 3 < θ 3 + θ 1 + θ 5
      linarith
    · show 2 * θ 1 < θ 3 + θ 1 + θ 5
      linarith
    · show 2 * θ 5 < θ 3 + θ 1 + θ 5
      linarith
    · show 2 * θ 3 < θ 3 + θ 4 + θ 2
      linarith
    · show 2 * θ 4 < θ 3 + θ 4 + θ 2
      linarith
    · show 2 * θ 2 < θ 3 + θ 4 + θ 2
      linarith

/-- The Jones–Wenzl system over the zero ring: every coefficient is `0 = 1`. Degenerate. -/
def jonesWenzlSystemPUnit : JonesWenzlSystem PUnit 0 where
  coeff _ _ := 0
  coeff_identity _ := Subsingleton.elim _ _
  trace_eq_zero _ _ _ := Subsingleton.elim _ _
  trace_nondegenerate _ _ _ := Subsingleton.elim _ _

namespace PrepWitness

/-- The first fold of a half-band of the planar theta net. -/
def foldA (t s : ℝ) : ℝ := max 0 (1 - 2 * s - t)

/-- The second fold of a half-band of the planar theta net. -/
def foldB (t s : ℝ) : ℝ := max 0 (2 * s - 1 - t)

/-- The half-band of dart `h` of the planar theta net at length `t` and width `s`, as a map
`ℝ² → ℝ²`: affine on three triangles of the square, folded along `foldA` and `foldB`. -/
def bandXY (h : Fin 6) (t s : ℝ) : ℝ × ℝ :=
  (![-1, -1, -1, 1, 1, 1] h + ![2, 2, 2, -2, -2, -2] h * s + ![0, -5, 5, 0, 5, -5] h * t +
      ![0, 1, 2, 0, -1, -2] h * foldA t s + ![0, -2, -1, 0, 2, 1] h * foldB t s,
    ![0, 0, 0, 6, 6, 6] h + ![3, 3, 3, -3, -3, -3] h * t +
      ![1, -1, 1, -1, 1, -1] h * foldA t s + ![1, 1, -1, -1, -1, 1] h * foldB t s)

/-- The edge involution of the theta graph. -/
def ei : Fin 6 → Fin 6 := ![3, 5, 4, 0, 2, 1]

/-- The rotation of the theta graph. -/
def ro : Fin 6 → Fin 6 := ![1, 2, 0, 4, 5, 3]

/-- The three regimes of the two folds of a half-band. -/
theorem fold_cases {t s : ℝ} (ht : 0 ≤ t) :
    (0 ≤ 1 - 2 * s - t ∧ foldA t s = 1 - 2 * s - t ∧ foldB t s = 0) ∨
    (0 ≤ 2 * s - 1 - t ∧ foldA t s = 0 ∧ foldB t s = 2 * s - 1 - t) ∨
    (1 - 2 * s - t ≤ 0 ∧ 2 * s - 1 - t ≤ 0 ∧ foldA t s = 0 ∧ foldB t s = 0) := by
  unfold foldA foldB
  rcases le_total 0 (1 - 2 * s - t) with h1 | h1
  · left; exact ⟨h1, max_eq_right h1, max_eq_left (by linarith)⟩
  · rcases le_total 0 (2 * s - 1 - t) with h2 | h2
    · right; left; exact ⟨h2, max_eq_left h1, max_eq_right h2⟩
    · right; right; exact ⟨h1, h2, max_eq_left h1, max_eq_left h2⟩

/-- The conclusion of the gluing law of the planar theta net, over the reals. -/
def Glued (h h' : Fin 6) (t s t' s' : ℝ) : Prop :=
  (h = h' ∧ t = t' ∧ s = s') ∨ (h' = ei h ∧ t = 1 ∧ t' = 1 ∧ s' = 1 - s) ∨
    (t = 0 ∧ t' = 0 ∧ s' = 1 - s ∧ ((h' = ro h ∧ s ≤ 1 / 2) ∨ (h = ro h' ∧ s' ≤ 1 / 2)))

/-- The gluing law for the half-bands at dart `h`, given their images agree. -/
abbrev GluedImp (h : Fin 6) : Prop :=
  ∀ (h' : Fin 6) (t s t' s' : ℝ), 0 ≤ t → t ≤ 1 → 0 ≤ s → s ≤ 1 → 0 ≤ t' → t' ≤ 1 → 0 ≤ s' →
    s' ≤ 1 → bandXY h t s = bandXY h' t' s' → Glued h h' t s t' s'

/-- The gluing law at dart `0`: case split on the two folds of each point and on `h'`. -/
theorem gluedImp_zero : GluedImp 0 := by
  intro h' t s t' s' ht ht1 hs hs1 ht' ht1' hs' hs1' heq
  rw [bandXY, bandXY, Prod.mk.injEq] at heq
  obtain ⟨ex, ey⟩ := heq
  unfold Glued
  rcases fold_cases (s := s) ht with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a0, a2, a3⟩ <;>
  rcases fold_cases (s := s') ht' with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b0, b2, b3⟩ <;>
  rw [a2, a3, b2, b3] at ex ey <;>
  fin_cases h' <;>
  simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, mul_zero,
    add_zero] at ex ey <;>
  first
    | (exfalso; linarith)
    | exact Or.inl ⟨by decide, by linarith, by linarith⟩
    | exact Or.inr (Or.inl ⟨by decide, by linarith, by linarith, by linarith⟩)
    | exact Or.inr (Or.inr ⟨by linarith, by linarith, by linarith,
        Or.inl ⟨by decide, by linarith⟩⟩)
    | exact Or.inr (Or.inr ⟨by linarith, by linarith, by linarith,
        Or.inr ⟨by decide, by linarith⟩⟩)

/-- The gluing law at dart `1`: case split on the two folds of each point and on `h'`. -/
theorem gluedImp_one : GluedImp 1 := by
  intro h' t s t' s' ht ht1 hs hs1 ht' ht1' hs' hs1' heq
  rw [bandXY, bandXY, Prod.mk.injEq] at heq
  obtain ⟨ex, ey⟩ := heq
  unfold Glued
  rcases fold_cases (s := s) ht with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a0, a2, a3⟩ <;>
  rcases fold_cases (s := s') ht' with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b0, b2, b3⟩ <;>
  rw [a2, a3, b2, b3] at ex ey <;>
  fin_cases h' <;>
  simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, mul_zero,
    add_zero] at ex ey <;>
  first
    | (exfalso; linarith)
    | exact Or.inl ⟨by decide, by linarith, by linarith⟩
    | exact Or.inr (Or.inl ⟨by decide, by linarith, by linarith, by linarith⟩)
    | exact Or.inr (Or.inr ⟨by linarith, by linarith, by linarith,
        Or.inl ⟨by decide, by linarith⟩⟩)
    | exact Or.inr (Or.inr ⟨by linarith, by linarith, by linarith,
        Or.inr ⟨by decide, by linarith⟩⟩)

/-- The gluing law at dart `2`: case split on the two folds of each point and on `h'`. -/
theorem gluedImp_two : GluedImp 2 := by
  intro h' t s t' s' ht ht1 hs hs1 ht' ht1' hs' hs1' heq
  rw [bandXY, bandXY, Prod.mk.injEq] at heq
  obtain ⟨ex, ey⟩ := heq
  unfold Glued
  rcases fold_cases (s := s) ht with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a0, a2, a3⟩ <;>
  rcases fold_cases (s := s') ht' with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b0, b2, b3⟩ <;>
  rw [a2, a3, b2, b3] at ex ey <;>
  fin_cases h' <;>
  simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, mul_zero,
    add_zero] at ex ey <;>
  first
    | (exfalso; linarith)
    | exact Or.inl ⟨by decide, by linarith, by linarith⟩
    | exact Or.inr (Or.inl ⟨by decide, by linarith, by linarith, by linarith⟩)
    | exact Or.inr (Or.inr ⟨by linarith, by linarith, by linarith,
        Or.inl ⟨by decide, by linarith⟩⟩)
    | exact Or.inr (Or.inr ⟨by linarith, by linarith, by linarith,
        Or.inr ⟨by decide, by linarith⟩⟩)

/-- The gluing law at dart `3`: case split on the two folds of each point and on `h'`. -/
theorem gluedImp_three : GluedImp 3 := by
  intro h' t s t' s' ht ht1 hs hs1 ht' ht1' hs' hs1' heq
  rw [bandXY, bandXY, Prod.mk.injEq] at heq
  obtain ⟨ex, ey⟩ := heq
  unfold Glued
  rcases fold_cases (s := s) ht with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a0, a2, a3⟩ <;>
  rcases fold_cases (s := s') ht' with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b0, b2, b3⟩ <;>
  rw [a2, a3, b2, b3] at ex ey <;>
  fin_cases h' <;>
  simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, mul_zero,
    add_zero] at ex ey <;>
  first
    | (exfalso; linarith)
    | exact Or.inl ⟨by decide, by linarith, by linarith⟩
    | exact Or.inr (Or.inl ⟨by decide, by linarith, by linarith, by linarith⟩)
    | exact Or.inr (Or.inr ⟨by linarith, by linarith, by linarith,
        Or.inl ⟨by decide, by linarith⟩⟩)
    | exact Or.inr (Or.inr ⟨by linarith, by linarith, by linarith,
        Or.inr ⟨by decide, by linarith⟩⟩)

/-- The gluing law at dart `4`: case split on the two folds of each point and on `h'`. -/
theorem gluedImp_four : GluedImp 4 := by
  intro h' t s t' s' ht ht1 hs hs1 ht' ht1' hs' hs1' heq
  rw [bandXY, bandXY, Prod.mk.injEq] at heq
  obtain ⟨ex, ey⟩ := heq
  unfold Glued
  rcases fold_cases (s := s) ht with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a0, a2, a3⟩ <;>
  rcases fold_cases (s := s') ht' with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b0, b2, b3⟩ <;>
  rw [a2, a3, b2, b3] at ex ey <;>
  fin_cases h' <;>
  simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, mul_zero,
    add_zero] at ex ey <;>
  first
    | (exfalso; linarith)
    | exact Or.inl ⟨by decide, by linarith, by linarith⟩
    | exact Or.inr (Or.inl ⟨by decide, by linarith, by linarith, by linarith⟩)
    | exact Or.inr (Or.inr ⟨by linarith, by linarith, by linarith,
        Or.inl ⟨by decide, by linarith⟩⟩)
    | exact Or.inr (Or.inr ⟨by linarith, by linarith, by linarith,
        Or.inr ⟨by decide, by linarith⟩⟩)

/-- The gluing law at dart `5`: case split on the two folds of each point and on `h'`. -/
theorem gluedImp_five : GluedImp 5 := by
  intro h' t s t' s' ht ht1 hs hs1 ht' ht1' hs' hs1' heq
  rw [bandXY, bandXY, Prod.mk.injEq] at heq
  obtain ⟨ex, ey⟩ := heq
  unfold Glued
  rcases fold_cases (s := s) ht with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a0, a2, a3⟩ <;>
  rcases fold_cases (s := s') ht' with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b0, b2, b3⟩ <;>
  rw [a2, a3, b2, b3] at ex ey <;>
  fin_cases h' <;>
  simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, mul_zero,
    add_zero] at ex ey <;>
  first
    | (exfalso; linarith)
    | exact Or.inl ⟨by decide, by linarith, by linarith⟩
    | exact Or.inr (Or.inl ⟨by decide, by linarith, by linarith, by linarith⟩)
    | exact Or.inr (Or.inr ⟨by linarith, by linarith, by linarith,
        Or.inl ⟨by decide, by linarith⟩⟩)
    | exact Or.inr (Or.inr ⟨by linarith, by linarith, by linarith,
        Or.inr ⟨by decide, by linarith⟩⟩)

/-- The gluing law for every dart of the planar theta net. -/
theorem gluedImp (h : Fin 6) : GluedImp h := by
  fin_cases h
  exacts [gluedImp_zero, gluedImp_one, gluedImp_two, gluedImp_three, gluedImp_four,
    gluedImp_five]

/-- The midpoint gluing: the far ends of the two half-bands of an edge agree, reversed. -/
theorem bandXY_edge (h : Fin 6) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    bandXY h 1 s = bandXY (ei h) 1 (1 - s) := by
  have a1 : foldA 1 s = 0 := max_eq_left (by linarith)
  have a2 : foldB 1 s = 0 := max_eq_left (by linarith)
  have a3 : foldA 1 (1 - s) = 0 := max_eq_left (by linarith)
  have a4 : foldB 1 (1 - s) = 0 := max_eq_left (by linarith)
  fin_cases h <;>
  simp only [bandXY, ei, a1, a2, a3, a4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val, Prod.mk.injEq] <;> constructor <;> ring

/-- The vertex gluing: the lower half of the vertex end of `h` is the upper half of that of the
next dart. -/
theorem bandXY_vertex (h : Fin 6) {s : ℝ} (hs1 : s ≤ 1 / 2) :
    bandXY h 0 s = bandXY (ro h) 0 (1 - s) := by
  have a1 : foldA 0 s = 1 - 2 * s := by
    rw [foldA, max_eq_right (by linarith)]; ring
  have a2 : foldB 0 s = 0 := max_eq_left (by linarith)
  have a3 : foldA 0 (1 - s) = 0 := max_eq_left (by linarith)
  have a4 : foldB 0 (1 - s) = 1 - 2 * s := by
    rw [foldB, max_eq_right (by linarith)]; ring
  fin_cases h <;>
  simp only [bandXY, ro, a1, a2, a3, a4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val, Prod.mk.injEq] <;> constructor <;> ring

/-- Each half-band is continuous. -/
theorem continuous_bandXY (h : Fin 6) :
    Continuous fun x : unitInterval × unitInterval => bandXY h x.1 x.2 := by
  unfold bandXY foldA foldB; fun_prop

/-- The variable `t` of `ℚ(t)`. -/
def tVar : RatFunc ℚ := algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X

/-- The variable of `ℚ(t)` is nonzero. -/
theorem tVar_ne_zero : tVar ≠ 0 := fun h =>
  Polynomial.X_ne_zero (RatFunc.algebraMap_injective ℚ (h.trans (map_zero _).symm))

/-- A polynomial matrix that is the identity at `t = 0` has nonzero determinant. -/
theorem det_ne_zero_of_map_eval_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (Polynomial ℚ)) (h : M.map (Polynomial.evalRingHom 0) = 1) : M.det ≠ 0 := by
  intro h0
  have := congrArg (Polynomial.evalRingHom 0) h0
  rw [RingHom.map_det, RingHom.mapMatrix_apply, h, Matrix.det_one, map_zero] at this
  exact one_ne_zero this

end PrepWitness

open PrepWitness in
/-- The planar theta net with labels `(2, 2, 2)`: the theta graph `thetaNet` with its ribbon
surface (a pair of pants) embedded in the plane by six pentagonal half-bands. Vertices at `(0, 0)`
and `(0, 6)`; the edges meet their midpoints along `y = 3`.
Catalogue: qt-def-spin-network-2. -/
def planarNet_prepWitness : PlanarSpinNetwork (Fin 6) where
  toSpinRibbonGraph := thetaNet
  band h := ⟨fun x => bandXY h x.1 x.2, continuous_bandXY h⟩
  band_eq_iff := by
    rintro ⟨h, x⟩ ⟨h', y⟩
    have ei_eq : ∀ k, thetaNet.edgeInv k = ei k := fun _ => rfl
    have ro_eq : ∀ k, thetaNet.rotation k = ro k := fun _ => rfl
    simp only [RibbonGlued, Prod.mk.injEq, ContinuousMap.coe_mk, ei_eq, ro_eq]
    have hsym : ∀ a b : unitInterval, b = unitInterval.symm a ↔ (b : ℝ) = 1 - a := fun a b => by
      rw [Subtype.ext_iff, unitInterval.coe_symm_eq]
    have hxy : x = y ↔ (x.1 : ℝ) = y.1 ∧ (x.2 : ℝ) = y.2 := by
      rw [Prod.ext_iff, Subtype.ext_iff, Subtype.ext_iff]
    rw [hsym, hxy]
    obtain ⟨⟨t, ht, ht1⟩, ⟨s, hs, hs1⟩⟩ := x
    obtain ⟨⟨t', ht', ht1'⟩, ⟨s', hs', hs1'⟩⟩ := y
    simp only
    constructor
    · intro heq
      exact gluedImp h h' t s t' s' ht ht1 hs hs1 ht' ht1' hs' hs1' heq
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, (⟨rfl, h5⟩ | ⟨rfl, h5⟩)⟩)
      · rfl
      · exact bandXY_edge h hs hs1
      · exact bandXY_vertex h h5
      · have := bandXY_vertex h' h5
        rw [sub_sub_cancel] at this
        exact this.symm

namespace PrepWitness

section JonesWenzl

open Classical Matrix

/-- The crossingless matchings of `2n` points form a finite type: a matching is its pairing. -/
@[reducible] def fintypeMatching (n : ℕ) : Fintype (CrossinglessMatching n) :=
  haveI : Finite (CrossinglessMatching n) :=
    Finite.of_injective CrossinglessMatching.pair fun _ _ h => CrossinglessMatching.ext h
  Fintype.ofFinite _

attribute [local instance] fintypeMatching

variable {n : ℕ}

/-- The points of the circle `x` obtained by gluing `a` to `b`. -/
def circleFiber (a b : CrossinglessMatching n) (x : Quotient (a.circles b)) :
    Finset (Fin (2 * n)) :=
  Finset.univ.filter fun i => Quotient.mk _ i = x

/-- The `2n` points are partitioned into the circles. -/
theorem sum_card_circleFiber (a b : CrossinglessMatching n) :
    ∑ x, (circleFiber a b x).card = 2 * n := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin (2 * n))))
    (f := fun i => Quotient.mk (a.circles b) i) (t := Finset.univ) fun _ _ => Finset.mem_univ _
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

/-- `a.pair i` lies on the circle through `i`. -/
theorem mk_pair_left (a b : CrossinglessMatching n) (i : Fin (2 * n)) :
    Quotient.mk (a.circles b) (a.pair i) = Quotient.mk _ i :=
  (Quotient.sound (show Relation.EqvGen (fun i j => a.pair i = j ∨ b.pair i = j) i (a.pair i)
    from .rel _ _ (Or.inl rfl))).symm

/-- `b.pair i` lies on the circle through `i`. -/
theorem mk_pair_right (a b : CrossinglessMatching n) (i : Fin (2 * n)) :
    Quotient.mk (a.circles b) (b.pair i) = Quotient.mk _ i :=
  (Quotient.sound (show Relation.EqvGen (fun i j => a.pair i = j ∨ b.pair i = j) i (b.pair i)
    from .rel _ _ (Or.inr rfl))).symm

/-- Each circle passes through at least two points: `i` and `a.pair i`. -/
theorem two_le_card_circleFiber (a b : CrossinglessMatching n) (i : Fin (2 * n)) :
    2 ≤ (circleFiber a b (Quotient.mk _ i)).card := by
  have hsub : ({i, a.pair i} : Finset (Fin (2 * n))) ⊆ circleFiber a b (Quotient.mk _ i) := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simp [circleFiber]
    · rw [Finset.mem_singleton.mp hj]
      simp only [circleFiber, Finset.mem_filter, Finset.mem_univ, true_and]
      exact mk_pair_left a b i
  have := Finset.card_le_card hsub
  rwa [Finset.card_pair (a.pair_ne i).symm] at this

/-- The number of circles is the number of classes. -/
theorem numCircles_eq_card (a b : CrossinglessMatching n) :
    a.numCircles b = Fintype.card (Quotient (a.circles b)) := by
  rw [CrossinglessMatching.numCircles, Nat.card_eq_fintype_card]

/-- Twice the number of circles is at most `2n`. -/
theorem two_mul_numCircles_le (a b : CrossinglessMatching n) :
    ∑ _x : Quotient (a.circles b), 2 ≤ ∑ x, (circleFiber a b x).card :=
  Finset.sum_le_sum fun x _ => by
    induction x using Quotient.inductionOn with
    | h i => exact two_le_card_circleFiber a b i

/-- Gluing two matchings of `2n` points closes at most `n` circles. -/
theorem numCircles_le (a b : CrossinglessMatching n) : a.numCircles b ≤ n := by
  have h := two_mul_numCircles_le a b
  rw [sum_card_circleFiber, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← numCircles_eq_card] at h
  omega

/-- Gluing closes `n` circles only when the two matchings agree. -/
theorem eq_of_numCircles_eq (a b : CrossinglessMatching n) (h : a.numCircles b = n) : a = b := by
  have hs : ∑ _x : Quotient (a.circles b), 2 = ∑ x, (circleFiber a b x).card := by
    rw [sum_card_circleFiber, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← numCircles_eq_card, h, mul_comm]
  have hall := (Finset.sum_eq_sum_iff_of_le fun x _ => by
    induction x using Quotient.inductionOn with
    | h i => exact two_le_card_circleFiber a b i).mp hs
  apply CrossinglessMatching.ext
  funext i
  by_contra hne
  have h2 := hall (Quotient.mk _ i) (Finset.mem_univ _)
  have hsub : ({i, a.pair i, b.pair i} : Finset (Fin (2 * n))) ⊆
      circleFiber a b (Quotient.mk _ i) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    simp only [circleFiber, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hj with rfl | rfl | rfl
    · rfl
    · exact mk_pair_left a b i
    · exact mk_pair_right a b i
  have h3 : ({i, a.pair i, b.pair i} : Finset (Fin (2 * n))).card = 3 :=
    Finset.card_eq_three.mpr ⟨_, _, _, (a.pair_ne i).symm, (b.pair_ne i).symm, hne, rfl⟩
  have := Finset.card_le_card hsub
  omega

/-- Gluing a matching to itself: the circle through `i` is `{i, a.pair i}`. -/
theorem eqvGen_self (a : CrossinglessMatching n) {i j : Fin (2 * n)}
    (h : Relation.EqvGen (fun i j => a.pair i = j ∨ a.pair i = j) i j) :
    j = i ∨ j = a.pair i := by
  induction h with
  | rel x y hxy => exact Or.inr (hxy.elim Eq.symm Eq.symm)
  | refl => exact Or.inl rfl
  | symm x y _ ih =>
    rcases ih with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (a.involutive x).symm
  | trans x y z _ _ ih₁ ih₂ =>
    rcases ih₁ with rfl | rfl
    · exact ih₂
    · rcases ih₂ with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (a.involutive x)

/-- Gluing a matching of `2n` points to itself closes `n` circles. -/
theorem numCircles_self (a : CrossinglessMatching n) : a.numCircles a = n := by
  have hle : ∀ x, (circleFiber a a x).card ≤ 2 := fun x => by
    induction x using Quotient.inductionOn with
    | h i =>
      have hsub : circleFiber a a (Quotient.mk _ i) ⊆ {i, a.pair i} := by
        intro j hj
        simp only [circleFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rcases eqvGen_self a (Quotient.exact hj).symm with rfl | rfl <;> simp
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hs := two_mul_numCircles_le a a
  have hs' : ∑ x, (circleFiber a a x).card ≤ ∑ _x : Quotient (a.circles a), 2 :=
    Finset.sum_le_sum fun x _ => hle x
  rw [sum_card_circleFiber, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← numCircles_eq_card] at hs hs'
  omega

/-- The rescaled trace form of `TL_n` over `ℚ[t]`: entry `t^{n - numCircles D E}` at row `E`,
column `D`. -/
def gramPoly (n : ℕ) :
    Matrix (CrossinglessMatching n) (CrossinglessMatching n) (Polynomial ℚ) :=
  fun E D => Polynomial.X ^ (n - D.numCircles E)

/-- At `t = 0` the rescaled trace form is the identity matrix. -/
theorem gramPoly_map_eval_zero (n : ℕ) :
    (gramPoly n).map (Polynomial.evalRingHom 0) = 1 := by
  ext E D
  simp only [Matrix.map_apply, gramPoly, Polynomial.coe_evalRingHom, Polynomial.eval_pow,
    Polynomial.eval_X, Matrix.one_apply]
  by_cases h : E = D
  · subst h; rw [if_pos rfl, numCircles_self, Nat.sub_self, pow_zero]
  · rw [if_neg h]
    have h1 := numCircles_le D E
    have h2 := mt (eq_of_numCircles_eq D E) (Ne.symm h)
    exact zero_pow (by omega)

/-- The rescaled trace form over `ℚ(t)`. -/
def gram (n : ℕ) : Matrix (CrossinglessMatching n) (CrossinglessMatching n) (RatFunc ℚ) :=
  (gramPoly n).map (algebraMap (Polynomial ℚ) (RatFunc ℚ))

/-- The rescaled trace form over `ℚ(t)` is nondegenerate. -/
theorem det_gram_ne_zero (n : ℕ) : (gram n).det ≠ 0 := by
  rw [gram, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  intro h
  exact det_ne_zero_of_map_eval_zero _ (gramPoly_map_eval_zero n)
    (RatFunc.algebraMap_injective ℚ (h.trans (map_zero _).symm))

/-- `δ^{numCircles D E} = t^{-n} · t^{n - numCircles D E}` at `δ = t⁻¹`. -/
theorem inv_pow_numCircles (D E : CrossinglessMatching n) :
    tVar⁻¹ ^ D.numCircles E = (tVar ^ n)⁻¹ * gram n E D := by
  have hk := numCircles_le D E
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
  have ht := tVar_ne_zero
  simp only [gram, gramPoly, Matrix.map_apply, map_pow]
  rw [show n - D.numCircles E = m by omega, show tVar ^ n = tVar ^ D.numCircles E * tVar ^ m by
    rw [← pow_add, ← hm]]
  change _ = _ * tVar ^ m
  rw [inv_pow]
  field_simp

/-- The Cramer vector of the identity diagram: `gram n *ᵥ v = det (gram n) • e_{id}`. -/
def cramerId (n : ℕ) : CrossinglessMatching n → RatFunc ℚ :=
  cramer (gram n) (Pi.single (CrossinglessMatching.identity n) 1)

/-- The identity entry of the Cramer vector is nonzero: it is the determinant of a polynomial
matrix that is the identity at `t = 0`. -/
theorem cramerId_identity_ne_zero (n : ℕ) :
    cramerId n (CrossinglessMatching.identity n) ≠ 0 := by
  set i := CrossinglessMatching.identity n
  have hmap : (gram n).updateCol i (Pi.single i 1) =
      ((gramPoly n).updateCol i (Pi.single i 1)).map (algebraMap (Polynomial ℚ) (RatFunc ℚ)) := by
    ext E D
    simp only [gram, Matrix.map_apply, Matrix.updateCol_apply, Pi.single_apply]
    split_ifs <;> simp
  have hev : ((gramPoly n).updateCol i (Pi.single i 1)).map (Polynomial.evalRingHom 0) = 1 := by
    ext E D
    have := congrFun (congrFun (gramPoly_map_eval_zero n) E) D
    simp only [Matrix.map_apply, Matrix.updateCol_apply, Pi.single_apply, Matrix.one_apply] at *
    split_ifs at * <;> simp_all
  rw [cramerId, cramer_apply, hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  intro h
  exact det_ne_zero_of_map_eval_zero _ hev
    (RatFunc.algebraMap_injective ℚ (h.trans (map_zero _).symm))

end JonesWenzl

end PrepWitness

section JonesWenzl

open Classical Matrix PrepWitness

attribute [local instance] fintypeMatching

/-- The Jones–Wenzl projectors `f_n` over `ℚ(t)` at the generic loop value `δ = t⁻¹`: the
coefficient of `D` in `f_n` is the Cramer vector of the trace form for the identity column,
normalised to `1` on the identity diagram. Every `TL_n` trace form is nondegenerate since
`tⁿ δ^{numCircles}` is the identity at `t = 0`.
See more: Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §12.6, Remark
(J. Roberts), p. 540.
Catalogue: qt-con-evaluation-of-a-q-spin-net. -/
def jonesWenzl_prepWitness : JonesWenzlSystem (RatFunc ℚ) tVar⁻¹ where
  coeff n D := (cramerId n (CrossinglessMatching.identity n))⁻¹ * cramerId n D
  coeff_identity n := inv_mul_cancel₀ (cramerId_identity_ne_zero n)
  trace_eq_zero n E hE := by
    rw [finsum_eq_sum_of_fintype]
    have hmv := congrFun (mulVec_cramer (gram n)
      (Pi.single (CrossinglessMatching.identity n) 1)) E
    simp only [mulVec, dotProduct, Pi.smul_apply, Pi.single_apply, if_neg hE, smul_zero]
      at hmv
    calc ∑ D, (cramerId n (CrossinglessMatching.identity n))⁻¹ * cramerId n D *
          tVar⁻¹ ^ D.numCircles E
        = (tVar ^ n)⁻¹ * (cramerId n (CrossinglessMatching.identity n))⁻¹ *
          ∑ D, gram n E D * cramer (gram n) (Pi.single (CrossinglessMatching.identity n) 1) D := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun D _ => ?_
          rw [inv_pow_numCircles, cramerId]
          ring
      _ = 0 := by rw [hmv, mul_zero]
  trace_nondegenerate n c hc := by
    refine eq_zero_of_mulVec_eq_zero (det_gram_ne_zero n) (funext fun E => ?_)
    have h := hc E
    rw [finsum_eq_sum_of_fintype] at h
    have ht := pow_ne_zero n tVar_ne_zero
    simp only [mulVec, dotProduct, Pi.zero_apply]
    calc ∑ D, gram n E D * c D = tVar ^ n * ∑ D, c D * tVar⁻¹ ^ D.numCircles E := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun D _ => ?_
          rw [inv_pow_numCircles]
          field_simp
      _ = 0 := by rw [h, mul_zero]

end JonesWenzl

open SpinRibbonGraph in
/-- The box points of dart `1` of `θ(2, 2, 2)` (label `2`): point `1` is strand `1` on the vertex
side, point `3` is strand `0` on the midpoint side; neither is the default triple `(0, false, 0)`,
and both branches of the definition are pinned.
Catalogue: qt-con-evaluation-of-a-q-spin-net. -/
theorem boxPoint_thetaNet_one :
    boxPoint thetaNet 1 1 = (1, false, 1) ∧ boxPoint thetaNet 1 3 = (1, true, 0) := by
  decide

open SpinRibbonGraph in
/-- The steps of `θ(2, 2, 2)` with the identity state from dart `0`: a vertex step to strand `1`
of dart `1`, a box step across the identity diagram, a midpoint step to strand `1` of dart `3`,
and no step from the midpoint side to strand `0` of dart `3`; so the relation is neither always
false nor always true.
Catalogue: qt-con-evaluation-of-a-q-spin-net. -/
theorem strandStep_thetaNet_identityState :
    strandStep thetaNet (identityState thetaNet) (0, false, 0) (1, false, 1) ∧
      strandStep thetaNet (identityState thetaNet) (0, false, 0) (0, true, 0) ∧
      strandStep thetaNet (identityState thetaNet) (0, true, 0) (3, true, 1) ∧
      ¬ strandStep thetaNet (identityState thetaNet) (0, true, 0) (3, true, 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold SpinRibbonGraph.strandStep <;> decide

end QuantumGroup.SpinNetworkSanity

