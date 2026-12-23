import Canon.Lemmas.Links.ToricCode.SpacetimeHomology
import Canon.Published.ToricCode.ErrorHistory.Sanity
import Canon.Published.ToricCode.MinimumWeightDecoder
import Canon.ToricCode.NoisyMemory.Sanity

/-!
# Tests for minimum-weight decoding of the toric code

Minimum-weight decoders exist and are decoders of the toric code memory: they remove all defects.
Recovery from a history fails exactly when the sum of the true and the hypothetical history is not
the boundary of a surface in space-time, and exactly when a logical error remains. Small examples
show the effect of the weights and of repeated errors: on the torus of size `3` it depends on the
weights whether a minimum-weight decoder finds the errors of two neighbouring qubits.
-/

namespace Published.ToricCode.MinimumWeightDecoderSanity

open CombinatorialMapB _root_.ToricCode

section Small

/-- Value: two errors of the same qubit at different times cancel in the projection, one error does
not. -/
theorem timeProjection_repeated :
    timeProjection (Q := ⟨Unit, Unit, id, id⟩) (T := 2) (fun _ => 1) = 0 ∧
      timeProjection (Q := ⟨Unit, Unit, id, id⟩) (T := 1) (fun _ => 1) = 1 := by
  decide

/-- Value: on a lattice with one site and one loop, a defect that is recorded once and has gone in
the final round is a wrong measurement. The qubit on the loop is corrected exactly if its error has
a negative weight, that is if it is more probable than not. -/
theorem isMinimumWeightCorrection_loop {a : ℝ} (ha : a ≠ 0) (b : ℝ) (x : Unit → ZMod 2) :
    IsMinimumWeightCorrection (Q := ⟨Unit, Unit, id, id⟩) (T := 1) a b
      (fun _ _ => 1, fun _ => 0) x ↔ x = fun _ => if 0 < a then 0 else 1 := by
  have h : ∀ c, linkBoundary (spacetimeLattice ⟨Unit, Unit, id, id⟩ 1) c =
      detectionEvents (fun _ _ => 1, fun _ => 0) ↔ c (.inr (), 0) = 1 := by decide +kernel
  have hw : ∀ c : (Unit ⊕ Unit) × Fin 1 → ZMod 2,
      ∑ l with c l = 1, Sum.elim (fun _ => a) (fun _ => b) l.1 =
        (if c (.inl (), 0) = 1 then a else 0) + if c (.inr (), 0) = 1 then b else 0 := by
    intro c
    simp [Finset.sum_filter, Fintype.sum_prod_type]
  have hp : ∀ c : (Unit ⊕ Unit) × Fin 1 → ZMod 2,
      timeProjection (Q := ⟨Unit, Unit, id, id⟩) (T := 1) c = fun _ => c (.inl (), 0) := by
    intro c
    funext e
    simp [timeProjection]
  have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  set y : ZMod 2 := if 0 < a then 0 else 1 with hy
  have hy' : (if y = 1 then a else 0) = min a 0 ∧
      ∀ z : ZMod 2, (if z = 1 then a else 0) ≤ min a 0 → z = y := by
    rcases lt_or_gt_of_ne ha with h | h
    · rw [min_eq_left h.le]
      simp only [hy, h.not_gt, if_false, if_true]
      refine ⟨trivial, fun z hz => (h2 z).resolve_left ?_⟩
      rintro rfl
      simp [h.not_ge] at hz
    · rw [min_eq_right h.le]
      simp only [hy, h, if_true]
      refine ⟨by simp, fun z hz => (h2 z).resolve_right ?_⟩
      rintro rfl
      simp [h.not_ge] at hz
  constructor
  · rintro ⟨c, ⟨h1, h3⟩, rfl⟩
    have h4 := h3 (fun l => Sum.elim (fun _ => y) (fun _ => 1) l.1) ((h _).2 rfl)
    have h5 := (hw c).symm.trans_le (h4.trans_eq (hw _))
    rw [(h c).1 h1] at h5
    have h6 : (if c (.inl (), 0) = 1 then a else 0) ≤ min a 0 := by
      rw [← hy'.1]
      exact le_of_add_le_add_right h5
    rw [hp, hy'.2 _ h6]
  · rintro rfl
    refine ⟨fun l => Sum.elim (fun _ => y) (fun _ => 1) l.1, ⟨(h _).2 rfl, fun c' hc' => ?_⟩, hp _⟩
    refine (hw _).trans_le (le_of_le_of_eq ?_ (hw c').symm)
    rw [(h c').1 hc']
    refine add_le_add_left (a := if (1 : ZMod 2) = 1 then b else 0) (hy'.1.trans_le ?_)
    split_ifs
    · exact min_le_left a 0
    · exact min_le_right a 0

end Small

section Row

/-- The number of members of a chain. -/
def size {α : Type*} [Fintype α] (c : α → ZMod 2) : ℕ := (Finset.univ.filter fun x => c x = 1).card

/-- A chain without members is zero. -/
theorem eq_zero_of_size {α : Type*} [Fintype α] {c : α → ZMod 2} (h : size c = 0) : c = 0 := by
  have h2 : ∀ z : ZMod 2, z ≠ 1 → z = 0 := by decide
  refine funext fun x => h2 _ fun hx => ?_
  exact Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 h) (Finset.mem_univ x) hx

/-- A chain with one member is concentrated there. -/
theorem eq_single_of_size {α : Type*} [Fintype α] [DecidableEq α] {c : α → ZMod 2}
    (h : size c = 1) : ∃ e, c = Pi.single e 1 := by
  have h2 : ∀ z : ZMod 2, z ≠ 1 → z = 0 := by decide
  obtain ⟨e, he⟩ := Finset.card_eq_one.1 h
  have hx : ∀ x, c x = 1 ↔ x = e := fun x => by
    simpa using Finset.ext_iff.1 he x
  refine ⟨e, funext fun x => ?_⟩
  by_cases h3 : x = e
  · rw [(hx x).2 h3, h3, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h3, h2 _ (mt (hx x).1 h3)]

/-- The histories on the torus of size `3` that have the same boundary as errors on the first two
links of a row, one after the other. -/
theorem row_cases {h : Fin 2 → ZMod 3 × ZMod 3 × Fin 2 → ZMod 2}
    {f : Fin 2 → ZMod 3 × ZMod 3 → ZMod 2}
    (hc : linkBoundary (spacetimeLattice (torusLattice 3) 2) (errorHistory h f) =
      linkBoundary (spacetimeLattice (torusLattice 3) 2)
        (errorHistory ![Pi.single (0, 0, 0) 1, Pi.single (1, 0, 0) 1] 0)) :
    (h 0 + h 1 = Pi.single (0, 0, 0) 1 + Pi.single (1, 0, 0) 1 ∧ size (h 0) + size (h 1) = 2) ∨
      (h 0 + h 1 = Pi.single (2, 0, 0) 1 ∧ size (h 0) + size (h 1) = 1 ∧
        2 ≤ size (f 0) + size (f 1)) ∨
      (2 ≤ size (h 0) + size (h 1) ∧ 1 ≤ size (f 0) + size (f 1)) ∨
      3 ≤ size (h 0) + size (h 1) := by
  have key := fun x t => congrFun hc (x, t)
  simp only [linkBoundary_errorHistory_apply (Q := torusLattice 3)] at key
  have h1 : f 1 = 0 := funext fun x => by
    have := key x (1 : Fin 2).succ
    rw [Fin.cons_succ, Fin.cons_succ, Fin.succ_one_eq_two] at this
    simpa [Fin.snoc] using this
  have h0 : linkBoundary (torusLattice 3) (h 0) + f 0 =
      linkBoundary (torusLattice 3) (Pi.single (0, 0, 0) 1) := funext fun x => by
    have := key x (0 : Fin 2).castSucc
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at this
    simpa using this
  have h2 : linkBoundary (torusLattice 3) (h 1) + f 0 =
      linkBoundary (torusLattice 3) (Pi.single (1, 0, 0) 1) := funext fun x => by
    have := key x (1 : Fin 2).castSucc
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at this
    simpa [h1] using this
  have hf : size (f 1) = 0 := by simp [size, h1]
  have h3 : ∀ e : ZMod 3 × ZMod 3 × Fin 2,
      (linkBoundary (torusLattice 3) (Pi.single e 1) +
        linkBoundary (torusLattice 3) (Pi.single (0, 0, 0) 1) =
          linkBoundary (torusLattice 3) (Pi.single (1, 0, 0) 1) → e = (2, 0, 0)) ∧
      (linkBoundary (torusLattice 3) (Pi.single e 1) +
        linkBoundary (torusLattice 3) (Pi.single (1, 0, 0) 1) =
          linkBoundary (torusLattice 3) (Pi.single (0, 0, 0) 1) → e = (2, 0, 0)) := by
    decide +kernel
  have h4 : ∀ e : ZMod 3 × ZMod 3 × Fin 2,
      (linkBoundary (torusLattice 3) (Pi.single e 1) =
        linkBoundary (torusLattice 3) (Pi.single (0, 0, 0) 1) → e = (0, 0, 0)) ∧
      (linkBoundary (torusLattice 3) (Pi.single e 1) =
        linkBoundary (torusLattice 3) (Pi.single (1, 0, 0) 1) → e = (1, 0, 0)) := by
    decide +kernel
  have h5 : size (linkBoundary (torusLattice 3) (Pi.single (0, 0, 0) 1)) = 2 ∧
      size (linkBoundary (torusLattice 3) (Pi.single (1, 0, 0) 1)) = 2 := by
    decide +kernel
  have h6 : linkBoundary (torusLattice 3) (Pi.single (0, 0, 0) 1) ≠
      linkBoundary (torusLattice 3) (Pi.single (1, 0, 0) 1) := by
    decide +kernel
  have h7 : linkBoundary (torusLattice 3) (Pi.single (0, 0, 0) 1) ≠ 0 ∧
      linkBoundary (torusLattice 3) (Pi.single (1, 0, 0) 1) ≠ 0 := by
    decide +kernel
  rcases (by omega : (size (h 0) = 0 ∧ size (h 1) = 0) ∨ (size (h 0) = 0 ∧ size (h 1) = 1) ∨
    (size (h 0) = 1 ∧ size (h 1) = 0) ∨ size (h 0) + size (h 1) = 2 ∨
      3 ≤ size (h 0) + size (h 1)) with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | a | a
  · rw [eq_zero_of_size a, map_zero, zero_add] at h0
    rw [eq_zero_of_size b, map_zero, zero_add] at h2
    exact absurd (h0.symm.trans h2) h6
  · obtain ⟨e, he⟩ := eq_single_of_size b
    rw [eq_zero_of_size a, map_zero, zero_add] at h0
    rw [he, h0] at h2
    refine .inr (.inl ⟨?_, by omega, ?_⟩)
    · rw [he, (h3 e).1 h2, eq_zero_of_size a, zero_add]
    · rw [h0, h5.1]
      omega
  · obtain ⟨e, he⟩ := eq_single_of_size a
    rw [eq_zero_of_size b, map_zero, zero_add] at h2
    rw [he, h2] at h0
    refine .inr (.inl ⟨?_, by omega, ?_⟩)
    · rw [he, (h3 e).2 h0, eq_zero_of_size b, add_zero]
    · rw [h2, h5.2]
      omega
  · by_cases h8 : size (f 0) = 0
    · rw [eq_zero_of_size h8, add_zero] at h0 h2
      have h9 : size (h 0) ≠ 0 := fun h9 => h7.1 (by rw [← h0, eq_zero_of_size h9, map_zero])
      have h10 : size (h 1) ≠ 0 := fun h10 => h7.2 (by rw [← h2, eq_zero_of_size h10, map_zero])
      obtain ⟨e, he⟩ := eq_single_of_size (by omega : size (h 0) = 1)
      obtain ⟨e', he'⟩ := eq_single_of_size (by omega : size (h 1) = 1)
      rw [he] at h0
      rw [he'] at h2
      exact .inl ⟨by rw [he, he', (h4 e).1 h0, (h4 e').2 h2], a⟩
    · exact .inr (.inr (.inl ⟨a.ge, by omega⟩))
  · exact .inr (.inr (.inr a))

/-- The weight of a history of two rounds. -/
theorem weight_eq (a b : ℝ) (h : Fin 2 → ZMod 3 × ZMod 3 × Fin 2 → ZMod 2)
    (f : Fin 2 → ZMod 3 × ZMod 3 → ZMod 2) :
    ∑ l with errorHistory (Q := torusLattice 3) h f l = 1,
      Sum.elim (fun _ => a) (fun _ => b) l.1 =
        a * (size (h 0) + size (h 1) : ℕ) + b * (size (f 0) + size (f 1) : ℕ) := by
  have hs : ∀ {α : Type} [Fintype α] (g : α → ZMod 2) (r : ℝ),
      ∑ x, (if g x = 1 then r else 0) = r * size g := fun g r => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, size]
  rw [Finset.sum_filter, Fintype.sum_prod_type_right, Fin.sum_univ_two, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (hs (h 0) a) (hs (f 0) b))
    (congrArg₂ (· + ·) (hs (h 1) a) (hs (f 1) b))).trans ?_
  push_cast
  ring

/-- Value: on the torus of size `3` the first two links of a row suffer errors, one after the other,
and all measurements are right. A minimum-weight decoder finds these errors if two wrong
measurements cost more than one error of a qubit. If they cost less, it corrects the third link of
the row, so that a loop around the torus remains. -/
theorem isMinimumWeightDecoder_row {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {D : SyndromeRecord 3 2 → PauliError 3} (hD : IsMinimumWeightDecoder 3 a b D) :
    (a < 2 * b → (D (syndromeHistory 3
      (![(0, Pi.single (0, 0, 0) 1), (0, Pi.single (1, 0, 0) 1)], 0))).2 =
        Pi.single (0, 0, 0) 1 + Pi.single (1, 0, 0) 1) ∧
    (2 * b < a → (D (syndromeHistory 3
      (![(0, Pi.single (0, 0, 0) 1), (0, Pi.single (1, 0, 0) 1)], 0))).2 =
        Pi.single (2, 0, 0) 1) := by
  obtain ⟨c, ⟨h1, h2⟩, h3⟩ := (hD _ ⟨(![(0, Pi.single (0, 0, 0) 1),
    (0, Pi.single (1, 0, 0) 1)], 0), rfl⟩).1
  have h0 : (fun t => ((![(0, Pi.single (0, 0, 0) 1), (0, Pi.single (1, 0, 0) 1)] :
      Fin 2 → PauliError 3) t).2) = ![Pi.single (0, 0, 0) 1, Pi.single (1, 0, 0) 1] := by
    funext t
    fin_cases t <;> rfl
  rw [← ErrorHistorySanity.linkBoundary_siteHistory, h0] at h1 h2
  have hc : c = errorHistory (fun t e => c (.inl e, t)) fun t x => c (.inr x, t) := by
    funext ⟨l, t⟩
    cases l <;> rfl
  have hp : timeProjection c = (fun e => c (.inl e, 0)) + fun e => c (.inl e, 1) :=
    funext fun e => Fin.sum_univ_two _
  have h4 := h2 _ rfl
  have h5 := h2 (errorHistory ![0, Pi.single (2, 0, 0) 1]
    ![linkBoundary (torusLattice 3) (Pi.single (0, 0, 0) 1), 0]) (by decide +kernel)
  rw [← h3, hp]
  rw [hc] at h1 h4 h5
  have h6 := (weight_eq a b _ _).symm.trans_le (h4.trans_eq ((weight_eq a b _ _).trans
    (congrArg₂ (fun m n : ℕ => a * (m : ℝ) + b * (n : ℝ)) (by decide : _ = 2) (by decide : _ = 0))))
  have h7 := (weight_eq a b _ _).symm.trans_le (h5.trans_eq ((weight_eq a b _ _).trans
    (congrArg₂ (fun m n : ℕ => a * (m : ℝ) + b * (n : ℝ)) (by decide : _ = 1)
      (by decide +kernel : _ = 2))))
  have hn : ∀ {r : ℝ} {m n : ℕ}, 0 < r → m ≤ n → r * m ≤ r * n := fun hr h =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.2 h) hr.le
  have hb0 := fun n : ℕ => mul_nonneg hb.le n.cast_nonneg
  push_cast at h6 h7
  rcases row_cases h1 with ⟨h9, h10⟩ | ⟨h9, h10, h11⟩ | ⟨h10, h11⟩ | h10
  · refine ⟨fun _ => h9, fun h => ?_⟩
    have h12 := hn ha h10.ge
    have h13 := hb0 (size (fun x => c (.inr x, 0)) + size fun x => c (.inr x, 1))
    push_cast at h12 h13
    linarith
  · refine ⟨fun h => ?_, fun _ => h9⟩
    have h12 := hn ha h10.ge
    have h13 := hn hb h11
    push_cast at h12 h13
    linarith
  · have h12 := hn ha h10
    have h13 := hn hb h11
    push_cast at h12 h13
    linarith
  · have h12 := hn ha h10
    have h13 := hb0 (size (fun x => c (.inr x, 0)) + size fun x => c (.inr x, 1))
    push_cast at h12 h13
    linarith

end Row

section Torus

variable (L : ℕ) [NeZero L] {T : ℕ}

/-- Without noisy rounds the only correction for the trivial record is trivial. -/
theorem isMinimumWeightCorrection_zero {Q : SourceTargetQuiver} [Fintype Q.I₀] [Fintype Q.I₁]
    [DecidableEq Q.I₀] (a b : ℝ) (x : Q.I₁ → ZMod 2) :
    IsMinimumWeightCorrection (T := 0) a b (fun _ _ => 0, fun _ => 0) x ↔ x = 0 := by
  constructor
  · rintro ⟨c, -, rfl⟩
    exact funext fun e => Finset.sum_of_isEmpty _
  · rintro rfl
    refine ⟨0, ⟨?_, fun c' _ => ?_⟩, funext fun e => Finset.sum_of_isEmpty _⟩
    · rw [map_zero]
      funext ⟨x, t⟩
      obtain rfl : t = 0 := Fin.fin_one_eq_zero t
      simp [detectionEvents, Fin.snoc]
    · rw [Subsingleton.elim c' 0]

/-- Value: without noisy rounds the only record is trivial, and nothing is corrected. -/
theorem isMinimumWeightDecoder_zero (a b : ℝ) (D : SyndromeRecord L 0 → PauliError L) :
    IsMinimumWeightDecoder L a b D ↔ D 0 = 0 := by
  have h : Set.range (syndromeHistory L (T := 0)) = {0} := by
    refine Set.range_eq_singleton fun ω => Prod.ext (Subsingleton.elim _ _) (funext fun x => ?_)
    cases x <;> simp [syndromeHistory, syndrome]
  rw [IsMinimumWeightDecoder, h]
  simp only [Set.mem_singleton_iff, forall_eq]
  exact (and_congr (isMinimumWeightCorrection_zero (Q := torusLattice L) a b (D 0).2)
    (isMinimumWeightCorrection_zero (Q := dualTorusLattice L) a b (D 0).1)).trans
    ⟨fun h => Prod.ext h.2 h.1, fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩

/-- A minimum-weight decoder is a decoder of the toric code memory: its answer removes all defects.
-/
theorem isMemoryDecoder_of_isMinimumWeightDecoder {a b : ℝ} {D : SyndromeRecord L T → PauliError L}
    (h : IsMinimumWeightDecoder L a b D) : IsMemoryDecoder L D := by
  intro ω
  obtain ⟨h1, h2⟩ := h _ ⟨ω, rfl⟩
  have h1' := linkBoundary_of_isMinimumWeightCorrection h1
  have h2' := linkBoundary_of_isMinimumWeightCorrection h2
  rw [linkBoundary_torusLattice] at h1'
  rw [linkBoundary_dualTorusLattice] at h2'
  ext x
  cases x with
  | inl v => exact congrFun h1' v
  | inr f => exact congrFun h2' f

/-- There are minimum-weight decoders for all weights. -/
theorem exists_isMinimumWeightDecoder (a b : ℝ) :
    ∃ D : SyndromeRecord L T → PauliError L, IsMinimumWeightDecoder L a b D := by
  have h : ∀ r : SyndromeRecord L T, ∃ P : PauliError L, r ∈ Set.range (syndromeHistory L) →
      IsMinimumWeightCorrection (Q := torusLattice L) a b
        (fun t x => r.1 t (.inl x), fun x => r.2 (.inl x)) P.2 ∧
      IsMinimumWeightCorrection (Q := dualTorusLattice L) a b
        (fun t x => r.1 t (.inr x), fun x => r.2 (.inr x)) P.1 := by
    intro r
    by_cases hr : r ∈ Set.range (syndromeHistory L (T := T))
    · obtain ⟨ω, rfl⟩ := hr
      obtain ⟨c, hc⟩ := exists_isMinimalChain (spacetimeLattice (torusLattice L) T)
        (fun l => Sum.elim (fun _ => a) (fun _ => b) l.1)
        (errorHistory (fun t => (ω.1 t).2) fun t x => ω.2 t (.inl x))
      obtain ⟨c', hc'⟩ := exists_isMinimalChain (spacetimeLattice (dualTorusLattice L) T)
        (fun l => Sum.elim (fun _ => a) (fun _ => b) l.1)
        (errorHistory (fun t => (ω.1 t).1) fun t x => ω.2 t (.inr x))
      rw [ErrorHistorySanity.linkBoundary_siteHistory] at hc
      rw [ErrorHistorySanity.linkBoundary_faceHistory] at hc'
      exact ⟨(timeProjection c', timeProjection c), fun _ => ⟨⟨c, hc, rfl⟩, ⟨c', hc', rfl⟩⟩⟩
    · exact ⟨0, fun h => absurd h hr⟩
  choose D hD using h
  exact ⟨D, fun r hr => hD r hr⟩

/-- Value: on the torus of size `2` a qubit suffers an error in each of two rounds. One of the
histories of minimal weight has the second error on the other link between the same sites, so a
minimum-weight decoder may answer with a loop around the torus. -/
theorem exists_isMinimumWeightDecoder_tie :
    ∃ D : SyndromeRecord 2 2 → PauliError 2, IsMinimumWeightDecoder 2 1 1 D ∧
      (D (syndromeHistory 2 (fun _ => (0, Pi.single (0, 0, 0) 1), 0))).2 =
        Pi.single (0, 0, 0) 1 + Pi.single (1, 0, 0) 1 := by
  set r := syndromeHistory 2 (fun _ : Fin 2 => (0, Pi.single (0, 0, 0) 1), 0)
  set c : (spacetimeLattice (torusLattice 2) 2).I₁ → ZMod 2 :=
    errorHistory (fun t => if t = 0 then Pi.single (0, 0, 0) 1 else Pi.single (1, 0, 0) 1) 0
  have h0 : linkBoundary (spacetimeLattice (torusLattice 2) 2) c =
      linkBoundary (spacetimeLattice (torusLattice 2) 2)
        (errorHistory (fun _ => Pi.single (0, 0, 0) 1) 0) := by
    decide +kernel
  have h1 : (Finset.univ.filter fun x => linkBoundary (spacetimeLattice (torusLattice 2) 2)
      (errorHistory (fun _ => Pi.single (0, 0, 0) 1) 0) x = 1).card = 4 := by
    decide +kernel
  have h2 : (Finset.univ.filter fun l => c l = 1).card = 2 := by decide +kernel
  have hw : ∀ c' : (spacetimeLattice (torusLattice 2) 2).I₁ → ZMod 2,
      ∑ l with c' l = 1, Sum.elim (fun _ => (1 : ℝ)) (fun _ => 1) l.1 =
        ((Finset.univ.filter fun l => c' l = 1).card : ℝ) := fun c' => by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    exact Finset.sum_congr rfl fun ⟨l, t⟩ _ => by cases l <;> simp
  have h3 : IsMinimumWeightCorrection (Q := torusLattice 2) 1 1
      (fun t x => r.1 t (.inl x), fun x => r.2 (.inl x))
      (Pi.single (0, 0, 0) 1 + Pi.single (1, 0, 0) 1) := by
    refine ⟨c, ?_, by decide +kernel⟩
    rw [← ErrorHistorySanity.linkBoundary_siteHistory]
    refine ⟨h0, fun c' hc' => ?_⟩
    refine (hw c).trans_le (le_of_le_of_eq (Nat.cast_le.2 ?_) (hw c').symm)
    have h4 := card_linkBoundary_le (Q := spacetimeLattice (torusLattice 2) 2) c'
    rw [hc'] at h4
    have h5 : 4 ≤ 2 * (Finset.univ.filter fun l => c' l = 1).card := h1.symm.trans_le h4
    omega
  obtain ⟨D, hD⟩ := exists_isMinimumWeightDecoder 2 (T := 2) 1 1
  classical
  refine ⟨Function.update D r ((D r).1, Pi.single (0, 0, 0) 1 + Pi.single (1, 0, 0) 1),
    fun r' hr' => ?_, by rw [Function.update_self]⟩
  by_cases h : r' = r
  · rw [h, Function.update_self]
    exact ⟨h3, (hD r (h ▸ hr')).2⟩
  · rw [Function.update_of_ne h]
    exact hD r' hr'

/-- Recovery does not fail if the rule answers with the true history. -/
theorem not_historyRecoveryFails_of_eq
    {m : ((ZMod L × ZMod L) × Fin (T + 1) → ZMod 2) →
      (spacetimeLattice (torusLattice L) T).I₁ → ZMod 2}
    {c : (spacetimeLattice (torusLattice L) T).I₁ → ZMod 2} (h : m (linkBoundary _ c) = c) :
    ¬ HistoryRecoveryFails L m c := by
  rw [HistoryRecoveryFails, h, not_not]
  convert zero_mem (squareTorus L).boundaries using 1
  exact funext fun e => Finset.sum_eq_zero fun t _ => CharTwo.add_self_eq_zero _

/-- Recovery fails exactly if a logical error remains: the product of the phase flips of the history
`ω` and of the correction is a logical error of the toric code. -/
theorem isLogicalError_iff_historyRecoveryFails
    {m : ((ZMod L × ZMod L) × Fin (T + 1) → ZMod 2) →
      (spacetimeLattice (torusLattice L) T).I₁ → ZMod 2}
    (hm : ∀ c, linkBoundary (spacetimeLattice (torusLattice L) T)
      (m (linkBoundary (spacetimeLattice (torusLattice L) T) c)) =
        linkBoundary (spacetimeLattice (torusLattice L) T) c) (ω : NoiseHistory L T) :
    IsLogicalError L (0, ∑ s, (ω.1 s).2 + timeProjection (m (detectionEvents
        (fun t x => (syndromeHistory L ω).1 t (.inl x),
          fun x => (syndromeHistory L ω).2 (.inl x))))) ↔
      HistoryRecoveryFails L m (errorHistory (fun t => (ω.1 t).2) fun t x => ω.2 t (.inl x)) := by
  rw [← ErrorHistorySanity.linkBoundary_siteHistory, HistoryRecoveryFails]
  set c := errorHistory (Q := torusLattice L) (fun t => (ω.1 t).2) fun t x => ω.2 t (.inl x)
  have h1 : ∑ s, (ω.1 s).2 + timeProjection (m (linkBoundary _ c)) =
      timeProjection (c + m (linkBoundary _ c)) := by
    funext e
    simp [timeProjection, c, errorHistory, Finset.sum_add_distrib]
  have h2 : (squareTorus L).boundary (timeProjection (c + m (linkBoundary _ c))) = 0 := by
    rw [← linkBoundary_torusLattice]
    ext x
    rw [linkBoundary_timeProjection (Q := torusLattice L), map_add, hm]
    exact Finset.sum_eq_zero fun t _ => CharTwo.add_self_eq_zero _
  rw [h1, NoisyMemorySanity.isLogicalError_iff]
  simp [h2]

end Torus

end Published.ToricCode.MinimumWeightDecoderSanity
