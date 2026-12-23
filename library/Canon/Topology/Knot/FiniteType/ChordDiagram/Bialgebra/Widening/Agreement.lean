import Canon.Topology.Knot.FiniteType.ChordDiagram.Bialgebra


noncomputable section

namespace ChordDiagramBialgebraAgreement

open scoped TensorProduct Pointwise
open LinearChordDiagram


theorem pair_lt (D : LinearChordDiagram) {i : ℕ} (hi : i < 2 * D.degree) :
    D.pair i < 2 * D.degree := by
  by_contra h
  exact absurd ((D.pair_eq_self i).1 (((D.pair_eq_self _).2 (not_lt.1 h)).symm.trans
    (D.pair_pair i))) (not_le.2 hi)

theorem ext_of_pair {X Y : LinearChordDiagram} (h : ∀ k, X.pair k = Y.pair k) : X = Y := by
  have e1 := X.pair_eq_self (2 * Y.degree)
  have e2 := Y.pair_eq_self (2 * X.degree)
  rw [h] at e1
  rw [← h] at e2
  have f1 := e1.1 ((Y.pair_eq_self _).2 le_rfl)
  have f2 := e2.1 ((X.pair_eq_self _).2 le_rfl)
  ext k
  · omega
  · exact h k

theorem min_mem_chords (D : LinearChordDiagram) {i : ℕ} (hi : i < 2 * D.degree) :
    min i (D.pair i) ∈ D.chords := by
  have h2 := (D.pair_eq_self i).not.2 (by omega)
  have h3 := pair_lt D hi
  have h4 := D.pair_pair i
  simp only [chords, Finset.mem_filter, Finset.mem_range]
  rcases lt_or_gt_of_ne h2 with h5 | h5
  · rw [min_eq_right h5.le, h4]; exact ⟨h3, h5⟩
  · rw [min_eq_left h5.le]; exact ⟨hi, h5⟩

theorem degree_restrict (D : LinearChordDiagram) {J : Finset ℕ} (hJ : J ⊆ D.chords) :
    (D.restrict J).degree = J.card := by
  show ((Finset.range (2 * D.degree)).filter fun i => D.IsKept J i ∧ i < D.pair i).card = J.card
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨-, ⟨-, h⟩, hlt⟩
    rwa [min_eq_left hlt.le] at h
  · intro hi
    have := hJ hi
    simp only [chords, Finset.mem_filter, Finset.mem_range] at this
    exact ⟨this.1, ⟨this.1, by rwa [min_eq_left this.2.le]⟩, this.2⟩

theorem restrict_chords (D : LinearChordDiagram) : D.restrict D.chords = D := by
  have hk : ∀ i < 2 * D.degree, D.IsKept D.chords i := fun i hi => ⟨hi, min_mem_chords D hi⟩
  have hc : ∀ m ≤ 2 * D.degree, Nat.count (D.IsKept D.chords) m = m := fun m hm =>
    Nat.count_iff_forall.2 fun i hi => hk i (by omega)
  refine ext_of_pair fun k => ?_
  show (if k < Nat.count (D.IsKept D.chords) (2 * D.degree) then _ else k) = _
  rw [hc _ le_rfl]
  by_cases h : k < 2 * D.degree
  · have h4 : Nat.nth (D.IsKept D.chords) k = k := by
      conv_lhs => rw [← hc k h.le]
      exact Nat.nth_count (hk k h)
    rw [if_pos h, h4, hc _ (pair_lt D h).le]
  · rw [if_neg h]; exact ((D.pair_eq_self k).2 (not_lt.1 h)).symm


def printedChords (D : LinearChordDiagram) : Finset (Finset ℕ) :=
  (Finset.range (2 * D.degree)).image fun i => {i, D.pair i}

theorem bijOn_chords_printedChords (D : LinearChordDiagram) :
    Set.BijOn (fun i => ({i, D.pair i} : Finset ℕ)) D.chords (printedChords D) := by
  refine ⟨fun i hi => ?_, fun i hi j hj e => ?_, fun s hs => ?_⟩
  · rw [Finset.mem_coe, chords, Finset.mem_filter, Finset.mem_range] at hi
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_range.2 hi.1))
  · rw [Finset.mem_coe, chords, Finset.mem_filter, Finset.mem_range] at hi hj
    dsimp only at e
    have hm : i ∈ ({j, D.pair j} : Finset ℕ) := by rw [← e]; exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.1 hm with h | h
    · exact h
    · rw [Finset.mem_singleton] at h
      have := D.pair_pair j
      rw [← h] at this
      omega
  · rw [Finset.mem_coe, printedChords, Finset.mem_image] at hs
    obtain ⟨i, hi, rfl⟩ := hs
    rw [Finset.mem_range] at hi
    refine ⟨min i (D.pair i), min_mem_chords D hi, ?_⟩
    dsimp only
    rcases le_total i (D.pair i) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, D.pair_pair, Finset.pair_comm]

theorem card_chords (D : LinearChordDiagram) : D.chords.card = D.degree := by
  rw [← degree_restrict D subset_rfl, restrict_chords]

theorem card_printedChords (D : LinearChordDiagram) : (printedChords D).card = D.degree := by
  have e : D.chords.image (fun i => ({i, D.pair i} : Finset ℕ)) = printedChords D := by
    apply Finset.coe_injective
    rw [Finset.coe_image]
    exact (bijOn_chords_printedChords D).image_eq
  rw [← e, Finset.card_image_of_injOn (bijOn_chords_printedChords D).injOn, card_chords]


theorem isKept_pair (D : LinearChordDiagram) {J : Finset ℕ} {i : ℕ} (hi : D.IsKept J i) :
    D.IsKept J (D.pair i) :=
  ⟨pair_lt D hi.1, by rw [D.pair_pair, min_comm]; exact hi.2⟩

theorem two_mul_degree_restrict (D : LinearChordDiagram) (J : Finset ℕ) :
    2 * (D.restrict J).degree = Nat.count (D.IsKept J) (2 * D.degree) := by
  have hpair : ∀ k, (D.restrict J).pair k = if k < Nat.count (D.IsKept J) (2 * D.degree) then
      Nat.count (D.IsKept J) (D.pair (Nat.nth (D.IsKept J) k)) else k := fun _ => rfl
  have h1 := ((D.restrict J).pair_eq_self (Nat.count (D.IsKept J) (2 * D.degree))).1
    (by rw [hpair, if_neg (lt_irrefl _)])
  rcases Nat.eq_zero_or_pos (Nat.count (D.IsKept J) (2 * D.degree)) with h0 | h0
  · omega
  · have hk : Nat.count (D.IsKept J) (2 * D.degree) - 1 < Nat.count (D.IsKept J) (2 * D.degree) :=
      by omega
    have hx : D.IsKept J (Nat.nth (D.IsKept J) (Nat.count (D.IsKept J) (2 * D.degree) - 1)) :=
      Nat.nth_mem _ fun hf => hk.trans_le (Nat.count_le_card hf _)
    have hxc : Nat.count (D.IsKept J) (Nat.nth (D.IsKept J)
        (Nat.count (D.IsKept J) (2 * D.degree) - 1)) = Nat.count (D.IsKept J) (2 * D.degree) - 1 :=
      Nat.count_nth fun hf => hk.trans_le (Nat.count_le_card hf _)
    have h2 : (D.restrict J).pair (Nat.count (D.IsKept J) (2 * D.degree) - 1) ≠
        Nat.count (D.IsKept J) (2 * D.degree) - 1 := by
      rw [hpair, if_pos hk]
      intro h
      exact absurd ((D.pair_eq_self _).1 (Nat.count_injective (isKept_pair D hx) hx
        (h.trans hxc.symm))) (not_le.2 hx.1)
    have h3 := ((D.restrict J).pair_eq_self _).not.1 h2
    omega

theorem isRotation_pair_succ {D E : LinearChordDiagram} (h : D.IsCutShift E) {i : ℕ}
    (hi : i + 1 < 2 * D.degree) :
    (D.pair (i + 1) = 0 ∧ E.pair i = 2 * D.degree - 1) ∨
      (D.pair (i + 1) ≠ 0 ∧ E.pair i + 1 = D.pair (i + 1)) := by
  rw [h.2 i (by omega), Nat.mod_eq_of_lt hi]
  have hy := pair_lt D hi
  by_cases hy0 : D.pair (i + 1) = 0
  · left
    rw [hy0, zero_add]
    exact ⟨rfl, Nat.mod_eq_of_lt (by omega)⟩
  · right
    refine ⟨hy0, ?_⟩
    rw [show D.pair (i + 1) + (2 * D.degree - 1) = D.pair (i + 1) - 1 + 2 * D.degree by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

theorem isRotation_pair_last {D E : LinearChordDiagram} (h : D.IsCutShift E)
    (hn : 0 < D.degree) : E.pair (2 * D.degree - 1) + 1 = D.pair 0 := by
  have hy := pair_lt D (i := 0) (by omega)
  have hy0 := (D.pair_eq_self 0).not.2 (by omega)
  rw [h.2 _ (by omega), show 2 * D.degree - 1 + 1 = 2 * D.degree by omega, Nat.mod_self,
    show D.pair 0 + (2 * D.degree - 1) = D.pair 0 - 1 + 2 * D.degree by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

theorem isRotation_name {D E : LinearChordDiagram} (h : D.IsCutShift E) {i j : ℕ}
    (hij : (j = i + 1 ∧ i + 1 < 2 * D.degree) ∨ (j = 0 ∧ i + 1 = 2 * D.degree)) :
    min i (E.pair i) =
      if min j (D.pair j) = 0 then D.pair 0 - 1 else min j (D.pair j) - 1 := by
  rcases hij with ⟨rfl, h1⟩ | ⟨rfl, h1⟩
  · have h2 := (D.pair_eq_self (i + 1)).not.2 (by omega)
    have h3 := pair_lt D h1
    rcases isRotation_pair_succ h h1 with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · have h7 := D.pair_pair (i + 1)
      rw [h5] at h7
      rw [h6, h7]
      split_ifs <;> omega
    · rw [if_neg (by omega)]
      omega
  · have h6 := isRotation_pair_last h (by omega)
    have h3 := pair_lt D (i := 0) (by omega)
    rw [show i = 2 * D.degree - 1 by omega, if_pos (by omega)]
    omega

theorem isRotation_name_chord {D E : LinearChordDiagram} (h : D.IsCutShift E) {a : ℕ}
    (ha : a ∈ D.chords) :
    (if a = 0 then D.pair 0 - 1 else a - 1) < 2 * D.degree ∧
      min (if a = 0 then D.pair 0 - 1 else a - 1)
        (E.pair (if a = 0 then D.pair 0 - 1 else a - 1)) =
        if a = 0 then D.pair 0 - 1 else a - 1 := by
  simp only [chords, Finset.mem_filter, Finset.mem_range] at ha
  by_cases ha0 : a = 0
  · subst ha0
    have h3 := D.pair_pair 0
    have h5 := pair_lt D (i := 0) ha.1
    rw [if_pos rfl]
    refine ⟨by omega, ?_⟩
    rw [isRotation_name h (j := D.pair 0) (Or.inl ⟨by omega, by omega⟩), h3, min_eq_right
      (Nat.zero_le _), if_pos rfl]
  · rw [if_neg ha0]
    refine ⟨by omega, ?_⟩
    rw [isRotation_name h (j := a) (Or.inl ⟨by omega, by omega⟩), min_eq_left ha.2.le,
      if_neg ha0]

theorem injOn_rotName (D : LinearChordDiagram) :
    Set.InjOn (fun a => if a = 0 then D.pair 0 - 1 else a - 1) D.chords := by
  intro a ha b hb e
  rw [Finset.mem_coe, chords, Finset.mem_filter, Finset.mem_range] at ha hb
  dsimp only at e
  have h3 := D.pair_pair 0
  have h4 := pair_lt D (i := 0) (by omega)
  have h5 := (D.pair_eq_self 0).not.2 (by omega)
  split_ifs at e with h1 h2 h2
  · omega
  · have h6 : b = D.pair 0 := by omega
    rw [h6, h3] at hb
    omega
  · have h6 : a = D.pair 0 := by omega
    rw [h6, h3] at ha
    omega
  · omega

theorem chords_isRotation {D E : LinearChordDiagram} (h : D.IsCutShift E) :
    E.chords = D.chords.image fun a => if a = 0 then D.pair 0 - 1 else a - 1 := by
  ext c
  simp only [Finset.mem_image]
  constructor
  · intro hc
    simp only [chords, Finset.mem_filter, Finset.mem_range, h.1] at hc
    obtain ⟨j, hij, hj⟩ : ∃ j, ((j = c + 1 ∧ c + 1 < 2 * D.degree) ∨
        (j = 0 ∧ c + 1 = 2 * D.degree)) ∧ j < 2 * D.degree := by
      by_cases hc1 : c + 1 < 2 * D.degree
      · exact ⟨c + 1, Or.inl ⟨rfl, hc1⟩, hc1⟩
      · exact ⟨0, Or.inr ⟨rfl, by omega⟩, by omega⟩
    have hn := isRotation_name h hij
    rw [min_eq_left hc.2.le] at hn
    exact ⟨min j (D.pair j), min_mem_chords D hj, hn.symm⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨h1, h2⟩ := isRotation_name_chord h ha
    have h3 := (E.pair_eq_self (if a = 0 then D.pair 0 - 1 else a - 1)).not.2 (by rw [h.1]; omega)
    simp only [chords, Finset.mem_filter, Finset.mem_range, h.1]
    refine ⟨h1, ?_⟩
    omega

theorem isKept_isRotation {D E : LinearChordDiagram} (h : D.IsCutShift E) {K : Finset ℕ}
    (hK : K ⊆ D.chords) {i j : ℕ}
    (hij : (j = i + 1 ∧ i + 1 < 2 * D.degree) ∨ (j = 0 ∧ i + 1 = 2 * D.degree)) :
    E.IsKept (K.image fun a => if a = 0 then D.pair 0 - 1 else a - 1) i ↔ D.IsKept K j := by
  have hi : i < 2 * D.degree := by omega
  have hj : j < 2 * D.degree := by omega
  have ha := min_mem_chords D hj
  simp only [LinearChordDiagram.IsKept, h.1, isRotation_name h hij]
  refine ⟨fun ⟨_, hm⟩ => ⟨hj, ?_⟩, fun ⟨_, hm⟩ => ⟨hi, Finset.mem_image_of_mem _ hm⟩⟩
  obtain ⟨b, hb, e⟩ := Finset.mem_image.1 hm
  rwa [← injOn_rotName D (hK hb) ha e]

theorem count_isRotation {D E : LinearChordDiagram} (h : D.IsCutShift E) {K : Finset ℕ}
    (hK : K ⊆ D.chords) :
    ∀ x, x + 1 ≤ 2 * D.degree →
      Nat.count (E.IsKept (K.image fun a => if a = 0 then D.pair 0 - 1 else a - 1)) x +
        (if D.IsKept K 0 then 1 else 0) = Nat.count (D.IsKept K) (x + 1) := by
  intro x
  induction x with
  | zero =>
    intro _
    rw [Nat.count_zero, Nat.count_succ, Nat.count_zero]
  | succ x ih =>
    intro hx
    have e := isKept_isRotation h hK (i := x) (j := x + 1) (Or.inl ⟨rfl, by omega⟩)
    rw [Nat.count_succ, Nat.count_succ (D.IsKept K) (x + 1), ← ih (by omega), if_congr e rfl rfl]
    omega

theorem count_isRotation_top {D E : LinearChordDiagram} (h : D.IsCutShift E) {K : Finset ℕ}
    (hK : K ⊆ D.chords) :
    Nat.count (E.IsKept (K.image fun a => if a = 0 then D.pair 0 - 1 else a - 1))
      (2 * E.degree) = Nat.count (D.IsKept K) (2 * D.degree) := by
  rcases Nat.eq_zero_or_pos D.degree with h0 | h0
  · have a := Nat.count_le (p := E.IsKept (K.image fun a => if a = 0 then D.pair 0 - 1 else a - 1))
      (n := 2 * E.degree)
    have b := Nat.count_le (p := D.IsKept K) (n := 2 * D.degree)
    have := h.1
    omega
  · have e := isKept_isRotation h hK (i := 2 * D.degree - 1) (j := 0) (Or.inr ⟨rfl, by omega⟩)
    have c := count_isRotation h hK (2 * D.degree - 1) (by omega)
    rw [show 2 * D.degree - 1 + 1 = 2 * D.degree by omega] at c
    have s := Nat.count_succ (E.IsKept (K.image fun a => if a = 0 then D.pair 0 - 1 else a - 1))
      (2 * D.degree - 1)
    rw [show 2 * D.degree - 1 + 1 = 2 * E.degree by rw [h.1]; omega] at s
    rw [← c, s, if_congr e rfl rfl]

theorem restrict_isRotation_of_not {D E : LinearChordDiagram} (h : D.IsCutShift E)
    {K : Finset ℕ} (hK : K ⊆ D.chords) (h0 : ¬ D.IsKept K 0) :
    E.restrict (K.image fun a => if a = 0 then D.pair 0 - 1 else a - 1) = D.restrict K := by
  have ct := count_isRotation_top h hK
  have cs := count_isRotation h hK
  simp only [if_neg h0, add_zero] at cs
  refine ext_of_pair fun k => ?_
  show (if k < Nat.count _ (2 * E.degree) then _ else k) =
    (if k < Nat.count (D.IsKept K) (2 * D.degree) then _ else k)
  rw [ct]
  split_ifs with hk
  · set Q := E.IsKept (K.image fun a => if a = 0 then D.pair 0 - 1 else a - 1)
    rw [← ct] at hk
    have hxQ : Q (Nat.nth Q k) := Nat.nth_mem _ fun hf => hk.trans_le (Nat.count_le_card hf _)
    have hxc : Nat.count Q (Nat.nth Q k) = k :=
      Nat.count_nth fun hf => hk.trans_le (Nat.count_le_card hf _)
    have hxN : Nat.nth Q k < 2 * D.degree := h.1 ▸ Nat.nth_lt_of_lt_count hk
    have hx1 : Nat.nth Q k + 1 < 2 * D.degree := by
      by_contra hc
      exact h0 ((isKept_isRotation h hK (Or.inr ⟨rfl, by omega⟩)).1 hxQ)
    have hP := (isKept_isRotation h hK (Or.inl ⟨rfl, hx1⟩)).1 hxQ
    have hcP := cs _ hx1.le
    rw [hxc] at hcP
    have hnth : Nat.nth (D.IsKept K) k = Nat.nth Q k + 1 := by
      have := Nat.nth_count hP
      rwa [← hcP] at this
    rw [hnth]
    have hy := isKept_pair D hP
    rcases isRotation_pair_succ h hx1 with ⟨h5, -⟩ | ⟨-, h6⟩
    · rw [h5] at hy; exact absurd hy h0
    · rw [← h6]
      exact cs _ (by rw [h6]; exact (pair_lt D hx1).le)
  · rfl

theorem restrict_isRotation_of_isKept {D E : LinearChordDiagram} (h : D.IsCutShift E)
    {K : Finset ℕ} (hK : K ⊆ D.chords) (h0 : D.IsKept K 0) :
    (D.restrict K).IsCutShift
      (E.restrict (K.image fun a => if a = 0 then D.pair 0 - 1 else a - 1)) := by
  have ct := count_isRotation_top h hK
  have cs := count_isRotation h hK
  simp only [if_pos h0] at cs
  have dD := two_mul_degree_restrict D K
  have dE := two_mul_degree_restrict E (K.image fun a => if a = 0 then D.pair 0 - 1 else a - 1)
  set Q := E.IsKept (K.image fun a => if a = 0 then D.pair 0 - 1 else a - 1)
  set P := D.IsKept K
  replace cs : ∀ x, x + 1 ≤ 2 * D.degree → Nat.count Q x + 1 = Nat.count P (x + 1) := cs
  replace dD : 2 * (D.restrict K).degree = Nat.count P (2 * D.degree) := dD
  have hN : 0 < D.degree := by have := h0.1; omega
  have hM : Nat.count P (2 * D.degree) = Nat.count Q (2 * D.degree - 1) + 1 := by
    have := cs (2 * D.degree - 1) (by omega)
    rwa [show 2 * D.degree - 1 + 1 = 2 * D.degree by omega, eq_comm] at this
  have hQl : Q (2 * D.degree - 1) :=
    (isKept_isRotation h hK (Or.inr ⟨rfl, by omega⟩)).2 h0
  have hc0 : Nat.count P 0 = 0 := Nat.count_zero _
  have hnth0 : Nat.nth P 0 = 0 := by
    have := Nat.nth_count h0
    rwa [hc0] at this
  have hmod : ∀ y, P y → 0 < y → y < 2 * D.degree →
      (Nat.count P y + (Nat.count P (2 * D.degree) - 1)) % Nat.count P (2 * D.degree) =
        Nat.count Q (y - 1) := by
    intro y hy hy0 hyN
    have c1 := cs (y - 1) (by omega)
    rw [show y - 1 + 1 = y by omega] at c1
    have c2 := Nat.count_strict_mono hy hyN
    have c3 : 1 ≤ Nat.count P y := by
      have := Nat.count_monotone P (show 1 ≤ y by omega)
      rw [Nat.count_succ, hc0, if_pos h0] at this
      omega
    rw [show Nat.count P y + (Nat.count P (2 * D.degree) - 1) =
      Nat.count P y - 1 + Nat.count P (2 * D.degree) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨by have := dE.trans (ct.trans dD.symm); omega, fun k hk => ?_⟩
  rw [dD] at hk ⊢
  show (if k < Nat.count Q (2 * E.degree) then Nat.count Q (E.pair (Nat.nth Q k)) else k) =
    ((if (k + 1) % Nat.count P (2 * D.degree) < Nat.count P (2 * D.degree) then
      Nat.count P (D.pair (Nat.nth P ((k + 1) % Nat.count P (2 * D.degree)))) else
      (k + 1) % Nat.count P (2 * D.degree)) + (Nat.count P (2 * D.degree) - 1)) %
        Nat.count P (2 * D.degree)
  rw [ct, if_pos hk, if_pos (Nat.mod_lt _ (by omega))]
  rcases Nat.lt_or_ge (k + 1) (Nat.count P (2 * D.degree)) with hk1 | hk1
  · rw [Nat.mod_eq_of_lt hk1]
    rw [← ct] at hk
    have hxQ : Q (Nat.nth Q k) := Nat.nth_mem _ fun hf => hk.trans_le (Nat.count_le_card hf _)
    have hxc : Nat.count Q (Nat.nth Q k) = k :=
      Nat.count_nth fun hf => hk.trans_le (Nat.count_le_card hf _)
    have hxN : Nat.nth Q k < 2 * D.degree := h.1 ▸ Nat.nth_lt_of_lt_count hk
    have hx1 : Nat.nth Q k + 1 < 2 * D.degree := by
      by_contra hc
      have : Nat.nth Q k = 2 * D.degree - 1 := by omega
      rw [this] at hxc
      omega
    have hP := (isKept_isRotation h hK (Or.inl ⟨rfl, hx1⟩)).1 hxQ
    have hcP := cs _ hx1.le
    rw [hxc] at hcP
    have hnth : Nat.nth P (k + 1) = Nat.nth Q k + 1 := by
      have := Nat.nth_count hP
      rwa [← hcP] at this
    rw [hnth]
    have hy := isKept_pair D hP
    have hyN := pair_lt D hx1
    rcases isRotation_pair_succ h hx1 with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · rw [h5, h6, hc0, zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [hmod _ hy (by omega) hyN]
      congr 1
      omega
  · have hk2 : k = Nat.count Q (2 * D.degree - 1) := by omega
    rw [show k + 1 = Nat.count P (2 * D.degree) by omega, Nat.mod_self, hnth0, hk2,
      Nat.nth_count hQl]
    have h6 := isRotation_pair_last h hN
    have hz := isKept_pair D h0
    have hzN := pair_lt D (i := 0) (by omega)
    rw [hmod _ hz (by omega) hzN]
    congr 1
    omega

theorem restrict_isRotation {D E : LinearChordDiagram} (h : D.IsCutShift E) {K : Finset ℕ}
    (hK : K ⊆ D.chords) :
    E.restrict (K.image fun a => if a = 0 then D.pair 0 - 1 else a - 1) = D.restrict K ∨
      (D.restrict K).IsCutShift
        (E.restrict (K.image fun a => if a = 0 then D.pair 0 - 1 else a - 1)) := by
  by_cases h0 : D.IsKept K 0
  · exact Or.inr (restrict_isRotation_of_isKept h hK h0)
  · exact Or.inl (restrict_isRotation_of_not h hK h0)

theorem mk_restrict_isRotation (R : Type*) [CommRing R] {D E : LinearChordDiagram}
    (h : D.IsCutShift E) {K : Finset ℕ} (hK : K ⊆ D.chords) :
    ChordDiagramAlgebra.mk R
        (E.restrict (K.image fun a => if a = 0 then D.pair 0 - 1 else a - 1)) =
      ChordDiagramAlgebra.mk R (D.restrict K) := by
  rcases restrict_isRotation h hK with e | e
  · rw [e]
  · exact (RingQuot.mkAlgHom_rel R (LinearChordDiagram.circleRel.rotate e)).symm

theorem injOn_image_rotName (D : LinearChordDiagram) :
    Set.InjOn (fun J : Finset ℕ => J.image fun a => if a = 0 then D.pair 0 - 1 else a - 1)
      D.chords.powerset := by
  intro J hJ J' hJ' e
  rw [Finset.mem_coe, Finset.mem_powerset] at hJ hJ'
  dsimp only at e
  ext a
  constructor
  · intro ha
    obtain ⟨b, hb, e'⟩ := Finset.mem_image.1 (e ▸ Finset.mem_image_of_mem _ ha)
    rwa [← injOn_rotName D (hJ' hb) (hJ ha) e']
  · intro ha
    obtain ⟨b, hb, e'⟩ := Finset.mem_image.1 (e.symm ▸ Finset.mem_image_of_mem _ ha)
    rwa [← injOn_rotName D (hJ hb) (hJ' ha) e']


theorem diagramComul_eq_of_isRotation (R : Type*) [CommRing R] {D E : LinearChordDiagram}
    (h : D.IsCutShift E) :
    ChordDiagramAlgebra.diagramComul R E = ChordDiagramAlgebra.diagramComul R D := by
  rw [ChordDiagramAlgebra.diagramComul, ChordDiagramAlgebra.diagramComul, chords_isRotation h,
    Finset.powerset_image, Finset.sum_image (injOn_image_rotName D)]
  refine Finset.sum_congr rfl fun J hJ => ?_
  rw [Finset.mem_powerset] at hJ
  rw [← Finset.image_sdiff_of_injOn (injOn_rotName D) hJ, mk_restrict_isRotation R h hJ,
    mk_restrict_isRotation R h Finset.sdiff_subset]

def PrintedCutIndependent (R : Type*) [CommRing R] : Prop :=
  ∀ D E : LinearChordDiagram, ChordDiagram.mk D = ChordDiagram.mk E →
    ChordDiagramAlgebra.diagramComul R D = ChordDiagramAlgebra.diagramComul R E

theorem printedCutIndependent (R : Type*) [CommRing R] : PrintedCutIndependent R := by
  intro D E hDE
  have hg := Quot.eqvGen_exact hDE
  clear hDE
  induction hg with
  | rel x y h => exact (diagramComul_eq_of_isRotation R h).symm
  | refl => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

def circleComul (R : Type*) [CommRing R] :
    ChordDiagram → ChordDiagramAlgebra R ⊗[R] ChordDiagramAlgebra R :=
  Quot.lift (ChordDiagramAlgebra.diagramComul R) fun _ _ h =>
    (diagramComul_eq_of_isRotation R h).symm

theorem circleComul_mk (R : Type*) [CommRing R] (D : LinearChordDiagram) :
    circleComul R (ChordDiagram.mk D) = ChordDiagramAlgebra.diagramComul R D := rfl

theorem degree_restrict_summand (D : LinearChordDiagram) {J : Finset ℕ}
    (hJ : J ∈ D.chords.powerset) :
    (D.restrict J).degree = J.card ∧
      (D.restrict (D.chords \ J)).degree = D.degree - J.card := by
  rw [Finset.mem_powerset] at hJ
  refine ⟨degree_restrict D hJ, ?_⟩
  rw [degree_restrict D Finset.sdiff_subset, Finset.card_sdiff_of_subset hJ, card_chords]


theorem mk_empty (R : Type*) [CommRing R] : ChordDiagramAlgebra.mk R empty = 1 := by
  rw [ChordDiagramAlgebra.mk, LinearChordDiagram.of_empty, map_one]

theorem mk_concat (R : Type*) [CommRing R] (D E : LinearChordDiagram) :
    ChordDiagramAlgebra.mk R (D.concat E) =
      ChordDiagramAlgebra.mk R D * ChordDiagramAlgebra.mk R E := by
  rw [ChordDiagramAlgebra.mk, ChordDiagramAlgebra.mk, ChordDiagramAlgebra.mk, ← map_mul,
    ← LinearChordDiagram.of_concat]

theorem span_range_mk (R : Type*) [CommRing R] :
    Submodule.span R (Set.range (ChordDiagramAlgebra.mk R)) = ⊤ := by
  set S := Set.range (ChordDiagramAlgebra.mk R)
  have hS : S * S ⊆ S := by
    rintro _ ⟨_, ⟨D, rfl⟩, _, ⟨E, rfl⟩, rfl⟩
    exact ⟨D.concat E, mk_concat R D E⟩
  have hmul : ∀ x y, x ∈ Submodule.span R S → y ∈ Submodule.span R S →
      x * y ∈ Submodule.span R S := fun x y hx hy => by
    have := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at this
    exact Submodule.span_mono hS this
  refine Submodule.eq_top_iff'.2 fun x => ?_
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective R (LinearChordDiagram.circleRel R) x
  induction y using MonoidAlgebra.induction_on with
  | of D => exact Submodule.subset_span ⟨D, rfl⟩
  | smul r a ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb

def IsPrintedLinearExtension (R : Type*) [CommRing R]
    (f : ChordDiagramAlgebra R →ₗ[R] ChordDiagramAlgebra R ⊗[R] ChordDiagramAlgebra R) : Prop :=
  ∀ D : LinearChordDiagram, f (ChordDiagramAlgebra.mk R D) = ChordDiagramAlgebra.diagramComul R D

theorem diagramComul_empty (R : Type*) [CommRing R] :
    ChordDiagramAlgebra.diagramComul R empty = 1 ⊗ₜ 1 := by
  have he : empty.restrict ∅ = empty := by
    refine ext_of_pair fun k => ?_
    have hc : Nat.count (empty.IsKept ∅) (2 * empty.degree) = 0 := by
      simp [LinearChordDiagram.empty]
    show (if k < Nat.count (empty.IsKept ∅) (2 * empty.degree) then
      Nat.count (empty.IsKept ∅) (empty.pair (Nat.nth (empty.IsKept ∅) k)) else k) = k
    rw [hc, if_neg (Nat.not_lt_zero k)]
  rw [ChordDiagramAlgebra.diagramComul, show empty.chords = ∅ by decide, Finset.powerset_empty,
    Finset.sum_singleton, Finset.sdiff_empty, he, mk_empty]

def printedFourTermRelators (R : Type*) [CommRing R] (n : ℕ) :
    Submodule R ({C : ChordDiagram // C.degree = n} →₀ R) :=
  Submodule.span R {x | ∃ (D : Fin 4 → LinearChordDiagram) (h : ∀ i, (D i).degree = n),
    LinearChordDiagram.IsFourTerm (D 0) (D 1) (D 2) (D 3) ∧
      x = .single ⟨.mk (D 0), h 0⟩ 1 - .single ⟨.mk (D 1), h 1⟩ 1 +
        .single ⟨.mk (D 2), h 2⟩ 1 - .single ⟨.mk (D 3), h 3⟩ 1}

theorem fourTermRelators_eq_printed (R : Type*) [CommRing R] (n : ℕ) :
    ChordDiagram.fourTermRelators R n = printedFourTermRelators R n := by
  rw [ChordDiagram.fourTermRelators, printedFourTermRelators, ← Submodule.span_neg]
  congr 1
  ext x
  simp only [Set.mem_neg, Set.mem_ofPred_eq]
  refine exists_congr fun D => exists_congr fun h => and_congr_right fun _ => ?_
  rw [neg_eq_iff_eq_neg]
  constructor <;> intro e <;> rw [e] <;> abel

end ChordDiagramBialgebraAgreement
