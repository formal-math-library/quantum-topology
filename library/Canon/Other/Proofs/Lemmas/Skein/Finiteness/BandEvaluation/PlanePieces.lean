import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.InvariantsPairing
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandEvaluation.Coord
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.SplitFamily

/-!
# The pieces of a split tangle with the strands that leave it

In the plane of a box a split tangle consists of one connected piece for each place of the row
below and above, two places sharing it when the matching of that side joins them, and of the
circles. Prolonged by half lines at the places, these pieces still meet only so.
-/

noncomputable section

open Set Function Sum

namespace Canon.Skein.Encircling

/-- The levels of the half line beyond the outer level of the side `η`: down to `-9` below and
up to `3` above. -/
def halfRange (η : Bool) : Set ℝ := cond η (Icc 1 3) (Icc (-9) (-1))

/-- The half ranges lie in the range of a strand along a slab and outside the box. -/
theorem halfRange_spec {η : Bool} {τ : ℝ} (h : τ ∈ halfRange η) :
    τ ∈ Icc (-9 : ℝ) 3 ∧ 1 ≤ endSign η * τ ∧ endSign η ∈ halfRange η := by
  cases η <;> simp [halfRange, endSign] at h ⊢ <;>
    exact ⟨⟨by linarith [h.1], by linarith [h.2]⟩, by linarith [h.1, h.2]⟩

/-- A side of a split tangle as a planar matching of its row. -/
def SplitTangle.sideMatching {n : ℕ} {x : Fin n → ℝ} (T : SplitTangle x) (η : Bool) :
    PlanarMatching 0 n :=
  cond η T.upperMatching T.lowerMatching

/-- The pieces of one side of a split tangle, through the places at its outer level. -/
theorem SplitTangle.exists_sidePieces {n : ℕ} {x : Fin n → ℝ} (T : SplitTangle x) (η : Bool) :
    ∃ (K : Fin n → Set (ℝ × ℝ)) (O : Fin (cond η T.upperCircles T.lowerCircles) → Set (ℝ × ℝ)),
      cond η T.upper T.lower = (⋃ r, K r) ∪ ⋃ i, O i ∧
      (∀ r, IsCompact (K r) ∧ IsConnected (K r) ∧ (x r, endSign η) ∈ K r ∧
        K (PlanarMatching.rowMap (T.sideMatching η) r) = K r ∧
        ∀ p ∈ K r, 0 < endSign η * p.2 ∧ endSign η * p.2 ≤ 1 ∧ (endSign η * p.2 = 1 →
          p.1 = x r ∨ p.1 = x (PlanarMatching.rowMap (T.sideMatching η) r))) ∧
      (∀ i, IsCompact (O i) ∧ IsConnected (O i) ∧
        ∀ p ∈ O i, 0 < endSign η * p.2 ∧ endSign η * p.2 < 1) ∧
      (∀ r r', r' ≠ r → r' ≠ PlanarMatching.rowMap (T.sideMatching η) r →
        Disjoint (K r) (K r')) ∧
      (∀ r i, Disjoint (K r) (O i)) ∧ Pairwise fun i j => Disjoint (O i) (O j) := by
  cases η with
  | false =>
    obtain ⟨K, O, hT, hK, hO, hKK, hKO, hOO⟩ := T.isPlanarTangle_lower.exists_pieces
    have hp : ∀ r, T.lowerMatching.reflect.partner (inl r) =
        inl (PlanarMatching.rowMap T.lowerMatching r) := fun r => by
      rw [PlanarMatching.reflect_partner, swap_inl, PlanarMatching.partner_inr_eq, swap_inr]
    refine ⟨fun r => K (inl r), O, ?_, fun r => ?_, fun i => ⟨(hO i).1, (hO i).2.1, fun p h => ?_⟩,
      fun r r' h1 h2 => hKK _ _ (fun e => h1 (inl_injective e))
        (fun e => h2 (inl_injective (e.trans (hp r)))), fun r i => hKO _ i, hOO⟩
    · rw [cond_false, hT, iUnion_sum]
      simp
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hK (inl r)
      rw [hp] at h4 h5
      refine ⟨h1, h2, h3, h4, fun p hp0 => ?_⟩
      obtain ⟨⟨l, u⟩, he⟩ := h5 p hp0
      have key : p.2 = -1 ∨ p.2 = 0 → p.2 = -1 ∧
          (p.1 = x r ∨ p.1 = x (PlanarMatching.rowMap T.lowerMatching r)) := fun h => by
        rcases he h with e | e <;> simp [e, stripEnd]
      have hne : p.2 ≠ 0 := fun h => by linarith [(key (.inr h)).1]
      have hs : endSign false * p.2 = -p.2 := by simp [endSign]
      rw [hs]
      exact ⟨by linarith [lt_of_le_of_ne u hne], by linarith,
        fun h => (key (.inl (by linarith))).2⟩
    · have := (hO i).2.2 p h
      simp [endSign]
      exact ⟨this.2, by linarith [this.1]⟩
  | true =>
    obtain ⟨K, O, hT, hK, hO, hKK, hKO, hOO⟩ := T.isPlanarTangle_upper.exists_pieces
    have hp : ∀ r, T.upperMatching.partner (inr r) =
        inr (PlanarMatching.rowMap T.upperMatching r) := PlanarMatching.partner_inr_eq _
    refine ⟨fun r => K (inr r), O, ?_, fun r => ?_, fun i => ⟨(hO i).1, (hO i).2.1, fun p h => ?_⟩,
      fun r r' h1 h2 => hKK _ _ (fun e => h1 (inr_injective e))
        (fun e => h2 (inr_injective (e.trans (hp r)))), fun r i => hKO _ i, hOO⟩
    · rw [cond_true, hT, iUnion_sum]
      simp
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hK (inr r)
      rw [hp] at h4 h5
      refine ⟨h1, h2, h3, h4, fun p hp0 => ?_⟩
      obtain ⟨⟨l, u⟩, he⟩ := h5 p hp0
      have key : p.2 = 0 ∨ p.2 = 1 → p.2 = 1 ∧
          (p.1 = x r ∨ p.1 = x (PlanarMatching.rowMap T.upperMatching r)) := fun h => by
        rcases he h with e | e <;> simp [e, stripEnd]
      have hne : (0 : ℝ) ≠ p.2 := fun h => by linarith [(key (.inl h.symm)).1]
      have hs : endSign true * p.2 = p.2 := by simp [endSign]
      rw [hs]
      exact ⟨lt_of_le_of_ne l hne, u, fun h => (key (.inr h)).2⟩
    · have := (hO i).2.2 p h
      simp [endSign]
      exact this

/-- **The pieces of a split tangle.** Pieces through the places at the outer levels, with the
half lines there, and the circles, all apart but for the matchings. -/
theorem SplitTangle.exists_planePieces {n : ℕ} {x : Fin n → ℝ} (hx : Injective x)
    (T : SplitTangle x) :
    ∃ (K : Bool → Fin n → Set (ℝ × ℝ))
      (O : Fin T.lowerCircles ⊕ Fin T.upperCircles → Set (ℝ × ℝ)),
      T.lower ∪ T.upper = (⋃ η, ⋃ r, K η r) ∪ ⋃ i, O i ∧
      (∀ η r, IsCompact (K η r ∪ {x r} ×ˢ halfRange η) ∧
        IsConnected (K η r ∪ {x r} ×ˢ halfRange η) ∧
        K η (PlanarMatching.rowMap (T.sideMatching η) r) = K η r ∧ (x r, endSign η) ∈ K η r ∧
        ∀ p ∈ K η r, |p.2| ≤ 1 ∧ (|p.2| = 1 → p.2 = endSign η ∧
          (p.1 = x r ∨ p.1 = x (PlanarMatching.rowMap (T.sideMatching η) r)))) ∧
      (∀ i, IsCompact (O i) ∧ IsConnected (O i) ∧ ∀ p ∈ O i, |p.2| < 1) ∧
      (∀ η r η' r',
        ((K η r ∪ {x r} ×ˢ halfRange η) ∩ (K η' r' ∪ {x r'} ×ˢ halfRange η')).Nonempty →
        η' = η ∧ (r' = r ∨ r' = PlanarMatching.rowMap (T.sideMatching η) r)) ∧
      (∀ η r i, Disjoint (K η r ∪ {x r} ×ˢ halfRange η) (O i)) ∧
      Pairwise fun i j => Disjoint (O i) (O j) := by
  choose K O hT hK hO hKK hKO hOO using T.exists_sidePieces
  -- the sides are apart
  have hline : ∀ η r, ∀ p ∈ ({x r} ×ˢ halfRange η : Set (ℝ × ℝ)),
      p.1 = x r ∧ 1 ≤ endSign η * p.2 := fun η r p h => ⟨h.1, (halfRange_spec h.2).2.1⟩
  have hpos : ∀ η r, ∀ p ∈ K η r ∪ {x r} ×ˢ halfRange η, 0 < endSign η * p.2 :=
    fun η r p h => h.elim (fun h => ((hK η r).2.2.2.2 p h).1)
      fun h => zero_lt_one.trans_le (hline η r p h).2
  have hside : ∀ {η η' : Bool} {p : ℝ × ℝ}, 0 < endSign η * p.2 → 0 < endSign η' * p.2 →
      η' = η := fun {η η' p} h h' => by
    cases η <;> cases η' <;> simp [endSign] at h h' ⊢ <;> linarith
  have habs : ∀ {η : Bool} {p : ℝ × ℝ}, 0 < endSign η * p.2 → |p.2| = endSign η * p.2 :=
    fun {η p} h => by rw [← abs_of_pos h, abs_mul, (endSign_sq η).2, one_mul]
  refine ⟨K, Sum.elim (O false) (O true), ?_, fun η r => ?_, ?_, ?_, ?_, ?_⟩
  · rw [← cond_false T.upper T.lower, hT false]
    conv_lhs => rw [← cond_true T.upper T.lower, hT true]
    rw [iUnion_sum]
    ext p
    simp only [elim_inl, elim_inr, cond_false, cond_true, mem_union, mem_iUnion, Bool.exists_bool]
    tauto
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hK η r
    have hmem : (x r, endSign η) ∈ ({x r} ×ˢ halfRange η : Set (ℝ × ℝ)) := by
      refine ⟨rfl, ?_⟩
      cases η <;> simp [halfRange, endSign]
    refine ⟨h1.union (isCompact_singleton.prod ?_), h2.union ⟨_, h3, hmem⟩
      (isConnected_singleton.prod ?_), h4, h3, fun p hp => ?_⟩
    · cases η <;> simp only [halfRange, cond_false, cond_true] <;> exact isCompact_Icc
    · cases η <;> simp only [halfRange, cond_false, cond_true] <;>
        exact isConnected_Icc (by norm_num)
    · obtain ⟨h0, h1', he⟩ := h5 p hp
      refine ⟨by rwa [habs h0], fun h => ?_⟩
      rw [habs h0] at h
      refine ⟨?_, he h⟩
      rw [← mul_one (endSign η), ← h, ← mul_assoc, (endSign_sq η).1, one_mul]
  · have hcirc : ∀ η i, IsCompact (O η i) ∧ IsConnected (O η i) ∧ ∀ p ∈ O η i, |p.2| < 1 :=
      fun η i => ⟨(hO η i).1, (hO η i).2.1, fun p hp => by
        rw [habs ((hO η i).2.2 p hp).1]
        exact ((hO η i).2.2 p hp).2⟩
    exact Sum.rec (hcirc false) (hcirc true)
  · intro η r η' r' ⟨p, hp1, hp2⟩
    obtain rfl : η' = η := hside (hpos _ _ p hp1) (hpos _ _ p hp2)
    refine ⟨rfl, ?_⟩
    rcases hp1 with h | h <;> rcases hp2 with h' | h'
    · by_contra hne
      push Not at hne
      exact (hKK η' r r' hne.1 hne.2).notMem_of_mem_left h h'
    · obtain ⟨e, h2⟩ := hline _ _ _ h'
      obtain ⟨-, h3, h4⟩ := (hK η' r).2.2.2.2 p h
      exact (h4 (le_antisymm h3 h2)).imp (fun e' => hx (e.symm.trans e'))
        fun e' => hx (e.symm.trans e')
    · obtain ⟨e, h2⟩ := hline _ _ _ h
      obtain ⟨-, h3, h4⟩ := (hK η' r').2.2.2.2 p h'
      rcases h4 (le_antisymm h3 h2) with e' | e'
      · exact .inl (hx (e'.symm.trans e))
      · exact .inr (by rw [hx (e.symm.trans e'), PlanarMatching.rowMap_involutive])
    · exact .inl (hx ((hline _ _ _ h').1.symm.trans (hline _ _ _ h).1))
  · have hapart : ∀ η r η' i, Disjoint (K η r ∪ {x r} ×ˢ halfRange η) (O η' i) := by
      refine fun η r η' i => Set.disjoint_left.2 fun p hp hpO => ?_
      obtain ⟨h0, h1⟩ := (hO η' i).2.2 p hpO
      obtain rfl := hside (hpos η r p hp) h0
      rcases hp with hp | hp
      exacts [(hKO _ r i).notMem_of_mem_left hp hpO, by linarith [(hline _ r p hp).2]]
    exact fun η r => Sum.rec (hapart η r false) (hapart η r true)
  · have hcross : ∀ i j, Disjoint (O false i) (O true j) := fun i j =>
      Set.disjoint_left.2 fun p hp hp' =>
        Bool.false_ne_true (hside ((hO true j).2.2 p hp').1 ((hO false i).2.2 p hp).1)
    rintro (i | i) (j | j) hij
    exacts [hOO false fun e => hij (congrArg _ e), hcross i j, (hcross j i).symm,
      hOO true fun e => hij (congrArg _ e)]

end Canon.Skein.Encircling
