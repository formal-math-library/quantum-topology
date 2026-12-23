import Canon.VolumeConjecture.HyperbolicKnots.Proofs.TwistKnots.Companion

/-!
# Twist knots as doubles of a circle

A clasp with `m` full twists is, up to moves that do not change the coloured Jones polynomials, the
Whitehead double of a circle with `m` kinks.

## Main results

* `KashaevVolumeConjecture.TwistKnots.isIso_whiteheadDouble`: the word with all full twists turned
  into doubled kinks is the word of the Whitehead double.
-/

open VolumeConjecture.Expansion VolumeConjecture.Expansion.SignedWord Canon

namespace KashaevVolumeConjecture.TwistKnots

variable {t : Bool} {m : ℕ} (hm : 0 < m)

/-- What holds from each visit of the doubled kinks and the clasp to the next one. -/
theorem forall_doubleVisit {P : ℕ × Bool → ℕ × Bool → Prop} (hm : 0 < m)
    (hstart : P (2 * m, true) (1, !t))
    (hfront : ∀ j < m, P (2 * j + 1, !t) (2 * m + 3 + 2 * j, !t) ∧
      P (2 * m + 3 + 2 * j, !t) (2 * m + 3 + 2 * j, t) ∧ P (2 * m + 3 + 2 * j, t) (2 * j, t))
    (hnext : ∀ j, j + 1 < m → P (2 * j, t) (2 * (j + 1) + 1, !t) ∧
      P (2 * m + 2 + 2 * (j + 1), !t) (2 * m + 2 + 2 * j, t))
    (hclasp : ∀ j, j + 1 = m → P (2 * j, t) (2 * m, false) ∧
      P (2 * m + 1, true) (2 * m + 2 + 2 * j, t))
    (hcap : P (2 * m, false) (2 * m + 1, true))
    (hback : ∀ j < m, P (2 * m + 2 + 2 * j, t) (2 * j + 1, t) ∧ P (2 * j + 1, t) (2 * j, !t) ∧
      P (2 * j, !t) (2 * m + 2 + 2 * j, !t))
    (hend : P (2 * m + 2, !t) (2 * m + 1, false))
    (hcup : P (2 * m + 1, false) (2 * m, true)) :
    ∀ i < 8 * m + 4, P (doubleVisit t m i) (doubleVisit t m (i + 1)) := by
  intro i hi
  obtain ⟨v₀, v₁, v₂, v₃, v₄⟩ := doubleVisit_clasp t m
  have hi' : i = 0 ∨ (∃ j < m, i = 4 * j + 1 ∨ i = 4 * j + 1 + 1 ∨ i = 4 * j + 1 + 1 + 1 ∨
      i = 4 * j + 1 + 1 + 1 + 1) ∨ i = 4 * m + 1 ∨ i = 4 * m + 1 + 1 ∨
      (∃ j k, j + k + 1 = m ∧ (i = 4 * m + 3 + 4 * k ∨ i = 4 * m + 3 + 4 * k + 1 ∨
        i = 4 * m + 3 + 4 * k + 1 + 1 ∨ i = 4 * m + 3 + 4 * k + 1 + 1 + 1)) ∨ i = 8 * m + 3 := by
    by_cases h₀ : i = 0
    · exact .inl h₀
    by_cases h₁ : i ≤ 4 * m
    · exact .inr (.inl ⟨(i - 1) / 4, by omega, by omega⟩)
    by_cases h₂ : i ≤ 4 * m + 2
    · omega
    by_cases h₃ : i ≤ 8 * m + 2
    · exact .inr (.inr (.inr (.inr (.inl ⟨m - 1 - (i - 4 * m - 3) / 4, (i - 4 * m - 3) / 4,
        by omega, by omega⟩))))
    omega
  obtain rfl | ⟨j, hj, hi'⟩ | rfl | rfl | ⟨j, k, hjk, hi'⟩ | rfl := hi'
  · have w := (doubleVisit_front (t := t) hm).1
    rw [v₀]
    exact w ▸ hstart
  · obtain ⟨w₁, w₂, w₃, w₄⟩ := doubleVisit_front (t := t) hj
    obtain ⟨p₁, p₂, p₃⟩ := hfront j hj
    obtain rfl | rfl | rfl | rfl := hi'
    · rwa [w₁, w₂]
    · rwa [w₂, w₃]
    · rwa [w₃, w₄]
    · rw [w₄]
      rcases Nat.lt_or_ge (j + 1) m with h | h
      · rw [show 4 * j + 1 + 1 + 1 + 1 + 1 = 4 * (j + 1) + 1 by ring,
          (doubleVisit_front (t := t) h).1]
        exact (hnext j h).1
      · obtain rfl : m = j + 1 := by omega
        rw [show 4 * j + 1 + 1 + 1 + 1 + 1 = 4 * (j + 1) + 1 by ring, v₁]
        exact (hclasp j rfl).1
  · rwa [v₁, v₂]
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    rw [v₂, show 4 * (j + 1) + 1 + 1 + 1 = 4 * (j + 1) + 3 + 4 * 0 by ring,
      (doubleVisit_back (t := t) (j := j) (k := 0) rfl).1]
    exact (hclasp j rfl).2
  · obtain ⟨w₁, w₂, w₃, w₄⟩ := doubleVisit_back (t := t) hjk
    obtain ⟨p₁, p₂, p₃⟩ := hback j (by omega)
    obtain rfl | rfl | rfl | rfl := hi'
    · rwa [w₁, w₂]
    · rwa [w₂, w₃]
    · rwa [w₃, w₄]
    · rw [w₄]
      rcases j with _ | j
      · rw [show 4 * m + 3 + 4 * k + 1 + 1 + 1 + 1 = 8 * m + 3 by omega, v₃]
        exact hend
      · rw [show 4 * m + 3 + 4 * k + 1 + 1 + 1 + 1 = 4 * m + 3 + 4 * (k + 1) by ring,
          (doubleVisit_back (t := t) (show j + (k + 1) + 1 = m by omega)).1]
        exact (hnext j (by omega)).2
  · rwa [v₃, v₄]

/-- An edge read from the data of its two crossings. -/
theorem edge_eq_of_data {W : SignedWord} {U : UnorientedDiagram}
    {e : Fin W.size → Fin U.numCrossings} {r : Fin W.size → Bool} {c c' : Fin W.size}
    {u u' : Fin U.numCrossings} {s s' q q' b b' : Bool}
    (h : e c = u ∧ W.signs[c] = s ∧ r c = q) (h' : e c' = u' ∧ W.signs[c'] = s' ∧ r c' = q')
    {x x' : Fin 4} (hx : outPort s b + (if q then 2 else 0) = x)
    (hx' : inPort s' b' + (if q' then 2 else 0) = x') (H : U.edge (u, x) = (u', x')) :
    U.edge (e c, outPort W.signs[c] b + if r c then 2 else 0) =
      (e c', inPort W.signs[c'] b' + if r c' then 2 else 0) := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  obtain ⟨h₄, h₅, h₆⟩ := h'
  rw [h₁, h₂, h₃, h₄, h₅, h₆, hx, hx', H]

/-- The slots of the visits at the crossings of a doubled kink, after the turns. -/
theorem ports_turned (t : Bool) :
    (outPort (!t) (!t) + (if (!t) = true then 2 else 0) = outPort t (!t) ∧
      inPort (!t) (!t) + (if (!t) = true then 2 else 0) = inPort t (!t) ∧
      outPort (!t) t + (if (!t) = true then 2 else 0) = inPort t t ∧
      inPort (!t) t + (if (!t) = true then 2 else 0) = outPort t t) ∧
    (outPort (!t) t + (if t = true then 2 else 0) = outPort t t ∧
      inPort (!t) t + (if t = true then 2 else 0) = inPort t t ∧
      outPort (!t) (!t) + (if t = true then 2 else 0) = inPort t (!t) ∧
      inPort (!t) (!t) + (if t = true then 2 else 0) = outPort t (!t)) ∧
    ∀ b, outPort t b + (if true = true then 2 else 0) = inPort t b ∧
      inPort t b + (if true = true then 2 else 0) = outPort t b ∧
      outPort t b + (if false = true then 2 else 0) = outPort t b ∧
      inPort t b + (if false = true then 2 else 0) = inPort t b := by
  revert t
  decide

/-- **A clasp with `m` full twists, turned into doubled kinks, is the double of a circle with `m`
kinks.** -/
theorem isIso_whiteheadDouble (h : (twistWord t m m).Valid) :
    (twistWord t m m).diagram.toUnorientedDiagram.IsIso
      ((kinkedArc t hm).whiteheadDouble true) := by
  set K := kinkedArc t hm
  set W := twistWord t m m with hW
  have hs : W.size = 4 * m + 2 := by simp [hW, twistWord, size]; ring
  have hK : K.numCrossings = m := size_kinkWord
  -- the crossings
  let f : (Fin K.numCrossings × Fin 2 × Fin 2) ⊕ Fin 2 → ℕ :=
    Sum.elim (fun x => doubleNumber t m x.1 x.2) fun k => 2 * m + k
  have hflt : ∀ u, f u < W.size := by
    rintro (⟨j, p⟩ | k)
    · have := j.isLt
      show doubleNumber t m j p < _
      rw [doubleNumber]
      split_ifs <;> omega
    · show 2 * m + (k : ℕ) < _
      omega
  have hfinj : Function.Injective f := by
    have hp : ∀ (t : Bool) (p : Fin 2 × Fin 2), p = firstPlace t ∨ p = innerPlace t ∨
        p = lastPlace t ∨ p = outerPlace t := by decide
    have hne : ∀ t, innerPlace t ≠ firstPlace t ∧ lastPlace t ≠ firstPlace t ∧
        lastPlace t ≠ innerPlace t ∧ outerPlace t ≠ firstPlace t ∧ outerPlace t ≠ innerPlace t ∧
        outerPlace t ≠ lastPlace t := by decide
    obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆⟩ := hne t
    rintro (⟨j, p⟩ | k) (⟨j', p'⟩ | k') huv
    · have hj := j.isLt
      have hj' := j'.isLt
      simp only [f, Sum.elim_inl, doubleNumber] at huv
      obtain rfl | rfl | rfl | rfl := hp t p <;> obtain rfl | rfl | rfl | rfl := hp t p' <;>
        simp only [n₁, n₂, n₃, n₄, n₅, n₆, eq_self, if_true, if_false] at huv <;>
        first | (exfalso; omega) |
          exact congrArg Sum.inl (Prod.ext (Fin.ext (show (j : ℕ) = j' by omega)) rfl)
    · have hj := j.isLt
      exfalso
      simp only [f, Sum.elim_inl, Sum.elim_inr, doubleNumber] at huv
      split_ifs at huv <;> omega
    · have hj := j'.isLt
      exfalso
      simp only [f, Sum.elim_inl, Sum.elim_inr, doubleNumber] at huv
      split_ifs at huv <;> omega
    · simp only [f, Sum.elim_inr] at huv
      exact congrArg Sum.inr (Fin.ext (by omega))
  let g : (Fin K.numCrossings × Fin 2 × Fin 2) ⊕ Fin 2 ≃ Fin W.size :=
    Equiv.ofBijective (fun u => ⟨f u, hflt u⟩) ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun u v huv => hfinj (congrArg Fin.val huv), by simp [hs, hK]; ring⟩)
  have he : ∀ (c : Fin W.size) u, (c : ℕ) = f u → (g.symm.trans K.doubleIndex) c =
      K.doubleIndex u := fun c u hc => by
    rw [Equiv.trans_apply, show c = g u from Fin.ext hc, Equiv.symm_apply_apply]
  let r : Fin W.size → Bool := fun c => if (c : ℕ) < 2 * m then ((c : ℕ) % 2 == 1) != t
    else (c : ℕ) != 2 * m && ((c : ℕ) == 2 * m + 1 || (c : ℕ) % 2 == 0)
  have hsign : ∀ c : Fin W.size, W.signs[c] = if (c : ℕ) < 2 * m then !t
      else if (c : ℕ) < 2 * m + 2 then false else t := fun c => signs_twistWord_self c.isLt
  have hne : innerPlace t ≠ firstPlace t ∧ lastPlace t ≠ firstPlace t ∧
      lastPlace t ≠ innerPlace t ∧ outerPlace t ≠ firstPlace t ∧ outerPlace t ≠ innerPlace t ∧
      outerPlace t ≠ lastPlace t := by cases t <;> decide
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆⟩ := hne
  have hfirst : ∀ (j : Fin K.numCrossings) (c : Fin W.size), (c : ℕ) = 2 * j + 1 →
      (g.symm.trans K.doubleIndex) c = K.doubleIndex (.inl (j, firstPlace t)) ∧
        W.signs[c] = !t ∧ r c = !t := fun j c hc => by
    have hj := j.isLt
    refine ⟨he c _ (hc.trans (if_pos rfl).symm), by rw [hsign, if_pos (by omega)], ?_⟩
    show (if _ then _ else _) = _
    rw [if_pos (by omega), show (c : ℕ) % 2 = 1 by omega]
    cases t <;> rfl
  have hinner : ∀ (j : Fin K.numCrossings) (c : Fin W.size), (c : ℕ) = 2 * m + 3 + 2 * j →
      (g.symm.trans K.doubleIndex) c = K.doubleIndex (.inl (j, innerPlace t)) ∧
        W.signs[c] = t ∧ r c = false := fun j c hc => by
    have hj := j.isLt
    refine ⟨he c _ (hc.trans ?_), by rw [hsign, if_neg (by omega), if_neg (by omega)], ?_⟩
    · exact ((if_neg n₁).trans (if_pos rfl)).symm
    · show (if _ then _ else _) = _
      rw [if_neg (by omega), show (c : ℕ) % 2 = 1 by omega,
        beq_eq_false_iff_ne.2 (show (c : ℕ) ≠ 2 * m + 1 by omega)]
      simp
  have hlast : ∀ (j : Fin K.numCrossings) (c : Fin W.size), (c : ℕ) = 2 * j →
      (g.symm.trans K.doubleIndex) c = K.doubleIndex (.inl (j, lastPlace t)) ∧
        W.signs[c] = !t ∧ r c = t := fun j c hc => by
    have hj := j.isLt
    refine ⟨he c _ (hc.trans ?_), by rw [hsign, if_pos (by omega)], ?_⟩
    · exact ((if_neg n₂).trans ((if_neg n₃).trans (if_pos rfl))).symm
    · show (if _ then _ else _) = _
      rw [if_pos (by omega), show (c : ℕ) % 2 = 0 by omega]
      cases t <;> rfl
  have houter : ∀ (j : Fin K.numCrossings) (c : Fin W.size), (c : ℕ) = 2 * m + 2 + 2 * j →
      (g.symm.trans K.doubleIndex) c = K.doubleIndex (.inl (j, outerPlace t)) ∧
        W.signs[c] = t ∧ r c = true := fun j c hc => by
    have hj := j.isLt
    refine ⟨he c _ (hc.trans ?_), by rw [hsign, if_neg (by omega), if_neg (by omega)], ?_⟩
    · exact ((if_neg n₄).trans ((if_neg n₅).trans (if_neg n₆))).symm
    · show (if _ then _ else _) = _
      rw [if_neg (by omega), show (c : ℕ) % 2 = 0 by omega,
        bne_iff_ne.2 (show (c : ℕ) ≠ 2 * m by omega)]
      simp
  have hclasp : ∀ (c : Fin W.size), ((c : ℕ) = 2 * m →
      (g.symm.trans K.doubleIndex) c = K.doubleIndex (.inr 0) ∧ W.signs[c] = false ∧ r c = false) ∧
      ((c : ℕ) = 2 * m + 1 →
      (g.symm.trans K.doubleIndex) c = K.doubleIndex (.inr 1) ∧ W.signs[c] = false ∧ r c = true) :=
    fun c => by
    refine ⟨fun hc => ⟨he c _ hc, by rw [hsign, if_neg (by omega), if_pos (by omega)], ?_⟩,
      fun hc => ⟨he c _ hc, by rw [hsign, if_neg (by omega), if_pos (by omega)], ?_⟩⟩
    · show (if _ then _ else _) = _
      rw [if_neg (by omega), hc]
      simp
    · show (if _ then _ else _) = _
      rw [if_neg (by omega), hc]
      simp
  have hk : ∀ {j : ℕ}, j < m → j < (kinkWord t m).size := fun h => h.trans_eq size_kinkWord.symm
  refine isIso_diagram h (by omega) (K.numFreeCircles_whiteheadDouble true)
    (g.symm.trans K.doubleIndex) r twistWord_self_word
    ((doubleVisit_clasp t m).2.2.2.2.trans (doubleVisit_clasp t m).1.symm) ?_
  refine forall_doubleVisit hm (P := fun v v' => ∀ c c' : Fin W.size, (c : ℕ) = v.1 →
    (c' : ℕ) = v'.1 → (K.whiteheadDouble true).edge ((g.symm.trans K.doubleIndex) c,
      outPort W.signs[c] v.2 + if r c then 2 else 0) = ((g.symm.trans K.doubleIndex) c',
        inPort W.signs[c'] v'.2 + if r c' then 2 else 0)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun c c' hc hc' => edge_eq_of_data ((hclasp c).1 hc) (hfirst ⟨0, hk hm⟩ c' hc') rfl
      (ports_turned t).1.2.1 (edge_firstKink hm ⟨0, hk hm⟩ rfl).1
  · exact fun j hj => ⟨fun c c' hc hc' => edge_eq_of_data (hfirst ⟨j, hk hj⟩ c hc)
        (hinner ⟨j, hk hj⟩ c' hc') (ports_turned t).1.1 ((ports_turned t).2.2 _).2.2.2
        (edge_doubledKink hm ⟨j, hk hj⟩).1,
      fun c c' hc hc' => edge_eq_of_data (hinner ⟨j, hk hj⟩ c hc) (hinner ⟨j, hk hj⟩ c' hc')
        ((ports_turned t).2.2 _).2.2.1 ((ports_turned t).2.2 _).2.2.2
        (edge_doubledKink hm ⟨j, hk hj⟩).2.1,
      fun c c' hc hc' => edge_eq_of_data (hinner ⟨j, hk hj⟩ c hc) (hlast ⟨j, hk hj⟩ c' hc')
        ((ports_turned t).2.2 _).2.2.1 (ports_turned t).2.1.2.1
        (edge_doubledKink hm ⟨j, hk hj⟩).2.2.1⟩
  · exact fun j hj => ⟨fun c c' hc hc' => edge_eq_of_data
        (hlast ⟨j, hk (Nat.lt_of_succ_lt hj)⟩ c hc) (hfirst ⟨j + 1, hk hj⟩ c' hc')
        (ports_turned t).2.1.1 (ports_turned t).1.2.1
        (edge_nextKink hm ⟨j, hk (Nat.lt_of_succ_lt hj)⟩ ⟨j + 1, hk hj⟩ rfl).1,
      fun c c' hc hc' => edge_eq_of_data (houter ⟨j + 1, hk hj⟩ c hc)
        (houter ⟨j, hk (Nat.lt_of_succ_lt hj)⟩ c' hc')
        ((ports_turned t).2.2 _).1 ((ports_turned t).2.2 _).2.1
        (edge_nextKink hm ⟨j, hk (Nat.lt_of_succ_lt hj)⟩ ⟨j + 1, hk hj⟩ rfl).2⟩
  · exact fun j hj => ⟨fun c c' hc hc' => edge_eq_of_data
        (hlast ⟨j, hk (Nat.lt_of_succ_le hj.le)⟩ c hc) ((hclasp c').1 hc')
        (ports_turned t).2.1.1 rfl (edge_lastKink hm ⟨j, hk (Nat.lt_of_succ_le hj.le)⟩ hj).1,
      fun c c' hc hc' => edge_eq_of_data ((hclasp c).2 hc)
        (houter ⟨j, hk (Nat.lt_of_succ_le hj.le)⟩ c' hc') rfl ((ports_turned t).2.2 _).2.1
        (edge_lastKink hm ⟨j, hk (Nat.lt_of_succ_le hj.le)⟩ hj).2⟩
  · exact fun c c' hc hc' => edge_eq_of_data ((hclasp c).1 hc) ((hclasp c').2 hc') rfl rfl
      (K.edge_cap true)
  · exact fun j hj => ⟨fun c c' hc hc' => edge_eq_of_data (houter ⟨j, hk hj⟩ c hc)
        (hfirst ⟨j, hk hj⟩ c' hc') ((ports_turned t).2.2 _).1 (ports_turned t).1.2.2.2
        (edge_doubledKink hm ⟨j, hk hj⟩).2.2.2.1,
      fun c c' hc hc' => edge_eq_of_data (hfirst ⟨j, hk hj⟩ c hc) (hlast ⟨j, hk hj⟩ c' hc')
        (ports_turned t).1.2.2.1 (ports_turned t).2.1.2.2.2
        (edge_doubledKink hm ⟨j, hk hj⟩).2.2.2.2.1,
      fun c c' hc hc' => edge_eq_of_data (hlast ⟨j, hk hj⟩ c hc) (houter ⟨j, hk hj⟩ c' hc')
        (ports_turned t).2.1.2.2.1 ((ports_turned t).2.2 _).2.1
        (edge_doubledKink hm ⟨j, hk hj⟩).2.2.2.2.2⟩
  · exact fun c c' hc hc' => edge_eq_of_data (houter ⟨0, hk hm⟩ c hc) ((hclasp c').2 hc')
      ((ports_turned t).2.2 _).1 rfl (edge_firstKink hm ⟨0, hk hm⟩ rfl).2
  · exact fun c c' hc hc' => edge_eq_of_data ((hclasp c).2 hc) ((hclasp c').1 hc') rfl rfl
      ((congrArg _ (K.edge_cup true).symm).trans (UnorientedDiagram.edge_edge _ _))

end KashaevVolumeConjecture.TwistKnots
