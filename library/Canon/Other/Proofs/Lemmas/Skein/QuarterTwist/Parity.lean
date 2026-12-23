import Canon.Other.Proofs.Lemmas.Combinatorics.NoncrossingMatching
import Canon.Other.Proofs.Lemmas.Manifold.PermOrbits
import Canon.Other.Proofs.Lemmas.Skein.QuarterTwist.Offset
import Mathlib.GroupTheory.Perm.Fin

/-!
# The corrected degree of a crossingless diagram

The chords of a crossingless diagram join ports of different shifted parity, so the ports of
parity zero are starts of a direction of its components. Following a chord and a strand from
start to start is a product of a non-crossing matching and the permutation given by the strands;
their signs show that the corrected degree is twice the number of chords plus that of components.
-/

namespace Canon.ChordCalculus

section Rank

variable {α : Type*} [LinearOrder α] {S : List α} {a b : α}

lemma numBelow_lt_numBelow (ha : a ∈ S) (hab : a < b) : numBelow S a < numBelow S b := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
  have h : ∀ u : List α, numBelow u a ≤ numBelow u b := fun u =>
    List.countP_mono_left fun x _ hx => by simp only [decide_eq_true_eq] at hx ⊢; exact hx.trans hab
  have h' := h t
  have h'' := h s
  simp only [numBelow, List.countP_append, List.countP_cons, lt_self_iff_false, decide_false,
    Bool.false_eq_true, if_false, decide_eq_true_eq, if_pos hab] at h' h'' ⊢
  omega

lemma numBelow_lt_length (ha : a ∈ S) : numBelow S a < S.length := by
  refine lt_of_le_of_ne List.countP_le_length fun h => ?_
  simpa using List.countP_eq_length.1 h a ha

lemma lt_iff_numBelow_lt (ha : a ∈ S) (hb : b ∈ S) : a < b ↔ numBelow S a < numBelow S b := by
  refine ⟨numBelow_lt_numBelow ha, fun h => ?_⟩
  rcases lt_trichotomy a b with h' | h' | h'
  · exact h'
  · exact absurd h (by rw [h']; exact lt_irrefl _)
  · exact absurd h (numBelow_lt_numBelow hb h').not_gt

end Rank

variable {β : Type*} {pos disc : β × Bool → ℕ} {m : List (Port β × Port β)} {c : ℕ → ZMod 2}

/-- The rank of a port among those of a diagram. -/
def portRank (pos : β × Bool → ℕ) (m : List (Port β × Port β)) (p : Port β) : ℕ :=
  numBelow ((ends m).map (key pos)) (key pos p)

lemma portParity_eq (p : Port β) :
    portParity pos disc c (ends m) p = (portRank pos m p : ZMod 2) + c (disc (side p)) := rfl

lemma portRank_lt {p : Port β} (hp : p ∈ ends m) : portRank pos m p < 2 * m.length := by
  rw [← length_ends m, ← List.length_map (as := ends m) (key pos)]
  exact numBelow_lt_length (List.mem_map_of_mem hp)

lemma key_lt_iff_portRank_lt {p q : Port β} (hp : p ∈ ends m) (hq : q ∈ ends m) :
    key pos p < key pos q ↔ portRank pos m p < portRank pos m q :=
  lt_iff_numBelow_lt (List.mem_map_of_mem hp) (List.mem_map_of_mem hq)

lemma portRank_injOn (hpos : Function.Injective pos) {p q : Port β} (hp : p ∈ ends m)
    (hq : q ∈ ends m) (h : portRank pos m p = portRank pos m q) : p = q := by
  refine key_injective hpos (le_antisymm ?_ ?_) <;> refine not_lt.1 fun h' => ?_
  · have := (key_lt_iff_portRank_lt hq hp).1 h'; omega
  · have := (key_lt_iff_portRank_lt hp hq).1 h'; omega

/-- An even number of ports lies in the discs before one, so the ports of ranks `2 i` and
`2 i + 1` share a disc. -/
lemma IsState.disc_eq_of_half (hpos : Function.Injective pos)
    (hmono : ∀ s t, pos s ≤ pos t → disc s ≤ disc t) (hm : IsState disc m) {p q : Port β}
    (hp : p ∈ ends m) (hq : q ∈ ends m) (h : portRank pos m p / 2 = portRank pos m q / 2) :
    disc (side p) = disc (side q) := by
  classical
  wlog hlt : portRank pos m p < portRank pos m q generalizing p q
  · rcases eq_or_lt_of_le (not_lt.1 hlt) with e | e
    · rw [portRank_injOn hpos hq hp e]
    · exact (this hq hp h.symm e).symm
  have hd : ∀ a b : Port β, key pos a ≤ key pos b → disc (side a) ≤ disc (side b) := fun a b hab =>
    hmono _ _ (by simp only [key, Prod.Lex.toLex_le_toLex] at hab; omega)
  refine le_antisymm (hd _ _ ((key_lt_iff_portRank_lt hp hq).2 hlt).le) (not_lt.1 fun hn => ?_)
  set v := disc (side q)
  set B := (ends m).toFinset.filter fun t => disc (side t) < v
  have heven : (B.card : ZMod 2) = 0 := by
    rw [Finset.cast_card]
    refine Finset.sum_involution (fun t _ => mate m t) (fun _ _ => by decide)
      (fun t ht _ => ?_) (fun t ht => ?_) (fun t ht => ?_) <;>
      obtain ⟨h₁, h₂, h₃, h₄⟩ :=
        hm.mate_spec (List.mem_toFinset.1 (Finset.mem_filter.1 ht).1)
    · exact h₃
    · exact Finset.mem_filter.2
        ⟨List.mem_toFinset.2 h₁, h₄ ▸ (Finset.mem_filter.1 ht).2⟩
    · exact h₂
  have hB : B = (ends m).toFinset.filter fun t => key pos t < key pos q := by
    ext t
    simp only [B, Finset.mem_filter, List.mem_toFinset]
    refine and_congr_right fun ht =>
        ⟨fun h' => not_le.1 fun h'' => (hd _ _ h'').not_gt h', fun h' => ?_⟩
    have hle : key pos t ≤ key pos p := by
      refine not_lt.1 fun h'' => ?_
      have := (key_lt_iff_portRank_lt ht hq).1 h'
      have := (key_lt_iff_portRank_lt hp ht).1 h''
      omega
    exact (hd _ _ hle).trans_lt hn
  have hcard : B.card = portRank pos m q := by
    rw [hB, portRank, numBelow, List.countP_map, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (hm.nodup.filter _), List.toFinset_filter]
    congr 1
    ext s
    simp
  rw [hcard, ZMod.natCast_eq_zero_iff_even, Nat.even_iff] at heven
  omega

/-- The ports as pairs of half their rank and their shifted parity. -/
lemma IsState.bijective_half (hpos : Function.Injective pos)
    (hmono : ∀ s t, pos s ≤ pos t → disc s ≤ disc t) (hm : IsState disc m) (c : ℕ → ZMod 2) :
    Function.Bijective fun p : {p // p ∈ ends m} =>
      ((⟨portRank pos m p / 2, by have := portRank_lt (pos := pos) p.2; omega⟩ : Fin m.length),
        portParity pos disc c (ends m) p) := by
  classical
  have : Fintype {p // p ∈ ends m} := Fintype.subtype (ends m).toFinset fun p => List.mem_toFinset
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun p q hpq => Subtype.ext ?_, ?_⟩
  · simp only [Prod.mk.injEq, Fin.mk.injEq, portParity_eq] at hpq
    have hd := hm.disc_eq_of_half hpos hmono p.2 q.2 hpq.1
    have h2 := hpq.2
    rw [hd, add_left_inj, ZMod.natCast_eq_natCast_iff'] at h2
    exact portRank_injOn hpos p.2 q.2 (by omega)
  · rw [Fintype.card_of_subtype (ends m).toFinset fun p => List.mem_toFinset,
      List.toFinset_card_of_nodup hm.nodup, length_ends, Fintype.card_prod, Fintype.card_fin,
      ZMod.card, mul_comm]

/-- Every rank below the number of ports is taken. -/
lemma IsState.exists_portRank_eq (hpos : Function.Injective pos) (hm : IsState disc m) {x : ℕ}
    (hx : x < 2 * m.length) : ∃ p ∈ ends m, portRank pos m p = x := by
  classical
  have hinj : Set.InjOn (portRank pos m) ↑(ends m).toFinset := fun p hp q hq =>
    portRank_injOn hpos (List.mem_toFinset.1 hp) (List.mem_toFinset.1 hq)
  have h : (ends m).toFinset.image (portRank pos m) = Finset.range (2 * m.length) := by
    refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
      exact Finset.mem_range.2 (portRank_lt (List.mem_toFinset.1 hp))
    · rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hm.nodup, length_ends,
        Finset.card_range]
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (h.symm ▸ Finset.mem_range.2 hx)
  exact ⟨p, List.mem_toFinset.1 hp, rfl⟩

/-- The mates of a crossingless diagram form a non-crossing matching of the ranks. -/
theorem IsState.exists_isMatching (hpos : Function.Injective pos) (hm : IsState disc m)
    (hc : IsCrossingless pos m) : ∃ M, NoncrossingMatching.IsMatching m.length M ∧
      ∀ p ∈ ends m, M (portRank pos m p) = portRank pos m (mate m p) := by
  classical
  let M : ℕ → ℕ := fun x => if h : ∃ p ∈ ends m, portRank pos m p = x
    then portRank pos m (mate m h.choose) else x
  have hM : ∀ p ∈ ends m, M (portRank pos m p) = portRank pos m (mate m p) := fun p hp => by
    have h : ∃ q ∈ ends m, portRank pos m q = portRank pos m p := ⟨p, hp, rfl⟩
    simp only [M, dif_pos h]
    rw [portRank_injOn hpos h.choose_spec.1 hp h.choose_spec.2]
  refine ⟨M, ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx y hy hxy hyx => ?_⟩, hM⟩
  all_goals obtain ⟨p, hp, rfl⟩ := hm.exists_portRank_eq hpos hx
  all_goals obtain ⟨h₁, h₂, h₃, -⟩ := hm.mate_spec hp
  · rw [hM p hp]; exact portRank_lt h₁
  · rw [hM p hp, hM _ h₁, h₂]
  · rw [hM p hp]; exact fun e => h₃ (portRank_injOn hpos h₁ hp e)
  · obtain ⟨q, hq, rfl⟩ := hm.exists_portRank_eq hpos hy
    obtain ⟨g₁, g₂, -, -⟩ := hm.mate_spec hq
    rw [hM p hp] at hyx
    rw [hM p hp, hM q hq, ← key_lt_iff_portRank_lt hp g₁, ← key_lt_iff_portRank_lt g₁ h₁]
    rw [← key_lt_iff_portRank_lt hp hq] at hxy
    rw [← key_lt_iff_portRank_lt hq h₁] at hyx
    obtain ⟨x', hx', hxe⟩ := exists_chord hm.nodup hp
    obtain ⟨y', hy', hye⟩ := exists_chord hm.nodup hq
    have hn : Between (key pos p, key pos (mate m p)) (key pos q) ↔
        Between (key pos p, key pos (mate m p)) (key pos (mate m q)) := by
      have := hc x' hx' y' hy'
      rcases hxe with rfl | rfl <;> rcases hye with rfl | rfl <;>
        (try simp only [cross_flip_left, cross_flip_right] at this) <;> exact not_not.1 this
    rcases hn.1 (.inl ⟨hxy, hyx⟩) with h | h
    · exact h
    · exact absurd (h.1.trans h.2) (hxy.trans hyx).not_gt

/-- The two ends of a chord of a crossingless diagram have ranks of different parity. -/
theorem IsState.isAlternating (hpos : Function.Injective pos) (hm : IsState disc m)
    (hc : IsCrossingless pos m) (c : ℕ → ZMod 2) : IsAlternating pos disc c m := by
  intro x hx
  obtain ⟨M, hM, hMp⟩ := hm.exists_isMatching hpos hc
  have h₁ := (mem_ends_of_mem hx).1
  have h := hM.parity (portRank_lt (pos := pos) h₁)
  rw [hMp _ h₁, (mate_of_mem hm.nodup hx).1, ← Nat.odd_iff, ← ZMod.natCast_eq_one_iff_odd,
    Nat.cast_add] at h
  rw [portParity_eq, portParity_eq, hm.disc_eq x hx, add_add_add_comm, CharTwo.add_self_eq_zero,
    add_zero, add_comm, h]

/-- Mates have different shifted parity. -/
lemma IsState.portParity_mate (hpos : Function.Injective pos) (hm : IsState disc m)
    (hc : IsCrossingless pos m) (c : ℕ → ZMod 2) {p : Port β} (hp : p ∈ ends m) :
    portParity pos disc c (ends m) (mate m p) = portParity pos disc c (ends m) p + 1 := by
  obtain ⟨x, hx, h⟩ := exists_chord hm.nodup hp
  have := hm.isAlternating hpos hc c x hx
  rcases h with rfl | rfl <;> revert this <;>
    generalize portParity pos disc c (ends m) (mate m p) = u <;>
    generalize portParity pos disc c (ends m) p = w <;> revert u w <;> decide

/-- An involution of the ports that changes their parity gives a permutation of the halved
ranks. -/
theorem IsState.exists_perm_half (hpos : Function.Injective pos)
    (hmono : ∀ s t, pos s ≤ pos t → disc s ≤ disc t) (hm : IsState disc m) (c : ℕ → ZMod 2)
    (σ : Port β → Port β) (hσ : ∀ p ∈ ends m, σ p ∈ ends m) (hσσ : ∀ p ∈ ends m, σ (σ p) = p)
    (hσc : ∀ p ∈ ends m,
      portParity pos disc c (ends m) (σ p) = portParity pos disc c (ends m) p + 1) (u : ZMod 2) :
    ∃ π : Equiv.Perm (Fin m.length), ∀ p ∈ ends m, portParity pos disc c (ends m) p = u →
      ∀ i : Fin m.length, (i : ℕ) = portRank pos m p / 2 → (π i : ℕ) = portRank pos m (σ p) / 2 :=
          by
  let e := Equiv.ofBijective _ (hm.bijective_half hpos hmono c)
  let s : {p // p ∈ ends m} → {p // p ∈ ends m} := fun p => ⟨σ p, hσ p p.2⟩
  have he : ∀ (i : Fin m.length) (v : ZMod 2),
      (e (s (e.symm (i, v)))).2 = v + 1 := fun i v => by
    have h := congrArg Prod.snd (e.apply_symm_apply (i, v))
    exact (hσc _ (e.symm (i, v)).2).trans (congrArg (· + 1) h)
  have hinv : ∀ (v : ZMod 2) (i : Fin m.length),
      (e (s (e.symm ((e (s (e.symm (i, v)))).1, v + 1)))).1 = i := fun v i => by
    have : e.symm ((e (s (e.symm (i, v)))).1, v + 1) = s (e.symm (i, v)) :=
      e.symm_apply_eq.2 (Prod.ext rfl (he i v).symm)
    rw [this, show s (s (e.symm (i, v))) = e.symm (i, v) from Subtype.ext (hσσ _ (e.symm (i, v)).2),
      e.apply_symm_apply]
  refine ⟨⟨fun i => (e (s (e.symm (i, u)))).1, fun i => (e (s (e.symm (i, u + 1)))).1,
    fun i => hinv u i, fun i => ?_⟩, fun p hp hpu i hi => ?_⟩
  · simpa [add_assoc, CharTwo.add_self_eq_zero] using hinv (u + 1) i
  · have : e.symm (i, u) = ⟨p, hp⟩ := e.symm_apply_eq.2 (Prod.ext (Fin.ext hi) hpu.symm)
    simp only [Equiv.coe_fn_mk, this]
    rfl

/-- Inverting a permutation on an invariant set keeps its sign. -/
lemma sign_eq_of_inv_on {α : Type*} [Fintype α] [DecidableEq α] (π π' : Equiv.Perm α) (P : α → Prop)
    [DecidablePred P] (hP : ∀ i, P (π i) ↔ P i) (hin : ∀ i, P i → π' i = π.symm i)
    (hout : ∀ i, ¬P i → π' i = π i) : Equiv.Perm.sign π' = Equiv.Perm.sign π := by
  set σ := Equiv.Perm.ofSubtype (π.subtypePerm hP)
  have h : π' * (σ * σ) = π := by
    refine Equiv.ext fun i => ?_
    simp only [Equiv.Perm.mul_apply]
    by_cases hi : P i
    · rw [Equiv.Perm.ofSubtype_apply_of_mem (π.subtypePerm hP) hi]
      rw [Equiv.Perm.subtypePerm_apply, Equiv.Perm.ofSubtype_apply_of_mem (π.subtypePerm hP)
        ((hP i).2 hi), Equiv.Perm.subtypePerm_apply, hin _ ((hP _).2 ((hP i).2 hi))]
      exact π.symm_apply_apply _
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem (π.subtypePerm hP) hi,
        Equiv.Perm.ofSubtype_apply_of_not_mem (π.subtypePerm hP) hi, hout i hi]
  rw [← h, map_mul, map_mul, Int.units_mul_self, mul_one]

/-- The ranks of the smaller ends of the matching. -/
lemma IsState.startSum_eq (hpos : Function.Injective pos) (hm : IsState disc m) {M : ℕ → ℕ}
    (hM : ∀ p ∈ ends m, M (portRank pos m p) = portRank pos m (mate m p)) :
    NoncrossingMatching.startSum m.length M = startRank (m.map (Prod.map (key pos) (key pos))) := by
  classical
  have hinj : Set.InjOn (portRank pos m) ↑(ends m).toFinset := fun p hp q hq =>
    portRank_injOn hpos (List.mem_toFinset.1 hp) (List.mem_toFinset.1 hq)
  have h : (ends m).toFinset.image (portRank pos m) = Finset.range (2 * m.length) := by
    ext x
    simp only [Finset.mem_image, List.mem_toFinset, Finset.mem_range]
    exact ⟨fun ⟨p, hp, e⟩ => e ▸ portRank_lt hp, hm.exists_portRank_eq hpos⟩
  rw [NoncrossingMatching.startSum, ← h, Finset.sum_image hinj,
    ← List.sum_toFinset _ hm.nodup |>.symm, sum_map_ends, startRank, List.map_map, ends_map_key]
  refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
  obtain ⟨h₁, h₂⟩ := mem_ends_of_mem hx
  obtain ⟨m₁, m₂⟩ := mate_of_mem hm.nodup hx
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, hM _ h₁, hM _ h₂, m₁, m₂,
    ← key_lt_iff_portRank_lt h₁ h₂, ← key_lt_iff_portRank_lt h₂ h₁]
  rcases lt_or_gt_of_ne ((key_injective hpos).ne (fst_ne_snd hm.nodup hx)) with h' | h'
  · rw [if_pos h', if_neg h'.not_gt, add_zero, min_eq_left h'.le]; rfl
  · rw [if_neg h'.not_gt, if_pos h', zero_add, min_eq_right h'.le]; rfl

/-- The sign of the chords of a crossingless diagram on the starts. -/
theorem IsState.sign_chords (hpos : Function.Injective pos)
    (hmono : ∀ s t, pos s ≤ pos t → disc s ≤ disc t) (hm : IsState disc m)
    (hc : IsCrossingless pos m) (π : Equiv.Perm (Fin m.length))
    (hπ : ∀ p ∈ ends m, portParity pos disc c (ends m) p = 0 → ∀ i : Fin m.length,
      (i : ℕ) = portRank pos m p / 2 → (π i : ℕ) = portRank pos m (mate m p) / 2) :
    Equiv.Perm.sign π = (-1) ^ startRank (m.map (Prod.map (key pos) (key pos))) := by
  obtain ⟨M, hM, hMp⟩ := hm.exists_isMatching hpos hc
  obtain ⟨π₀, h₀⟩ := hm.exists_perm_half hpos hmono 0 (mate m) (fun p hp => (hm.mate_spec hp).1)
    (fun p hp => (hm.mate_spec hp).2.1) (fun p hp => hm.portParity_mate hpos hc 0 hp) 0
  -- the port of even rank in a place
  choose q hq hqr using fun i : Fin m.length =>
    hm.exists_portRank_eq (pos := pos) hpos (show 2 * (i : ℕ) < 2 * m.length by omega)
  have hπ₀ : ∀ i, (π₀ i : ℕ) = M (2 * i) / 2 := fun i => by
    rw [h₀ _ (hq i) (by rw [portParity_eq, hqr]; simp [CharTwo.two_eq_zero (R := ZMod 2)]) i
      (by rw [hqr]; omega), ← hMp _ (hq i), hqr]
  have key₀ : ∀ i, disc (side (q (π₀ i))) = disc (side (q i)) := fun i => by
    obtain ⟨g₁, -, -, g₄⟩ := hm.mate_spec (hq i)
    rw [← g₄]
    refine hm.disc_eq_of_half hpos hmono (hq _) g₁ ?_
    rw [hqr, ← hMp _ (hq i), hqr, hπ₀]
    omega
  rw [sign_eq_of_inv_on π₀ π (fun i => c (disc (side (q i))) = 1) (fun i => by rw [key₀])
    (fun i hi => ?_) (fun i hi => ?_), hM.sign_eq π₀ hπ₀, hm.startSum_eq hpos hMp]
  · obtain ⟨p, hp, hpr⟩ := hm.exists_portRank_eq (pos := pos) hpos
      (show 2 * (i : ℕ) + 1 < 2 * m.length by omega)
    have hd : disc (side p) = disc (side (q i)) :=
      hm.disc_eq_of_half hpos hmono hp (hq i) (by rw [hpr, hqr]; omega)
    have hπi := hπ p hp
        (by rw [portParity_eq, hpr, hd, hi]; simp [CharTwo.two_eq_zero (R := ZMod 2),
      CharTwo.add_self_eq_zero]) i (by rw [hpr]; omega)
    set j := π i
    obtain ⟨g₁, g₂, -, -⟩ := hm.mate_spec hp
    have hpar := hM.parity (show 2 * (i : ℕ) + 1 < 2 * m.length by omega)
    rw [← hpr, hMp p hp, hpr] at hpar
    have hj : q j = mate m p := portRank_injOn hpos (hq j) g₁ (by rw [hqr]; omega)
    rw [Equiv.eq_symm_apply]
    refine Fin.ext ?_
    rw [h₀ _ (hq j) (by rw [portParity_eq, hqr]; simp [CharTwo.two_eq_zero (R := ZMod 2)]) j
      (by rw [hqr]; omega), hj, g₂, hpr]
    omega
  · have hci : c (disc (side (q i))) = 0 := by
      revert hi; generalize c (disc (side (q i))) = u; revert u; decide
    exact Fin.ext
        ((hπ _ (hq i) (by rw [portParity_eq, hqr, hci]; simp [CharTwo.two_eq_zero (R := ZMod 2)])
      i (by rw [hqr]; omega)).trans ((congrArg (· / 2) (by rw [← hMp _ (hq i), hqr])).trans
      (hπ₀ i).symm))

/-- The sum over the ordered pairs of a set of a function antisymmetric modulo two. -/
lemma sum_sum_eq_zero {α : Type*} (F : Finset α) (H : α → α → ZMod 2) (hd : ∀ r ∈ F, H r r = 0)
    (hs : ∀ r ∈ F, ∀ r' ∈ F, H r r' + H r' r = 0) : ∑ r ∈ F, ∑ r' ∈ F, H r r' = 0 := by
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun x _ => x.swap) (fun x hx => ?_) (fun x hx hne e => ?_)
    (fun x hx => ?_) (fun x _ => x.swap_swap)
  · rw [Finset.mem_product] at hx; exact hs _ hx.1 _ hx.2
  · rw [Finset.mem_product] at hx
    have := congrArg Prod.fst e
    exact hne (by rw [show x.2 = x.1 from this]; exact hd _ hx.1)
  · rw [Finset.mem_product] at hx ⊢; exact hx.symm

/-- The sign of the strands of a crossingless diagram. -/
theorem IsState.sign_strands (hpos : Function.Injective pos)
    (hmono : ∀ s t, pos s ≤ pos t → disc s ≤ disc t) (hm : IsState disc m)
    (hc : IsCrossingless pos m) (hoff : IsOffset pos disc c (ends m))
    (π : Equiv.Perm (Fin m.length))
    (hπ : ∀ p ∈ ends m, portParity pos disc c (ends m) p = 1 → ∀ i : Fin m.length,
      (i : ℕ) = portRank pos m p / 2 → (π i : ℕ) = portRank pos m (partner p) / 2) :
    Equiv.Perm.sign π = (-1) ^ (offsetShift pos disc c m).val := by
  classical
  set qp := portParity pos disc c (ends m) with hqp
  set F := firstEnds m
  have hF : ∀ r ∈ F, r ∈ ends m ∧ r.2 = false := fun r hr => by
    simpa [F, firstEnds_eq] using hr
  let a : Port β → Port β := fun r => if qp r = 0 then r else partner r
  let b : Port β → Port β := fun r => if qp r = 0 then partner r else r
  have hflip : ∀ r ∈ ends m, qp (partner r) = qp r + 1 := fun r hr => by
    have := hoff.mem r hr
    revert this
    change qp r + qp (partner r) = 1 → _
    generalize qp r = u, qp (partner r) = w; revert u w; decide
  have ha : ∀ r ∈ F, (a r ∈ ends m ∧ qp (a r) = 0) ∧ (b r ∈ ends m ∧ qp (b r) = 1) ∧
      partner (b r) = a r := fun r hr => by
    have h := hflip r (hF r hr).1
    have hmem := hm.partner_mem r (hF r hr).1
    by_cases h0 : qp r = 0
    · simp [a, b, h0, h, hmem, (hF r hr).1, partner_partner]
    · have h1 : qp r = 1 := by revert h0; generalize qp r = u; revert u; decide
      simp [a, b, h1, h, hmem, (hF r hr).1, CharTwo.add_self_eq_zero]
  have hrk : ∀ r ∈ F, portRank pos m (b r) / 2 < m.length := fun r hr => by
    have := portRank_lt (pos := pos) (ha r hr).2.1.1; omega
  have hhalf : ∀ {p p'}, p ∈ ends m → p' ∈ ends m → qp p = qp p' →
      (portRank pos m p / 2 < portRank pos m p' / 2 ↔ key pos p < key pos p') := by
    intro p p' hp hp' he
    rw [key_lt_iff_portRank_lt hp hp']
    refine ⟨fun h => by omega, fun h => lt_of_le_of_ne (Nat.div_le_div_right h.le) fun e => ?_⟩
    have := congrArg Subtype.val ((hm.bijective_half hpos hmono c).1
      (a₁ := ⟨p, hp⟩) (a₂ := ⟨p', hp'⟩) (Prod.ext (Fin.ext e) he))
    rw [show p = p' from this] at h
    exact lt_irrefl _ h
  -- the strands are the places
  let j : F → Fin m.length := fun r => ⟨portRank pos m (b r) / 2, hrk r r.2⟩
  have hj : Function.Bijective j := by
    refine ⟨fun r r' e => Subtype.ext ?_, fun i => ?_⟩
    · obtain ⟨h₁, h₂⟩ := (ha r r.2).2.1
      obtain ⟨h₁', h₂'⟩ := (ha r' r'.2).2.1
      have e' : b r = b r' := congrArg Subtype.val ((hm.bijective_half hpos hmono c).1
        (a₁ := ⟨_, h₁⟩) (a₂ := ⟨_, h₁'⟩) (Prod.ext e (h₂.trans h₂'.symm)))
      have hside : ∀ s : F, (b s).1 = (s : Port β).1 := fun s => by
        simp only [b]; split_ifs <;> rfl
      exact Prod.ext (by rw [← hside r, ← hside r', e']) ((hF r r.2).2.trans (hF r' r'.2).2.symm)
    · obtain ⟨⟨p, hp⟩, he⟩ := (hm.bijective_half hpos hmono c).2 (i, 1)
      simp only [Prod.mk.injEq] at he
      refine ⟨⟨if p.2 = false then p else partner p, ?_⟩, ?_⟩
      · simp only [F, firstEnds_eq, Finset.mem_filter, List.mem_toFinset]
        split_ifs with h
        · exact ⟨hp, h⟩
        · exact ⟨hm.partner_mem p hp, by simpa [partner] using h⟩
      · refine Fin.ext ?_
        rw [← he.1]
        have h1 : qp p = 1 := he.2
        have h0 : qp (partner p) = 0 := by rw [hflip p hp, h1, CharTwo.add_self_eq_zero]
        simp only [j, b]
        by_cases h : p.2 = false <;> simp [h, h1, h0, partner_partner]
  have hπj : ∀ r : F, (π (j r) : ℕ) = portRank pos m (a r) / 2 := fun r => by
    obtain ⟨-, ⟨h₁, h₂⟩, h₃⟩ := ha r r.2
    rw [hπ _ h₁ h₂ (j r) rfl, h₃]
  -- inversions
  have hsign : Equiv.Perm.sign π = (-1) ^ (∑ i, ∑ i', if i' < i ∧ π i < π i' then 1 else 0 : ℕ) :=
      by
    rw [Equiv.Perm.sign_eq_prod_prod_Iio, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_subset_one_on_sdiff (Finset.subset_univ _) (fun i' hi' => ?_)
        (fun i' hi' => ?_)
    · simp at hi'; simp [hi']
    · simp at hi'
      rcases lt_or_gt_of_ne (π.injective.ne hi'.ne) with h | h <;> simp [hi', h, h.not_gt]
  have hpow : ∀ N : ℕ, (-1 : ℤˣ) ^ N = (-1) ^ (N : ZMod 2).val := fun N => by
    rw [ZMod.val_natCast, ← Int.units_pow_eq_pow_mod_two]
  rw [hsign, hpow]
  congr 2
  push_cast
  let e := Equiv.ofBijective j hj
  rw [← e.sum_comp, Finset.univ_eq_attach]
  simp only [← e.sum_comp (fun i' => if i' < _ ∧ π _ < π i' then (1 : ZMod 2) else 0),
    Finset.univ_eq_attach]
  have hcmp : ∀ r r' : F, (j r' < j r ∧ π (j r) < π (j r')) ↔
      (key pos (a r) < key pos (a r') ∧ key pos (b r') < key pos (b r)) := fun r r' => by
    rw [Fin.lt_def, Fin.lt_def, hπj, hπj]
    simp only [j]
    rw [hhalf (ha r' r'.2).2.1.1 (ha r r.2).2.1.1 ((ha r' r'.2).2.1.2.trans (ha r r.2).2.1.2.symm),
      hhalf (ha r r.2).1.1 (ha r' r'.2).1.1 ((ha r r.2).1.2.trans (ha r' r'.2).1.2.symm), and_comm]
  simp only [e, Equiv.ofBijective_apply, hcmp]
  rw [Finset.sum_attach F (fun r => ∑ r' ∈ F.attach,
    if key pos (a r) < key pos (a r') ∧ key pos (b r') < key pos (b r) then (1 : ZMod 2) else 0)]
  rw [Finset.sum_congr rfl fun r _ => Finset.sum_attach F
    (fun r' => if key pos (a r) < key pos (a r') ∧ key pos (b r') < key pos (b r) then (1 : ZMod 2)
        else 0)]
  -- compare with the strands read from their first ends
  let w : Port β → Port β → ZMod 2 := fun s t => if key pos s < key pos t then 1 else 0
  let G : Port β → Port β → ZMod 2 := fun r r' => qp r *
    (w r' r + w (partner r') r + (w r' (partner r) + w (partner r') (partner r)) +
      if r = r' then 1 else 0)
  have hrank : ∀ s, ∑ r' ∈ F, (w r' s + w (partner r') s) = (portRank pos m s : ZMod 2) := fun s =>
      by
    rw [← hm.sum_ports fun t => w t s, portRank, numBelow, List.countP_map,
      List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hm.nodup.filter _),
      List.toFinset_filter, Finset.sum_boole]
    congr 2
    ext t
    simp
  have hG : ∀ r ∈ F, ∑ r' ∈ F, G r r' =
      qp r * (c (disc (side r)) + c (disc (side (partner r)))) := fun r hr => by
    simp only [G, ← Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, hrank, hrank, Finset.sum_ite_eq, if_pos
        hr]
    have := hoff.mem r (hF r hr).1
    rw [portParity_eq, portParity_eq] at this
    revert this
    generalize (portRank pos m r : ZMod 2) = u, (portRank pos m (partner r) : ZMod 2) = v,
      c (disc (side r)) = s, c (disc (side (partner r))) = t
    revert u v s t; decide
  have hdiag : ∀ s : Port β, w s s = 0 := fun s => if_neg (lt_irrefl _)
  have hzero : ∑ r ∈ F, ∑ r' ∈ F,
      ((if key pos (a r) < key pos (a r') ∧ key pos (b r') < key pos (b r) then (1 : ZMod 2) else 0)
          +
        (if key pos r < key pos r' ∧ key pos (partner r') < key pos (partner r) then 1 else 0) +
          G r r') = 0 := by
    refine sum_sum_eq_zero F _ (fun r hr => ?_) fun r hr r' hr' => ?_
    · rcases lt_or_gt_of_ne ((key_injective hpos).ne (show r ≠ partner r from fun e => by
        simpa [partner] using congrArg Prod.snd e)) with h | h <;>
        simp [G, w, h, h.not_gt, CharTwo.add_self_eq_zero]
    · by_cases e : r = r'
      · subst e; exact CharTwo.add_self_eq_zero _
      have hne : ∀ {s t : Port β}, s.1 ≠ t.1 → key pos s ≠ key pos t := fun h e =>
        h (congrArg Prod.fst (key_injective hpos e))
      have h1 : r.1 ≠ r'.1 := fun h => e (Prod.ext h ((hF r hr).2.trans (hF r' hr').2.symm))
      have n1 := hne (s := r) (t := r') h1
      have n2 := hne (s := partner r) (t := r') h1
      have n3 := hne (s := r) (t := partner r') h1
      have n4 := hne (s := partner r) (t := partner r') h1
      have bit : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
      simp only [G, w, a, b, if_neg e, if_neg (Ne.symm e), add_zero]
      rcases bit (qp r) with hu | hu <;> rcases bit (qp r') with hu' | hu' <;>
        simp only [hu, hu', if_true, one_ne_zero, if_false, zero_mul, one_mul, add_zero] <;>
        rcases lt_or_gt_of_ne n1 with a₁ | a₁ <;> rcases lt_or_gt_of_ne n2 with a₂ | a₂ <;>
          rcases lt_or_gt_of_ne n3 with a₃ | a₃ <;> rcases lt_or_gt_of_ne n4 with a₄ | a₄ <;>
          simp [a₁, a₁.not_gt, a₂, a₂.not_gt, a₃, a₃.not_gt, a₄, a₄.not_gt] <;> decide
  simp only [Finset.sum_add_distrib, Finset.sum_congr rfl hG] at hzero
  have hchord : ∑ r ∈ F, (qp r * c (disc (side r)) + qp (partner r) * c (disc (side (partner r)))) =
      (m.map fun x => c (disc (side x.1))).sum := by
    rw [← hm.sum_ports fun t => qp t * c (disc (side t)), ← List.sum_toFinset _ hm.nodup |>.symm,
      sum_map_ends]
    refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
    rw [← hm.disc_eq x hx, ← add_mul, hqp, hm.isAlternating hpos hc c x hx, one_mul]
  rw [offsetShift, ← hchord, strandInversions, show firstEnds m = F from rfl]
  have hp : ∀ r ∈ F, qp (partner r) * c (disc (side (partner r))) =
      qp r * c (disc (side (partner r))) + c (disc (side (partner r))) := fun r hr => by
    rw [hflip r (hF r hr).1, add_mul, one_mul]
  simp only [Finset.sum_add_distrib, Finset.sum_congr rfl hp, mul_add] at hzero ⊢
  linear_combination (norm := (ring_nf; simp [CharTwo.two_eq_zero (R := ZMod 2)])) hzero

/-- The corrected degree of a crossingless diagram is twice the number of chords and of its
components, the components being the orbits of the starts. -/
theorem IsState.offsetDegree_eq (hpos : Function.Injective pos)
    (hmono : ∀ s t, pos s ≤ pos t → disc s ≤ disc t) (hm : IsState disc m)
    (hc : IsCrossingless pos m) (hoff : IsOffset pos disc c (ends m))
    (f : Equiv.Perm {p // p ∈ ends m ∧ portParity pos disc c (ends m) p = 0})
    (hf : ∀ p, (f p : Port β) = partner (mate m p)) :
    offsetDegree pos disc c m = doubleParity
      ((m.length + Nat.card (Quotient (Equiv.Perm.SameCycle.setoid f)) : ℕ) : ZMod 2) := by
  classical
  have : Fintype {p // p ∈ ends m ∧ portParity pos disc c (ends m) p = 0} :=
    Fintype.subtype ((ends m).toFinset.filter fun p => portParity pos disc c (ends m) p = 0)
      fun p => by simp
  have hcross : crossingSignSum (m.map (Prod.map (key pos) (key pos))) = 0 := by
    suffices ∀ l : List (Port β × Port β), (∀ x ∈ l, ∀ y ∈ l, ¬Cross pos x y) →
        crossingSignSum (l.map (Prod.map (key pos) (key pos))) = 0 from this m hc
    intro l hl
    induction l with
    | nil => rfl
    | cons x r ih =>
      simp only [List.map_cons, crossingSignSum, List.map_map]
      rw [List.sum_eq_zero, zero_add, ih fun y hy z hz => hl y (by simp [hy]) z (by simp [hz])]
      intro y hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact chordSign_eq_zero (hl x (by simp) z (by simp [hz]))
  have hflip : ∀ p ∈ ends m, portParity pos disc c (ends m) (partner p) =
      portParity pos disc c (ends m) p + 1 := fun p hp => by
    have := hoff.mem p hp
    revert this
    generalize portParity pos disc c (ends m) p = u, portParity pos disc c (ends m) (partner p) = w
    revert u w; decide
  obtain ⟨π₁, h₁⟩ := hm.exists_perm_half hpos hmono c (mate m) (fun p hp => (hm.mate_spec hp).1)
    (fun p hp => (hm.mate_spec hp).2.1) (fun p hp => hm.portParity_mate hpos hc c hp) 0
  obtain ⟨π₂, h₂⟩ := hm.exists_perm_half hpos hmono c partner hm.partner_mem
    (fun p _ => partner_partner p) hflip 1
  have hb := hm.bijective_half hpos hmono c
  let e : {p // p ∈ ends m ∧ portParity pos disc c (ends m) p = 0} ≃ Fin m.length :=
    Equiv.ofBijective (fun p => ⟨portRank pos m p / 2, by
      have := portRank_lt (pos := pos) p.2.1; omega⟩)
      ⟨fun p q h => Subtype.ext (congrArg (fun x : {p // p ∈ ends m} => x.1)
          (hb.1 (a₁ := ⟨p.1, p.2.1⟩) (a₂ := ⟨q.1, q.2.1⟩)
        (Prod.ext h (p.2.2.trans q.2.2.symm)))),
      fun i => by
        obtain ⟨⟨p, hp⟩, he⟩ := hb.2 (i, 0)
        simp only [Prod.mk.injEq] at he
        exact ⟨⟨p, hp, he.2⟩, he.1⟩⟩
  have hconj : Equiv.permCongr e f = π₂ * π₁ := by
    refine Equiv.ext fun i => ?_
    rw [Equiv.permCongr_apply, Equiv.Perm.mul_apply]
    obtain ⟨p, rfl⟩ := e.surjective i
    rw [e.symm_apply_apply]
    refine Fin.ext ?_
    have hi := h₁ p.1 p.2.1 p.2.2 (e p) rfl
    obtain ⟨g₁, -, -, -⟩ := hm.mate_spec p.2.1
    rw [h₂ _ g₁ (by rw [hm.portParity_mate hpos hc c p.2.1, p.2.2, zero_add]) _ hi, ← hf p]
    rfl
  have hs := congrArg Equiv.Perm.sign hconj
  rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_eq_neg_one_pow_card_quotient, map_mul,
    hm.sign_chords hpos hmono hc π₁ h₁, hm.sign_strands hpos hmono hc hoff π₂ h₂,
    Fintype.card_congr e, Fintype.card_fin, ← pow_add] at hs
  have hpar : ∀ M N : ℕ, (-1 : ℤˣ) ^ M = (-1) ^ N → (M : ZMod 2) = N := fun M N h => by
    rw [ZMod.natCast_eq_natCast_iff', Int.units_pow_eq_pow_mod_two,
      Int.units_pow_eq_pow_mod_two _ N] at *
    rcases Nat.mod_two_eq_zero_or_one M with hM | hM <;>
      rcases Nat.mod_two_eq_zero_or_one N with hN | hN <;> rw [hM, hN] at h ⊢ <;> simp at h ⊢
  rw [offsetDegree, twistDegree, hcross, zero_add, ← doubleParity_natCast, ← map_add, hpar _ _ hs,
    Nat.cast_add, ZMod.natCast_zmod_val, add_comm]

end Canon.ChordCalculus
