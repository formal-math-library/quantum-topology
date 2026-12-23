import Canon.Other.Proofs.Lemmas.Skein.ChordCalculus.FiniteOverCenter
import Canon.Other.Proofs.Lemmas.Skein.ChordCalculus.Orientation

/-!
# Parallel copies of a crossingless diagram

With a direction chosen on every component, the strands of several copies of a crossingless
diagram are placed side by side in each band, counted from the left of the direction. Each copy is
the diagram with its strands renamed in their order, and no two chords cross.

## Main results

* `Canon.ChordCalculus.IsState.exists_parallel_copies`
* `Canon.ChordCalculus.IsConnected.map_relabel`
-/

namespace Canon.ChordCalculus

variable {β : Type*} {disc : β × Bool → ℕ} {l : List (Port β × Port β)}

/-- Of the two ends of a strand exactly one starts a chord, for a chosen direction. -/
lemma IsState.mem_starts_iff (hl : IsState disc l) {A : Set (Port β)}
    (hA : ∀ p ∈ A, p ∈ ends l) (hmate : ∀ p ∈ ends l, p ∈ A ↔ mate l p ∉ A)
    (hnext : ∀ p ∈ A, partner (mate l p) ∈ A) {p : Port β} (hp : p ∈ ends l) :
    p ∈ A ↔ partner p ∉ A := by
  have hpp : ∀ q : Port β, partner (partner q) = q := fun q => by simp [partner]
  constructor
  · intro hpA hqA
    have hfin : A.Finite := (List.finite_toSet (ends l)).subset hA
    have hinj : Set.InjOn (fun x => partner (mate l x)) A := fun x hx y hy h => by
      have h' : mate l x = mate l y := by
        simpa [hpp] using congrArg partner (h : partner (mate l x) = partner (mate l y))
      rw [← (hl.mate_spec (hA x hx)).2.1, h', (hl.mate_spec (hA y hy)).2.1]
    obtain ⟨x, hx, hxp⟩ := (hfin.injOn_iff_bijOn_of_mapsTo hnext).1 hinj |>.surjOn hpA
    exact (hmate x (hA x hx)).1 hx (by
      rw [← hpp (mate l x), show partner (mate l x) = p from hxp]
      exact hqA)
  · intro hq
    have hq' := hl.partner_mem p hp
    obtain ⟨hm, hmm, -, -⟩ := hl.mate_spec hq'
    have hmA : mate l (partner p) ∈ A := (hmate _ hm).2 (by rw [hmm]; exact hq)
    have h := hnext _ hmA
    rwa [hmm, hpp] at h

/-- A diagram of copies of diagrams without common ends is a diagram. -/
lemma isState_flatten {L : List (List (Port β × Port β))} (hL : ∀ k ∈ L, IsState disc k)
    (hnd : (ends L.flatten).Nodup) : IsState disc L.flatten := by
  refine ⟨hnd, fun p hp => ?_, fun c hc => ?_⟩
  · obtain ⟨c, hc, hpc⟩ := List.mem_flatMap.1 hp
    obtain ⟨k, hk, hck⟩ := List.mem_flatten.1 hc
    obtain ⟨d, hd, hpd⟩ := List.mem_flatMap.1
      ((hL k hk).partner_mem p (List.mem_flatMap.2 ⟨c, hck, hpc⟩))
    exact List.mem_flatMap.2 ⟨d, List.mem_flatten.2 ⟨k, hk, hd⟩, hpd⟩
  · obtain ⟨k, hk, hck⟩ := List.mem_flatten.1 hc
    exact (hL k hk).disc_eq c hck

/-- Any number of parallel copies of a crossingless diagram, each with the strands of the diagram
in their order, make up a crossingless diagram. -/
theorem IsState.exists_parallel_copies {pos : β × Bool → ℕ} (hpos : Function.Injective pos)
    (hl : IsState disc l) (hc : IsCrossingless pos l) (n : ℕ) :
    ∃ f : Fin n → β → ℕ → ℕ, (∀ r b, StrictMono (f r b)) ∧
      IsState disc (List.ofFn fun r => l.map (Prod.map (relabel (f r)) (relabel (f r)))).flatten ∧
      IsCrossingless pos
        (List.ofFn fun r => l.map (Prod.map (relabel (f r)) (relabel (f r)))).flatten := by
  classical
  obtain ⟨A, hA, hmate, hnext⟩ := hl.exists_starts
  let idx : Fin n → β → ℕ → ℕ := fun r b j => if ((b, j), true) ∈ A then r else n - 1 - r
  have hidx : ∀ r b j, idx r b j < n := fun r b j => by
    have := r.2
    simp only [idx]
    split_ifs <;> omega
  let f : Fin n → β → ℕ → ℕ := fun r b j => n * j + idx r b j
  have hlt : ∀ r r' b i j, i < j → f r b i < f r' b j := fun r r' b i j hij => by
    have h₁ := hidx r b i
    have h₂ : n * (i + 1) ≤ n * j := Nat.mul_le_mul_left n hij
    rw [Nat.mul_succ] at h₂
    simp only [f]
    omega
  have hinj : ∀ r r' b i j, f r b i = f r' b j → i = j ∧ r = r' := fun r r' b i j h => by
    obtain rfl : i = j := by
      rcases lt_trichotomy i j with h' | h' | h'
      · exact absurd h (hlt r r' b i j h').ne
      · exact h'
      · exact absurd h (hlt r' r b j i h').ne'
    refine ⟨rfl, Fin.ext ?_⟩
    have := r.2
    have := r'.2
    simp only [f, idx] at h
    split_ifs at h <;> omega
  have hkey : ∀ r r' (p q : Port β), p ≠ q →
      (key pos (relabel (f r) p) < key pos (relabel (f r') q) ↔ key pos p < key pos q) := by
    rintro r r' ⟨⟨b, i⟩, e⟩ ⟨⟨b', j⟩, e'⟩ hne
    simp only [key, relabel, side, Prod.Lex.toLex_lt_toLex]
    refine or_congr Iff.rfl (and_congr_right fun h => ?_)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hpos h)
    have hij : i ≠ j := fun h' => hne (h' ▸ rfl)
    rcases hij.lt_or_gt with h' | h'
    · have := hlt r r' b i j h'
      cases e <;> simp <;> omega
    · have := hlt r' r b j i h'
      cases e <;> simp <;> omega
  -- copies of a port that starts a chord move right to left, the others left to right
  have hstart : ∀ r r' (p : Port β), p ∈ A →
      (key pos (relabel (f r) p) < key pos (relabel (f r') p) ↔ r' < r) := by
    rintro r r' ⟨⟨b, j⟩, e⟩ hp
    have := r.2
    have := r'.2
    simp only [key, relabel, side, Prod.Lex.toLex_lt_toLex, lt_self_iff_false, false_or, true_and,
      f, idx, Fin.lt_def]
    cases e
    · have h' : ((b, j), true) ∉ A := (hl.mem_starts_iff hA hmate hnext (hA _ hp)).1 hp
      simp only [h', if_false, Bool.false_eq_true]
      omega
    · simp only [hp, if_true]
      omega
  have hend : ∀ r r' (p : Port β), p ∈ ends l → p ∉ A →
      (key pos (relabel (f r) p) < key pos (relabel (f r') p) ↔ r < r') := by
    rintro r r' ⟨⟨b, j⟩, e⟩ hp hpA
    have := r.2
    have := r'.2
    simp only [key, relabel, side, Prod.Lex.toLex_lt_toLex, lt_self_iff_false, false_or, true_and,
      f, idx, Fin.lt_def]
    cases e
    · have h' : ((b, j), true) ∈ A := by
        by_contra h
        exact hpA ((hl.mem_starts_iff hA hmate hnext hp).2 h)
      simp only [h', if_true, Bool.false_eq_true, if_false]
      omega
    · simp only [hpA, if_false, if_true]
      omega
  have hmemL : ∀ x ∈ (List.ofFn fun r => l.map (Prod.map (relabel (f r)) (relabel (f r)))).flatten,
      ∃ r, ∃ c ∈ l, Prod.map (relabel (f r)) (relabel (f r)) c = x := fun x hx => by
    obtain ⟨k, hk, hxk⟩ := List.mem_flatten.1 hx
    obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hk
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hxk
    exact ⟨r, c, hc, rfl⟩
  have hmapinj : ∀ r r' (p q : Port β), relabel (f r) p = relabel (f r') q → p = q ∧ r = r' := by
    rintro r r' ⟨⟨b, i⟩, e⟩ ⟨⟨b', j⟩, e'⟩ h
    simp only [relabel, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, h⟩, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := hinj r r' b i j h
    exact ⟨rfl, rfl⟩
  refine ⟨f, fun r b i j => hlt r r b i j, isState_flatten (fun k hk => ?_) ?_, ?_⟩
  · obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hk
    exact (hl.map_relabel fun b => (StrictMono.injective fun i j => hlt r r b i j).injOn).1
  · have e : ends (List.ofFn fun r => l.map (Prod.map (relabel (f r)) (relabel (f r)))).flatten =
        (List.finRange n).flatMap fun r => (ends l).map (relabel (f r)) := by
      rw [List.ofFn_eq_map, ← List.flatMap_def]
      simp [ends, List.flatMap_assoc, List.map_flatMap, List.flatMap_map]
    rw [e, List.nodup_flatMap]
    refine ⟨fun r _ => hl.nodup.map fun p q h => (hmapinj r r p q h).1,
      (List.nodup_finRange n).imp fun {r r'} hne => ?_⟩
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro _ ⟨p, -, rfl⟩ ⟨q, -, h⟩
    exact hne (hmapinj r' r q p h).2.symm
  intro x hx y hy hxy
  obtain ⟨r, c, hcl, rfl⟩ := hmemL x hx
  obtain ⟨r', d, hdl, rfl⟩ := hmemL y hy
  by_cases hcd : c = d
  · subst hcd
    by_cases hr : r = r'
    · subst hr
      exact not_crosses_self _ hxy
    have hrr : ¬((r < r') ↔ (r' < r)) := fun h => by
      rcases lt_or_gt_of_ne hr with h' | h'
      · exact lt_asymm h' (h.1 h')
      · exact lt_asymm h' (h.2 h')
    have hne := fst_ne_snd hl.nodup hcl
    obtain ⟨h₁, h₂⟩ := mem_ends_of_mem hcl
    obtain ⟨m₁, -⟩ := mate_of_mem hl.nodup hcl
    have key₀ : ∀ p q, p ≠ q → p ∈ A → q ∈ ends l → q ∉ A →
        ¬Cross pos (relabel (f r) p, relabel (f r) q) (relabel (f r') p, relabel (f r') q) := by
      intro p q hpq hp hq hqA hX
      simp only [Cross, Crosses, Between, Prod.map_fst, Prod.map_snd, hstart r r' p hp,
        hstart r' r p hp, hend r r' q hq hqA, hend r' r q hq hqA, hkey r r' p q hpq,
        hkey r' r p q hpq, hkey r r' q p hpq.symm, hkey r' r q p hpq.symm] at hX
      have hpq' : key pos p ≠ key pos q := (key_injective hpos).ne hpq
      grind
    by_cases hA₁ : c.1 ∈ A
    · exact key₀ c.1 c.2 hne hA₁ h₂ (m₁ ▸ (hmate _ h₁).1 hA₁) hxy
    · refine key₀ c.2 c.1 hne.symm (by_contra fun h => hA₁ ((hmate _ h₁).2 (by rw [m₁]; exact h)))
        h₁ hA₁ ?_
      rw [cross_flip_left, cross_flip_right]
      exact hxy
  · refine hc c hcl d hdl ?_
    have hne : ∀ p q, (p = c.1 ∨ p = c.2) → (q = d.1 ∨ q = d.2) → p ≠ q := fun p q hp hq h =>
      hcd (eq_of_mem_of_mem hl.nodup hcl hdl hp (h ▸ hq))
    simp only [Cross, Crosses, Between, Prod.map_fst, Prod.map_snd] at hxy ⊢
    rw [hkey r r' c.1 d.1 (hne _ _ (.inl rfl) (.inl rfl)),
      hkey r' r d.1 c.2 (hne _ _ (.inr rfl) (.inl rfl)).symm,
      hkey r r' c.2 d.1 (hne _ _ (.inr rfl) (.inl rfl)),
      hkey r' r d.1 c.1 (hne _ _ (.inl rfl) (.inl rfl)).symm,
      hkey r r' c.1 d.2 (hne _ _ (.inl rfl) (.inr rfl)),
      hkey r' r d.2 c.2 (hne _ _ (.inr rfl) (.inr rfl)).symm,
      hkey r r' c.2 d.2 (hne _ _ (.inr rfl) (.inr rfl)),
      hkey r' r d.2 c.1 (hne _ _ (.inl rfl) (.inr rfl)).symm] at hxy
    exact hxy

/-- Renaming the strands of a connected diagram injectively keeps it connected. -/
lemma IsConnected.map_relabel (hc : IsConnected disc l) {f : β → ℕ → ℕ}
    (hf : ∀ b, Function.Injective (f b)) :
    IsConnected disc (l.map (Prod.map (relabel f) (relabel f))) := by
  have hinj : Function.Injective (relabel f : Port β → Port β) := by
    rintro ⟨⟨b, i⟩, e⟩ ⟨⟨b', j⟩, e'⟩ h
    simp only [relabel, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, h⟩, rfl⟩ := h
    rw [hf b h]
  refine ⟨by simpa using hc.1, fun l' hsub hl' => ?_⟩
  obtain ⟨m, hm, rfl⟩ := List.sublist_map_iff.1 hsub
  have hends : ends (m.map (Prod.map (relabel f) (relabel f))) = (ends m).map (relabel f) := by
    simp [ends, List.map_flatMap, List.flatMap_map]
  have hms : IsState disc m := by
    refine ⟨(List.nodup_map_iff hinj).1 (hends ▸ hl'.nodup), fun p hp => ?_,
      fun c hcm => hl'.disc_eq (Prod.map (relabel f) (relabel f) c)
        (List.mem_map_of_mem hcm)⟩
    have h := hl'.partner_mem (relabel f p) (hends ▸ List.mem_map_of_mem hp)
    rw [hends, show partner (relabel f p) = relabel f (partner p) from rfl,
      List.mem_map_of_injective hinj] at h
    exact h
  rcases hc.2 m hm hms with rfl | rfl <;> simp

end Canon.ChordCalculus
