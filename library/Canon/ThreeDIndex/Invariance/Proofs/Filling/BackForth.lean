/-
The tetrahedra and gluings of a layout with a flip done and undone inserted.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Filling.Quotient

/-!
# A back and forth in a layout

A layout with a flip and its inverse inserted on some two-dimensional cells has, besides the old
tetrahedra, two new flat tetrahedra over each of these cells, glued to each other along the
triangles of the middle stage.  The old ones are glued as before except along the two triangles
of the inserted flip, where the new ones come between.

## Main definitions

* `SpineCalculus.Filling.IsBackForth`: the inserted back and forth.
* `SpineCalculus.Filling.shiftNode`: the old tetrahedra after the insertion.

## Main results

* `SpineCalculus.Filling.IsBackForth.mate_shift`: gluings away from the inserted flip stay.
* `SpineCalculus.Filling.IsBackForth.exists_mate_second`: the second new tetrahedron.
-/

noncomputable section

open Hyperbolic Hyperbolic.SiteCells
open scoped Classical

namespace SpineCalculus.Filling

variable {ι : Type*} [DecidableEq ι]

/-- The layout `L'` is `L` with a flip and its inverse inserted before the flip `p` on the cells
of `Φ`. -/
structure IsBackForth (S : Sites ι) (L L' : Layout ι) (Φ : Finset ι → Prop) (p : ℕ) : Prop where
  tri : L'.tri = L.tri
  below : L'.below = L.below
  above : L'.above = L.above
  len_off : ∀ F, IsTwoCell S F → ¬ Φ F → L'.len F = L.len F
  flip_off : ∀ F, IsTwoCell S F → ¬ Φ F → L'.flip F = L.flip F
  stage_off : ∀ F, IsTwoCell S F → ¬ Φ F → L'.stage F = L.stage F
  le_len : ∀ F, IsTwoCell S F → Φ F → p ≤ L.len F
  len_on : ∀ F, IsTwoCell S F → Φ F → L'.len F = L.len F + 2
  flip_lt : ∀ F, IsTwoCell S F → Φ F → ∀ j < p, L'.flip F j = L.flip F j
  flip_ge : ∀ F, IsTwoCell S F → Φ F → ∀ j, p ≤ j → L'.flip F (j + 2) = L.flip F j
  stage_le : ∀ F, IsTwoCell S F → Φ F → ∀ j ≤ p, L'.stage F j = L.stage F j
  stage_ge : ∀ F, IsTwoCell S F → Φ F → ∀ j, p ≤ j → L'.stage F (j + 2) = L.stage F j
  newPair_back : ∀ F, IsTwoCell S F → Φ F →
    newPair (L'.flip F (p + 1)) = oldPair (L'.flip F p)
  oldPair_back : ∀ F, IsTwoCell S F → Φ F →
    oldPair (L'.flip F (p + 1)) = newPair (L'.flip F p)

/-- The number of a flip after the insertion. -/
def shiftIndex (Φ : Finset ι → Prop) (p : ℕ) (F : Finset ι) (j : ℕ) : ℕ :=
  if Φ F ∧ p ≤ j then j + 2 else j

/-- An old tetrahedron after the insertion. -/
def shiftNode (Φ : Finset ι → Prop) (p : ℕ) : Node ι → Node ι :=
  Sum.map id fun x => (x.1, shiftIndex Φ p x.1 x.2)

variable {Φ : Finset ι → Prop} {p : ℕ} {S : Sites ι} {L L' : Layout ι} {F t : Finset ι}

omit [DecidableEq ι] in
/-- Different tetrahedra stay different. -/
theorem shiftNode_injective : Function.Injective (shiftNode Φ p) := by
  rintro (x | ⟨F, i⟩) (y | ⟨G, j⟩) e <;> simp [shiftNode] at e
  · rw [e]
  · obtain ⟨rfl, e⟩ := e
    unfold shiftIndex at e
    split_ifs at e with h1 h2 h2 <;> simp_all <;> omega

omit [DecidableEq ι] in
/-- A new tetrahedron is no old one. -/
theorem shiftNode_ne (hF : Φ F) {i : ℕ} (hi : p ≤ i) (hi' : i < p + 2) (u : Node ι) :
    shiftNode Φ p u ≠ Sum.inr (F, i) := by
  rcases u with x | ⟨G, j⟩ <;> simp [shiftNode]
  rintro rfl
  unfold shiftIndex
  split_ifs with h <;> simp_all <;> omega

/-- A flip replaces its old triangles, which are all that go, by its new ones, all that come. -/
theorem IsFlipSequence.mem_oldPair_iff {V : Type*} [AddCommGroup V] [Module ℝ V] {w : ι → V}
    {det : V [⋀^Fin 4]→ₗ[ℝ] ℝ} {e : V} {F : Finset ι} {n : ℕ} {q : ℕ → Fin 4 → ι}
    {T : ℕ → Finset (Finset ι)} (h : IsFlipSequence w det e F n q T) {k : ℕ} (hk : k < n)
    {t : Finset ι} :
    (t ∈ oldPair (q k) ↔ t ∈ T k ∧ t ∉ T (k + 1)) ∧
      (t ∈ newPair (q k) ↔ t ∈ T (k + 1) ∧ t ∉ T k) := by
  have hold := (h.isFlip k hk).old_subset
  have heq : t ∈ T (k + 1) ↔ (t ∈ T k ∧ t ∉ oldPair (q k)) ∨ t ∈ newPair (q k) := by
    rw [(h.isFlip k hk).eq_union, Finset.mem_union, Finset.mem_sdiff]
  constructor <;> constructor
  · exact fun ht => ⟨hold ht, fun h' =>
      (heq.1 h').elim (fun h'' => h''.2 ht) fun h'' => (h.mem_newPair hk h'').2 (hold ht)⟩
  · intro ⟨h1, h2⟩
    by_contra h3
    exact h2 (heq.2 (.inl ⟨h1, h3⟩))
  · exact h.mem_newPair hk
  · exact fun ⟨h1, h2⟩ => (heq.1 h1).resolve_left fun h' => h2 h'.1

namespace IsBackForth

variable (hB : IsBackForth S L L' Φ p)

include hB

/-- The old tetrahedra are tetrahedra, with the same vertices and numberings. -/
theorem shift_spec {u : Node ι} (hu : L.IsTet S u) :
    L'.IsTet S (shiftNode Φ p u) ∧ L'.verts (shiftNode Φ p u) = L.verts u ∧
      ∀ v, IsNumbering S L u v → IsNumbering S L' (shiftNode Φ p u) v := by
  rcases u with ⟨A, s⟩ | ⟨F, j⟩
  · exact ⟨⟨hu.1, hB.tri.symm ▸ hu.2⟩, rfl, fun v hv => hv⟩
  obtain ⟨hF, hj⟩ := hu
  obtain ⟨hlt, hflip⟩ : shiftIndex Φ p F j < L'.len F ∧
      L'.flip F (shiftIndex Φ p F j) = L.flip F j := by
    unfold shiftIndex
    by_cases hΦ : Φ F
    · rw [hB.len_on F hF hΦ]
      split_ifs with h
      · exact ⟨by omega, hB.flip_ge F hF hΦ j h.2⟩
      · exact ⟨by omega, hB.flip_lt F hF hΦ j (by simp [hΦ] at h; omega)⟩
    · rw [if_neg fun h => hΦ h.1, hB.len_off F hF hΦ, hB.flip_off F hF hΦ]
      exact ⟨hj, rfl⟩
  refine ⟨⟨hF, hlt⟩, congrArg quadSet hflip, fun v hv => ?_⟩
  show (v = L'.flip F _ ∨ v = L'.flip F _ ∘ Equiv.swap 1 3) ∧
    sideForm S v 3 (siteMean S (L'.below F)) < 0
  rw [hflip, hB.below]
  exact hv

/-- The tetrahedra after the insertion are the old and the new ones. -/
theorem exists_shift_eq {u' : Node ι} (hu : L'.IsTet S u') :
    (∃ u, L.IsTet S u ∧ shiftNode Φ p u = u') ∨
      ∃ F, IsTwoCell S F ∧ Φ F ∧ ∃ i : Fin 2, u' = Sum.inr (F, p + i.1) := by
  rcases u' with ⟨A, s⟩ | ⟨F, j⟩
  · exact .inl ⟨.inl (A, s), ⟨hu.1, hB.tri ▸ hu.2⟩, rfl⟩
  obtain ⟨hF, hj⟩ := hu
  by_cases hΦ : Φ F
  · rw [hB.len_on F hF hΦ] at hj
    have := hB.le_len F hF hΦ
    rcases lt_or_ge j p with h | h
    · exact .inl ⟨.inr (F, j), ⟨hF, by omega⟩, by simp [shiftNode, shiftIndex, h.not_ge]⟩
    rcases lt_or_ge j (p + 2) with h' | h'
    · refine .inr ⟨F, hF, hΦ, ⟨j - p, by omega⟩, ?_⟩
      rw [Nat.add_sub_cancel' h]
    · refine .inl ⟨.inr (F, j - 2), ⟨hF, by omega⟩, ?_⟩
      simp [shiftNode, shiftIndex, hΦ, show p ≤ j - 2 by omega]
      omega
  · exact .inl ⟨.inr (F, j), ⟨hF, hB.len_off F hF hΦ ▸ hj⟩, by simp [shiftNode, shiftIndex, hΦ]⟩

variable (hF : IsTwoCell S F) (hΦ : Φ F)

include hF hΦ

/-- Up to the insertion the owners are the same. -/
theorem owner_le {k : ℕ} (hk : k ≤ p) : owner (L'.flip F) k t = owner (L.flip F) k t := by
  induction k with
  | zero => rfl
  | succ k ih => rw [owner, owner, ih (by omega), hB.flip_lt F hF hΦ k (by omega)]

/-- Just after the insertion. -/
theorem owner_second : owner (L'.flip F) (p + 2) t =
    if t ∈ oldPair (L'.flip F p) then some (p + 1)
    else if t ∈ newPair (L'.flip F p) then some p else owner (L.flip F) p t := by
  rw [owner, owner, hB.newPair_back F hF hΦ, hB.owner_le hF hΦ le_rfl]

/-- After the insertion: an owner of the old layout from there on, or that just after it. -/
theorem owner_ge {k : ℕ} (hk : p ≤ k) :
    (∃ j, p ≤ j ∧ owner (L.flip F) k t = some j ∧ owner (L'.flip F) (k + 2) t = some (j + 2)) ∨
      (owner (L.flip F) k t = owner (L.flip F) p t ∧
        owner (L'.flip F) (k + 2) t = owner (L'.flip F) (p + 2) t) := by
  induction k, hk using Nat.le_induction with
  | base => exact .inr ⟨rfl, rfl⟩
  | succ k hk ih =>
    rw [owner, show owner (L'.flip F) (k + 1 + 2) t =
      if t ∈ newPair (L'.flip F (k + 2)) then some (k + 2) else owner (L'.flip F) (k + 2) t from
        rfl,
      hB.flip_ge F hF hΦ k hk]
    split_ifs
    · exact .inl ⟨k, hk, rfl, rfl⟩
    · exact ih

variable (hL : IsLayout S L) (hL' : IsLayout S L')

include hL hL'

omit hL in
/-- The inserted flip takes away its old triangles and the next brings them back. -/
theorem mem_inserted :
    (t ∈ oldPair (L'.flip F p) ↔ t ∈ L.stage F p ∧ t ∉ L'.stage F (p + 1)) ∧
      (t ∈ newPair (L'.flip F p) ↔ t ∈ L'.stage F (p + 1) ∧ t ∉ L.stage F p) := by
  have := hB.le_len F hF hΦ
  rw [← hB.stage_le F hF hΦ p le_rfl]
  exact (hL'.isFlipSequence hF).mem_oldPair_iff (by rw [hB.len_on F hF hΦ]; omega)

/-- **An old carrier after the insertion is the shifted one, except at the inserted flip.** -/
theorem carrier_ge {k : ℕ} (hk : p ≤ k) (hkn : k ≤ L.len F) (ht : t ∈ L.stage F k) {u : Node ι}
    (hu : L.IsCarrier F k t u) :
    L'.IsCarrier F (k + 2) t (shiftNode Φ p u) ∨
      (t ∈ oldPair (L'.flip F p) ∧ L.IsCarrier F p t u) := by
  rw [Layout.IsCarrier.eq_def] at hu
  rcases hB.owner_ge hF hΦ hk (t := t) with ⟨j, hj, ho, ho'⟩ | ⟨ho, ho'⟩
  · refine .inl ?_
    rw [ho] at hu
    subst hu
    rw [Layout.IsCarrier.eq_def, ho']
    simp [shiftNode, shiftIndex, hΦ, hj]
  rw [ho] at hu
  by_cases hold : t ∈ oldPair (L'.flip F p)
  · exact .inr ⟨hold, by rwa [Layout.IsCarrier.eq_def]⟩
  refine .inl ?_
  have htp : t ∈ L.stage F p := by
    by_contra hn
    obtain ⟨j, hj, hoj⟩ := (hL.isFlipSequence hF).owner_of_notMem hk hkn hn ht
    have := (owner_lt (ho.symm.trans hoj)).1
    omega
  have hnew : t ∉ newPair (L'.flip F p) := fun h => ((hB.mem_inserted hF hΦ hL').2.1 h).2 htp
  rw [Layout.IsCarrier.eq_def, ho', hB.owner_second hF hΦ, if_neg hold, if_neg hnew]
  cases hoj : owner (L.flip F) p t with
  | none =>
    rw [hoj] at hu
    obtain ⟨s, hs, hts, rfl⟩ := hu
    exact ⟨s, hB.below ▸ hB.tri ▸ hs, hts, by simp [shiftNode, hB.below]⟩
  | some j =>
    rw [hoj] at hu
    subst hu
    simp [shiftNode, shiftIndex, (owner_lt hoj).1.not_ge]

omit hL hL' in
/-- An old carrier up to the insertion. -/
theorem carrier_le {k : ℕ} (hk : k ≤ p) {u : Node ι} (hu : L.IsCarrier F k t u) :
    L'.IsCarrier F k t (shiftNode Φ p u) ∧ shiftNode Φ p u = u := by
  rw [Layout.IsCarrier.eq_def] at hu ⊢
  rw [hB.owner_le hF hΦ hk]
  cases ho : owner (L.flip F) k t with
  | none =>
    rw [ho] at hu
    obtain ⟨s, hs, hts, rfl⟩ := hu
    exact ⟨⟨s, hB.below.symm ▸ hB.tri.symm ▸ hs, hts, by simp [shiftNode, hB.below]⟩,
      by simp [shiftNode]⟩
  | some j =>
    rw [ho] at hu
    subst hu
    have := (owner_lt ho).1
    simp [shiftNode, shiftIndex, show ¬ p ≤ j by omega]

omit hL' in
/-- **The first new tetrahedron** is laid on the carriers at the inserted flip. -/
theorem mate_first (ht : t ∈ oldPair (L'.flip F p)) {u : Node ι} (hu : L.IsCarrier F p t u) :
    L.IsTet S u ∧ shiftNode Φ p u = u ∧ L'.Mate S u (Sum.inr (F, p)) t := by
  have := hB.le_len F hF hΦ
  obtain ⟨h1, e⟩ := hB.carrier_le hF hΦ le_rfl hu
  rw [e] at h1
  exact ⟨(hL.carrier_isTet hF this hu).1, e,
    .inl (.lay hF (by rw [hB.len_on F hF hΦ]; omega) ht h1)⟩

omit hL hL' in
/-- The two new tetrahedra are glued along the triangles of the middle stage. -/
theorem mate_middle (ht : t ∈ newPair (L'.flip F p)) :
    L'.Mate S (Sum.inr (F, p)) (Sum.inr (F, p + 1)) t := by
  refine .inl (.lay hF ?_ (hB.oldPair_back F hF hΦ ▸ ht) ?_)
  · have := hB.le_len F hF hΦ
    rw [hB.len_on F hF hΦ]
    omega
  · rw [Layout.IsCarrier.eq_def, show owner (L'.flip F) (p + 1) t = some p from if_pos ht]

/-- **The second new tetrahedron** is glued to what covered the carriers. -/
theorem exists_mate_second (ht : t ∈ oldPair (L'.flip F p)) {u : Node ι}
    (hu : L.IsCarrier F p t u) :
    ∃ w, L.IsTet S w ∧ L.Mate S u w t ∧ L'.Mate S (Sum.inr (F, p + 1)) (shiftNode Φ p w) t := by
  have hpn := hB.le_len F hF hΦ
  have htp : t ∈ L.stage F p := ((hB.mem_inserted hF hΦ hL').1.1 ht).1
  obtain ⟨w, hw, -⟩ := hL.existsUnique_cover hF hpn htp
  have hafter : ∀ {k}, p ≤ k → owner (L.flip F) k t = owner (L.flip F) p t →
      L'.IsCarrier F (k + 2) t (Sum.inr (F, p + 1)) ∧ L.IsCarrier F k t u := by
    intro k hk ho
    refine ⟨?_, by rw [Layout.IsCarrier.eq_def, ho, ← Layout.IsCarrier.eq_def]; exact hu⟩
    rcases hB.owner_ge hF hΦ hk (t := t) with ⟨j, hj, hoj, -⟩ | ⟨-, ho'⟩
    · have := (owner_lt (ho.symm.trans hoj)).1
      omega
    · rw [Layout.IsCarrier.eq_def, ho', hB.owner_second hF hΦ, if_pos ht]
  rcases hw with ⟨k, hk, hkt, hko, rfl⟩ | ⟨hn, hno, s, hs, hts, rfl⟩
  · have hpk : p ≤ k := by
      by_contra! hlt
      exact (hL.isFlipSequence hF).owner_ne hlt hpn hkt htp hko.symm
    obtain ⟨h1, h2⟩ := hafter hpk hko
    refine ⟨Sum.inr (F, k), ⟨hF, hk⟩, .inl (.lay hF hk hkt h2), .inl ?_⟩
    rw [show shiftNode Φ p (Sum.inr (F, k)) = Sum.inr (F, k + 2) by
      simp [shiftNode, shiftIndex, hΦ, hpk]]
    exact .lay hF (by rw [hB.len_on F hF hΦ]; omega) (hB.flip_ge F hF hΦ k hpk ▸ hkt) h1
  · obtain ⟨h1, h2⟩ := hafter hpn hno
    refine ⟨Sum.inl (L.above F, s), ⟨(hL.cells F hF).2.1, hs⟩, .inl (.cap hF hn h2 hs hts), .inl ?_⟩
    have hlen := hB.len_on F hF hΦ
    have := Layout.Glued.cap (L := L') hF
      (by rw [hlen, hB.stage_ge F hF hΦ _ hpn]; exact hn) (hlen.symm ▸ h1)
      (hB.above.symm ▸ hB.tri.symm ▸ hs) hts
    rw [hB.above] at this
    simpa [shiftNode, Layout.above] using this

omit hF hΦ in
/-- An old gluing stays, or is at the inserted flip. -/
theorem glued_shift {u u' : Node ι} (h : L.Glued S u u' t) :
    L'.Glued S (shiftNode Φ p u) (shiftNode Φ p u') t ∨
      ∃ F, IsTwoCell S F ∧ Φ F ∧ t ∈ oldPair (L'.flip F p) ∧ L.IsCarrier F p t u := by
  have off : ∀ {F k u}, IsTwoCell S F → ¬ Φ F → L.IsCarrier F k t u →
      L'.IsCarrier F k t (shiftNode Φ p u) := by
    intro F k u hF hΦ hu
    rw [Layout.IsCarrier.eq_def, hB.flip_off F hF hΦ]
    rw [Layout.IsCarrier.eq_def] at hu
    cases ho : owner (L.flip F) k t with
    | none =>
      rw [ho] at hu
      obtain ⟨s, hs, hts, rfl⟩ := hu
      exact ⟨s, hB.below.symm ▸ hB.tri.symm ▸ hs, hts, by simp [shiftNode, hB.below]⟩
    | some j =>
      rw [ho] at hu
      subst hu
      simp [shiftNode, shiftIndex, hΦ]
  cases h with
  | inner hA hs hs' hne hi h3 =>
    exact .inl (.inner hA (hB.tri.symm ▸ hs) (hB.tri.symm ▸ hs') hne hi h3)
  | @lay F _ k _ hF hk ht hu =>
    by_cases hΦ : Φ F
    · have hn := hB.le_len F hF hΦ
      rcases lt_or_ge k p with hkp | hkp
      · refine .inl ?_
        rw [show shiftNode Φ p (Sum.inr (F, k)) = Sum.inr (F, k) by
          simp [shiftNode, shiftIndex, hkp.not_ge]]
        exact .lay hF (by rw [hB.len_on F hF hΦ]; omega) (hB.flip_lt F hF hΦ k hkp ▸ ht)
          (hB.carrier_le hF hΦ hkp.le hu).1
      · rcases hB.carrier_ge hF hΦ hL hL' hkp hk.le ((hL.isFlip F hF k hk).old_subset ht) hu with
          h1 | h1
        · refine .inl ?_
          rw [show shiftNode Φ p (Sum.inr (F, k)) = Sum.inr (F, k + 2) by
            simp [shiftNode, shiftIndex, hΦ, hkp]]
          exact .lay hF (by rw [hB.len_on F hF hΦ]; omega) (hB.flip_ge F hF hΦ k hkp ▸ ht) h1
        · exact .inr ⟨F, hF, hΦ, h1⟩
    · refine .inl ?_
      rw [show shiftNode Φ p (Sum.inr (F, k)) = Sum.inr (F, k) by
        simp [shiftNode, shiftIndex, hΦ]]
      exact .lay hF (hB.len_off F hF hΦ ▸ hk) (hB.flip_off F hF hΦ ▸ ht) (off hF hΦ hu)
  | @cap F _ s _ hF ht hu hs hts =>
    have hcap : ∀ {v}, t ∈ L'.stage F (L'.len F) → L'.IsCarrier F (L'.len F) t v →
        L'.Glued S v (shiftNode Φ p (Sum.inl (L.above F, s))) t := fun h1 h2 => by
      have := Layout.Glued.cap (L := L') hF h1 h2 (hB.above.symm ▸ hB.tri.symm ▸ hs) hts
      rw [hB.above] at this
      simpa [shiftNode, Layout.above] using this
    by_cases hΦ : Φ F
    · have hn := hB.le_len F hF hΦ
      rcases hB.carrier_ge hF hΦ hL hL' hn le_rfl ht hu with h1 | h1
      · refine .inl (hcap ?_ ?_) <;> rw [hB.len_on F hF hΦ]
        exacts [hB.stage_ge F hF hΦ _ hn ▸ ht, h1]
      · exact .inr ⟨F, hF, hΦ, h1⟩
    · refine .inl (hcap ?_ ?_) <;> rw [hB.len_off F hF hΦ]
      exacts [hB.stage_off F hF hΦ ▸ ht, off hF hΦ hu]

omit hF hΦ in
/-- **Old gluings away from the inserted flip stay.** -/
theorem mate_shift {u u' : Node ι} (h : L.Mate S u u' t)
    (hcut : ∀ F, IsTwoCell S F → Φ F → t ∈ oldPair (L'.flip F p) →
      ¬ L.IsCarrier F p t u ∧ ¬ L.IsCarrier F p t u') :
    L'.Mate S (shiftNode Φ p u) (shiftNode Φ p u') t := by
  rcases h with h | h <;> rcases hB.glued_shift hL hL' h with h' | ⟨F, hF, hΦ, ht, hc⟩
  exacts [.inl h', absurd hc (hcut F hF hΦ ht).1, .inr h', absurd hc (hcut F hF hΦ ht).2]

end IsBackForth

end SpineCalculus.Filling

end
