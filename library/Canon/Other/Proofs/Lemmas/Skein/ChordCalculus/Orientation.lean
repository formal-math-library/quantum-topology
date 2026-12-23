import Canon.Other.Proofs.Lemmas.Skein.ChordCalculus.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Directions of the components of a chord diagram

The other end of the chord at a port and the other end of its strand are two involutions without
fixed points on the ports of a diagram. Following chord and strand alternately runs through each
component, and a direction may be chosen on each component at once: a set of ports at which the
chords start.
-/

namespace Canon.ChordCalculus

variable {β : Type*}

open Classical in
/-- The other end of the chord at a port; a port outside the list is its own mate. -/
noncomputable def mate (l : List (Port β × Port β)) (p : Port β) : Port β :=
  if h : ∃ q, (p, q) ∈ l ∨ (q, p) ∈ l then h.choose else p

variable {disc : β × Bool → ℕ} {l : List (Port β × Port β)}

/-- The two ends of a chord of a list are ports of it. -/
lemma mem_ends_of_mem {α : Type*} {l : List (α × α)} {c : α × α} (h : c ∈ l) :
    c.1 ∈ ends l ∧ c.2 ∈ ends l :=
  ⟨List.mem_flatMap.2 ⟨c, h, by simp⟩, List.mem_flatMap.2 ⟨c, h, by simp⟩⟩

/-- A port belongs to one chord only. -/
lemma eq_of_mem_of_mem {α : Type*} : ∀ {l : List (α × α)}, (ends l).Nodup → ∀ {x y : α × α},
    x ∈ l → y ∈ l → ∀ {p : α}, (p = x.1 ∨ p = x.2) → (p = y.1 ∨ p = y.2) → x = y
  | [], _, _, _, hx, _, _, _, _ => by simp at hx
  | c :: r, h, x, y, hx, hy, p, hp, hq => by
    rw [ends_cons, List.nodup_cons, List.nodup_cons] at h
    simp only [List.mem_cons, not_or] at h
    have out : ∀ z ∈ r, ∀ q, (q = z.1 ∨ q = z.2) → q ≠ c.1 ∧ q ≠ c.2 := by
      rintro z hz q hqz
      have hq' : q ∈ ends r := hqz.elim (fun e => e ▸ (mem_ends_of_mem hz).1)
        fun e => e ▸ (mem_ends_of_mem hz).2
      exact ⟨fun e => h.1.2 (e ▸ hq'), fun e => h.2.1 (e ▸ hq')⟩
    rcases List.mem_cons.1 hx with hx | hx' <;> rcases List.mem_cons.1 hy with hy | hy'
    · rw [hx, hy]
    · subst hx
      exact (hp.elim (out y hy' p hq).1 (out y hy' p hq).2).elim
    · subst hy
      exact (hq.elim (out x hx' p hp).1 (out x hx' p hp).2).elim
    · exact eq_of_mem_of_mem h.2.2 hx' hy' hp hq

/-- The two ends of a chord differ. -/
lemma fst_ne_snd {α : Type*} {l : List (α × α)} (h : (ends l).Nodup) {c : α × α} (hc : c ∈ l) :
    c.1 ≠ c.2 := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hc
  have hn := (List.nodup_append.1 (by simpa using h)).2.1
  exact fun e => (List.nodup_cons.1 hn).1 (e ▸ List.mem_cons_self)

/-- The mate of an end of a chord is its other end. -/
lemma mate_of_mem (hl : (ends l).Nodup) {c : Port β × Port β} (hc : c ∈ l) :
    mate l c.1 = c.2 ∧ mate l c.2 = c.1 := by
  have hne := fst_ne_snd hl hc
  constructor
  · have h : ∃ q, (c.1, q) ∈ l ∨ (q, c.1) ∈ l := ⟨c.2, .inl hc⟩
    rw [mate, dif_pos h]
    rcases h.choose_spec with hq | hq
    · exact congrArg Prod.snd (eq_of_mem_of_mem hl hq hc (.inl rfl) (.inl rfl))
    · exact absurd (congrArg Prod.snd (eq_of_mem_of_mem hl hq hc (.inr rfl) (.inl rfl))) hne
  · have h : ∃ q, (c.2, q) ∈ l ∨ (q, c.2) ∈ l := ⟨c.1, .inr hc⟩
    rw [mate, dif_pos h]
    rcases h.choose_spec with hq | hq
    · exact absurd (congrArg Prod.fst (eq_of_mem_of_mem hl hq hc (.inl rfl) (.inr rfl))) hne.symm
    · exact congrArg Prod.fst (eq_of_mem_of_mem hl hq hc (.inr rfl) (.inr rfl))

/-- A port of a list is an end of a chord with its mate. -/
lemma exists_chord (hl : (ends l).Nodup) {p : Port β} (hp : p ∈ ends l) :
    ∃ c ∈ l, (c = (p, mate l p) ∨ c = (mate l p, p)) := by
  obtain ⟨c, hc, hpc⟩ := List.mem_flatMap.1 hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc
  refine ⟨c, hc, ?_⟩
  rcases hpc with rfl | rfl
  · exact .inl (Prod.ext rfl (mate_of_mem hl hc).1.symm)
  · exact .inr (Prod.ext (mate_of_mem hl hc).2.symm rfl)

/-- The mate is an involution of the ports without fixed points, inside each disc. -/
lemma IsState.mate_spec (hl : IsState disc l) {p : Port β} (hp : p ∈ ends l) :
    mate l p ∈ ends l ∧ mate l (mate l p) = p ∧ mate l p ≠ p ∧
      disc (side (mate l p)) = disc (side p) := by
  obtain ⟨c, hc, h⟩ := exists_chord hl.nodup hp
  have hne := fst_ne_snd hl.nodup hc
  obtain ⟨m₁, m₂⟩ := mate_of_mem hl.nodup hc
  have hd := hl.disc_eq c hc
  obtain ⟨e₁, e₂⟩ := mem_ends_of_mem hc
  rcases h with h | h
  · have h₁ : c.1 = p := congrArg Prod.fst h
    subst h₁
    rw [m₁]
    exact ⟨e₂, m₂, hne.symm, hd.symm⟩
  · have h₁ : c.2 = p := congrArg Prod.snd h
    subst h₁
    rw [m₂]
    exact ⟨e₁, m₁, hne, hd⟩

/-- A direction can be chosen on every component: of the two ends of each chord exactly one starts
it, and the strand after a chord leads to the start of the next. -/
theorem IsState.exists_starts (hl : IsState disc l) : ∃ A : Set (Port β),
    (∀ p ∈ A, p ∈ ends l) ∧ (∀ p ∈ ends l, p ∈ A ↔ mate l p ∉ A) ∧
      ∀ p ∈ A, partner (mate l p) ∈ A := by
  classical
  let S := {p : Port β // p ∈ ends l}
  let c : Equiv.Perm S := (show Function.Involutive (fun p : S =>
      (⟨mate l p, (hl.mate_spec p.2).1⟩ : S)) from
    fun p => Subtype.ext (hl.mate_spec p.2).2.1).toPerm
  let b : Equiv.Perm S := (show Function.Involutive (fun p : S =>
      (⟨partner p.1, hl.partner_mem p.1 p.2⟩ : S)) from
    fun p => Subtype.ext (by simp [partner])).toPerm
  have hc : c * c = 1 := Equiv.ext fun p => Subtype.ext (hl.mate_spec p.2).2.1
  have hb : b * b = 1 := Equiv.ext fun p => Subtype.ext (by simp [b, partner])
  let f : Equiv.Perm S := b * c
  have hcf : ∀ k : ℤ, c * f ^ k = f ^ (-k) * c := by
    intro k
    have hb' : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
    have hc' : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc
    have : SemiconjBy c f f⁻¹ := by
      show c * (b * c) = (b * c)⁻¹ * c
      rw [mul_inv_rev, hb', hc', mul_assoc]
    simpa [SemiconjBy] using this.zpow_right k
  -- the two directions of a component are different cycles
  have hsep : ∀ p, ¬f.SameCycle p (c p) := by
    rintro p ⟨k, hk⟩
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
    · refine (hl.mate_spec ((f ^ m) p).2).2.2.1 (congrArg Subtype.val (?_ : c ((f ^ m) p) = _))
      rw [← Equiv.Perm.mul_apply, hcf, Equiv.Perm.mul_apply, ← hk, ← Equiv.Perm.mul_apply,
        ← zpow_add]
      congr 2; ring
    · have h₁ : c ((f ^ m) p) = f ((f ^ m) p) := by
        rw [← Equiv.Perm.mul_apply, hcf, Equiv.Perm.mul_apply, ← hk, ← Equiv.Perm.mul_apply,
          ← zpow_add, ← Equiv.Perm.mul_apply, ← zpow_one_add]
        congr 2; ring
      have h₂ : b (c ((f ^ m) p)) = c ((f ^ m) p) := h₁.symm
      have := congrArg (fun x : S => x.1.2) h₂
      simp [b, partner] at this
  have hcyc : ∀ {p q}, f.SameCycle p q → f.SameCycle (c p) (c q) := by
    rintro p q ⟨k, rfl⟩
    exact ⟨-k, by rw [← Equiv.Perm.mul_apply, ← hcf, Equiv.Perm.mul_apply]⟩
  let Q := Quotient (Equiv.Perm.SameCycle.setoid f)
  obtain ⟨n, ⟨e⟩⟩ : ∃ n, Nonempty (Q ≃ Fin n) := by
    have : Finite S := List.finite_toSet (ends l) |>.to_subtype
    exact Finite.exists_equiv_fin Q
  let num : S → ℕ := fun p => e (Quotient.mk _ p)
  have hnum : ∀ p q, num p = num q ↔ f.SameCycle p q := fun p q => by
    simp only [num, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq]
    exact Quotient.eq
  refine ⟨{p | ∃ h : p ∈ ends l, num ⟨p, h⟩ < num (c ⟨p, h⟩)}, fun p ⟨h, _⟩ => h, fun p hp => ?_,
    fun p ⟨hp, hlt⟩ => ?_⟩
  · have hcc : c (c ⟨p, hp⟩) = ⟨p, hp⟩ := by
      rw [← Equiv.Perm.mul_apply, hc]; rfl
    have hne : num ⟨p, hp⟩ ≠ num (c ⟨p, hp⟩) := fun h => hsep _ ((hnum _ _).1 h)
    constructor
    · rintro ⟨_, hlt⟩ ⟨hq, hlt'⟩
      change num (c ⟨p, hp⟩) < num (c (c ⟨p, hp⟩)) at hlt'
      rw [hcc] at hlt'
      omega
    · intro hq
      refine ⟨hp, ?_⟩
      by_contra hle
      exact hq ⟨(hl.mate_spec hp).1, show num (c ⟨p, hp⟩) < num (c (c ⟨p, hp⟩)) by
        rw [hcc]; omega⟩
  · refine ⟨hl.partner_mem _ (hl.mate_spec hp).1, ?_⟩
    have h₁ : f.SameCycle ⟨p, hp⟩ (f ⟨p, hp⟩) := Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)
    change num (f ⟨p, hp⟩) < num (c (f ⟨p, hp⟩))
    rw [← (hnum _ _).2 h₁, ← (hnum _ _).2 (hcyc h₁)]
    exact hlt

end Canon.ChordCalculus
