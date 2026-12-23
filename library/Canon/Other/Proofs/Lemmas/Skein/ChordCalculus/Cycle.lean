import Canon.Other.Proofs.Lemmas.Skein.ChordCalculus.FiniteOverCenter
import Canon.Other.Proofs.Lemmas.Skein.ChordCalculus.Orientation

/-!
# A connected chord diagram runs through its chords in one cycle

With a direction chosen on every component, following a chord and then a strand permutes the
ports at which chords start. For a connected diagram this is a single cycle.
-/

namespace Canon.ChordCalculus

open Function

variable {β : Type*} {disc : β × Bool → ℕ} {l : List (Port β × Port β)}

/-- In a connected diagram every start of a chord is reached from every other by following chords
and strands in the chosen directions. -/
theorem IsConnected.exists_iterate_eq (hc : IsConnected disc l) (hl : IsState disc l)
    {A : Set (Port β)} (hA : ∀ p ∈ A, p ∈ ends l) (hmate : ∀ p ∈ ends l, p ∈ A ↔ mate l p ∉ A)
    (hnext : ∀ p ∈ A, partner (mate l p) ∈ A) {p q : Port β} (hp : p ∈ A) (hq : q ∈ A) :
    ∃ n : ℕ, (fun x => partner (mate l x))^[n] p = q := by
  classical
  set f : Port β → Port β := fun x => partner (mate l x) with hf
  have hfA : ∀ n, f^[n] p ∈ A := fun n => by
    induction n with
    | zero => exact hp
    | succ n ih => rw [iterate_succ_apply']; exact hnext _ ih
  have hfinj : ∀ x ∈ A, ∀ y ∈ A, f x = f y → x = y := fun x hx y hy h => by
    have h' : mate l x = mate l y := by
      simpa [hf, partner, Prod.ext_iff] using h
    rw [← (hl.mate_spec (hA x hx)).2.1, h', (hl.mate_spec (hA y hy)).2.1]
  obtain ⟨m, hm, hper⟩ : ∃ m, 0 < m ∧ f^[m] p = p := by
    have hfin : (A : Set (Port β)).Finite := (List.finite_toSet (ends l)).subset hA
    obtain ⟨i, -, j, -, hij, he⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo
        (f := fun n : ℕ => f^[n] p)
      (fun n _ => hfA n) hfin
    have key : ∀ i j : ℕ, i < j → f^[i] p = f^[j] p → f^[j - i] p = p := by
      intro i
      induction i with
      | zero => intro j _ h; simpa using h.symm
      | succ i ih =>
        intro j hij h
        obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [iterate_succ_apply', iterate_succ_apply'] at h
        rw [Nat.add_sub_add_right]
        exact ih j (by omega) (hfinj _ (hfA i) _ (hfA j) h)
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨j - i, by omega, key i j h he⟩
    · exact ⟨i - j, by omega, key j i h he.symm⟩
  set O : Set (Port β) := Set.range fun n => f^[n] p
  set S : Set (Port β) := O ∪ mate l '' O
  have hS : ∀ c ∈ l, (c.1 ∈ S ↔ c.2 ∈ S) := fun c hcm => by
    have swap : ∀ x ∈ ends l, x ∈ S → mate l x ∈ S := by
      rintro x hx (h | ⟨y, hy, rfl⟩)
      · exact Or.inr ⟨x, h, rfl⟩
      · refine Or.inl ?_
        obtain ⟨n, rfl⟩ := hy
        rw [(hl.mate_spec (hA _ (hfA n))).2.1]
        exact ⟨n, rfl⟩
    obtain ⟨h1, h2⟩ := mate_of_mem hl.nodup hcm
    obtain ⟨e1, e2⟩ := mem_ends_of_mem hcm
    exact ⟨fun h => h1 ▸ swap _ e1 h, fun h => h2 ▸ swap _ e2 h⟩
  have hSp : ∀ x ∈ S, partner x ∈ S := by
    rintro x (⟨n, rfl⟩ | ⟨y, ⟨n, rfl⟩, rfl⟩)
    · refine Or.inr ⟨_, ⟨n + (m - 1), rfl⟩, ?_⟩
      have : f (f^[n + (m - 1)] p) = f^[n] p := by
        rw [← iterate_succ_apply' f, show (n + (m - 1)).succ = n + m
            by omega, iterate_add_apply, hper]
      show mate l (f^[n + (m - 1)] p) = partner (f^[n] p)
      rw [← this]
      simp only [hf, partner, Bool.not_not]
    · exact Or.inl ⟨n + 1, iterate_succ_apply' f n p⟩
  set l' := l.filter fun c => decide (c.1 ∈ S)
  have hsub : List.Sublist l' l := List.filter_sublist
  have hends : ∀ x, x ∈ ends l' ↔ x ∈ ends l ∧ x ∈ S := fun x => by
    constructor
    · intro h
      obtain ⟨c, hcm, hx⟩ := List.mem_flatMap.1 h
      obtain ⟨hcl, hcS⟩ := List.mem_filter.1 hcm
      rw [decide_eq_true_eq] at hcS
      obtain ⟨e1, e2⟩ := mem_ends_of_mem hcl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      exacts [⟨e1, hcS⟩, ⟨e2, (hS c hcl).1 hcS⟩]
    · rintro ⟨h, hxS⟩
      obtain ⟨c, hcm, hx⟩ := List.mem_flatMap.1 h
      refine List.mem_flatMap.2 ⟨c, List.mem_filter.2 ⟨hcm, decide_eq_true ?_⟩, hx⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      exacts [hxS, (hS c hcm).2 hxS]
  have hpS : p ∈ S := Or.inl ⟨0, rfl⟩
  have hstate : IsState disc l' := by
    refine ⟨hl.nodup.sublist ?_, fun x hx => ?_, fun c hcm => hl.disc_eq c (hsub.subset hcm)⟩
    · exact List.Sublist.flatMap hsub fun c : Port β × Port β => [c.1, c.2]
    · rw [hends] at hx ⊢
      exact ⟨hl.partner_mem x hx.1, hSp x hx.2⟩
  have hne : l' ≠ [] := fun h => by
    have := (hends p).2 ⟨hA p hp, hpS⟩
    rw [h] at this
    simp at this
  have heq := (hc.2 l' hsub hstate).resolve_left hne
  have hqS : q ∈ S := ((hends q).1 (heq.symm ▸ hA q hq)).2
  rcases hqS with ⟨n, h⟩ | ⟨y, ⟨n, rfl⟩, h⟩
  · exact ⟨n, h⟩
  · exact absurd (h ▸ hq) ((hmate _ (hA _ (hfA n))).1 (hfA n))

end Canon.ChordCalculus
