import Canon.Other.Proofs.Lemmas.Skein.Positivity.PairingTensor
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Sum

/-!
# Joining pairings at a crossing

A crossing has four germs of strands in cyclic order. Away from it, the ends on a line and the
germs are paired by a far pairing; the crossing and its two smoothings are the three pairings of
the germs, and joining one of them to the far pairing gives a pairing of the ends and some loops.
With `-2` for each loop the three tensors of the joined pairings have sum zero, whatever the far
pairing is.

## Main definitions

* `Canon.PlanarMatching.nearPairings`: the three pairings of four germs;
* `Canon.PlanarMatching.joinedPairing`, `Canon.PlanarMatching.joinedLoops`.

## Main statements

* `Canon.PlanarMatching.sum_joined_pairingTensor`
-/

namespace Canon.PlanarMatching

open Finset Function

variable {l : ℕ}

/-- The three pairings of four germs in cyclic order: the opposite one and the two adjacent
ones. -/
def nearPairings : Finset (Fin 4 → Fin 4) :=
  {![2, 3, 0, 1], ![1, 0, 3, 2], ![3, 2, 1, 0]}

/-- The end reached from an end along the far pairing `τ` and the near pairing `σ`. -/
def joinedPairing (τ : Fin l ⊕ Fin 4 → Fin l ⊕ Fin 4) (σ : Fin 4 → Fin 4) (a : Fin l) : Fin l :=
  match τ (.inl a) with
  | .inl b => b
  | .inr g =>
    match τ (.inr (σ g)) with
    | .inl b => b
    | .inr h =>
      match τ (.inr (σ h)) with
      | .inl b => b
      | .inr _ => a

/-- The number of loops closed by the far pairing `τ` and the near pairing `σ`: one for each pair
of germs in both, or one through all four germs. -/
def joinedLoops (τ : Fin l ⊕ Fin 4 → Fin l ⊕ Fin 4) (σ : Fin 4 → Fin 4) : ℕ :=
  #(univ.filter fun g => τ (.inr g) = .inr (σ g)) / 2 +
    if ∀ g, (τ (.inr g)).isRight ∧ τ (.inr g) ≠ .inr (σ g) then 1 else 0

lemma nearPairings_spec : ∀ σ ∈ nearPairings, ∀ g, σ (σ g) = g ∧ σ g ≠ g := by
  simp only [nearPairings, mem_insert, mem_singleton]
  rintro σ (rfl | rfl | rfl) <;> decide

/-- The near pairings are all pairings of four germs. -/
lemma mem_nearPairings {σ : Fin 4 → Fin 4} (h : ∀ g, σ (σ g) = g ∧ σ g ≠ g) :
    σ ∈ nearPairings := by
  have e : σ = ![σ 0, σ 1, σ 2, σ 3] := List.ofFn_inj.mp rfl
  revert h
  rw [e]
  generalize σ 0 = a, σ 1 = b, σ 2 = c, σ 3 = d
  revert a b c d
  decide

/-- Four different germs are all germs. -/
lemma eq_or_of_distinct {g h p q : Fin 4} (n₁ : g ≠ h) (n₂ : p ≠ q) (n₃ : p ≠ g) (n₄ : p ≠ h)
    (n₅ : q ≠ g) (n₆ : q ≠ h) (x : Fin 4) : x = g ∨ x = h ∨ x = p ∨ x = q := by
  omega

/-- The three near pairings are permuted by renumbering the germs. -/
lemma image_conj_nearPairings (s : Equiv.Perm (Fin 4)) :
    nearPairings.image (fun σ => ⇑s.symm ∘ σ ∘ ⇑s) = nearPairings := by
  refine Subset.antisymm (image_subset_iff.2 fun σ hσ => mem_nearPairings fun g => ?_)
    fun σ hσ => mem_image.2 ⟨⇑s ∘ σ ∘ ⇑s.symm, mem_nearPairings fun g => ?_,
      funext fun g => by simp⟩
  · obtain ⟨h1, h2⟩ := nearPairings_spec σ hσ (s g)
    exact ⟨by simp [h1], by simp [Equiv.symm_apply_eq, h2]⟩
  · obtain ⟨h1, h2⟩ := nearPairings_spec σ hσ (s.symm g)
    exact ⟨by simp [h1], by simp [← Equiv.eq_symm_apply, h2]⟩

variable {τ : Fin l ⊕ Fin 4 → Fin l ⊕ Fin 4}

lemma eq_inr_of_eq (hτ : Involutive τ) {g h : Fin 4} (e : τ (.inr g) = .inr h) :
    τ (.inr h) = .inr g := by
  rw [← e, hτ]

/-- A far pairing joins the germs among themselves, or two of them, or none. -/
lemma germs_cases (hτ : Involutive τ) (hne : ∀ x, τ x ≠ x) :
    (∀ g, ∃ a, τ (.inr g) = .inl a) ∨ (∀ g, ∃ h, τ (.inr g) = .inr h) ∨
      ∃ g h p q : Fin 4, τ (.inr g) = .inr h ∧ (∃ a, τ (.inr p) = .inl a) ∧
        (∃ b, τ (.inr q) = .inl b) ∧ g ≠ h ∧ p ≠ q ∧ p ≠ g ∧ p ≠ h ∧ q ≠ g ∧ q ≠ h := by
  by_cases hall : ∀ g, ∃ a, τ (.inr g) = .inl a
  · exact .inl hall
  right
  push Not at hall
  obtain ⟨g, hg⟩ := hall
  obtain ⟨h, hh⟩ : ∃ h, τ (.inr g) = .inr h := by
    cases e : τ (.inr g) with
    | inl a => exact absurd e (hg a)
    | inr h => exact ⟨h, rfl⟩
  have hgh : g ≠ h := fun e => hne (.inr g) (by rw [hh, e])
  obtain ⟨p, q, hpq, hpg, hph, hqg, hqh, huniv⟩ : ∃ p q : Fin 4, p ≠ q ∧ p ≠ g ∧ p ≠ h ∧ q ≠ g ∧
      q ≠ h ∧ ∀ x, x = g ∨ x = h ∨ x = p ∨ x = q := by
    clear hh hg
    revert hgh
    revert g h
    decide
  have hh' := eq_inr_of_eq hτ hh
  have hout : ∀ x y, x ≠ g → x ≠ h → τ (.inr x) = .inr y → y ≠ g ∧ y ≠ h ∧ y ≠ x := by
    refine fun x y hxg hxh e => ⟨?_, ?_, fun e' => hne (.inr x) (by rw [e, e'])⟩ <;> rintro rfl
    · exact hxh (Sum.inr_injective ((eq_inr_of_eq hτ e).symm.trans hh))
    · exact hxg (Sum.inr_injective ((eq_inr_of_eq hτ e).symm.trans hh'))
  cases hp : τ (.inr p) with
  | inl a =>
    refine .inr ⟨g, h, p, q, hh, ⟨a, hp⟩, ?_, hgh, hpq, hpg, hph, hqg, hqh⟩
    cases hq : τ (.inr q) with
    | inl b => exact ⟨b, rfl⟩
    | inr y =>
      obtain ⟨h1, h2, h3⟩ := hout q y hqg hqh hq
      obtain rfl : y = p := by rcases huniv y with r | r | r | r <;> first | exact r | contradiction
      rw [eq_inr_of_eq hτ hq] at hp
      cases hp
  | inr y =>
    obtain ⟨h1, h2, h3⟩ := hout p y hpg hph hp
    obtain rfl : y = q := by rcases huniv y with r | r | r | r <;> first | exact r | contradiction
    refine .inl fun x => ?_
    rcases huniv x with rfl | rfl | rfl | rfl
    exacts [⟨_, hh⟩, ⟨_, hh'⟩, ⟨_, hp⟩, ⟨_, eq_inr_of_eq hτ hp⟩]

/-- Renumbering the germs carries the joined pairings to one another. -/
lemma joinedPairing_relabel (s : Equiv.Perm (Fin 4)) (σ : Fin 4 → Fin 4) :
    joinedPairing (Sum.map id s.symm ∘ τ ∘ Sum.map id s) (⇑s.symm ∘ σ ∘ ⇑s) =
      joinedPairing τ σ := by
  funext a
  simp only [joinedPairing, comp_apply, Sum.map_inl, id_eq, Sum.map_inr]
  cases τ (.inl a) with
  | inl b => rfl
  | inr g =>
    simp only [Sum.map_inr, Equiv.apply_symm_apply]
    cases τ (.inr (σ g)) with
    | inl b => rfl
    | inr h =>
      simp only [Sum.map_inr, Equiv.apply_symm_apply]
      cases τ (.inr (σ h)) <;> rfl

/-- The joined tensors of an increasing system of ends have sum zero. -/
lemma sum_joined_of_strictMono (hτ : Involutive τ) {e : Fin 4 → Fin l} (he : StrictMono e)
    (hτe : ∀ g, τ (.inr g) = .inl (e g)) (w : Fin l → Bool) :
    ∑ σ ∈ nearPairings, pairingTensor (joinedPairing τ σ) w = 0 := by
  classical
  have hτi : ∀ g, τ (.inl (e g)) = .inr g := fun g => by rw [← hτe, hτ]
  have hval : ∀ σ g, joinedPairing τ σ (e g) = e (σ g) := fun σ g => by
    simp [joinedPairing, hτi, hτe]
  have hrest : ∀ a, (∀ g, a ≠ e g) → ∃ b, τ (.inl a) = .inl b ∧ (∀ g, b ≠ e g) := fun a ha => by
    cases h : τ (.inl a) with
    | inl b =>
      refine ⟨b, rfl, fun g hb => ?_⟩
      rw [hb] at h
      exact absurd ((hτ (.inl a)).symm.trans (by rw [h, hτi])) (by simp)
    | inr g => exact absurd ((hτ (.inl a)).symm.trans (by rw [h, hτe])) (by simpa using ha g)
  have hinv : ∀ σ ∈ nearPairings, Involutive (joinedPairing τ σ) := fun σ hσ a => by
    by_cases ha : ∃ g, a = e g
    · obtain ⟨g, rfl⟩ := ha
      rw [hval, hval, (nearPairings_spec σ hσ g).1]
    · obtain ⟨b, hb, -⟩ := hrest a (fun g h => ha ⟨g, h⟩)
      have hb' : τ (.inl b) = .inl a := by rw [← hb, hτ]
      simp [joinedPairing, hb, hb']
  have hsame : ∀ σ σ', ∀ a ∉ ({e 0, e 1, e 2, e 3} : Finset (Fin l)),
      joinedPairing τ σ a = joinedPairing τ σ' a := fun σ σ' a ha => by
    obtain ⟨b, hb, -⟩ := hrest a (fun g h => ha (by subst h; fin_cases g <;> simp))
    simp [joinedPairing, hb]
  have h3 := pairingTensor_three_term (he (show (0 : Fin 4) < 1 by decide))
    (he (show (1 : Fin 4) < 2 by decide)) (he (show (2 : Fin 4) < 3 by decide))
    (hinv ![1, 0, 3, 2] (by decide)) (hinv ![2, 3, 0, 1] (by decide))
    (hinv ![3, 2, 1, 0] (by decide)) (hval _ 0) (hval _ 2) (hval _ 0) (hval _ 1) (hval _ 0)
    (hval _ 1) (hsame _ _) (hsame _ _) w
  rw [nearPairings, sum_insert (by decide), sum_insert (by decide), sum_singleton]
  omega

/-- At loop value `-2` the three tensors of the pairings joined at a crossing have sum zero. -/
theorem sum_joined_pairingTensor (hτ : Involutive τ) (hne : ∀ x, τ x ≠ x) (w : Fin l → Bool) :
    ∑ σ ∈ nearPairings, (-2) ^ joinedLoops τ σ * pairingTensor (joinedPairing τ σ) w = 0 := by
  classical
  rcases germs_cases hτ hne with
    h | h | ⟨g₀, h₀, p, q, hgh, ⟨a, hp⟩, ⟨b, hq⟩, n₁, n₂, n₃, n₄, n₅, n₆⟩
  · choose e he using h
    have hinj : Injective e := fun g g' hgg => Sum.inr_injective (hτ.injective (by
      rw [he, he, hgg]))
    set s := Tuple.sort e
    have hzero : ∀ σ, joinedLoops τ σ = 0 := fun σ => by
      simp [joinedLoops, he]
    simp only [hzero, pow_zero, one_mul]
    have hr := sum_joined_of_strictMono (τ := Sum.map id s.symm ∘ τ ∘ Sum.map id s)
      (fun x => by cases x <;> simp [Sum.map_map, hτ _])
      (e := e ∘ s) ((Tuple.monotone_sort e).strictMono_of_injective (hinj.comp s.injective))
      (fun g => by simp [he]) w
    rw [← hr]
    conv_rhs => rw [← image_conj_nearPairings s]
    rw [sum_image]
    · exact sum_congr rfl fun σ _ => by rw [joinedPairing_relabel]
    · exact fun σ _ σ' _ h => funext fun g => by simpa using congrFun h (s.symm g)
  · choose ρ hρ using h
    have hsame : ∀ σ, pairingTensor (joinedPairing τ σ) w =
        pairingTensor (joinedPairing τ id) w := fun σ => by
      congr 1
      funext a
      cases e : τ (.inl a) with
      | inl b => simp [joinedPairing, e]
      | inr g => exact absurd ((hτ (.inl a)).symm.trans (by rw [e, hρ])) (by simp)
    simp only [fun σ => hsame σ, ← sum_mul]
    refine mul_eq_zero_of_left ?_ _
    have hρi : ∀ g, ρ (ρ g) = g ∧ ρ g ≠ g := fun g =>
      ⟨Sum.inr_injective ((hρ _).symm.trans (eq_inr_of_eq hτ (hρ g))),
        fun e => hne (.inr g) (by rw [hρ, e])⟩
    simp only [joinedLoops, hρ, Sum.inr.injEq, Sum.isRight_inr, true_and, ne_eq]
    have hmem := mem_nearPairings hρi
    rw [nearPairings, sum_insert (by decide), sum_insert (by decide), sum_singleton]
    simp only [nearPairings, mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl <;> decide
  · have hgh' := eq_inr_of_eq hτ hgh
    have hone : ∀ σ, joinedLoops τ σ =
        #(univ.filter fun g => τ (.inr g) = .inr (σ g)) / 2 := fun σ => by
      rw [joinedLoops, if_neg fun h => by simpa [hp] using (h p).1, add_zero]
    have hloops : ∀ σ ∈ nearPairings, joinedLoops τ σ = if σ g₀ = h₀ then 1 else 0 := by
      intro σ hσ
      rw [hone]
      split_ifs with e
      · rw [show (univ.filter fun g => τ (.inr g) = .inr (σ g)) = {g₀, h₀} from ?_,
          card_pair n₁]
        ext x
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        refine ⟨fun hx => ?_, ?_⟩
        · by_contra hc
          push Not at hc
          have : x = p ∨ x = q :=
            ((eq_or_of_distinct n₁ n₂ n₃ n₄ n₅ n₆ x).resolve_left hc.1).resolve_left hc.2
          rcases this with rfl | rfl <;> simp_all
        · rintro (rfl | rfl)
          · rw [hgh, e]
          · rw [hgh', ← e, (nearPairings_spec σ hσ g₀).1]
      · rw [Nat.div_eq_zero_iff]; right
        rw [show (univ.filter fun g => τ (.inr g) = .inr (σ g)) = ∅ from ?_]
        · simp
        refine filter_eq_empty_iff.2 fun x _ hx => ?_
        rcases eq_or_of_distinct n₁ n₂ n₃ n₄ n₅ n₆ x with r | r | r | r <;> rw [r] at hx
        · exact e (Sum.inr_injective (hgh.symm.trans hx)).symm
        · have := Sum.inr_injective (hgh'.symm.trans hx)
          exact e (by rw [this, (nearPairings_spec σ hσ h₀).1])
        · simp [hp] at hx
        · simp [hq] at hx
    have hsame : ∀ σ ∈ nearPairings, ∀ c, joinedPairing τ σ c =
        if τ (.inl c) = .inr p then b else if τ (.inl c) = .inr q then a else
          (τ (.inl c)).elim id fun _ => c := by
      intro σ hσ c
      cases e : τ (.inl c) with
      | inl d => simp [joinedPairing, e]
      | inr x =>
        have hx : x = p ∨ x = q := by
          have h1 : x ≠ g₀ := fun r => by
            have := (hτ (.inl c)).symm.trans (by rw [e, r, hgh]); simp at this
          have h2 : x ≠ h₀ := fun r => by
            have := (hτ (.inl c)).symm.trans (by rw [e, r, hgh']); simp at this
          exact ((eq_or_of_distinct n₁ n₂ n₃ n₄ n₅ n₆ x).resolve_left h1).resolve_left h2
        have key : (σ p = q ∧ σ q = p) ∨ (σ p = g₀ ∧ σ h₀ = q ∧ σ q = h₀ ∧ σ g₀ = p) ∨
            (σ p = h₀ ∧ σ g₀ = q ∧ σ q = g₀ ∧ σ h₀ = p) := by
          obtain ⟨sp, sp'⟩ := nearPairings_spec σ hσ p
          obtain ⟨sq, sq'⟩ := nearPairings_spec σ hσ q
          obtain ⟨sg, sg'⟩ := nearPairings_spec σ hσ g₀
          obtain ⟨sh, sh'⟩ := nearPairings_spec σ hσ h₀
          rcases eq_or_of_distinct n₁ n₂ n₃ n₄ n₅ n₆ (σ p) with k | k | k | k <;> rw [k] at sp
          · refine .inr (.inl ⟨k, ?_⟩)
            rcases eq_or_of_distinct n₁ n₂ n₃ n₄ n₅ n₆ (σ h₀) with r | r | r | r <;>
              rw [r] at sh <;> simp_all
          · refine .inr (.inr ⟨k, ?_⟩)
            rcases eq_or_of_distinct n₁ n₂ n₃ n₄ n₅ n₆ (σ g₀) with r | r | r | r <;>
              rw [r] at sg <;> simp_all
          · exact absurd k sp'
          · exact .inl ⟨k, sp⟩
        rcases hx with rfl | rfl <;> rcases key with k | k | k <;>
          simp [joinedPairing, e, k, hp, hq, hgh, hgh', n₂.symm]
    rw [sum_congr rfl fun σ hσ => by rw [hloops σ hσ, funext (hsame σ hσ)], ← sum_mul]
    refine mul_eq_zero_of_left ?_ _
    clear * - n₁
    revert g₀ h₀; decide

end Canon.PlanarMatching
