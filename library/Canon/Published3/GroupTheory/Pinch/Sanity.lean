import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Tower
import Canon.Published3.GroupTheory.Pinch

/-!
# Tests for pinches

* Britton's lemma, for Mathlib's HNN extension and for several stable letters.
* A pinch can be removed.
* Words with and without a pinch.
-/

namespace Published3.PinchSanity

open HNNExtension

variable {G J : Type*} [Group G]

/-- A word with a single stable letter has no pinch if and only if it is reduced in the sense of
Mathlib. -/
theorem not_hasPinch_iff_isChain (A B : Subgroup G) (l : List (ℤˣ × G)) :
    ¬ HasPinch (fun _ : Unit => A) (fun _ => B) (l.map fun x => ((), x)) ↔
      l.IsChain fun a b => a.2 ∈ toSubgroup A B a.1 → a.1 = b.1 := by
  rw [List.isChain_iff_forall_rel_of_append_cons_cons]
  constructor
  · intro h a b l₁ l₂ hl ha
    by_contra hab
    refine h ⟨(), a.1, a.2, b.2, ⟨l₁.map fun x => ((), x), l₂.map fun x => ((), x), ?_⟩, ha⟩
    rw [← Int.units_ne_iff_eq_neg.1 (Ne.symm hab), hl]
    simp
  · rintro h ⟨_, ε, g, g', ⟨l₁, l₂, hl⟩, hg⟩
    have e : l = l₁.map Prod.snd ++ (ε, g) :: (-ε, g') :: l₂.map Prod.snd := by
      simpa using (congrArg (List.map Prod.snd) hl).symm
    exact Int.units_ne_iff_eq_neg.2 (neg_neg ε).symm (h e hg)

/-- **Britton's lemma**: a word of an HNN extension that has stable letters and whose value lies in
the group has a pinch. -/
theorem britton (A B : Subgroup G) (φ : A ≃* B) (g : G) (l : List (ℤˣ × G)) (hl : l ≠ [])
    (h : of g * (l.map fun x => t ^ (x.1 : ℤ) * of x.2).prod ∈
      (of : G →* HNNExtension G A B φ).range) :
    HasPinch (fun _ : Unit => A) (fun _ => B) (l.map fun x => ((), x)) := by
  by_contra hp
  exact hl (ReducedWord.toList_eq_nil_of_mem_of_range
    (w := ⟨g, l, (not_hasPinch_iff_isChain A B l).1 hp⟩) (φ := φ) h)

/-- **Britton's lemma** for several stable letters: for every family of isomorphisms between
subgroups of `G` there is a group that contains `G` and has elements `t_j` inducing them by
conjugation, in which every word with stable letters whose value lies in `G` has a pinch. -/
theorem britton_family {G : Type} {J : Type*} [Group G] [Finite J] (A B : J → Subgroup G)
    (φ : ∀ j, A j ≃* B j) :
    ∃ (H : Type) (_ : Group H) (i : G →* H) (t : J → H), Function.Injective i ∧
      (∀ j (a : A j), t j * i a * (t j)⁻¹ = i (φ j a)) ∧
      ∀ (g : G) (l : List (J × ℤˣ × G)), l ≠ [] →
        i g * (l.map fun x => t x.1 ^ (x.2.1 : ℤ) * i x.2.2).prod ∈ i.range → HasPinch A B l := by
  obtain ⟨H, hH, i, t, hi, ht, h⟩ := NormalSurfaces.Knottedness.exists_tower
    (fun j => (B j).subtype.comp (φ j).toMonoidHom) (fun j => (A j).subtype)
    (fun j => (B j).subtype_injective.comp (φ j).injective) fun j => (A j).subtype_injective
  refine ⟨H, hH, i, t, hi, fun j a => mul_inv_eq_of_eq_mul (ht j a), fun g l hl hg => ?_⟩
  obtain ⟨p, r, j, ε, x, y, rfl, hx⟩ := h g l hl hg
  refine ⟨j, ε, x, y, ⟨p, r, by simp⟩, ?_⟩
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [toSubgroup_one] at hx ⊢
    exact (A j).range_subtype ▸ hx
  · rw [toSubgroup_neg_one] at hx ⊢
    obtain ⟨a, rfl⟩ := hx
    exact (φ j a).2

/-- A pinch can be removed: in a group in which the `t_j` induce the isomorphisms by conjugation,
the value of the word is that of a word with two stable letters less. -/
theorem exists_shorter {H : Type*} [Group H] (A B : J → Subgroup G) (φ : ∀ j, A j ≃* B j)
    (i : G →* H)
    (t : J → H) (ht : ∀ j (a : A j), t j * i a * (t j)⁻¹ = i (φ j a)) {l : List (J × ℤˣ × G)}
    (h : HasPinch A B l) : ∃ (g : G) (m : List (J × ℤˣ × G)), m.length + 2 = l.length ∧
      (l.map fun x => t x.1 ^ (x.2.1 : ℤ) * i x.2.2).prod =
        i g * (m.map fun x => t x.1 ^ (x.2.1 : ℤ) * i x.2.2).prod := by
  obtain ⟨j, ε, a, b, ⟨p, r, rfl⟩, ha⟩ := h
  obtain ⟨a', ha'⟩ : ∃ a', t j ^ (ε : ℤ) * i a * t j ^ ((-ε : ℤˣ) : ℤ) = i a' := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact ⟨φ j ⟨a, ha⟩, by simpa using ht j ⟨a, ha⟩⟩
    · refine ⟨(φ j).symm ⟨a, ha⟩, ?_⟩
      have h := ht j ((φ j).symm ⟨a, ha⟩)
      rw [MulEquiv.apply_symm_apply] at h
      simp [← h, mul_assoc]
  rcases List.eq_nil_or_concat p with rfl | ⟨p, ⟨k, δ, c⟩, rfl⟩
  · refine ⟨a' * b, r, by simp, ?_⟩
    simp [← ha', mul_assoc]
  · refine ⟨1, p ++ (k, δ, c * a' * b) :: r, by simp; omega, ?_⟩
    simp [← ha', mul_assoc]

/-- Over the trivial subgroups the word `t g t⁻¹` has a pinch only for `g = 1`. -/
theorem hasPinch_bot_iff (g : G) :
    HasPinch (fun _ : Unit => (⊥ : Subgroup G)) (fun _ => ⊥) [((), 1, g), ((), -1, 1)] ↔ g = 1 := by
  constructor
  · rintro ⟨_, ε, a, b, h, ha⟩
    have e := h.eq_of_length rfl
    simp only [List.cons.injEq, Prod.mk.injEq] at e
    obtain ⟨⟨-, rfl, rfl⟩, -⟩ := e
    exact Subgroup.mem_bot.1 ha
  · rintro rfl
    exact ⟨(), 1, 1, 1, List.infix_rfl, Subgroup.one_mem _⟩

end Published3.PinchSanity
