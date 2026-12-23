/-
Tests of the normal coordinates of a separating surface.
-/
import Canon.Published3.NormalSurface.FlatSurface.Sanity
import Canon.Published3.NormalSurface.SeparatingCoordinates

/-!
# Tests of separating coordinates

Let a function on a glued space be affine on every tetrahedron, negative at the corners of one kind
and positive at the other ones.  Its zero set is a flat normal surface with these coordinates.
-/

namespace Published3.SeparatingCoordinatesSanity

open NormalSurface NormalSurfaces Set

variable {n : ℕ} {P : Fin n → Finset (Fin 4)} {t : Fin n}

/-- Value: one corner is separated from three by the triangle there. -/
theorem triangle {a : Fin 4} (h : P t = {a}) (k : Fin 7) :
    separatingCoordinates P (t, k) = if k.val = a.val then 1 else 0 := by
  simp only [separatingCoordinates, h]
  exact (by decide : ∀ (a : Fin 4) (k : Fin 7), (if discSide k = {a} ∨ discSide k = {a}ᶜ then 1
    else 0) = if k.val = a.val then 1 else 0) a k

/-- Value: the corners `2` and `3` are separated from `0` and `1` by the square of the type `4`. -/
theorem square (h : P t = {2, 3}) (k : Fin 7) :
    separatingCoordinates P (t, k) = if k = 4 then 1 else 0 := by
  simp only [separatingCoordinates, h]
  revert k
  decide

/-- A tetrahedron has one disc when it has corners of both kinds, and otherwise none. -/
theorem sum_eq (P : Fin n → Finset (Fin 4)) (t : Fin n) : ∑ k, separatingCoordinates P (t, k) =
    if (P t).Nonempty ∧ (P t)ᶜ.Nonempty then 1 else 0 :=
  (by decide : ∀ Q : Finset (Fin 4), ∑ k, (if discSide k = Q ∨ discSide k = Qᶜ then 1 else 0) =
    if Q.Nonempty ∧ Qᶜ.Nonempty then 1 else 0) (P t)

/-- The corners in `P` and the other ones give the same surface. -/
theorem compl : separatingCoordinates (fun t => (P t)ᶜ) = separatingCoordinates P := by
  ext p
  simp only [separatingCoordinates, compl_compl, or_comm]

variable {G : PartialGluing n}

/-- **The zero set of an affine function.**  It is the flat normal surface that separates the
corners with negative values from those with positive values. -/
theorem isFlatNormalSurface {f : G.space → ℝ} {c : Fin n → Fin 4 → ℝ}
    (hf : ∀ t y, f (Quot.mk _ ⟨t, y⟩) = affineValue (c t) y) (hneg : ∀ t, ∀ b ∈ P t, c t b < 0)
    (hpos : ∀ t, ∀ b ∉ P t, 0 < c t b) :
    IsFlatNormalSurface G (f ⁻¹' {0}) (separatingCoordinates P) := by
  intro t
  have hcard : Fintype.card (Σ k : Fin 7, Fin (separatingCoordinates P (t, k))) =
      if (P t).Nonempty ∧ (P t)ᶜ.Nonempty then 1 else 0 := by
    simpa using sum_eq P t
  have hone : Subsingleton (Σ k : Fin 7, Fin (separatingCoordinates P (t, k))) := by
    refine Fintype.card_le_one_iff_subsingleton.1 (hcard.trans_le ?_)
    split <;> simp
  refine ⟨fun _ => {y | affineValue (c t) y = 0}, fun p => ?_,
    fun p q hpq => absurd (Subsingleton.elim p q) hpq, ?_⟩
  · have : discSide p.1 = P t ∨ discSide p.1 = (P t)ᶜ := by
      by_contra h
      exact (p.2.cast (if_neg h)).elim0
    obtain h | h := this
    · exact ⟨c t, h ▸ hneg t, h ▸ hpos t, rfl⟩
    · refine ⟨-c t, fun b hb => ?_, fun b hb => ?_, ?_⟩
      · rw [h, Finset.mem_compl] at hb
        simpa using hpos t b hb
      · rw [h, Finset.mem_compl, not_not] at hb
        simpa using hneg t b hb
      · simp [affineValue]
  · ext y
    simp only [mem_ofPred_eq, mem_iUnion]
    change f (Quot.mk _ ⟨t, y⟩) = 0 ↔ _
    rw [hf]
    refine ⟨fun hy => ⟨Classical.choice (Fintype.card_pos_iff.1 ?_), hy⟩, fun ⟨_, hy⟩ => hy⟩
    rw [hcard, if_pos]
    · exact one_pos
    · refine ⟨Finset.nonempty_iff_ne_empty.2 fun h => ?_,
        Finset.nonempty_iff_ne_empty.2 fun h => ?_⟩
      · exact (FlatSurfaceSanity.affineValue_pos (fun b => hpos t b (by simp [h])) y).ne' hy
      · have := FlatSurfaceSanity.affineValue_pos (c := -c t) (fun b => by
          simpa using hneg t b (by simpa using Finset.ext_iff.1 h b)) y
        simp only [affineValue, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at this hy
        linarith

/-- The function with the values `-1` at the corners in `P` and `1` at the other ones exists when
glued corners are of the same kind. -/
theorem exists_affine (hP : ∀ t a u σ, G.pairing (t, a) = some (u, σ) →
    ∀ b, b ≠ a → (σ b ∈ P u.1 ↔ b ∈ P t)) : ∃ f : G.space → ℝ, ∀ t y,
      f (Quot.mk _ ⟨t, y⟩) = affineValue (fun b => if b ∈ P t then -1 else 1) y := by
  refine ⟨Quot.lift (fun p => affineValue (fun b => if b ∈ P p.1 then -1 else 1) p.2) ?_,
    fun _ _ => rfl⟩
  rintro ⟨t, y⟩ ⟨_, z⟩ ⟨a, u, σ, h, hy, rfl, hz⟩
  simp only at h hy hz
  simp only [affineValue]
  rw [← Equiv.sum_comp σ fun b => (if b ∈ P u.1 then (-1 : ℝ) else 1) * (z : Fin 4 → ℝ) b]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hz]
  rcases eq_or_ne b a with rfl | hb
  · simp [hy]
  · simp only [hP t a u σ h b hb]

/-- An arc cuts off a corner of a face when the other two corners of the face are of the other
kind. -/
theorem arcsAt_eq {a b : Fin 4} (h : b ≠ a) : arcsAt (separatingCoordinates P) t a b =
    if ∀ c, c ≠ a → c ≠ b → (c ∈ P t ↔ b ∉ P t) then 1 else 0 :=
  (by decide : ∀ (Q : Finset (Fin 4)) (a b : Fin 4), b ≠ a →
    (if discSide (b.castLE (Nat.le_add_right 4 3)) = Q ∨
      discSide (b.castLE (Nat.le_add_right 4 3)) = Qᶜ then 1 else 0) +
      ∑ k : Fin 7 with 4 ≤ k.val ∧ (a ∈ discSide k ↔ b ∈ discSide k),
        (if discSide k = Q ∨ discSide k = Qᶜ then 1 else 0) =
      if ∀ c, c ≠ a → c ≠ b → (c ∈ Q ↔ b ∉ Q) then 1 else 0) (P t) a b h

/-- The coordinates match when glued faces are separated in the same way. -/
theorem satisfiesMatching (hP : ∀ t a u σ, G.pairing (t, a) = some (u, σ) → ∀ b c, b ≠ a → c ≠ a →
    ((σ b ∈ P u.1 ↔ σ c ∈ P u.1) ↔ (b ∈ P t ↔ c ∈ P t))) :
    SatisfiesMatching G (separatingCoordinates P) := by
  intro t a u σ h b hb
  have hσ : ∀ b, σ b ≠ u.2 ↔ b ≠ a := fun b => by
    rw [← G.pairing_opposite _ _ _ h, σ.injective.ne_iff]
  have : (∀ c, c ≠ u.2 → c ≠ σ b → (c ∈ P u.1 ↔ σ b ∉ P u.1)) ↔
      ∀ c, c ≠ a → c ≠ b → (c ∈ P t ↔ b ∉ P t) := by
    rw [← σ.forall_congr_right]
    simp only [hσ, σ.injective.ne_iff]
    refine forall₃_congr fun c hc _ => ?_
    have := hP t a u σ h b c hb hc
    tauto
  rw [arcsAt_eq hb, arcsAt_eq ((hσ b).2 hb)]
  exact (if_congr this rfl rfl).symm

end Published3.SeparatingCoordinatesSanity
