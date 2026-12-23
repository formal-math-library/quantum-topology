/-
Tests for gluings of balls.
-/
import Canon.CombinatorialMap.Basic
import Canon.Lemmas.Links3.PolyhedralGluing.Examples
import Canon.Published3.PolyhedralGluing.Spherical
import Mathlib.GroupTheory.Perm.Cycle.Factors

/-!
# Tests for gluings of balls

* A single cell is a ball when its surface has genus zero in the sense of
  `CombinatorialMapB.HasGenus`.
* The lens spaces and two balls with a common disc are gluings of balls.
* The cell whose surface is a square with opposite sides glued, a torus, is not a ball.
-/

namespace Published3.SphericalSanity

open Equiv

open PolyhedralGluing

variable {D V E F : Type*}

/-- The values of a function on the darts are counted by the classes of darts with the same value.
-/
theorem card_eq_card_quotient {X : Type*} {r : Setoid D} (f : D → X) (hf : Function.Surjective f)
    (h : ∀ d d', f d = f d' ↔ r d d') : Nat.card (Quotient r) = Nat.card X := by
  refine Nat.card_congr (Equiv.ofBijective (Quotient.lift f fun d d' hd => (h d d').2 hd) ⟨?_, ?_⟩)
  · rintro ⟨d⟩ ⟨d'⟩ hd
    exact Quotient.sound ((h d d').1 hd)
  · exact fun x => (hf x).imp' (Quotient.mk r) fun _ hd => hd

/-- The cycles of an involution. -/
theorem sameCycle_iff {σ : Perm D} (hσ : ∀ d, σ (σ d) = d) (d d' : D) :
    σ.SameCycle d d' ↔ d' = d ∨ d' = σ d := by
  constructor
  · rintro ⟨n, rfl⟩
    have h2 : σ ^ 2 = 1 := by
      ext d
      exact hσ d
    obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
    · exact Or.inl (by rw [zpow_mul]; simp [h2])
    · exact Or.inr (by rw [zpow_add, zpow_mul]; simp [h2])
  · rintro (rfl | rfl)
    · exact .refl _ _
    · exact ⟨1, rfl⟩

/-- A single cell is a ball when its surface has genus zero. -/
theorem hasGenus_zero_iff [Finite D] [Nonempty D] (G : PolyhedralGluing D)
    (M : CombinatorialMapB D V E F) (h₁ : M.dual.rot = G.next) (h₂ : M.flip = G.flip) :
    M.HasGenus 0 ↔
      (∀ d d' : D, ∃ s ∈ Subgroup.closure {G.next, G.flip}, s d = d') ∧ G.IsSpherical := by
  have hflip : G.flip⁻¹ = G.flip := by
    ext d
    rw [Perm.inv_eq_iff_eq, G.flip_flip]
  have hrot : M.rot = (G.next * G.flip)⁻¹ := by
    rw [← h₁, ← h₂]
    change M.rot = (M.rot⁻¹ * M.flip * M.flip)⁻¹
    rw [h₂, mul_assoc, ← sq]
    have h : G.flip ^ 2 = 1 := by
      ext d
      exact G.flip_flip d
    rw [h, mul_one, inv_inv]
  have hV : Nat.card (Quotient (Perm.SameCycle.setoid (G.next * G.flip))) = Nat.card V :=
    card_eq_card_quotient M.vert M.vert_surjective fun d d' => by
      rw [M.vert_eq_iff, hrot, Perm.sameCycle_inv]
      rfl
  have hE : Nat.card (Quotient (Perm.SameCycle.setoid G.flip)) = Nat.card E :=
    card_eq_card_quotient M.edge M.edge_surjective fun d d' => by
      rw [M.edge_eq_iff, h₂, ← sameCycle_iff G.flip_flip]
      rfl
  have hF : Nat.card (Quotient (Perm.SameCycle.setoid G.next)) = Nat.card F :=
    card_eq_card_quotient M.face M.face_surjective fun d d' => by
      rw [M.face_eq_iff, ← h₁]
      rfl
  have hH : Subgroup.closure {M.rot, M.flip} = Subgroup.closure {G.next, G.flip} := by
    refine le_antisymm ((Subgroup.closure_le _).2 ?_) ((Subgroup.closure_le _).2 ?_)
    · rintro _ (rfl | rfl)
      · exact hrot ▸ inv_mem (mul_mem (Subgroup.subset_closure (Or.inl rfl))
          (Subgroup.subset_closure (Or.inr rfl)))
      · exact h₂ ▸ Subgroup.subset_closure (Or.inr rfl)
    · rintro _ (rfl | rfl)
      · exact h₁ ▸ mul_mem (inv_mem (Subgroup.subset_closure (Or.inl rfl)))
          (Subgroup.subset_closure (Or.inr rfl))
      · exact h₂ ▸ Subgroup.subset_closure (Or.inr rfl)
  rw [CombinatorialMapB.HasGenus, hH]
  refine (and_iff_right ‹_›).trans (and_congr_right fun h => ?_)
  have hC : Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure {G.next, G.flip}) D) = 1 := by
    refine Nat.card_eq_one_iff_unique.2 ⟨⟨?_⟩, ‹Nonempty D›.map (Quotient.mk _)⟩
    rintro ⟨d⟩ ⟨d'⟩
    obtain ⟨s, hs, rfl⟩ := h d' d
    exact Quotient.sound ⟨⟨s, hs⟩, rfl⟩
  rw [IsSpherical, hV, hE, hF, hC]
  omega

/-- The number of cycles of a permutation, when a function has the same values exactly on the
elements of each cycle. -/
theorem card_cycles [Finite D] {σ : Perm D} {X : Type*} (f : D → X) (hf : Function.Surjective f)
    (h₁ : ∀ d, f (σ d) = f d) (h₂ : ∀ d d', f d = f d' → σ.SameCycle d d') :
    Nat.card (Quotient (Perm.SameCycle.setoid σ)) = Nat.card X := by
  refine card_eq_card_quotient f hf fun d d' => ⟨h₂ d d', fun h => ?_⟩
  obtain ⟨n, rfl⟩ := Perm.SameCycle.exists_nat_pow_eq h
  clear h
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Perm.mul_apply, h₁, ih]

/-- The lens spaces are gluings of balls. -/
theorem isSpherical_lens (n : ℕ) [NeZero n] (k : ZMod n) : (lens n k).IsSpherical := by
  have hV : Nat.card (Quotient (Perm.SameCycle.setoid ((lens n k).next * (lens n k).flip))) =
      Nat.card (ZMod n) := by
    refine card_cycles (fun d => cond d.2 d.1 (d.1 + 1)) (fun i => ⟨(i, true), rfl⟩) ?_ ?_
    · rintro ⟨i, _ | _⟩
      · rfl
      · exact sub_add_cancel i 1
    · rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩ h
      · obtain rfl : i = j := add_right_cancel h
        exact .refl _ _
      · obtain rfl : i + 1 = j := h
        exact ⟨1, rfl⟩
      · obtain rfl : i = j + 1 := h
        exact .symm ⟨1, rfl⟩
      · obtain rfl : i = j := h
        exact .refl _ _
  have hpow (i : ZMod n) (b : Bool) (m : ℕ) :
      ((lens n k).next ^ m) (i, b) = (cond b (i + m) (i - m), b) := by
    induction m with
    | zero => cases b <;> simp
    | succ m ih =>
      rw [pow_succ', Perm.mul_apply, ih, Nat.cast_succ]
      cases b
      · exact Prod.ext (sub_sub _ _ _) rfl
      · exact Prod.ext (add_assoc _ _ _) rfl
  have hF : Nat.card (Quotient (Perm.SameCycle.setoid (lens n k).next)) = Nat.card Bool := by
    refine card_cycles Prod.snd (fun b => ⟨(0, b), rfl⟩) (fun _ => rfl) ?_
    rintro ⟨i, _ | _⟩ ⟨j, _⟩ rfl
    · refine ⟨(i - j).val, ?_⟩
      rw [zpow_natCast, hpow, ZMod.natCast_zmod_val]
      exact Prod.ext (sub_sub_cancel i j) rfl
    · refine ⟨(j - i).val, ?_⟩
      rw [zpow_natCast, hpow, ZMod.natCast_zmod_val]
      exact Prod.ext (add_sub_cancel i j) rfl
  have hE : Nat.card (Quotient (Perm.SameCycle.setoid (lens n k).flip)) = Nat.card (ZMod n) := by
    refine card_cycles Prod.fst (fun i => ⟨(i, true), rfl⟩) (fun _ => rfl) ?_
    rintro ⟨i, b⟩ ⟨_, b'⟩ rfl
    obtain rfl | rfl : b' = b ∨ b' = !b := by revert b b'; decide
    · exact .refl _ _
    · exact ⟨1, rfl⟩
  have hC : Nat.card (MulAction.orbitRel.Quotient
      (Subgroup.closure {(lens n k).next, (lens n k).flip}) (ZMod n × Bool)) = 1 := by
    have h1 : (lens n k).next ∈ Subgroup.closure {(lens n k).next, (lens n k).flip} :=
      Subgroup.subset_closure (Set.mem_insert _ _)
    have h2 : (lens n k).flip ∈ Subgroup.closure {(lens n k).next, (lens n k).flip} :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    have h (d : ZMod n × Bool) :
        ∃ s : Subgroup.closure {(lens n k).next, (lens n k).flip}, s • (0, true) = d := by
      have h3 : ((lens n k).next ^ d.1.val) (0, true) = (d.1, true) := by
        rw [hpow, ZMod.natCast_zmod_val]
        exact Prod.ext (zero_add _) rfl
      obtain ⟨i, _ | _⟩ := d
      · exact ⟨⟨_, mul_mem h2 (pow_mem h1 _)⟩, congrArg (lens n k).flip h3⟩
      · exact ⟨⟨_, pow_mem h1 _⟩, h3⟩
    refine Nat.card_eq_one_iff_unique.2 ⟨⟨?_⟩, ⟨Quotient.mk _ (0, true)⟩⟩
    rintro ⟨d⟩ ⟨d'⟩
    obtain ⟨s, rfl⟩ := h d
    obtain ⟨t, rfl⟩ := h d'
    refine Quotient.sound ⟨s * t⁻¹, ?_⟩
    change (s * t⁻¹) • t • _ = _
    rw [mul_smul, inv_smul_smul]
  rw [IsSpherical, hV, hF, hE, hC, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]

/-- The two cells of `twoBalls` are balls. -/
theorem isSpherical_twoBalls : twoBalls.IsSpherical := by
  have hV : Nat.card (Quotient (Perm.SameCycle.setoid (twoBalls.next * twoBalls.flip))) =
      Nat.card Bool :=
    card_cycles Prod.snd Prod.snd_surjective (fun _ => rfl) (by decide)
  have hF : Nat.card (Quotient (Perm.SameCycle.setoid twoBalls.next)) = Nat.card (Bool × Bool) :=
    card_cycles id Function.surjective_id (fun _ => rfl) (by decide)
  have hE : Nat.card (Quotient (Perm.SameCycle.setoid twoBalls.flip)) = Nat.card Bool :=
    card_cycles Prod.snd Prod.snd_surjective (fun _ => rfl) (by decide)
  have hC : Nat.card (MulAction.orbitRel.Quotient
      (Subgroup.closure {twoBalls.next, twoBalls.flip}) (Bool × Bool)) = Nat.card Bool := by
    refine card_eq_card_quotient Prod.snd Prod.snd_surjective fun d d' => ⟨fun h => ?_, ?_⟩
    · obtain rfl | rfl : d = d' ∨ d = twoBalls.flip d' := by
        revert d d'
        decide
      · exact ⟨1, rfl⟩
      · exact ⟨⟨_, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩, rfl⟩
    · rintro ⟨⟨s, hs⟩, rfl⟩
      induction hs using Subgroup.closure_induction generalizing d' with
      | mem s hs => obtain rfl | rfl := hs <;> rfl
      | one => rfl
      | mul s t _ _ hs ht => exact (hs (t d')).trans (ht d')
      | inv s _ hs => exact (hs (s⁻¹ d')).symm.trans (congrArg Prod.snd (s.apply_symm_apply d'))
  rw [IsSpherical, hV, hF, hE, hC]
  simp

/-- A cell with one face whose surface is a torus: a square with opposite sides glued. -/
def torusCell : PolyhedralGluing (ZMod 4) where
  next := Equiv.addRight 1
  flip := Equiv.addRight 2
  glue := 1
  flip_flip := by decide
  flip_ne := by decide
  glue_glue _ := rfl
  next_glue_next _ h := (h rfl).elim
  not_sameCycle_glue _ h := (h rfl).elim

/-- This cell is not a ball. -/
theorem not_isSpherical_torusCell : ¬ torusCell.IsSpherical := by
  have hV : Nat.card (Quotient (Perm.SameCycle.setoid (torusCell.next * torusCell.flip))) = 1 :=
    (card_cycles (fun _ => ()) (fun _ => ⟨0, rfl⟩) (fun _ => rfl) (by decide)).trans Nat.card_unique
  have hF : Nat.card (Quotient (Perm.SameCycle.setoid torusCell.next)) = 1 :=
    (card_cycles (fun _ => ()) (fun _ => ⟨0, rfl⟩) (fun _ => rfl) (by decide)).trans Nat.card_unique
  have hE : 0 < Nat.card (Quotient (Perm.SameCycle.setoid torusCell.flip)) :=
    Nat.card_pos
  have hC : 0 < Nat.card (MulAction.orbitRel.Quotient
      (Subgroup.closure {torusCell.next, torusCell.flip}) (ZMod 4)) :=
    Nat.card_pos
  intro h
  rw [IsSpherical, hV, hF] at h
  omega

end Published3.SphericalSanity
