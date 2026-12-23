import Canon.Published.TemperleyLieb.PlaitMatching
import Canon.Braid.Plat
import Canon.Lemmas.TemperleyLieb.GramForm

/-!
# Tests for the plait matching

The arcs of the plait matching join the points `2 * i` and `2 * i + 1`, and this determines it. On
four points it is the matching by two arcs side by side and not the matching by two nested arcs.
Its arcs are the caps of the plat closure of a braid word. Adding two points adds one arc to the
right. Closed up with its own mirror image, as in the plat closure of the trivial braid, it gives
`n` circles, while two nested arcs close it up to a single circle.
-/

namespace Published.TemperleyLieb

namespace PlaitMatchingSanity

open TemperleyLiebB

/-- The point `2 * i` is joined to the next point. -/
theorem partner_two_mul {n : ℕ} (i : Fin n) :
    (plaitMatching n).partner ⟨2 * i.val, by omega⟩ = ⟨2 * i.val + 1, by omega⟩ := by
  refine Fin.ext ?_
  change (plaitPartner n ⟨2 * i.val, by omega⟩).val = 2 * i.val + 1
  rw [plaitPartner, dif_pos (by simp)]

/-- The point `2 * i + 1` is joined to the previous point. -/
theorem partner_two_mul_add_one {n : ℕ} (i : Fin n) :
    (plaitMatching n).partner ⟨2 * i.val + 1, by omega⟩ = ⟨2 * i.val, by omega⟩ := by
  rw [← partner_two_mul, KhovanovArc.Matching.partner_partner]

/-- The plait matching is the only matching that joins every point `2 * i` to the next point. -/
theorem eq_plaitMatching_iff {n : ℕ} (a : KhovanovArc.Matching n) :
    a = plaitMatching n ↔
      ∀ i : Fin n, a.partner ⟨2 * i.val, by omega⟩ = ⟨2 * i.val + 1, by omega⟩ := by
  refine ⟨fun h i => h ▸ partner_two_mul i, fun h => Subtype.ext (funext fun x => ?_)⟩
  rcases x with x | x
  · exact x.elim0
  · rw [a.apply_inr, (plaitMatching n).apply_inr]
    congr 1
    obtain hx | hx : x.val = 2 * (x.val / 2) ∨ x.val = 2 * (x.val / 2) + 1 := by omega
    · have e : x = ⟨2 * (⟨x.val / 2, by omega⟩ : Fin n).val, by omega⟩ := Fin.ext hx
      rw [e, h, partner_two_mul]
    · have e : x = ⟨2 * (⟨x.val / 2, by omega⟩ : Fin n).val + 1, by omega⟩ := Fin.ext hx
      rw [e, partner_two_mul_add_one, ← h, KhovanovArc.Matching.partner_partner]

/-- On six points the arcs are `{0, 1}`, `{2, 3}` and `{4, 5}`. -/
theorem partner_three : (plaitMatching 3).partner = ![1, 0, 3, 2, 5, 4] := by
  decide

/-- The matching of four points by two nested arcs is not the plait matching. -/
theorem ne_nested (a : KhovanovArc.Matching 2) (h : a.partner 0 = 3) : a ≠ plaitMatching 2 := by
  rintro rfl
  revert h
  decide

/-- The arcs of the plait matching are the caps of the plat closure of a braid word. -/
theorem val_partner (n : ℕ) (i : Fin (2 * n)) :
    ((plaitMatching n).partner i).val = Braid.platMate i.val := by
  change (plaitPartner n i).val = Braid.platMate i.val
  unfold plaitPartner Braid.platMate
  split_ifs <;> rfl

/-- The plait matching of `2 * n + 2` points is that of `2 * n` points with one more arc to its
right. -/
theorem tensor_plaitMatching_one (n : ℕ) :
    Diagram.tensor (plaitMatching n) (plaitMatching 1) = plaitMatching (n + 1) := by
  refine Subtype.ext (funext fun x => ?_)
  rcases x with x | x
  · exact x.elim0
  change tensorEquiv 0 (2 * n) 0 2 (Sum.map (plaitMatching n).1 (plaitMatching 1).1
    ((tensorEquiv 0 (2 * n) 0 2).symm (Sum.inr x))) = Sum.inr (plaitPartner (n + 1) x)
  induction x using Fin.addCases with
  | left i =>
    have h : (tensorEquiv 0 (2 * n) 0 2).symm (Sum.inr (Fin.castAdd 2 i)) = Sum.inl (Sum.inr i) := by
      rw [Equiv.symm_apply_eq]; rfl
    rw [h]
    refine congrArg Sum.inr (Fin.ext ?_)
    change (plaitPartner n i).val = _
    unfold plaitPartner
    simp only [Fin.val_castAdd]
    split_ifs <;> rfl
  | right i =>
    have h : (tensorEquiv 0 (2 * n) 0 2).symm (Sum.inr (Fin.natAdd (2 * n) i)) =
        Sum.inr (Sum.inr i) := by
      rw [Equiv.symm_apply_eq]; rfl
    rw [h]
    refine congrArg Sum.inr (Fin.ext ?_)
    change 2 * n + (plaitPartner 1 i).val = _
    unfold plaitPartner
    simp only [Fin.val_natAdd, Nat.mul_add_mod]
    split_ifs
    · rfl
    · simp only
      omega

/-- The circles of two diagrams side by side, each closed up with its mirror image. -/
theorem loops_flip_tensor {m n : ℕ} (a : Diagram 0 m) (b : Diagram 0 n) :
    (a.tensor b).loops (a.tensor b).flip = a.loops a.flip + b.loops b.flip := by
  rw [Diagram.flip_tensor, Diagram.loops_tensor]

/-- The plait matching closed up with its mirror image gives `n` circles. -/
theorem loops_flip (n : ℕ) :
    Diagram.loops (plaitMatching n) (Diagram.flip (plaitMatching n)) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : Diagram.loops (plaitMatching 1) (Diagram.flip (plaitMatching 1)) = 1 := by decide
    rw [← tensor_plaitMatching_one]
    exact (loops_flip_tensor (plaitMatching n) (plaitMatching 1)).trans (congrArg₂ _ ih h1)

/-- Two nested arcs close up the plait matching of four points to a single circle. -/
theorem loops_flip_nested (a : KhovanovArc.Matching 2) (h : a.partner 0 = 3) :
    Diagram.loops (plaitMatching 2) (Diagram.flip a) = 1 := by
  revert a
  decide

end PlaitMatchingSanity

end Published.TemperleyLieb
