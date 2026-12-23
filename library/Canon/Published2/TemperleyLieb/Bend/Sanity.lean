import Canon.Published2.TemperleyLieb.Bend
import Canon.Published2.TemperleyLieb.CapCup
import Canon.Lemmas.TemperleyLieb.Bend
import Mathlib.Tactic

/-!
# Tests for bending the strands of a Temperley–Lieb diagram
-/

namespace Published2.TemperleyLieb.BendSanity

open Published3.TemperleyLieb TemperleyLiebB Sum
open Spider (CrossinglessMatching)

variable {m n m' n' m'' n'' : ℕ}

/-! ### The row of a diagram -/

/-- The two ends of a strand are partners in the row, a boundary point having the place that it has
along the boundary, read counterclockwise from the first bottom point. -/
theorem rowMatching_partner (d : Diagram m n) (x : Fin m ⊕ Fin n) :
    ((rowMatching d).partner ⟨boundaryPos x, boundaryPos_lt x⟩ : ℕ) = boundaryPos (d.1 x) := by
  let e : Fin m ⊕ Fin n ≃ Fin (m + n) :=
    (Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans finSumFinEquiv
  have he : ∀ x, e x = ⟨boundaryPos x, boundaryPos_lt x⟩ := by
    rintro (i | j)
    · rfl
    · have := j.isLt
      refine Fin.ext ?_
      simp only [e, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Fin.revPerm_apply,
        finSumFinEquiv_apply_right, Fin.val_natAdd, Fin.val_rev, boundaryPos_inr]
      omega
  have h : (rowMatching d).partner (e x) = e (d.1 x) :=
    congrArg (fun y => e (d.1 y)) (e.symm_apply_apply x)
  rw [he, he] at h
  exact congrArg Fin.val h

/-- Every place of the row belongs to a boundary point. -/
theorem exists_boundaryPos (p : Fin (m + n)) : ∃ x : Fin m ⊕ Fin n, boundaryPos x = p := by
  have hp := p.isLt
  by_cases h : (p : ℕ) < m
  · exact ⟨inl ⟨p, h⟩, rfl⟩
  · refine ⟨inr ⟨m + n - 1 - p, by omega⟩, ?_⟩
    rw [boundaryPos_inr]
    simp only
    omega

/-- The row of vertical strands consists of nested arcs. -/
theorem rowMatching_id (n : ℕ) :
    rowMatching (Diagram.id n) = CrossinglessMatching.rainbow n := by
  refine CrossinglessMatching.ext (funext fun p => Fin.ext ?_)
  obtain ⟨x, hx⟩ := exists_boundaryPos p
  obtain rfl : ⟨boundaryPos x, boundaryPos_lt x⟩ = p := Fin.ext hx
  rw [rowMatching_partner]
  change _ = (Fin.rev _ : ℕ)
  rw [Fin.val_rev]
  rcases x with i | i
  · change boundaryPos (inr i : Fin n ⊕ Fin n) = n + n - (boundaryPos (inl i : Fin n ⊕ Fin n) + 1)
    rw [boundaryPos_inr, boundaryPos_inl]
    omega
  · change boundaryPos (inl i : Fin n ⊕ Fin n) = n + n - (boundaryPos (inr i : Fin n ⊕ Fin n) + 1)
    rw [boundaryPos_inr, boundaryPos_inl]
    omega

/-- If all points are on the bottom edge, then the row is this edge. -/
theorem rowMatching_partner_inl (d : Diagram m 0) (i : Fin m) :
    inl ((rowMatching d).partner i) = d.1 (inl i) := by
  have h := rowMatching_partner d (inl i)
  rcases hx : d.1 (inl i) with j | j
  · rw [hx] at h
    exact congrArg inl (Fin.ext h)
  · exact j.elim0

/-! ### Bending -/

/-- Bending on the right keeps the place of every point along the boundary, read counterclockwise
from the first bottom point. -/
theorem boundaryPos_bend (h : m + n = m' + n') (d : Diagram m n) (x : Fin m ⊕ Fin n)
    (y : Fin m' ⊕ Fin n') (hxy : boundaryPos y = boundaryPos x) :
    boundaryPos ((bend h d).1 y) = boundaryPos (d.1 x) := by
  obtain rfl : bendPoints h x = y :=
    boundaryPos_injective ((boundaryPos_bendPoints h x).trans hxy.symm)
  refine Eq.trans (congrArg boundaryPos (congrArg (bendPoints h) (congrArg d.1 ?_)))
    (boundaryPos_bendPoints h _)
  exact (bendPoints h).symm_apply_apply x

/-- A matching has the same pairs when the number of its points is written in another way. -/
theorem cast_partner {k k' : ℕ} (h : k = k') (M : CrossinglessMatching k) (p : Fin k) :
    ((M.cast h).partner (p.cast h) : ℕ) = M.partner p := by
  subst h
  rfl

/-- Bending on the right does not change the row. -/
theorem rowMatching_bend (h : m + n = m' + n') (d : Diagram m n) :
    rowMatching (bend h d) = (rowMatching d).cast h := by
  refine CrossinglessMatching.ext (funext fun p => Fin.ext ?_)
  obtain ⟨x, hx⟩ := exists_boundaryPos (m := m) (n := n) (p.cast h.symm)
  obtain ⟨y, hy⟩ := exists_boundaryPos p
  have hp : (⟨boundaryPos x, boundaryPos_lt x⟩ : Fin (m + n)).cast h = p := Fin.ext hx
  have hp' : (⟨boundaryPos y, boundaryPos_lt y⟩ : Fin (m' + n')) = p := Fin.ext hy
  rw [← hp, cast_partner, rowMatching_partner, hp, ← hp', rowMatching_partner]
  exact boundaryPos_bend h d x y (hy.trans hx.symm)

/-- A colouring of the places along the boundary is constant on the strands of a diagram exactly
when it is constant on the strands of the bent diagram. -/
theorem compat_bend_iff {C : Type*} (h : m + n = m' + n') (d : Diagram m n) (c : ℕ → C) :
    Compat (bend h d).1 (fun y => c (boundaryPos y)) ↔
      Compat d.1 (fun x => c (boundaryPos x)) := by
  constructor
  · intro H x
    obtain ⟨y, hy⟩ := exists_boundaryPos (m := m') (n := n') ⟨boundaryPos x, by
      rw [← h]; exact boundaryPos_lt x⟩
    exact (congrArg c (boundaryPos_bend h d x y hy)).symm.trans ((H y).trans (congrArg c hy))
  · intro H y
    obtain ⟨x, hx⟩ := exists_boundaryPos (m := m) (n := n) ⟨boundaryPos y, by
      rw [h]; exact boundaryPos_lt y⟩
    exact (congrArg c (boundaryPos_bend h d x y hx.symm)).trans ((H x).trans (congrArg c hx))

/-- **Nested caps.** The top strands of a diagram are bent down on the right by nested caps. -/
theorem bend_eq_comp_rainbowCap (d : Diagram m n) :
    (bend rfl : Diagram m n ≃ Diagram (m + n) 0) d =
        (d.tensor (Diagram.id n)).comp (Diagram.rainbowCap n) ∧
      (d.tensor (Diagram.id n)).loops (Diagram.rainbowCap n) = 0 := by
  have key : ∀ (X : Fin (m + n) → Bool) (Z : Fin 0 → Bool),
      Compat ((bend rfl : Diagram m n ≃ Diagram (m + n) 0) d).1 (Sum.elim X Z) ↔
        Compat d.1 (Sum.elim (fun i => X (Fin.castAdd n i)) fun j => X (Fin.natAdd m j.rev)) := by
    intro X Z
    let c : ℕ → Bool := fun p => if h : p < m + n then X ⟨p, h⟩ else false
    have h1 : Sum.elim X Z = fun y => c (boundaryPos y) := by
      funext y
      rcases y with i | j
      · change X i = if h : (i : ℕ) < m + n then X ⟨i, h⟩ else false
        rw [dif_pos i.isLt]
      · exact j.elim0
    have h2 : (Sum.elim (fun i => X (Fin.castAdd n i)) fun j => X (Fin.natAdd m j.rev)) =
        fun x => c (boundaryPos x) := by
      funext x
      refine Eq.trans ?_ (dif_pos (boundaryPos_lt x)).symm
      rcases x with i | j
      · rfl
      · refine congrArg X (Fin.ext ?_)
        have := j.isLt
        rw [Fin.val_natAdd, Fin.val_rev]
        simp only [boundaryPos_inr]
        omega
    rw [h1, h2]
    exact compat_bend_iff _ d c
  have hid : ∀ (X : Fin (m + n) → Bool) (Y : Fin (n + n) → Bool),
      Compat (d.tensor (Diagram.id n)).1 (Sum.elim X Y) ↔
        Compat d.1 (Sum.elim (fun i => X (Fin.castAdd n i)) fun j => Y (Fin.castAdd n j)) ∧
          ∀ j, X (Fin.natAdd m j) = Y (Fin.natAdd n j) := by
    intro X Y
    refine (forall_tensorPartner_elim_iff d.1 (idPartner n) X Y).trans ?_
    rw [forall_idPartner_iff]
    rfl
  have hcap : ∀ (Y : Fin (n + n) → Bool) (Z : Fin 0 → Bool),
      Compat (Diagram.rainbowCap n).1 (Sum.elim Y Z) ↔
        ∀ j : Fin n, Y (Fin.castAdd n j) = Y (Fin.natAdd n j.rev) := by
    intro Y Z
    have hrev : ∀ j : Fin n, Fin.rev (Fin.natAdd n j.rev) = Fin.castAdd n j := fun j =>
      Fin.ext (by have := j.isLt; simp only [Fin.val_rev, Fin.val_natAdd, Fin.val_castAdd]; omega)
    constructor
    · intro h j
      have := h (inl (Fin.natAdd n j.rev))
      change Y (Fin.rev (Fin.natAdd n j.rev)) = Y (Fin.natAdd n j.rev) at this
      rwa [hrev] at this
    · rintro h (p | p)
      · change Y p.rev = Y p
        induction p using Fin.addCases with
        | left j => rw [h, ← hrev, Fin.rev_rev]
        | right j =>
          have := hrev j.rev
          rw [Fin.rev_rev] at this
          rw [this, h, Fin.rev_rev]
      · exact p.elim0
  have := stack_eq_of_compat (σ := (d.tensor (Diagram.id n)).1) (τ := (Diagram.rainbowCap n).1)
    (g := ((bend rfl : Diagram m n ≃ Diagram (m + n) 0) d).1) (Diagram.isPairing _)
    (Diagram.isPairing _) (Diagram.isPairing _) ?_ ?_ ?_
  · exact ⟨Subtype.ext (congrArg Prod.fst this).symm, congrArg Prod.snd this⟩
  · intro X Y Z h1 h2
    rw [hid] at h1
    rw [hcap] at h2
    rw [key]
    simpa only [h1.2, h2] using h1.1
  · intro X Z h
    rw [key] at h
    refine ⟨Fin.append (fun j => X (Fin.natAdd m j.rev)) fun j => X (Fin.natAdd m j), ?_, ?_⟩
    · rw [hid]
      simpa only [Fin.append_left, Fin.append_right, implies_true, and_true] using h
    · rw [hcap]
      simp only [Fin.append_left, Fin.append_right, implies_true]
  · intro X Y Y' Z h1 h2 h3 h4
    rw [hid] at h1 h3
    rw [hcap] at h2 h4
    funext p
    induction p using Fin.addCases with
    | left j => rw [h2, h4, ← h1.2, ← h3.2]
    | right j => rw [← h1.2, ← h3.2]

/-- Bending on the left keeps the place of every point along the boundary, read counterclockwise
from the last top point. -/
theorem bendLeft_boundaryPos (h : m + n = m' + n') (d : Diagram m n) (x : Fin m ⊕ Fin n)
    (y : Fin m' ⊕ Fin n')
    (hxy : boundaryPos (rotEquiv m' n' y) = boundaryPos (rotEquiv m n x)) :
    boundaryPos (rotEquiv m' n' ((bendLeft h d).1 y)) = boundaryPos (rotEquiv m n (d.1 x)) := by
  have h' : n + m = n' + m' := by omega
  have e := boundaryPos_bend h' d.rot (rotEquiv m n x) (rotEquiv m' n' y) hxy
  have e1 : (bendLeft h d).1 y = rotEquiv n' m' ((bend h' d.rot).1 (rotEquiv m' n' y)) := rfl
  have e2 : d.rot.1 (rotEquiv m n x) = rotEquiv m n (d.1 (rotEquiv n m (rotEquiv m n x))) := rfl
  rw [e1, rotEquiv_rotEquiv, e, e2, rotEquiv_rotEquiv]

/-- The bottom points in the opposite order, and the top points after them. -/
def leftPlace : Fin m ⊕ Fin n → Fin 0 ⊕ Fin (m + n) :=
  Sum.elim (fun i => inr (Fin.castAdd n i.rev)) fun j => inr (Fin.natAdd m j)

/-- If all bottom strands are bent up on the left, then the bottom points come first, in the
opposite order, and the top points keep their order after them. -/
theorem bendLeft_apply (d : Diagram m n) (x : Fin m ⊕ Fin n) :
    (bendLeft (Nat.zero_add (m + n)).symm d).1 (leftPlace x) = leftPlace (d.1 x) := by
  have he : ∀ x : Fin m ⊕ Fin n,
      boundaryPos (rotEquiv 0 (m + n) (leftPlace x)) = boundaryPos (rotEquiv m n x) := by
    rintro (i | j)
    · change ((Fin.castAdd n i.rev).rev : ℕ) = boundaryPos (inr i.rev)
      have := i.isLt
      rw [boundaryPos_inr, Fin.val_rev, Fin.val_castAdd, Fin.val_rev]
      omega
    · change ((Fin.natAdd m j).rev : ℕ) = (j.rev : ℕ)
      rw [Fin.val_rev, Fin.val_natAdd, Fin.val_rev]
      omega
  apply (rotEquiv 0 (m + n)).injective
  apply boundaryPos_injective
  rw [he]
  exact bendLeft_boundaryPos _ d x (leftPlace x) (he x)

/-- The right side and the left side differ: three bottom points, the first two joined by an arc,
and a strand from the third one to the top.  Bending one bottom strand up on the right gives a cup
and a cap, and bending one up on the left gives two vertical strands. -/
theorem bend_capAt :
    (bend rfl : Diagram 3 1 ≃ Diagram 2 2) (capAt 0 (Nat.zero_le 1)) =
        Diagram.cupCap 0 (by decide) ∧
      (bendLeft rfl : Diagram 3 1 ≃ Diagram 2 2) (capAt 0 (Nat.zero_le 1)) = Diagram.id 2 := by
  decide

end Published2.TemperleyLieb.BendSanity
