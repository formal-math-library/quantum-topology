import Canon.Published3.Surface.FlagSurface
import Canon.CombinatorialMap.Basic
import Canon.Lemmas.Links3.Surface.FlagSurface
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Bool

/-!
# Tests for surfaces given by flags
-/

namespace Published3.FlagSurfaceSanity

variable {Φ : Type*}

/-! ### Examples -/

/-- A function that a permutation preserves is constant on its cycles. -/
private theorem eq_of_sameCycle {α β : Type*} {f : Equiv.Perm α} {g : α → β}
    (h : ∀ a, g (f a) = g a) {a b : α} (hab : f.SameCycle a b) : g a = g b := by
  obtain ⟨i, rfl⟩ := hab
  induction i with
  | zero => rfl
  | succ i ih => rw [add_comm, zpow_add, Equiv.Perm.mul_apply, zpow_one, h, ← ih]
  | pred i ih =>
    rw [ih, ← h ((f ^ (-(i : ℤ) - 1)) a), ← Equiv.Perm.mul_apply, ← zpow_one_add]
    congr 2
    simp

/-- **Closed oriented surfaces.**  The flags of a combinatorial map are its darts, each seen from
the left or from the right, and the Euler characteristic is that of the map. -/
theorem closed_oriented {D V E F : Type*} [Finite D] (M : CombinatorialMapB D V E F) :
    ∃ S : FlagSurface (D × Bool),
      (∀ d, S.switch 0 (d, true) = (M.flip d, false)) ∧
      (∀ d, S.switch 1 (d, true) = (M.rot d, false)) ∧
      (∀ d, S.switch 2 (d, true) = (d, false)) ∧
      S.eulerChar = (Nat.card V : ℤ) - Nat.card E + Nat.card F := by
  let r₀ : Equiv.Perm (D × Bool) := M.flip.prodCongr Equiv.boolNot
  let r₁ : Equiv.Perm (D × Bool) :=
    { toFun := fun x => if x.2 then (M.rot x.1, false) else (M.rot.symm x.1, true)
      invFun := fun x => if x.2 then (M.rot x.1, false) else (M.rot.symm x.1, true)
      left_inv := by rintro ⟨d, _ | _⟩ <;> simp
      right_inv := by rintro ⟨d, _ | _⟩ <;> simp }
  let r₂ : Equiv.Perm (D × Bool) := (Equiv.refl D).prodCongr Equiv.boolNot
  let S : FlagSurface (D × Bool) :=
    { switch := ![r₀, r₁, r₂]
      switch_switch := by
        intro k
        fin_cases k
        · rintro ⟨d, b⟩
          simp [r₀, M.flip_flip]
        · rintro ⟨d, _ | _⟩ <;> simp [r₁]
        · rintro ⟨d, b⟩
          simp [r₂]
      switch_comm := by rintro ⟨d, b⟩; simp [r₀, r₂]
      switch_zero_ne := by rintro ⟨d, b⟩; simp [r₀]
      switch_one_ne := by rintro ⟨d, _ | _⟩ <;> simp [r₁]
      switch_two_ne := by rintro ⟨d, b⟩; simpa [r₀, r₂] using (M.flip_ne d).symm }
  have e0 : ∀ d, S.switch 0 (d, true) = (M.flip d, false) := fun d => rfl
  have e1 : ∀ d, S.switch 1 (d, true) = (M.rot d, false) := fun d => rfl
  have h0 : Nat.card (S.Cell 0) = Nat.card V := by
    have hb : ∀ d b, S.cellOf 0 (d, b) = S.cellOf 0 (d, true) := by
      rintro d (_ | _)
      · exact FlagSurface.cellOf_switch (S := S) (j := 2) (by decide) (d, true)
      · rfl
    refine FlagSurface.card_cell_of_name (fun x => M.vert x.1) ?_ ?_ ?_
    · intro v
      obtain ⟨d, rfl⟩ := M.vert_surjective v
      exact ⟨(d, true), rfl⟩
    · rintro j hj ⟨d, b⟩
      obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
      · cases b
        · exact (M.vert_eq_iff _ _).2 ⟨1, by simp [S, r₁]⟩
        · exact (M.vert_eq_iff _ _).2 (Equiv.Perm.sameCycle_apply_left.2 (.refl _ _))
      · rfl
    · rintro ⟨d, b⟩ ⟨d', b'⟩ h
      rw [hb, hb d']
      refine eq_of_sameCycle (g := fun d => S.cellOf 0 (d, true)) (fun d => ?_)
        ((M.vert_eq_iff _ _).1 h)
      rw [← hb _ false, ← e1]
      exact FlagSurface.cellOf_switch (by decide) _
  have h1 : Nat.card (S.Cell 1) = Nat.card E := by
    have hb : ∀ d b, S.cellOf 1 (d, b) = S.cellOf 1 (d, true) := by
      rintro d (_ | _)
      · exact FlagSurface.cellOf_switch (S := S) (j := 2) (by decide) (d, true)
      · rfl
    refine FlagSurface.card_cell_of_name (fun x => M.edge x.1) ?_ ?_ ?_
    · intro v
      obtain ⟨d, rfl⟩ := M.edge_surjective v
      exact ⟨(d, true), rfl⟩
    · rintro j hj ⟨d, b⟩
      obtain rfl | rfl : j = 0 ∨ j = 2 := by omega
      · exact (M.edge_eq_iff _ _).2 (Or.inr (M.flip_flip d).symm)
      · rfl
    · rintro ⟨d, b⟩ ⟨d', b'⟩ h
      rw [hb, hb d']
      obtain rfl | rfl := (M.edge_eq_iff _ _).1 h
      · rfl
      · rw [← hb (M.flip d) false, ← e0]
        exact (FlagSurface.cellOf_switch (by decide) _).symm
  have h2 : Nat.card (S.Cell 2) = Nat.card F := by
    have hb : ∀ d b, S.cellOf 2 (d, b) = S.cellOf 2 (if b then d else M.flip d, true) := by
      rintro d (_ | _)
      · exact (FlagSurface.cellOf_switch (S := S) (j := 0) (by decide) (d, false)).symm
      · rfl
    refine FlagSurface.card_cell_of_name
      (fun x => M.face (if x.2 then x.1 else M.flip x.1)) ?_ ?_ ?_
    · intro v
      obtain ⟨d, rfl⟩ := M.face_surjective v
      exact ⟨(d, true), rfl⟩
    · rintro j hj ⟨d, b⟩
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · cases b <;> simp [S, r₀, M.flip_flip]
      · cases b
        · exact ((M.face_eq_iff _ _).2
            ⟨1, by simp [S, r₁, M.flip_flip, Equiv.Perm.inv_def]⟩).symm
        · exact (M.face_eq_iff _ _).2 ⟨1, by simp [S, r₁, M.flip_flip, Equiv.Perm.inv_def]⟩
    · rintro ⟨d, b⟩ ⟨d', b'⟩ h
      rw [hb, hb d']
      refine eq_of_sameCycle (g := fun d => S.cellOf 2 (d, true)) (fun d => ?_)
        ((M.face_eq_iff _ _).1 h)
      have := FlagSurface.cellOf_switch (S := S) (j := 1) (k := 2) (by decide) (M.flip d, false)
      refine this.trans ((hb _ _).trans ?_)
      simp [M.flip_flip]
  refine ⟨S, fun d => rfl, fun d => rfl, fun d => rfl, ?_⟩
  rw [FlagSurface.eulerChar, h0, h1, h2]

/-- **A polygon.**  The flags of a polygon with `n` sides, none of which is glued, are the pairs of
the number `i` of a side with its first or its last end; it has `n` vertices, `n` edges and one
face, and its Euler characteristic is that of a disc. -/
theorem polygon (n : ℕ) [NeZero n] :
    ∃ S : FlagSurface (ZMod n × Bool),
      (∀ i, S.switch 0 (i, false) = (i, true)) ∧
      (∀ i, S.switch 1 (i, true) = (i + 1, false)) ∧
      (∀ x, S.switch 2 x = x) ∧
      Nat.card (S.Cell 0) = n ∧ Nat.card (S.Cell 1) = n ∧ Nat.card (S.Cell 2) = 1 ∧
      S.eulerChar = 1 := by
  let r₀ : Equiv.Perm (ZMod n × Bool) := (Equiv.refl _).prodCongr Equiv.boolNot
  let r₁ : Equiv.Perm (ZMod n × Bool) :=
    { toFun := fun x => if x.2 then (x.1 + 1, false) else (x.1 - 1, true)
      invFun := fun x => if x.2 then (x.1 + 1, false) else (x.1 - 1, true)
      left_inv := by rintro ⟨d, _ | _⟩ <;> simp
      right_inv := by rintro ⟨d, _ | _⟩ <;> simp }
  let S : FlagSurface (ZMod n × Bool) :=
    { switch := ![r₀, r₁, 1]
      switch_switch := by
        intro k
        fin_cases k
        · rintro ⟨d, b⟩
          simp [r₀]
        · rintro ⟨d, _ | _⟩ <;> simp [r₁]
        · rintro ⟨d, b⟩
          simp
      switch_comm := by rintro ⟨d, b⟩; simp
      switch_zero_ne := by rintro ⟨d, b⟩; simp [r₀]
      switch_one_ne := by rintro ⟨d, _ | _⟩ <;> simp [r₁]
      switch_two_ne := by rintro ⟨d, b⟩; simp [r₀] }
  have h0 : Nat.card (S.Cell 0) = n := by
    conv_rhs => rw [← Nat.card_zmod n]
    refine FlagSurface.card_cell_of_name (fun x => if x.2 then x.1 + 1 else x.1) ?_ ?_ ?_
    · exact fun i => ⟨(i, false), rfl⟩
    · rintro j hj ⟨d, b⟩
      obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
      · cases b <;> simp [S, r₁]
      · rfl
    · rintro ⟨d, _ | _⟩ ⟨d', _ | _⟩ h
      · obtain rfl : d = d' := h
        rfl
      · obtain rfl : d = d' + 1 := h
        exact FlagSurface.cellOf_switch (S := S) (j := 1) (by decide) (d', true)
      · obtain rfl : d + 1 = d' := h
        exact (FlagSurface.cellOf_switch (S := S) (j := 1) (by decide) (d, true)).symm
      · obtain rfl : d = d' := add_right_cancel h
        rfl
  have h1 : Nat.card (S.Cell 1) = n := by
    conv_rhs => rw [← Nat.card_zmod n]
    have hb : ∀ d b, S.cellOf 1 (d, b) = S.cellOf 1 (d, true) := by
      rintro d (_ | _)
      · exact FlagSurface.cellOf_switch (S := S) (j := 0) (by decide) (d, true)
      · rfl
    refine FlagSurface.card_cell_of_name Prod.fst ?_ ?_ ?_
    · exact fun i => ⟨(i, false), rfl⟩
    · rintro j hj ⟨d, b⟩
      obtain rfl | rfl : j = 0 ∨ j = 2 := by omega
      · rfl
      · rfl
    · rintro ⟨d, b⟩ ⟨d', b'⟩ h
      obtain rfl : d = d' := h
      rw [hb, hb d b']
  have h2 : Nat.card (S.Cell 2) = 1 := by
    have hb : ∀ d b, S.cellOf 2 (d, b) = S.cellOf 2 (d, true) := by
      rintro d (_ | _)
      · exact FlagSurface.cellOf_switch (S := S) (j := 0) (by decide) (d, true)
      · rfl
    have hd : ∀ d, S.cellOf 2 (d + 1, true) = S.cellOf 2 (d, true) := fun d =>
      (hb _ false).symm.trans (FlagSurface.cellOf_switch (S := S) (j := 1) (by decide) (d, true))
    have hm : ∀ m : ℕ, S.cellOf 2 ((m : ZMod n), true) = S.cellOf 2 (0, true) := fun m => by
      induction m with
      | zero => rw [Nat.cast_zero]
      | succ m ih => rw [Nat.cast_succ, hd, ih]
    rw [← Nat.card_unique (α := Unit)]
    refine FlagSurface.card_cell_of_name (fun _ => ()) (fun _ => ⟨(0, true), rfl⟩)
      (fun _ _ _ => rfl) ?_
    rintro ⟨d, b⟩ ⟨d', b'⟩ -
    rw [hb, hb d', ← ZMod.natCast_zmod_val d, hm, ← ZMod.natCast_zmod_val d', hm]
  exact ⟨S, fun _ => rfl, fun _ => rfl, fun _ => rfl, h0, h1, h2, by
    rw [FlagSurface.eulerChar, h0, h1, h2]; simp⟩

/-- **The projective plane.**  Gluing the two sides of a polygon with two sides by the antipodal map
gives a closed surface with one vertex, one edge and one face. -/
theorem projective_plane :
    ∃ S : FlagSurface (Bool × Bool),
      (∀ s e, S.switch 0 (s, e) = (s, !e)) ∧ (∀ s e, S.switch 1 (s, e) = (!s, !e)) ∧
      (∀ s e, S.switch 2 (s, e) = (!s, e)) ∧ S.eulerChar = 1 := by
  let S : FlagSurface (Bool × Bool) :=
    { switch := ![(Equiv.refl _).prodCongr Equiv.boolNot, Equiv.boolNot.prodCongr Equiv.boolNot,
        Equiv.boolNot.prodCongr (Equiv.refl _)]
      switch_switch := by decide
      switch_comm := by decide
      switch_zero_ne := by decide
      switch_one_ne := by decide
      switch_two_ne := by decide }
  have h : ∀ k i j : Fin 3, i ≠ j → i ≠ k → j ≠ k → Nat.card (S.Cell k) = 1 := by
    intro k i j hij hi hj
    rw [← Nat.card_unique (α := Unit)]
    refine FlagSurface.card_cell_of_name (fun _ => ()) (fun _ => ⟨(true, true), rfl⟩)
      (fun _ _ _ => rfl) fun x y _ => ?_
    have : y = x ∨ y = S.switch i x ∨ y = S.switch j x ∨ y = S.switch i (S.switch j x) := by
      revert x y i j k
      decide
    rcases this with rfl | rfl | rfl | rfl
    · rfl
    · exact (FlagSurface.cellOf_switch hi _).symm
    · exact (FlagSurface.cellOf_switch hj _).symm
    · rw [FlagSurface.cellOf_switch hi, FlagSurface.cellOf_switch hj]
  refine ⟨S, by decide, by decide, by decide, ?_⟩
  rw [FlagSurface.eulerChar, h 0 1 2, h 1 0 2, h 2 0 1] <;> decide

/-- **Two flags.**  The only surface with two flags is the disc made of a polygon with one side. -/
theorem two_flags (S : FlagSurface Bool) : S.eulerChar = 1 := by
  have h : ∀ k : Fin 3, Nat.card (S.Cell k) = 1 := by
    intro k
    obtain ⟨j, hj, hj'⟩ : ∃ j, j ≠ k ∧ ∀ x, S.switch j x ≠ x := by
      by_cases hk : k = 0
      · exact ⟨1, by omega, S.switch_one_ne⟩
      · exact ⟨0, by omega, S.switch_zero_ne⟩
    rw [← Nat.card_unique (α := Unit)]
    refine FlagSurface.card_cell_of_name (fun _ => ()) (fun _ => ⟨true, rfl⟩) (fun _ _ _ => rfl)
      fun x y _ => ?_
    by_cases hxy : y = x
    · rw [hxy]
    · rw [← FlagSurface.cellOf_switch hj x, Bool.eq_not_of_ne (hj' x), Bool.eq_not_of_ne hxy]
  rw [FlagSurface.eulerChar, h, h, h]
  decide

/-! ### Properties -/

/-- A switch keeps the cells of the two other dimensions. -/
theorem cellOf_switch (S : FlagSurface Φ) (j k : Fin 3) (h : j ≠ k) (x : Φ) :
    S.cellOf k (S.switch j x) = S.cellOf k x :=
  FlagSurface.cellOf_switch h x

/-- Two flags have the same edge just when the end and the face lead from one to the other. -/
theorem cellOf_one_eq_iff (S : FlagSurface Φ) (x y : Φ) :
    S.cellOf 1 x = S.cellOf 1 y ↔
      y = x ∨ y = S.switch 0 x ∨ y = S.switch 2 x ∨ y = S.switch 0 (S.switch 2 x) :=
  FlagSurface.cellOf_one_eq_iff

/-- **Flags of the edges.**  An edge inside the surface has four flags, one on the boundary two. -/
theorem four_mul_card_edges [Finite Φ] (S : FlagSurface Φ) :
    4 * Nat.card (S.Cell 1) = Nat.card Φ + Nat.card {x // S.switch 2 x = x} :=
  S.four_mul_card_edges

/-- **The boundary is a union of circles.**  A vertex on the boundary has just two flags on it, one
for each of the two boundary edges that leave the vertex. -/
theorem two_mul_card_boundary_vertices [Finite Φ] (S : FlagSurface Φ) :
    2 * Nat.card {v : S.Cell 0 // ∃ x, S.switch 2 x = x ∧ S.cellOf 0 x = v} =
      Nat.card {x // S.switch 2 x = x} :=
  S.two_mul_card_boundary_vertices

/-- **The largest Euler characteristic.**  That of a connected surface is at most two. -/
theorem eulerChar_le_two [Finite Φ] (S : FlagSurface Φ)
    (h : ∀ A : Set Φ, A.Nonempty → (∀ k, ∀ x ∈ A, S.switch k x ∈ A) → A = Set.univ) :
    S.eulerChar ≤ 2 := by
  have hS := S.isBorderedSurface
  have hc : _root_.FlagSurface.IsConnected (S.switch 0) (S.switch 1) (S.switch 2) := by
    intro φ ψ
    let R := _root_.FlagSurface.flagSetoid (S.switch 0) (S.switch 1) (S.switch 2)
    have hR : ∀ k x, R x (S.switch k x) := fun k x => by
      fin_cases k
      exacts [_root_.FlagSurface.flagSetoid_apply₀ _ _ _ x,
        _root_.FlagSurface.flagSetoid_apply₁ _ _ _ x, _root_.FlagSurface.flagSetoid_apply₂ _ _ _ x]
    have := h {ψ | R φ ψ} ⟨φ, R.refl' φ⟩ fun k x hx => R.trans' hx (hR k x)
    exact this.ge (Set.mem_univ ψ)
  rw [S.eulerChar_eq]
  by_cases hb : ∃ x, S.switch 2 x = x
  · obtain ⟨x, hx⟩ := hb
    exact (hS.eulerChar_le_one hc hx).trans (by decide)
  · have : _root_.FlagSurface.IsFlagSurface (S.switch 0) (S.switch 1) (S.switch 2) :=
      ⟨hS.invol₀, hS.invol₁, hS.invol₂, hS.ne₀, hS.ne₁, fun x hx => hb ⟨x, hx⟩, hS.comm, hS.ne₀₂⟩
    exact this.eulerChar_le_two hc

end Published3.FlagSurfaceSanity
