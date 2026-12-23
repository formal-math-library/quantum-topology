import Canon.Topology.PiecewiseLinear.Pachner

namespace SimplexOrientation.setoid

/-- The sign that the relation takes, of the permutation `e'⁻¹ ∘ e` of positions, equals the
sign of the permutation `e' ∘ e⁻¹` of the vertices that carries the ordering `e` to `e'` (the
two are conjugate up to inverse). The source's statement concerns the second of these.
See more: Carqueville–Runkel–Schaumann, Orbifolds of defect TQFTs, §3.1, unnumbered, prose. -/
theorem sign_trans_symm_eq_sign_symm_trans {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (e e' : Fin (n + 1) ≃ V) :
    Equiv.Perm.sign (e.trans e'.symm) = Equiv.Perm.sign (e.symm.trans e') := by
  have h : e.symm.trans e' = e.permCongr (e.trans e'.symm).symm := by
    ext x; simp [Equiv.permCongr_apply]
  rw [h, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_symm]

/-- Two orderings are related by the module's relation exactly when the vertex permutation
`e' ∘ e⁻¹` that carries one to the other is even. This is the form in which the source states
the relation.
See more: Carqueville–Runkel–Schaumann, Orbifolds of defect TQFTs, §3.1, unnumbered, prose. -/
theorem r_iff_sign_symm_trans {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (e e' : Fin (n + 1) ≃ V) :
    (SimplexOrientation.setoid V n).r e e' ↔ Equiv.Perm.sign (e.symm.trans e') = 1 := by
  rw [← sign_trans_symm_eq_sign_symm_trans]
  rfl

/-- Two orderings are related by the module's relation exactly when an even permutation `σ` of
the vertices carries the first to the second (`e' = σ ∘ e`). This matches the source's
description of the relation.
See more: Carqueville–Runkel–Schaumann, Orbifolds of defect TQFTs, §3.1, unnumbered, prose. -/
theorem r_iff_exists_even_perm {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (e e' : Fin (n + 1) ≃ V) :
    (SimplexOrientation.setoid V n).r e e' ↔
      ∃ σ : Equiv.Perm V, Equiv.Perm.sign σ = 1 ∧ e.trans σ = e' := by
  rw [r_iff_sign_symm_trans]
  constructor
  · intro h
    exact ⟨e.symm.trans e', h, by ext; simp⟩
  · rintro ⟨σ, hσ, rfl⟩
    have : e.symm.trans (e.trans σ) = σ := by ext; simp
    rw [this, hσ]

/-- For a total order `o` on a vertex set of `n + 1` elements, an enumeration
`e : Fin (n + 1) ≃ V` is increasing for `o` exactly when it is the order isomorphism from
`Fin (n + 1)` (so that isomorphism is the only one). This is how a total order of the vertices
given in the source is read as an ordering.
See more: Carqueville–Runkel–Schaumann, Orbifolds of defect TQFTs, §3.1, unnumbered, prose. -/
theorem eq_orderIsoFinOfCardEq_iff (V : Type*) [Fintype V] (n : ℕ)
    (h : Fintype.card V = n + 1) (o : LinearOrder V) (e : Fin (n + 1) ≃ V) :
    (∀ i j : Fin (n + 1), o.le (e i) (e j) ↔ i ≤ j) ↔
      e = (@Fintype.orderIsoFinOfCardEq V o _ _ h).toEquiv := by
  constructor
  · intro he
    let eo : @OrderIso (Fin (n + 1)) V _ o.toLE := ⟨e, fun {a b} => he a b⟩
    have := @Subsingleton.elim _ (@OrderIso.subsingleton_of_wellFoundedLT _ _ _ _ o.toPreorder)
      (@Fintype.orderIsoFinOfCardEq V o _ _ h) eo
    rw [this]
  · rintro rfl i j
    exact (@Fintype.orderIsoFinOfCardEq V o _ _ h).map_rel_iff

/-- The total orders on a vertex set of `n + 1` elements correspond one to one to the orderings
`Fin (n + 1) ≃ V` that the module's relation compares: each order is sent to its order
isomorphism from `Fin (n + 1)`.
See more: Carqueville–Runkel–Schaumann, Orbifolds of defect TQFTs, §3.1, unnumbered, prose. -/
theorem bijective_orderIsoFinOfCardEq (V : Type*) [Fintype V] (n : ℕ)
    (h : Fintype.card V = n + 1) :
    Function.Bijective fun o : LinearOrder V =>
      (@Fintype.orderIsoFinOfCardEq V o _ _ h).toEquiv := by
  constructor
  · intro o o' hoo
    have h1 := (eq_orderIsoFinOfCardEq_iff V n h o _).2 rfl
    have h2 := (eq_orderIsoFinOfCardEq_iff V n h o' _).2 rfl
    simp only at hoo
    rw [← hoo] at h2
    apply LinearOrder.ext
    intro x y
    have key := (h1 ((@Fintype.orderIsoFinOfCardEq V o _ _ h).toEquiv.symm x)
      ((@Fintype.orderIsoFinOfCardEq V o _ _ h).toEquiv.symm y)).trans (h2 _ _).symm
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at key
    exact key
  · intro e
    refine ⟨LinearOrder.lift' e.symm e.symm.injective, ?_⟩
    symm
    rw [← eq_orderIsoFinOfCardEq_iff]
    intro i j
    show e.symm (e i) ≤ e.symm (e j) ↔ i ≤ j
    simp

end SimplexOrientation.setoid

namespace SimplexOrientation

/-- Two orderings give the same orientation exactly when an even permutation `σ` of the
vertices carries the first to the second.
See more: Douglas–Reutter, Fusion 2-categories and 4-manifolds, §3.3, parenthetical recall, p. 63.
-/
theorem mk_eq_mk_iff_exists_even_perm {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (e e' : Fin (n + 1) ≃ V) :
    (Quotient.mk (SimplexOrientation.setoid V n) e : SimplexOrientation V n) = Quotient.mk _ e' ↔
      ∃ σ : Equiv.Perm V, Equiv.Perm.sign σ = 1 ∧ e.trans σ = e' :=
  Quotient.eq.trans (SimplexOrientation.setoid.r_iff_exists_even_perm e e')

/-- Two orderings give the same orientation exactly when the vertex permutation `e' ∘ e⁻¹` is
even.
See more: Carqueville–Runkel–Schaumann, Orbifolds of defect TQFTs, §3.1, unnumbered, prose. -/
theorem mk_eq_mk_iff_sign_symm_trans {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}
    (e e' : Fin (n + 1) ≃ V) :
    (Quotient.mk (SimplexOrientation.setoid V n) e : SimplexOrientation V n) = Quotient.mk _ e' ↔
      Equiv.Perm.sign (e.symm.trans e') = 1 :=
  Quotient.eq.trans (SimplexOrientation.setoid.r_iff_sign_symm_trans e e')

/-- Every orientation of a simplex whose vertex set has `n + 1` elements is the class of a total
order of its vertices, read as its order isomorphism from `Fin (n + 1)`.
See more: Carqueville–Runkel–Schaumann, Orbifolds of defect TQFTs, §3.1, unnumbered, prose. -/
theorem exists_linearOrder_eq_mk (V : Type*) [Fintype V] (n : ℕ) (h : Fintype.card V = n + 1)
    (x : SimplexOrientation V n) :
    ∃ o : LinearOrder V,
      x = Quotient.mk _ (@Fintype.orderIsoFinOfCardEq V o _ _ h).toEquiv := by
  induction x using Quotient.inductionOn with
  | h e =>
    obtain ⟨o, ho⟩ := (SimplexOrientation.setoid.bijective_orderIsoFinOfCardEq V n h).2 e
    exact ⟨o, congrArg (Quotient.mk _) ho.symm⟩

/-- An `n`-simplex with `n ≥ 1` (vertex set of `n + 1` elements) has exactly two orientations.
Only the count is stated; the source also names the opposite orientation, which is not defined
here.
See more: Douglas–Reutter, Fusion 2-categories and 4-manifolds, §3.3, parenthetical recall, p. 63.
-/
theorem natCard_eq_two (V : Type*) (n : ℕ) (hV : Nat.card V = n + 1) (hn : 1 ≤ n) :
    Nat.card (SimplexOrientation V n) = 2 := by
  have : Finite V := Nat.finite_of_card_ne_zero (by omega)
  let e₀ : Fin (n + 1) ≃ V := ((Finite.equivFin V).trans (finCongr hV)).symm
  let f : SimplexOrientation V n → ℤˣ := Quotient.lift (fun e => Equiv.Perm.sign (e.trans e₀.symm))
    (fun e e' (h : Equiv.Perm.sign (e.trans e'.symm) = 1) => by
      have : e.trans e₀.symm = (e.trans e'.symm).trans (e'.trans e₀.symm) := by ext; simp
      rw [this, Equiv.Perm.sign_trans, h, mul_one])
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      induction a using Quotient.inductionOn with
      | h e =>
      induction b using Quotient.inductionOn with
      | h e' =>
      apply Quotient.sound
      change Equiv.Perm.sign (e.trans e₀.symm) = Equiv.Perm.sign (e'.trans e₀.symm) at hab
      change Equiv.Perm.sign (e.trans e'.symm) = 1
      have : e.trans e'.symm = (e.trans e₀.symm).trans (e'.trans e₀.symm).symm := by ext; simp
      rw [this, Equiv.Perm.sign_trans, Equiv.Perm.sign_symm, hab, Int.units_mul_self]
    · intro s
      rcases Int.units_eq_one_or s with rfl | rfl
      · exact ⟨Quotient.mk _ e₀, by
          change Equiv.Perm.sign (e₀.trans e₀.symm) = 1
          simp⟩
      · have h01 : (0 : Fin (n + 1)) ≠ ⟨1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this
        refine ⟨Quotient.mk _ ((Equiv.swap 0 ⟨1, by omega⟩).trans e₀), ?_⟩
        change Equiv.Perm.sign (((Equiv.swap 0 ⟨1, by omega⟩).trans e₀).trans e₀.symm) = -1
        rw [Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.trans_refl,
          Equiv.Perm.sign_swap h01]
  rw [Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_units_int]

/-- The same count stated with a `Fintype` vertex set: an `n`-simplex with `n ≥ 1` whose vertex
set has `n + 1` elements has exactly two orientations (a corollary of `natCard_eq_two`).
See more: Douglas–Reutter, Fusion 2-categories and 4-manifolds, §3.3, parenthetical recall, p. 63.
-/
theorem natCard_eq_two_of_card_eq (V : Type*) [Fintype V] (n : ℕ)
    (hV : Fintype.card V = n + 1) (hn : 1 ≤ n) :
    Nat.card (SimplexOrientation V n) = 2 :=
  natCard_eq_two V n (by rw [Nat.card_eq_fintype_card, hV]) hn

end SimplexOrientation
