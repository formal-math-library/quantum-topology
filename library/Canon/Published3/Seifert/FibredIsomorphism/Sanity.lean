/-
Tests of the fibre-preserving isomorphisms of groups of Seifert fibre spaces with boundary.
-/
import Canon.Published3.Seifert.BorderedGroup.Sanity
import Canon.Published3.Seifert.FibredIsomorphism

/-!
# Fibre-preserving isomorphisms, tested

Fibre-preserving isomorphisms are those that preserve the fibre and take the subgroups of the
boundary tori to conjugates of such subgroups.  Inner automorphisms and a twist of the thickened
torus along a vertical annulus are of this kind, the exchange of its two circle factors is not.
-/

namespace Published3.FibredIsomorphismSanity

open Published3.Seifert BorderedGroup BorderedGroupSanity Multiplicative

section General

variable {o o' : Bool} {g g' n n' r r' : ℕ} {p : Fin r → ℕ × ℤ} {p' : Fin r' → ℕ × ℤ}
  {φ : BorderedGroup o g n p ≃* BorderedGroup o' g' n' p'} {σ : Fin n ≃ Fin n'}

/-- A conjugate of the fibre is the fibre or its inverse. -/
theorem exists_conj_fibre (y : BorderedGroup o g n p) :
    ∃ ε : ℤˣ, y * fibre * y⁻¹ = fibre ^ (ε : ℤ) :=
  ⟨orientationCharacter p y⁻¹, by rw [← conj_fibre, inv_inv]⟩

/-- Inner automorphisms are fibre-preserving. -/
theorem isFibredIsomorphism_conj (y : BorderedGroup o g n p) :
    IsFibredIsomorphism (MulAut.conj y) (Equiv.refl (Fin n)) := by
  refine ⟨?_, fun j => ⟨1, 0, ?_⟩⟩
  · obtain ⟨ε, h⟩ := exists_conj_fibre y
    rw [MulAut.conj_apply, h]
    rcases Int.units_eq_one_or ε with rfl | rfl
    exacts [Or.inl (zpow_one _), Or.inr (zpow_neg_one _)]
  · rw [Units.val_one, zpow_one, zpow_zero, mul_one]
    exact isConj_iff.2 ⟨y, rfl⟩

/-- The elements of a conjugate of the subgroup of a boundary torus. -/
theorem mem_map_conj {x y : BorderedGroup o g n p} {j : Fin n} :
    x ∈ (boundarySubgroup j).map (MulAut.conj y).toMonoidHom ↔
      ∃ a b : ℤ, x = y * (boundaryLoop j ^ a * fibre ^ b) * y⁻¹ := by
  rw [← range_boundaryHom]
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨v.toAdd 0, v.toAdd 1, rfl⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨_, ⟨ofAdd ![a, b], rfl⟩, rfl⟩

/-- The elements of the image of the subgroup of a boundary torus. -/
theorem mem_map_iff {x : BorderedGroup o' g' n' p'} {j : Fin n} :
    x ∈ (boundarySubgroup j).map φ.toMonoidHom ↔
      ∃ a b : ℤ, x = φ (boundaryLoop j) ^ a * φ fibre ^ b := by
  rw [← range_boundaryHom]
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨v.toAdd 0, v.toAdd 1, by simp [boundaryHom]⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨_, ⟨ofAdd ![a, b], rfl⟩, by simp [boundaryHom]⟩

/-- **The peripheral structure**: if the boundary tori are incompressible, an isomorphism is
fibre-preserving exactly if it takes the fibre to the fibre or its inverse and the subgroups of the
boundary tori to conjugates of such subgroups. -/
theorem isFibredIsomorphism_iff
    (hi : ∀ j, Function.Injective (boundaryHom j : _ →* BorderedGroup o' g' n' p')) :
    IsFibredIsomorphism φ σ ↔ (φ fibre = fibre ∨ φ fibre = fibre⁻¹) ∧ ∀ j, ∃ y,
      (boundarySubgroup j).map φ.toMonoidHom =
        (boundarySubgroup (σ j)).map (MulAut.conj y).toMonoidHom := by
  have hs : φ fibre = fibre ∨ φ fibre = fibre⁻¹ ↔ ∃ s : ℤˣ, φ fibre = fibre ^ (s : ℤ) := by
    constructor
    · rintro (h | h)
      exacts [⟨1, by simpa using h⟩, ⟨-1, by simpa using h⟩]
    · rintro ⟨s, h⟩
      rcases Int.units_eq_one_or s with rfl | rfl
      exacts [Or.inl (by simpa using h), Or.inr (by simpa using h)]
  have hu (s : ℤˣ) : (s : ℤ) * s = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hc (j) : Commute (boundaryLoop j : BorderedGroup o' g' n' p') fibre :=
    commute_boundaryLoop_fibre j
  have hy' {y : BorderedGroup o' g' n' p'} {δ : ℤˣ} (h : y * fibre * y⁻¹ = fibre ^ (δ : ℤ))
      (m : ℤ) : (fibre : BorderedGroup o' g' n' p') ^ m = y * fibre ^ (δ * m) * y⁻¹ := by
    rw [← conj_zpow, h, ← zpow_mul, ← mul_assoc, hu, one_mul]
  constructor
  · refine fun h => ⟨h.map_fibre, fun j => ?_⟩
    obtain ⟨s, hs⟩ := hs.1 h.map_fibre
    obtain ⟨ε, k, hk⟩ := h.map_boundaryLoop j
    obtain ⟨y, hy⟩ := isConj_iff.1 hk
    obtain ⟨δ, hδ⟩ := exists_conj_fibre y
    refine ⟨y, le_antisymm (fun x hx => ?_) fun x hx => ?_⟩
    · obtain ⟨a, b, rfl⟩ := mem_map_iff.1 hx
      refine mem_map_conj.2 ⟨ε * a, k * a + δ * (s * b), ?_⟩
      rw [← hy, hs, ← zpow_mul, hy' hδ (s * b), conj_zpow, ((hc _).zpow_zpow _ _).mul_zpow,
        zpow_add, ← zpow_mul, ← zpow_mul]
      group
    · obtain ⟨a, b, rfl⟩ := mem_map_conj.1 hx
      refine mem_map_iff.2 ⟨ε * a, s * (δ * (b - k * (ε * a))), ?_⟩
      rw [← hy, hs, ← zpow_mul, ← mul_assoc (s : ℤ), hu, one_mul,
        hy' hδ (δ * _), ← mul_assoc (δ : ℤ), hu, one_mul, conj_zpow,
        ((hc _).zpow_zpow _ _).mul_zpow, ← zpow_mul, ← zpow_mul, ← mul_assoc (ε : ℤ), hu, one_mul,
        zpow_sub]
      group
  · rintro ⟨h, h'⟩
    refine ⟨h, fun j => ?_⟩
    obtain ⟨s, hs⟩ := hs.1 h
    obtain ⟨y, hy⟩ := h' j
    obtain ⟨δ, hδ⟩ := exists_conj_fibre y
    obtain ⟨a, b, hab⟩ := mem_map_conj.1 (hy ▸ mem_map_iff.2 ⟨1, 0, rfl⟩)
    obtain ⟨c, d, hcd⟩ := mem_map_iff.1 (hy.symm ▸ mem_map_conj.2 ⟨1, 0, rfl⟩)
    rw [zpow_one, zpow_zero, mul_one] at hab hcd
    have h1 : (boundaryLoop (σ j) : BorderedGroup o' g' n' p') =
        boundaryLoop (σ j) ^ (a * c) * fibre ^ (b * c + δ * (s * d)) := by
      rw [hab, hs, ← zpow_mul, hy' hδ (s * d), conj_zpow, ((hc _).zpow_zpow _ _).mul_zpow,
        ← zpow_mul, ← zpow_mul] at hcd
      refine mul_left_cancel (a := y) (mul_right_cancel (b := y⁻¹) (hcd.trans ?_))
      rw [zpow_add]
      group
    have h2 : boundaryHom (σ j) (ofAdd ![1, 0]) =
        (boundaryHom (σ j) (ofAdd ![a * c, b * c + δ * (s * d)]) : BorderedGroup o' g' n' p') := by
      simpa [boundaryHom] using h1
    have h3 : 1 = a * c := congrFun (congrArg toAdd (hi _ h2)) 0
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h3.symm with rfl | rfl
    · exact ⟨1, b, isConj_iff.2 ⟨y, hab.symm⟩⟩
    · exact ⟨-1, b, isConj_iff.2 ⟨y, hab.symm⟩⟩

end General

section ThickenedTorus

/-- The boundary circles of an annulus are inverse to each other. -/
theorem boundaryLoop_annulus :
    (boundaryLoop 1 : BorderedGroup true 0 2 ![]) = (boundaryLoop 0)⁻¹ := by
  have h := (relations (o := true) (g := 0) (n := 2) ![]).2
  simp only [orbifoldWord, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    map_mul, FreeGroup.map.of] at h
  exact eq_inv_of_mul_eq_one_right h

/-- The automorphisms of the group of the thickened torus are the invertible matrices. -/
theorem exists_automorphism (e : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ)) :
    ∃ φ : BorderedGroup true 0 2 ![] ≃* BorderedGroup true 0 2 ![],
      ∀ v, φ (boundaryHom 0 (ofAdd v)) = boundaryHom 0 (ofAdd (e v)) := by
  let b := MulEquiv.ofBijective _ bijective_boundaryHom_annulus
  refine ⟨b.symm.trans (e.toMultiplicative.trans b), fun v => ?_⟩
  change b (e.toMultiplicative (b.symm (b (ofAdd v)))) = _
  rw [b.symm_apply_apply]
  rfl

/-- **A twist** of the thickened torus along a vertical annulus is fibre-preserving. -/
theorem exists_twist : ∃ φ : BorderedGroup true 0 2 ![] ≃* BorderedGroup true 0 2 ![],
    φ (boundaryLoop 0) = boundaryLoop 0 * fibre ∧ IsFibredIsomorphism φ (Equiv.refl _) := by
  obtain ⟨φ, hφ⟩ := exists_automorphism
    { toFun v := ![v 0, v 0 + v 1]
      invFun v := ![v 0, v 1 - v 0]
      left_inv v := by ext i; fin_cases i <;> simp
      right_inv v := by ext i; fin_cases i <;> simp
      map_add' v w := by ext i; fin_cases i <;> simp [add_add_add_comm] }
  have h0 : φ (boundaryLoop 0) = boundaryLoop 0 * fibre := by
    simpa [boundaryHom] using hφ ![1, 0]
  have h1 : φ fibre = fibre := by simpa [boundaryHom] using hφ ![0, 1]
  refine ⟨φ, h0, Or.inl h1, fun j => ?_⟩
  match j with
  | 0 =>
    refine ⟨1, 1, ?_⟩
    rw [h0, Units.val_one, zpow_one, zpow_one]
    exact IsConj.refl _
  | 1 =>
    refine ⟨1, -1, ?_⟩
    change IsConj (boundaryLoop 1 ^ (1 : ℤ) * fibre ^ (-1 : ℤ)) (φ (boundaryLoop 1))
    rw [boundaryLoop_annulus, map_inv, h0, (commute_boundaryLoop_fibre 0).eq, mul_inv_rev, zpow_one,
      zpow_neg_one]

/-- **The exchange** of the two circle factors of the thickened torus is not. -/
theorem exists_exchange : ∃ φ : BorderedGroup true 0 2 ![] ≃* BorderedGroup true 0 2 ![],
    φ (boundaryLoop 0) = fibre ∧ φ fibre = boundaryLoop 0 ∧ ∀ σ, ¬ IsFibredIsomorphism φ σ := by
  obtain ⟨φ, hφ⟩ := exists_automorphism
    { toFun v := ![v 1, v 0]
      invFun v := ![v 1, v 0]
      left_inv v := by ext i; fin_cases i <;> simp
      right_inv v := by ext i; fin_cases i <;> simp
      map_add' v w := by ext i; fin_cases i <;> simp }
  have h0 : φ (boundaryLoop 0) = fibre := by simpa [boundaryHom] using hφ ![1, 0]
  have h1 : φ fibre = boundaryLoop 0 := by simpa [boundaryHom] using hφ ![0, 1]
  have h2 (k : ℤ) : (boundaryLoop 0 : BorderedGroup true 0 2 ![]) ≠ fibre ^ k := fun h => by
    have h : boundaryHom 0 (ofAdd ![1, 0]) =
        (boundaryHom 0 (ofAdd ![0, k]) : BorderedGroup true 0 2 ![]) := by
      simpa [boundaryHom] using h
    exact absurd (congrFun (congrArg toAdd (bijective_boundaryHom_annulus.1 h)) 0) one_ne_zero
  refine ⟨φ, h0, h1, fun σ h => ?_⟩
  rcases h.map_fibre with h | h
  · exact h2 1 (by rw [← h1, h, zpow_one])
  · exact h2 (-1) (by rw [← h1, h, zpow_neg_one])

end ThickenedTorus

/-- In the product of a disc with two holes and a circle no two boundary tori are matched by the
identity. -/
theorem eq_one_of_refl {σ : Equiv.Perm (Fin 3)}
    (h : IsFibredIsomorphism (MulEquiv.refl (BorderedGroup true 0 3 ![])) σ) : σ = 1 := by
  refine Equiv.ext fun j => by_contra fun hj => ?_
  let c (i : Fin 3) : ℤ := if i = σ j then 0 else if i = j then 1 else -1
  have hc : ∀ i k : Fin 3, i ≠ k → ∑ l, (if l = i then 0 else if l = k then 1 else -1 : ℤ) = 0 := by
    decide
  obtain ⟨f, hf, hf'⟩ := exists_hom (o := true) (g := 0) (n := 3) (p := ![])
    (fun x => match x with
      | .a i => ofAdd (c (i.cast (zero_add 3)))
      | .u j => j.elim0
      | .v j => j.elim0) 1
    (fun x => by simp) (fun i => i.elim0) (by
      have h := hc (σ j) j hj
      rw [Fin.sum_univ_three] at h
      simpa [orbifoldWord, List.ofFn_succ, ← ofAdd_add, ← add_assoc] using h)
  obtain ⟨ε, k, hk⟩ := h.map_boundaryLoop j
  have h1 (i : Fin 3) : f (boundaryLoop i) = ofAdd (c i) := by
    refine (hf' _).trans (congrArg (fun i => ofAdd (c i)) (Fin.ext (zero_add _)))
  have h2 := isConj_iff_eq.1 (f.map_isConj hk)
  rw [map_mul, map_zpow, map_zpow, hf, one_zpow, mul_one, MulEquiv.refl_apply, h1, h1] at h2
  have h3 : (ε : ℤ) * c (σ j) = c j := congrArg toAdd h2
  exact hj (Eq.symm (by simpa [c] using h3))

end Published3.FibredIsomorphismSanity
