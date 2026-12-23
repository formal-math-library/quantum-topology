import Canon.Topology.Knot.FiniteType.ChordDiagram.Circular
import Canon.Topology.Knot.FiniteType.Vassiliev
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.IntervalCases

namespace CircularChordDiagramSanity

open CircularChordDiagram

/-! ### Classes are orbits of the rotations -/

/-- Moving the base point `m` times conjugates the pairing by the `m`-th power of the rotation. -/
theorem iterate_rotate_toPerm {n : ℕ} (σ : Pairing n) (m : ℕ) :
    (Pairing.rotate^[m] σ).toPerm =
      finRotate (2 * n) ^ m * σ.toPerm * (finRotate (2 * n) ^ m)⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    change finRotate (2 * n) * (Pairing.rotate^[m] σ).toPerm * (finRotate (2 * n))⁻¹ = _
    rw [ih, pow_succ']
    group

/-- Moving the base point does not change the chord diagram. -/
theorem mk_iterate_rotate {n : ℕ} (σ : Pairing n) (m : ℕ) :
    (Quot.mk _ (Pairing.rotate^[m] σ) : CircularChordDiagram n) = Quot.mk _ σ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ← ih]
    exact (Quot.sound (r := Pairing.IsRotation) rfl).symm

/-- Two pairings give the same chord diagram exactly when one is the other conjugated by a power
of the rotation `i ↦ i + 1`: the chord diagrams are the orbits of the cyclic group of rotations,
which are the orientation preserving symmetries of the cyclically ordered set of endpoints. -/
theorem mk_eq_mk_iff {n : ℕ} (σ τ : Pairing n) :
    (Quot.mk _ σ : CircularChordDiagram n) = Quot.mk _ τ ↔
      ∃ k : ℤ, τ.toPerm = finRotate (2 * n) ^ k * σ.toPerm * (finRotate (2 * n) ^ k)⁻¹ := by
  constructor
  · intro h
    have h' := Quot.eqvGen_exact h
    clear h
    induction h' with
    | rel σ τ h => exact ⟨1, by rw [show τ = σ.rotate from h, zpow_one]; rfl⟩
    | refl σ => exact ⟨0, by simp⟩
    | symm σ τ _ ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨-k, by rw [hk]; group⟩
    | trans σ τ ρ _ _ ih₁ ih₂ =>
      obtain ⟨k, hk⟩ := ih₁
      obtain ⟨l, hl⟩ := ih₂
      exact ⟨l + k, by rw [hl, hk]; group⟩
  · rintro ⟨k, hk⟩
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · have : τ = Pairing.rotate^[m] σ := by
        refine Subtype.ext (hk.trans (Eq.trans ?_ (iterate_rotate_toPerm σ m).symm))
        rw [zpow_natCast]
      rw [this, mk_iterate_rotate]
    · have : σ = Pairing.rotate^[m] τ := by
        refine Subtype.ext (Eq.trans ?_ (iterate_rotate_toPerm τ m).symm)
        rw [hk, zpow_neg, zpow_natCast]
        change σ.toPerm = _
        group
      rw [this, mk_iterate_rotate]

/-- Every chord diagram comes from a pairing. -/
theorem exists_mk_eq {n : ℕ} (D : CircularChordDiagram n) :
    ∃ σ : Pairing n, Quot.mk _ σ = D :=
  Quot.exists_rep D

/-! ### The pairings: `n` chords with `2 n` distinct ends -/

/-- The partner of the partner of an endpoint is the endpoint. -/
theorem toPerm_toPerm {n : ℕ} (σ : Pairing n) (x : Fin (2 * n)) : σ.toPerm (σ.toPerm x) = x :=
  congrFun (congrArg DFunLike.coe σ.2.1) x

/-- Order `1`: the only pairing joins the two points. -/
theorem pairing_one_eq (σ : Pairing 1) : σ.toPerm = Equiv.swap 0 1 := by
  have key : ∀ p : Equiv.Perm (Fin (2 * 1)), (∀ x, p x ≠ x) → p = Equiv.swap 0 1 := by decide
  exact key _ σ.2.2

/-- Order `2`: there are three pairings of four points, `{01, 23}`, `{02, 13}` and `{03, 12}`. -/
theorem pairing_two_cases (σ : Pairing 2) :
    σ.toPerm = Equiv.swap 0 1 * Equiv.swap 2 3 ∨ σ.toPerm = Equiv.swap 0 2 * Equiv.swap 1 3 ∨
      σ.toPerm = Equiv.swap 0 3 * Equiv.swap 1 2 := by
  have key : ∀ p : Equiv.Perm (Fin (2 * 2)), p * p = 1 → (∀ x, p x ≠ x) →
      p = Equiv.swap 0 1 * Equiv.swap 2 3 ∨ p = Equiv.swap 0 2 * Equiv.swap 1 3 ∨
        p = Equiv.swap 0 3 * Equiv.swap 1 2 := by decide
  exact key _ σ.2.1 σ.2.2

/-! ### The sets `A_0`, `A_1`, `A_2` -/

/-- There is exactly one chord diagram of order `0`, the circle without chords. -/
theorem card_zero : Nat.card (CircularChordDiagram 0) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun D E => ?_⟩, ⟨Quot.mk _ ⟨1, one_mul 1, fun x => x.elim0⟩⟩⟩
  obtain ⟨σ, rfl⟩ := exists_mk_eq D
  obtain ⟨τ, rfl⟩ := exists_mk_eq E
  exact congrArg _ (Subtype.ext (Equiv.ext fun x => x.elim0))

/-- There is exactly one chord diagram of order `1`. -/
theorem card_one : Nat.card (CircularChordDiagram 1) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun D E => ?_⟩, ⟨Quot.mk _ ⟨Equiv.swap 0 1, by decide, by decide⟩⟩⟩
  obtain ⟨σ, rfl⟩ := exists_mk_eq D
  obtain ⟨τ, rfl⟩ := exists_mk_eq E
  exact congrArg _ (Subtype.ext ((pairing_one_eq σ).trans (pairing_one_eq τ).symm))

/-- The pairings `{01, 23}` and `{03, 12}` of four points differ by a rotation, so they give the
same chord diagram: the one with two parallel chords. -/
theorem mk_eq_mk_of_parallel (σ τ : Pairing 2) (hσ : σ.toPerm = Equiv.swap 0 1 * Equiv.swap 2 3)
    (hτ : τ.toPerm = Equiv.swap 0 3 * Equiv.swap 1 2) :
    (Quot.mk _ σ : CircularChordDiagram 2) = Quot.mk _ τ := by
  rw [mk_eq_mk_iff]
  refine ⟨1, ?_⟩
  rw [hσ, hτ, zpow_one]
  decide

/-- The chord diagram with two crossing chords is not the one with two parallel chords. -/
theorem mk_ne_mk_of_crossing (σ τ : Pairing 2) (hσ : σ.toPerm = Equiv.swap 0 1 * Equiv.swap 2 3)
    (hτ : τ.toPerm = Equiv.swap 0 2 * Equiv.swap 1 3) :
    (Quot.mk _ σ : CircularChordDiagram 2) ≠ Quot.mk _ τ := by
  rw [Ne, mk_eq_mk_iff]
  rintro ⟨k, hk⟩
  rw [hσ, hτ, zpow_eq_zpow_emod' k (show finRotate (2 * 2) ^ 4 = 1 by decide)] at hk
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg k (by norm_num : ((4 : ℕ) : ℤ) ≠ 0))
  have hj4 : j < 4 := by
    have := Int.emod_lt_of_pos k (by norm_num : (0 : ℤ) < ((4 : ℕ) : ℤ))
    omega
  rw [hj, zpow_natCast] at hk
  interval_cases j <;> revert hk <;> decide

/-- There are exactly two chord diagrams of order `2`: two parallel chords and two crossing
chords. -/
theorem card_two : Nat.card (CircularChordDiagram 2) = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨Quot.mk _ ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by decide, by decide⟩,
    Quot.mk _ ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by decide, by decide⟩,
    mk_ne_mk_of_crossing _ _ rfl rfl, ?_⟩
  rw [Set.eq_univ_iff_forall]
  intro D
  obtain ⟨σ, rfl⟩ := exists_mk_eq D
  rcases pairing_two_cases σ with h | h | h
  · exact Or.inl (congrArg _ (Subtype.ext h))
  · exact Or.inr (congrArg _ (Subtype.ext h))
  · exact Or.inl (mk_eq_mk_of_parallel _ σ rfl h).symm

/-! ### Orientation matters -/

set_option maxRecDepth 4000 in
/-- The chord diagram `{01, 25, 37, 46}` of order `4` is not its mirror image `{07, 36, 15, 24}`,
the image under the reflection `i ↦ -i` of the circle: chord diagrams are taken up to the
diffeomorphisms that keep the orientation only. -/
theorem mk_ne_mk_mirror (σ τ : Pairing 4)
    (hσ : σ.toPerm = Equiv.swap 0 1 * Equiv.swap 2 5 * Equiv.swap 3 7 * Equiv.swap 4 6)
    (hτ : τ.toPerm = Equiv.swap 0 7 * Equiv.swap 3 6 * Equiv.swap 1 5 * Equiv.swap 2 4) :
    (Quot.mk _ σ : CircularChordDiagram 4) ≠ Quot.mk _ τ := by
  rw [Ne, mk_eq_mk_iff]
  rintro ⟨k, hk⟩
  rw [hσ, hτ, zpow_eq_zpow_emod' k (show finRotate (2 * 4) ^ 8 = 1 by decide)] at hk
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg k (by norm_num : ((8 : ℕ) : ℤ) ≠ 0))
  have hj8 : j < 8 := by
    have := Int.emod_lt_of_pos k (by norm_num : (0 : ℤ) < ((8 : ℕ) : ℤ))
    omega
  rw [hj, zpow_natCast] at hk
  interval_cases j <;> revert hk <;> decide

/-! ### The same chord diagrams as the classes of linear chord diagrams -/

/-- Cutting the circle at the base point: the linear chord diagram of a pairing. -/
def toLinear {n : ℕ} (σ : Pairing n) : LinearChordDiagram where
  degree := n
  pair i := if h : i < 2 * n then (σ.toPerm ⟨i, h⟩ : ℕ) else i
  pair_pair i := by
    by_cases h : i < 2 * n
    · simp only [h, dif_pos, Fin.is_lt, Fin.eta, toPerm_toPerm]
    · simp only [h, dif_neg, not_false_iff]
  pair_eq_self i := by
    by_cases h : i < 2 * n
    · simp only [h, dif_pos]
      exact ⟨fun h' => absurd (Fin.ext h') (σ.2.2 _), fun h' => absurd h (not_lt.2 h')⟩
    · simp only [h, dif_neg, not_false_iff, true_iff]
      exact not_lt.1 h

/-- The partner of an endpoint in the cut diagram is its partner in the pairing. -/
theorem toLinear_pair_val {n : ℕ} (σ : Pairing n) (x : Fin (2 * n)) :
    (toLinear σ).pair x = σ.toPerm x := by
  simp only [toLinear, x.is_lt, dif_pos, Fin.eta]

/-- The rotation of `Fin m` is `i ↦ i + 1` modulo `m`. -/
theorem val_finRotate : ∀ (m : ℕ) (x : Fin m), ((finRotate m x : Fin m) : ℕ) = (x + 1) % m
  | 0, x => x.elim0
  | m + 1, x => by
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

/-- The partner of the endpoint after `x` in the cut diagram. -/
theorem toLinear_pair_succ_mod {n : ℕ} (σ : Pairing n) (x : Fin (2 * n)) :
    (toLinear σ).pair ((x + 1) % (2 * n)) = σ.toPerm (finRotate _ x) := by
  rw [← val_finRotate, toLinear_pair_val]

/-- Stepping back and then forward modulo `m` returns to the start. -/
theorem pred_succ_mod {m s : ℕ} (hs : s < m) : ((s + (m - 1)) % m + 1) % m = s := by
  rcases Nat.eq_zero_or_pos s with rfl | h
  · have h1 : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
    have h2 : m - 1 + 1 = m := by omega
    rw [Nat.zero_add, h1, h2, Nat.mod_self]
  · have h1 : s + (m - 1) = (s - 1) + m := by omega
    have h2 : (s - 1) % m = s - 1 := Nat.mod_eq_of_lt (by omega)
    have h3 : s - 1 + 1 = s := by omega
    rw [h1, Nat.add_mod_right, h2, h3, Nat.mod_eq_of_lt hs]

/-- Stepping forward and then back modulo `m` returns to the start. -/
theorem succ_pred_mod {m t : ℕ} (ht : t < m) : ((t + 1) % m + (m - 1)) % m = t := by
  rcases Nat.lt_or_ge (t + 1) m with h | h
  · have h1 : t + 1 + (m - 1) = t + m := by omega
    rw [Nat.mod_eq_of_lt h, h1, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
  · have h1 : t + 1 = m := by omega
    have h2 : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, Nat.mod_self, Nat.zero_add, h2]
    omega

/-- Cutting one endpoint later is moving the base point back past one endpoint. -/
theorem isRotation_toLinear_iff {n : ℕ} (σ τ : Pairing n) :
    (toLinear σ).IsCutShift (toLinear τ) ↔ Pairing.IsRotation τ σ := by
  constructor
  · rintro ⟨-, h⟩
    have h' : ∀ i < 2 * n, (toLinear τ).pair i =
        ((toLinear σ).pair ((i + 1) % (2 * n)) + (2 * n - 1)) % (2 * n) := h
    refine Subtype.ext (Equiv.ext fun x => Fin.ext ?_)
    change ((σ.toPerm x : Fin _) : ℕ) =
      ((finRotate _ (τ.toPerm ((finRotate _).symm x)) : Fin _) : ℕ)
    have hx := h' ((finRotate _).symm x) ((finRotate _).symm x).is_lt
    rw [toLinear_pair_val, toLinear_pair_succ_mod, Equiv.apply_symm_apply] at hx
    rw [val_finRotate, hx]
    exact (pred_succ_mod (σ.toPerm x).is_lt).symm
  · intro h
    refine ⟨rfl, fun i hi => ?_⟩
    change (toLinear τ).pair i = ((toLinear σ).pair ((i + 1) % (2 * n)) + (2 * n - 1)) % (2 * n)
    obtain ⟨x, rfl⟩ : ∃ x : Fin (2 * n), (x : ℕ) = i := ⟨⟨i, hi⟩, rfl⟩
    have hσ : σ.toPerm (finRotate _ x) = finRotate _ (τ.toPerm x) := by
      rw [show σ = τ.rotate from h]
      change finRotate _ (τ.toPerm ((finRotate _).symm (finRotate _ x))) = _
      rw [Equiv.symm_apply_apply]
    rw [toLinear_pair_val, toLinear_pair_succ_mod, hσ, val_finRotate]
    exact (succ_pred_mod (τ.toPerm x).is_lt).symm

/-- Different pairings are cut to different linear chord diagrams. -/
theorem toLinear_injective {n : ℕ} : Function.Injective (toLinear (n := n)) := by
  intro σ τ h
  refine Subtype.ext (Equiv.ext fun x => Fin.ext ?_)
  have hx := congrFun (congrArg LinearChordDiagram.pair h) x
  rwa [toLinear_pair_val, toLinear_pair_val] at hx

/-- Every linear chord diagram is the cut of a pairing of its degree. -/
theorem exists_toLinear_eq (D : LinearChordDiagram) :
    ∃ σ : Pairing D.degree, toLinear σ = D := by
  have hlt : ∀ i, i < 2 * D.degree → D.pair i < 2 * D.degree := fun i hi => by
    by_contra h
    have h1 := (D.pair_eq_self (D.pair i)).2 (by omega)
    rw [D.pair_pair] at h1
    exact absurd ((D.pair_eq_self i).1 h1.symm) (by omega)
  refine ⟨⟨⟨fun x => ⟨D.pair x, hlt x x.is_lt⟩, fun x => ⟨D.pair x, hlt x x.is_lt⟩,
    fun x => Fin.ext (D.pair_pair x), fun x => Fin.ext (D.pair_pair x)⟩, ?_, ?_⟩, ?_⟩
  · exact Equiv.ext fun x => Fin.ext (D.pair_pair x)
  · intro x hx
    have := (D.pair_eq_self x).1 (congrArg Fin.val hx)
    exact absurd x.is_lt (not_lt.2 this)
  · refine LinearChordDiagram.ext rfl (funext fun i => ?_)
    by_cases h : i < 2 * D.degree
    · exact toLinear_pair_val _ ⟨i, h⟩
    · simp only [toLinear, h, dif_neg, not_false_iff]
      exact ((D.pair_eq_self i).2 (not_lt.1 h)).symm

/-- Two pairings give the same chord diagram here exactly when their cuts give the same
`ChordDiagram`, the class of linear chord diagrams up to where the circle is cut. -/
theorem mk_toLinear_eq_iff {n : ℕ} (σ τ : Pairing n) :
    ChordDiagram.mk (toLinear σ) = ChordDiagram.mk (toLinear τ) ↔
      (Quot.mk _ σ : CircularChordDiagram n) = Quot.mk _ τ := by
  constructor
  · intro h
    have key : ∀ D E, Relation.EqvGen LinearChordDiagram.IsCutShift D E →
        D.degree = E.degree ∧ ∀ σ τ : Pairing n, toLinear σ = D → toLinear τ = E →
          (Quot.mk _ σ : CircularChordDiagram n) = Quot.mk _ τ := by
      intro D E hDE
      induction hDE with
      | rel D E h =>
        refine ⟨h.1.symm, ?_⟩
        rintro σ τ rfl rfl
        exact (Quot.sound ((isRotation_toLinear_iff σ τ).1 h)).symm
      | refl D =>
        exact ⟨rfl, fun σ τ h₁ h₂ => congrArg _ (toLinear_injective (h₁.trans h₂.symm))⟩
      | symm D E _ ih => exact ⟨ih.1.symm, fun σ τ h₁ h₂ => (ih.2 τ σ h₂ h₁).symm⟩
      | trans D M E _ _ ih₁ ih₂ =>
        refine ⟨ih₁.1.trans ih₂.1, fun σ τ h₁ h₂ => ?_⟩
        have hM : M.degree = n := by rw [← ih₁.1, ← h₁]; rfl
        obtain ⟨ρ, hρ⟩ := exists_toLinear_eq M
        subst hM
        exact (ih₁.2 σ ρ h₁ hρ).trans (ih₂.2 ρ τ hρ h₂)
    exact (key _ _ (Quot.eqvGen_exact h)).2 σ τ rfl rfl
  · intro h
    have h' := Quot.eqvGen_exact h
    clear h
    induction h' with
    | rel σ τ h => exact (Quot.sound ((isRotation_toLinear_iff τ σ).2 h)).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The chord diagrams of order `n` are the `ChordDiagram`s of degree `n`: cutting the circle at
the base point is a bijection between the two. -/
theorem exists_equiv_chordDiagram (n : ℕ) :
    ∃ e : CircularChordDiagram n ≃ {C : ChordDiagram // C.degree = n},
      ∀ σ : Pairing n, (e (Quot.mk _ σ) : ChordDiagram) = ChordDiagram.mk (toLinear σ) := by
  let f : CircularChordDiagram n → {C : ChordDiagram // C.degree = n} :=
    Quot.lift (fun σ => ⟨ChordDiagram.mk (toLinear σ), rfl⟩) fun σ τ h =>
      Subtype.ext ((mk_toLinear_eq_iff σ τ).2 (Quot.sound h))
  have hf : Function.Bijective f := by
    constructor
    · intro D E h
      obtain ⟨σ, rfl⟩ := exists_mk_eq D
      obtain ⟨τ, rfl⟩ := exists_mk_eq E
      exact (mk_toLinear_eq_iff σ τ).1 (congrArg Subtype.val h)
    · rintro ⟨C, hC⟩
      obtain ⟨D, rfl⟩ := Quot.exists_rep C
      change D.degree = n at hC
      subst hC
      obtain ⟨σ, hσ⟩ := exists_toLinear_eq D
      exact ⟨Quot.mk _ σ, Subtype.ext (congrArg ChordDiagram.mk hσ)⟩
  exact ⟨Equiv.ofBijective f hf, fun σ => rfl⟩

end CircularChordDiagramSanity
