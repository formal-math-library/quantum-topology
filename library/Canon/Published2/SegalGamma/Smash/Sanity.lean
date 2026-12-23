import Canon.HigherCat.SpecialGamma.Witnesses.AddedBasePoint
import Canon.Published2.SegalGamma.Smash

/-!
# Tests for the smash product of finite pointed sets

The element `x ∧ y` of `⟨m⟩ ∧ ⟨k⟩` is the base point exactly when `x` or `y` is one, and the map
`(x, y) ↦ x ∧ y` is universal among the maps to finite pointed sets that send every pair with a base
point to the base point.  Smash products of maps are computed on such elements, and these are
ordered lexicographically, so that the product is strictly associative.  The finite pointed sets
with an added base point have the same smash product.  The left unit isomorphism sends `1 ∧ y` to
`y`; it is the only natural isomorphism between the functors in question, and no other object than
`⟨1⟩` has one.
-/

namespace Published2.SegalGamma.SmashSanity

open CategoryTheory HigherCat

variable {m k l : ℕ}

/-- The element `x ∧ y` of the smash product. -/
def pair (x : Fin (m + 1)) (y : Fin (k + 1)) : Fin (m * k + 1) :=
  Fin.cases 0 (fun x' => Fin.cases 0 (fun y' => (finProdFinEquiv (x', y')).succ) y) x

theorem smash_obj (m k : ℕ) : smash.obj ((m : SegalGamma), (k : SegalGamma)) = (m * k : ℕ) :=
  rfl

theorem pair_zero_left (y : Fin (k + 1)) : pair (0 : Fin (m + 1)) y = 0 :=
  rfl

theorem pair_zero_right (x : Fin (m + 1)) : pair x (0 : Fin (k + 1)) = 0 := by
  cases x using Fin.cases <;> rfl

theorem pair_eq_zero_iff (x : Fin (m + 1)) (y : Fin (k + 1)) : pair x y = 0 ↔ x = 0 ∨ y = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · by_contra h'
    obtain ⟨hx, hy⟩ := not_or.mp h'
    obtain ⟨x, rfl⟩ := Fin.exists_succ_eq.mpr hx
    obtain ⟨y, rfl⟩ := Fin.exists_succ_eq.mpr hy
    exact Fin.succ_ne_zero _ h
  · rintro (rfl | rfl)
    · exact pair_zero_left y
    · exact pair_zero_right x

/-- The map to the smash product is universal among the maps that send every pair with a base
point to the base point. -/
theorem existsUnique_of_pair (f : Fin (m + 1) → Fin (k + 1) → Fin (l + 1)) (h1 : ∀ y, f 0 y = 0)
    (h2 : ∀ x, f x 0 = 0) :
    ∃! g : smash.obj ((m : SegalGamma), (k : SegalGamma)) ⟶ (l : SegalGamma),
      ∀ x y, g.hom.toFun (pair x y) = f x y := by
  refine ⟨SegalGamma.ofFun (m := m * k) fun i =>
    f (finProdFinEquiv.symm i).1.succ (finProdFinEquiv.symm i).2.succ,
    fun x y => ?_, fun g hg => ?_⟩
  · cases x using Fin.cases with
    | zero => exact (h1 y).symm
    | succ x =>
      cases y using Fin.cases with
      | zero => exact (h2 x.succ).symm
      | succ y =>
        exact congrArg (fun p : Fin m × Fin k => f p.1.succ p.2.succ)
          (finProdFinEquiv.symm_apply_apply (x, y))
  · refine SegalGamma.hom_ext (m := m * k) (Fin.cases g.hom.map_point fun i => ?_)
    obtain ⟨⟨x, y⟩, rfl⟩ := finProdFinEquiv.surjective i
    exact (hg x.succ y.succ).trans (congrArg (fun p : Fin m × Fin k => f p.1.succ p.2.succ)
      (finProdFinEquiv.symm_apply_apply (x, y))).symm

/-- Smash products of maps, on the elements of smash products. -/
theorem smash_map_pair {m' k' : ℕ} (f : @Quiver.Hom SegalGamma _ m m')
    (g : @Quiver.Hom SegalGamma _ k k') (x : Fin (m + 1)) (y : Fin (k + 1)) :
    (smash.map (X := ((m : ℕ), (k : ℕ))) (Y := ((m' : ℕ), (k' : ℕ))) (f, g)).hom.toFun (pair x y) =
      pair (f.hom.toFun x) (g.hom.toFun y) := by
  have h0 := (smash.map (X := ((m : ℕ), (k : ℕ))) (Y := ((m' : ℕ), (k' : ℕ))) (f, g)).hom.map_point
  cases x using Fin.cases with
  | zero => exact h0.trans (congrArg (pair · (g.hom.toFun y)) f.hom.map_point).symm
  | succ x =>
    cases y using Fin.cases with
    | zero => exact h0.trans ((congrArg (pair (f.hom.toFun x.succ) ·) g.hom.map_point).trans
        (pair_zero_right _)).symm
    | succ y =>
      by_cases hx : f.hom.toFun x.succ = 0
      · exact (smash_map_apply_of_left_eq_zero f g x y hx).trans
          ((pair_eq_zero_iff _ _).mpr (Or.inl hx)).symm
      · by_cases hy : g.hom.toFun y.succ = 0
        · exact (smash_map_apply_of_right_eq_zero f g x y hy).trans
            ((pair_eq_zero_iff _ _).mpr (Or.inr hy)).symm
        · obtain ⟨x', hx'⟩ := Fin.exists_succ_eq.mpr hx
          obtain ⟨y', hy'⟩ := Fin.exists_succ_eq.mpr hy
          exact (smash_map_apply_of_eq_succ f g x y hx'.symm hy'.symm).trans
            (congrArg₂ pair hx' hy')

/-- The morphism of `⟨2⟩` that keeps `1` and sends `2` to the base point. -/
def keepOne : @Quiver.Hom SegalGamma _ (2 : ℕ) (2 : ℕ) :=
  SegalGamma.ofFun ![1, 0]

/-- The second element of `⟨2⟩ ∧ ⟨2⟩` is `1 ∧ 2`: it goes to the base point when the second factor
keeps `1` only. -/
theorem smash_map_keepOne :
    (smash.map (X := ((2 : ℕ), (2 : ℕ))) (Y := ((2 : ℕ), (2 : ℕ))) (𝟙 _, keepOne)).hom.toFun
      (2 : Fin 5) = (0 : Fin 5) :=
  rfl

/-- The elements other than the base point are in lexicographic order. -/
theorem pair_lt_pair_iff (x x' : Fin m) (y y' : Fin k) :
    pair x.succ y.succ < pair x'.succ y'.succ ↔ x < x' ∨ x = x' ∧ y < y' := by
  have key {a b : Fin m} (c d : Fin k) (h : a < b) : (c : ℕ) + k * a < d + k * b := by
    have h1 := Nat.mul_le_mul_left k (Nat.succ_le_of_lt (Fin.lt_def.mp h))
    have h2 := c.isLt
    rw [Nat.mul_succ] at h1
    omega
  change (finProdFinEquiv (x, y)).succ < (finProdFinEquiv (x', y')).succ ↔ _
  rw [Fin.succ_lt_succ_iff, Fin.lt_def, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]
  rcases lt_trichotomy x x' with h | rfl | h
  · exact iff_of_true (key y y' h) (Or.inl h)
  · rw [Nat.add_lt_add_iff_right, ← Fin.lt_def]
    exact ⟨fun h => Or.inr ⟨rfl, h⟩, fun h => h.elim (fun h => absurd h (lt_irrefl x)) And.right⟩
  · exact iff_of_false (key y' y h).not_gt fun h' => h'.elim h.not_gt fun h'' => h.ne' h''.1

/-- The elements `(x ∧ y) ∧ z` and `x ∧ (y ∧ z)` have the same number. -/
theorem pair_pair_val (x : Fin (m + 1)) (y : Fin (k + 1)) (z : Fin (l + 1)) :
    (pair (pair x y) z).val = (pair x (pair y z)).val := by
  cases x using Fin.cases with
  | zero => exact congrArg Fin.val (pair_zero_left z)
  | succ x =>
    cases y using Fin.cases with
    | zero => exact congrArg Fin.val (pair_zero_left z)
    | succ y =>
      cases z using Fin.cases with
      | zero => rfl
      | succ z =>
        change (finProdFinEquiv (finProdFinEquiv (x, y), z)).succ.val =
          (finProdFinEquiv (x, finProdFinEquiv (y, z))).succ.val
        simp only [Fin.val_succ, finProdFinEquiv_apply_val]
        ring

/-- The element `x ∧ y`, for pointed sets with an added base point. -/
theorem finSuccEquiv_pair (x : Fin (m + 1)) (y : Fin (k + 1)) :
    finSuccEquiv (m * k) (pair x y) = (finSuccEquiv m x).bind fun a =>
      (finSuccEquiv k y).map fun b => finProdFinEquiv (a, b) := by
  cases x using Fin.cases with
  | zero => rfl
  | succ x => cases y using Fin.cases <;> simp [pair]

/-- The finite pointed sets with an added base point have the same smash product. -/
theorem smash_comp_toFinPointed :
    smash ⋙ SpecialGammaSanity.toFinPointed =
      SpecialGammaSanity.toFinPointed.prod SpecialGammaSanity.toFinPointed ⋙ FinPointed.smash := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun X Y f => heq_of_eq ?_
  refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => ?_))
  rcases x with _ | x
  · exact (SpecialGammaSanity.toFinPointed.map (smash.map f)).hom.map_point
  · obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective x
    refine (congrArg (finSuccEquiv _) (smash_map_pair f.1 f.2 i.succ j.succ)).trans
      ((finSuccEquiv_pair _ _).trans ?_)
    exact congrArg (fun p : Fin X.1 × Fin X.2 => (finSuccEquiv _ (f.1.hom.toFun p.1.succ)).bind
      fun a => (finSuccEquiv _ (f.2.hom.toFun p.2.succ)).map fun b => finProdFinEquiv (a, b))
        (finProdFinEquiv.symm_apply_apply (i, j)).symm

/-- The left unit isomorphism sends `1 ∧ y` to `y`. -/
theorem oneSmashIso_hom_pair (y : Fin (m + 1)) :
    (oneSmashIso.hom.app (m : SegalGamma)).hom.toFun (pair (1 : Fin 2) y) = y := by
  cases y using Fin.cases with
  | zero => rfl
  | succ y =>
    exact congrArg (fun p : Fin 1 × Fin m => p.2.succ)
      (finProdFinEquiv.symm_apply_apply ((0 : Fin 1), y))

/-- The left unit isomorphism is the only natural isomorphism from `⟨1⟩ ∧ -` to the identity. -/
theorem eq_oneSmashIso
    (e : Prod.sectR (C := SegalGamma) (1 : ℕ) SegalGamma ⋙ smash ≅ 𝟭 SegalGamma) :
    e = oneSmashIso := by
  have h1 : (e.hom.app (1 : ℕ)).hom.toFun (pair (1 : Fin 2) (1 : Fin 2)) = (1 : Fin 2) := by
    have h (z : Fin 2) (hz : z ≠ 0) : z = 1 := by omega
    refine h _ fun h0 => ?_
    have h2 := congrArg (fun f => f.hom.toFun (pair (1 : Fin 2) (1 : Fin 2)))
      (e.hom_inv_id_app (1 : ℕ))
    have h3 := (congrArg (e.inv.app (1 : ℕ)).hom.toFun h0).symm.trans h2
    exact absurd (h3.symm.trans (e.inv.app (1 : ℕ)).hom.map_point)
      (by decide : pair (1 : Fin 2) (1 : Fin 2) ≠ 0)
  have h (m : ℕ) (y : Fin (m + 1)) : (e.hom.app m).hom.toFun (pair (1 : Fin 2) y) = y := by
    have h2 := congrArg (fun f => f.hom.toFun (pair (1 : Fin 2) (1 : Fin 2)))
      (e.hom.naturality (SegalGamma.ofFun (m := 1) fun _ => y))
    have h3 := smash_map_pair (@CategoryStruct.id SegalGamma _ (1 : ℕ))
      (SegalGamma.ofFun (m := 1) fun _ => y) 1 1
    refine (congrArg (e.hom.app m).hom.toFun h3).symm.trans (h2.trans ?_)
    exact congrArg (SegalGamma.ofFun (m := 1) fun _ => y).hom.toFun h1
  refine Iso.ext (NatTrans.ext (funext fun m : ℕ => SegalGamma.hom_ext (m := 1 * m)
    (Fin.cases (e.hom.app m).hom.map_point fun i => ?_)))
  obtain ⟨⟨x, y⟩, rfl⟩ := finProdFinEquiv.surjective i
  have hx : (x, y) = ((0 : Fin 1), y) := congrArg (·, y) (Subsingleton.elim x 0)
  rw [hx]
  exact (h m y.succ).trans (oneSmashIso_hom_pair y.succ).symm

/-- Only `⟨1⟩` is a left unit. -/
theorem eq_one_of_iso {r : ℕ}
    (e : Prod.sectR (C := SegalGamma) r SegalGamma ⋙ smash ≅ 𝟭 SegalGamma) : r = 1 := by
  let i := e.app (1 : ℕ)
  have h : Fin (r * 1 + 1) ≃ Fin 2 :=
    { toFun := i.hom.hom.toFun
      invFun := i.inv.hom.toFun
      left_inv := fun x => congrArg (fun f => f.hom.toFun x) i.hom_inv_id
      right_inv := fun x => congrArg (fun f => f.hom.toFun x) i.inv_hom_id }
  have h1 := Fintype.card_congr h
  simpa using h1

end Published2.SegalGamma.SmashSanity
