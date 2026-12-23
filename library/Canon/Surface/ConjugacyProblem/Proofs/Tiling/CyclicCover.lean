/-
The surface group of genus m + 1 inside the one of genus 2, with lengths.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Setting
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Surface groups inside the surface group of genus two

With `a, b, c, d` the generators in genus 2, the elements `a ^ k c a ^ (-k)`, `a ^ k d a ^ (-k)`
for `k < m` and the pair `a ^ m`, `b` satisfy the relation of genus `m + 1` (the cyclic covering of
degree `m`).  The group in genus 2 acts on the pairs of a coset and an element in genus `m + 1`,
so the map is injective and lengths come back multiplied by at most `4 * m + 1`.  A bound in
genus 2 with any constant is thereby a computable bound in all genera at once.

## Main definitions

* `NormalSurfaces.Conjugacy.toGenusTwo`: the homomorphism.

## Main results

* `NormalSurfaces.Conjugacy.hasLengthLE_toGenusTwo`: lengths there.
* `NormalSurfaces.Conjugacy.hasLengthLE_of_toGenusTwo`: lengths back.
* `NormalSurfaces.Conjugacy.toGenusTwo_injective`: the map is injective.

This file contains lemmas and auxiliary definitions only.
-/

open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)
open scoped commutatorElement

namespace NormalSurfaces.Conjugacy

/-- The generator `j` of handle `k`, where there is one. -/
def handleGen (g k : ℕ) (j : Fin 2) : SurfaceGroup g :=
  if h : k < g then PresentedGroup.of (⟨k, h⟩, j) else 1

/-- The product of the first `k` commutators of handles. -/
def handleProd (g k : ℕ) : SurfaceGroup g :=
  ((List.range k).map fun i => ⁅handleGen g i 0, handleGen g i 1⁆).prod

/-- The next product of commutators. -/
theorem handleProd_succ (g k : ℕ) :
    handleProd g (k + 1) = handleProd g k * ⁅handleGen g k 0, handleGen g k 1⁆ := by
  simp [handleProd, List.range_succ]

/-- All the commutators multiply to one. -/
theorem handleProd_self (g : ℕ) : handleProd g g = 1 := by
  have h : PresentedGroup.mk {Canon.SurfaceWord.orientableWord g}
      (List.ofFn fun i => ⁅FreeGroup.of (i, (0 : Fin 2)), FreeGroup.of (i, (1 : Fin 2))⁆).prod =
        1 :=
    PresentedGroup.one_of_mem rfl
  refine Eq.trans ?_ h
  rw [map_list_prod, List.map_ofFn, handleProd, ← List.map_coe_finRange_eq_range, List.map_map,
    List.ofFn_eq_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp [handleGen, map_commutatorElement, PresentedGroup.of]

variable (m : ℕ)

/-- Right multiplication by a letter of genus 2 on cosets and elements of genus `m + 1`. -/
def cosetStep (s : Fin 2 × Fin 2) :
    Equiv.Perm (Fin m × SurfaceGroup (m + 1)) :=
  if s = (0, 0) then
    Equiv.prodShear (finRotate m) fun k =>
      Equiv.mulRight (if (k : ℕ) + 1 = m then handleGen (m + 1) m 0 else 1)
  else Equiv.prodShear (Equiv.refl _) fun k => Equiv.mulRight <|
    if s.1 = 0 then (handleProd (m + 1) k)⁻¹ * handleGen (m + 1) m 1
    else handleGen (m + 1) k s.2

/-- The step by the first letter moves to the next coset. -/
theorem cosetStep_a (k : Fin m) (y : SurfaceGroup (m + 1)) :
    cosetStep m (0, 0) (k, y) =
      (finRotate m k, y * if (k : ℕ) + 1 = m then handleGen (m + 1) m 0 else 1) := rfl

/-- The step by the second letter stays in the coset. -/
theorem cosetStep_b (k : Fin m) (y : SurfaceGroup (m + 1)) :
    cosetStep m (0, 1) (k, y) =
      (k, y * ((handleProd (m + 1) k)⁻¹ * handleGen (m + 1) m 1)) := rfl

/-- The steps by the other letters stay in the coset. -/
theorem cosetStep_cd (j : Fin 2) (k : Fin m) (y : SurfaceGroup (m + 1)) :
    cosetStep m (1, j) (k, y) = (k, y * handleGen (m + 1) k j) := rfl

/-- The next coset, by its number. -/
theorem val_finRotate (k : Fin m) :
    (finRotate m k : ℕ) = if (k : ℕ) + 1 = m then 0 else (k : ℕ) + 1 := by
  cases m with
  | zero => exact k.elim0
  | succ n =>
    rw [coe_finRotate]
    refine if_congr ?_ rfl rfl
    simp [Fin.ext_iff]

/-- The steps respect the relation of genus 2. -/
theorem lift_cosetStep :
    ∀ r ∈ ({Canon.SurfaceWord.orientableWord 2} : Set (FreeGroup (Fin 2 × Fin 2))),
      FreeGroup.lift (fun s => MulOpposite.op (cosetStep m s)) r = 1 := by
  rintro r rfl
  simp only [Canon.SurfaceWord.orientableWord, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, mul_one, map_mul, commutatorElement_def, map_inv, FreeGroup.lift_apply_of]
  simp only [← MulOpposite.op_inv, ← MulOpposite.op_mul, Fin.succ_zero_eq_one]
  rw [← MulOpposite.op_one]
  congr 1
  refine Equiv.ext fun ⟨k, y⟩ => ?_
  have ha : ∀ z, (cosetStep m (0, 0)).symm (finRotate m k, z) =
      (k, z * (if (k : ℕ) + 1 = m then handleGen (m + 1) m 0 else 1)⁻¹) := fun z => by
    rw [Equiv.symm_apply_eq, cosetStep_a, inv_mul_cancel_right]
  have hb : ∀ l z, (cosetStep m (0, 1)).symm (l, z) =
      (l, z * ((handleProd (m + 1) l)⁻¹ * handleGen (m + 1) m 1)⁻¹) := fun l z => by
    rw [Equiv.symm_apply_eq, cosetStep_b, inv_mul_cancel_right]
  have hc : ∀ j l z, (cosetStep m (1, j)).symm (l, z) =
      (l, z * (handleGen (m + 1) l j)⁻¹) := fun j l z => by
    rw [Equiv.symm_apply_eq, cosetStep_cd, inv_mul_cancel_right]
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Equiv.Perm.inv_def, cosetStep_a, ha, hb,
    hc, cosetStep_b, cosetStep_cd]
  refine Prod.ext rfl ?_
  simp only [val_finRotate]
  have hk := handleProd_succ (m + 1) k
  rw [commutatorElement_def] at hk
  split_ifs with h
  · have hm := handleProd_self (m + 1)
    rw [handleProd_succ, commutatorElement_def] at hm
    rw [h] at hk
    rw [hk, mul_eq_one_comm] at hm
    conv_rhs => rw [← mul_one y, ← hm]
    simp only [handleProd, List.range_zero, List.map_nil, List.prod_nil]
    group
  · rw [hk]
    group

/-- The action of genus 2 on cosets and elements, from the right. -/
def cosetAction : SurfaceGroup 2 →* (Equiv.Perm (Fin m × SurfaceGroup (m + 1)))ᵐᵒᵖ :=
  PresentedGroup.toGroup (lift_cosetStep m)

/-- The images of the generators of genus `m + 1`. -/
def coverGen (s : Fin (m + 1) × Fin 2) : SurfaceGroup 2 :=
  let a : SurfaceGroup 2 := PresentedGroup.of (0, 0)
  if (s.1 : ℕ) = m then (if s.2 = 0 then a ^ m else PresentedGroup.of (0, 1))
  else a ^ (s.1 : ℕ) * PresentedGroup.of (1, s.2) * (a ^ (s.1 : ℕ))⁻¹

/-- In a group, the product of conjugates of `w` by the first powers of `a`. -/
theorem prod_conj_pow {H : Type*} [Group H] (a w : H) (k : ℕ) :
    ((List.range k).map fun i => a ^ i * w * (a ^ i)⁻¹).prod = (w * a) ^ k * (a ^ k)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.map_append, List.prod_append, ih]; simp [pow_succ]; group

/-- The images satisfy the relation. -/
theorem lift_coverGen :
    ∀ r ∈ ({Canon.SurfaceWord.orientableWord (m + 1)} :
      Set (FreeGroup (Fin (m + 1) × Fin 2))), FreeGroup.lift (coverGen m) r = 1 := by
  rintro r rfl
  have hrel := handleProd_self 2
  rw [handleProd_succ, handleProd_succ] at hrel
  set a : SurfaceGroup 2 := PresentedGroup.of (0, 0)
  set b : SurfaceGroup 2 := PresentedGroup.of (0, 1)
  set c : SurfaceGroup 2 := PresentedGroup.of (1, 0)
  set d : SurfaceGroup 2 := PresentedGroup.of (1, 1)
  have hrel' : ⁅a, b⁆ * ⁅c, d⁆ = 1 := by
    simpa [handleProd, handleGen, a, b, c, d] using hrel
  simp only [Canon.SurfaceWord.orientableWord]
  rw [map_list_prod, List.map_ofFn, List.ofFn_succ', List.prod_concat]
  have hlast : coverGen m (Fin.last m, 0) = a ^ m ∧ coverGen m (Fin.last m, 1) = b := by
    simp [coverGen, a, b]
  have hrest : ∀ i : Fin m, ∀ j, coverGen m (i.castSucc, j) =
      a ^ (i : ℕ) * PresentedGroup.of (1, j) * (a ^ (i : ℕ))⁻¹ := fun i j => by
    simp [coverGen, a, i.2.ne]
  have hprod : (List.ofFn fun i : Fin m => a ^ (i : ℕ) * ⁅c, d⁆ * (a ^ (i : ℕ))⁻¹).prod =
      (⁅c, d⁆ * a) ^ m * (a ^ m)⁻¹ := by
    rw [← prod_conj_pow, ← List.map_coe_finRange_eq_range, List.map_map, List.ofFn_eq_map]
    rfl
  have hcd : ⁅c, d⁆ * a = b * a * b⁻¹ := by
    rw [eq_inv_of_mul_eq_one_right hrel', commutatorElement_def]
    group
  simp only [Function.comp_apply, map_commutatorElement, FreeGroup.lift_apply_of, hlast, hrest]
  have hc : ∀ i : Fin m, ⁅a ^ (i : ℕ) * PresentedGroup.of (1, 0) * (a ^ (i : ℕ))⁻¹,
      a ^ (i : ℕ) * PresentedGroup.of (1, 1) * (a ^ (i : ℕ))⁻¹⁆ =
        a ^ (i : ℕ) * ⁅c, d⁆ * (a ^ (i : ℕ))⁻¹ := fun i => by
    simp only [commutatorElement_def, c, d]
    group
  simp only [hc]
  rw [hprod, hcd, conj_pow, commutatorElement_def]
  group

/-- The homomorphism from genus `m + 1` to genus 2. -/
def toGenusTwo : SurfaceGroup (m + 1) →* SurfaceGroup 2 :=
  PresentedGroup.toGroup (lift_coverGen m)

variable {m}

/-- A power of the first letter moves the base coset forward. -/
theorem cosetAction_pow {k : ℕ} (hk : k < m) (y : SurfaceGroup (m + 1)) :
    (cosetAction m (PresentedGroup.of (0, 0) ^ k)).unop (⟨0, by omega⟩, y) = (⟨k, hk⟩, y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply, ih (by omega), cosetAction,
      PresentedGroup.toGroup.of, MulOpposite.unop_op, cosetStep_a]
    refine Prod.ext (Fin.ext ?_) (by simp [hk.ne])
    rw [val_finRotate, if_neg hk.ne]

/-- The image of an element moves the base coset by that element. -/
theorem cosetAction_toGenusTwo (hm : 0 < m) (x y : SurfaceGroup (m + 1)) :
    (cosetAction m (toGenusTwo m x)).unop (⟨0, hm⟩, y) = (⟨0, hm⟩, y * x) := by
  let H : Subgroup (SurfaceGroup (m + 1)) :=
    { carrier := {x | ∀ y, (cosetAction m (toGenusTwo m x)).unop (⟨0, hm⟩, y) = (⟨0, hm⟩, y * x)}
      one_mem' := fun y => by simp
      mul_mem' := fun {u v} hu hv y => by
        rw [map_mul, map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply, hu, hv, mul_assoc]
      inv_mem' := fun {u} hu y => by
        rw [map_inv, map_inv, MulOpposite.unop_inv, Equiv.Perm.inv_eq_iff_eq, hu,
          inv_mul_cancel_right] }
  suffices hgen : ∀ s, PresentedGroup.of s ∈ H by
    exact (PresentedGroup.generated_by _ H hgen x) y
  rintro ⟨i, j⟩ y
  show (cosetAction m (toGenusTwo m (PresentedGroup.of (i, j)))).unop (⟨0, hm⟩, y) =
    (⟨0, hm⟩, y * PresentedGroup.of (i, j))
  rw [toGenusTwo, PresentedGroup.toGroup.of, coverGen]
  simp only
  have hi : handleGen (m + 1) i j = PresentedGroup.of (i, j) := dif_pos i.2
  split_ifs with him hj
  · subst hj
    rw [show (PresentedGroup.of (0, 0) : SurfaceGroup 2) ^ m =
        PresentedGroup.of (0, 0) ^ (m - 1) * PresentedGroup.of (0, 0) by
      rw [← pow_succ, Nat.sub_add_cancel hm], map_mul, MulOpposite.unop_mul,
      Equiv.Perm.mul_apply, cosetAction_pow (by omega), cosetAction, PresentedGroup.toGroup.of,
      MulOpposite.unop_op, cosetStep_a]
    refine Prod.ext (Fin.ext ?_) ?_
    · rw [val_finRotate, if_pos (Nat.sub_add_cancel hm)]
    · simp [Nat.sub_add_cancel hm, ← hi, him]
  · obtain rfl : j = 1 := by omega
    rw [cosetAction, PresentedGroup.toGroup.of, MulOpposite.unop_op, cosetStep_b]
    simp [handleProd, ← hi, him]
  · have hlt : (i : ℕ) < m := by omega
    rw [map_mul, map_mul, map_inv, MulOpposite.unop_mul, MulOpposite.unop_mul,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, cosetAction_pow hlt, MulOpposite.unop_inv,
      Equiv.Perm.inv_eq_iff_eq, cosetAction_pow hlt, cosetAction, PresentedGroup.toGroup.of,
      MulOpposite.unop_op, cosetStep_cd, hi]

/-- The map to genus 2 is injective. -/
theorem toGenusTwo_injective (hm : 0 < m) : Function.Injective (toGenusTwo m) := fun x x' h => by
  simpa using (cosetAction_toGenusTwo hm x 1).symm.trans
    ((congrArg (fun z => (cosetAction m z).unop (⟨0, hm⟩, 1)) h).trans
      (cosetAction_toGenusTwo hm x' 1))

/-- A generator, where there is one, has length at most one. -/
theorem hasLengthLE_handleGen (g k : ℕ) (j : Fin 2) : HasLengthLE (handleGen g k j) 1 := by
  unfold handleGen
  split_ifs
  · exact hasLengthLE_of _
  · exact hasLengthLE_one _

/-- The products of commutators are short. -/
theorem hasLengthLE_handleProd (g k : ℕ) : HasLengthLE (handleProd g k) (4 * k) := by
  induction k with
  | zero => exact hasLengthLE_one _
  | succ k ih =>
    rw [handleProd_succ, commutatorElement_def]
    exact (ih.mul ((((hasLengthLE_handleGen g k 0).mul (hasLengthLE_handleGen g k 1)).mul
      (hasLengthLE_handleGen g k 0).inv).mul (hasLengthLE_handleGen g k 1).inv)).mono (by omega)

/-- A letter of genus 2 changes the element by a short one. -/
theorem exists_cosetStep_eq (s : Fin 2 × Fin 2) (k : Fin m) :
    ∃ k' v, HasLengthLE v (4 * m + 1) ∧ ∀ y, cosetStep m s (k, y) = (k', y * v) := by
  have hk := k.2
  obtain ⟨i, j⟩ := s
  fin_cases i
  · fin_cases j
    · exact ⟨_, _, by split_ifs <;>
        first | exact (hasLengthLE_handleGen _ _ _).mono (by omega) | exact hasLengthLE_one _,
        cosetStep_a m k⟩
    · exact ⟨_, _, ((hasLengthLE_handleProd _ _).inv.mul (hasLengthLE_handleGen _ _ _)).mono
        (by omega), cosetStep_b m k⟩
  · exact ⟨_, _, (hasLengthLE_handleGen _ _ _).mono (by omega), cosetStep_cd m j k⟩

/-- An element of genus 2 of length `N` changes an element by one of length `(4 m + 1) N`. -/
theorem exists_cosetAction_eq {z : SurfaceGroup 2} {N : ℕ} (hz : HasLengthLE z N) (k : Fin m) :
    ∃ k' v, HasLengthLE v ((4 * m + 1) * N) ∧
      ∀ y, (cosetAction m z).unop (k, y) = (k', y * v) := by
  obtain ⟨w, hw, rfl⟩ := hz
  suffices h : ∃ k' v, HasLengthLE v ((4 * m + 1) * w.length) ∧ ∀ y,
      (cosetAction m (PresentedGroup.mk _ (FreeGroup.mk w))).unop (k, y) = (k', y * v) by
    obtain ⟨k', v, hv, hy⟩ := h
    exact ⟨k', v, hv.mono (Nat.mul_le_mul_left _ hw), hy⟩
  clear hw
  induction w generalizing k with
  | nil => exact ⟨k, 1, hasLengthLE_one _, fun y => by simp [← FreeGroup.one_eq_mk]⟩
  | cons p w ih =>
    obtain ⟨k₁, v₁, hv₁, hy₁⟩ : ∃ k₁ v₁, HasLengthLE v₁ (4 * m + 1) ∧ ∀ y,
        (cosetAction m (PresentedGroup.mk _ (FreeGroup.mk [p]))).unop (k, y) =
          (k₁, y * v₁) := by
      obtain ⟨s, _ | _⟩ := p
      · rw [show FreeGroup.mk [(s, false)] = (FreeGroup.of s)⁻¹ from rfl, map_inv, map_inv,
          MulOpposite.unop_inv]
        obtain ⟨⟨k₀, y₀⟩, h₀⟩ := (cosetStep m s).surjective (k, 1)
        obtain ⟨k₁, v₁, hv₁, hy₁⟩ := exists_cosetStep_eq s k₀
        rw [hy₁, Prod.mk.injEq] at h₀
        refine ⟨k₀, v₁⁻¹, hv₁.inv, fun y => ?_⟩
        rw [Equiv.Perm.inv_eq_iff_eq]
        show (k, y) = (cosetAction m (PresentedGroup.of s)).unop (k₀, y * v₁⁻¹)
        rw [cosetAction, PresentedGroup.toGroup.of, MulOpposite.unop_op, hy₁, h₀.1,
          inv_mul_cancel_right]
      · obtain ⟨k₁, v₁, hv₁, hy₁⟩ := exists_cosetStep_eq s k
        refine ⟨k₁, v₁, hv₁, fun y => ?_⟩
        show (cosetAction m (PresentedGroup.of s)).unop (k, y) = _
        rw [cosetAction, PresentedGroup.toGroup.of, MulOpposite.unop_op, hy₁]
    obtain ⟨k₂, v₂, hv₂, hy₂⟩ := ih k₁
    refine ⟨k₂, v₁ * v₂, (hv₁.mul hv₂).mono (by rw [List.length_cons]; ring_nf; omega),
      fun y => ?_⟩
    rw [← List.singleton_append, ← FreeGroup.mul_mk, map_mul, map_mul, MulOpposite.unop_mul,
      Equiv.Perm.mul_apply, hy₁, hy₂, mul_assoc]

/-- Lengths come back multiplied by at most `4 m + 1`. -/
theorem hasLengthLE_of_toGenusTwo (hm : 0 < m) {x : SurfaceGroup (m + 1)} {N : ℕ}
    (h : HasLengthLE (toGenusTwo m x) N) : HasLengthLE x ((4 * m + 1) * N) := by
  obtain ⟨k', v, hv, hy⟩ := exists_cosetAction_eq h ⟨0, hm⟩
  have := (hy 1).symm.trans (cosetAction_toGenusTwo hm x 1)
  rw [one_mul, one_mul, Prod.mk.injEq] at this
  exact this.2 ▸ hv

/-- Lengths grow by at most `2 m + 1` on the way to genus 2. -/
theorem hasLengthLE_toGenusTwo {x : SurfaceGroup (m + 1)} {N : ℕ} (hx : HasLengthLE x N) :
    HasLengthLE (toGenusTwo m x) ((2 * m + 1) * N) := by
  have hpow : ∀ k : ℕ, HasLengthLE ((PresentedGroup.of (0, 0) : SurfaceGroup 2) ^ k) k := by
    intro k
    induction k with
    | zero => exact hasLengthLE_one _
    | succ k ih =>
      rw [pow_succ]
      exact ih.mul (hasLengthLE_of _)
  have hgen : ∀ s, HasLengthLE (coverGen m s) (2 * m + 1) := fun s => by
    have := s.1.2
    unfold coverGen
    simp only
    split_ifs
    · exact (hpow m).mono (by omega)
    · exact (hasLengthLE_of _).mono (by omega)
    · exact (((hpow _).mul (hasLengthLE_of _)).mul (hpow _).inv).mono (by omega)
  obtain ⟨w, hw, rfl⟩ := hx
  refine HasLengthLE.mono ?_ (Nat.mul_le_mul_left _ hw)
  clear hw
  induction w with
  | nil => simpa [← FreeGroup.one_eq_mk] using hasLengthLE_one (G := 2) 0
  | cons p w ih =>
    have hp : HasLengthLE (toGenusTwo m
        (PresentedGroup.mk _ (FreeGroup.mk [p]))) (2 * m + 1) := by
      obtain ⟨s, _ | _⟩ := p
      · rw [show FreeGroup.mk [(s, false)] = (FreeGroup.of s)⁻¹ from rfl, map_inv, map_inv]
        show HasLengthLE (toGenusTwo m (PresentedGroup.of s))⁻¹ _
        rw [toGenusTwo, PresentedGroup.toGroup.of]
        exact (hgen s).inv
      · show HasLengthLE (toGenusTwo m (PresentedGroup.of s)) _
        rw [toGenusTwo, PresentedGroup.toGroup.of]
        exact hgen s
    rw [← List.singleton_append, ← FreeGroup.mul_mk, map_mul, map_mul]
    exact (hp.mul ih).mono (by rw [List.length_append, List.length_singleton]; ring_nf; omega)

end NormalSurfaces.Conjugacy
