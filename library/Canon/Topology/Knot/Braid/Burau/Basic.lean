import Canon.Topology.Knot.Braid.Group
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

noncomputable section

namespace BraidGroup

variable {S : Type*} [CommRing S]
variable {m : ℕ}

def lift {H : Type*} [Group H] (x : Fin (m - 1) → H)
    (hfar : ∀ u v : Fin (m - 1), u.val + 1 < v.val → x u * x v = x v * x u)
    (hnear : ∀ u v : Fin (m - 1), u.val + 1 = v.val →
      x u * (x v * x u) = x v * (x u * x v)) :
    BraidGroup m →* H :=
  PresentedGroup.toGroup (f := x) <| by
    rintro _ ⟨⟨u, v⟩, rfl⟩
    simp only [CoxeterMatrix.braidRelation, Function.uncurry_apply_pair, Function.comp_def,
      FreeGroup.lift_apply_of, List.map_map, map_list_prod, map_inv, map_mul,
      mul_inv_eq_one]
    rw [CoxeterSystem.braidWord, CoxeterSystem.braidWord, (CoxeterMatrix.A (m - 1)).symmetric v u]
    rcases eq_or_ne u v with rfl | huv
    · rfl
    have hdist : u.val ≠ v.val := fun heq => huv (Fin.ext heq)
    by_cases hadj : v.val + 1 = u.val ∨ u.val + 1 = v.val
    · have hthree : CoxeterMatrix.A (m - 1) u v = 3 := by
        show (if u = v then 1 else _) = 3
        rw [if_neg huv, if_pos hadj]
      simp only [hthree, CoxeterSystem.alternatingWord, List.map_cons, List.map_nil,
        List.concat_eq_append, List.cons_append, List.nil_append, List.prod_cons,
        List.prod_nil, mul_one]
      rcases hadj with hvu | huv'
      · exact hnear v u hvu
      · exact (hnear u v huv').symm
    · have htwo : CoxeterMatrix.A (m - 1) u v = 2 := by
        show (if u = v then 1 else _) = 2
        rw [if_neg huv, if_neg hadj]
      simp only [htwo, CoxeterSystem.alternatingWord, List.map_cons, List.map_nil,
        List.concat_eq_append, List.cons_append, List.nil_append, List.prod_cons,
        List.prod_nil, mul_one]
      rcases Nat.lt_or_gt_of_ne hdist with hlow | hhigh
      · exact hfar u v (by omega)
      · exact (hfar v u (by omega)).symm

def coordOfNat (y : Fin m → S) (d : ℕ) : S :=
  if hd : d < m then y ⟨d, hd⟩ else 0

def burauBlock (k : ℕ) (c₁ c₂ c₃ c₄ : S) :
    (Fin m → S) →ₗ[S] (Fin m → S) where
  toFun y d :=
    if d.val = k then c₁ * coordOfNat y k + c₂ * coordOfNat y (k + 1)
    else if d.val = k + 1 then c₃ * coordOfNat y k + c₄ * coordOfNat y (k + 1)
    else y d
  map_add' y y' := by
    funext d
    simp only [Pi.add_apply, coordOfNat]
    split_ifs <;> ring
  map_smul' b y := by
    funext d
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, coordOfNat]
    split_ifs <;> ring

def burauGen (q : Sˣ) (e : Fin (m - 1)) : LinearMap.GeneralLinearGroup S (Fin m → S) where
  val := burauBlock e.val (1 - q) q 1 0
  inv := burauBlock e.val 0 1 ↑q⁻¹ (1 - ↑q⁻¹)
  val_inv := LinearMap.ext fun y => funext fun pos => by
    obtain ⟨k, hk⟩ := e
    obtain ⟨d, hd⟩ := pos
    obtain rfl | rfl | ⟨hdk, hdk'⟩ : k = d ∨ d = k + 1 ∨ (d ≠ k ∧ d ≠ k + 1) := by omega
    all_goals
      simp (disch := omega) only [coordOfNat, burauBlock, if_true, dif_pos, if_neg,
        AddHom.coe_mk, LinearMap.coe_mk, Module.End.one_apply, Module.End.mul_apply]
    all_goals first
      | linear_combination (y ⟨k, by omega⟩ - y ⟨k + 1, by omega⟩) * q.mul_inv
      | ring1
  inv_val := LinearMap.ext fun y => funext fun pos => by
    obtain ⟨k, hk⟩ := e
    obtain ⟨d, hd⟩ := pos
    obtain rfl | rfl | ⟨hdk, hdk'⟩ : k = d ∨ d = k + 1 ∨ (d ≠ k ∧ d ≠ k + 1) := by omega
    all_goals
      simp (disch := omega) only [coordOfNat, burauBlock, if_true, dif_pos, if_neg,
        AddHom.coe_mk, LinearMap.coe_mk, Module.End.one_apply, Module.End.mul_apply]
    all_goals first
      | linear_combination (y ⟨k + 1, by omega⟩ - y ⟨k, by omega⟩) * q.inv_mul
      | ring1

def burauAt (B : Type*) [CommRing B] (q : Bˣ) (N : ℕ) : BraidGroup N →* GL (Fin N) B := by
  refine Matrix.GeneralLinearGroup.toLin.symm.toMonoidHom.comp (lift (burauGen q) ?_ ?_)
  · rintro ⟨k, hk⟩ ⟨l, hl⟩ (hkl : k + 1 < l)
    refine Units.ext (LinearMap.ext fun y => funext ?_)
    rintro ⟨d, hd⟩
    obtain rfl | rfl | rfl | rfl | ⟨h₁, h₂, h₃, h₄⟩ :
        k = d ∨ d = k + 1 ∨ l = d ∨ d = l + 1 ∨
          (d ≠ k ∧ d ≠ k + 1 ∧ d ≠ l ∧ d ≠ l + 1) := by omega
    all_goals
      simp (disch := omega) only [coordOfNat, burauBlock, burauGen, if_true, dif_pos, if_neg,
        AddHom.coe_mk, LinearMap.coe_mk, Module.End.mul_apply, Units.val_mul]
  · rintro ⟨k, hk⟩ ⟨l, hl⟩ (rfl : k + 1 = l)
    refine Units.ext (LinearMap.ext fun y => funext ?_)
    rintro ⟨d, hd⟩
    obtain rfl | rfl | rfl | ⟨h₁, h₂, h₃⟩ :
        k = d ∨ d = k + 1 ∨ d = k + 1 + 1 ∨
          (d ≠ k ∧ d ≠ k + 1 ∧ d ≠ k + 1 + 1) := by omega
    all_goals
      simp (disch := omega) only [coordOfNat, burauBlock, burauGen, if_true, dif_pos, if_neg,
        AddHom.coe_mk, LinearMap.coe_mk, Module.End.mul_apply, Units.val_mul]
    all_goals ring1

def burau (N : ℕ) :
    BraidGroup N →* GL (Fin N) (LaurentPolynomial ℤ) :=
  burauAt (LaurentPolynomial ℤ) (LaurentPolynomial.isUnit_T 1).unit N

def reducedBurauRow (k : ℕ) (c₁ c₂ c₃ : S) :
    (Fin m → S) →ₗ[S] (Fin m → S) where
  toFun y d :=
    if d.val = k then
      c₁ * (if k = 0 then 0 else coordOfNat y (k - 1)) + c₂ * coordOfNat y k +
        c₃ * coordOfNat y (k + 1)
    else y d
  map_add' y y' := by
    funext d
    simp only [Pi.add_apply, coordOfNat]
    split_ifs <;> ring
  map_smul' b y := by
    funext d
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, coordOfNat]
    split_ifs <;> ring

def reducedBurauGen (q : Sˣ) (e : Fin (m - 1)) :
    LinearMap.GeneralLinearGroup S (Fin (m - 1) → S) where
  val := reducedBurauRow e.val 1 (-q) q
  inv := reducedBurauRow e.val ↑q⁻¹ (-↑q⁻¹) 1
  val_inv := LinearMap.ext fun y => funext fun pos => by
    obtain ⟨k, hk⟩ := e
    obtain ⟨d, hd⟩ := pos
    obtain rfl | hdk : k = d ∨ d ≠ k := by omega
    all_goals by_cases hfirst : k = 0
    all_goals by_cases hlast : k + 1 < m - 1
    all_goals
      simp (disch := omega) only [coordOfNat, reducedBurauRow, if_true, dif_pos, dif_neg,
        if_pos, if_neg, AddHom.coe_mk, LinearMap.coe_mk, Module.End.one_apply,
        Module.End.mul_apply]
    all_goals first
      | linear_combination (y ⟨k, by omega⟩ - y ⟨k - 1, by omega⟩) * q.mul_inv
      | linear_combination y ⟨k, by omega⟩ * q.mul_inv
      | omega
  inv_val := LinearMap.ext fun y => funext fun pos => by
    obtain ⟨k, hk⟩ := e
    obtain ⟨d, hd⟩ := pos
    obtain rfl | hdk : k = d ∨ d ≠ k := by omega
    all_goals by_cases hfirst : k = 0
    all_goals by_cases hlast : k + 1 < m - 1
    all_goals
      simp (disch := omega) only [coordOfNat, reducedBurauRow, if_true, dif_pos, dif_neg,
        if_pos, if_neg, AddHom.coe_mk, LinearMap.coe_mk, Module.End.one_apply,
        Module.End.mul_apply]
    all_goals first
      | linear_combination (y ⟨k, by omega⟩ - y ⟨k + 1, by omega⟩) * q.inv_mul
      | linear_combination y ⟨k, by omega⟩ * q.inv_mul
      | omega

def reducedBurauAt (B : Type*) [CommRing B] (q : Bˣ) (N : ℕ) :
    BraidGroup N →* GL (Fin (N - 1)) B := by
  refine Matrix.GeneralLinearGroup.toLin.symm.toMonoidHom.comp (lift (reducedBurauGen q) ?_ ?_)
  · rintro ⟨k, hk⟩ ⟨l, hl⟩ (hkl : k + 1 < l)
    refine Units.ext (LinearMap.ext fun y => funext ?_)
    rintro ⟨d, hd⟩
    obtain rfl | rfl | ⟨hdk, hdl⟩ : k = d ∨ l = d ∨ (d ≠ k ∧ d ≠ l) := by omega
    all_goals by_cases hfirst : k = 0
    all_goals by_cases hlast : l + 1 < N - 1
    all_goals
      simp (disch := omega) only [coordOfNat, reducedBurauRow, reducedBurauGen, if_true,
        dif_pos, dif_neg, if_pos, if_neg, AddHom.coe_mk, LinearMap.coe_mk,
        Module.End.mul_apply, Units.val_mul]
  · rintro ⟨k, hk⟩ ⟨l, hl⟩ (rfl : k + 1 = l)
    refine Units.ext (LinearMap.ext fun y => funext ?_)
    rintro ⟨d, hd⟩
    obtain rfl | rfl | ⟨hdk, hdk'⟩ : k = d ∨ d = k + 1 ∨ (d ≠ k ∧ d ≠ k + 1) := by omega
    all_goals by_cases hfirst : k = 0
    all_goals by_cases hlast : k + 1 + 1 < N - 1
    all_goals
      simp (disch := omega) only [coordOfNat, reducedBurauRow, reducedBurauGen,
        Nat.add_sub_cancel, if_true, dif_pos, dif_neg, if_pos, if_neg, AddHom.coe_mk,
        LinearMap.coe_mk, Module.End.mul_apply, Units.val_mul]
    all_goals ring1

def reducedBurau (N : ℕ) :
    BraidGroup N →* GL (Fin (N - 1)) (LaurentPolynomial ℤ) :=
  reducedBurauAt (LaurentPolynomial ℤ) (LaurentPolynomial.isUnit_T 1).unit N

end BraidGroup

end
