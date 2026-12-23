import Canon.RepresentationTheory.Pin2
import Canon.RepresentationTheory.RepresentationRing.Sanity
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.GroupTheory.IndexNormal
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Trace

open CategoryTheory MonoidalCategory Complex Quaternion

namespace Quaternion

/-- The quaternion `j`. -/
def jQuat : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

/-- The quaternion `i`. -/
def iQuat : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

/-- The quaternion `(3 + 4j)/5`. -/
noncomputable def tiltQuat : ℍ[ℝ] := ⟨3 / 5, 0, 4 / 5, 0⟩

/-- The unit quaternion `j`. -/
def jUnit : unitary ℍ[ℝ] := ⟨jQuat, by
  have a1 : jQuat.re = 0 := rfl
  have a2 : jQuat.imI = 0 := rfl
  have a3 : jQuat.imJ = 1 := rfl
  have a4 : jQuat.imK = 0 := rfl
  exact Unitary.mem_iff.2 ⟨(by ext <;> simp [re_mul, imI_mul, imJ_mul, imK_mul, a1, a2, a3, a4]),
    (by ext <;> simp [re_mul, imI_mul, imJ_mul, imK_mul, a1, a2, a3, a4])⟩⟩

/-- The unit quaternion `i`. -/
def iUnit : unitary ℍ[ℝ] := ⟨iQuat, by
  have a1 : iQuat.re = 0 := rfl
  have a2 : iQuat.imI = 1 := rfl
  have a3 : iQuat.imJ = 0 := rfl
  have a4 : iQuat.imK = 0 := rfl
  exact Unitary.mem_iff.2 ⟨(by ext <;> simp [re_mul, imI_mul, imJ_mul, imK_mul, a1, a2, a3, a4]),
    (by ext <;> simp [re_mul, imI_mul, imJ_mul, imK_mul, a1, a2, a3, a4])⟩⟩

/-- The unit quaternion `(3 + 4j)/5`. -/
noncomputable def tiltUnit : unitary ℍ[ℝ] := ⟨tiltQuat, by
  have a1 : tiltQuat.re = 3 / 5 := rfl
  have a2 : tiltQuat.imI = 0 := rfl
  have a3 : tiltQuat.imJ = 4 / 5 := rfl
  have a4 : tiltQuat.imK = 0 := rfl
  exact Unitary.mem_iff.2
    ⟨(by ext <;> norm_num [re_mul, imI_mul, imJ_mul, imK_mul, a1, a2, a3, a4]),
    (by ext <;> norm_num [re_mul, imI_mul, imJ_mul, imK_mul, a1, a2, a3, a4])⟩⟩

/-- Pin(2) contains `j`: the coset jS¹ is not forgotten. -/
theorem jUnit_mem_pin2 : jUnit ∈ pin2 := Or.inr ⟨rfl, rfl⟩

/-- Pin(2) is not all of Sp(1): the unit quaternion `(3 + 4j)/5` is not in Pin(2). -/
theorem tiltUnit_not_mem_pin2 : tiltUnit ∉ pin2 := by
  norm_num [mem_pin2, tiltUnit, tiltQuat]

/-- `j` as an element of Pin(2). -/
def pin2J : pin2 := ⟨jUnit, jUnit_mem_pin2⟩

/-- `i = e^{iπ/2}` as an element of Pin(2). -/
def pin2I : pin2 := ⟨iUnit, Or.inl ⟨rfl, rfl⟩⟩

/-- The circle S¹ = {a + bi} as a subgroup of Pin(2). -/
def circlePin2 : Subgroup pin2 where
  carrier := {q | ((q : unitary ℍ[ℝ]) : ℍ[ℝ]).imJ = 0 ∧ ((q : unitary ℍ[ℝ]) : ℍ[ℝ]).imK = 0}
  mul_mem' := by
    rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
    simp [imJ_mul, imK_mul, h1, h2, h3, h4]
  one_mem' := ⟨rfl, rfl⟩
  inv_mem' := by
    rintro a ⟨h1, h2⟩
    simp [← Unitary.star_eq_inv, Unitary.coe_star, h1, h2]

/-- The circle S¹ is a normal subgroup of index 2 in Pin(2), so Pin(2)/S¹ ≅ ℤ/2. -/
theorem circlePin2_index_two : circlePin2.index = 2 ∧ circlePin2.Normal := by
  have h : circlePin2.index = 2 := by
    refine Subgroup.index_eq_two_iff.2 ⟨pin2J, fun b => ?_⟩
    have hn := congrArg QuaternionAlgebra.re (Unitary.coe_star_mul_self (b : unitary ℍ[ℝ]))
    simp only [re_mul, re_star, imI_star, imJ_star, imK_star, re_one] at hn
    have j1 : ((pin2J : unitary ℍ[ℝ]) : ℍ[ℝ]).re = 0 := rfl
    have j2 : ((pin2J : unitary ℍ[ℝ]) : ℍ[ℝ]).imI = 0 := rfl
    have j3 : ((pin2J : unitary ℍ[ℝ]) : ℍ[ℝ]).imJ = 1 := rfl
    have j4 : ((pin2J : unitary ℍ[ℝ]) : ℍ[ℝ]).imK = 0 := rfl
    have e1 : b * pin2J ∈ circlePin2 ↔
        ((b : unitary ℍ[ℝ]) : ℍ[ℝ]).re = 0 ∧ ((b : unitary ℍ[ℝ]) : ℍ[ℝ]).imI = 0 := by
      show (_ ∧ _) ↔ _
      simp [imJ_mul, imK_mul, j1, j2, j3, j4]
    have e2 : b ∈ circlePin2 ↔
        ((b : unitary ℍ[ℝ]) : ℍ[ℝ]).imJ = 0 ∧ ((b : unitary ℍ[ℝ]) : ℍ[ℝ]).imK = 0 := Iff.rfl
    rw [e1, e2]
    rcases mem_pin2.1 b.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inr ⟨⟨h1, h2⟩, fun ⟨h3, h4⟩ => ?_⟩
      rw [h1, h2, h3, h4] at hn
      norm_num at hn
    · refine Or.inl ⟨⟨h1, h2⟩, fun ⟨h3, h4⟩ => ?_⟩
      rw [h1, h2, h3, h4] at hn
      norm_num at hn
  exact ⟨h, Subgroup.normal_of_index_eq_two h⟩

/-- R̃: the element `j` of the non-identity component acts by `-1`. -/
theorem pin2Sign_j : pin2Sign pin2J = -1 :=
  LinearMap.ext fun x => by simp [pin2Sign, pin2J, jUnit, jQuat]

/-- R̃: every element of the identity component S¹ acts as the identity. -/
theorem pin2Sign_of_circle (g : pin2) (h1 : ((g : unitary ℍ[ℝ]) : ℍ[ℝ]).imJ = 0)
    (h2 : ((g : unitary ℍ[ℝ]) : ℍ[ℝ]).imK = 0) : pin2Sign g = 1 := by
  have hn := congrArg QuaternionAlgebra.re (Unitary.coe_star_mul_self (g : unitary ℍ[ℝ]))
  simp only [re_mul, re_star, imI_star, imJ_star, imK_star, re_one] at hn
  rw [h1, h2] at hn
  have hs : ((g : unitary ℍ[ℝ]) : ℍ[ℝ]).re ^ 2 + ((g : unitary ℍ[ℝ]) : ℍ[ℝ]).imI ^ 2 = 1 := by
    linear_combination hn
  exact LinearMap.ext fun x => by simp [pin2Sign, h1, h2, hs]

/-- H: the central element j² = -1 acts by `-1` (left multiplication, not conjugation). -/
theorem pin2Quaternion_j_sq : pin2Quaternion (pin2J * pin2J) = -1 := by
  have j1 : ((pin2J : unitary ℍ[ℝ]) : ℍ[ℝ]).re = 0 := rfl
  have j2 : ((pin2J : unitary ℍ[ℝ]) : ℍ[ℝ]).imI = 0 := rfl
  have j3 : ((pin2J : unitary ℍ[ℝ]) : ℍ[ℝ]).imJ = 1 := rfl
  have j4 : ((pin2J : unitary ℍ[ℝ]) : ℍ[ℝ]).imK = 0 := rfl
  refine LinearMap.ext fun x => ?_
  ext <;> simp [pin2Quaternion, re_mul, imI_mul, imJ_mul, imK_mul, j1, j2, j3, j4]

/-- H: `j` acts on `1 ∈ ℍ` by `1 ↦ j`, and on `i` by `i ↦ j·i = -k` (left, not right,
multiplication). -/
theorem pin2Quaternion_j_one : pin2Quaternion pin2J 1 = ⟨0, 0, 1, 0⟩ ∧
    pin2Quaternion pin2J iQuat = ⟨0, 0, 0, -1⟩ := by
  have i1 : iQuat.re = 0 := rfl
  have i2 : iQuat.imI = 1 := rfl
  have i3 : iQuat.imJ = 0 := rfl
  have i4 : iQuat.imK = 0 := rfl
  have j1 : ((pin2J : unitary ℍ[ℝ]) : ℍ[ℝ]).re = 0 := rfl
  have j2 : ((pin2J : unitary ℍ[ℝ]) : ℍ[ℝ]).imI = 0 := rfl
  have j3 : ((pin2J : unitary ℍ[ℝ]) : ℍ[ℝ]).imJ = 1 := rfl
  have j4 : ((pin2J : unitary ℍ[ℝ]) : ℍ[ℝ]).imK = 0 := rfl
  constructor <;> ext <;> simp [pin2Quaternion, re_mul, imI_mul, imJ_mul, imK_mul, j1, j2, j3, j4,
    i1, i2, i3, i4]

/-- K: the central element j² = -1 acts trivially (K factors through Pin(2)/{±1} ≅ O(2)). -/
theorem pin2K_j_sq : pin2K (pin2J * pin2J) = 1 := by
  have j1 : ((pin2J : unitary ℍ[ℝ]) : ℍ[ℝ]).re = 0 := rfl
  have j2 : ((pin2J : unitary ℍ[ℝ]) : ℍ[ℝ]).imI = 0 := rfl
  have j3 : ((pin2J : unitary ℍ[ℝ]) : ℍ[ℝ]).imJ = 1 := rfl
  have j4 : ((pin2J : unitary ℍ[ℝ]) : ℍ[ℝ]).imK = 0 := rfl
  refine LinearMap.ext fun x => Complex.ext ?_ ?_ <;>
    simp [pin2K, pow_two, re_mul, imI_mul, imJ_mul, imK_mul, j1, j2, j3, j4]

/-- K: `j` acts as the reflection in the diagonal, swapping `1` and `i`. -/
theorem pin2K_j_swap : pin2K pin2J 1 = I ∧ pin2K pin2J I = 1 := by
  constructor <;> apply Complex.ext <;> simp [pin2K, pin2J, jUnit, jQuat, pow_two]

/-- K has weight 2 on S¹: `i = e^{iπ/2}` acts by `e^{iπ} = -1`. -/
theorem pin2K_i : pin2K pin2I = -1 :=
  LinearMap.ext fun x => Complex.ext (by simp [pin2K, pin2I, iUnit, iQuat, pow_two])
    (by simp [pin2K, pin2I, iUnit, iQuat, pow_two])

/-- D = [R̃]: virtual dimension 1, and character value -1 at `j` (so D ≠ 1). -/
theorem charHom_pin2GenD : FDRep.charHom pin2J (pin2GenD : FDRep.GrothendieckRing pin2) = -1 ∧
    FDRep.charHom 1 (pin2GenD : FDRep.GrothendieckRing pin2) = 1 := by
  have ev : ∀ (g : pin2) (V : FDRep ℝ pin2), FDRep.charHom g (FDRep.GrothendieckRing.of V) =
      LinearMap.trace ℝ V (V.ρ g) := fun g V => by
    erw [Ideal.Quotient.lift_mk, FreeAbelianGroup.liftMonoid_coe, FreeAbelianGroup.lift_apply_of]
    all_goals rfl
  have hD : ∀ g, FDRep.charHom g (pin2GenD : FDRep.GrothendieckRing pin2) =
      LinearMap.trace ℝ ℝ (pin2Sign g) := fun g => ev g (FDRep.of pin2Sign)
  have hj : pin2Sign pin2J = -1 :=
    LinearMap.ext fun x => by simp [pin2Sign, pin2J, jUnit, jQuat]
  rw [hD, hD, hj, map_one pin2Sign, map_neg (LinearMap.trace ℝ ℝ), LinearMap.trace_one,
    Module.finrank_self]
  norm_num

/-- A = K - (1 + D): virtual dimension 0, and character value -4 at `i` (weight 2). -/
theorem charHom_pin2GenA : FDRep.charHom 1 (pin2GenA : FDRep.GrothendieckRing pin2) = 0 ∧
    FDRep.charHom pin2I (pin2GenA : FDRep.GrothendieckRing pin2) = -4 := by
  have ev : ∀ (g : pin2) (V : FDRep ℝ pin2), FDRep.charHom g (FDRep.GrothendieckRing.of V) =
      LinearMap.trace ℝ V (V.ρ g) := fun g V => by
    erw [Ideal.Quotient.lift_mk, FreeAbelianGroup.liftMonoid_coe, FreeAbelianGroup.lift_apply_of]
    all_goals rfl
  have hA : ∀ g, FDRep.charHom g (pin2GenA : FDRep.GrothendieckRing pin2) =
      LinearMap.trace ℝ ℂ (pin2K g) - (1 + LinearMap.trace ℝ ℝ (pin2Sign g)) := fun g => by
    change FDRep.charHom g (FDRep.GrothendieckRing.of (FDRep.of pin2K) -
      (1 + FDRep.GrothendieckRing.of (FDRep.of pin2Sign))) = _
    rw [map_sub, map_add, map_one, ev, ev]
    all_goals rfl
  rw [hA, hA, pin2K_i, pin2Sign_of_circle pin2I rfl rfl, map_one pin2K, map_one pin2Sign,
    map_neg (LinearMap.trace ℝ ℂ), LinearMap.trace_one, LinearMap.trace_one, Module.finrank_self,
    Complex.finrank_real_complex]
  norm_num

/-- B = [H] - 2(1 + D): virtual dimension 0, and character value -8 at j² = -1. -/
theorem charHom_pin2GenB : FDRep.charHom 1 (pin2GenB : FDRep.GrothendieckRing pin2) = 0 ∧
    FDRep.charHom (pin2J * pin2J) (pin2GenB : FDRep.GrothendieckRing pin2) = -8 := by
  have ev : ∀ (g : pin2) (V : FDRep ℝ pin2), FDRep.charHom g (FDRep.GrothendieckRing.of V) =
      LinearMap.trace ℝ V (V.ρ g) := fun g V => by
    erw [Ideal.Quotient.lift_mk, FreeAbelianGroup.liftMonoid_coe, FreeAbelianGroup.lift_apply_of]
    all_goals rfl
  have hB : ∀ g, FDRep.charHom g (pin2GenB : FDRep.GrothendieckRing pin2) =
      LinearMap.trace ℝ ℍ[ℝ] (pin2Quaternion g) - 2 * (1 + LinearMap.trace ℝ ℝ (pin2Sign g)) :=
    fun g => by
    change FDRep.charHom g (FDRep.GrothendieckRing.of (FDRep.of pin2Quaternion) -
      2 * (1 + FDRep.GrothendieckRing.of (FDRep.of pin2Sign))) = _
    rw [map_sub, map_mul, map_add, map_one, map_ofNat, ev, ev]
    all_goals rfl
  have hj2 : pin2Sign (pin2J * pin2J) = 1 := LinearMap.ext fun x => by simp [pin2Sign_j]
  rw [hB, hB, pin2Quaternion_j_sq, hj2, map_one pin2Quaternion, map_one pin2Sign,
    map_neg (LinearMap.trace ℝ ℍ[ℝ]), LinearMap.trace_one, LinearMap.trace_one,
    Module.finrank_self, finrank_eq_four]
  norm_num

/-- Helper fact: the quaternion `(3 + 4i)/5` has norm 1. -/
theorem threeFour_mem_unitary : (⟨3/5, 4/5, 0, 0⟩ : ℍ[ℝ]) ∈ unitary ℍ[ℝ] := by
  let q : ℍ[ℝ] := ⟨3/5, 4/5, 0, 0⟩
  have a1 : q.re = 3 / 5 := rfl
  have a2 : q.imI = 4 / 5 := rfl
  have a3 : q.imJ = 0 := rfl
  have a4 : q.imK = 0 := rfl
  show q ∈ unitary ℍ[ℝ]
  exact Unitary.mem_iff.2
    ⟨(by ext <;> norm_num [re_mul, imI_mul, imJ_mul, imK_mul, a1, a2, a3, a4]),
    (by ext <;> norm_num [re_mul, imI_mul, imJ_mul, imK_mul, a1, a2, a3, a4])⟩

/-- The point `(3 + 4i)/5` of the circle S¹, away from `1`, `i`, `-1`, `-i`. -/
noncomputable def pin2ThreeFour : pin2 :=
  ⟨⟨⟨3/5, 4/5, 0, 0⟩, threeFour_mem_unitary⟩, Or.inl ⟨rfl, rfl⟩⟩

/-- K has weight 2 on S¹ at a generic point: `z = (3 + 4i)/5` acts on `1` by
`z² = (-7 + 24i)/25` (not by `z̄²` and not by `z⁶`). -/
theorem pin2K_threeFour : pin2K pin2ThreeFour 1 = (-7 + 24 * I) / 25 := by
  apply Complex.ext <;> norm_num [pin2K, pin2ThreeFour, pow_two]

/-- The character of B² at `i` is `(-4)² = 16`. -/
theorem charHom_pin2GenB_sq_i :
    FDRep.charHom pin2I ((pin2GenB ^ 2 : FDRep.realRepresentationRing pin2) :
      FDRep.GrothendieckRing pin2) = 16 := by
  have hB : FDRep.charHom pin2I (pin2GenB : FDRep.GrothendieckRing pin2) =
      LinearMap.trace ℝ ℍ[ℝ] (pin2Quaternion pin2I) -
        2 * (1 + LinearMap.trace ℝ ℝ (pin2Sign pin2I)) := by
    change FDRep.charHom pin2I (FDRep.GrothendieckRing.of (FDRep.of pin2Quaternion) -
      2 * (1 + FDRep.GrothendieckRing.of (FDRep.of pin2Sign))) = _
    rw [map_sub, map_mul, map_add, map_one, map_ofNat, FDRep.charHom_of, FDRep.charHom_of]
    all_goals rfl
  have hH : LinearMap.trace ℝ ℍ[ℝ] (pin2Quaternion pin2I) = 0 := by
    have i1 : iQuat.re = 0 := rfl
    have i2 : iQuat.imI = 1 := rfl
    have i3 : iQuat.imJ = 0 := rfl
    have i4 : iQuat.imK = 0 := rfl
    have j1 : jQuat.re = 0 := rfl
    have j2 : jQuat.imI = 0 := rfl
    have j3 : jQuat.imJ = 1 := rfl
    have j4 : jQuat.imK = 0 := rfl
    have e : pin2Quaternion pin2I = Algebra.lmul ℝ ℍ[ℝ]
        ((1 / 2 : ℝ) • ((jQuat * iQuat) * jQuat - jQuat * (jQuat * iQuat))) := by
      show Algebra.lmul ℝ ℍ[ℝ] iQuat = _
      congr 1
      ext <;> norm_num [re_mul, imI_mul, imJ_mul, imK_mul, i1, i2, i3, i4, j1, j2, j3, j4]
    rw [e, map_smul, map_sub, map_mul (Algebra.lmul ℝ ℍ[ℝ]) (jQuat * iQuat) jQuat,
      map_mul (Algebra.lmul ℝ ℍ[ℝ]) jQuat (jQuat * iQuat), map_smul, map_sub,
      LinearMap.trace_mul_comm ℝ (Algebra.lmul ℝ ℍ[ℝ] (jQuat * iQuat)), sub_self, smul_zero]
  push_cast
  rw [map_pow, hB, hH, pin2Sign_of_circle pin2I rfl rfl,
    LinearMap.trace_one, Module.finrank_self]
  norm_num

/-- The character of 4(A - 2B) at `i` is `4(-4 + 8) = 16`, the value of B² there. -/
theorem charHom_pin2_relation_rhs_i :
    FDRep.charHom pin2I ((4 * (pin2GenA - 2 * pin2GenB) : FDRep.realRepresentationRing pin2) :
      FDRep.GrothendieckRing pin2) = 16 := by
  have hB : FDRep.charHom pin2I (pin2GenB : FDRep.GrothendieckRing pin2) =
      LinearMap.trace ℝ ℍ[ℝ] (pin2Quaternion pin2I) -
        2 * (1 + LinearMap.trace ℝ ℝ (pin2Sign pin2I)) := by
    change FDRep.charHom pin2I (FDRep.GrothendieckRing.of (FDRep.of pin2Quaternion) -
      2 * (1 + FDRep.GrothendieckRing.of (FDRep.of pin2Sign))) = _
    rw [map_sub, map_mul, map_add, map_one, map_ofNat, FDRep.charHom_of, FDRep.charHom_of]
    all_goals rfl
  have hH : LinearMap.trace ℝ ℍ[ℝ] (pin2Quaternion pin2I) = 0 := by
    have i1 : iQuat.re = 0 := rfl
    have i2 : iQuat.imI = 1 := rfl
    have i3 : iQuat.imJ = 0 := rfl
    have i4 : iQuat.imK = 0 := rfl
    have j1 : jQuat.re = 0 := rfl
    have j2 : jQuat.imI = 0 := rfl
    have j3 : jQuat.imJ = 1 := rfl
    have j4 : jQuat.imK = 0 := rfl
    have e : pin2Quaternion pin2I = Algebra.lmul ℝ ℍ[ℝ]
        ((1 / 2 : ℝ) • ((jQuat * iQuat) * jQuat - jQuat * (jQuat * iQuat))) := by
      show Algebra.lmul ℝ ℍ[ℝ] iQuat = _
      congr 1
      ext <;> norm_num [re_mul, imI_mul, imJ_mul, imK_mul, i1, i2, i3, i4, j1, j2, j3, j4]
    rw [e, map_smul, map_sub, map_mul (Algebra.lmul ℝ ℍ[ℝ]) (jQuat * iQuat) jQuat,
      map_mul (Algebra.lmul ℝ ℍ[ℝ]) jQuat (jQuat * iQuat), map_smul, map_sub,
      LinearMap.trace_mul_comm ℝ (Algebra.lmul ℝ ℍ[ℝ] (jQuat * iQuat)), sub_self, smul_zero]
  have hA : FDRep.charHom pin2I (pin2GenA : FDRep.GrothendieckRing pin2) = -4 :=
    charHom_pin2GenA.2
  have e : ((4 * (pin2GenA - 2 * pin2GenB) : FDRep.realRepresentationRing pin2) :
      FDRep.GrothendieckRing pin2) = 4 * ((pin2GenA : FDRep.GrothendieckRing pin2) -
        2 * (pin2GenB : FDRep.GrothendieckRing pin2)) := by
    push_cast
    rfl
  have h4 : FDRep.charHom pin2I (4 * ((pin2GenA : FDRep.GrothendieckRing pin2) -
      2 * (pin2GenB : FDRep.GrothendieckRing pin2))) =
      4 * (FDRep.charHom pin2I (pin2GenA : FDRep.GrothendieckRing pin2) -
        2 * FDRep.charHom pin2I (pin2GenB : FDRep.GrothendieckRing pin2)) := by
    simp only [map_mul, map_sub, map_ofNat]
  rw [e, h4, hA, hB, hH, pin2Sign_of_circle pin2I rfl rfl, LinearMap.trace_one,
    Module.finrank_self]
  norm_num

/-- A at `j` (where D = -1): `tr K(j) - (1 + tr R̃(j)) = 0 - 0 = 0`, as `j` acts on ℂ by the
reflection `x ↦ i·x̄` of trace 0. -/
theorem charHom_pin2GenA_j :
    FDRep.charHom pin2J (pin2GenA : FDRep.GrothendieckRing pin2) = 0 := by
  have hA : FDRep.charHom pin2J (pin2GenA : FDRep.GrothendieckRing pin2) =
      LinearMap.trace ℝ ℂ (pin2K pin2J) - (1 + LinearMap.trace ℝ ℝ (pin2Sign pin2J)) := by
    change FDRep.charHom pin2J (FDRep.GrothendieckRing.of (FDRep.of pin2K) -
      (1 + FDRep.GrothendieckRing.of (FDRep.of pin2Sign))) = _
    rw [map_sub, map_add, map_one, FDRep.charHom_of, FDRep.charHom_of]
    all_goals rfl
  have hK : LinearMap.trace ℝ ℂ (pin2K pin2J) = 0 := by
    rw [LinearMap.trace_eq_matrix_trace ℝ basisOneI, Matrix.trace_fin_two]
    simp [LinearMap.toMatrix_apply, pin2K, pin2J, jUnit, jQuat]
  rw [hA, hK, pin2Sign_j, map_neg (LinearMap.trace ℝ ℝ), LinearMap.trace_one,
    Module.finrank_self]
  norm_num

/-- B at `j` (where D = -1): `tr H(j) - 2(1 + tr R̃(j)) = 0 - 0 = 0`, as left multiplication by
`j` on ℍ has trace 0. -/
theorem charHom_pin2GenB_j :
    FDRep.charHom pin2J (pin2GenB : FDRep.GrothendieckRing pin2) = 0 := by
  have hB : FDRep.charHom pin2J (pin2GenB : FDRep.GrothendieckRing pin2) =
      LinearMap.trace ℝ ℍ[ℝ] (pin2Quaternion pin2J) -
        2 * (1 + LinearMap.trace ℝ ℝ (pin2Sign pin2J)) := by
    change FDRep.charHom pin2J (FDRep.GrothendieckRing.of (FDRep.of pin2Quaternion) -
      2 * (1 + FDRep.GrothendieckRing.of (FDRep.of pin2Sign))) = _
    rw [map_sub, map_mul, map_add, map_one, map_ofNat, FDRep.charHom_of, FDRep.charHom_of]
    all_goals rfl
  have hH : LinearMap.trace ℝ ℍ[ℝ] (pin2Quaternion pin2J) = 0 := by
    have i1 : iQuat.re = 0 := rfl
    have i2 : iQuat.imI = 1 := rfl
    have i3 : iQuat.imJ = 0 := rfl
    have i4 : iQuat.imK = 0 := rfl
    have j1 : jQuat.re = 0 := rfl
    have j2 : jQuat.imI = 0 := rfl
    have j3 : jQuat.imJ = 1 := rfl
    have j4 : jQuat.imK = 0 := rfl
    have e : pin2Quaternion pin2J = Algebra.lmul ℝ ℍ[ℝ]
        ((1 / 2 : ℝ) • ((iQuat * jQuat) * iQuat - iQuat * (iQuat * jQuat))) := by
      show Algebra.lmul ℝ ℍ[ℝ] jQuat = _
      congr 1
      ext <;> norm_num [re_mul, imI_mul, imJ_mul, imK_mul, i1, i2, i3, i4, j1, j2, j3, j4]
    rw [e, map_smul, map_sub, map_mul (Algebra.lmul ℝ ℍ[ℝ]) (iQuat * jQuat) iQuat,
      map_mul (Algebra.lmul ℝ ℍ[ℝ]) iQuat (iQuat * jQuat), map_smul, map_sub,
      LinearMap.trace_mul_comm ℝ (Algebra.lmul ℝ ℍ[ℝ] (iQuat * jQuat)), sub_self, smul_zero]
  rw [hB, hH, pin2Sign_j, map_neg (LinearMap.trace ℝ ℝ), LinearMap.trace_one,
    Module.finrank_self]
  norm_num

/-- No map `x ↦ c·x̄` squares to `-1`: its square is `x ↦ |c|²·x`. So j² = -1 cannot act by
`-1` through a reflection. -/
theorem conj_reflection_sq_ne_neg_one (c : ℂ) :
    (c • conjAe.toLinearMap : ℂ →ₗ[ℝ] ℂ) * (c • conjAe.toLinearMap) ≠ -1 := by
  intro h
  have h1 := congrArg Complex.re (LinearMap.congr_fun h 1)
  simp only [Module.End.mul_apply, LinearMap.smul_apply, AlgEquiv.toLinearMap_apply, conjAe_coe,
    map_one, smul_eq_mul, mul_one, LinearMap.neg_apply, Module.End.one_apply, neg_re,
    one_re, mul_re, conj_re, conj_im] at h1
  nlinarith [sq_nonneg c.re, sq_nonneg c.im]

end Quaternion

