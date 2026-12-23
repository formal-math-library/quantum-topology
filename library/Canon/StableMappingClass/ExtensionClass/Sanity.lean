/-
Tests for the class of a central extension by the integers.
-/
import Canon.StableMappingClass.ExtensionClass
import Canon.Lemmas.StableMappingClass.ExtensionClass.Basic
import Canon.Lemmas.StableMappingClass.ExtensionClass.Split
import Canon.Lemmas.StableMappingClass.ExtensionClass.Transport
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the class of a central extension by the integers

Existence and uniqueness; the commutator of lifts of commuting elements; the Heisenberg
extension of `ℤ²`, whose class is `1` on the torus, and `-1` for the other generator; the product
extension, whose class is zero; with integral coefficients the class is zero exactly for split
extensions, so that of `ℤ` over `ℤ/n`, `n ≥ 2`, is not zero; the inverse generator is opposite in
class and isomorphisms of extensions carry it along; generators of finite order, non-central ones
and generators of too small a subgroup have no class.
-/

namespace StableMappingClass.ExtensionClassSanity

open groupCohomology CategoryTheory

universe u

variable {k B : Type u} [CommRing k] [Group B] {A : Type*} [Group A] {q : A →* B} {t : A}

/-- A central extension by the integers has exactly one class. -/
theorem existsUnique_class (hq : Function.Surjective q) (hc : t ∈ Subgroup.center A)
    (ht : ¬ IsOfFinOrder t) (hk : q.ker = Subgroup.zpowers t) :
    ∃! e : groupCohomology (Rep.trivial k B k) 2, IsExtensionClass q t e := by
  obtain ⟨e, he⟩ := exists_isExtensionClass (k := k) hq hc ht hk
  exact ⟨e, he, fun e' he' => he'.unique he⟩

/-- For commuting `a` and `b` with lifts `x` and `y`, if `x y = t ^ m y x` then the class takes
the value `m` on the torus `[a | b] - [b | a]`. -/
theorem commutator_lifts {e : groupCohomology (Rep.trivial k B k) 2} (h : IsExtensionClass q t e)
    {a b : B} (hab : a * b = b * a) {x y : A} (hx : q x = a) (hy : q y = b) {m : ℤ}
    (hm : x * y = t ^ m * (y * x)) :
    ∃ z, π (Rep.trivial k B k) 2 z = e ∧
      iCocycles (Rep.trivial k B k) 2 z ![a, b] - iCocycles (Rep.trivial k B k) 2 z ![b, a] =
        (m : k) := by
  obtain ⟨-, hc, ht, hk, s, c, z, hs, hfs, hz, rfl⟩ := h
  refine ⟨z, rfl, ?_⟩
  have hd : ∀ (w : A) (d : B), q w = d → ∃ i : ℤ, w = t ^ i * s d := by
    intro w d hw
    have hm : w * (s d)⁻¹ ∈ q.ker := by simp [hs, hw]
    rw [hk, Subgroup.mem_zpowers_iff] at hm
    obtain ⟨i, hi⟩ := hm
    exact ⟨i, by rw [hi]; group⟩
  obtain ⟨i, rfl⟩ := hd x a hx
  obtain ⟨j, rfl⟩ := hd y b hy
  have sw : ∀ (i j : ℤ) (d d' : B),
      t ^ i * s d * (t ^ j * s d') = t ^ (i + j + c d d') * s (d * d') := by
    intro i j d d'
    rw [mul_assoc (t ^ i), ← mul_assoc (s d), zpow_mul_comm_of_mem_center hc j (s d), mul_assoc,
      hfs, zpow_add, zpow_add]
    group
  rw [sw, sw, hab, ← mul_assoc, ← zpow_add, mul_left_inj,
    zpow_eq_zpow_iff_of_not_isOfFinOrder ht] at hm
  rw [hz, hz]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have e := congrArg (fun n : ℤ => (n : k)) hm
  push_cast at e
  linear_combination e

/-- The group of integer Heisenberg triples `(x, y, z)`. -/
@[ext]
structure Heis where
  /-- The first coordinate. -/
  x : ℤ
  /-- The second coordinate. -/
  y : ℤ
  /-- The central coordinate. -/
  z : ℤ

local instance instMulHeis : Mul Heis :=
  ⟨fun a b => ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x * b.y⟩⟩

local instance instOneHeis : One Heis := ⟨⟨0, 0, 0⟩⟩

local instance instInvHeis : Inv Heis := ⟨fun a => ⟨-a.x, -a.y, -a.z + a.x * a.y⟩⟩

theorem heis_mul (a b : Heis) : a * b = ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x * b.y⟩ := rfl

theorem heis_one : (1 : Heis) = ⟨0, 0, 0⟩ := rfl

theorem heis_inv (a : Heis) : a⁻¹ = ⟨-a.x, -a.y, -a.z + a.x * a.y⟩ := rfl

local instance instGroupHeis : Group Heis where
  mul_assoc a b c := by
    simp only [heis_mul, Heis.mk.injEq]
    exact ⟨add_assoc _ _ _, add_assoc _ _ _, by ring⟩
  one_mul a := by simp [heis_mul, heis_one]
  mul_one a := by simp [heis_mul, heis_one]
  inv_mul_cancel a := by simp [heis_mul, heis_one, heis_inv]

/-- The projection of the Heisenberg group to `ℤ²`. -/
def proj : Heis →* Multiplicative (ℤ × ℤ) where
  toFun a := Multiplicative.ofAdd (a.x, a.y)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem central_zpow (n : ℤ) : (⟨0, 0, 1⟩ : Heis) ^ n = ⟨0, 0, n⟩ := by
  induction n using Int.induction_on with
  | zero => rfl
  | succ n ih => rw [zpow_add_one, ih, heis_mul]; simp
  | pred n ih =>
    rw [zpow_sub_one, ih, show (⟨0, 0, 1⟩ : Heis)⁻¹ = ⟨0, 0, -1⟩ from rfl, heis_mul]
    simp [sub_eq_add_neg]

theorem heis_hyps :
    Function.Surjective proj ∧ (⟨0, 0, 1⟩ : Heis) ∈ Subgroup.center Heis ∧
      ¬ IsOfFinOrder (⟨0, 0, 1⟩ : Heis) ∧ proj.ker = Subgroup.zpowers (⟨0, 0, 1⟩ : Heis) := by
  refine ⟨fun v => ⟨⟨v.toAdd.1, v.toAdd.2, 0⟩, rfl⟩, ?_, ?_, ?_⟩
  · rw [Subgroup.mem_center_iff]
    intro a
    simp [heis_mul, add_comm]
  · rw [← injective_zpow_iff_not_isOfFinOrder]
    intro m n h
    simp only [central_zpow] at h
    exact congrArg Heis.z h
  · ext a
    rw [MonoidHom.mem_ker, Subgroup.mem_zpowers_iff]
    constructor
    · intro h
      refine ⟨a.z, ?_⟩
      rw [central_zpow]
      have h' := congrArg Multiplicative.toAdd h
      ext <;> simp [proj, Prod.ext_iff] at h' ⊢ <;> simp [h']
    · rintro ⟨n, rfl⟩
      rw [central_zpow]
      rfl

/-- The Heisenberg extension has class `1` on the torus. -/
theorem heisenberg_value :
    (∃ e, IsExtensionClass (k := ℚ) proj ⟨0, 0, 1⟩ e) ∧
      ∀ e, IsExtensionClass (k := ℚ) proj ⟨0, 0, 1⟩ e → ∃ z, π _ 2 z = e ∧
        iCocycles (Rep.trivial ℚ (Multiplicative (ℤ × ℤ)) ℚ) 2 z
            ![Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1)] -
          iCocycles (Rep.trivial ℚ (Multiplicative (ℤ × ℤ)) ℚ) 2 z
            ![Multiplicative.ofAdd (0, 1), Multiplicative.ofAdd (1, 0)] = 1 := by
  obtain ⟨hq, hc, ht, hk⟩ := heis_hyps
  refine ⟨exists_isExtensionClass hq hc ht hk, fun e he => ?_⟩
  obtain ⟨z, hz, h⟩ := commutator_lifts he (a := Multiplicative.ofAdd (1, 0))
    (b := Multiplicative.ofAdd (0, 1)) (mul_comm _ _) (x := ⟨1, 0, 0⟩) (y := ⟨0, 1, 0⟩) rfl rfl
    (m := 1) (by simp [heis_mul])
  exact ⟨z, hz, h.trans Int.cast_one⟩

/-- With the other generator the class is `-1` on the torus, so it is not the same class. -/
theorem heisenberg_inverse_ne
    (e e' : groupCohomology (Rep.trivial ℚ (Multiplicative (ℤ × ℤ)) ℚ) 2)
    (h : IsExtensionClass proj (⟨0, 0, 1⟩ : Heis) e)
    (h' : IsExtensionClass proj (⟨0, 0, 1⟩ : Heis)⁻¹ e') : e ≠ e' := by
  rintro rfl
  obtain ⟨z, hz, hv⟩ := commutator_lifts h (a := Multiplicative.ofAdd (1, 0))
    (b := Multiplicative.ofAdd (0, 1)) (mul_comm _ _) (x := ⟨1, 0, 0⟩) (y := ⟨0, 1, 0⟩) rfl rfl
    (m := 1) (by simp [heis_mul])
  obtain ⟨z', hz', hv'⟩ := commutator_lifts h' (a := Multiplicative.ofAdd (1, 0))
    (b := Multiplicative.ofAdd (0, 1)) (mul_comm _ _) (x := ⟨1, 0, 0⟩) (y := ⟨0, 1, 0⟩) rfl rfl
    (m := -1) (by simp [heis_mul])
  have h0 : π (Rep.trivial ℚ (Multiplicative (ℤ × ℤ)) ℚ) 2 (z - z') = 0 := by
    rw [map_sub, hz, hz', sub_self]
  rw [TrivialCup.π_eq_zero_iff,
    show (ComplexShape.up ℕ).prev 2 = 1 from CochainComplex.prev_nat_succ 1] at h0
  obtain ⟨v, hvd⟩ := h0
  have hdiff : ∀ x, iCocycles (Rep.trivial ℚ (Multiplicative (ℤ × ℤ)) ℚ) 2 z x -
      iCocycles (Rep.trivial ℚ (Multiplicative (ℤ × ℤ)) ℚ) 2 z' x =
      v ![x 1] - v ![x 0 * x 1] + v ![x 0] := by
    intro x
    have hw := congrFun (congrArg (iCocycles _ 2) hvd) x
    rw [map_sub] at hw
    refine hw.symm.trans ?_
    refine (congrFun (ConcreteCategory.congr_hom
      ((inhomogeneousCochains _).toCycles_i 1 2) v) x).trans ?_
    rw [inhomogeneousCochains.d_def]
    have hv' : v = fun y => v ![y 0] := funext fun y =>
      congrArg v (funext fun i => by fin_cases i; rfl)
    conv_lhs => rw [hv']
    exact d_one_apply (fun b => v ![b]) x
  have e1 := hdiff ![Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1)]
  have e2 := hdiff ![Multiplicative.ofAdd (0, 1), Multiplicative.ofAdd (1, 0)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e1 e2
  rw [mul_comm (Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ)))] at e2
  push_cast at hv hv'
  linarith

/-- The product extension has class zero. -/
theorem product_eq_zero (e : groupCohomology (Rep.trivial k B k) 2)
    (h : IsExtensionClass (MonoidHom.snd (Multiplicative ℤ) B) (Multiplicative.ofAdd 1, 1) e) :
    e = 0 := by
  refine h.unique ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun b => (1, b), fun _ _ => 0, 0,
    fun _ => rfl, fun a b => by simp, fun x => ?_, map_zero _⟩
  rw [map_zero]
  exact Int.cast_zero.symm

/-- The product extension is one, so its class exists. -/
theorem product_exists :
    ∃ e : groupCohomology (Rep.trivial k B k) 2,
      IsExtensionClass (MonoidHom.snd (Multiplicative ℤ) B) (Multiplicative.ofAdd 1, 1) e := by
  refine exists_isExtensionClass (fun b => ⟨(1, b), rfl⟩) ?_ ?_ ?_
  · rw [Subgroup.mem_center_iff]
    intro a
    ext <;> simp [mul_comm]
  · rw [← injective_zpow_iff_not_isOfFinOrder]
    intro m n h
    simpa [← ofAdd_zsmul] using congrArg Prod.fst h
  · ext ⟨a, b⟩
    rw [MonoidHom.mem_ker, Subgroup.mem_zpowers_iff]
    constructor
    · rintro (rfl : b = 1)
      exact ⟨a.toAdd, by ext <;> simp [← ofAdd_zsmul]⟩
    · rintro ⟨n, hn⟩
      simpa using (congrArg Prod.snd hn).symm

/-- A generator of finite order has no class. -/
theorem finite_order (e : groupCohomology (Rep.trivial ℚ Unit ℚ) 2) :
    ¬ IsExtensionClass (1 : Multiplicative (ZMod 2) →* Unit) (Multiplicative.ofAdd 1) e :=
  fun h => h.2.2.1 (isOfFinOrder_of_finite _)

/-- A generator that is not central has no class: the rotations of the infinite dihedral
group. -/
theorem not_central {B : Type} [Group B] (q : DihedralGroup 0 →* B)
    (e : groupCohomology (Rep.trivial ℚ B ℚ) 2) :
    ¬ IsExtensionClass q (DihedralGroup.r 1) e := by
  intro h
  have h1 := Subgroup.mem_center_iff.1 h.2.1 (DihedralGroup.sr 0)
  simp only [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr] at h1
  have h2 : (0 + 1 : ZMod 0) = 0 - 1 := DihedralGroup.sr.inj h1
  exact absurd (show (1 : ℤ) = -1 from by simp at h2) (by norm_num)

/-- The square of a generator of the kernel has no class. -/
theorem small_kernel (e : groupCohomology (Rep.trivial ℚ Unit ℚ) 2) :
    ¬ IsExtensionClass (1 : Multiplicative ℤ →* Unit) (Multiplicative.ofAdd 2) e := by
  intro h
  have h1 : Multiplicative.ofAdd (1 : ℤ) ∈ (1 : Multiplicative ℤ →* Unit).ker := rfl
  rw [h.2.2.2.1, Subgroup.mem_zpowers_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have h2 := congrArg Multiplicative.toAdd hn
  simp at h2
  omega

/-- The inverse generator gives exactly the opposite class. -/
theorem inverse_eq_neg {e e' : groupCohomology (Rep.trivial k B k) 2}
    (h : IsExtensionClass q t e) (h' : IsExtensionClass q t⁻¹ e') : e' = -e :=
  h'.unique h.inv

/-- An isomorphism of extensions carries the class along. -/
theorem class_of_iso {B' : Type u} [Group B'] {A' : Type*} [Group A'] {q' : A' →* B'}
    {e : groupCohomology (Rep.trivial k B k) 2} {e' : groupCohomology (Rep.trivial k B' k) 2}
    (h : IsExtensionClass q t e) (a : A ≃* A') (b : B ≃* B') (hab : ∀ x, q' (a x) = b (q x))
    (h' : IsExtensionClass q' (a t) e') :
    e' = groupCohomology.map b.symm.toMonoidHom (𝟙 (Rep.trivial k B' k)) 2 e :=
  h'.unique (h.map_mulEquiv a b hab)

/-- The integral class is zero exactly when the extension splits. -/
theorem integral_eq_zero_iff_split {B : Type} [Group B] {A : Type*} [Group A] {q : A →* B} {t : A}
    {e : groupCohomology (Rep.trivial ℤ B ℤ) 2} (h : IsExtensionClass q t e) :
    e = 0 ↔ ∃ σ : B →* A, q.comp σ = MonoidHom.id B :=
  h.eq_zero_iff_exists_section

/-- Reduction modulo `n`, as a map of the multiplicative copies. -/
def reduce (n : ℕ) : Multiplicative ℤ →* Multiplicative (ZMod n) :=
  (Int.castAddHom (ZMod n)).toMultiplicative

/-- For `n ≥ 2` the extension `ℤ → ℤ → ℤ/n` has an integral class that is not zero, as a
homomorphism from a finite group to `ℤ` is trivial. -/
theorem exists_reduce_class_ne_zero (n : ℕ) (hn : 2 ≤ n) :
    ∃ e : groupCohomology (Rep.trivial ℤ (Multiplicative (ZMod n)) ℤ) 2,
      IsExtensionClass (reduce n) (Multiplicative.ofAdd (n : ℤ)) e ∧ e ≠ 0 := by
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨hn⟩
  have hker : (reduce n).ker = Subgroup.zpowers (Multiplicative.ofAdd (n : ℤ)) := by
    refine SetLike.ext fun a => ?_
    rw [MonoidHom.mem_ker, Subgroup.mem_zpowers_iff]
    show ((a.toAdd : ZMod n) = 0) ↔ _
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact exists_congr fun d => ⟨fun h => Multiplicative.toAdd.injective (by simp [h, mul_comm]),
      fun h => by simp [← h, mul_comm]⟩
  obtain ⟨e, he⟩ := exists_isExtensionClass (k := ℤ) (q := reduce n)
    (t := Multiplicative.ofAdd (n : ℤ))
    (fun b => ⟨Multiplicative.ofAdd (b.toAdd.val : ℤ), by simp [reduce]⟩)
    (Subgroup.mem_center_iff.2 fun _ => mul_comm _ _)
    (fun hf => (show n ≠ 0 by omega) (by
      obtain ⟨m, hm, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 hf
      have := congrArg Multiplicative.toAdd hpow
      simp [hm.ne'] at this
      exact this)) hker
  refine ⟨e, he, fun h0 => ?_⟩
  obtain ⟨σ, hσ⟩ := he.eq_zero_iff_exists_section.1 h0
  have hσ1 : σ (Multiplicative.ofAdd 1) = 1 := by
    have hpow := σ.isOfFinOrder (isOfFinOrder_of_finite (Multiplicative.ofAdd (1 : ZMod n)))
    by_contra hne
    exact not_isOfFinOrder_of_isMulTorsionFree hne hpow
  have h1 := DFunLike.congr_fun hσ (Multiplicative.ofAdd 1)
  rw [MonoidHom.comp_apply, hσ1, map_one, MonoidHom.id_apply] at h1
  exact one_ne_zero (congrArg Multiplicative.toAdd h1).symm

end StableMappingClass.ExtensionClassSanity
