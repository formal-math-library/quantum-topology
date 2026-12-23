import Canon.TensorCat.SameModularData
import Canon.Lemmas.AbelianCocycle.Cyclic
import Canon.Lemmas.Checks.TensorCat.KinkModularData
import Canon.Lemmas.TensorCat.Equivalence.Modular
import Canon.Lemmas.TensorCat.IsModular
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.HomTrace
import Canon.Lemmas.TensorCat.Premodular
import Canon.Lemmas.TensorCat.TwistScalar
import Canon.Lemmas.TensorCat.VecG.CharacterDuality
import Canon.Lemmas.TensorCat.VecG.CharacterModular
import Canon.Lemmas.TensorCat.VecG.Modular
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.Lemmas.TensorCat.VecG.SuperModels
import Canon.Lemmas.TensorCat.VecG.SymmetricTwo
import Canon.TensorCat.RibbonEquivalence
import Mathlib.Analysis.Complex.Order
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Tests for categories with the same modular data

* The relation is an equivalence relation on pre-modular categories, holds between those with a
  braided equivalence that preserves the twists, and on modular categories says exactly that one
  bijection of the classes reindexes both matrices; related categories have equally many
  classes, and are modular together; a twist that is no ribbon structure is related to none.
* Every simple object of the categories has only scalar endomorphisms, and the relation compares
  the scalars by which the twists act.  On modular categories it is the same to compare the traces of
  the kinks.
* Between modular categories whose simple objects have positive dimensions, as in the source, the
  bijection carries the unit object to the unit object.
* For graded vector spaces of finite abelian groups the relation is a bijection of the groups
  that preserves `c g g` and `c g h * c h g`.  So for a fifth root of unity `ξ` the modular
  categories of `ℤ/5` with twists `ξ ^ (a²)` and `ξ ^ (4 a²)` have the same modular data, by a
  bijection other than the identity, and those with twists `ξ ^ (a²)` and `ξ ^ (2 a²)` do not.
* Non-examples: equal twists with different S-matrices, equal S-matrices with different
  twists, a one-point category beside the semion, two categories whose S-matrices are matched by
  one bijection and whose twists by another, but not both by the same, and two whose S-matrices are
  matched by a bijection that changes the sign of every twist.
-/

namespace TensorCat

namespace SameModularDataSanity

universe w v₁ u₁ v₂ u₂ v₃ u₃

open CategoryTheory MonoidalCategory groupCohomology groupCohomology.mulAbelianCocycles₃

section General

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]
  {E : Type u₃} [Category.{v₃} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] [RightRigidCategory E]

/-- A pre-modular category has the same modular data as itself. -/
theorem haveSameModularData_refl {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsPremodular k θ) :
    HaveSameModularData k θ θ :=
  ⟨hθ, hθ, Equiv.refl _, fun _ _ => rfl, fun _ => rfl⟩

/-- The relation is symmetric. -/
theorem haveSameModularData_symm {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}
    (h : HaveSameModularData k θ θ') : HaveSameModularData k θ' θ := by
  obtain ⟨hC, hD, f, hS, hT⟩ := h
  refine ⟨hD, hC, f.symm, fun a b => ?_, fun a => ?_⟩
  · rw [← hS, f.apply_symm_apply, f.apply_symm_apply]
  · rw [← hT, f.apply_symm_apply]

/-- The relation is transitive. -/
theorem haveSameModularData_trans {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} {θ'' : 𝟭 E ≅ 𝟭 E}
    (h : HaveSameModularData k θ θ') (h' : HaveSameModularData k θ' θ'') :
    HaveSameModularData k θ θ'' := by
  obtain ⟨hC, -, f, hS, hT⟩ := h
  obtain ⟨-, hE, g, hS', hT'⟩ := h'
  exact ⟨hC, hE, f.trans g, fun a b => (hS' _ _).trans (hS a b), fun a => (hT' _).trans (hT a)⟩

/-- On modular categories, the source's case, one bijection reindexes the S-matrix and the
diagonal matrix of the twists. -/
theorem haveSameModularData_iff_submatrix [DecidableEq (SimpleClass C)]
    [DecidableEq (SimpleClass D)] {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} (hC : IsModular k θ)
    (hD : IsModular k θ') :
    HaveSameModularData k θ θ' ↔ ∃ f : SimpleClass C ≃ SimpleClass D,
      (sMatrix k θ').submatrix f f = sMatrix k θ ∧
        (Matrix.diagonal fun a : SimpleClass D => twistScalar k θ' a.out).submatrix f f =
          Matrix.diagonal fun a : SimpleClass C => twistScalar k θ a.out := by
  refine ⟨fun ⟨_, _, f, hS, hT⟩ => ⟨f, Matrix.ext hS, ?_⟩, fun ⟨f, hS, hT⟩ =>
    ⟨hC.1, hD.1, f, fun a b => congrFun (congrFun hS a) b, fun a => ?_⟩⟩
  · rw [Matrix.submatrix_diagonal_equiv, Matrix.diagonal_eq_diagonal_iff]
    exact hT
  · rw [Matrix.submatrix_diagonal_equiv, Matrix.diagonal_eq_diagonal_iff] at hT
    exact hT a

/-- Categories with a braided equivalence that preserves the twists have the same modular
data. -/
theorem haveSameModularData_of_isRibbonEquivalent {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}
    (hC : IsPremodular k θ) (hD : IsPremodular k θ') (h : IsRibbonEquivalent k θ θ') :
    HaveSameModularData k θ θ' := by
  obtain ⟨-, -, F, hB, hF, hE, hθ⟩ := h
  have := hF.additive
  have := hF.linear
  exact ⟨hC, hD, SimpleClass.equivOfEquivalence F.asEquivalence, sMatrix_map k F hθ,
    twistScalar_out_map k F hθ⟩

/-- Categories with the same modular data have equally many classes of simple objects. -/
theorem natCard_eq_of_haveSameModularData {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}
    (h : HaveSameModularData k θ θ') :
    Nat.card (SimpleClass C) = Nat.card (SimpleClass D) := by
  obtain ⟨-, -, f, -⟩ := h
  exact Nat.card_congr f

/-- A pre-modular category with the modular data of a modular category is modular. -/
theorem isModular_of_haveSameModularData {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}
    (hC : IsModular k θ) (hD : IsPremodular k θ') (h : HaveSameModularData k θ θ') :
    IsModular k θ' := by
  classical
  obtain ⟨-, -, f, hS, -⟩ := h
  obtain ⟨hfin, hnd⟩ := hC.2
  have : Fintype (SimpleClass C) := Fintype.ofFinite _
  let : Fintype (SimpleClass D) := Fintype.ofEquiv _ f
  refine (isModular_iff_det_ne_zero k θ').2 ⟨hD, ?_⟩
  rw [← Matrix.det_submatrix_equiv_self f (sMatrix k θ'),
    show (sMatrix k θ').submatrix f f = sMatrix k θ from Matrix.ext hS]
  exact hC.det_sMatrix_ne_zero k

/-- The two categories are pre-modular in the strict sense: every simple object has only scalar
endomorphisms, and so each twist acts on it by a scalar.  One bijection of the classes preserves the
S-matrix and these scalars. -/
theorem haveSameModularData_iff_exists_smul_id {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} :
    HaveSameModularData k θ θ' ↔
      (IsPremodular k θ ∧ ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X))) ∧
      (IsPremodular k θ' ∧ ∀ Y : D, Simple Y → Function.Bijective (algebraMap k (End Y))) ∧
      ∃ f : SimpleClass C ≃ SimpleClass D,
        (∀ a b, sMatrix k θ' (f a) (f b) = sMatrix k θ a b) ∧
          ∀ a, ∃ t : k, t • 𝟙 a.out = θ.hom.app a.out ∧
            t • 𝟙 (f a).out = θ'.hom.app (f a).out := by
  constructor
  · rintro ⟨hC, hD, f, hS, hT⟩
    have := hC.1
    have := hD.1
    refine ⟨⟨hC, fun X _ => IsLocallyFinite.bijective_algebraMap_end k X⟩,
      ⟨hD, fun Y _ => IsLocallyFinite.bijective_algebraMap_end k Y⟩, f, hS, fun a =>
        ⟨twistScalar k θ a.out,
          twistScalar_smul_id k θ (IsLocallyFinite.bijective_algebraMap_end k a.out), ?_⟩⟩
    rw [← hT]
    exact twistScalar_smul_id k θ' (IsLocallyFinite.bijective_algebraMap_end k (f a).out)
  · rintro ⟨⟨hC, -⟩, ⟨hD, -⟩, f, hS, hT⟩
    refine ⟨hC, hD, f, hS, fun a => ?_⟩
    obtain ⟨t, h, h'⟩ := hT a
    rw [twistScalar, twistScalar, ← h, ← h']
    exact (endScalar_smul_id k (id_nonzero (f a).out) t).trans
      (endScalar_smul_id k (id_nonzero a.out) t).symm

/-- The trace of a kink on a simple object is the twist scalar times the dimension, and a twist is
told from it: for classes of the same non-zero dimension the traces of the kinks agree exactly when
the twists do. -/
theorem twistScalar_eq_iff_ribbonTrace_twist {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}
    (hC : IsPremodular k θ) (hD : IsPremodular k θ') (a : SimpleClass C) (b : SimpleClass D)
    (hd : ribbonScalarDim k θ' b.out = ribbonScalarDim k θ a.out)
    (ha : ribbonScalarDim k θ a.out ≠ 0) :
    endScalar k (ribbonTrace θ' (θ'.hom.app b.out)) = endScalar k (ribbonTrace θ (θ.hom.app a.out))
      ↔ twistScalar k θ' b.out = twistScalar k θ a.out := by
  have := hC.1
  have := hD.1
  rw [Checks.endScalar_ribbonTrace_kink k θ a, Checks.endScalar_ribbonTrace_kink k θ' b, hd]
  exact ⟨fun h => mul_right_cancel₀ ha h, fun h => by rw [h]⟩

/-- On modular categories both descriptions of the T-matrix in the source give the same relation:
one bijection of the classes preserves the S-matrix and the traces of the kinks. -/
theorem haveSameModularData_iff_ribbonTrace_twist [CharZero k] {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}
    (hC : IsModular k θ) (hD : IsModular k θ') :
    HaveSameModularData k θ θ' ↔ ∃ f : SimpleClass C ≃ SimpleClass D,
      (∀ a b, sMatrix k θ' (f a) (f b) = sMatrix k θ a b) ∧
        ∀ a, endScalar k (ribbonTrace θ' (θ'.hom.app (f a).out)) =
          endScalar k (ribbonTrace θ (θ.hom.app a.out)) :=
  Checks.haveSameModularData_iff_exists_kink k hC hD

open scoped ComplexOrder in
/-- In the source the dimensions of the simple objects are positive.  Then the bijection carries the
unit object to the unit object: in a modular category the row of the S-matrix of any other simple
object is orthogonal to the row of the dimensions, so its entries are not all positive. -/
theorem haveSameModularData_iff_of_pos {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C]
    {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
    [BraidedCategory D] [RightRigidCategory D] [IsFusion ℂ D]
    {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} (hC : IsModular ℂ θ) (hD : IsModular ℂ θ')
    (hd : ∀ a : SimpleClass C, 0 < ribbonScalarDim ℂ θ a.out)
    (hd' : ∀ b : SimpleClass D, 0 < ribbonScalarDim ℂ θ' b.out) :
    HaveSameModularData ℂ θ θ' ↔ ∃ f : SimpleClass C ≃ SimpleClass D,
      f (SimpleClass.unit ℂ C) = SimpleClass.unit ℂ D ∧
        (∀ a b, sMatrix ℂ θ' (f a) (f b) = sMatrix ℂ θ a b) ∧
          ∀ a, twistScalar ℂ θ' (f a).out = twistScalar ℂ θ a.out := by
  classical
  refine ⟨fun ⟨_, _, f, hS, hT⟩ => ⟨f, ?_, hS, hT⟩, fun ⟨f, _, hS, hT⟩ => ⟨hC.1, hD.1, f, hS, hT⟩⟩
  have := SimpleClass.finite_of_isFiniteAbelian ℂ D
  let _ := Fintype.ofFinite (SimpleClass D)
  by_contra h
  have h0 := hD.1.2.sum_ribbonScalarDim_mul_sMatrix ℂ (hD.isUnit_det_sMatrix ℂ)
    (f (SimpleClass.unit ℂ C))
  rw [if_neg h] at h0
  refine (Finset.sum_pos (fun b _ => mul_pos (hd' b) ?_)
    ⟨f (SimpleClass.unit ℂ C), Finset.mem_univ _⟩).ne' h0
  rw [← f.apply_symm_apply b, hS, sMatrix_unit_right]
  exact hd _

end General

section Pointed

universe v v'

variable {k : Type w} [Field k] [IsAlgClosed k] {G : Type v} [CommGroup G] {H : Type v'}
  [CommGroup H]
  (ζ : mulAbelianCocycles₃ G kˣ) (η : mulAbelianCocycles₃ H kˣ)

/-- For graded vector spaces the modular data are the values `c g g` and `c g h * c h g`. -/
theorem haveSameModularData_twist_iff [Finite G] [Finite H] :
    HaveSameModularData k (VecG.twist ζ) (VecG.twist η) ↔
      ∃ e : G ≃ H, (∀ g h, η.1.2 (e g) (e h) * η.1.2 (e h) (e g) = ζ.1.2 g h * ζ.1.2 h g) ∧
        ∀ g, η.1.2 (e g) (e g) = ζ.1.2 g g := by
  constructor
  · rintro ⟨-, -, f, hS, hT⟩
    let eG := VecG.simpleClassEquiv k (toCocycle ζ)
    let eH := VecG.simpleClassEquiv k (toCocycle η)
    refine ⟨(eG.trans f).trans eH.symm, fun g h => Units.ext ?_, fun g => Units.ext ?_⟩
    · have h' := hS (eG g) (eG h)
      rw [← eH.apply_symm_apply (f (eG g)), ← eH.apply_symm_apply (f (eG h)),
        VecG.sMatrix_twist, VecG.sMatrix_twist] at h'
      rw [Units.val_mul, Units.val_mul]
      exact h'
    · have h' := hT (eG g)
      rw [← eH.apply_symm_apply (f (eG g)), VecG.twistScalar_twist_out,
        VecG.twistScalar_twist_out] at h'
      exact h'
  · rintro ⟨e, hS, hT⟩
    let eG := VecG.simpleClassEquiv k (toCocycle ζ)
    let eH := VecG.simpleClassEquiv k (toCocycle η)
    refine ⟨VecG.isPremodular_twist ζ, VecG.isPremodular_twist η,
      (eG.symm.trans e).trans eH, fun a b => ?_, fun a => ?_⟩
    · obtain ⟨g, rfl⟩ := eG.surjective a
      obtain ⟨h, rfl⟩ := eG.surjective b
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply, eG, eH]
      rw [VecG.sMatrix_twist, VecG.sMatrix_twist, ← Units.val_mul, ← Units.val_mul, hS]
    · obtain ⟨g, rfl⟩ := eG.surjective a
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply, eG, eH]
      rw [VecG.twistScalar_twist_out, VecG.twistScalar_twist_out, hT]

end Pointed

section Five

variable {ξ : ℂˣ} (hξ : orderOf ξ = 5)

include hξ in
theorem pow_ten (m : ℕ) : (ξ ^ m) ^ (2 * 5) = 1 := by
  rw [← pow_mul, show m * (2 * 5) = orderOf ξ * (m * 2) by rw [hξ]; ring, pow_mul,
    pow_orderOf_eq_one, one_pow]

include hξ in
theorem pow_twentyFive (m : ℕ) : (ξ ^ m) ^ (5 * 5) = 1 := by
  rw [← pow_mul, show m * (5 * 5) = orderOf ξ * (m * 5) by rw [hξ]; ring, pow_mul,
    pow_orderOf_eq_one, one_pow]

/-- The abelian 3-cocycle on `ℤ/5` whose twists are `ξ ^ (m a²)`. -/
noncomputable def fiveCocycle (m : ℕ) : mulAbelianCocycles₃ (Multiplicative (ZMod 5)) ℂˣ :=
  cyclic (ξ ^ m) (pow_ten hξ m) (pow_twentyFive hξ m)

/-- The values of the braiding of `fiveCocycle`. -/
theorem fiveCocycle_apply (m : ℕ) (a b : Multiplicative (ZMod 5)) :
    (fiveCocycle hξ m).1.2 a b = ξ ^ (m * (a.toAdd.val * b.toAdd.val) % 5) := by
  change (ξ ^ m) ^ (a.toAdd.val * b.toAdd.val) = _
  rw [← pow_mul, ← pow_mod_orderOf, hξ]

/-- For `m` prime to `5` the category is modular. -/
theorem isModular_five {m : ℕ} (hm : m.Coprime 5) :
    IsModular ℂ (VecG.twist (fiveCocycle hξ m)) := by
  refine (VecG.isModular_twist_cyclic_iff _ (pow_ten hξ m) (pow_twentyFive hξ m)).2 ?_
  rw [← pow_mul, Nat.Coprime.orderOf_pow (by
    rw [hξ]; exact Nat.Coprime.symm (Nat.Coprime.mul_left hm (by decide))), hξ]

/-- The twists `ξ ^ (a²)` and `ξ ^ (4 a²)` give the same modular data: the classes are matched
by `a ↦ 2 a`. -/
theorem haveSameModularData_five_one_four :
    HaveSameModularData ℂ (VecG.twist (fiveCocycle hξ 1)) (VecG.twist (fiveCocycle hξ 4)) := by
  refine (haveSameModularData_twist_iff _ _).2
    ⟨⟨fun a => Multiplicative.ofAdd (2 * a.toAdd), fun a => Multiplicative.ofAdd (3 * a.toAdd),
      fun a => ?_, fun a => ?_⟩, fun g h => ?_, fun g => ?_⟩
  · revert a; decide
  · revert a; decide
  · simp only [Equiv.coe_fn_mk, fiveCocycle_apply, ← pow_add]
    rw [pow_eq_pow_iff_modEq, hξ]
    revert g h; decide
  · simp only [Equiv.coe_fn_mk, fiveCocycle_apply]
    congr 1
    revert g; decide

/-- The twists `ξ ^ (a²)` and `ξ ^ (2 a²)` do not give the same modular data. -/
theorem not_haveSameModularData_five_one_two :
    ¬ HaveSameModularData ℂ (VecG.twist (fiveCocycle hξ 1))
      (VecG.twist (fiveCocycle hξ 2)) := by
  rw [haveSameModularData_twist_iff]
  rintro ⟨e, -, hT⟩
  have h := hT (Multiplicative.ofAdd 1)
  generalize e (Multiplicative.ofAdd 1) = b at h
  rw [fiveCocycle_apply, fiveCocycle_apply, pow_eq_pow_iff_modEq, hξ] at h
  revert b; decide

omit hξ in
/-- There is a fifth root of unity of order five, so the examples are not vacuous. -/
theorem exists_orderOf_eq_five : ∃ ξ : ℂˣ, orderOf ξ = 5 :=
  ⟨((Complex.isPrimitiveRoot_exp 5 (by norm_num)).isUnit (by norm_num)).unit, by
    rw [← orderOf_units, IsUnit.unit_spec]
    exact (Complex.isPrimitiveRoot_exp 5 (by norm_num)).eq_orderOf.symm⟩

/-- The automorphism `ξ ^ (a²) ξ ^ a` of the identity is a twist and no ribbon structure, its
values on dual lines differing, so it has no modular data: it does not share them even with
itself. -/
theorem not_haveSameModularData_nonribbon (χ : Multiplicative (ZMod 5) →* ℂˣ)
    (hχ : χ (Multiplicative.ofAdd 1) = ξ) :
    ¬ HaveSameModularData ℂ
      (VecG.twist (fiveCocycle hξ 1) ≪≫ VecG.charAut (toCocycle (fiveCocycle hξ 1)) χ)
      (VecG.twist (fiveCocycle hξ 1) ≪≫ VecG.charAut (toCocycle (fiveCocycle hξ 1)) χ) := by
  rintro ⟨hθ, -⟩
  have h := (VecG.isRibbon_twist_trans_charAut_iff _ χ).1 hθ.2 (Multiplicative.ofAdd 1)
  rw [hχ, ← orderOf_dvd_iff_pow_eq_one, hξ] at h
  exact absurd h (by decide)

end Five

section NonExamples

/-- The category with one class of simple objects does not have the modular data of the
semion. -/
theorem not_haveSameModularData_point_semion :
    ¬ HaveSameModularData ℂ (VecG.twist VecG.pointCocycle) (VecG.twist VecG.semion) := by
  rw [haveSameModularData_twist_iff]
  rintro ⟨e, -⟩
  exact absurd (Fintype.card_congr e) (by decide)

/-- Super vector spaces with twist `-1` on the fermion and graded vector spaces with the trivial
braiding have the same S-matrix and different twists. -/
theorem not_haveSameModularData_fermion_symmetric :
    ¬ HaveSameModularData ℂ (VecG.twist VecG.fermion) (VecG.twist VecG.symmetricCocycle) := by
  rw [haveSameModularData_twist_iff]
  rintro ⟨e, -, hT⟩
  have h := hT VecG.genTwo
  rw [VecG.fermion_braid, if_pos ⟨rfl, rfl⟩, VecG.symmetricCocycle_apply] at h
  have h' : (1 : ℂ) = -1 := by simpa using congrArg Units.val h
  norm_num at h'

/-- Super vector spaces with twist `1` on the fermion, of dimension `-1`, and graded vector
spaces with the trivial braiding have the same twists and different S-matrices. -/
theorem not_haveSameModularData_of_eq_twists :
    ¬ HaveSameModularData ℂ
      (VecG.twist VecG.fermion ≪≫ VecG.charAut (toCocycle VecG.fermion) VecG.fermionSignChar)
      (VecG.twist VecG.symmetricCocycle) := by
  rintro ⟨-, -, f, hS, -⟩
  let eG := VecG.simpleClassEquiv ℂ (toCocycle VecG.fermion)
  let eH := VecG.simpleClassEquiv ℂ (toCocycle VecG.symmetricCocycle)
  have h := hS (SimpleClass.unit ℂ _) (eG VecG.genTwo)
  rw [sMatrix_unit_left, ribbonScalarDim, VecG.endScalar_ribbonDim_twist_trans_charAut_out,
    ← eH.apply_symm_apply (f (SimpleClass.unit ℂ _)),
    ← eH.apply_symm_apply (f (eG VecG.genTwo)), VecG.sMatrix_twist, VecG.symmetricCocycle_apply,
    VecG.symmetricCocycle_apply] at h
  simp [VecG.fermionSignChar, VecG.fermion_braid] at h
  norm_num at h

/-- The character `(-1)^a` of the pairs `(a, b)` of elements of `ℤ/2`. -/
noncomputable def firstSign : Multiplicative (ZMod 2 × ZMod 2) →* ℂˣ where
  toFun g := VecG.zsign ℂ g.toAdd.1
  map_one' := VecG.zsign_zero ℂ
  map_mul' _ _ := VecG.zsign_add ℂ _ _

/-- Vector spaces graded by `ℤ/2 × ℤ/2`, with the trivial braiding on the one side and the braiding
`(-1)^(b b')` on the other, the line of degree `(a, b)` having the dimension `(-1)^a` on both.  The
S-matrices are `(-1)^(a + a')` on both, and each of the twists `(-1)^a` and `(-1)^(a + b)` takes the
values `1` and `-1` twice.  So one bijection preserves the S-matrices and another one the twists, but
none preserves both. -/
theorem not_haveSameModularData_of_two_bijections :
    ¬ HaveSameModularData ℂ
      (VecG.twist (VecG.signCocycle ℂ (fun _ _ : ZMod 2 × ZMod 2 => 0) (by simp) (by simp)) ≪≫
        VecG.charAut _ firstSign)
      (VecG.twist (VecG.signCocycle ℂ (fun x y : ZMod 2 × ZMod 2 => x.2 * y.2)
        (fun _ _ _ => add_mul _ _ _) (fun _ _ _ => mul_add _ _ _)) ≪≫
          VecG.charAut _ firstSign) := by
  rintro ⟨-, -, f, hS, hT⟩
  obtain ⟨a, ha⟩ := f.surjective (VecG.simpleClassEquiv ℂ _ (Multiplicative.ofAdd (0, 0)))
  obtain ⟨b, hb⟩ := f.surjective (VecG.simpleClassEquiv ℂ _ (Multiplicative.ofAdd (0, 1)))
  have h := hS a b
  have h₁ := hT a
  have h₂ := hT b
  obtain ⟨g, rfl⟩ := (VecG.simpleClassEquiv ℂ _).surjective a
  obtain ⟨g', rfl⟩ := (VecG.simpleClassEquiv ℂ _).surjective b
  rw [ha, VecG.twistScalar_twist_trans_charAut_out, VecG.twistScalar_twist_trans_charAut_out] at h₁
  rw [hb, VecG.twistScalar_twist_trans_charAut_out, VecG.twistScalar_twist_trans_charAut_out] at h₂
  rw [ha, hb, sMatrix, sMatrix, VecG.endScalar_sPairing_twist_trans_charAut_out,
    VecG.endScalar_sPairing_twist_trans_charAut_out] at h
  simp [VecG.signCocycle_braid, firstSign, VecG.zsign_zero, VecG.zsign_one] at h h₁ h₂
  rw [← h₁, ← h₂] at h
  norm_num at h

/-- The character `(-1)^(a + b)` of the pairs `(a, b)` of elements of `ℤ/2`. -/
noncomputable def sumSign : Multiplicative (ZMod 2 × ZMod 2) →* ℂˣ where
  toFun g := VecG.zsign ℂ (g.toAdd.1 + g.toAdd.2)
  map_one' := VecG.zsign_zero ℂ
  map_mul' g h := by
    rw [← VecG.zsign_add, toAdd_mul, Prod.fst_add, Prod.snd_add, add_add_add_comm]

/-- The twists themselves are compared, and not the twists up to a common factor.  On the toric
code take the dimension `1` for every line, and the dimension `(-1)^(a + b)` for the line of degree
`(a, b)`.  The translation by `(1, 1)` carries one S-matrix to the other and changes the sign of
every twist.  But the twist `1` belongs to three lines in the first case and to one in the
second. -/
theorem not_haveSameModularData_of_neg_twists :
    ¬ HaveSameModularData ℂ (VecG.twist (VecG.toricCocycle ℂ))
      (VecG.twist (VecG.toricCocycle ℂ) ≪≫ VecG.charAut _ sumSign) := by
  rintro ⟨-, -, f, -, hT⟩
  let e := VecG.simpleClassEquiv ℂ (toCocycle (VecG.toricCocycle ℂ))
  have key : ∀ g : Multiplicative (ZMod 2 × ZMod 2), (VecG.toricCocycle ℂ).1.2 g g = 1 →
      f (e g) = e 1 := fun g hg => by
    have h := hT (e g)
    obtain ⟨g', hg'⟩ := e.surjective (f (e g))
    rw [← hg', VecG.twistScalar_twist_out, VecG.twistScalar_twist_trans_charAut_out, hg,
      Units.val_one, ← Units.val_mul, Units.val_eq_one] at h
    change VecG.zsign ℂ _ * VecG.zsign ℂ _ = 1 at h
    rw [← VecG.zsign_add, VecG.zsign_eq_one_iff ℂ two_ne_zero] at h
    rw [← hg', (by decide : ∀ g : Multiplicative (ZMod 2 × ZMod 2),
      g.toAdd.1 * g.toAdd.2 + (g.toAdd.1 + g.toAdd.2) = 0 → g = 1) g' h]
  have h := e.injective (f.injective ((key 1 (VecG.zsign_zero ℂ)).trans
    (key (.ofAdd (1, 0)) (VecG.zsign_zero ℂ)).symm))
  revert h; decide

end NonExamples

end SameModularDataSanity

end TensorCat
