/-
Tests for the Ising fusion rules.
-/
import Canon.TensorCat.Ising
import Canon.TensorCat.FPdim
import Canon.TensorCat.Simples
import Canon.TensorCat.Invertible
import Canon.TensorCat.ToricCode
import Canon.Lemmas.CategoryTheory.ShortExactAdditive
import Canon.Lemmas.Semisimple.Fusion
import Canon.Lemmas.Simple.Bicone
import Canon.Lemmas.TensorCat.FPdimValues
import Canon.Lemmas.TensorCat.Homogeneous
import Canon.Lemmas.TensorCat.IsingDimension
import Canon.Lemmas.TensorCat.RestrictScalars
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.SimpleDual
import Canon.Lemmas.TensorCat.Vec
import Canon.Lemmas.TensorCat.VecG.Simples
import Canon.Lemmas.TambaraYamagami.Bicharacter
import Canon.Lemmas.TambaraYamagami.IsingRules
import Canon.Lemmas.TambaraYamagami.Model
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Tests for the Ising fusion rules

* A category with the Ising fusion rules has exactly three classes of simple objects, it is not
  pointed, and its third simple object has no inverse for the tensor product.
* In a fusion category with the Ising fusion rules the simple objects have Frobenius–Perron
  dimensions `1`, `1` and `√2`, so that the category has Frobenius–Perron dimension `4` and is
  not pointed: it is an Ising category, `CategoryTheory.IsIsingFusion`.  Conversely a fusion
  category over an algebraically closed field of Frobenius–Perron dimension `4` that is not
  pointed has the Ising fusion rules.
* The Tambara–Yamagami categories of a group with two elements have the Ising fusion rules;
  the category of vector spaces and the three-fermion category, a pointed category with four
  simple objects, do not.
* In a fusion category with the Ising fusion rules the third simple object is its own dual.
  The two signs of the scalar of a Tambara–Yamagami datum give two fusion categories with the
  Ising fusion rules that are not tensor equivalent.
* The rules do not make a fusion category: the Tambara–Yamagami category over the complex
  numbers has them and is not a fusion category over the real numbers.  A category with a
  fourth simple object does not have them: the same category with its objects placed in two
  degrees.
-/

namespace TensorCat

namespace IsingSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasZeroMorphisms C]

/-- The three simple objects of the Ising fusion rules are pairwise non-isomorphic: the object
whose square is `𝟙 ⊕ δ` is isomorphic neither to the unit nor to `δ`. -/
theorem third_simple_distinct {δ X : C} [Simple (𝟙_ C)] [Simple δ]
    (hδδ : Nonempty (δ ⊗ δ ≅ 𝟙_ C)) (b : BinaryBicone (𝟙_ C) δ)
    (hXX : Nonempty (X ⊗ X ≅ b.pt)) : IsEmpty (X ≅ 𝟙_ C) ∧ IsEmpty (X ≅ δ) := by
  obtain ⟨e⟩ := hXX
  obtain ⟨d⟩ := hδδ
  constructor
  · refine ⟨fun i => not_simple_binaryBicone_pt b ?_⟩
    exact Simple.of_iso (e.symm ≪≫ (i ⊗ᵢ i) ≪≫ λ_ (𝟙_ C))
  · refine ⟨fun i => not_simple_binaryBicone_pt b ?_⟩
    exact Simple.of_iso (e.symm ≪≫ (i ⊗ᵢ i) ≪≫ d)

/-- The classes of the three simple objects `𝟙`, `δ`, `X` of a category with the Ising fusion
rules are all the classes of simple objects, without repetition. -/
theorem exists_bijective_simpleClass (h : IsIsing C) :
    ∃ (δ X : C) (_ : Simple (𝟙_ C)) (_ : Simple δ) (_ : Simple X),
      IsEmpty (δ ≅ 𝟙_ C) ∧ IsEmpty (X ≅ 𝟙_ C) ∧ IsEmpty (X ≅ δ) ∧
      Nonempty (δ ⊗ δ ≅ 𝟙_ C) ∧
      (∃ b : BinaryBicone (𝟙_ C) δ, Nonempty b.IsBilimit ∧ Nonempty (X ⊗ X ≅ b.pt)) ∧
      Function.Bijective
        (![SimpleClass.mk (𝟙_ C), SimpleClass.mk δ, SimpleClass.mk X] :
          Fin 3 → SimpleClass C) := by
  obtain ⟨h1, δ, X, hδ, hX, hδ1, hall, hδδ, -, -, b, hb, hXX⟩ := h
  obtain ⟨hX1, hXδ⟩ := third_simple_distinct hδδ b hXX
  refine ⟨δ, X, h1, hδ, hX, hδ1, hX1, hXδ, hδδ, ⟨b, hb, hXX⟩, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (exfalso
         simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
           Matrix.cons_val_one, Matrix.cons_val] at hij
         rw [SimpleClass.mk_eq_mk_iff] at hij
         obtain ⟨i⟩ := hij
         first
           | exact hδ1.false i
           | exact hδ1.false i.symm
           | exact hX1.false i
           | exact hX1.false i.symm
           | exact hXδ.false i
           | exact hXδ.false i.symm)
  · intro a
    obtain ⟨⟨Y, hY⟩, rfl⟩ := Quotient.exists_rep a
    rcases hall Y hY with h | h | h
    · exact ⟨0, Quotient.sound ⟨h.some.symm⟩⟩
    · exact ⟨1, Quotient.sound ⟨h.some.symm⟩⟩
    · exact ⟨2, Quotient.sound ⟨h.some.symm⟩⟩

/-- A category with the Ising fusion rules has rank three. -/
theorem rank_eq_three (h : IsIsing C) : rank C = 3 := by
  obtain ⟨δ, X, _, _, _, -, -, -, -, -, hbij⟩ := exists_bijective_simpleClass h
  have := Nat.card_eq_of_bijective _ hbij
  rw [rank, ← this, Nat.card_eq_fintype_card, Fintype.card_fin]

end General

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- In a category with the Ising fusion rules some simple object has no right inverse for the
tensor product. -/
theorem exists_simple_without_inverse (h : IsIsing C) :
    ∃ X : C, Simple X ∧ ∀ Y : C, IsEmpty (X ⊗ Y ≅ 𝟙_ C) := by
  obtain ⟨h1, δ, X, -, hX, -, -, -, -, ⟨d⟩, b, -, ⟨e⟩⟩ := h
  exact ⟨X, hX, fun Y => isEmpty_tensor_iso_unit_of_square b e d Y⟩

/-- A category with the Ising fusion rules is not pointed. -/
theorem not_isPointed (h : IsIsing C) : ¬ IsPointed C := by
  obtain ⟨X, hX, hno⟩ := exists_simple_without_inverse h
  intro hp
  obtain ⟨Y, hpair, -, hη⟩ := hp X hX
  exact (hno Y).false (asIso (η_ X Y)).symm

end Preadditive

section Fusion

open FrobeniusPerron

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

include k in
/-- The Frobenius–Perron dimensions in a fusion category with the Ising fusion rules: the
invertible simple object `δ` has dimension `1`, the third simple object `X` has dimension
`√2`, and the category has dimension `1 + 1 + 2 = 4`. -/
theorem exists_FPdim_values [IsAlgClosed k] (h : IsIsing C) :
    ∃ δ X : C, Simple δ ∧ Simple X ∧ IsEmpty (δ ≅ 𝟙_ C) ∧ IsEmpty (X ≅ 𝟙_ C) ∧
      IsEmpty (X ≅ δ) ∧ FPdim δ = 1 ∧ FPdim X = Real.sqrt 2 ∧ FPdimCat k C = 4 := by
  obtain ⟨δ, X, h1, hδ, hX, hδ1, hX1, hXδ, ⟨d⟩, ⟨b, ⟨hb⟩, ⟨e⟩⟩, hbij⟩ :=
    exists_bijective_simpleClass h
  have hdδ : FPdim δ = 1 := by
    have hsq : FPdim δ * FPdim δ = 1 := by
      rw [← FPdim_tensor k, FPdim_eq_of_iso d, FPdim_unit k]
    nlinarith [FPdim_nonneg δ]
  have hpt : FPdim b.pt = 2 := by
    obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
    subst ha
    have hse := FPdim_shortExact k (ShortComplex.shortExact_of_binaryBicone b hb)
    change FPdim b.pt = FPdim (𝟙_ C) + FPdim δ at hse
    rw [hse, FPdim_unit k, hdδ]
    norm_num
  have hdX : FPdim X = Real.sqrt 2 := by
    have hsq : FPdim X * FPdim X = 2 := by
      rw [← FPdim_tensor k, FPdim_eq_of_iso e, hpt]
    rw [← hsq, Real.sqrt_mul_self (FPdim_nonneg X)]
  refine ⟨δ, X, hδ, hX, hδ1, hX1, hXδ, hdδ, hdX, ?_⟩
  have hout : ∀ (Y : C) [Simple Y], FPdim (SimpleClass.mk Y).out = FPdim Y := fun Y _ => by
    obtain ⟨i⟩ := SimpleClass.nonempty_out_mk_iso Y
    exact FPdim_eq_of_iso i
  rw [FPdimCat, ← finsum_comp_equiv (Equiv.ofBijective _ hbij), finsum_eq_sum_of_fintype,
    Fin.sum_univ_three]
  simp only [Equiv.ofBijective_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rw [hout, hout, hout, FPdim_unit k, hdδ, hdX, Real.sq_sqrt (by norm_num)]
  norm_num

include k in
/-- A fusion category with the Ising fusion rules has Frobenius–Perron dimension `4` and is
not pointed: it is an Ising category in the sense of the definition by the Frobenius–Perron
dimension. -/
theorem FPdimCat_eq_four_and_not_isPointed [IsAlgClosed k] (h : IsIsing C) :
    FPdimCat k C = 4 ∧ ¬ IsPointed C := by
  obtain ⟨δ, X, -, -, -, -, -, -, -, h4⟩ := exists_FPdim_values k h
  refine ⟨h4, fun hp => ?_⟩
  have h3 := (isPointed_iff_FPdimCat_eq_rank k).1 hp
  rw [h4, rank_eq_three h] at h3
  norm_num at h3

include k in
/-- **The fusion rules and the definition by the dimension agree.** A fusion category over an
algebraically closed field has the Ising fusion rules exactly when it has Frobenius–Perron
dimension `4` and is not pointed (Drinfeld, Gelaki, Nikshych and Ostrik, Definition B.1 and
Proposition B.3). -/
theorem isIsing_iff_FPdimCat_eq_four_and_not_isPointed [IsAlgClosed k] :
    IsIsing C ↔ FPdimCat k C = 4 ∧ ¬ IsPointed C :=
  ⟨FPdimCat_eq_four_and_not_isPointed k, fun h =>
    exists_ising_rules_of_FPdimCat_eq_four k h.1 h.2⟩

end Fusion

section Pointed

open groupCohomology

/-- The three-fermion category, a pointed modular extension of the category of super vector
spaces, does not have the Ising fusion rules: it has four simple objects. -/
theorem not_isIsing_threeFermion : ¬ IsIsing ThreeFermion.1 := by
  intro h
  have h3 := rank_eq_three h
  have h4 := VecG.rank_eq ℂ (mulAbelianCocycles₃.toCocycle ThreeFermion.cocycle)
  rw [Nat.card_eq_fintype_card] at h4
  have h4' : rank ThreeFermion.1 = 4 := h4.trans (by decide)
  rw [h4'] at h3
  norm_num at h3

end Pointed

section Vec

variable (k : Type u) [Field k]

/-- The category of finite-dimensional vector spaces does not have the Ising fusion rules:
all its simple objects are isomorphic to the unit object. -/
theorem not_isIsing_fgModuleCat : ¬ IsIsing (FGModuleCat.{u} k) := by
  rintro ⟨-, δ, X, hδ, -, hδ1, -⟩
  obtain ⟨i⟩ := fgModuleCat_simple_iso δ
  exact hδ1.false i

end Vec

section TambaraYamagami

open FSymbol TambaraYamagami

universe x

variable {k : Type w} [Field k] {A : Type x} [CommGroup A] [Fintype A] [DecidableEq A]

/-- A linear monoidal category generated by simple objects `a`, for `a` in a group with two
elements, and `m`, with the unit object for `1` and the Tambara–Yamagami rules
`a ⊗ b ≅ ab`, `a ⊗ m ≅ m ≅ m ⊗ a`, `m ⊗ m ≅ ⨁ a`, has the Ising fusion rules. -/
theorem isIsing_of_realization {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] (R : Realization k C (fusion (A := A))) (ε : 𝟙_ C ≅ R.X (some 1))
    (hg : R.Generates) (hA : Fintype.card A = 2) : IsIsing C :=
  TambaraYamagami.isIsing_of_realization R ε hg hA

/-- The Tambara–Yamagami category of a group with two elements has the Ising fusion rules:
its simple objects are `1`, the other element `δ` of the group and `m`, and `m ⊗ m ≅ 1 ⊕ δ`. -/
theorem isIsing_TY (d : Datum k A) (hA : Fintype.card A = 2) : IsIsing (TY d).1 :=
  isIsing_of_realization (realization d) (Iso.refl _) (realization_generates d) hA

/-- Over the complex numbers the group with two elements has Tambara–Yamagami parameters, and
each of them gives a fusion category with the Ising fusion rules. -/
theorem isIsing_TY_complex :
    Nonempty (Datum ℂ (Multiplicative (ZMod 2))) ∧
      ∀ d : Datum ℂ (Multiplicative (ZMod 2)), IsFusion ℂ (TY d).1 ∧ IsIsing (TY d).1 := by
  refine ⟨?_, fun d => ⟨isFusion d, isIsing_TY d rfl⟩⟩
  obtain ⟨χ, hs, hi⟩ := exists_symm_injective_bicharacter (Multiplicative (ZMod 2)) ℂ
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_pow_nat_eq
    ((Fintype.card (Multiplicative (ZMod 2)) : ℂ)⁻¹) (n := 2) (by norm_num)
  have hc : (Fintype.card (Multiplicative (ZMod 2)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact ⟨⟨χ, hs, (injective_iff_forall_eq_one χ).mp hi, τ,
    by rw [hτ, inv_mul_cancel₀ hc]⟩⟩

end TambaraYamagami

section Further

open FrobeniusPerron FSymbol TambaraYamagami

/-- **The third simple object is self-dual** (Drinfeld, Gelaki, Nikshych and Ostrik, after
Proposition B.3). A fusion category with the Ising fusion rules has a simple object `X`
without inverse for the tensor product such that every right dual of `X` is isomorphic to
`X`. -/
theorem exists_selfDual (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C] (h : IsIsing C) :
    ∃ X : C, Simple X ∧ (∀ Y : C, IsEmpty (X ⊗ Y ≅ 𝟙_ C)) ∧
      ∀ Y : C, Nonempty (ExactPairing X Y) → Nonempty (Y ≅ X) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  let _ := IsLocallyFinite.toAbelian k C
  obtain ⟨h1, δ, X, hδ, hX, hδ1, hall, ⟨d⟩, hδX, ⟨eXδ⟩, b, hb, ⟨e⟩⟩ := h
  obtain ⟨hX1, hXδ⟩ := third_simple_distinct ⟨d⟩ b ⟨e⟩
  refine ⟨X, hX, fun Y => isEmpty_tensor_iso_unit_of_square b e eXδ Y, fun Y ⟨p⟩ => ?_⟩
  have := p
  have hY : Simple Y := IsMultitensor.simple_of_exactPairing k X Y
  have hη : η_ X Y ≠ 0 := CategoryTheory.Semisimple.coevaluation_ne_zero X Y (id_nonzero X)
  have key : ∀ j : X ⊗ Y ≅ X, False := fun j => by
    have hne : η_ X Y ≫ j.hom ≠ 0 := fun h0 => hη (by
      have h2 := congrArg (· ≫ j.inv) h0
      simpa using h2)
    have : IsIso (η_ X Y ≫ j.hom) := isIso_of_hom_simple hne
    exact hX1.false (asIso (η_ X Y ≫ j.hom)).symm
  rcases hall Y hY with ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩ | hYX
  · exact (key (whiskerLeftIso X i ≪≫ ρ_ X)).elim
  · exact (key (whiskerLeftIso X i ≪≫ eXδ)).elim
  · exact hYX

/-- **Two fusion categories with the Ising fusion rules** (Drinfeld, Gelaki, Nikshych and
Ostrik, Proposition B.5 and Remark B.6). Changing the sign of the scalar `τ` of a
Tambara–Yamagami datum of the group with two elements gives another datum; both
Tambara–Yamagami categories are fusion categories with the Ising fusion rules, and they are not
tensor equivalent. -/
theorem exists_isIsing_not_isTensorEquivalent :
    ∃ d d' : Datum ℂ (Multiplicative (ZMod 2)), d'.χ = d.χ ∧ d'.τ = -d.τ ∧
      (IsFusion ℂ (TY d).1 ∧ IsIsing (TY d).1) ∧ (IsFusion ℂ (TY d').1 ∧ IsIsing (TY d').1) ∧
      ¬ IsTensorEquivalent ℂ (TY d).1 (TY d').1 := by
  obtain ⟨⟨d⟩, h⟩ := isIsing_TY_complex
  let d' : Datum ℂ (Multiplicative (ZMod 2)) :=
    { d with τ := -d.τ, tau_sq := by rw [neg_sq]; exact d.tau_sq }
  refine ⟨d, d', rfl, rfl, h d, h d', fun he => ?_⟩
  obtain ⟨hτ, -⟩ := (TambaraYamagami.isTensorEquivalent_iff d d').1 he
  have h0 : d.τ = 0 := by
    have h2 : -d.τ = d.τ := hτ
    linear_combination (-1 / 2 : ℂ) * h2
  have := d.tau_sq
  rw [h0] at this
  simp at this

/-- **The Ising fusion rules alone do not make a fusion category.** The Tambara–Yamagami
category of the group with two elements over the complex numbers, with scalars restricted to
the real numbers, is a real-linear monoidal category with the Ising fusion rules that is not
a fusion category over the real numbers: the endomorphisms of its unit object are the complex
numbers. -/
theorem exists_isIsing_not_isFusion_real :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : Linear ℝ C)
      (_ : MonoidalCategory C), IsIsing C ∧ ¬ IsFusion ℝ C := by
  obtain ⟨⟨d⟩, h⟩ := isIsing_TY_complex
  have := (h d).1
  exact ⟨(TY d).1, inferInstance, inferInstance, Linear.restrictScalars ℝ ℂ (TY d).1,
    inferInstance, (h d).2, fun hI => not_isFusion_real_of_complex (TY d).1 hI⟩

/-- **Non-example: a fourth simple object.** Place each object of a Tambara–Yamagami category
of the group with two elements in one of two degrees, with the morphisms that vanish unless
the degrees agree and the tensor product that multiplies the degrees. The objects of degree
one have all the Ising fusion rules among themselves, but the unit object placed in the other
degree is a fourth simple object: the resulting category does not have the Ising fusion
rules. -/
theorem not_isIsing_homogeneous :
    Nonempty (Datum ℂ (Multiplicative (ZMod 2))) ∧
      ∀ d : Datum ℂ (Multiplicative (ZMod 2)),
        ¬ IsIsing (Homogeneous (TY d).1 (Multiplicative (ZMod 2))) := by
  refine ⟨isIsing_TY_complex.1, fun d => ?_⟩
  intro h
  have h3 := rank_eq_three h
  obtain ⟨δ, X, h1, hδ, hX, hδ1, hX1, hXδ, -, -, -⟩ :=
    exists_bijective_simpleClass (isIsing_TY d rfl)
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hg : (1 : Multiplicative (ZMod 2)) ≠ g := by decide
  let P : Fin 4 → Homogeneous (TY d).1 (Multiplicative (ZMod 2)) :=
    ![⟨𝟙_ _, 1⟩, ⟨δ, 1⟩, ⟨X, 1⟩, ⟨𝟙_ _, g⟩]
  have hP : ∀ i, Simple (P i) := by
    intro i
    fin_cases i
    · exact Homogeneous.simple_mk _ _
    · exact Homogeneous.simple_mk _ _
    · exact Homogeneous.simple_mk _ _
    · exact Homogeneous.simple_mk _ _
  have hnz : ∀ i, 𝟙 (P i).obj ≠ 0 := by
    intro i
    fin_cases i
    · exact id_nonzero (𝟙_ (TY d).1)
    · exact id_nonzero δ
    · exact id_nonzero X
    · exact id_nonzero (𝟙_ (TY d).1)
  have hne : ∀ i j, Nonempty (P i ≅ P j) → i = j := by
    intro i j ⟨e⟩
    have hdeg := Homogeneous.deg_eq_of_iso e (hnz i)
    have hobj := Homogeneous.objIso e
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd hdeg hg
      | exact absurd hdeg.symm hg
      | exact (hδ1.false hobj).elim
      | exact (hδ1.false hobj.symm).elim
      | exact (hX1.false hobj).elim
      | exact (hX1.false hobj.symm).elim
      | exact (hXδ.false hobj).elim
      | exact (hXδ.false hobj.symm).elim
  let f : Fin 4 → SimpleClass (Homogeneous (TY d).1 (Multiplicative (ZMod 2))) :=
    fun i => Quotient.mk _ ⟨P i, hP i⟩
  have hf : Function.Injective f := fun i j hij => hne i j (Quotient.exact hij)
  have hfin : Finite (SimpleClass (Homogeneous (TY d).1 (Multiplicative (ZMod 2)))) :=
    Nat.finite_of_card_ne_zero (by rw [← rank, h3]; norm_num)
  have h4 := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, ← rank, h3] at h4
  norm_num at h4

end Further

end IsingSanity

end TensorCat
