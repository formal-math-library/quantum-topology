/-
Tests for Ising categories by their dimension and for Ising modular categories.
-/
import Canon.TensorCat.IsingModular
import Canon.TensorCat.Ising.Sanity
import Canon.TensorCat.ToricCode
import Canon.Lemmas.QuantumSl2.IsingClasses
import Canon.Lemmas.QuantumSl2.IsingFusion
import Canon.Lemmas.TensorCat.IsingFPdim
import Canon.Lemmas.TensorCat.IsingModularity
import Canon.Lemmas.TensorCat.TwistCentralizeDual
import Canon.Lemmas.TensorCat.Vec
import Canon.Lemmas.TensorCat.VecG.Pointed
import Canon.Lemmas.TensorCat.VecG.ToricModularData
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Tests for Ising categories and Ising modular categories

* `CategoryTheory.IsIsingFusion`, the definition by the dimension, holds exactly for the fusion
  categories with the Ising fusion rules `δ ⊗ δ ≅ 𝟙`, `δ ⊗ X ≅ X ≅ X ⊗ δ`, `X ⊗ X ≅ 𝟙 ⊕ δ`
  (`isIsingFusion_iff_fusion_rules`).  Such a category has three classes of simple objects, of
  Frobenius–Perron dimensions `1`, `1` and `√2`, and the third one is its own dual.
* The Tambara–Yamagami categories of the group with two elements over the complex numbers are
  Ising categories; the two signs of the scalar of the datum give two Ising categories that
  are not tensor equivalent.
* `CategoryTheory.IsIsingModular` is a modular category with the Ising fusion rules
  (`isIsingModular_iff_isModular_and_fusion_rules`); its S-matrix is an invertible matrix of
  size three.  A pre-modular category that is an Ising category is always of this kind.
* The quotient category of quantum `sl₂` at `q = s ^ 2`, `s` a primitive sixteenth root of
  unity, is an Ising category and, with its twist, an Ising modular category, with twists `1`,
  `s ^ 3`, `-1`; over the complex numbers `s = exp(2πi/16)` gives one.  With the identity in
  place of its twist it is not an Ising modular category.
* Vector spaces and the pointed categories of graded vector spaces are not Ising categories;
  the toric code is modular of Frobenius–Perron dimension `4` and not an Ising modular category;
  the quotient category of quantum `sl₂` at `s = exp(2πi/24)` is modular and not pointed, of
  dimension `12`, and not an Ising modular category.
-/

namespace CategoryTheory

namespace IsingModularSanity

open MonoidalCategory TensorCat Limits

universe w v u

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C]

/-- A linear monoidal category over an algebraically closed field is an Ising category exactly
when it is a fusion category with the Ising fusion rules, `TensorCat.IsIsing`. -/
theorem isIsingFusion_iff_isIsing : IsIsingFusion k C ↔ IsFusion k C ∧ IsIsing C := by
  constructor
  · rintro ⟨hF, h4, hnp⟩
    exact ⟨hF, exists_ising_rules_of_FPdimCat_eq_four k h4 hnp⟩
  · rintro ⟨hF, hI⟩
    exact ⟨hF, hI.FPdimCat_eq_four k, hI.not_isPointed_of_isFusion k⟩

/-- **The definition by the dimension and the fusion rules** (Drinfeld, Gelaki, Nikshych and
Ostrik, Proposition B.3). A fusion category over an algebraically closed field has
Frobenius–Perron dimension `4` and is not pointed exactly when it has the Ising fusion rules:
simple objects `δ`, not isomorphic to the unit object, and `X` such that every simple object is
isomorphic to `𝟙`, `δ` or `X`, with `δ ⊗ δ ≅ 𝟙`, `δ ⊗ X ≅ X ≅ X ⊗ δ` and `X ⊗ X ≅ 𝟙 ⊕ δ`. -/
theorem isIsingFusion_iff_fusion_rules :
    IsIsingFusion k C ↔ IsFusion k C ∧ ∃ δ X : C, Simple δ ∧ Simple X ∧ IsEmpty (δ ≅ 𝟙_ C) ∧
      (∀ Y : C, Simple Y → Nonempty (Y ≅ 𝟙_ C) ∨ Nonempty (Y ≅ δ) ∨ Nonempty (Y ≅ X)) ∧
      Nonempty (δ ⊗ δ ≅ 𝟙_ C) ∧ Nonempty (δ ⊗ X ≅ X) ∧ Nonempty (X ⊗ δ ≅ X) ∧
      ∃ b : BinaryBicone (𝟙_ C) δ, Nonempty b.IsBilimit ∧ Nonempty (X ⊗ X ≅ b.pt) := by
  rw [isIsingFusion_iff_isIsing]
  exact and_congr_right fun hF => ⟨fun h => h.2, fun h => ⟨IsFusion.simple_unit k C, h⟩⟩

variable {k C}

/-- An Ising category has three classes of simple objects. -/
theorem rank_eq_three (h : IsIsingFusion k C) : rank C = 3 := by
  obtain ⟨hF, hI⟩ := (isIsingFusion_iff_isIsing k C).1 h
  exact hI.rank_eq_three k

/-- **The dimensions of the simple objects of an Ising category.** The three classes of simple
objects of an Ising category are the class of the unit object and two further classes, and
their Frobenius–Perron dimensions are `1`, `1` and `√2`. -/
theorem exists_simpleClass_equiv (h : IsIsingFusion k C) :
    ∃ e : Fin 3 ≃ SimpleClass C, Nonempty ((e 0).out ≅ 𝟙_ C) ∧
      ∀ i, FPdim (e i).out = ![1, 1, Real.sqrt 2] i := by
  obtain ⟨hF, hI⟩ := (isIsingFusion_iff_isIsing k C).1 h
  obtain ⟨δ, X, h1, hδ, hX, e, hdδ, hdX, h0, h1', h2⟩ := hI.exists_simpleClass_equiv k
  have hout : ∀ (Y : C) [Simple Y], FPdim (SimpleClass.mk Y).out = FPdim Y := fun Y _ => by
    obtain ⟨j⟩ := SimpleClass.nonempty_out_mk_iso Y
    exact FrobeniusPerron.FPdim_eq_of_iso j
  refine ⟨e, ?_, fun i => ?_⟩
  · rw [h0]
    exact SimpleClass.nonempty_out_mk_iso (𝟙_ C)
  · fin_cases i
    · change FPdim (e 0).out = 1
      rw [h0, hout, FrobeniusPerron.FPdim_unit k]
    · change FPdim (e 1).out = 1
      rw [h1', hout, hdδ]
    · change FPdim (e 2).out = Real.sqrt 2
      rw [h2, hout, hdX]

/-- In an Ising category some simple object is not invertible, and its Frobenius–Perron
dimension is `√2`. -/
theorem exists_simple_not_isInvertible (h : IsIsingFusion k C) :
    ∃ X : C, Simple X ∧ ¬ IsInvertible X ∧ FPdim X = Real.sqrt 2 := by
  obtain ⟨e, -, he⟩ := exists_simpleClass_equiv h
  obtain ⟨hF, -⟩ := h
  refine ⟨(e 2).out, inferInstance, fun hinv => ?_, he 2⟩
  have h1 := (FrobeniusPerron.isInvertible_iff_FPdim_eq_one k _).1 hinv
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h3 : FPdim (e 2).out = Real.sqrt 2 := he 2
  rw [← h3, h1] at h2
  norm_num at h2

/-- **The third simple object is self-dual** (Drinfeld, Gelaki, Nikshych and Ostrik, after
Proposition B.3). An Ising category has a simple object `X` without inverse for the tensor
product such that every right dual of `X` is isomorphic to `X`. -/
theorem exists_selfDual (h : IsIsingFusion k C) :
    ∃ X : C, Simple X ∧ (∀ Y : C, IsEmpty (X ⊗ Y ≅ 𝟙_ C)) ∧
      ∀ Y : C, Nonempty (ExactPairing X Y) → Nonempty (Y ≅ X) := by
  obtain ⟨hF, hI⟩ := (isIsingFusion_iff_isIsing k C).1 h
  exact IsingSanity.exists_selfDual k hI

end Fusion

section TambaraYamagami

open FSymbol TambaraYamagami

/-- **Example.** Over the complex numbers the group with two elements has Tambara–Yamagami
parameters, and the Tambara–Yamagami category of each of them is an Ising category. -/
theorem isIsingFusion_TY_complex :
    Nonempty (Datum ℂ (Multiplicative (ZMod 2))) ∧
      ∀ d : Datum ℂ (Multiplicative (ZMod 2)), IsIsingFusion ℂ (TY d).1 :=
  ⟨IsingSanity.isIsing_TY_complex.1, fun d =>
    (isIsingFusion_iff_isIsing ℂ _).2 (IsingSanity.isIsing_TY_complex.2 d)⟩

/-- **Two Ising categories** (Drinfeld, Gelaki, Nikshych and Ostrik, Proposition B.5 and
Remark B.6). Changing the sign of the scalar `τ` of a Tambara–Yamagami datum of the group with
two elements gives another datum; both Tambara–Yamagami categories are Ising categories, and
they are not tensor equivalent. -/
theorem exists_isIsingFusion_not_isTensorEquivalent :
    ∃ d d' : Datum ℂ (Multiplicative (ZMod 2)), d'.χ = d.χ ∧ d'.τ = -d.τ ∧
      IsIsingFusion ℂ (TY d).1 ∧ IsIsingFusion ℂ (TY d').1 ∧
      ¬ IsTensorEquivalent ℂ (TY d).1 (TY d').1 := by
  obtain ⟨d, d', hχ, hτ, h, h', hne⟩ := IsingSanity.exists_isIsing_not_isTensorEquivalent
  exact ⟨d, d', hχ, hτ, (isIsingFusion_iff_isIsing ℂ _).2 h,
    (isIsingFusion_iff_isIsing ℂ _).2 h', hne⟩

end TambaraYamagami

section Modular

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- **Ising modular categories and the fusion rules.** A category with a twist is an Ising
modular category exactly when it is modular and has the Ising fusion rules: simple objects
`δ`, not isomorphic to the unit object, and `X` such that every simple object is isomorphic to
`𝟙`, `δ` or `X`, with `δ ⊗ δ ≅ 𝟙`, `δ ⊗ X ≅ X ≅ X ⊗ δ` and `X ⊗ X ≅ 𝟙 ⊕ δ`. -/
theorem isIsingModular_iff_isModular_and_fusion_rules (θ : 𝟭 C ≅ 𝟭 C) :
    IsIsingModular k θ ↔ IsModular k θ ∧ ∃ δ X : C, Simple δ ∧ Simple X ∧
      IsEmpty (δ ≅ 𝟙_ C) ∧
      (∀ Y : C, Simple Y → Nonempty (Y ≅ 𝟙_ C) ∨ Nonempty (Y ≅ δ) ∨ Nonempty (Y ≅ X)) ∧
      Nonempty (δ ⊗ δ ≅ 𝟙_ C) ∧ Nonempty (δ ⊗ X ≅ X) ∧ Nonempty (X ⊗ δ ≅ X) ∧
      ∃ b : BinaryBicone (𝟙_ C) δ, Nonempty b.IsBilimit ∧ Nonempty (X ⊗ X ≅ b.pt) :=
  and_congr_right fun hm =>
    ⟨fun h => ((isIsingFusion_iff_fusion_rules k C).1 h).2,
      fun h => (isIsingFusion_iff_fusion_rules k C).2 ⟨hm.1.1, h⟩⟩

/-- **A ribbon structure suffices** (Drinfeld, Gelaki, Nikshych and Ostrik, Corollary B.12). A
pre-modular category that is an Ising category is modular: the S-matrix need not be assumed
invertible. -/
theorem isIsingModular_iff_isPremodular (θ : 𝟭 C ≅ 𝟭 C) :
    IsIsingModular k θ ↔ IsPremodular k θ ∧ IsIsingFusion k C :=
  ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
    ⟨h.1.isModular_of_isIsing ((isIsingFusion_iff_isIsing k C).1 h.2).2, h.2⟩⟩

/-- **The S-matrix of an Ising modular category** is an invertible matrix of size three: in
any numbering of the three classes of simple objects its determinant is not zero. -/
theorem det_sMatrix_ne_zero {θ : 𝟭 C ≅ 𝟭 C} (h : IsIsingModular k θ)
    (e : Fin 3 ≃ SimpleClass C) : ((sMatrix k θ).submatrix e e).det ≠ 0 := by
  classical
  obtain ⟨⟨-, hfin, hnd⟩, -⟩ := h
  have := Fintype.ofFinite (SimpleClass C)
  rw [Matrix.det_submatrix_equiv_self]
  exact (Matrix.nondegenerate_iff_det_ne_zero).1 hnd

/-- An Ising modular category has three classes of simple objects. -/
theorem exists_equiv_of_isIsingModular {θ : 𝟭 C ≅ 𝟭 C} (h : IsIsingModular k θ) :
    Nonempty (Fin 3 ≃ SimpleClass C) := by
  obtain ⟨e, -⟩ := exists_simpleClass_equiv h.2
  exact ⟨e⟩

end Modular

section QuantumSl2

open QuantumSl2 QuantumSl2.FundamentalQuotient

variable {k : Type u} [Field k] [IsAlgClosed k] {s : kˣ}

section Four

variable (hs : IsPrimitiveRoot ((s : k) ^ 4) 4)

include hs

/-- **The Ising category of quantum `sl₂`.** When `q ^ 2 = s ^ 4` is a primitive fourth root of
unity, the quotient category of quantum `sl₂` is an Ising category. -/
theorem isIsingFusion_fundamentalQuotient : IsIsingFusion k (FundamentalQuotient s) :=
  have hF : IsFusion k (FundamentalQuotient s) := isFusion (by norm_num) hs
  ⟨hF, FPdimCat_of_four hs, not_isPointed_of_four hs⟩

/-- **The Ising modular category of quantum `sl₂`.** When `q ^ 2 = s ^ 4` is a primitive fourth
root of unity, the quotient category of quantum `sl₂` with its twist is an Ising modular
category. -/
theorem isIsingModular_twist : IsIsingModular k (twist s) :=
  ⟨isModular_twist_four hs, isIsingFusion_fundamentalQuotient hs⟩

/-- The twists of the three classes of simple objects of the Ising modular category of quantum
`sl₂` are `1`, `s ^ 3` and `-1`. -/
theorem exists_twistScalar_twist :
    ∃ e : Fin 3 ≃ SimpleClass (FundamentalQuotient s),
      ∀ i, twistScalar k (twist s) (e i).out = ![1, (s : k) ^ 3, -1] i := by
  obtain ⟨e, -, -, ht, -⟩ := exists_simpleClass_equiv_of_four hs
  exact ⟨e, ht⟩

/-- **The modular structure is part of the notion.** The Ising category of quantum `sl₂` with
the identity in place of its twist is not an Ising modular category: the identity is not a
twist, since the category is not symmetric. -/
theorem not_isIsingModular_refl :
    ¬ IsIsingModular k (Iso.refl (𝟭 (FundamentalQuotient s))) := by
  rintro ⟨⟨⟨hF, hrib⟩, -⟩, -⟩
  have hc : ∀ X Y : FundamentalQuotient s, Centralize X Y := fun X Y =>
    (hrib.1.app_tensor_eq_iff_centralize X Y).1 (by simp)
  obtain ⟨e, -, -, ht, -⟩ := exists_simpleClass_equiv_of_four hs
  have hX : Function.Bijective (algebraMap k (End (e 1).out)) :=
    IsLocallyFinite.bijective_algebraMap_end k _
  have h1 := (isModular_twist_four hs).1.2.twistScalar_sq_eq_one_of_centralize_rightDual k hX
    (hc _ _)
  have h2 : twistScalar k (twist s) (e 1).out = (s : k) ^ 3 := ht 1
  rw [h2] at h1
  exact hs.pow_ne_one_of_pos_of_lt three_ne_zero (by norm_num)
    (by rw [show ((s : k) ^ 4) ^ 3 = (((s : k) ^ 3) ^ 2) ^ 2 by ring, h1, one_pow])

end Four

/-- **An Ising modular category over the complex numbers**: the quotient category of quantum
`sl₂` for `s = exp(2πi/16)`, with its twist.  Its underlying fusion category is an Ising
category. -/
theorem isIsingModular_twist_exp_sixteenth :
    IsIsingFusion ℂ (FundamentalQuotient (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / 16))
      (Complex.exp_ne_zero _))) ∧
    IsIsingModular ℂ (twist (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / 16))
      (Complex.exp_ne_zero _))) :=
  ⟨isIsingFusion_fundamentalQuotient (isPrimitiveRoot_pow_four_of_eq_exp_sixteenth rfl),
    isIsingModular_twist (isPrimitiveRoot_pow_four_of_eq_exp_sixteenth rfl)⟩

/-- The same category over the complex numbers, with the identity in place of its twist, is
not an Ising modular category. -/
theorem not_isIsingModular_refl_exp_sixteenth :
    ¬ IsIsingModular ℂ (Iso.refl (𝟭 (FundamentalQuotient
      (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / 16)) (Complex.exp_ne_zero _))))) :=
  not_isIsingModular_refl (isPrimitiveRoot_pow_four_of_eq_exp_sixteenth rfl)

section Six

variable (hs : IsPrimitiveRoot ((s : k) ^ 4) 6)

include hs

/-- **The dimension is part of the notion.** When `q ^ 2 = s ^ 4` is a primitive sixth root of
unity, the quotient category of quantum `sl₂` with its twist is modular and not pointed, and
its Frobenius–Perron dimension is `12`: it is not an Ising modular category. -/
theorem isModular_twist_and_not_isIsingModular_of_six :
    IsModular k (twist s) ∧ ¬ IsPointed (FundamentalQuotient s) ∧
      ¬ IsIsingFusion k (FundamentalQuotient s) ∧ ¬ IsIsingModular k (twist s) := by
  have hn : ¬ IsIsingFusion k (FundamentalQuotient s) := by
    rintro ⟨hF, h4, -⟩
    rw [FPdimCat_of_six hs] at h4
    norm_num at h4
  exact ⟨isModular_twist_of_six hs, not_isPointed_of_six hs, hn, fun h => hn h.2⟩

end Six

/-- Over the complex numbers, the quotient category of quantum `sl₂` for `s = exp(2πi/24)` is
modular and not pointed, and neither an Ising category nor, with its twist, an Ising modular
category. -/
theorem isModular_twist_and_not_isIsingModular_exp_twenty_fourth :
    IsModular ℂ (twist (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / 24))
      (Complex.exp_ne_zero _))) ∧
    ¬ IsPointed (FundamentalQuotient (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / 24))
      (Complex.exp_ne_zero _))) ∧
    ¬ IsIsingFusion ℂ (FundamentalQuotient (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / 24))
      (Complex.exp_ne_zero _))) ∧
    ¬ IsIsingModular ℂ (twist (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / 24))
      (Complex.exp_ne_zero _))) :=
  isModular_twist_and_not_isIsingModular_of_six
    (isPrimitiveRoot_pow_four_of_eq_exp_twenty_fourth rfl)

end QuantumSl2

section Pointed

/-- The category of finite dimensional vector spaces is not an Ising category: its
Frobenius–Perron dimension is `1`. -/
theorem not_isIsingFusion_fgModuleCat (k : Type u) [Field k] [IsAlgClosed k] :
    ¬ IsIsingFusion k (FGModuleCat.{u} k) := by
  rintro ⟨hF, h4, -⟩
  have h1 : FPdimCat k (FGModuleCat.{u} k) = 1 := by
    convert FrobeniusPerron.FPdimCat_fgModuleCat k
  rw [h1] at h4
  norm_num at h4

/-- **Not being pointed is part of the notion.** The category of vector spaces graded by a
finite group, with the associativity constraint of a 3-cocycle, is pointed: it is not an Ising
category, whatever its Frobenius–Perron dimension, the order of the group. -/
theorem not_isIsingFusion_vecG (k : Type u) [Field k] [IsAlgClosed k] {G : Type v} [Group G]
    [Finite G] (ω : groupCohomology.mulCocycles₃ G kˣ) : ¬ IsIsingFusion k (VecG k ω) :=
  fun ⟨_, _, hnp⟩ => hnp (VecG.isPointed k ω)

open groupCohomology.mulAbelianCocycles₃ in
/-- The toric code is a modular category of Frobenius–Perron dimension `4`, and it is neither
an Ising category nor an Ising modular category: all its simple objects are invertible. -/
theorem toricCode_isModular_and_not_isIsingModular :
    IsModular ℂ (VecG.twist ToricCode.cocycle) ∧
      FPdimCat ℂ (VecG ℂ (toCocycle ToricCode.cocycle)) = 4 ∧
      ¬ IsIsingFusion ℂ (VecG ℂ (toCocycle ToricCode.cocycle)) ∧
      ¬ IsIsingModular ℂ (VecG.twist ToricCode.cocycle) := by
  refine ⟨VecG.isModular_toricCode, ?_, not_isIsingFusion_vecG ℂ _,
    fun h => not_isIsingFusion_vecG ℂ _ h.2⟩
  rw [VecG.FPdimCat_eq, Nat.card_eq_fintype_card, Fintype.card_multiplicative]
  simp

end Pointed

end IsingModularSanity

end CategoryTheory
