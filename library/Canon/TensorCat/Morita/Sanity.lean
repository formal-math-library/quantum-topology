/-
Tests for categorical Morita equivalence.
-/
import Canon.TensorCat.Morita
import Canon.Lemmas.FusionMat.Braiding
import Canon.Lemmas.TensorCat.CyclicTwoRep
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.FDRepFinite
import Canon.Lemmas.TensorCat.FiberDual
import Canon.Lemmas.TensorCat.ModuleEndRegular
import Canon.Lemmas.TensorCat.MonoidRep
import Canon.Lemmas.TensorCat.MoritaEquivalence
import Canon.Lemmas.TensorCat.MoritaPointed
import Canon.Lemmas.TensorCat.MoritaRestrict
import Canon.Lemmas.TensorCat.PointedEquivalence
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.SignRep
import Canon.Lemmas.TensorCat.SmallModuleCategory
import Canon.Lemmas.TensorCat.VecExtension
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecGDual
import Canon.TensorCat.Integral
import Canon.TensorCat.Invertible.Sanity
import Canon.TensorCat.Ising
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.PUnit

/-!
# Tests for categorical Morita equivalence

* Reflexivity: every finite tensor category, semisimple or not, is Morita equivalent to itself
  through its regular module category, whose dual category is the category with the opposite tensor
  product; in particular finite-dimensional vector spaces are Morita equivalent to themselves,
  and so are the representations of the group of order two over the field with two elements.
* Morita equivalent categories are tensor categories, the first of them finite. The representations
  of the group of sequences of signs, a tensor category with infinitely many simple objects, are
  Morita equivalent to no category, themselves included. Each of the two may be replaced by a
  tensor equivalent one, and tensor equivalent fusion categories are Morita equivalent.
* Symmetry, transitivity and the algebra form for fusion categories over an algebraically
  closed field, in any universes: the relation does not depend on the order of the two
  categories, it is transitive, and `D` is Morita equivalent to `C` exactly when `D` is tensor
  equivalent to the bimodules over a separable algebra of `C`, which may be taken special
  Frobenius and connected.
* The universes of the module category: an exact module category with objects and morphisms in
  any universes gives a Morita equivalence as soon as its isomorphism classes are indexed by a
  type of the universe of the objects of the acting category. This is so for every exact module
  category over a fusion category, and for every exact module category over a finite tensor
  category when the field is small with respect to the objects of the acting category, as it
  is when the morphisms of that category are not larger than its objects. So nothing is lost
  there by taking the module category in the universes of the acting category.
* The unit object: a category Morita equivalent to a category with non-zero unit object has a
  non-zero unit object, so the modules over the zero ring are not Morita equivalent to the
  finite-dimensional vector spaces.
* Morita equivalence with a pointed fusion category is restrictive: a braided fusion category
  over an algebraically closed field with this property has integral Frobenius–Perron
  dimensions, contains no object `X` with `X ⊗ X ≅ 𝟙 ⊕ X`, and does not have the Ising fusion
  rules. The Fibonacci categories are not Morita equivalent to any pointed fusion category; the
  complex one is Morita equivalent neither to the finite-dimensional vector spaces nor to the
  graded vector spaces of the group of order two.
* Representations and graded vector spaces: for a finite group `G` the representations of `G`
  and the `G`-graded vector spaces are Morita equivalent, in both directions and over any
  field. Over the field with two elements the representations of the group of order two are
  no fusion category; for the symmetric group on three letters the two categories are not
  tensor equivalent.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u v₁ u₁ v₂ u₂ v₃ u₃

section Reflexive

/-- Reflexivity. Every finite tensor category, semisimple or not, is categorically Morita equivalent
to itself: its regular module category is exact, the tensor product of a projective object
with any object being projective in a rigid category, and the dual category of the regular
module category is the category itself with the opposite tensor product. -/
theorem isMoritaEquivalent_self (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [IsTensor k C] [IsFiniteAbelian k C] :
    IsMoritaEquivalent k C C :=
  IsMoritaEquivalent.refl k C

/-- Finite-dimensional vector spaces are Morita equivalent to themselves. -/
theorem isMoritaEquivalent_fgModuleCat (k : Type u) [Field k] :
    IsMoritaEquivalent k (FGModuleCat.{u} k) (FGModuleCat.{u} k) := by
  have := fgModuleCat_isFusion (k := k)
  exact isMoritaEquivalent_self k _

/-- Finite-dimensional rational vector spaces are Morita equivalent to themselves. -/
theorem isMoritaEquivalent_fgModuleCat_rat :
    IsMoritaEquivalent ℚ (FGModuleCat ℚ) (FGModuleCat ℚ) :=
  isMoritaEquivalent_fgModuleCat ℚ

end Reflexive

section General

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

/-- The first of two Morita equivalent categories is a tensor category. -/
theorem IsMoritaEquivalent.isTensor_left (h : IsMoritaEquivalent k C D) : IsTensor k C :=
  h.1.1

/-- The first of two Morita equivalent categories is a finite abelian category, so it has
enough projective objects and the exactness of the module category is a real condition. -/
theorem IsMoritaEquivalent.isFiniteAbelian_left (h : IsMoritaEquivalent k C D) :
    IsFiniteAbelian k C :=
  h.1.2

/-- The second of two Morita equivalent categories is a tensor category. -/
theorem IsMoritaEquivalent.isTensor_right (h : IsMoritaEquivalent k C D) : IsTensor k D :=
  h.2.1

/-- Morita equivalence depends on the second category only up to tensor equivalence. -/
theorem IsMoritaEquivalent.of_isTensorEquivalent {D' : Type u₃} [Category.{v₃} D']
    [Preadditive D'] [Linear k D'] [MonoidalCategory D'] (h : IsMoritaEquivalent k C D)
    (h' : IsTensorEquivalent k D' D) : IsMoritaEquivalent k C D' := by
  obtain ⟨hC, hD, M, _, _, _, _, _, hDE⟩ := h
  exact ⟨hC, h'.isTensor_iff.2 hD, M, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, h'.trans hDE⟩

/-- Morita equivalence depends on the first category only up to tensor equivalence: a module
category over `C` is one over a tensor equivalent category `C'`, with the same dual
category. -/
theorem IsMoritaEquivalent.of_isTensorEquivalent_left {C' : Type u₁} [Category.{v₁} C']
    [Preadditive C'] [Linear k C'] [MonoidalCategory C'] (h : IsMoritaEquivalent k C D)
    (h' : IsTensorEquivalent k C' C) : IsMoritaEquivalent k C' D := by
  obtain ⟨hC, hD, M, _, _, _, _, _, hDE⟩ := h
  exact ⟨⟨h'.isTensor_iff.2 hC.1, h'.isFiniteAbelian_iff.2 hC.2⟩, hD, exists_isExactModuleCategory_of_isTensorEquivalent h' hDE⟩

/-- Tensor equivalent fusion categories are Morita equivalent. -/
theorem IsTensorEquivalent.isMoritaEquivalent [IsFusion k C] (h : IsTensorEquivalent k D C) :
    IsMoritaEquivalent k C D :=
  (isMoritaEquivalent_self k C).of_isTensorEquivalent h

/-- If `C` is Morita equivalent to `D` and the unit object of `D` is not zero, the unit object
of `C` is not zero: otherwise every module category over `C` consists of zero objects. -/
theorem IsMoritaEquivalent.unit_ne_zero (h : IsMoritaEquivalent k C D) (hD : 𝟙 (𝟙_ D) ≠ 0) :
    𝟙 (𝟙_ C) ≠ 0 := by
  obtain ⟨-, -, M, _, _, _, _, _, F, _, hF, _⟩ := h
  have := hF.faithful
  have := hF.additive
  exact id_unit_ne_zero_of_faithful_mop_moduleEnd k M F hD

end General

section Equivalence

variable (k : Type w) [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsFusion k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [IsFusion k D]
  {E : Type u₃} [Category.{v₃} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [IsFusion k E]

/-- Symmetry. Over an algebraically closed field, categorical Morita equivalence of fusion
categories is symmetric: if `D` with the opposite tensor product is the dual category of an
exact module category over `C`, then `C` with the opposite tensor product is the dual category
of an exact module category over `D`. -/
theorem isMoritaEquivalent_symm (h : IsMoritaEquivalent k C D) : IsMoritaEquivalent k D C :=
  h.symm

/-- Over an algebraically closed field, the relation between two fusion categories does not
depend on their order. -/
theorem isMoritaEquivalent_comm : IsMoritaEquivalent k C D ↔ IsMoritaEquivalent k D C :=
  ⟨isMoritaEquivalent_symm k, isMoritaEquivalent_symm k⟩

/-- Transitivity. Over an algebraically closed field, categorical Morita equivalence of fusion
categories is transitive. -/
theorem isMoritaEquivalent_trans (h₁ : IsMoritaEquivalent k C D)
    (h₂ : IsMoritaEquivalent k D E) : IsMoritaEquivalent k C E :=
  h₁.trans h₂

/-- The algebra form of the relation. Over an algebraically closed field, a fusion category `D`
is categorically Morita equivalent to a fusion category `C` exactly when `D` is tensor
equivalent to the category of bimodules over a separable algebra `A` of `C`, with the tensor
product over `A`; in a fusion category the exact algebras are the separable ones. The
hypotheses on the tensor product of `C`, which hold in every fusion category, are those under
which Mathlib forms the tensor product of bimodules. -/
theorem isMoritaEquivalent_iff_exists_bimodCat [MonoidalPreadditive C] [MonoidalLinear k C]
    [Limits.HasCoequalizers C] [∀ X : C, Limits.PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, Limits.PreservesColimitsOfSize.{0, 0} (tensorRight X)] :
    IsMoritaEquivalent k C D ↔
      ∃ A : Mon C, IsSeparableAlgebra A.X ∧ IsTensorEquivalent k D (BimodCatB A) :=
  isMoritaEquivalent_iff_exists_isSeparableAlgebra

/-- The algebra of the algebra form may be taken connected: a fusion category `D` that is
categorically Morita equivalent to a fusion category `C` over an algebraically closed field is
tensor equivalent to the category of bimodules over a special Frobenius algebra `A` of `C`
with one-dimensional space of morphisms from the unit object. -/
theorem IsMoritaEquivalent.exists_bimodCat_connected [MonoidalPreadditive C]
    [MonoidalLinear k C] [Limits.HasCoequalizers C]
    [∀ X : C, Limits.PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, Limits.PreservesColimitsOfSize.{0, 0} (tensorRight X)]
    (h : IsMoritaEquivalent k C D) :
    ∃ A : Mon C, IsSpecialFrobenius A.X ∧ Module.finrank k (𝟙_ C ⟶ A.X) = 1 ∧
      IsTensorEquivalent k D (BimodCatB A) :=
  h.exists_isSpecialFrobenius

end Equivalence

section Universe

variable {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

/-- The universes of the module category do not matter for fusion categories: every exact
module category `M` over a fusion category `C`, with objects and morphisms in any universes and
with no further hypothesis, whose dual category is a tensor category `D` with the opposite
tensor product makes `C` and `D` Morita equivalent. Such a module category is semisimple with
finitely many simple objects, so it has a model in the universes of `C`, with the same dual
category. -/
theorem isMoritaEquivalent_of_isExactModuleCategory [IsFusion k C] (hD : IsTensor k D)
    (M : Type u₃) [Category.{v₃} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
    [IsExactModuleCategory k C M] (h : IsTensorEquivalent k D (ModuleEnd k C M)ᴹᵒᵖ) :
    IsMoritaEquivalent k C D :=
  IsMoritaEquivalent.of_isExactModuleCategory_of_isFusion hD M h

/-- The universes of the module category in general: an exact module category `M` over a
finite tensor category `C`, with objects and morphisms in any universes, whose dual
category is a tensor category `D` with the opposite tensor product makes `C` and `D` Morita
equivalent as soon as the objects of `M` are, up to isomorphism, the members of a family
indexed by a type of the universe of the objects of `C`. So the universe of the morphisms of
`M` never matters, and the universe of its objects matters only through the size of the set of
isomorphism classes. -/
theorem isMoritaEquivalent_of_forall_exists_iso [IsTensor k C] [IsFiniteAbelian k C]
    (hD : IsTensor k D)
    (M : Type u₃) [Category.{v₃} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
    [IsExactModuleCategory k C M] {T : Type u} (g : T → M)
    (hg : ∀ m : M, ∃ t, Nonempty (m ≅ g t))
    (h : IsTensorEquivalent k D (ModuleEnd k C M)ᴹᵒᵖ) : IsMoritaEquivalent k C D :=
  IsMoritaEquivalent.of_forall_exists_iso inferInstance hD M g hg h

/-- The universes of the module category do not matter for finite tensor categories, semisimple
or not, over a field that is small with respect to their objects: every exact module category
`M` over a finite tensor category `C`, with objects and morphisms in any universes and with no
further hypothesis, whose dual category is a tensor category `D` with the opposite tensor
product makes `C` and `D` Morita equivalent. Such a module category is indecomposable, hence
finite, and the objects of a finite linear category are the cokernels of the morphisms between
the finite powers of one projective object. -/
theorem isMoritaEquivalent_of_isExactModuleCategory_of_isFiniteAbelian [IsTensor k C]
    [IsFiniteAbelian k C] [Small.{u} k] (hD : IsTensor k D) (M : Type u₃) [Category.{v₃} M]
    [Preadditive M] [Linear k M] [MonoidalLeftAction C M] [IsExactModuleCategory k C M]
    (h : IsTensorEquivalent k D (ModuleEnd k C M)ᴹᵒᵖ) : IsMoritaEquivalent k C D :=
  IsMoritaEquivalent.of_isExactModuleCategory_of_isFiniteAbelian inferInstance hD M h

/-- No condition on the field is needed when the morphisms of the finite tensor category `C`
are not larger than its objects, the field being in bijection with the endomorphisms of the
unit object: then every exact module category over `C`, in any universes, whose dual category
is a tensor category `D` with the opposite tensor product makes `C` and `D` Morita
equivalent. -/
theorem isMoritaEquivalent_of_isExactModuleCategory_of_univLE [IsTensor k C]
    [IsFiniteAbelian k C] [UnivLE.{v, u}] (hD : IsTensor k D) (M : Type u₃) [Category.{v₃} M]
    [Preadditive M] [Linear k M] [MonoidalLeftAction C M] [IsExactModuleCategory k C M]
    (h : IsTensorEquivalent k D (ModuleEnd k C M)ᴹᵒᵖ) : IsMoritaEquivalent k C D :=
  have := small_of_isTensor k C
  have : Small.{u} k := small_map (equivShrink.{v} k)
  IsMoritaEquivalent.of_isExactModuleCategory_of_isFiniteAbelian inferInstance hD M h

end Universe

section Zero

variable (k : Type u) [Field k]

/-- The modules over the zero ring, a linear monoidal category in which every object is zero,
are not Morita equivalent to the finite-dimensional vector spaces. -/
theorem not_isMoritaEquivalent_moduleCat_punit :
    ¬ IsMoritaEquivalent k (ModuleCat.{u} PUnit.{u + 1}) (FGModuleCat.{u} k) := by
  intro h
  have hD : 𝟙 (𝟙_ (FGModuleCat.{u} k)) ≠ 0 :=
    id_ne_zero_of_bijective_algebraMap
      (IsTensor.unit_end (k := k) (C := FGModuleCat.{u} k) (self := fgModuleCat_isFusion.toIsTensor))
  apply h.unit_ne_zero hD
  have : Subsingleton (𝟙_ (ModuleCat.{u} PUnit.{u + 1}) : ModuleCat.{u} PUnit.{u + 1}) :=
    Module.subsingleton PUnit.{u + 1} _
  ext
  exact Subsingleton.elim _ _

/-- Over the rationals, the modules over the zero ring are not Morita equivalent to the
finite-dimensional vector spaces. -/
theorem not_isMoritaEquivalent_moduleCat_punit_rat :
    ¬ IsMoritaEquivalent ℚ (ModuleCat.{0} PUnit.{1}) (FGModuleCat ℚ) :=
  not_isMoritaEquivalent_moduleCat_punit ℚ

end Zero

section Pointed

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [IsFusion k D]

/-- The Grothendieck ring of a braided fusion category over an algebraically closed field that
is Morita equivalent to a pointed fusion category has a ring homomorphism to the integers that
is non-negative on the class of every object. -/
theorem IsMoritaEquivalent.exists_ringHom_nonneg_of_isPointed (h : IsMoritaEquivalent k C D)
    (hD : IsPointed D) :
    ∃ χ : GrothendieckRing C →+* ℤ, ∀ X : C, 0 ≤ χ (GrothendieckRing.mk X) := by
  obtain ⟨-, -, M, _, _, _, _, _, hDE⟩ := h
  exact exists_ringHom_nonneg_of_dual_isPointed M hD hDE

/-- A braided fusion category over an algebraically closed field that is Morita equivalent to a
pointed fusion category is integral: the Frobenius–Perron dimension of each of its objects is
an integer. -/
theorem IsMoritaEquivalent.isIntegral_of_isPointed (h : IsMoritaEquivalent k C D)
    (hD : IsPointed D) : IsIntegral k C := by
  obtain ⟨-, -, M, _, _, _, _, _, hDE⟩ := h
  exact isIntegral_of_dual_isPointed M hD hDE

/-- A braided fusion category over an algebraically closed field that is Morita equivalent to a
pointed fusion category has no object `X` whose tensor square is the direct sum of the unit
object and `X`: the dimension of such an object would be the golden ratio. -/
theorem IsMoritaEquivalent.isEmpty_tensor_self_iso_of_isPointed (h : IsMoritaEquivalent k C D)
    (hD : IsPointed D) (X : C) (b : Limits.BinaryBicone (𝟙_ C) X) (hb : b.IsBilimit) :
    IsEmpty (X ⊗ X ≅ b.pt) := by
  obtain ⟨χ, hχ⟩ := h.exists_ringHom_nonneg_of_isPointed hD
  refine ⟨fun e => ?_⟩
  have h1 : χ (GrothendieckRing.mk X) * χ (GrothendieckRing.mk X) =
      1 + χ (GrothendieckRing.mk X) := by
    rw [← map_mul, ← GrothendieckRing.mk_tensor, GrothendieckRing.mk_eq_of_iso e,
      GrothendieckRing.mk_pt_eq_add_of_isBilimit k b hb, map_add, GrothendieckRing.mk_unit,
      map_one]
  have h0 := hχ X
  obtain hn | hn | hn : χ (GrothendieckRing.mk X) = 0 ∨ χ (GrothendieckRing.mk X) = 1 ∨
      2 ≤ χ (GrothendieckRing.mk X) := by omega
  · rw [hn] at h1
    omega
  · rw [hn] at h1
    omega
  · nlinarith

/-- A braided fusion category over an algebraically closed field with the Ising fusion rules is
not Morita equivalent to any pointed fusion category: the dimension of the object whose tensor
square is `𝟙 ⊕ δ` would be the square root of two. -/
theorem not_isMoritaEquivalent_of_isIsing (hI : IsIsing C) (hD : IsPointed D) :
    ¬ IsMoritaEquivalent k C D := by
  intro h
  obtain ⟨χ, hχ⟩ := h.exists_ringHom_nonneg_of_isPointed hD
  obtain ⟨-, δ, X, -, -, -, -, ⟨d⟩, -, -, b, ⟨hb⟩, ⟨e⟩⟩ := hI
  have h1 : χ (GrothendieckRing.mk δ) * χ (GrothendieckRing.mk δ) = 1 := by
    rw [← map_mul, ← GrothendieckRing.mk_tensor, GrothendieckRing.mk_eq_of_iso d,
      GrothendieckRing.mk_unit, map_one]
  have h2 : χ (GrothendieckRing.mk X) * χ (GrothendieckRing.mk X) =
      1 + χ (GrothendieckRing.mk δ) := by
    rw [← map_mul, ← GrothendieckRing.mk_tensor, GrothendieckRing.mk_eq_of_iso e,
      GrothendieckRing.mk_pt_eq_add_of_isBilimit k b hb, map_add, GrothendieckRing.mk_unit,
      map_one]
  have h0 := hχ X
  have h0' := hχ δ
  have hδ : χ (GrothendieckRing.mk δ) = 1 := by nlinarith
  rw [hδ] at h2
  obtain hn | hn : χ (GrothendieckRing.mk X) ≤ 1 ∨ 2 ≤ χ (GrothendieckRing.mk X) := by omega
  · nlinarith
  · nlinarith

end Pointed

section Fibonacci

open CategoryTheory.Limits FSymbol FSymbol.Fibonacci

/-- A Fibonacci category over an algebraically closed field, the fusion category with the two
simple objects `𝟙` and `τ` and `τ ⊗ τ ≅ 𝟙 ⊕ τ`, is not Morita equivalent to a pointed fusion
category, whatever braiding it is given. -/
theorem not_isMoritaEquivalent_fib {k : Type v} [Field k] [IsAlgClosed k] (d : Datum k)
    [BraidedCategory (Fib d)] {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] [IsFusion k D] (hD : IsPointed D) :
    ¬ IsMoritaEquivalent k (Fib d) D := by
  intro h
  have := Fib.isFusion d
  let R := Fib.realization d
  have h0 : fusion 1 1 0 := by decide
  have h1 : fusion 1 1 1 := by decide
  have hne : (0 : Fin 2) ≠ 1 := by decide
  let b : BinaryBicone (𝟙_ (Fib d)) (Fib.obj d 1) :=
    { pt := Fib.obj d 1 ⊗ Fib.obj d 1
      fst := R.w 1 1 0
      snd := R.w 1 1 1
      inl := R.v 1 1 0
      inr := R.v 1 1 1
      inl_fst := R.v_w 1 1 0 h0
      inl_snd := R.v_w_of_ne hne
      inr_fst := R.v_w_of_ne hne.symm
      inr_snd := R.v_w 1 1 1 h1 }
  have hb : b.IsBilimit := by
    refine isBinaryBilimitOfTotal b ?_
    have := R.sum_w_v 1 1
    rwa [Fin.sum_univ_two] at this
  exact (h.isEmpty_tensor_self_iso_of_isPointed hD (Fib.obj d 1) b hb).false (Iso.refl _)

/-- The complex Fibonacci category, with its braiding, is not Morita equivalent to the
category of finite-dimensional complex vector spaces. -/
theorem not_isMoritaEquivalent_fib_fgModuleCat :
    ¬ IsMoritaEquivalent ℂ (Fib complexDatum) (FGModuleCat ℂ) := by
  have := fgModuleCat_isFusion (k := ℂ)
  exact not_isMoritaEquivalent_fib complexDatum (isPointed_fgModuleCat ℂ)

/-- The complex Fibonacci category is not Morita equivalent to the graded vector spaces of the
group of order two, although both have two isomorphism classes of simple objects. -/
theorem not_isMoritaEquivalent_fib_vecG_cyclicTwo :
    ¬ IsMoritaEquivalent ℂ (Fib complexDatum)
      (VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)) := by
  have := VecG.isFusion (k := ℂ)
    (ω := (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))
  exact not_isMoritaEquivalent_fib complexDatum (isPointed_vecG ℂ 1)

end Fibonacci

section Rep

/-- The finite-dimensional representations of a group over a field form a tensor category,
whatever the characteristic. -/
theorem fdRep_isTensor (k : Type u) [Field k] (G : Type v) [Group G] : IsTensor k (FDRep k G) where
  abelian := ⟨inferInstance, rfl⟩
  finite_hom := fun _ _ => inferInstance
  hasFiniteLength :=
    fdRep_induction_simple_extension k G HasFiniteLength.zero HasFiniteLength.step
  rigid := fdRep_nonempty_rigidCategory k G
  monoidalPreadditiveB := inferInstance
  monoidalLinear := inferInstance
  unit_end := fdRep_unit_end_bijective k G

/-- For a finite group `G`, the category of finite-dimensional representations of `G` is
Morita equivalent to the category of `G`-graded vector spaces: finite-dimensional vector
spaces, on which representations act through their underlying vector spaces, form an exact
module category whose dual category is `Vec_G` with the opposite tensor product. -/
theorem isMoritaEquivalent_fdRep_vecG (k : Type u) [Field k] (G : Type u) [Group G] [Finite G] :
    IsMoritaEquivalent k (FDRep k G) (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) :=
  ⟨⟨fdRep_isTensor k G, RegularRep.isFiniteAbelian k G⟩, VecG.isFusion.toIsTensor, FGModuleCat.{u} k, inferInstance,
    inferInstance, inferInstance, fiberAction _ G, isExactModuleCategory_fiber k G,
    isTensorEquivalent_vecG_mop_moduleEnd_fdRep k G⟩

/-- For a finite group `G`, the category of `G`-graded vector spaces is Morita equivalent to
the category of finite-dimensional representations of `G`: graded vector spaces act on vector
spaces through their underlying spaces, and the dual category of this exact module category is
the category of representations with the opposite tensor product. With the previous test, the
relation holds in both directions for this pair. -/
theorem isMoritaEquivalent_vecG_fdRep (k : Type) [Field k] (G : Type) [Group G] [Finite G] :
    IsMoritaEquivalent k (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) (FDRep k G) :=
  ⟨⟨VecG.isFusion.toIsTensor, VecG.isFusion.toIsMultifusion.toIsFiniteAbelian⟩,
    fdRep_isTensor k G, FGModuleCat.{0} k, inferInstance,
    inferInstance, inferInstance, VecG.forgetAction k G,
    VecG.isExactModuleCategory_forgetAction k G, VecG.isTensorEquivalent_rep_mop_moduleEnd k G⟩

/-- Morita equivalence relates tensor categories that need not be fusion categories: over the
field with two elements the representations of the group of order two are Morita equivalent to
the vector spaces graded by this group, and they are not a fusion category, since the regular
representation is not a direct sum of simple representations. -/
theorem isMoritaEquivalent_fdRep_vecG_cyclicTwo_not_isFusion :
    IsMoritaEquivalent (ZMod 2) (FDRep (ZMod 2) (Multiplicative (ZMod 2)))
        (VecG (ZMod 2)
          (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) (ZMod 2)ˣ)) ∧
      ¬ IsFusion (ZMod 2) (FDRep (ZMod 2) (Multiplicative (ZMod 2))) :=
  ⟨isMoritaEquivalent_fdRep_vecG (ZMod 2) _, fun h =>
    swapPlane_not_exists_bicone_simple (ZMod 2)
      (h.toIsMultifusion.toIsSemisimple.isSemisimpleObject _).exists_bicone⟩

/-- Reflexivity outside fusion categories: over the field with two elements the category of
representations of the group of order two, which is not semisimple, is categorically Morita
equivalent to itself. -/
theorem isMoritaEquivalent_fdRep_cyclicTwo_self :
    IsMoritaEquivalent (ZMod 2) (FDRep (ZMod 2) (Multiplicative (ZMod 2)))
      (FDRep (ZMod 2) (Multiplicative (ZMod 2))) :=
  have := fdRep_isTensor (ZMod 2) (Multiplicative (ZMod 2))
  have := RegularRep.isFiniteAbelian (ZMod 2) (Multiplicative (ZMod 2))
  isMoritaEquivalent_self (ZMod 2) _

/-- Morita equivalence is weaker than tensor equivalence: the complex representations of the
symmetric group on three letters are Morita equivalent to the vector spaces graded by this
group, and the two categories are not tensor equivalent, since only the second is pointed. -/
theorem isMoritaEquivalent_not_isTensorEquivalent_fdRep_dihedralThree :
    IsMoritaEquivalent ℂ (FDRep ℂ (DihedralGroup 3))
        (VecG ℂ (1 : groupCohomology.mulCocycles₃ (DihedralGroup 3) ℂˣ)) ∧
      ¬ IsTensorEquivalent ℂ (FDRep ℂ (DihedralGroup 3))
        (VecG ℂ (1 : groupCohomology.mulCocycles₃ (DihedralGroup 3) ℂˣ)) ∧
      ¬ IsTensorEquivalent ℂ (VecG ℂ (1 : groupCohomology.mulCocycles₃ (DihedralGroup 3) ℂˣ))
        (FDRep ℂ (DihedralGroup 3)) :=
  ⟨isMoritaEquivalent_fdRep_vecG ℂ _,
    fun h => not_isPointed_fdRep_dihedralThree
      (IsPointed.of_isTensorEquivalent h (isPointed_vecG ℂ 1)),
    fun h => not_isPointed_fdRep_dihedralThree
      (IsPointed.of_isTensorEquivalent' h (isPointed_vecG ℂ 1))⟩

/-- Finiteness is part of the relation: the complex representations of the group of sequences
of signs are a tensor category with infinitely many simple objects, and they are Morita
equivalent to no category, not even to themselves. -/
theorem not_isMoritaEquivalent_fdRep_signs :
    IsTensor ℂ (FDRep ℂ (ℕ → ℤˣ)) ∧
      ¬ IsMoritaEquivalent ℂ (FDRep ℂ (ℕ → ℤˣ)) (FDRep ℂ (ℕ → ℤˣ)) :=
  ⟨fdRep_isTensor ℂ _, fun h =>
    fdRep_signs_not_finite_simples ℂ two_ne_zero h.isFiniteAbelian_left.finite_simples⟩

end Rep

/-- The unit object must have only the scalars as endomorphisms: finite-dimensional complex
vector spaces, a multifusion category over the real numbers that is not a tensor category, are
not Morita equivalent to themselves over the real numbers. -/
theorem not_isMoritaEquivalent_real_complex :
    ¬ IsMoritaEquivalent ℝ (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ) := fun h =>
  not_surjective_algebraMap_real_complex
    ((fgModuleCat_unit_end_bijective_iff ℝ ℂ).1 h.1.1.unit_end).2

end TensorCat
