/-
Tests for weakly group-theoretical and solvable fusion categories.
-/
import Canon.TensorCat.Solvable
import Canon.TensorCat.Basic.Sanity
import Canon.TensorCat.GroupTheoretical
import Canon.TensorCat.Nilpotent.Sanity
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.FDRep
import Canon.Lemmas.TensorCat.FDRepFinite
import Canon.Lemmas.TensorCat.FiberDual
import Canon.Lemmas.FusionMat.Braiding
import Canon.Lemmas.GroupTheory.AlternatingFive
import Canon.Lemmas.TensorCat.MoritaRefl
import Canon.Lemmas.TensorCat.MoritaRestrict
import Canon.Lemmas.TensorCat.PointedVecG
import Canon.Lemmas.TensorCat.TensorSquare
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.Nilpotent
import Canon.Lemmas.TensorCat.VecGModule.NotSolvable
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Ring.PUnit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Tests for weakly group-theoretical and solvable fusion categories

* Real examples. A nilpotent fusion category is weakly group-theoretical and a cyclically
  nilpotent one is solvable, each being Morita equivalent to itself. So the vector spaces
  are solvable; the graded vector spaces `Vec_G^ω` of a finite group `G` are weakly
  group-theoretical, and solvable when `G` is a solvable group; the representations of the
  group with two elements are solvable.
* The representations of a finite group `G` are Morita equivalent to `Vec_G`, so they are
  weakly group-theoretical, and solvable when `G` is solvable. For the symmetric group on
  three letters they are solvable and not nilpotent: the Morita equivalence of the
  definitions cannot be replaced by a tensor equivalence. More generally a category that is
  Morita equivalent to some `Vec_G^ω` is weakly group-theoretical, and solvable when `G` is.
* Solvable categories are weakly group-theoretical, and so are, over an algebraically closed
  field, the group-theoretical categories. Both kinds are fusion categories, and both
  properties pass to tensor equivalent categories.
* The cyclic groups in the definition of solvable categories may be taken of prime order: a
  category is solvable exactly when it is a fusion category that is Morita equivalent to one
  reached from the vector spaces by faithful extensions by groups of prime order.
* Failures. The unit object of a weakly group-theoretical category is not zero, so the
  modules over the zero ring are not weakly group-theoretical. A braided weakly
  group-theoretical fusion category over an algebraically closed field has no object `X`
  with `X ⊗ X ≅ 𝟙 ⊕ X`: the braiding sends `X` to an object with the same property in the
  nilpotent category of the definition, where it would be simple of degree `1` for every
  grading of the chain of extensions, down to the vector spaces. In particular the Fibonacci
  category over the complex numbers, with simple objects `𝟙` and `τ` and `τ ⊗ τ ≅ 𝟙 ⊕ τ`,
  is a fusion category that is neither weakly group-theoretical nor solvable.
* Solvable is stronger than weakly group-theoretical. Over an algebraically closed field of
  characteristic zero, the graded vector spaces of a non-trivial finite group that is perfect
  and has trivial centre are not solvable, although they are weakly group-theoretical: a
  category Morita equivalent to them is not the vector spaces and has no faithful grading by
  a group of prime order. The alternating group on five letters is such a group.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u v₂ u₂

section General

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- A weakly group-theoretical category is a fusion category. -/
theorem IsWeaklyGroupTheoretical.isFusion (h : IsWeaklyGroupTheoretical k C) : IsFusion k C :=
  h.1

/-- A solvable category is a fusion category. -/
theorem IsSolvable.isFusion (h : IsSolvable k C) : IsFusion k C :=
  h.1

/-- A nilpotent fusion category is weakly group-theoretical: it is Morita equivalent to
itself. -/
theorem isWeaklyGroupTheoretical_of_isNilpotent [IsFusion k C] (h : IsNilpotent k C) :
    IsWeaklyGroupTheoretical k C :=
  ⟨inferInstance, C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    h, IsMoritaEquivalent.refl_of_isFusion k C⟩

/-- A cyclically nilpotent fusion category is solvable: it is Morita equivalent to itself. -/
theorem isSolvable_of_isCyclicallyNilpotent [IsFusion k C] (h : IsCyclicallyNilpotent k C) :
    IsSolvable k C :=
  ⟨inferInstance, C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    h, IsMoritaEquivalent.refl_of_isFusion k C⟩

/-- A solvable category is weakly group-theoretical: cyclically nilpotent categories are
nilpotent. -/
theorem IsSolvable.isWeaklyGroupTheoretical (h : IsSolvable k C) :
    IsWeaklyGroupTheoretical k C := by
  obtain ⟨hC, D, _, _, _, _, hD, hN, hM⟩ := h
  exact ⟨hC, D, inferInstance, inferInstance, inferInstance, inferInstance, hD,
    NilpotentSanity.isNilpotent_of_isCyclicallyNilpotent hN, hM⟩

/-- The cyclic groups of the definition may be taken of prime order: a category is solvable
exactly when it is a fusion category that is Morita equivalent to a fusion category `D` reached
from the vector spaces by a chain of faithful extensions by groups of prime order. The chains
are expressed by the smallest class: `D` belongs to every class `P` of categories that contains
the categories tensor equivalent to the vector spaces and, with a category `E'`, every category
with a faithful grading by a finite group with a prime number of elements whose component of
degree `1` is tensor equivalent to `E'`. -/
theorem isSolvable_iff_prime_order :
    IsSolvable k C ↔ IsFusion k C ∧
      ∃ (D : Type u) (_ : Category.{v} D) (_ : Preadditive D) (_ : Linear k D)
        (_ : MonoidalCategory D),
        IsFusion k D ∧ IsMoritaEquivalent k C D ∧
          ∀ P : ∀ (E : Type u) [Category.{v} E] [Preadditive E] [Linear k E]
              [MonoidalCategory E], Prop,
            (∀ (E : Type u) [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E],
              IsTensorEquivalent k E (FGModuleCat.{w} k) → P E) →
            (∀ (E : Type u) [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
              (E' : Type u) [Category.{v} E'] [Preadditive E'] [Linear k E']
              [MonoidalCategory E'] (G : Type) [Group G] [Finite G] (γ : Grading G E),
              (Nat.card G).Prime → γ.IsFaithful →
              IsTensorEquivalent k E' (γ.component 1).FullSubcategory → P E' → P E) →
            P D := by
  constructor
  · rintro ⟨hC, D, _, _, _, _, hD, hN, hM⟩
    exact ⟨hC, D, inferInstance, inferInstance, inferInstance, inferInstance, hD, hM,
      NilpotentSanity.isCyclicallyNilpotent_iff_prime_order.1 hN⟩
  · rintro ⟨hC, D, _, _, _, _, hD, hM, hP⟩
    exact ⟨hC, D, inferInstance, inferInstance, inferInstance, inferInstance, hD,
      NilpotentSanity.isCyclicallyNilpotent_iff_prime_order.2 hP, hM⟩

/-- A solvable category is Morita equivalent to a fusion category that is tensor equivalent to
the vector spaces or has a faithful grading, by a group with a prime number of elements, whose
component of degree `1` is tensor equivalent to a cyclically nilpotent category. -/
theorem IsSolvable.exists_prime_extension (h : IsSolvable k C) :
    ∃ (D : Type u) (_ : Category.{v} D) (_ : Preadditive D) (_ : Linear k D)
      (_ : MonoidalCategory D),
      IsFusion k D ∧ IsMoritaEquivalent k C D ∧
        (IsTensorEquivalent k D (FGModuleCat.{w} k) ∨
          ∃ (E : Type u) (_ : Category.{v} E) (_ : Preadditive E) (_ : Linear k E)
            (_ : MonoidalCategory E) (G : Type) (_ : Group G) (_ : Finite G) (γ : Grading G D),
            (Nat.card G).Prime ∧ IsCyclicallyNilpotent k E ∧ γ.IsFaithful ∧
              IsTensorEquivalent k E (γ.component 1).FullSubcategory) := by
  obtain ⟨-, D, _, _, _, _, hD, hN, hM⟩ := h
  exact ⟨D, inferInstance, inferInstance, inferInstance, inferInstance, hD, hM,
    NilpotentSanity.exists_prime_extension_of_isCyclicallyNilpotent hN⟩

/-- The nilpotent fusion category of the definition may be given in any universes, provided
that it is tensor equivalent to a category in the universes of `C`. -/
theorem isWeaklyGroupTheoretical_of_isMoritaEquivalent [IsFusion k C] {D' : Type u₂}
    [Category.{v₂} D'] [Preadditive D'] [Linear k D'] [MonoidalCategory D'] [IsFusion k D']
    (hN : IsNilpotent k D') (hM : IsMoritaEquivalent k C D') {D : Type u} [Category.{v} D]
    [Preadditive D] [Linear k D] [MonoidalCategory D] (e : IsTensorEquivalent k D D') :
    IsWeaklyGroupTheoretical k C := by
  have hD : IsFusion k D := e.symm.isFusion
  obtain ⟨hC, -, M, _, _, _, _, hE, hDE⟩ := hM
  exact ⟨inferInstance, D, inferInstance, inferInstance, inferInstance, inferInstance, hD,
    NilpotentSanity.isNilpotent_of_isTensorEquivalent hN D e.symm, hC, inferInstance, M,
    inferInstance, inferInstance, inferInstance, inferInstance, hE, e.trans hDE⟩

/-- The cyclically nilpotent fusion category of the definition may be given in any
universes, provided that it is tensor equivalent to a category in the universes of `C`. -/
theorem isSolvable_of_isMoritaEquivalent [IsFusion k C] {D' : Type u₂} [Category.{v₂} D']
    [Preadditive D'] [Linear k D'] [MonoidalCategory D'] [IsFusion k D']
    (hN : IsCyclicallyNilpotent k D') (hM : IsMoritaEquivalent k C D') {D : Type u}
    [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    (e : IsTensorEquivalent k D D') : IsSolvable k C := by
  have hD : IsFusion k D := e.symm.isFusion
  obtain ⟨hC, -, M, _, _, _, _, hE, hDE⟩ := hM
  exact ⟨inferInstance, D, inferInstance, inferInstance, inferInstance, inferInstance, hD,
    NilpotentSanity.isCyclicallyNilpotent_of_isTensorEquivalent hN D e.symm, hC, inferInstance,
    M, inferInstance, inferInstance, inferInstance, inferInstance, hE, e.trans hDE⟩

/-- A linear monoidal category that is tensor equivalent to a weakly group-theoretical
category is weakly group-theoretical: an exact module category restricts along the
equivalence, with the same dual category up to tensor equivalence. -/
theorem IsWeaklyGroupTheoretical.of_isTensorEquivalent {C' : Type u} [Category.{v} C']
    [Preadditive C'] [Linear k C'] [MonoidalCategory C'] (h : IsWeaklyGroupTheoretical k C)
    (e : IsTensorEquivalent k C' C) : IsWeaklyGroupTheoretical k C' := by
  obtain ⟨hC, D, _, _, _, _, hD, hN, -, hD', M, _, _, _, _, _, hDE⟩ := h
  have hC' : IsFusion k C' := e.symm.isFusion
  exact ⟨hC', D, inferInstance, inferInstance, inferInstance, inferInstance, hD, hN,
    ⟨inferInstance, inferInstance⟩, hD', exists_isExactModuleCategory_of_isTensorEquivalent e hDE⟩

/-- A linear monoidal category that is tensor equivalent to a solvable category is
solvable. -/
theorem IsSolvable.of_isTensorEquivalent {C' : Type u} [Category.{v} C'] [Preadditive C']
    [Linear k C'] [MonoidalCategory C'] (h : IsSolvable k C) (e : IsTensorEquivalent k C' C) :
    IsSolvable k C' := by
  obtain ⟨hC, D, _, _, _, _, hD, hN, -, hD', M, _, _, _, _, _, hDE⟩ := h
  have hC' : IsFusion k C' := e.symm.isFusion
  exact ⟨hC', D, inferInstance, inferInstance, inferInstance, inferInstance, hD, hN,
    ⟨inferInstance, inferInstance⟩, hD', exists_isExactModuleCategory_of_isTensorEquivalent e hDE⟩

/-- The unit object of a weakly group-theoretical category is not a zero object. -/
theorem IsWeaklyGroupTheoretical.id_unit_ne_zero (h : IsWeaklyGroupTheoretical k C) :
    𝟙 (𝟙_ C) ≠ 0 := by
  have := h.isFusion
  exact id_ne_zero_of_bijective_algebraMap (IsTensor.unit_end (k := k) (C := C))

/-- The unit object of a solvable category is not a zero object. -/
theorem IsSolvable.id_unit_ne_zero (h : IsSolvable k C) : 𝟙 (𝟙_ C) ≠ 0 :=
  h.isWeaklyGroupTheoretical.id_unit_ne_zero

end General

section Braided

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]

/-- A braided weakly group-theoretical fusion category over an algebraically closed field
has no object `X` whose tensor square is the direct sum of the unit object and `X`. Through
the braiding, `X` goes to an object with the same property in the nilpotent fusion category
of the definition; that object is simple, not the unit object, and occurs in its own tensor
square, and a nilpotent category has no such object. -/
theorem IsWeaklyGroupTheoretical.isEmpty_tensor_self_iso (h : IsWeaklyGroupTheoretical k C)
    (X : C) (b : BinaryBicone (𝟙_ C) X) (hb : b.IsBilimit) : IsEmpty (X ⊗ X ≅ b.pt) := by
  obtain ⟨-, D, _, _, _, _, _, hN, -, -, M, _, _, _, _, _, hDE⟩ := h
  exact ⟨fun e => NilpotentSanity.not_hasSelfTensorSimple_of_isNilpotent hN
    (hasSelfTensorSimple_of_dual_of_tensor_self_iso M hDE X b hb e)⟩

/-- A braided solvable fusion category over an algebraically closed field has no object `X`
whose tensor square is the direct sum of the unit object and `X`. -/
theorem IsSolvable.isEmpty_tensor_self_iso (h : IsSolvable k C) (X : C)
    (b : BinaryBicone (𝟙_ C) X) (hb : b.IsBilimit) : IsEmpty (X ⊗ X ≅ b.pt) :=
  h.isWeaklyGroupTheoretical.isEmpty_tensor_self_iso X b hb

end Braided

section GroupTheoretical

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C]

/-- Over an algebraically closed field a group-theoretical category is weakly
group-theoretical: the pointed fusion category to which it is Morita equivalent is tensor
equivalent to some `Vec_G^ω`, and this category is nilpotent. -/
theorem isWeaklyGroupTheoretical_of_isGroupTheoretical (h : IsGroupTheoretical k C) :
    IsWeaklyGroupTheoretical k C := by
  obtain ⟨hC, D, _, _, _, _, hD, hP, hM⟩ := h
  obtain ⟨G, _, _, ω, e⟩ := exists_isTensorEquivalent_vecG_of_isPointed (k := k) hP
  exact ⟨hC, D, inferInstance, inferInstance, inferInstance, inferInstance, hD,
    NilpotentSanity.isNilpotent_of_isTensorEquivalent (VecG.isNilpotent ω) D e, hM⟩

end GroupTheoretical

section Examples

variable (k : Type u) [Field k]

/-- Finite-dimensional vector spaces form a solvable fusion category. -/
theorem isSolvable_fgModuleCat : IsSolvable k (FGModuleCat.{u} k) := by
  have := fgModuleCat_isFusion (k := k)
  exact isSolvable_of_isCyclicallyNilpotent (NilpotentSanity.isCyclicallyNilpotent_fgModuleCat k)

/-- Finite-dimensional vector spaces form a weakly group-theoretical fusion category. -/
theorem isWeaklyGroupTheoretical_fgModuleCat :
    IsWeaklyGroupTheoretical k (FGModuleCat.{u} k) :=
  (isSolvable_fgModuleCat k).isWeaklyGroupTheoretical

/-- Finite-dimensional rational vector spaces form a solvable fusion category. -/
theorem isSolvable_fgModuleCat_rat : IsSolvable ℚ (FGModuleCat ℚ) :=
  isSolvable_fgModuleCat ℚ

/-- The modules over the zero ring, a linear monoidal category in which every object is zero,
do not form a weakly group-theoretical category. -/
theorem not_isWeaklyGroupTheoretical_moduleCat_punit :
    ¬ IsWeaklyGroupTheoretical k (ModuleCat.{u} PUnit.{u + 1}) := by
  intro h
  apply h.id_unit_ne_zero
  have : Subsingleton (𝟙_ (ModuleCat.{u} PUnit.{u + 1}) : ModuleCat.{u} PUnit.{u + 1}) :=
    Module.subsingleton PUnit.{u + 1} _
  ext
  exact Subsingleton.elim _ _

/-- The modules over the zero ring do not form a solvable category. -/
theorem not_isSolvable_moduleCat_punit : ¬ IsSolvable k (ModuleCat.{u} PUnit.{u + 1}) :=
  fun h => not_isWeaklyGroupTheoretical_moduleCat_punit k h.isWeaklyGroupTheoretical

/-- The representations of the group with two elements over a field in which `2 ≠ 0` form a
solvable fusion category. -/
theorem isSolvable_fdRep_intUnits {K : Type} [Field K] (h2 : (2 : K) ≠ 0) :
    IsSolvable K (FDRep K ℤˣ) := by
  have : NeZero (Nat.card ℤˣ : K) := ⟨by
    rw [Nat.card_eq_fintype_card, Fintype.card_units_int]
    exact_mod_cast h2⟩
  have := fdRep_isFusion K ℤˣ
  exact isSolvable_of_isCyclicallyNilpotent (NilpotentSanity.isCyclicallyNilpotent_rep_two h2)

end Examples

section VecG

open groupCohomology

variable {k : Type u} [Field k] {G : Type v} [Group G] [Finite G] (ω : mulCocycles₃ G kˣ)

/-- For a finite group `G`, the fusion category `Vec_G^ω` is weakly group-theoretical. -/
theorem isWeaklyGroupTheoretical_vecG : IsWeaklyGroupTheoretical k (VecG k ω) :=
  isWeaklyGroupTheoretical_of_isNilpotent (VecG.isNilpotent ω)

/-- For a finite solvable group `G`, the fusion category `Vec_G^ω` is solvable. -/
theorem isSolvable_vecG_of_isSolvable (hG : Group.IsSolvable G) : IsSolvable k (VecG k ω) :=
  isSolvable_of_isCyclicallyNilpotent (VecG.isCyclicallyNilpotent_of_isSolvable ω hG)

/-- A fusion category that is Morita equivalent to `Vec_G^ω` for a finite group `G`, as the
group-theoretical categories are, is weakly group-theoretical. -/
theorem isWeaklyGroupTheoretical_of_isMoritaEquivalent_vecG {C : Type (max 1 v)}
    [Category.{u} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]
    (h : IsMoritaEquivalent k C (VecG k ω)) : IsWeaklyGroupTheoretical k C :=
  ⟨inferInstance, VecG k ω, inferInstance, inferInstance, inferInstance, inferInstance,
    VecG.isFusion, VecG.isNilpotent ω, h⟩

/-- A fusion category that is Morita equivalent to `Vec_G^ω` for a finite solvable group `G`
is solvable. -/
theorem isSolvable_of_isMoritaEquivalent_vecG {C : Type (max 1 v)} [Category.{u} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C] (hG : Group.IsSolvable G)
    (h : IsMoritaEquivalent k C (VecG k ω)) : IsSolvable k C :=
  ⟨inferInstance, VecG k ω, inferInstance, inferInstance, inferInstance, inferInstance,
    VecG.isFusion, VecG.isCyclicallyNilpotent_of_isSolvable ω hG, h⟩

/-- For a finite commutative group `G`, the fusion category `Vec_G^ω` is solvable. -/
theorem isSolvable_vecG_of_commGroup {A : Type v} [CommGroup A] [Finite A]
    (ω : mulCocycles₃ A kˣ) : IsSolvable k (VecG k ω) :=
  isSolvable_vecG_of_isSolvable ω inferInstance

/-- The graded vector spaces of the symmetric group on five letters, a group that is not
solvable, are weakly group-theoretical. -/
theorem isWeaklyGroupTheoretical_vecG_perm_five (ω : mulCocycles₃ (Equiv.Perm (Fin 5)) kˣ) :
    IsWeaklyGroupTheoretical k (VecG k ω) :=
  isWeaklyGroupTheoretical_vecG ω

end VecG

section Rep

open groupCohomology

variable (k : Type) [Field k] (G : Type) [Group G] [Finite G] [NeZero (Nat.card G : k)]

/-- The representations of a finite group `G`, over a field in which the order of `G` is not
zero, are weakly group-theoretical: they act on the vector spaces through the fibre functor,
and the dual category is `Vec_G` with the opposite tensor product, a nilpotent fusion
category. -/
theorem isWeaklyGroupTheoretical_fdRep : IsWeaklyGroupTheoretical k (FDRep k G) :=
  ⟨fdRep_isFusion k G, VecG k (1 : mulCocycles₃ G kˣ), inferInstance, inferInstance,
    inferInstance, inferInstance, VecG.isFusion, VecG.isNilpotent 1,
    ⟨(fdRep_isFusion k G).toIsTensor, (fdRep_isFusion k G).toIsMultifusion.toIsFiniteAbelian⟩,
    VecG.isFusion.toIsTensor, FGModuleCat k, inferInstance,
    inferInstance, inferInstance, fiberAction _ G, isExactModuleCategory_fiber k G,
    isTensorEquivalent_vecG_mop_moduleEnd_fdRep k G⟩

/-- The representations of a finite solvable group `G`, over a field in which the order of
`G` is not zero, are solvable: the dual category `Vec_G` is cyclically nilpotent. -/
theorem isSolvable_fdRep_of_isSolvable (hG : Group.IsSolvable G) : IsSolvable k (FDRep k G) :=
  ⟨fdRep_isFusion k G, VecG k (1 : mulCocycles₃ G kˣ), inferInstance, inferInstance,
    inferInstance, inferInstance, VecG.isFusion, VecG.isCyclicallyNilpotent_of_isSolvable 1 hG,
    ⟨(fdRep_isFusion k G).toIsTensor, (fdRep_isFusion k G).toIsMultifusion.toIsFiniteAbelian⟩,
    VecG.isFusion.toIsTensor, FGModuleCat k, inferInstance,
    inferInstance, inferInstance, fiberAction _ G, isExactModuleCategory_fiber k G,
    isTensorEquivalent_vecG_mop_moduleEnd_fdRep k G⟩

/-- The symmetric group on three letters is solvable: its alternating subgroup has three
elements. -/
theorem isSolvable_perm_three : Group.IsSolvable (Equiv.Perm (Fin 3)) := by
  have hcard : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    have h := two_mul_nat_card_alternatingGroup (α := Fin 3)
    rw [Nat.card_perm, Nat.card_fin] at h
    have h6 : Nat.factorial 3 = 6 := rfl
    omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hc : IsCyclic (alternatingGroup (Fin 3)) := isCyclic_of_prime_card hcard
  have : Group.IsSolvable (alternatingGroup (Fin 3)) :=
    Group.isSolvable_of_comm IsCyclic.commGroup.mul_comm
  exact Group.isSolvable_of_ker_le_range (alternatingGroup (Fin 3)).subtype Equiv.Perm.sign
    (by rw [Subgroup.range_subtype]; exact le_of_eq rfl)

/-- The order of the symmetric group on three letters is not zero in the rational numbers. -/
instance neZero_card_perm_three_rat : NeZero (Nat.card (Equiv.Perm (Fin 3)) : ℚ) :=
  ⟨by rw [Nat.card_perm, Nat.card_fin]; norm_num [Nat.factorial]⟩

/-- The rational representations of the symmetric group on three letters are solvable. They
are not cyclically nilpotent: here the Morita equivalence of the definition is not a tensor
equivalence. -/
theorem isSolvable_fdRep_perm_three : IsSolvable ℚ (FDRep ℚ (Equiv.Perm (Fin 3))) :=
  isSolvable_fdRep_of_isSolvable ℚ _ isSolvable_perm_three

/-- The rational representations of the symmetric group on three letters are weakly
group-theoretical. They are not nilpotent. -/
theorem isWeaklyGroupTheoretical_fdRep_perm_three :
    IsWeaklyGroupTheoretical ℚ (FDRep ℚ (Equiv.Perm (Fin 3))) :=
  isWeaklyGroupTheoretical_fdRep ℚ _

/-- A solvable fusion category need not be nilpotent: the rational representations of the
symmetric group on three letters. -/
theorem isSolvable_and_not_isNilpotent_fdRep_perm_three :
    IsSolvable ℚ (FDRep ℚ (Equiv.Perm (Fin 3))) ∧
      ¬ IsNilpotent ℚ (FDRep ℚ (Equiv.Perm (Fin 3))) :=
  ⟨isSolvable_fdRep_perm_three,
    NilpotentSanity.not_isNilpotent_rep_perm (by norm_num) (by norm_num)⟩

/-- Over the field with two elements, the representations of the group with two elements are
Morita equivalent to its graded vector spaces, a cyclically nilpotent fusion category.  They are
not semisimple, so they are neither weakly group-theoretical nor solvable. -/
theorem isMoritaEquivalent_and_not_isSolvable_fdRep_cyclicTwo :
    IsMoritaEquivalent (ZMod 2) (FDRep (ZMod 2) (Multiplicative (ZMod 2)))
        (VecG (ZMod 2) (1 : mulCocycles₃ (Multiplicative (ZMod 2)) (ZMod 2)ˣ)) ∧
      IsCyclicallyNilpotent (ZMod 2)
        (VecG (ZMod 2) (1 : mulCocycles₃ (Multiplicative (ZMod 2)) (ZMod 2)ˣ)) ∧
      ¬ IsWeaklyGroupTheoretical (ZMod 2) (FDRep (ZMod 2) (Multiplicative (ZMod 2))) ∧
      ¬ IsSolvable (ZMod 2) (FDRep (ZMod 2) (Multiplicative (ZMod 2))) :=
  ⟨⟨⟨BasicSanity.isTensor_fdRep _ _, RegularRep.isFiniteAbelian _ _⟩, VecG.isFusion.toIsTensor,
      FGModuleCat (ZMod 2), inferInstance, inferInstance, inferInstance, fiberAction _ _,
      isExactModuleCategory_fiber _ _, isTensorEquivalent_vecG_mop_moduleEnd_fdRep _ _⟩,
    VecG.isCyclicallyNilpotent_of_isSolvable 1 inferInstance,
    fun h => BasicSanity.not_isFusion_fdRep_cyclicTwo _ h.1,
    fun h => BasicSanity.not_isFusion_fdRep_cyclicTwo _ h.1⟩

end Rep

section Fibonacci

open FSymbol.Fibonacci

/-- The Fibonacci category over the complex numbers, with simple objects `𝟙` and `τ` and
`τ ⊗ τ ≅ 𝟙 ⊕ τ`, is a fusion category that is not weakly group-theoretical: it has a
braiding, and a braided weakly group-theoretical category has no such object `τ`. -/
theorem isFusion_and_not_isWeaklyGroupTheoretical_fib :
    IsFusion ℂ (Fib complexDatum) ∧ ¬ IsWeaklyGroupTheoretical ℂ (Fib complexDatum) := by
  have hF := Fib.isFusion complexDatum
  refine ⟨hF, fun h => ?_⟩
  let R := Fib.realization complexDatum
  let b : BinaryBicone (𝟙_ (Fib complexDatum)) (R.X 1) :=
    { pt := R.X 1 ⊗ R.X 1
      fst := R.w 1 1 0
      snd := R.w 1 1 1
      inl := R.v 1 1 0
      inr := R.v 1 1 1
      inl_fst := R.v_w 1 1 0 (by decide)
      inl_snd := R.v_w_of_ne (by decide)
      inr_fst := R.v_w_of_ne (by decide)
      inr_snd := R.v_w 1 1 1 (by decide) }
  have hb : b.IsBilimit := isBinaryBilimitOfTotal b (by
    have := R.sum_w_v 1 1
    rwa [Fin.sum_univ_two] at this)
  exact (h.isEmpty_tensor_self_iso (R.X 1) b hb).false (Iso.refl _)

/-- The Fibonacci category over the complex numbers is a fusion category that is not
solvable. -/
theorem isFusion_and_not_isSolvable_fib :
    IsFusion ℂ (Fib complexDatum) ∧ ¬ IsSolvable ℂ (Fib complexDatum) :=
  ⟨isFusion_and_not_isWeaklyGroupTheoretical_fib.1,
    fun h => isFusion_and_not_isWeaklyGroupTheoretical_fib.2 h.isWeaklyGroupTheoretical⟩

end Fibonacci

section NotSolvable

open groupCohomology

/-- The graded vector spaces of a non-trivial finite group that is perfect, that is, equal to
its commutator subgroup, and has trivial centre are not solvable, over an algebraically closed
field of characteristic zero. A category Morita equivalent to them is not the vector spaces
and has no faithful grading by a group of prime order, whereas a cyclically nilpotent fusion
category is the vector spaces or has such a grading. -/
theorem not_isSolvable_vecG_of_commutator_eq_top (k : Type u) [Field k] [IsAlgClosed k]
    [CharZero k] {G : Type} [Group G] [Finite G] [Nontrivial G]
    (hZ : ∀ z : G, (∀ x : G, x * z = z * x) → z = 1) (hP : commutator G = ⊤) :
    ¬ IsSolvable k (VecG k (1 : mulCocycles₃ G kˣ)) := by
  intro hS
  obtain ⟨D, _, _, _, _, -, hM, hvec | ⟨D', _, _, _, _, Z, _, _, γ, hp, -, hγ, -⟩⟩ :=
    hS.exists_prime_extension
  · exact VecGModule.not_isTensorEquivalent_fgModuleCat_of_isMoritaEquivalent_vecG k hM hvec
  · exact VecGModule.not_isFaithful_of_isMoritaEquivalent_vecG_of_perfect k hZ hP hM hp γ hγ

/-- The graded complex vector spaces of the alternating group on five letters, with the
trivial associator, are not solvable. The cocycle is a variable, so that the group is read off
the statement. -/
theorem not_isSolvable_vecG_alternatingGroup_five
    (ω : mulCocycles₃ (alternatingGroup (Fin 5)) ℂˣ) (hω : ω = 1) :
    ¬ IsSolvable ℂ (VecG ℂ ω) := by
  subst hω
  exact not_isSolvable_vecG_of_commutator_eq_top ℂ
    eq_one_of_forall_mul_comm_alternatingGroup_five commutator_alternatingGroup_five

/-- A weakly group-theoretical fusion category that is not solvable: the graded complex
vector spaces of the alternating group on five letters. -/
theorem isWeaklyGroupTheoretical_and_not_isSolvable_vecG_alternatingGroup_five
    (ω : mulCocycles₃ (alternatingGroup (Fin 5)) ℂˣ) (hω : ω = 1) :
    IsWeaklyGroupTheoretical ℂ (VecG ℂ ω) ∧ ¬ IsSolvable ℂ (VecG ℂ ω) :=
  ⟨isWeaklyGroupTheoretical_vecG ω, not_isSolvable_vecG_alternatingGroup_five ω hω⟩

end NotSolvable

end TensorCat
