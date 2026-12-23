/-
Tests for group-theoretical fusion categories.
-/
import Canon.TensorCat.GroupTheoretical
import Canon.TensorCat.Invertible.Sanity
import Canon.TensorCat.Morita.Sanity
import Canon.Lemmas.FusionMat.Braiding
import Canon.Lemmas.PointedCenter.Dual
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.FDRep
import Canon.Lemmas.TensorCat.GroupTheoretical.DualVecG
import Canon.Lemmas.TensorCat.PointedVecG
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.VecG.Comap
import Canon.Lemmas.TensorCat.VecG.Fusion
import Mathlib.Algebra.Group.Shrink

/-!
# Tests for group-theoretical fusion categories

* Every pointed fusion category is group-theoretical, being Morita equivalent to itself
  through its regular module category; in particular finite-dimensional vector spaces are,
  and so is the category `Vec_G^ω` of graded vector spaces with twisted associator, for
  every finite group `G` and 3-cocycle `ω`.
* The representations of a finite group `G` whose order is invertible in the field form a
  group-theoretical category, being Morita equivalent to `Vec_G` through the module category
  of vector spaces; for the symmetric group on three letters it is not pointed.
* A category tensor equivalent to a group-theoretical category is group-theoretical.
* Over an algebraically closed field a group-theoretical category is Morita equivalent to a
  category `Vec_G^ω` of graded vector spaces with twisted associator, `G` a finite group.
* The universes of the pointed category do not matter: over an algebraically closed field a
  fusion category that is Morita equivalent to a pointed fusion category in any universes is
  group-theoretical.
* In characteristic zero a fusion category that is tensor equivalent to the dual of `Vec_G^ω`
  with respect to an indecomposable semisimple module category is group-theoretical, whether the
  tensor product of the dual is composition or its opposite.
* A group-theoretical category is a fusion category. In characteristic two the
  representations of the group of order two are not group-theoretical, although they have the
  pointed fusion category of graded vector spaces as a dual category; the modules over the
  zero ring are not group-theoretical.
* A braided group-theoretical fusion category over an algebraically closed field is integral:
  the Frobenius–Perron dimension of each of its objects is an integer. Its Grothendieck ring
  has a homomorphism to the integers that is non-negative on objects, so it has no object `X`
  with `X ⊗ X ≅ 𝟙 ⊕ X`, and it is not an Ising category. The Fibonacci fusion categories
  are not group-theoretical, whatever braiding they are given; the complex one has a braiding.
* A braided group-theoretical category over an algebraically closed field has finite braid
  group images.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

section General

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- A pointed fusion category is group-theoretical: it is Morita equivalent to itself. -/
theorem isGroupTheoretical_of_isPointed [IsFusion k C] (h : IsPointed C) :
    IsGroupTheoretical k C :=
  ⟨inferInstance, C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    h, isMoritaEquivalent_self k C⟩

variable {k C} in
/-- A group-theoretical category is a fusion category. -/
theorem IsGroupTheoretical.isFusion (h : IsGroupTheoretical k C) : IsFusion k C :=
  h.1

variable {k C} in
/-- A category tensor equivalent to a group-theoretical category is group-theoretical. -/
theorem IsGroupTheoretical.of_isTensorEquivalent {C' : Type u} [Category.{v} C']
    [Preadditive C'] [Linear k C'] [MonoidalCategory C'] (h : IsGroupTheoretical k C)
    (h' : IsTensorEquivalent k C' C) : IsGroupTheoretical k C' := by
  obtain ⟨hF, D, _, _, _, _, hD, hP, hM⟩ := h
  exact ⟨h'.symm.isFusion, D, inferInstance, inferInstance, inferInstance, inferInstance, hD, hP,
    hM.of_isTensorEquivalent_left h'⟩

variable {k C} in
/-- Over an algebraically closed field a group-theoretical category is categorically Morita
equivalent to a category `Vec_G^ω` of finite-dimensional vector spaces graded by a finite group
`G`, with associator twisted by a 3-cocycle `ω`: every pointed fusion category is tensor
equivalent to one of these. -/
theorem IsGroupTheoretical.exists_isMoritaEquivalent_vecG [IsAlgClosed k]
    (h : IsGroupTheoretical k C) :
    ∃ (G : Type u) (_ : Group G) (_ : Finite G) (ω : groupCohomology.mulCocycles₃ G kˣ),
      IsMoritaEquivalent k C (VecG k ω) := by
  obtain ⟨-, D, _, _, _, _, _, hP, hM⟩ := h
  obtain ⟨G, _, _, ω, hE⟩ := exists_isTensorEquivalent_vecG_of_isPointed (k := k) hP
  exact ⟨G, inferInstance, inferInstance, ω, hM.of_isTensorEquivalent hE⟩

variable {k C} in
/-- The unit object of a group-theoretical category is not a zero object. -/
theorem IsGroupTheoretical.id_unit_ne_zero (h : IsGroupTheoretical k C) : 𝟙 (𝟙_ C) ≠ 0 := by
  have := h.isFusion
  exact id_ne_zero_of_bijective_algebraMap (IsTensor.unit_end (k := k) (C := C))

end General

section Braided

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]

/-- A braided group-theoretical fusion category over an algebraically closed field is integral:
the Frobenius–Perron dimension of each of its objects is an integer. -/
theorem IsGroupTheoretical.isIntegral (h : IsGroupTheoretical k C) : IsIntegral k C := by
  obtain ⟨-, D, _, _, _, _, _, hP, hM⟩ := h
  exact hM.isIntegral_of_isPointed hP

/-- The Grothendieck ring of a braided group-theoretical fusion category over an algebraically
closed field has a ring homomorphism to the integers that is non-negative on the class of
every object. -/
theorem IsGroupTheoretical.exists_ringHom_nonneg (h : IsGroupTheoretical k C) :
    ∃ χ : GrothendieckRing C →+* ℤ, ∀ X : C, 0 ≤ χ (GrothendieckRing.mk X) := by
  obtain ⟨-, D, _, _, _, _, _, hP, hM⟩ := h
  exact hM.exists_ringHom_nonneg_of_isPointed hP

/-- A braided group-theoretical fusion category over an algebraically closed field has no
object `X` whose tensor square is the direct sum of the unit object and `X`: the dimension of
such an object would be the golden ratio. -/
theorem IsGroupTheoretical.isEmpty_tensor_self_iso (h : IsGroupTheoretical k C) (X : C)
    (b : Limits.BinaryBicone (𝟙_ C) X) (hb : b.IsBilimit) : IsEmpty (X ⊗ X ≅ b.pt) := by
  obtain ⟨-, D, _, _, _, _, _, hP, hM⟩ := h
  exact hM.isEmpty_tensor_self_iso_of_isPointed hP X b hb

/-- A braided fusion category over an algebraically closed field with the Ising fusion rules is
not group-theoretical: the dimension of the object whose tensor square is `𝟙 ⊕ δ` would be the
square root of two. -/
theorem not_isGroupTheoretical_of_isIsing (hI : IsIsing C) : ¬ IsGroupTheoretical k C := by
  rintro ⟨-, D, _, _, _, _, _, hP, hM⟩
  exact not_isMoritaEquivalent_of_isIsing hI hP hM

/-- Braided group-theoretical categories over an algebraically closed field have finite braid
group images: for every object `X` and every `n`, the braid group `B_n` acts on `X^{⊗n}`
through a finite group. -/
theorem IsGroupTheoretical.hasFiniteBraidGroupImages (h : IsGroupTheoretical k C) :
    PropertyF.HasFiniteBraidGroupImages C := by
  obtain ⟨-, D, _, _, _, _, _, hP, hM⟩ := h
  exact PointedCenter.hasFiniteBraidGroupImages_of_isMoritaEquivalent hP hM

end Braided

section Examples

variable (k : Type u) [Field k]

/-- Finite-dimensional vector spaces form a group-theoretical fusion category. -/
theorem isGroupTheoretical_fgModuleCat : IsGroupTheoretical k (FGModuleCat.{u} k) := by
  have := fgModuleCat_isFusion (k := k)
  exact isGroupTheoretical_of_isPointed k _ (isPointed_fgModuleCat k)

/-- The modules over the zero ring, a linear monoidal category in which every object is zero,
do not form a group-theoretical category. -/
theorem not_isGroupTheoretical_moduleCat_punit :
    ¬ IsGroupTheoretical k (ModuleCat.{u} PUnit.{u + 1}) := by
  intro h
  apply h.id_unit_ne_zero
  have : Subsingleton (𝟙_ (ModuleCat.{u} PUnit.{u + 1}) : ModuleCat.{u} PUnit.{u + 1}) :=
    Module.subsingleton PUnit.{u + 1} _
  ext
  exact Subsingleton.elim _ _

/-- Finite-dimensional rational vector spaces form a group-theoretical fusion category. -/
theorem isGroupTheoretical_fgModuleCat_rat : IsGroupTheoretical ℚ (FGModuleCat ℚ) :=
  isGroupTheoretical_fgModuleCat ℚ

end Examples

section VecG

variable {G : Type v} [Group G] [Finite G]

/-- For a finite group `G`, a field `k` and a 3-cocycle `ω`, the category `Vec_G^ω` of
`G`-graded vector spaces with associator twisted by `ω` is group-theoretical. -/
theorem isGroupTheoretical_vecG (k : Type u) [Field k] (ω : groupCohomology.mulCocycles₃ G kˣ) :
    IsGroupTheoretical k (VecG k ω) :=
  isGroupTheoretical_of_isPointed k _ (isPointed_vecG k ω)

end VecG

section Rep

/-- The finite-dimensional representations of a finite group `G` over a field in which the
order of `G` is invertible form a group-theoretical category: it is a fusion category, and it
is Morita equivalent to the pointed fusion category of `G`-graded vector spaces. -/
theorem isGroupTheoretical_fdRep (k : Type) [Field k] (G : Type) [Group G] [Finite G]
    [NeZero (Nat.card G : k)] : IsGroupTheoretical k (FDRep k G) :=
  ⟨fdRep_isFusion k G, VecG k (1 : groupCohomology.mulCocycles₃ G kˣ), inferInstance,
    inferInstance, inferInstance, inferInstance, VecG.isFusion, isPointed_vecG k 1,
    isMoritaEquivalent_fdRep_vecG k G⟩

/-- The complex representations of the symmetric group on three letters form a
group-theoretical category that is not pointed: it has a simple object of dimension two. So
being Morita equivalent to a pointed fusion category is weaker than being tensor equivalent to
one. -/
theorem isGroupTheoretical_fdRep_dihedralThree :
    IsGroupTheoretical ℂ (FDRep ℂ (DihedralGroup 3)) ∧ ¬ IsPointed (FDRep ℂ (DihedralGroup 3)) :=
  ⟨isGroupTheoretical_fdRep ℂ _, not_isPointed_fdRep_dihedralThree⟩

/-- Over a field of characteristic two the representations of the group of order two are not
group-theoretical, because they do not form a fusion category: the regular representation is
not semisimple. -/
theorem not_isGroupTheoretical_fdRep_cyclicTwo (k : Type) [Field k] [CharP k 2] :
    ¬ IsGroupTheoretical k (FDRep k (Multiplicative (ZMod 2))) :=
  fun h => swapPlane_not_exists_bicone_simple k
    (h.isFusion.toIsMultifusion.toIsSemisimple.isSemisimpleObject _).exists_bicone

/-- The condition that a group-theoretical category is fusion does not follow from the rest of
the definition: over a field of characteristic two the representations of the group of order
two are Morita equivalent to the pointed fusion category of vector spaces graded by this
group. -/
theorem isMoritaEquivalent_fdRep_cyclicTwo (k : Type) [Field k] :
    IsFusion k (VecG k (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) kˣ)) ∧
      IsPointed (VecG k (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) kˣ)) ∧
      IsMoritaEquivalent k (FDRep k (Multiplicative (ZMod 2)))
        (VecG k (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) kˣ)) :=
  ⟨VecG.isFusion, isPointed_vecG k 1, isMoritaEquivalent_fdRep_vecG k _⟩

end Rep

section Universes

universe v' u'

/-- The universes of the pointed category do not matter. Over an algebraically closed field
`k`, a fusion category `C` whose morphisms lie in the universe of `k` is group-theoretical as
soon as it is categorically Morita equivalent to a pointed fusion category `D` in any
universes: `D` is tensor equivalent to a category `Vec_G^ω`, and the finite group `G` has a
copy in the universe of the objects of `C`. -/
theorem isGroupTheoretical_of_isMoritaEquivalent_of_isPointed {k : Type v} [Field k]
    [IsAlgClosed k] {C : Type (u + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [IsFusion k C] {D : Type u'} [Category.{v'} D] [Preadditive D]
    [Linear k D] [MonoidalCategory D] [IsFusion k D] (hD : IsPointed D)
    (hM : IsMoritaEquivalent k C D) : IsGroupTheoretical k C := by
  obtain ⟨G', _, _, ω', hE⟩ := exists_isTensorEquivalent_vecG_of_isPointed (k := k) hD
  let e : Shrink.{u + 1} G' ≃* G' := Shrink.mulEquiv
  let ω : groupCohomology.mulCocycles₃ (Shrink.{u + 1} G') kˣ :=
    groupCohomology.mulCocycles₃.comap e.toMonoidHom ω'
  let φ : VecG.CocycleHom ω ω' := VecG.CocycleHom.ofComap e.toMonoidHom ω'
  have hfull : (VecG.pushforward φ).Full := VecG.pushforward_full φ e.injective
  have hess : (VecG.pushforward φ).EssSurj :=
    ⟨fun X => (VecG.essImage_pushforward_iff φ X).2 fun i => e.surjective (X.deg i)⟩
  have heq : (VecG.pushforward φ).IsEquivalence := { }
  have hE' : IsTensorEquivalent k (VecG k ω) (VecG k ω') :=
    ⟨VecG.pushforward φ, inferInstance, ⟨inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance⟩, heq⟩
  have : Finite (Shrink.{u + 1} G') := Finite.of_equiv G' e.symm.toEquiv
  exact ⟨inferInstance, VecG k ω, inferInstance, inferInstance, inferInstance, inferInstance,
    VecG.isFusion, isPointed_vecG k ω, hM.of_isTensorEquivalent (hE'.trans hE)⟩

end Universes

section Dual

universe v' u'

/-- Over an algebraically closed field of characteristic zero, a fusion category that is tensor
equivalent to the dual of `Vec_G^ω`, `G` a finite group, with respect to an indecomposable finite
semisimple module category is group-theoretical, in both conventions for the tensor product of
the dual: composition, and its opposite. -/
theorem isGroupTheoretical_of_isTensorEquivalent_dual {k : Type w} [Field k] [IsAlgClosed k]
    [CharZero k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] {G : Type} [Group G] [Finite G]
    (ω : groupCohomology.mulCocycles₃ G kˣ) (M : Type u') [Category.{v'} M] [Preadditive M]
    [Linear k M] [MonoidalLeftAction (VecG k ω) M] [IsModuleCategory k (VecG k ω) M]
    [IsFiniteAbelian k M] [IsSemisimple M] (hM : IsIndecomposableModuleCategory (VecG k ω) M)
    (e : IsTensorEquivalent k C (dualTensorCat k (VecG k ω) M) ∨
      IsTensorEquivalent k C (oppositeDualCat k (VecG k ω) M)) : IsGroupTheoretical k C :=
  e.elim (FurtherNotions.isGroupTheoretical_of_dual_vecG C ω M hM.1)
    (FurtherNotions.isGroupTheoretical_of_oppositeDual_vecG C ω M hM.1)

end Dual

section Fibonacci

open CategoryTheory.Limits FSymbol FSymbol.Fibonacci

/-- A Fibonacci category over an algebraically closed field, the fusion category with the two
simple objects `𝟙` and `τ` and `τ ⊗ τ ≅ 𝟙 ⊕ τ`, is not group-theoretical, whatever braiding
it is given. -/
theorem not_isGroupTheoretical_fib {k : Type v} [Field k] [IsAlgClosed k] (d : Datum k)
    [BraidedCategory (Fib d)] : ¬ IsGroupTheoretical k (Fib d) := by
  rintro ⟨-, D, _, _, _, _, _, hP, hM⟩
  exact not_isMoritaEquivalent_fib d hP hM

/-- The complex Fibonacci category, with its braiding, is a braided fusion category that is
not group-theoretical. -/
theorem not_isGroupTheoretical_fib_complex : ¬ IsGroupTheoretical ℂ (Fib complexDatum) :=
  not_isGroupTheoretical_fib complexDatum

end Fibonacci

end TensorCat
