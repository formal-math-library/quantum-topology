/-
Tests for the characters of the Grothendieck ring given by the S-matrix.
-/
import Canon.Lemmas.Grothendieck.SimpleClassBasis
import Canon.Lemmas.Links3.TensorCat.GrothendieckBasedRing
import Canon.Lemmas.TensorCat.IsModular
import Canon.Lemmas.TensorCat.VecG.CenterSMatrix
import Canon.Lemmas.TensorCat.VecG.CyclicThreeComplex
import Canon.Published3.BasedRing.FormalCodegree
import Canon.Published3.TensorCat.SMatrixCharacter
import Canon.TensorCat.Verlinde

/-!
# Tests for the characters of the Grothendieck ring given by the S-matrix

The value at the class of any object `A` is the trace of the double braiding of `X` with `A`, divided
by the dimension of `X`. The character of the unit object is the dimension; the restriction of every
character to the classes of simple objects is a fusion character, and its values are algebraic
integers. In a modular category different simple objects have different characters. In pointed
categories the characters are given by the double braiding.
-/

namespace Published3

namespace SMatrixCharacterSanity

universe w v u

open CategoryTheory MonoidalCategory TensorCat

section General

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- Value. The class of a simple object `Y` goes to `s_{X,Y} / dim X`. -/
theorem sMatrixCharacter_mk_out (h : IsPremodular k θ) (a b : SimpleClass C) :
    sMatrixCharacter h a (GrothendieckRing.mk b.out) =
      sMatrix k θ a b / ribbonScalarDim k θ a.out :=
  (existsUnique_sMatrixCharacter h a).choose_spec.1 b

/-- Uniqueness. No other ring homomorphism has these values. -/
theorem eq_sMatrixCharacter (h : IsPremodular k θ) (a : SimpleClass C)
    (χ : GrothendieckRing C →+* k) (hχ : ∀ b : SimpleClass C,
      χ (GrothendieckRing.mk b.out) = sMatrix k θ a b / ribbonScalarDim k θ a.out) :
    χ = sMatrixCharacter h a :=
  (existsUnique_sMatrixCharacter h a).choose_spec.2 χ hχ

/-- Value. The class of any object `A` goes to the trace of the double braiding of `X` with `A`,
divided by the dimension of `X`. -/
theorem sMatrixCharacter_mk [IsFusion k C] (h : IsPremodular k θ) (a : SimpleClass C) (A : C) :
    sMatrixCharacter h a (GrothendieckRing.mk A) =
      endScalar k (sPairing θ a.out A) / ribbonScalarDim k θ a.out := by
  have := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  rw [GrothendieckRing.mk_eq_sum_finrank_smul k A, endScalar_sPairing_eq_sum k θ a.out A,
    Finset.sum_div, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_zsmul, sMatrixCharacter_mk_out]
  simp [sMatrix, mul_div_assoc]

/-- Value. The character of the unit object is the dimension. -/
theorem sMatrixCharacter_unit [IsFusion k C] (h : IsPremodular k θ) (A : C) :
    sMatrixCharacter h (SimpleClass.unit k C) (GrothendieckRing.mk A) = ribbonScalarDim k θ A := by
  have := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  rw [GrothendieckRing.mk_eq_sum_finrank_smul k A, ribbonScalarDim_eq_sum k θ A, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_zsmul, sMatrixCharacter_mk_out, sMatrix_unit_left, ribbonScalarDim_unit_out k θ h.2.1]
  simp

/-- Link. On the classes of simple objects it is a fusion character. -/
theorem isFusionCharacter_sMatrixCharacter [IsFusion k C] [Fintype (SimpleClass C)]
    (h : IsPremodular k θ) (a : SimpleClass C) :
    IsFusionCharacter k fun b : SimpleClass C =>
      sMatrixCharacter h a (GrothendieckRing.mk b.out) := by
  refine ⟨?_, fun b c => ?_⟩
  · obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
    beta_reduce
    rw [GrothendieckRing.mk_eq_of_iso e, GrothendieckRing.mk_unit, map_one]
  · rw [← map_mul, GrothendieckRing.mk_out_mul_mk_out k, map_sum]
    simp

/-- Property. The quotients `s_{X,Y} / dim X` are algebraic integers. -/
theorem isIntegral_sMatrixCharacter (h : IsPremodular k θ) (a : SimpleClass C)
    (x : GrothendieckRing C) : IsIntegral ℤ (sMatrixCharacter h a x) := by
  have := h.1
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  obtain ⟨b, -⟩ := GrothendieckRing.exists_basis_simpleClass k (C := C)
  have := Module.Finite.of_basis b
  exact (Algebra.IsIntegral.isIntegral (R := ℤ) x).map (sMatrixCharacter h a).toIntAlgHom

/-- Property. In a modular category different classes of simple objects have different
characters. -/
theorem sMatrixCharacter_injective [IsFusion k C] (h : IsModular k θ) :
    Function.Injective (sMatrixCharacter h.1) := by
  classical
  have := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  intro a a' ha
  by_contra hne
  have hS (b : SimpleClass C) : sMatrix k θ a b / ribbonScalarDim k θ a.out =
      sMatrix k θ a' b / ribbonScalarDim k θ a'.out := by
    rw [← sMatrixCharacter_mk_out h.1, ← sMatrixCharacter_mk_out h.1, ha]
  have hli := (Matrix.linearIndependent_rows_of_det_ne_zero
    (h.det_sMatrix_ne_zero (k := k))).comp ![a, a'] (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm])
  have h0 := Fintype.linearIndependent_iff.1 hli
    ![(ribbonScalarDim k θ a.out)⁻¹, -(ribbonScalarDim k θ a'.out)⁻¹] (by
      ext b
      have := hS b
      simp only [Fin.sum_univ_two, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [div_eq_inv_mul, div_eq_inv_mul] at this
      rw [this]
      ring) 0
  exact inv_ne_zero (ribbonScalarDim_ne_zero k θ a.out) h0

/-- Property. In a modular category the character of `X` has the formal codegree
`dim(C) / dim(X)²`. -/
theorem formalCodegree_sMatrixCharacter [IsFusion k C] [Fintype (SimpleClass C)]
    (h : IsModular k θ) (a : SimpleClass C) :
    formalCodegree (GrothendieckRing.toBasedRing k C) (sMatrixCharacter h.1 a) =
      premodularDim k θ / ribbonScalarDim k θ a.out ^ 2 := by
  classical
  have h1 := congrFun₂ (h.sMatrix_mul_dualSMatrix k) a a
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h1
  rw [formalCodegree, ← h1, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [GrothendieckRing.toBasedRing_basis, GrothendieckRing.toBasedRing_basis,
    sMatrixCharacter_mk_out, sMatrixCharacter_mk_out, dualSMatrix_apply_eq_sMatrix,
    sMatrix_symm k θ (SimpleClass.dual k b), div_mul_div_comm, sq]
  rfl

end General

section Pointed

open groupCohomology

variable {k : Type u} [Field k] [IsAlgClosed k] {G : Type v} [CommGroup G]

/-- Value. In the vector spaces graded by a finite abelian group, with the braiding `c`, the
character of the line of degree `g` sends that of degree `h` to `c(g, h) c(h, g)`. -/
theorem sMatrixCharacter_vecG (ζ : mulAbelianCocycles₃ G kˣ)
    (hζ : IsPremodular k (VecG.twist ζ)) (g h : G) :
    sMatrixCharacter hζ (VecG.simpleClassEquiv k (mulAbelianCocycles₃.toCocycle ζ) g)
      (GrothendieckRing.mk
        (VecG.simpleClassEquiv k (mulAbelianCocycles₃.toCocycle ζ) h).out) =
      ζ.1.2 g h * ζ.1.2 h g := by
  rw [sMatrixCharacter_mk_out, ribbonScalarDim, VecG.endScalar_ribbonDim_twist_out, div_one]
  exact VecG.endScalar_sPairing_twist_out ζ g h

/-- Value. In the category of the group of order three with the braiding `ω ^ (x y)`, where `ω` is a
primitive cube root of unity, the character of the object of degree `1` has the value `ω ^ 2` at
that object. -/
theorem sMatrixCharacter_three :
    sMatrixCharacter VecG.isModular_cyclicThreeComplex.1 (VecG.classThreeComplex (.ofAdd 1))
      (GrothendieckRing.mk (VecG.classThreeComplex (.ofAdd 1)).out) =
      (VecG.cubeRootUnit : ℂ) ^ 2 := by
  rw [sMatrixCharacter_mk_out, VecG.sMatrix_cyclicThreeComplex, VecG.classThreeComplex,
    ribbonScalarDim, VecG.endScalar_ribbonDim_twist_out, div_one]
  rfl

end Pointed

end SMatrixCharacterSanity

end Published3
