/-
Tests for dual bases of the multiplicity spaces of a spherical fusion category.
-/
import Canon.Lemmas.Links3.StateSum.FusionBases
import Canon.Published3.StateSum.FusionBases
import Canon.TensorCat.SemisimpleSpherical

/-!
# Tests for dual bases of multiplicity spaces

* A spherical category has dual bases for all of its objects exactly when it is non-degenerate.
* Every morphism from `S l` to `S i ⊗ S j` is expanded by traces.
* The composite of two dual basis vectors at a simple object is the inverse of its dimension; in a
  pointed category this is the product of their scalars.
-/

namespace Published3.FusionBasesSanity

open CategoryTheory MonoidalCategory TensorCat

universe w w' v u

section General

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {ι : Type w'} {S : ι → C}

/-- The coefficients of a morphism in the basis of `Hom(S l, S i ⊗ S j)` are traces. -/
theorem sum_trace_smul (B : FusionBases k S) (i j l : ι) (f : S l ⟶ S i ⊗ S j) :
    ∑ x, StateSum.sphericalTrace k (S l) (f ≫ B.basis i j l x) • B.dualBasis i j l x = f := by
  have h (x) : StateSum.sphericalTrace k (S l) (f ≫ B.basis i j l x) =
      (B.dualBasis i j l).repr f x := by
    conv_lhs => rw [← (B.dualBasis i j l).sum_repr f, Preadditive.sum_comp, map_sum]
    simp_rw [Linear.smul_comp, map_smul, B.trace_comp, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp
  simp_rw [h]
  exact (B.dualBasis i j l).sum_repr f

/-- **Simple objects.**  If the endomorphisms of `S l` are scalars then two members of the dual
bases compose to the identity of `S l` over its dimension, or to zero. -/
theorem dim_smul_comp (B : FusionBases k S) (i j l : ι) (hl : IsSimpleObject k (S l)) (x y) :
    StateSum.sphericalTrace k (S l) (𝟙 _) • (B.dualBasis i j l y ≫ B.basis i j l x) =
      if x = y then 𝟙 (S l) else 0 := by
  obtain ⟨c, hc⟩ := hl.2 (B.dualBasis i j l y ≫ B.basis i j l x)
  replace hc : B.dualBasis i j l y ≫ B.basis i j l x = c • 𝟙 (S l) :=
    hc.symm.trans (Algebra.algebraMap_eq_smul_one c)
  have h := B.trace_comp i j l x y
  rw [hc, map_smul, smul_eq_mul, mul_comm] at h
  rw [hc, smul_smul, h]
  split_ifs <;> simp

/-- In a non-degenerate category there are dual bases for every family of objects. -/
theorem nonempty (hC : IsNonDegenerate C) (S : ι → C) : Nonempty (FusionBases k S) := by
  have : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsAdditiveSpherical.finite_hom
  choose b hb using fun i j l => exists_trace_dualBasis hC (Module.finBasis k (S l ⟶ S i ⊗ S j))
  exact ⟨⟨b, fun i j l => Module.finBasis k (S l ⟶ S i ⊗ S j), hb⟩⟩

/-- A category with dual bases for all of its objects is non-degenerate. -/
theorem isNonDegenerate (B : FusionBases k (id : C → C)) : IsNonDegenerate C := by
  have key {X Y : C} (f : X ⟶ Y)
      (hf : ∀ g : Y ⟶ X, StateSum.sphericalTrace k X (f ≫ g) = 0) : f = 0 := by
    have h (x) : StateSum.sphericalTrace k X
        ((f ≫ (ρ_ Y).inv) ≫ (B.basis Y (𝟙_ C) X x : Y ⊗ 𝟙_ C ⟶ X)) = 0 := by
      rw [Category.assoc]
      exact hf _
    have h' : f ≫ (ρ_ Y).inv = 0 := (sum_trace_smul B Y (𝟙_ C) X (f ≫ (ρ_ Y).inv)).symm.trans
      (Finset.sum_eq_zero fun x _ => (congrArg (· • _) (h x)).trans (zero_smul _ _))
    rw [← cancel_mono (ρ_ Y).inv, h', Limits.zero_comp]
  intro X Y
  refine ⟨fun f hf => key f fun g => (StateSum.sphericalTrace_eq_zero_iff k _).2 (hf g),
    fun g hg => key g fun f => ?_⟩
  rw [StateSum.sphericalTrace_comp_comm]
  exact (StateSum.sphericalTrace_eq_zero_iff k _).2 (hg f)

end General

/-- **Pointed categories.**  In the pointed category of an abelian group a morphism is a scalar, and
the scalars of two dual basis vectors have the inverse of the dimension of `l` as their product. -/
theorem scalar_mul_scalar {G k : Type u} [AddCommGroup G] [Field k] (χ : Bicharacter G k)
    [PivotalCategoryB (Pointed χ)] [IsAdditiveSpherical k (Pointed χ)]
    (B : FusionBases k (id : Pointed χ → Pointed χ)) (i j l : Pointed χ) (x) :
    StateSum.sphericalTrace k l (𝟙 l) *
      (Pointed.scalar (B.dualBasis i j l x) * Pointed.scalar (B.basis i j l x)) = 1 := by
  have h := (B.trace_comp i j l x x).trans (if_pos rfl)
  rw [Pointed.sphericalTrace_eq_scalar_mul] at h ⊢
  rwa [Pointed.scalar_id, mul_one]

end Published3.FusionBasesSanity
