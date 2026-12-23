/-
Proof that the global dimension of a fusion category is a totally positive algebraic integer of
the real cyclotomic subfield.
-/
import Canon.TensorCat.GlobalDim.TotallyPositive.Statements
import Canon.Lemmas.SphericalCover.Fusion
import Canon.Lemmas.NumberTheory.MinpolyRoots
import Canon.Lemmas.TensorCat.GlobalDimPositive

/-!
# The global dimension is a totally positive cyclotomic integer: proof

The theorem `TensorCat.globalDim_mem_maxCyclotomicReal_proved` is assembled from four results on
a fusion category `C` over an algebraically closed field of characteristic zero, none of which
uses a pivotal structure on `C`:

* the global dimension is the sum of the products `d₊ d₋` for any isomorphisms of the simple
  objects with their double duals (`TensorCat.globalDim_eq_sum_squaredNormOf`);
* each product is a root of a monic integer polynomial whose complex roots are nonnegative
  real numbers (`TensorCat.exists_monic_aeval_squaredNormOf_out`) and is not zero, which gives
  integrality and total positivity of the sum (`TensorCat.isTotallyPositive_globalDim`);
* the global dimension lies in the maximal cyclotomic subfield
  (`TensorCat.SphericalCover.globalDim_mem_maxCyclotomic`), through the spherical cover of `C`
  and the modularity of the Drinfeld centre of a spherical fusion category;
* a totally positive element of the maximal cyclotomic subfield is fixed by complex
  conjugation (`cyclotomicConj.apply_eq_self_of_conj_eq`).
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

/-- The global dimension of a fusion category over an algebraically closed field of
characteristic zero lies in the real subfield of the maximal cyclotomic subfield, is an
algebraic integer, is totally positive, and is the sum of the squared norms computed with any
isomorphisms of the simple objects with their double duals.

Route: the source deduces the statement from [ENO, Remark 3.1], the passage from a fusion
category to a spherical one, its pivotalization, and [ENO, Corollary 8.53], cyclotomic
integrality of dimensions in a pivotal fusion category. Remark 3.1 is replaced by the spherical
cover `TensorCat.SphericalCover`: it is a spherical fusion category
(`TensorCat.SphericalCover.isFusion`) of twice the global dimension
(`TensorCat.SphericalCover.globalDim_eq_two_mul`). Corollary 8.53 is replaced by
`TensorCat.SphericalCover.globalDim_mem_maxCyclotomic`: the dimension of a spherical fusion
category is a Gauss sum of its Drinfeld centre, which is modular (Müger;
`TensorCat.DrinfeldCenter.gaussSum_pivotalTwist_one`,
`TensorCat.DrinfeldCenter.isModular_pivotalTwist`), and the Gauss sums of a pre-modular category
are cyclotomic (`TensorCat.IsPremodular.gaussSum_mem_maxCyclotomic`). Departures: the objects of
the cover are the two-sided duals on which the two traces agree, not the pairs of an object and
an isomorphism with its double dual whose square is the canonical isomorphism with the fourth
dual, which is not constructed; cyclotomicity is proved for the sum and not for each squared
norm; integrality and total positivity (`TensorCat.isTotallyPositive_globalDim`) come from
`TensorCat.exists_monic_aeval_squaredNormOf_out`, each squared norm being a nonzero root of a
monic integer polynomial whose complex roots are nonnegative real numbers, and
`MinpolyRoots.forall_root_add`; independence of the isomorphisms is
`TensorCat.globalDim_eq_sum_squaredNormOf`; an element of the maximal cyclotomic subfield that
is totally positive is fixed by complex conjugation by
`cyclotomicConj.apply_eq_self_of_conj_eq`. -/
theorem globalDim_mem_maxCyclotomicReal_proved (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [RightRigidCategory C] [IsFusion k C] :
    globalDim k C ∈ maxCyclotomicReal k ∧ IsIntegral ℤ (globalDim k C) ∧
      IsTotallyPositiveB (globalDim k C) ∧
      ∀ ψ : ∀ a : SimpleClass C, a.out ≅ ((a.out)ᘁ)ᘁ,
        ∑ᶠ a : SimpleClass C, squaredNormOf k (ψ a) = globalDim k C := by
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hsimple : Simple (𝟙_ C) := IsFusion.simple_unit k C
  -- integrality: each scalar `d₊ d₋` is a root of a monic integer polynomial
  have hint : IsIntegral ℤ (globalDim k C) := by
    let ψ₀ : ∀ a : SimpleClass C, a.out ≅ ((a.outᘁ : C)ᘁ : C) := fun a =>
      (nonempty_iso_rightDual_rightDual k a.out).some
    rw [globalDim_eq_sum_squaredNormOf k C ψ₀]
    refine IsIntegral.sum _ fun a _ => ?_
    obtain ⟨P, hP, hroot, -⟩ := exists_monic_aeval_squaredNormOf_out k C ψ₀ a
    exact ⟨P, hP, hroot⟩
  have hpos : IsTotallyPositiveB (globalDim k C) := isTotallyPositive_globalDim k C
  -- the global dimension is cyclotomic, and real since it is totally positive
  have hmem : globalDim k C ∈ maxCyclotomic k := SphericalCover.globalDim_mem_maxCyclotomic k
  refine ⟨?_, hint, hpos, fun ψ => ?_⟩
  · obtain ⟨ι⟩ := maxCyclotomic.nonempty_ringHom_complex (k := k)
    unfold maxCyclotomicReal
    rw [Subfield.mem_map]
    refine ⟨⟨globalDim k C, hmem⟩, ?_, rfl⟩
    change cyclotomicConj k ⟨globalDim k C, hmem⟩ = ⟨globalDim k C, hmem⟩
    refine cyclotomicConj.apply_eq_self_of_conj_eq ι ?_
    obtain ⟨r, -, hr⟩ := hpos _ (MinpolyRoots.aeval_apply_minpoly_coe ι ⟨globalDim k C, hmem⟩)
    rw [hr, Complex.conj_ofReal]
  · rw [finsum_eq_sum_of_fintype]
    exact (globalDim_eq_sum_squaredNormOf k C ψ).symm

end TensorCat
