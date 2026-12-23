import Canon.Other.Proofs.Skein.SkeinModule.Lift
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Change of coefficients in the skein module

The skein relations are defined over the ring of coefficients, so the skein module over an
algebra is the skein module over the ring with its scalars extended.
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct

namespace Canon.SkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : ManifoldOrientation I M}

variable {R : Type*} [CommRing R] {R' : Type*} [CommRing R'] [Algebra R R'] {A : Rˣ} {A' : R'ˣ}

/-- A ring homomorphism that sends the parameter to the parameter sends its inverse to the
inverse. -/
lemma algebraMap_inv_unit (hA : algebraMap R R' A = A') :
    algebraMap R R' (↑A⁻¹ : R) = (↑A'⁻¹ : R') := by
  rw [← Units.inv_unique (u₁ := Units.map (algebraMap R R').toMonoidHom A) (u₂ := A') hA]
  rfl

variable (o) in
/-- Extension of scalars: for an algebra whose parameter is the image of the parameter of the
ring, the tensor product of the algebra with the skein module is the skein module over the
algebra, the class of a link corresponding to the class of the same link. -/
theorem exists_baseChange_equiv (hA : algebraMap R R' A = A') :
    ∃ e : R' ⊗[R] SkeinModule o R A ≃ₗ[R'] SkeinModule o R' A',
      ∀ L, e (1 ⊗ₜ mk o R A L) = mk o R' A' L := by
  have hA' : algebraMap R R' (↑A⁻¹ : R) = (↑A'⁻¹ : R') := algebraMap_inv_unit hA
  let f : SkeinModule o R A →ₗ[R] SkeinModule o R' A' :=
    lift (mk o R' A') (fun L L' h => mk_eq_mk_of_isIsotopic (.rel _ _ h))
      (fun L LA LB h => by
        rw [mk_kauffmanTriple h, ← hA, ← hA', algebraMap_smul, algebraMap_smul])
      (fun L L' h => by
        rw [mk_trivialCircleExtension h, ← hA, ← hA', ← map_pow, ← map_pow, ← map_add, ← map_neg,
          algebraMap_smul])
  let g : SkeinModule o R' A' →ₗ[R'] R' ⊗[R] SkeinModule o R A :=
    lift (fun L => 1 ⊗ₜ mk o R A L)
      (fun L L' h => by simp only [mk_eq_mk_of_isIsotopic (.rel _ _ h)])
      (fun L LA LB h => by
        simp only [mk_kauffmanTriple h, TensorProduct.tmul_add, TensorProduct.tmul_smul, ← hA,
          ← hA', algebraMap_smul])
      (fun L L' h => by
        simp only [mk_trivialCircleExtension h, TensorProduct.tmul_smul, ← hA, ← hA', ← map_pow,
          ← map_add, ← map_neg, algebraMap_smul])
  have hfg : ∀ L, (f.liftBaseChange R') (g (mk o R' A' L)) = mk o R' A' L := fun L => by
    simp [f, g, lift_mk]
  have hgf : (g.comp (f.liftBaseChange R')) = LinearMap.id := by
    apply (LinearMap.liftBaseChangeEquiv R').symm.injective
    refine hom_ext fun L => ?_
    simp [f, g, lift_mk]
  refine ⟨LinearEquiv.ofLinearMap (f.liftBaseChange R') g (hom_ext hfg) hgf, fun L => ?_⟩
  simp [f, lift_mk]

end Canon.SkeinModule
