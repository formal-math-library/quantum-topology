import Canon.Skein.Cluster.FockGoncharov.Mutation
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra


noncomputable section

namespace ClusterEnsemble.LatticeSeed

open AlgebraicGeometry CategoryTheory MonObj

variable {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ] (s : LatticeSeed I Λ)


theorem aMutation_exchange {K : Type*} [CommRing K] (k : I) (hk : k ∉ s.frozen)
    (a : s.quasidualLattice →+ Additive Kˣ)
    (ha : IsUnit (((s.toSeed.aPlus k (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul : Kˣ) : K) +
      ((s.toSeed.aMinus k (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul : Kˣ) : K))) :
    ((a (s.quasidualBasis k)).toMul : K) *
      ((s.aMutation k hk a ha ((s.mutate k hk).quasidualBasis k)).toMul : K) =
      ((s.toSeed.aPlus k (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul : Kˣ) : K) +
        ((s.toSeed.aMinus k (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul : Kˣ) : K) := by
  simp only [aMutation, LinearMap.toAddMonoidHom_coe, Module.Basis.constr_basis, if_pos,
    toMul_ofMul, Units.val_mul, IsUnit.unit_spec, Units.mul_inv_cancel_left]

theorem aMutation_natural {K K' : Type*} [CommRing K] [CommRing K'] (f : K →+* K') (k : I)
    (hk : k ∉ s.frozen) (a : s.quasidualLattice →+ Additive Kˣ)
    (ha : IsUnit (((s.toSeed.aPlus k (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul : Kˣ) : K) +
      ((s.toSeed.aMinus k (Seed.integral_row hk) fun j => (a (s.quasidualBasis j)).toMul : Kˣ) : K)))
    (ha' : IsUnit (((s.toSeed.aPlus k (Seed.integral_row hk) fun j =>
        ((MonoidHom.toAdditive (Units.map (f : K →* K'))).comp a (s.quasidualBasis j)).toMul :
          K'ˣ) : K') +
      ((s.toSeed.aMinus k (Seed.integral_row hk) fun j =>
        ((MonoidHom.toAdditive (Units.map (f : K →* K'))).comp a (s.quasidualBasis j)).toMul :
          K'ˣ) : K'))) :
    (MonoidHom.toAdditive (Units.map (f : K →* K'))).comp (s.aMutation k hk a ha) =
      s.aMutation k hk ((MonoidHom.toAdditive (Units.map (f : K →* K'))).comp a) ha' := by
  refine AddMonoidHom.toIntLinearMap_injective
    ((s.mutate k hk).quasidualBasis.ext fun i => ?_)
  simp only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.comp_apply, aMutation,
    LinearMap.toAddMonoidHom_coe, Module.Basis.constr_basis]
  split_ifs
  · apply Additive.toMul.injective
    apply Units.ext
    simp [Seed.aPlus, Seed.aMinus, map_prod, map_pow]
  · rfl


theorem xTorus_points_natural {K K' : Type} [CommRing K] [CommRing K'] (f : K →+* K')
    (x : Λ →+ Additive Kˣ) :
    Spec.map (CommRingCat.ofHom f) ≫ (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.lift ℤ K Λ
        ((Units.coeHom K).comp (AddMonoidHom.toMultiplicativeLeft x))).toRingHom) :
        Spec (CommRingCat.of K) ⟶ s.xTorus) =
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.lift ℤ K' Λ ((Units.coeHom K').comp
        (AddMonoidHom.toMultiplicativeLeft
          ((MonoidHom.toAdditive (Units.map (f : K →* K'))).comp x)))).toRingHom) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  refine AddMonoidAlgebra.ringHom_ext' (RingHom.ext_int _ _) (MonoidHom.ext fun v => ?_)
  simp [AddMonoidAlgebra.of_apply]

omit [DecidableEq I] in
theorem xTorus_groupLaw :
    μ[s.xTorus.asOver (Spec (.of ℤ))].left =
      (pullbackSpecIso ℤ (AddMonoidAlgebra ℤ Λ) (AddMonoidAlgebra ℤ Λ)).hom ≫
        Spec.map (CommRingCat.ofHom (Bialgebra.comulAlgHom ℤ (AddMonoidAlgebra ℤ Λ))) ∧
    (∀ v : Λ, Bialgebra.comulAlgHom ℤ (AddMonoidAlgebra ℤ Λ) (AddMonoidAlgebra.single v 1) =
      AddMonoidAlgebra.single v 1 ⊗ₜ[ℤ] AddMonoidAlgebra.single v 1) ∧
    η[s.xTorus.asOver (Spec (.of ℤ))].left =
      Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom ℤ (AddMonoidAlgebra ℤ Λ))) ∧
    ∀ v : Λ, Bialgebra.counitAlgHom ℤ (AddMonoidAlgebra ℤ Λ) (AddMonoidAlgebra.single v 1) = 1 :=
  ⟨mul_spec_asOver_spec_left, fun v => by simp, one_spec_asOver_spec_left, fun v => by simp⟩

omit [DecidableEq I] in
theorem poissonBracket_single (v w : Λ) :
    s.poissonBracket (AddMonoidAlgebra.single v 1) (AddMonoidAlgebra.single w 1) =
      s.form v w • (AddMonoidAlgebra.single v 1 * AddMonoidAlgebra.single w 1) := by
  have hv : (AddMonoidAlgebra.single v 1 : AddMonoidAlgebra ℚ Λ) =
      AddMonoidAlgebra.basis Λ ℚ v := rfl
  have hw : (AddMonoidAlgebra.single w 1 : AddMonoidAlgebra ℚ Λ) =
      AddMonoidAlgebra.basis Λ ℚ w := rfl
  rw [hv, hw, poissonBracket, Module.Basis.constr_basis, Module.Basis.constr_basis,
    AddMonoidAlgebra.basis_apply, AddMonoidAlgebra.basis_apply, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.smul_single', _root_.mul_one, _root_.mul_one]

omit [DecidableEq I] in
theorem xTorus_baseChange_rat :
    Nonempty (Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℚ)))
        (Spec.map (CommRingCat.ofHom (algebraMap ℤ (AddMonoidAlgebra ℤ Λ))) :
          s.xTorus ⟶ Spec (.of ℤ)) ≅
      Spec (.of (AddMonoidAlgebra ℚ Λ))) :=
  ⟨pullbackSpecIso ℤ ℚ (AddMonoidAlgebra ℤ Λ) ≪≫ Scheme.Spec.mapIso
    (RingEquiv.toCommRingCatIso
      (AddMonoidAlgebra.scalarTensorEquiv ℤ ℚ (M := Λ)).symm.toRingEquiv).op⟩

end ClusterEnsemble.LatticeSeed
