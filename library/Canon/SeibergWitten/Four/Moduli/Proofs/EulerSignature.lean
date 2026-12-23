/-
Euler characteristic and signature of a closed connected oriented four-manifold.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.Bridge.Proofs.Manifold.PoincareDualMap
import Canon.Lemmas.Manifold.ClosedTopBetti
import Canon.Lemmas.SingularCohomology.KroneckerOne
import Canon.Lemmas.SingularHomology.EulerUnion
import Canon.Manifold.ClosedSignature
import Canon.Manifold.Diagonalisation.Proofs.RealForm
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic

/-!
# Euler characteristic and signature in dimension four

For a closed connected oriented four-manifold with Betti numbers `bᵢ` and `b⁺` the largest
dimension of a subspace on which the real intersection form is positive, Poincaré duality gives
`χ = 2 - 2 b₁ + b₂` and `σ = 2 b⁺ - b₂`.  So `χ + σ = 2 (1 - b₁ + b⁺)`, the number that the form
part of the linearised Seiberg–Witten equations contributes to the dimension of the moduli space.

## Main results

* `BordismB.ClosedOrientedManifold.eulerCharacteristic_four`
* `BordismB.ClosedOrientedManifold.signature_four`
* `BordismB.ClosedOrientedManifold.eulerCharacteristic_add_signature`
-/

open AlgebraicTopology Module
open scoped Manifold ContDiff

noncomputable section

namespace BordismB.ClosedOrientedManifold

/-- The dual of a finitely generated abelian group has the rank of the group. -/
theorem finrank_dual_int (H : Type) [AddCommGroup H] [inst : Module ℤ H] [Module.Finite ℤ H] :
    finrank ℤ (H →ₗ[ℤ] ℤ) = finrank ℤ H := by
  obtain rfl : inst = AddCommGroup.toIntModule H := Subsingleton.elim _ _
  set T := Submodule.torsion ℤ H
  have hsurj : Function.Surjective T.mkQ.dualMap := fun f => by
    refine ⟨T.liftQ f fun x hx => LinearMap.mem_ker.2 ?_, LinearMap.ext fun x => rfl⟩
    obtain ⟨r, hr⟩ := (Submodule.mem_torsion_iff x).1 hx
    have h := congrArg f hr
    rw [show r • x = (r : ℤ) • x from rfl, map_smul, map_zero, smul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_left (nonZeroDivisors.ne_zero r.2)
  let e := (Module.Free.chooseBasis ℤ (H ⧸ T)).toDualEquiv.trans (LinearEquiv.ofBijective _
    ⟨LinearMap.dualMap_injective_of_surjective T.mkQ_surjective, hsurj⟩)
  rw [← finrank_quotient_eq_of_le_torsion (le_refl T)]
  exact e.finrank_eq.symm


variable (M : ClosedOrientedManifold (2 + 2))

/-- The first integral cohomology has the rank of the first homology. -/
theorem finrank_cohomology_one :
    finrank ℤ (singularCohomologyB ℤ M.carrier ℤ 1) = (bettiNumber 1 M.carrier).toNat := by
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_compactSpace (𝓡 (2 + 2)) M.carrier
  have := hN.1 1
  have hbij : Function.Bijective (singularCohomologyB.kronecker ℤ M.carrier ℤ 1) := by
    refine ⟨singularCohomologyB.kronecker_one_injective ℤ M.carrier ℤ, fun ψ => ?_⟩
    obtain ⟨φ, hφ⟩ := exists_singularCocycleEval_eq ψ
    exact ⟨Submodule.Quotient.mk φ, hφ⟩
  rw [(LinearEquiv.ofBijective _ hbij).finrank_eq, toNat_bettiNumber]
  exact finrank_dual_int _

/-- Poincaré duality between degrees one and three. -/
theorem toNat_bettiNumber_three :
    (bettiNumber 3 M.carrier).toNat = (bettiNumber 1 M.carrier).toNat := by
  rw [← finrank_cohomology_one, toNat_bettiNumber]
  exact (LinearEquiv.ofBijective _
    (bijective_poincareDualMap (q := 2) (p := 0) (show ClosedOrientedManifold (2 + 1 + (0 + 1))
      from M))).finrank_eq.symm

/-- The second Betti number is the rank of the second cohomology modulo torsion. -/
theorem toNat_bettiNumber_two :
    (bettiNumber 2 M.carrier).toNat = finrank ℤ (singularCohomologyB ℤ M.carrier ℤ 2 ⧸
      Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ 2)) := by
  rw [finrank_quotient_eq_of_le_torsion le_rfl, toNat_bettiNumber]
  exact (LinearEquiv.ofBijective _ (bijective_poincareDualMap (q := 1) (p := 1) M)).finrank_eq.symm

/-- **The Euler characteristic**: `χ = 2 - 2 b₁ + b₂`. -/
theorem eulerCharacteristic_four [ConnectedSpace M.carrier] :
    eulerCharacteristic M.carrier =
      2 - 2 * ((bettiNumber 1 M.carrier).toNat : ℤ) + ((bettiNumber 2 M.carrier).toNat : ℤ) := by
  have : IsManifold (𝓡 (2 + 2)) 1 M.carrier := IsManifold.of_le (n := ∞) (by simp)
  have : LocallyPathConnectedSpace M.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin (2 + 2))) M.carrier
  have : PathConnectedSpace M.carrier := PathConnectedSpace.of_locallyPathConnectedSpace
  rw [eulerCharacteristic_eq_sum_range 5 fun n hn =>
      Manifold.bettiNumber_eq_zero_of_dim_lt 3 M.carrier (show 3 + 1 < n by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, bettiNumber_zero_of_pathConnectedSpace,
    toNat_bettiNumber_three,
    Manifold.bettiNumber_dim_eq_one (d := 3) (M := M.carrier) M.orientation]
  simp
  ring

variable {M} {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ M.carrier ℝ 2)}

/-- The real cup product pairing has the dimension `b₂`, is symmetric and has trivial kernel. -/
theorem real_cupPairing_properties (hβ : M.IsCupPairing ℝ β) :
    FiniteDimensional ℝ (singularCohomologyB ℝ M.carrier ℝ 2) ∧
      finrank ℝ (singularCohomologyB ℝ M.carrier ℝ 2) = (bettiNumber 2 M.carrier).toNat ∧
      (∀ x y, β x y = β y x) ∧ LinearMap.ker β = ⊥ := by
  obtain ⟨Q, hQ, -⟩ := existsUnique_intersectionForm M
  have := finite_cohomology_mod_torsion M
  have := free_cohomology_mod_torsion M
  set b := Module.finBasis ℤ (singularCohomologyB ℤ M.carrier ℤ 2 ⧸
    Submodule.torsion ℤ (singularCohomologyB ℤ M.carrier ℤ 2))
  obtain ⟨B, hB⟩ := exists_basis_real_cupPairing hQ hβ b
  have hsymm : ∀ x y, β x y = β y x := fun x y =>
    LinearMap.congr_fun (LinearMap.congr_fun (B.ext fun i => B.ext fun j => by
      rw [show β.flip (B i) (B j) = β (B j) (B i) from rfl, hB, hB, intersectionForm_comm hQ] :
        β = β.flip) x) y
  refine ⟨Module.Finite.of_basis B, ?_, hsymm, ?_⟩
  · rw [finrank_real_eq hQ, toNat_bettiNumber_two]
  · have hdet : IsUnit (LinearMap.BilinForm.toMatrix b Q).det := by
      have hM : LinearMap.toMatrix b b.dualBasis
          (LinearEquiv.ofBijective Q (intersectionForm_bijective hQ)).toLinearMap =
            LinearMap.BilinForm.toMatrix b Q := by
        ext i j
        rw [LinearMap.toMatrix_apply, Basis.dualBasis_repr, LinearMap.BilinForm.toMatrix_apply]
        exact intersectionForm_comm hQ (b j) (b i)
      rw [← hM]
      exact LinearEquiv.isUnit_det _ b b.dualBasis
    have hm : LinearMap.BilinForm.toMatrix B β =
        (LinearMap.BilinForm.toMatrix b Q).map (Int.castRingHom ℝ) := by
      ext i j
      rw [Matrix.map_apply, LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.toMatrix_apply,
        hB]
      rfl
    refine LinearMap.BilinForm.Nondegenerate.ker_eq_bot
      ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero B).2 ?_)
    rw [hm, show ((LinearMap.BilinForm.toMatrix b Q).map (Int.castRingHom ℝ)).det =
      ((LinearMap.BilinForm.toMatrix b Q).det : ℝ) from
        ((Int.castRingHom ℝ).map_det _).symm]
    exact Int.cast_ne_zero.2 hdet.ne_zero

/-- A quadratic form that gives the cup squares on a fundamental cycle, on the cohomology relative
to the empty boundary, is equivalent to the real cup product pairing. -/
theorem equivalent_toQuadraticMap (hβ : M.IsCupPairing ℝ β)
    {z : singularChain M.carrier (2 * 1 + 2 * 1)} (hz : Manifold.IsFundamentalCycle M.orientation z)
    {R : QuadraticForm ℝ (relativeCohomology ℝ M.carrier ℝ ((𝓡 (2 + 2)).boundary M.carrier) (2 * 1))}
    (hR : ∀ φ : relativeCocycles ℝ M.carrier ℝ ((𝓡 (2 + 2)).boundary M.carrier) (2 * 1),
      R (Submodule.Quotient.mk φ) = Finsupp.linearCombination ℤ
        (cochainCup (LinearMap.mul ℝ ℝ) (2 * 1) (2 * 1) φ.1 φ.1) z) :
    QuadraticMap.Equivalent R β.toQuadraticMap := by
  have hb : (𝓡 (2 + 2)).boundary M.carrier = (∅ : Set M.carrier) :=
    ModelWithCorners.Boundaryless.boundary_eq_empty
  have hle : relativeCocycles ℝ M.carrier ℝ ((𝓡 (2 + 2)).boundary M.carrier) 2 ≤
      singularCocyclesB ℝ M.carrier ℝ 2 := fun _ h => h.2
  have hge : singularCocyclesB ℝ M.carrier ℝ 2 ≤
      relativeCocycles ℝ M.carrier ℝ ((𝓡 (2 + 2)).boundary M.carrier) 2 := fun φ hφ => by
    refine ⟨?_, hφ⟩
    rw [hb]
    exact LinearMap.mem_ker.2 (singularCochainMap_restrict_empty ℝ 2 φ)
  have hmap : ((relativeCoboundaries ℝ M.carrier ℝ ((𝓡 (2 + 2)).boundary M.carrier) 2).submoduleOf
      (relativeCocycles ℝ M.carrier ℝ ((𝓡 (2 + 2)).boundary M.carrier) 2)).map
        (LinearEquiv.ofEq _ _ (le_antisymm hle hge)).toLinearMap =
      (singularCoboundariesB ℝ M.carrier ℝ 2).submoduleOf
        (singularCocyclesB ℝ M.carrier ℝ 2) := by
    ext φ
    rw [Submodule.map_equiv_eq_comap_symm]
    refine ⟨fun ⟨χ, _, hχ⟩ => ⟨χ, hχ⟩, fun h => ?_⟩
    obtain ⟨χ, hχ⟩ := mem_singularCoboundaries_succ.mp h
    refine ⟨χ, ?_, hχ⟩
    rw [hb]
    exact LinearMap.mem_ker.2 (singularCochainMap_restrict_empty ℝ 1 χ)
  refine ⟨{ Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ (le_antisymm hle hge)) hmap with
    map_app' := fun c => ?_ }⟩
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact (IsCupPairing.apply_mk_mk (k := 2) hβ hz ⟨φ.1, hle φ.2⟩ ⟨φ.1, hle φ.2⟩).trans
    (hR φ).symm

/-- **The signature**: `σ = 2 b⁺ - b₂`. -/
theorem signature_four (hβ : M.IsCupPairing ℝ β) :
    Manifold.signature 1 M.orientation =
      2 * (sigPos β.toQuadraticMap : ℤ) - ((bettiNumber 2 M.carrier).toNat : ℤ) := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin (2 + 2))) = 2 * 1 + 2 * 1 :=
    finrank_euclideanSpace_fin
  have hs : Manifold.IsSignature 1 M.orientation (Manifold.signature 1 M.orientation) := by
    rw [Manifold.signature, dif_pos hE]
    exact Exists.choose_spec _
  obtain ⟨z, R, hz, hR, hsig⟩ := Manifold.isSignature_iff_exists_sigPos_sub_sigNeg.1 hs
  obtain ⟨hfin, hdim, hsymm, hker⟩ := real_cupPairing_properties hβ
  have heq := equivalent_toQuadraticMap hβ hz hR
  have hrad : finrank ℝ β.toQuadraticMap.radical = 0 := by
    rw [QuadraticMap.radical_eq_ker_polarBilin]
    have hp : β.toQuadraticMap.polarBilin = (2 : ℝ) • β := by
      ext x y
      rw [LinearMap.BilinMap.polarBilin_toQuadraticMap]
      simp [hsymm y x]
      ring
    rw [hp, LinearMap.ker_smul _ _ two_ne_zero, hker, finrank_bot]
  have hsum := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := β.toQuadraticMap)
  rw [hrad, hdim] at hsum
  rw [hsig, heq.sigPos_eq, heq.sigNeg_eq, ← hsum]
  push_cast
  ring

/-- **`χ + σ = 2 (1 - b₁ + b⁺)`** for a closed connected oriented four-manifold. -/
theorem eulerCharacteristic_add_signature [ConnectedSpace M.carrier] (hβ : M.IsCupPairing ℝ β) :
    eulerCharacteristic M.carrier + Manifold.signature 1 M.orientation =
      2 * (1 - ((bettiNumber 1 M.carrier).toNat : ℤ) + (sigPos β.toQuadraticMap : ℤ)) := by
  rw [eulerCharacteristic_four, signature_four hβ]
  ring

end BordismB.ClosedOrientedManifold
