import Canon.RingTheory.ClusterAlgebra.QuantumSeed.Transvection

/-!
# Values of quantum torus transvections on monomials

An automorphism of the quantum torus is determined by its values on monomials, because these form
a basis. Here we compute those values for `transvectionAlgEquiv`. Two consequences follow: its
underlying linear map is `transvectionMap`, and its inverse is obtained by switching the sign.
-/

noncomputable section

namespace LinearMap.BilinForm
namespace QuantumTorus

variable {K M : Type*} [CommRing K] [AddCommGroup M]
  (q : Kˣ) (B : LinearMap.BilinForm ℤ M)
  (skew : ∀ x y, B y x = -B x y) (v : M)

/-- On the monomial with exponent `m`, the transvection along `v` with sign `s` subtracts from the
exponent the multiple of `v` given by `s` times the pairing degree of `m` along `v`. -/
theorem transvectionAlgEquiv_monomial (m : M) (s : ℤˣ) :
    transvectionAlgEquiv q B skew v s (monomial K q B m)
      = monomial K q B
          (m - ((s : ℤ) * B.pairingDegree v m) • v) := by
  simp [transvectionAlgEquiv, map, monomial]

/-- As a linear map, the transvection automorphism is `transvectionMap`. -/
theorem transvectionAlgEquiv_toLinearMap (hv : B v ≠ 0) (s : ℤˣ) :
    (transvectionAlgEquiv q B skew v s).toLinearMap
      = transvectionMap q B v hv s := by
  apply (basis q B).ext
  intro m
  have hm : basis q B m = monomial K q B m := by rw [basis, Module.Basis.mk_apply]
  rw [transvectionMap, Module.Basis.constr_basis, hm]
  exact transvectionAlgEquiv_monomial q B skew v m s

/-- Reversing the sign of a transvection, with the vector unchanged, gives its inverse. -/
theorem transvectionAlgEquiv_symm (s : ℤˣ) :
    (transvectionAlgEquiv q B skew v s).symm
      = transvectionAlgEquiv q B skew v (-s) := by
  have self_zero : B v v = 0 := by
    have h := skew v v
    linarith
  -- It is enough to check on monomials that the two automorphisms cancel.
  have cancel :
      (transvectionAlgEquiv q B skew v s).toLinearMap ∘ₗ
        (transvectionAlgEquiv q B skew v (-s)).toLinearMap = LinearMap.id := by
    apply (basis q B).ext
    intro m
    have hm : basis q B m = monomial K q B m := by rw [basis, Module.Basis.mk_apply]
    rw [hm]
    change transvectionAlgEquiv q B skew v s
        (transvectionAlgEquiv q B skew v (-s) (monomial K q B m)) = monomial K q B m
    simp [transvectionAlgEquiv_monomial, LinearMap.BilinForm.pairingDegree, self_zero]
  refine AlgEquiv.ext fun z => ?_
  rw [AlgEquiv.symm_apply_eq]
  exact (DFunLike.congr_fun cancel z).symm

end QuantumTorus
end LinearMap.BilinForm
