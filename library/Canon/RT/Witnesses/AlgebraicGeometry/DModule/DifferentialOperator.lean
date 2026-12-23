import Canon.AlgebraicGeometry.DModule.DifferentialOperator
import Mathlib.Algebra.MvPolynomial.PDeriv

noncomputable section

open MvPolynomial

namespace RT.Witnesses.AlgebraicGeometry.DModule.DifferentialOperator

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]

/-- The bracket of two multiples of one vector field: `[aD, bD] = (a D(b) - b D(a)) D`. -/
theorem lie_smul_smul (D : Derivation k R R) (a b : R) :
    ⁅a • D, b • D⁆ = (a * D b - b * D a) • D := by
  ext x
  simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_eq_mul, Derivation.leibniz]
  ring

/-- The rank-one foliation `T(F) = R · D` spanned by a single vector field `D`. -/
def spanFoliation (D : Derivation k R R) : Algebra.Foliation k R where
  tangent := Submodule.span R {D}
  lie_mem {ξ η} hξ hη := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hξ
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hη
    rw [lie_smul_smul]
    exact Submodule.mem_span_singleton.2 ⟨_, rfl⟩

/-- The foliation of the plane `𝔸²_ℚ` by horizontal lines: `T(F) = ℚ[x, y] · ∂/∂x`.
See more: Simpson, *Moduli of representations of the fundamental group I*, p. 86, prose.
Catalogue: rt-def-sheaf-differential-operators-along-foliation-connections-alo. -/
def horizontalFoliation : Algebra.Foliation ℚ (MvPolynomial (Fin 2) ℚ) :=
  spanFoliation (pderiv 0)

/-- `∂/∂x` is tangent to the horizontal foliation. -/
theorem pderiv_zero_mem_horizontalFoliation : pderiv 0 ∈ horizontalFoliation.tangent :=
  Submodule.subset_span rfl

/-- `∂/∂y` is not tangent to the horizontal foliation: `T(F) ≠ T(𝔸²)`. -/
theorem pderiv_one_not_mem_horizontalFoliation : pderiv 1 ∉ horizontalFoliation.tangent := by
  intro h
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
  have := congrArg (fun D : Derivation ℚ (MvPolynomial (Fin 2) ℚ) _ => D (X 1)) ha
  simp [pderiv_X] at this

/-- The connection `∇_ξ e = ξ(e) + ξ(a) e` along the leaves of any foliation on `O_X`: the twist of
the trivial connection by the leafwise exact one-form `d_F a`. -/
def twistedConnection (F : Algebra.Foliation k R) (a : R) : F.Connection R where
  nabla ξ := (ξ.1 : R →ₗ[k] R) + LinearMap.mulLeft k (ξ.1 a)
  nabla_add ξ η e := by
    simp only [LinearMap.add_apply, Submodule.coe_add, Derivation.coe_add_linearMap,
      Derivation.add_apply, LinearMap.mulLeft_apply]
    ring
  nabla_smul c ξ e := by
    simp only [LinearMap.add_apply, Submodule.coe_smul, Derivation.smul_apply, smul_eq_mul,
      Derivation.coeFn_coe, LinearMap.mulLeft_apply]
    ring
  leibniz ξ c e := by
    simp only [LinearMap.add_apply, Derivation.coeFn_coe, LinearMap.mulLeft_apply, smul_eq_mul,
      Derivation.leibniz]
    ring
  flat ξ η ζ h := by
    ext e
    simp only [h, LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply,
      Derivation.coeFn_coe, LinearMap.mulLeft_apply, Derivation.commutator_apply, map_add,
      Derivation.leibniz, smul_eq_mul]
    ring

/-- The integrable connection `∇_{∂/∂x} = ∂/∂x + y` on `O_{𝔸²}` along the leaves of the horizontal
foliation (`∇_ξ = ξ + ξ(xy)`); its leafwise flat sections are `exp(-xy)`.
See more: Simpson, *Moduli of representations of the fundamental group I*, p. 86, prose.
Catalogue: rt-def-sheaf-differential-operators-along-foliation-connections-alo. -/
def horizontalConnection : horizontalFoliation.Connection (MvPolynomial (Fin 2) ℚ) :=
  twistedConnection horizontalFoliation (X 0 * X 1)

/-- `∇_{∂/∂x} e = ∂e/∂x + y e`: the connection differentiates only along the leaves. -/
theorem horizontalConnection_nabla_pderiv (e : MvPolynomial (Fin 2) ℚ) :
    horizontalConnection.nabla ⟨pderiv 0, pderiv_zero_mem_horizontalFoliation⟩ e =
      pderiv 0 e + X 1 * e := by
  simp [horizontalConnection, twistedConnection, pderiv_X]

/-- The connection is not the trivial one: `∇_{∂/∂x} 1 = y ≠ 0`. -/
theorem horizontalConnection_nabla_one :
    horizontalConnection.nabla ⟨pderiv 0, pderiv_zero_mem_horizontalFoliation⟩ 1 ≠ 0 := by
  rw [horizontalConnection_nabla_pderiv]
  simp

end RT.Witnesses.AlgebraicGeometry.DModule.DifferentialOperator
