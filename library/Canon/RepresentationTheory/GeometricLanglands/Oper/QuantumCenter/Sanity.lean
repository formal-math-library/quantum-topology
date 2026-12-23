import Canon.RepresentationTheory.GeometricLanglands.Oper.QuantumCenter
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.RingTheory.Ideal.Int

noncomputable section

open TensorProduct PowerSeries AlgebraicGeometry

namespace QuantumCenterSanity

/-- The affine line `Spec ℚ[t]` with its coordinate `t` and `∂ = d/dt` (BD §2.7.2, the étale
coordinate chart of a curve). -/
def lineCoord : CurveCoordinate ℚ (Polynomial ℚ) where
  coord := Polynomial.X
  deriv := Polynomial.derivative'
  deriv_coord := by simp
  eq_smul_deriv ξ := Polynomial.derivation_ext (by simp)

/-- The unit `D_U`-algebra `O_U` on the line, `∇ = d/dt`. -/
def unitDAlgebra : DAlgebra lineCoord (Polynomial ℚ) where
  conn := lineCoord.deriv
  conn_algebraMap _ := rfl

/-- The jet `D_U`-algebra `J(O_U) = (O)_U` on the line (BD (26)): the twist of `O = ℚ⟦X⟧` with its
tautological `Der O`-action, `ℚ[t] ⊗ ℚ⟦X⟧` with `∇ = d/dt ⊗ 1 - 1 ⊗ d/dX`. -/
def jetDAlgebra : DAlgebra lineCoord (Polynomial ℚ ⊗[ℚ] PowerSeries ℚ) :=
  DAlgebra.twist lineCoord (PowerSeries ℚ) LieHom.id

/-- A point `Spec ℚ` carries no curve coordinate: a curve chart is one-dimensional, not zero.
Catalogue: rt-con-sheafified-quantum-center-z-z-g. -/
theorem isEmpty_curveCoordinate_point : IsEmpty (CurveCoordinate ℚ ℚ) := by
  refine ⟨fun c => ?_⟩
  have h := c.deriv_coord
  rw [show c.coord = algebraMap ℚ ℚ c.coord from rfl, Derivation.map_algebraMap] at h
  exact zero_ne_one h

/-- The affine plane `Spec ℚ[x, y]` carries no curve coordinate: `∂_x, ∂_y` are not multiples of
one vector field.
Catalogue: rt-con-sheafified-quantum-center-z-z-g. -/
theorem isEmpty_curveCoordinate_plane : IsEmpty (CurveCoordinate ℚ (MvPolynomial (Fin 2) ℚ)) := by
  refine ⟨fun c => ?_⟩
  have h0 := c.eq_smul_deriv (MvPolynomial.pderiv 0)
  have h1 := c.eq_smul_deriv (MvPolynomial.pderiv 1)
  set f0 := MvPolynomial.pderiv 0 c.coord
  set f1 := MvPolynomial.pderiv 1 c.coord
  set a := c.deriv (MvPolynomial.X 0)
  set b := c.deriv (MvPolynomial.X 1)
  have e00 : (1 : MvPolynomial (Fin 2) ℚ) = f0 * a := by
    simpa [Derivation.smul_apply, MvPolynomial.pderiv_X] using
      congrArg (fun D => D (MvPolynomial.X 0)) h0
  have e01 : (0 : MvPolynomial (Fin 2) ℚ) = f0 * b := by
    simpa [Derivation.smul_apply, MvPolynomial.pderiv_X] using
      congrArg (fun D => D (MvPolynomial.X 1)) h0
  have e10 : (0 : MvPolynomial (Fin 2) ℚ) = f1 * a := by
    simpa [Derivation.smul_apply, MvPolynomial.pderiv_X] using
      congrArg (fun D => D (MvPolynomial.X 0)) h1
  have e11 : (1 : MvPolynomial (Fin 2) ℚ) = f1 * b := by
    simpa [Derivation.smul_apply, MvPolynomial.pderiv_X] using
      congrArg (fun D => D (MvPolynomial.X 1)) h1
  have : (1 : MvPolynomial (Fin 2) ℚ) = 0 := by
    linear_combination e00 + e11 - (1 - f0 * a) * e11 - f1 * a * e01
  exact one_ne_zero this

/-- The zero connection is not a `D_U`-algebra structure on `O_U = ℚ[t]`: a connection must
extend `d/dt`, and `d/dt` sends `t` to `1 ≠ 0`.
Catalogue: rt-con-sheafified-quantum-center-z-z-g. -/
theorem not_exists_dAlgebra_conn_eq_zero :
    ¬ ∃ D : DAlgebra lineCoord (Polynomial ℚ), D.conn = 0 := by
  rintro ⟨D, hD⟩
  have h := D.conn_algebraMap Polynomial.X
  rw [hD] at h
  simp [lineCoord] at h

/-- The Taylor jet `t ⊗ 1 + 1 ⊗ X` of the coordinate is horizontal in the twist of `O = ℚ⟦X⟧`
(the jet `D`-algebra `J(O_X) = O_X` of BD (26)): `L₋₁ = -∂_X` compensates `d/dt`.
Catalogue: rt-con-sheafified-quantum-center-z-z-g. -/
theorem twist_taylorJet_horizontal :
    (DAlgebra.twist lineCoord (PowerSeries ℚ) (LieHom.id)).conn
      (Polynomial.X ⊗ₜ 1 + 1 ⊗ₜ PowerSeries.X) = 0 := by
  simp [DAlgebra.twist, lineCoord]

/-- In the twist of `O`, the moving formal coordinate `1 ⊗ X` is not horizontal: `∇(1 ⊗ X) = -1`.
Catalogue: rt-con-sheafified-quantum-center-z-z-g. -/
theorem twist_coordinate_conn :
    (DAlgebra.twist lineCoord (PowerSeries ℚ) (LieHom.id)).conn (1 ⊗ₜ PowerSeries.X) = -1 := by
  simp [DAlgebra.twist, lineCoord, Algebra.TensorProduct.one_def]

/-- For the zero `Der O`-action the twist is the constant `D_U`-algebra: `∇(t ⊗ c) = 1 ⊗ c`.
Catalogue: rt-con-sheafified-quantum-center-z-z-g. -/
theorem twist_zero_conn (c : Polynomial ℚ) :
    (DAlgebra.twist lineCoord (Polynomial ℚ) 0).conn (Polynomial.X ⊗ₜ c) = 1 ⊗ₜ c := by
  simp [DAlgebra.twist, lineCoord]

/-- `H^∇(U, O_U) = ℚ`: the unit `D_U`-algebra has horizontal quotient the ground field.
Catalogue: rt-def-global-quantum-center-z. -/
theorem isHorizontalQuotient_unit :
    unitDAlgebra.IsHorizontalQuotient ℚ (Algebra.ofId (Polynomial ℚ) _) := by
  refine ⟨fun a => ?_, fun C _ _ φ _ => ⟨Algebra.ofId ℚ C, Subsingleton.elim _ _,
    fun _ _ => Subsingleton.elim _ _⟩⟩
  simp [unitDAlgebra, DAlgebra.twist, lineCoord, Algebra.TensorProduct.algebraMap_apply]

/-- `ℚ[y]` is not `H^∇(U, O_U)`: `y ↦ 0` and `y ↦ 1` give the same horizontal map `O_U → ℚ_U`,
so the factorisation is not unique.
Catalogue: rt-def-global-quantum-center-z. -/
theorem not_isHorizontalQuotient_unit_polynomial :
    ¬ unitDAlgebra.IsHorizontalQuotient (Polynomial ℚ) (Algebra.ofId (Polynomial ℚ) _) := by
  rintro ⟨-, h⟩
  obtain ⟨f, -, hf⟩ := h ℚ (Algebra.ofId (Polynomial ℚ) _) (fun a => by
    simp [unitDAlgebra, DAlgebra.twist, lineCoord, Algebra.TensorProduct.algebraMap_apply])
  have h0 := hf (Polynomial.aeval 0) (Subsingleton.elim _ _)
  have h1 := hf (Polynomial.aeval 1) (Subsingleton.elim _ _)
  have := congrArg (fun g : Polynomial ℚ →ₐ[ℚ] ℚ => g Polynomial.X) (h0.trans h1.symm)
  simp at this

/-- The point `x = (2)` of `Spec ℤ`. -/
def pointTwo : Ideal ℤ := Ideal.span {((2 : ℕ) : ℤ)}

instance pointTwo_isMaximal : pointTwo.IsMaximal := Int.ideal_span_isMaximal_of_prime 2

/-- The lattice `ℤ ⊆ ℚ`. -/
def latticeZ : Submodule ℤ ℚ := Submodule.span ℤ {1}

/-- `1/2 ∈ m(2, ℤ) = ℤ(2)`: twisting by the point allows a simple pole there.
Catalogue: rt-con-multiplication-map-m-x-bun-n-bun-n. -/
theorem half_mem_modificationAt :
    (1 / 2 : ℚ) ∈ Submodule.modificationAt pointTwo latticeZ := by
  simp only [Submodule.modificationAt, pointTwo, latticeZ, Submodule.mem_iInf,
    Submodule.mem_comap, LinearMap.lsmul_apply, Ideal.mem_span_singleton',
    Submodule.mem_span_singleton]
  rintro a ⟨b, rfl⟩
  exact ⟨b, by push_cast; ring⟩

/-- `1/4 ∉ m(2, ℤ)`: the pole at the point is at most simple.
Catalogue: rt-con-multiplication-map-m-x-bun-n-bun-n. -/
theorem quarter_not_mem_modificationAt :
    (1 / 4 : ℚ) ∉ Submodule.modificationAt pointTwo latticeZ := by
  simp only [Submodule.modificationAt, pointTwo, latticeZ, Submodule.mem_iInf,
    Submodule.mem_comap, LinearMap.lsmul_apply, Submodule.mem_span_singleton, not_forall]
  refine ⟨((2 : ℕ) : ℤ), ⟨1, one_smul _ _⟩, ?_⟩
  rintro ⟨b, hb⟩
  have hq : (b : ℚ) * 2 = 1 := by
    have h' : (b : ℚ) = 2 * (1 / 4) := by simpa [zsmul_eq_mul] using hb
    rw [h']; norm_num
  have hz : b * 2 = 1 := by exact_mod_cast hq
  omega

/-- `M ⊆ M(x)` for every lattice and every point.
Catalogue: rt-con-multiplication-map-m-x-bun-n-bun-n. -/
theorem le_modificationAt {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (𝔪 : Ideal R) [𝔪.IsMaximal] (M : Submodule R V) :
    M ≤ Submodule.modificationAt 𝔪 M := by
  intro v hv
  simp only [Submodule.modificationAt, Submodule.mem_iInf, Submodule.mem_comap,
    LinearMap.lsmul_apply]
  exact fun a _ => M.smul_mem a hv

/-- Rank 0: the zero bundle stays zero, `m((2), ⊥) = ⊥` for the zero lattice in `ℚ` over `ℤ`.
Catalogue: rt-con-multiplication-map-m-x-bun-n-bun-n. -/
theorem modificationAt_bot :
    Submodule.modificationAt pointTwo (⊥ : Submodule ℤ ℚ) = ⊥ := by
  ext v
  simp only [Submodule.modificationAt, Submodule.mem_iInf, Submodule.mem_comap,
    LinearMap.lsmul_apply, Submodule.mem_bot]
  refine ⟨fun h => ?_, fun h a _ => by rw [h, smul_zero]⟩
  have h2 := h ((2 : ℕ) : ℤ) (Ideal.subset_span rfl)
  rw [smul_eq_zero] at h2
  exact h2.resolve_left (by norm_num)

end QuantumCenterSanity
