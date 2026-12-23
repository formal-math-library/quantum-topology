import Canon.RepresentationTheory.GeometricLanglands.KacMoody.WakimotoCritical

universe u v w

open scoped TensorProduct

noncomputable section

namespace Module

variable {U M Z : Type*} [Ring U] [AddCommGroup M] [Module U M] [CommRing Z]

/-- Base change along `Z → Z/0 = Z` changes nothing: `M → M ⊗_Z Z` is injective.
Catalogue: rt-con-base-changed-modules-reg-mw0-reg. -/
theorem injective_mkQ_centralBaseChange_bot (ζ : Z →+* Module.End U M) :
    Function.Injective (Submodule.mkQ _ : M →ₗ[U] CentralBaseChange ζ ⊥) := by
  rw [← LinearMap.ker_eq_bot, Submodule.ker_mkQ, centralIdealSubmodule, Submodule.span_eq_bot]
  rintro _ ⟨i, hi, m', rfl⟩
  rw [(Submodule.mem_bot Z).1 hi, map_zero, LinearMap.zero_apply]

/-- Base change to the zero ring `Z/Z` kills every module.
Catalogue: rt-con-base-changed-modules-reg-mw0-reg. -/
theorem subsingleton_centralBaseChange_top (ζ : Z →+* Module.End U M) :
    Subsingleton (CentralBaseChange ζ ⊤) := by
  refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun m _ ↦ ?_)
  exact Submodule.subset_span ⟨1, Submodule.mem_top, m, by rw [map_one, Module.End.one_apply]⟩

/-- The fibre at `0` of the regular `ℚ[x]`-module, `ℚ[x] ⊗_{ℚ[x]} ℚ[x]/(x)`: the class
of `1` is non-zero and the class of `x` is zero.
Catalogue: rt-con-base-changed-modules-reg-mw0-reg. -/
theorem centralBaseChange_polynomial_X :
    (Submodule.Quotient.mk 1 : CentralBaseChange
        (algebraMap (Polynomial ℚ) (Module.End (Polynomial ℚ) (Polynomial ℚ)))
        (Ideal.span {Polynomial.X})) ≠ 0 ∧
    (Submodule.Quotient.mk Polynomial.X : CentralBaseChange
        (algebraMap (Polynomial ℚ) (Module.End (Polynomial ℚ) (Polynomial ℚ)))
        (Ideal.span {Polynomial.X})) = 0 := by
  constructor
  · rw [Ne, Submodule.Quotient.mk_eq_zero]
    intro h
    have hle : centralIdealSubmodule
        (algebraMap (Polynomial ℚ) (Module.End (Polynomial ℚ) (Polynomial ℚ)))
        (Ideal.span {Polynomial.X}) ≤ Ideal.span {Polynomial.X} := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, hi, m', rfl⟩
      rw [Module.algebraMap_end_apply, smul_eq_mul]
      exact Ideal.mul_mem_right _ _ hi
    exact Polynomial.not_isUnit_X (Ideal.span_singleton_eq_top.1
      ((Ideal.eq_top_iff_one _).2 (hle h)))
  · rw [Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨Polynomial.X, Ideal.subset_span rfl, 1, by
      rw [Module.algebraMap_end_apply, smul_eq_mul, mul_one]⟩

end Module

namespace AlgebraicGeometry

/-- `d² = 0`: `Sp̃^DG_u` is a DG algebra.
Catalogue: rt-def-thickened-dg-springer-fiber-sp-dg-nilpotent-oper-s-residue. -/
theorem thickenedDGSpringerFiber_apply_apply {k ι : Type*} [CommRing k] (B : Type*) [CommRing B]
    [Algebra (MvPolynomial ι k) B] (u : ι → k) (x : ExteriorAlgebra B (ι →₀ B)) :
    thickenedDGSpringerFiber B u (thickenedDGSpringerFiber B u x) = 0 :=
  CliffordAlgebra.contractLeft_contractLeft _ _

/-- The Koszul equations: `d(eᵢ) = π^*(xᵢ) - uᵢ`, the equations of the fibre over `u`.
Catalogue: rt-def-thickened-dg-springer-fiber-sp-dg-nilpotent-oper-s-residue. -/
theorem thickenedDGSpringerFiber_ι_single {k ι : Type*} [CommRing k] (B : Type*) [CommRing B]
    [Algebra (MvPolynomial ι k) B] (u : ι → k) (i : ι) :
    thickenedDGSpringerFiber B u (ExteriorAlgebra.ι B (Finsupp.single i 1)) =
      algebraMap B _ (algebraMap (MvPolynomial ι k) B
        (MvPolynomial.X i - MvPolynomial.C (u i))) := by
  simp only [thickenedDGSpringerFiber, ExteriorAlgebra.ι, CliffordAlgebra.contractLeft_ι,
    springerKoszulForm, Finsupp.linearCombination_single, one_smul]

/-- The point `0 ∈ 𝔸¹` as an algebra over `O_{𝔸¹} = ℚ[x]`. -/
abbrev originAlgebra : Algebra (MvPolynomial (Fin 1) ℚ) ℚ :=
  (MvPolynomial.eval fun _ ↦ (0 : ℚ)).toAlgebra

attribute [local instance] originAlgebra

/-- The DG fibre of `{0} → 𝔸¹` over `u = 1 ∉ {0}` is acyclic: `1` is a boundary.
Catalogue: rt-def-thickened-dg-springer-fiber-sp-dg-nilpotent-oper-s-residue. -/
theorem thickenedDGSpringerFiber_origin_one :
    ∃ y, thickenedDGSpringerFiber ℚ (fun _ : Fin 1 ↦ (1 : ℚ)) y = 1 := by
  refine ⟨-ExteriorAlgebra.ι ℚ (Finsupp.single 0 1), ?_⟩
  rw [map_neg, thickenedDGSpringerFiber_ι_single, RingHom.algebraMap_toAlgebra]
  simp only [map_sub, MvPolynomial.eval_X, zero_sub, map_neg, map_one, neg_neg]

/-- The DG fibre of `{0} → 𝔸¹` over `u = 0` is not the reduced point: `e₀` is a cycle
that is not a boundary (`H₁ = Tor₁^{ℚ[x]}(ℚ, ℚ) ≠ 0`).
Catalogue: rt-def-thickened-dg-springer-fiber-sp-dg-nilpotent-oper-s-residue. -/
theorem thickenedDGSpringerFiber_origin_zero :
    thickenedDGSpringerFiber ℚ (fun _ : Fin 1 ↦ (0 : ℚ))
        (ExteriorAlgebra.ι ℚ (Finsupp.single 0 1)) = 0 ∧
      ExteriorAlgebra.ι ℚ (Finsupp.single 0 1) ∉
        LinearMap.range (thickenedDGSpringerFiber ℚ (fun _ : Fin 1 ↦ (0 : ℚ))) := by
  have h0 : springerKoszulForm ℚ (fun _ : Fin 1 ↦ (0 : ℚ)) = 0 := by
    ext i
    simp only [springerKoszulForm, LinearMap.coe_comp, Function.comp_apply,
      Finsupp.lsingle_apply, Finsupp.linearCombination_single, RingHom.algebraMap_toAlgebra,
      map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_zero, smul_zero,
      LinearMap.zero_apply]
  have hd : thickenedDGSpringerFiber ℚ (fun _ : Fin 1 ↦ (0 : ℚ)) = 0 := by
    rw [thickenedDGSpringerFiber, h0, map_zero]
  refine ⟨by rw [hd, LinearMap.zero_apply], ?_⟩
  rw [hd, LinearMap.range_zero, Submodule.mem_bot, ← map_zero (ExteriorAlgebra.ι ℚ),
    ExteriorAlgebra.ι_inj]
  exact Finsupp.single_ne_zero.2 one_ne_zero

end AlgebraicGeometry

