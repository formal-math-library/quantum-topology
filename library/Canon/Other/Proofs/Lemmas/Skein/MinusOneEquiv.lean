import Canon.Other.Proofs.Skein.MinusOne
import Canon.Other.Proofs.Skein.SkeinModule.Lift

/-!
# The skein module at `A = -1` as a skein module over the complex numbers

Scalars of `ℤ[A, A⁻¹]` act through their values at `-1`, so the specialisation satisfies the
relations at `-1` and is the skein module over `ℂ` with parameter `-1`.
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct LaurentPolynomial

namespace Canon.SkeinModuleAtMinusOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : ManifoldOrientation I M}

/-- The variable of `ℤ[A, A⁻¹]` as a unit. -/
abbrev laurentUnit : ℤ[T;T⁻¹]ˣ := (LaurentPolynomial.isUnit_T 1).unit

theorem evalMinusOne_laurentVariable :
    Skein.evalMinusOne (laurentUnit : ℤ[T;T⁻¹]) = -1 := by
  simp [Skein.evalMinusOne, IsUnit.unit_spec]

theorem evalMinusOne_laurentVariable_inv :
    Skein.evalMinusOne ((laurentUnit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = -1 := by
  have h := congrArg Skein.evalMinusOne (Units.mul_inv laurentUnit)
  rw [map_mul, map_one, evalMinusOne_laurentVariable] at h
  linear_combination -h

/-- Scalars of `ℤ[A, A⁻¹]` act through their values at `A = -1`. -/
theorem one_tmul_smul (p : ℤ[T;T⁻¹]) (u : SkeinModule o ℤ[T;T⁻¹] laurentUnit) :
    letI := Skein.evalMinusOne.toAlgebra
    (1 : ℂ) ⊗ₜ[ℤ[T;T⁻¹]] (p • u) = Skein.evalMinusOne p • ((1 : ℂ) ⊗ₜ[ℤ[T;T⁻¹]] u) := by
  let _ := Skein.evalMinusOne.toAlgebra
  rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
  rfl

theorem mk_kauffmanTriple {L LA LB : FramedLink I M} (h : Skein.IsKauffmanTriple o L LA LB) :
    SkeinModuleAtMinusOne.mk o L + SkeinModuleAtMinusOne.mk o LA +
      SkeinModuleAtMinusOne.mk o LB = 0 := by
  let _ := Skein.evalMinusOne.toAlgebra
  suffices key : (1 : ℂ) ⊗ₜ[ℤ[T;T⁻¹]] SkeinModule.mk o ℤ[T;T⁻¹] laurentUnit L +
      (1 : ℂ) ⊗ₜ[ℤ[T;T⁻¹]] SkeinModule.mk o _ laurentUnit LA +
      (1 : ℂ) ⊗ₜ[ℤ[T;T⁻¹]] SkeinModule.mk o _ laurentUnit LB = 0 from key
  rw [SkeinModule.mk_kauffmanTriple h, TensorProduct.tmul_add, one_tmul_smul, one_tmul_smul,
    evalMinusOne_laurentVariable, evalMinusOne_laurentVariable_inv]
  simp only [neg_smul, one_smul]
  abel

theorem mk_trivialCircle {L L' : FramedLink I M} (h : Skein.IsTrivialCircleExtension o L L') :
    SkeinModuleAtMinusOne.mk o L' = (-2 : ℂ) • SkeinModuleAtMinusOne.mk o L := by
  let _ := Skein.evalMinusOne.toAlgebra
  show (1 : ℂ) ⊗ₜ[ℤ[T;T⁻¹]] _ = (-2 : ℂ) • ((1 : ℂ) ⊗ₜ[ℤ[T;T⁻¹]] _)
  rw [SkeinModule.mk_trivialCircleExtension h, one_tmul_smul, map_neg, map_add, map_pow,
    map_pow, evalMinusOne_laurentVariable, evalMinusOne_laurentVariable_inv]
  norm_num

/-- The specialisation agrees with the skein module over `ℂ` with parameter `-1`. -/
theorem exists_linearEquiv_skeinModule :
    ∃ e : SkeinModuleAtMinusOne o ≃ₗ[ℂ] SkeinModule o ℂ (-1),
      ∀ L, e (SkeinModuleAtMinusOne.mk o L) = SkeinModule.mk o ℂ (-1) L := by
  let _ := Skein.evalMinusOne.toAlgebra
  let S := SkeinModule o ℤ[T;T⁻¹] laurentUnit
  let _ : Module ℤ[T;T⁻¹] (SkeinModule o ℂ (-1)) := Module.compHom _ Skein.evalMinusOne
  have hsmul : ∀ (p : ℤ[T;T⁻¹]) (u : SkeinModule o ℂ (-1)), p • u = Skein.evalMinusOne p • u :=
    fun _ _ => rfl
  let f : S →ₗ[ℤ[T;T⁻¹]] SkeinModule o ℂ (-1) :=
    SkeinModule.lift (SkeinModule.mk o ℂ (-1))
      (fun L L' h => SkeinModule.mk_eq_mk_of_isIsotopic (.rel _ _ h))
      (fun L LA LB h => by
        rw [SkeinModule.mk_kauffmanTriple h]
        rw [hsmul (laurentUnit : ℤ[T;T⁻¹]), hsmul (↑laurentUnit⁻¹ : ℤ[T;T⁻¹]),
          evalMinusOne_laurentVariable, evalMinusOne_laurentVariable_inv]
        simp)
      (fun L L' h => by
        rw [SkeinModule.mk_trivialCircleExtension h]
        rw [hsmul, map_neg, map_add, map_pow, map_pow, evalMinusOne_laurentVariable,
          evalMinusOne_laurentVariable_inv]
        simp)
  have hf : ∀ L, f (SkeinModule.mk o ℤ[T;T⁻¹] laurentUnit L) =
      SkeinModule.mk o ℂ (-1) L := SkeinModule.lift_mk _ _ _ _
  have : IsScalarTower ℤ[T;T⁻¹] ℂ (SkeinModule o ℂ (-1)) :=
    ⟨fun p c u => mul_smul (Skein.evalMinusOne p) c u⟩
  let fwd : ℂ ⊗[ℤ[T;T⁻¹]] S →ₗ[ℂ] SkeinModule o ℂ (-1) := f.liftBaseChange ℂ
  let bwd : SkeinModule o ℂ (-1) →ₗ[ℂ] SkeinModuleAtMinusOne o :=
    SkeinModule.lift (SkeinModuleAtMinusOne.mk o)
      (fun L L' h => congrArg (fun u => (1 : ℂ) ⊗ₜ[ℤ[T;T⁻¹]] u)
        (SkeinModule.mk_eq_mk_of_isIsotopic (.rel _ _ h)))
      (fun L LA LB h => by
        have := mk_kauffmanTriple h
        rw [add_assoc, add_eq_zero_iff_eq_neg] at this
        rw [this]
        simp [neg_add_rev, add_comm])
      (fun L L' h => by rw [mk_trivialCircle h]; norm_num)
  have hbwd : ∀ L, bwd (SkeinModule.mk o ℂ (-1) L) = SkeinModuleAtMinusOne.mk o L :=
    SkeinModule.lift_mk _ _ _ _
  let fwd' : SkeinModuleAtMinusOne o →ₗ[ℂ] SkeinModule o ℂ (-1) := fwd
  have hfwd : ∀ L, fwd' (SkeinModuleAtMinusOne.mk o L) = SkeinModule.mk o ℂ (-1) L := fun L => by
    show f.liftBaseChange ℂ ((1 : ℂ) ⊗ₜ[ℤ[T;T⁻¹]] _) = _
    rw [LinearMap.liftBaseChange_tmul, one_smul, hf]
  refine ⟨LinearEquiv.ofLinearMap fwd' bwd (LinearMap.ext fun u => ?_) (LinearMap.ext fun u => ?_),
    hfwd⟩
  · induction u using SkeinModule.induction_on with
    | h0 => simp
    | hmk r L => simp [hbwd, hfwd]
    | hadd x y hx hy => simp only [map_add, hx, hy]
  · show bwd (fwd' u) = u
    induction u using TensorProduct.induction_on with
    | zero => exact (congrArg bwd (map_zero fwd')).trans (map_zero bwd)
    | add x y hx hy =>
      exact ((congrArg bwd (map_add fwd' x y)).trans (map_add bwd (fwd' x) (fwd' y))).trans
        (congrArg₂ (fun a b : SkeinModuleAtMinusOne o => a + b) hx hy)
    | tmul c s =>
      induction s using SkeinModule.induction_on with
      | h0 =>
        rw [TensorProduct.tmul_zero]
        exact (congrArg bwd (map_zero fwd')).trans (map_zero bwd)
      | hadd x y hx hy =>
        rw [TensorProduct.tmul_add]
        exact ((congrArg bwd (map_add fwd' _ _)).trans (map_add bwd _ _)).trans
          (congrArg₂ (fun a b : SkeinModuleAtMinusOne o => a + b) hx hy)
      | hmk p L =>
        have h₁ : f.liftBaseChange ℂ
            (c ⊗ₜ[ℤ[T;T⁻¹]] (p • SkeinModule.mk o ℤ[T;T⁻¹] laurentUnit L)) =
            (c * Skein.evalMinusOne p) • SkeinModule.mk o ℂ (-1) L := by
          rw [LinearMap.liftBaseChange_tmul, map_smul f p, hf, hsmul, smul_smul]
        have h₂ : c ⊗ₜ[ℤ[T;T⁻¹]] (p • SkeinModule.mk o ℤ[T;T⁻¹] laurentUnit L) =
            (c * Skein.evalMinusOne p) •
              ((1 : ℂ) ⊗ₜ[ℤ[T;T⁻¹]] SkeinModule.mk o ℤ[T;T⁻¹] laurentUnit L) := by
          rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          congr 1
          exact mul_comm _ _
        exact ((congrArg bwd h₁).trans ((map_smul bwd _ _).trans
          (congrArg ((c * Skein.evalMinusOne p) • ·) (hbwd L)))).trans h₂.symm

end Canon.SkeinModuleAtMinusOne
