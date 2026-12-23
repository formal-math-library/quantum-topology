/-
Dimensions and reduction along the circle of a theory with the Verlinde numbers.
-/
import Canon.Lemmas.Bordism.BentCylinderTrace
import Canon.Lemmas.Bordism.CircleReductionValue
import Canon.Lemmas.Verlinde.CircleAlgebras
import Canon.Lemmas.Verlinde.KacPeterson
import Canon.Verlinde.ChernSimons.Proofs.Assembly
import Canon.Verlinde.ChernSimons.Statements

/-!
# A theory with the Verlinde numbers on products with the circle

If the numbers of the closed bordisms that are products of surfaces with the circle are the
Verlinde numbers for weight zero, and have the same absolute values for every weight, then the
dimensions of the spaces of surfaces are the Verlinde numbers and the reduction along the circle
is the Verlinde theory.

## Main results

* `Verlinde.finrank_eq_number`: the dimensions.
* `Verlinde.exists_circleReduction`: the reduction along the circle.
* `Verlinde.nonempty_linearEquiv_stateSpace_of_number`: the spaces are the state spaces of the
  category.
-/

open QuantumGroup CategoryTheory MonoidalCategory BordismB Module
open scoped Manifold ContDiff TensorProduct

namespace Verlinde

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (k : ℕ)
  {V : ExtendedSurface → Type} [∀ S, AddCommGroup (V S)] [∀ S, Module ℂ (V S)]
  (Z : ExtendedTQFTB V)

/-- If the numbers of the products with the circle have the absolute values of the Verlinde
numbers, the dimensions of the spaces of surfaces are the Verlinde numbers. -/
theorem finrank_eq_number
    (hZ : ∀ (g : ℕ) (X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) (T : Type)
      [TopologicalSpace T], Surface.IsOfType T g 0 0 →
      Nonempty (X.toBordismB.carrier ≃ₜ T × Circle) →
      ‖Z.unit (Z.map X (Z.unit.symm 1))‖ = ‖number C k g‖)
    {g : ℕ} {S : ExtendedSurface} (hS : Surface.IsOfType S.surface.carrier g 0 0) :
    (finrank ℂ (V S) : ℂ) = number C k g := by
  obtain ⟨X, hX, hv⟩ := Z.exists_closed_prod_circle_eq_finrank S
  have h := hZ g X S.surface.carrier hS hX
  obtain ⟨r, hr, he⟩ : ∃ r : ℝ, 0 ≤ r ∧ number C k g = r := by
    refine ⟨∑ σ : {σ // σ ∈ levelWeights C k}, projectorTrace C k σ *
      ((projectorTrace C k σ)⁻¹) ^ g, Finset.sum_nonneg fun σ _ => ?_, ?_⟩
    · exact mul_nonneg (LevelWeights.projectorTrace_pos C k σ.2).le
        (pow_nonneg (inv_nonneg.2 (LevelWeights.projectorTrace_pos C k σ.2).le) g)
    · rw [LevelWeights.number_eq_sum]
      push_cast
      rfl
  rw [hv, he, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hr] at h
  rw [he, ← h, Complex.ofReal_natCast]

variable {s : ℂˣ} [BraidedCategory (Tilting.quantumGroupCategory C (s ^ C.index))]
  [RightRigidCategory (Tilting.quantumGroupCategory C (s ^ C.index))]
  {θ : 𝟭 (Tilting.quantumGroupCategory C (s ^ C.index)) ≅
    𝟭 (Tilting.quantumGroupCategory C (s ^ C.index))}

/-- If the numbers of the products with the circle of weight zero are the Verlinde numbers, a
reduction along the circle is the Verlinde theory, whose value on the circle is also the
complexified Grothendieck ring. -/
theorem exists_circleReduction (hC : C.IsSimple)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.lacingNumber * (k + C.dualCoxeterNumber) * C.index)))
    (hθ : Tilting.quantumGroupCategory.IsRMatrixRibbon C s θ) (hmod : TensorCat.IsModular ℂ θ)
    (hZ : ∀ (g : ℕ) (X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) (T : Type)
      [TopologicalSpace T], X.weight = 0 → Surface.IsOfType T g 0 0 →
      Nonempty (X.toBordismB.carrier ≃ₜ T × Circle) →
      Z.unit (Z.map X (Z.unit.symm 1)) = number C k g) :
    ∃ R : TQFT 1 (ModuleCat.{0} ℂ), Z.IsCircleReduction R ∧ IsVerlindeTheory C k R ∧
      ∃ γ : ℂ ⊗[ℤ] TensorCat.GrothendieckRing
          (Tilting.quantumGroupCategory C (s ^ C.index)) ≃ₗ[ℂ] R.obj circle,
        γ (1 ⊗ₜ 1) = R.circleUnit 1 ∧
        (∀ a b : TensorCat.GrothendieckRing (Tilting.quantumGroupCategory C (s ^ C.index)),
          γ (1 ⊗ₜ (a * b)) = R.circleMul (γ (1 ⊗ₜ a) ⊗ₜ γ (1 ⊗ₜ b))) ∧
        ∀ X : Tilting.quantumGroupCategory C (s ^ C.index),
          R.circleCounit (γ (1 ⊗ₜ TensorCat.GrothendieckRing.mk X)) =
            (finrank ℂ (𝟙_ (Tilting.quantumGroupCategory C (s ^ C.index)) ⟶ X) : ℂ) :=
  ⟨Z.circleReductionTQFT, Z.isCircleReduction_circleReductionTQFT,
    isVerlindeTheory_and_exists_grothendieckRing_linearEquiv C k hC hs hθ hmod _ fun g => by
      obtain ⟨X, T, _, hw, hT, hX, hv⟩ := Z.exists_closed_eq_circleCounit_handle_pow g
      exact hv.trans (hZ g X T hw hT hX)⟩

variable {C k}

/-- A finite-dimensional space whose dimension is the Verlinde number of genus `g` is isomorphic
to the state space of genus `g` of the category of the quantum group. -/
theorem nonempty_linearEquiv_stateSpace_of_number
    [Limits.HasFiniteBiproducts (Tilting.quantumGroupCategory C (s ^ C.index))]
    [Finite (TensorCat.SimpleClass (Tilting.quantumGroupCategory C (s ^ C.index)))]
    (hC : C.IsSimple)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.lacingNumber * (k + C.dualCoxeterNumber) * C.index)))
    (hθ : Tilting.quantumGroupCategory.IsRMatrixRibbon C s θ) (hmod : TensorCat.IsModular ℂ θ)
    {w : ℝ} (hw : (w : ℂ) = TensorCat.premodularDim ℂ θ) (g : ℕ) {W : Type}
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W] (hW : (finrank ℂ W : ℂ) = number C k g) :
    Nonempty (W ≃ₗ[ℂ] ReshetikhinTuraev.stateSpace ℂ
      (Tilting.quantumGroupCategory C (s ^ C.index)) g) := by
  classical
  let _ := Fintype.ofFinite
    (TensorCat.SimpleClass (Tilting.quantumGroupCategory C (s ^ C.index)))
  have := hmod.1.1
  obtain ⟨e, hd, -⟩ := exists_equiv_sMatrix_eq C hC k hs hθ
  have hsum : w = ∑ τ ∈ levelWeights C k,
      C.sinWeylDim (C.lacingNumber * (k + C.dualCoxeterNumber)) τ ^ 2 := by
    refine Complex.ofReal_injective ?_
    rw [hw, hmod.1.premodularDim_eq_sum, ← e.sum_comp, ← Finset.sum_coe_sort (levelWeights C k)]
    simp only [hd, Complex.ofReal_sum, Complex.ofReal_pow]
  have hw0 : 0 ≤ w := hsum.symm ▸ Finset.sum_nonneg fun τ _ => sq_nonneg _
  refine nonempty_linearEquiv_stateSpace (D := ((√w : ℝ) : ℂ)) hmod ?_ g ?_
  · rw [← Complex.ofReal_pow, Real.sq_sqrt hw0, hw]
  · rw [hW, number_eq_sum_zpow hC, ← Finset.sum_coe_sort (levelWeights C k), ← e.sum_comp,
      hsum]
    simp only [hd]

end Verlinde
