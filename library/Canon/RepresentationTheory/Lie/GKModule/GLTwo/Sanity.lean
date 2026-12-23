import Canon.RepresentationTheory.Lie.GKModule.GLTwo
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.SimpleModule.Rank
import Mathlib.Topology.Instances.ZMod

noncomputable section

open MvPolynomial MeasureTheory Matrix.GeneralLinearGroup AutomorphicForm

namespace GKModuleGLTwoSanity

/-- `g₀ = [[1, 2], [3, 4]] ∈ GL(2, ℂ)`. -/
def g₀ : GL (Fin 2) ℂ :=
  mkOfDetNeZero !![1, 2; 3, 4] (by rw [Matrix.det_fin_two_of]; norm_num)

/-- `x ∈ V₁`. -/
def xForm : homogeneousSubmodule (Fin 2) ℂ 1 := ⟨X 0, isHomogeneous_X ℂ 0⟩

/-- `y ∈ V₁`. -/
def yForm : homogeneousSubmodule (Fin 2) ℂ 1 := ⟨X 1, isHomogeneous_X ℂ 1⟩

/-- The character `χ` as a representation on `ℂ¹`. -/
def charRep {K : Type*} [Group K] (χ : K →* ℂ) : Representation ℂ K (Fin 1 → ℂ) where
  toFun k := χ k • (1 : Module.End ℂ (Fin 1 → ℂ))
  map_one' := by simp
  map_mul' a b := LinearMap.ext fun v => by simp [smul_smul, mul_comm]

/-- The one-dimensional continuous irreducible representation `k ↦ χ(k)` on `ℂ¹`. -/
def charIrrep {K : Type*} [Group K] [TopologicalSpace K] (χ : K →* ℂ) (hχ : Continuous χ) :
    ContinuousIrrep K where
  n := 1
  rep := charRep χ
  continuous_apply v := by
    show Continuous fun k => χ k • v
    exact hχ.smul continuous_const
  isIrreducible := by
    have : IsSimpleModule ℂ (Fin 1 → ℂ) := isSimpleModule_iff_finrank_eq_one.2 (by simp)
    exact
      { exists_pair_ne := ⟨⊥, ⊤, fun h => by
          have h1 := congrArg (fun W : Subrepresentation (charRep χ) =>
            (1 : Fin 1 → ℂ) ∈ W.toSubmodule) h
          exact one_ne_zero ((Submodule.mem_bot ℂ).1 (h1.mpr Submodule.mem_top))⟩
        eq_bot_or_eq_top := fun W => by
          rcases eq_bot_or_eq_top W.toSubmodule with h | h
          · exact Or.inl (Subrepresentation.toSubmodule_injective h)
          · exact Or.inr (Subrepresentation.toSubmodule_injective h) }

/-- The class of `charIrrep χ` in `K̂`. -/
def charClass {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] (χ : K →* ℂ)
    (hχ : Continuous χ) : UnitaryDual K :=
  Quotient.mk _ (charIrrep χ hχ)

/-- The trivial class `1 ∈ K̂`. -/
def trivialClass (K : Type*) [Group K] [TopologicalSpace K] [CompactSpace K] : UnitaryDual K :=
  charClass 1 (continuous_const.congr fun k => (MonoidHom.one_apply k).symm)

/-- `C₄ = ℤ/4`, written multiplicatively (discrete topology). -/
abbrev C4 := Multiplicative (ZMod 4)

instance : MeasurableSpace C4 := ⊤

instance : MeasurableSingletonClass C4 := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- The character `χ(k) = i^k` of `C₄`. -/
def charC4 : C4 →* ℂ where
  toFun g := Complex.I ^ (Multiplicative.toAdd g).val
  map_one' := by simp
  map_mul' a b := by
    rw [toAdd_mul, ZMod.val_add, ← pow_add]
    conv_rhs => rw [← Nat.mod_add_div ((Multiplicative.toAdd a).val +
      (Multiplicative.toAdd b).val) 4]
    rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one]

theorem charIrrep_n {K : Type*} [Group K] [TopologicalSpace K] (χ : K →* ℂ)
    (hχ : Continuous χ) : (charIrrep χ hχ).n = 1 := rfl

theorem trace_charIrrep {K : Type*} [Group K] [TopologicalSpace K] (χ : K →* ℂ)
    (hχ : Continuous χ) (k : K) :
    LinearMap.trace ℂ (Fin (charIrrep χ hχ).n → ℂ) ((charIrrep χ hχ).rep k) = χ k := by
  show LinearMap.trace ℂ (Fin 1 → ℂ) (χ k • 1) = χ k
  rw [map_smul, LinearMap.trace_one]
  simp

theorem integral_count_fintype {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (g : α → ℂ) : ∫ a, g a ∂Measure.count = ∑ a, g a := by
  rw [integral_fintype (μ := Measure.count) (f := g) Integrable.of_finite]
  simp

theorem charC4_ne_one : charC4 ≠ 1 := fun h => by
  have h1 : charC4 (Multiplicative.ofAdd 1) = Complex.I := by
    show Complex.I ^ (1 : ZMod 4).val = Complex.I
    rw [show (1 : ZMod 4).val = 1 from rfl, pow_one]
  have h2 := congrArg Complex.im (h1.symm.trans (DFunLike.congr_fun h _))
  simp at h2

/-- `(ρ(g)φ)(v) = φ(v₀a + v₁c, v₀b + v₁d)`: the source's formula `φ(ax + cy, bx + dy)`, read as
polynomial functions. -/
theorem eval_binaryFormSubst (g : GL (Fin 2) ℂ) (φ : MvPolynomial (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    eval v (binaryFormSubst g φ) =
      eval ![v 0 * g.1 0 0 + v 1 * g.1 1 0, v 0 * g.1 0 1 + v 1 * g.1 1 1] φ := by
  induction φ using MvPolynomial.induction_on with
  | C a => simp [binaryFormSubst]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    congr 1
    fin_cases i <;> simp [binaryFormSubst] <;> ring

/-- `x y ↦ (x + 3y)(2x + 4y)` under `g₀ = [[1, 2], [3, 4]]`. -/
theorem binaryFormSubst_g₀_xy :
    binaryFormSubst g₀ (X 0 * X 1) = (X 0 + C 3 * X 1) * (C 2 * X 0 + C 4 * X 1) := by
  simp [binaryFormSubst, g₀]

/-- `ρ₀` is the trivial representation. -/
theorem binaryFormRep_zero (g : GL (Fin 2) ℂ) : binaryFormRep 0 g = 1 := by
  refine LinearMap.ext fun p => Subtype.ext ?_
  have hp : (p : MvPolynomial (Fin 2) ℂ) = C (coeff 0 (p : MvPolynomial (Fin 2) ℂ)) :=
    totalDegree_eq_zero_iff_eq_C.1
      (Nat.le_zero.1 ((mem_homogeneousSubmodule 0 _).1 p.2).totalDegree_le)
  show binaryFormSubst g p = p
  rw [hp, binaryFormSubst, aeval_C, algebraMap_eq]

/-- `ρ₁` is the standard representation: `ρ₁(g)x = ax + cy`, `ρ₁(g)y = bx + dy`, so `ρ₁(g)` has
matrix `g` in the basis `x, y`. -/
theorem binaryFormRep_one_basis (g : GL (Fin 2) ℂ) :
    (binaryFormRep 1 g xForm : MvPolynomial (Fin 2) ℂ) = C (g.1 0 0) * X 0 + C (g.1 1 0) * X 1 ∧
    (binaryFormRep 1 g yForm : MvPolynomial (Fin 2) ℂ) = C (g.1 0 1) * X 0 + C (g.1 1 1) * X 1 := by
  show binaryFormSubst g (X 0) = _ ∧ binaryFormSubst g (X 1) = _
  simp [binaryFormSubst]

/-- The coordinates of `x ∈ V₁`: `x_{1/2} = 1`, `x_{−1/2} = 0`. -/
theorem binaryFormCoord_xForm : binaryFormCoord 1 1 xForm = 1 ∧ binaryFormCoord 1 0 xForm = 0 := by
  simp [binaryFormCoord, xForm, coeff_X, Finsupp.single_eq_single_iff]

/-- In the coordinates `(φ_{1/2}, φ_{−1/2})`, `ρ₁(g)x` is the first column `(a, c)` of `g`. -/
theorem binaryFormCoord_rep_one_xForm (g : GL (Fin 2) ℂ) :
    binaryFormCoord 1 1 (binaryFormRep 1 g xForm) = g.1 0 0 ∧
      binaryFormCoord 1 0 (binaryFormRep 1 g xForm) = g.1 1 0 := by
  simp [binaryFormCoord, (binaryFormRep_one_basis g).1, coeff_X, Finsupp.single_eq_single_iff]

/-- Dual coordinates are dual to coordinates: `(φ ↦ φ_{1/2})` has dual coordinates `(1, 0)`. -/
theorem binaryFormDualCoord_coord :
    binaryFormDualCoord 1 1 (binaryFormCoord 1 1) = 1 ∧
      binaryFormDualCoord 1 0 (binaryFormCoord 1 1) = 0 := by
  simp [binaryFormDualCoord, binaryFormCoord, coeff_X, Finsupp.single_eq_single_iff]

/-- The dual coordinate `φ̃_{1/2}` on `Ṽ₁` is `Module.Dual.eval` at `x`. -/
theorem binaryFormDualCoord_one_one_eq_eval (ψ : Module.Dual ℂ (homogeneousSubmodule (Fin 2) ℂ 1)) :
    binaryFormDualCoord 1 1 ψ = Module.Dual.eval ℂ _ xForm ψ := by
  simp only [binaryFormDualCoord, Module.Dual.eval_apply]
  exact congrArg ψ (Subtype.ext (by simp [xForm]))

/-- On classes of representatives `f_{τ₁,τ₂}` is Arthur's integral
`∫∫ deg τ₁ deg τ₂ tr τ₁(k₁) f(k₁⁻¹xk₂⁻¹) tr τ₂(k₂)` (the computation rule of `Quotient.lift₂`). -/
theorem kTypeProjection_mk {G K : Type*} [Group G] [Group K] [TopologicalSpace K]
    [CompactSpace K] [MeasurableSpace K] (ι : K →* G) (dk : Measure K) (σ₁ σ₂ : ContinuousIrrep K)
    (f : G → ℂ) (x : G) :
    kTypeProjection ι dk (Quotient.mk _ σ₁) (Quotient.mk _ σ₂) f x =
      ∫ k₁, ∫ k₂, (σ₁.n : ℂ) * σ₂.n * LinearMap.trace ℂ _ (σ₁.rep k₁) *
        f (ι k₁⁻¹ * x * ι k₂⁻¹) * LinearMap.trace ℂ _ (σ₂.rep k₂) ∂dk ∂dk := by
  simp only [kTypeProjection, Quotient.lift₂_mk]

/-- A `K`-bi-invariant `f` is its own `(1, 1)`-projection (`dk` a probability measure). -/
theorem kTypeProjection_trivial_of_biInvariant {G K : Type*} [Group G] [Group K]
    [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] (ι : K →* G) (dk : Measure K)
    [IsProbabilityMeasure dk] (f : G → ℂ) (hf : ∀ k₁ k₂ x, f (ι k₁ * x * ι k₂) = f x) (x : G) :
    kTypeProjection ι dk (trivialClass K) (trivialClass K) f x = f x := by
  have hf' : ∀ k₁ k₂, f ((ι k₁)⁻¹ * x * (ι k₂)⁻¹) = f x := fun k₁ k₂ => by
    rw [← map_inv, ← map_inv, hf]
  simp only [kTypeProjection, trivialClass, charClass, Quotient.lift₂_mk, trace_charIrrep]
  simp [charIrrep_n, hf']

/-- A `K`-bi-invariant `f` (here `1` on `C₄`) has `f_{χ,1} = 0` for `χ ≠ 1`. -/
theorem kTypeProjection_charC4_trivial_const :
    kTypeProjection (MonoidHom.id C4) Measure.count
      (charClass charC4 continuous_of_discreteTopology) (trivialClass C4) (fun _ => 1) 1 = 0 := by
  simp only [kTypeProjection, trivialClass, charClass, Quotient.lift₂_mk, trace_charIrrep,
    integral_count_fintype]
  simp only [charIrrep_n, Nat.cast_one, MonoidHom.one_apply, one_mul, mul_one, Finset.sum_const,
    Finset.card_univ]
  rw [← Finset.smul_sum, sum_hom_units_eq_zero charC4 charC4_ne_one, smul_zero]

/-- Convention check on `C₄` (counting measure): `f = χ`, `τ₁ = τ₂ = χ` gives
`f_{χ,χ}(1) = Σ_{k₁,k₂} χ(k₁) χ(k₁⁻¹k₂⁻¹) χ(k₂) = 16`; the conjugate character or `f(k₁xk₂)`
would give `Σ χ^{∓2} · Σ χ^{∓2} = 0`. -/
theorem kTypeProjection_charC4_self :
    kTypeProjection (MonoidHom.id C4) Measure.count
      (charClass charC4 continuous_of_discreteTopology)
      (charClass charC4 continuous_of_discreteTopology) charC4 1 = 16 := by
  have key : ∀ k₁ k₂ : C4, charC4 k₁ * charC4 (k₁⁻¹ * 1 * k₂⁻¹) * charC4 k₂ = 1 := by
    intro k₁ k₂
    rw [← map_mul, ← map_mul, mul_one, mul_inv_cancel_left, inv_mul_cancel, map_one]
  simp only [kTypeProjection, charClass, Quotient.lift₂_mk, trace_charIrrep,
    integral_count_fintype, MonoidHom.id_apply]
  simp only [charIrrep_n, Nat.cast_one, one_mul, key, Finset.sum_const, Finset.card_univ,
    Fintype.card_multiplicative, ZMod.card]
  norm_num

end GKModuleGLTwoSanity

