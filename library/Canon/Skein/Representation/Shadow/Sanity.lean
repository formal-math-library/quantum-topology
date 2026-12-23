import Canon.Lemmas.ComplementaryLemmas.BorelDouble.CyclicRepresentation
import Canon.Lemmas.Skein.LoopTrace
import Canon.Skein.Representation.Shadow
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

noncomputable section

open Set CategoryTheory Bundle ArcMarkedSurface Skein LinearMap.BilinForm.QuantumTorus
open scoped Manifold MatrixGroups

namespace Skein.ShadowSanity

section Spin

/-- The unit vector `1` at `0 ∈ ℂ`, a point of `Uℂ`. -/
def basePoint : TangentBundle.nonzero 𝓘(ℝ, ℂ) ℂ := ⟨⟨0, (1 : ℂ)⟩, (one_ne_zero : (1 : ℂ) ≠ 0)⟩

/-- The loop `t ↦ e^{2πit}` in the fibre of `Uℂ` over `0`, based at `basePoint`. -/
def fibreLoop : Path basePoint basePoint where
  toFun t := ⟨⟨0, Real.cos (2 * Real.pi * t) • (1 : ℂ) + Real.sin (2 * Real.pi * t) • Complex.I⟩,
    by
      intro h
      have hre := congrArg Complex.re h
      have him := congrArg Complex.im h
      simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.one_re,
        Complex.one_im, Complex.I_re, Complex.I_im, smul_eq_mul, mul_zero, mul_one, add_zero,
        zero_add] at hre him
      have hc : Real.cos (2 * Real.pi * t) = 0 := hre
      have hs : Real.sin (2 * Real.pi * t) = 0 := him
      nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t)]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm.continuous.comp
      (continuous_const.prodMk (by fun_prop))
  source' := Subtype.ext (by simp [basePoint])
  target' := Subtype.ext (by simp [basePoint])

/-- No relative spin cocycle on `ℂ` has all signs `+1`: the fibre loop has sign `-1`. -/
theorem relativeSpinCocycle_not_trivial (σ : RelativeSpinCocycle 𝓘(ℝ, ℂ) ℂ) :
    ¬ ∀ {x y : FundamentalGroupoid (TangentBundle.nonzero 𝓘(ℝ, ℂ) ℂ)} (γ : x ⟶ y),
      σ.sign γ = 1 := by
  intro h
  have hli : LinearIndependent ℝ ![(1 : ℂ), Complex.I] := by
    simpa only [Complex.coe_basisOneI] using Complex.basisOneI.linearIndependent
  have := σ.sign_fibre 0 1 Complex.I hli basePoint fibreLoop (fun t => rfl)
  rw [h] at this
  exact absurd this (by decide)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold 𝓝 1 F] {S : ArcMarkedSurface 𝓝 F} (hv : ∀ a, S.edgeVelocity a ≠ 0)

/-- The gauge transform `σ^f(γ) = f(x) σ(γ) f(y)⁻¹` of a cocycle `σ` by `f : UΣ → {±1}`. -/
def gaugeTransform (σ : RelativeSpinCocycle 𝓝 F) (f : TangentBundle.nonzero 𝓝 F → ℤˣ) :
    RelativeSpinCocycle 𝓝 F where
  sign := fun {x y} γ => f x.as * σ.sign γ * (f y.as)⁻¹
  sign_comp γ δ := by simp only [σ.sign_comp]; group
  sign_fibre x u u' hu v c hc := by simp only [σ.sign_fibre x u u' hu v c hc, mul_inv_cancel_comm]

/-- The normalisation of `RelativeSpinStructure`: sign `+1` on the positive half turn
`θ^{1/2}_{v⃗_a} : v⃗_a ⇝ -v⃗_a` of every edge. -/
def HalfTurnNormalised (σ : RelativeSpinCocycle 𝓝 F) : Prop :=
  ∀ (a : S.Edge) (γ : @Quiver.Hom
    (TwistedGroupoid hv (Empty.elim : Empty → TangentBundle.nonzero 𝓝 F)) _ (Sum.inl (a, true))
    (Sum.inl (a, false))), IsPositiveHalfTurn hv Empty.elim a true γ → σ.sign γ.hom = 1

/-- A gauge with `f = 1` on `V̂` keeps the half-turn normalisation. -/
theorem halfTurnNormalised_gaugeTransform {σ : RelativeSpinCocycle 𝓝 F}
    (hσ : HalfTurnNormalised hv σ) {f : TangentBundle.nonzero 𝓝 F → ℤˣ}
    (hf : ∀ v ∈ range (tangentBasepoint hv), f v = 1) :
    HalfTurnNormalised hv (gaugeTransform σ f) := fun a γ hγ => by
  change f (tangentBasepoint hv (a, true)) * σ.sign γ.hom * (f (tangentBasepoint hv (a, false)))⁻¹
    = 1
  rw [hf _ (mem_range_self _), hf _ (mem_range_self _), hσ a γ hγ, mul_one, inv_one, mul_one]

/-- Gauging by `f` with `f = 1` on `V̂` does not change the relative spin structure. -/
theorem relativeSpinStructure_mk_gauge (σ : RelativeSpinCocycle 𝓝 F)
    (hσ : HalfTurnNormalised hv σ) (f : TangentBundle.nonzero 𝓝 F → ℤˣ)
    (hf : ∀ v ∈ range (tangentBasepoint hv), f v = 1) :
    (Quot.mk _ ⟨σ, hσ⟩ : RelativeSpinStructure hv) =
      Quot.mk _ ⟨gaugeTransform σ f, halfTurnNormalised_gaugeTransform hv hσ hf⟩ :=
  Quot.sound ⟨f, hf, fun _ => rfl⟩

/-- The gauge quotient identifies distinct cocycles: gauging by `-1` at a point `y ∉ V̂` gives a
cocycle `σ' ≠ σ` with the same class, flipping the sign of a class of paths from `x ≠ y` to `y`
and fixing the sign of every loop. -/
theorem exists_gauge_ne (σ : RelativeSpinCocycle 𝓝 F) (hσ : HalfTurnNormalised hv σ)
    {x y : FundamentalGroupoid (TangentBundle.nonzero 𝓝 F)} (γ : x ⟶ y) (hxy : x.as ≠ y.as)
    (hy : y.as ∉ range (tangentBasepoint hv)) :
    ∃ (σ' : RelativeSpinCocycle 𝓝 F) (hσ' : HalfTurnNormalised hv σ'), σ' ≠ σ ∧
      σ'.sign γ = -σ.sign γ ∧
      (∀ {z : FundamentalGroupoid (TangentBundle.nonzero 𝓝 F)} (δ : z ⟶ z),
        σ'.sign δ = σ.sign δ) ∧
      (Quot.mk _ ⟨σ', hσ'⟩ : RelativeSpinStructure hv) = Quot.mk _ ⟨σ, hσ⟩ := by
  classical
  let f : TangentBundle.nonzero 𝓝 F → ℤˣ := fun v => if v = y.as then -1 else 1
  have hf : ∀ v ∈ range (tangentBasepoint hv), f v = 1 :=
    fun v hv' => if_neg (by rintro rfl; exact hy hv')
  have hsign : (gaugeTransform σ f).sign γ = -σ.sign γ := by
    change f x.as * σ.sign γ * (f y.as)⁻¹ = _
    rw [show f x.as = 1 from if_neg hxy, show f y.as = -1 from if_pos rfl, one_mul, inv_neg,
      inv_one, mul_neg, mul_one]
  refine ⟨gaugeTransform σ f, halfTurnNormalised_gaugeTransform hv hσ hf, fun h => ?_, hsign,
    fun {z} δ => mul_inv_cancel_comm _ _, ?_⟩
  · rw [h] at hsign
    rcases Int.units_eq_one_or (σ.sign γ) with h1 | h1 <;> rw [h1] at hsign <;>
      exact absurd hsign (by decide)
  · exact (Quot.sound ⟨f, hf, fun _ => rfl⟩).symm

/-- `w_S` of a loop once around a fibre of `UΣ` is `-1`. -/
theorem loopSign_fibre (σ : RelativeSpinStructure hv) (x : F) (u u' : E)
    (hu : LinearIndependent ℝ ![u, u']) (v : TangentBundle.nonzero 𝓝 F) (c : Path v v)
    (hc : ∀ t : unitInterval, (c t : TangentBundle 𝓝 F) =
      ⟨x, Real.cos (2 * Real.pi * t) • u + Real.sin (2 * Real.pi * t) • u'⟩) :
    RelativeSpinStructure.loopSign hv σ
      (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk c)) = -1 :=
  Quot.ind (β := fun σ : RelativeSpinStructure hv => RelativeSpinStructure.loopSign hv σ
      (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk c)) = -1)
    (fun c' => c'.1.sign_fibre x u u' hu v c hc) σ

/-- `w_S` of the constant class at a point of `V̂` is `+1`. -/
theorem arcSign_id (σ : RelativeSpinStructure hv)
    (z : TwistedGroupoid hv (Empty.elim : Empty → TangentBundle.nonzero 𝓝 F)) :
    RelativeSpinStructure.arcSign hv σ (𝟙 z) = 1 :=
  Quot.ind (β := fun σ : RelativeSpinStructure hv => RelativeSpinStructure.arcSign hv σ (𝟙 z) = 1)
    (fun c => by
    have h := c.1.sign_comp (𝟙 ((inducedFunctor _).obj z)) (𝟙 _)
    rw [Category.id_comp, left_eq_mul] at h
    exact h) σ

/-- The half-turn bit is pinned (`A ≠ ∅`): every relative spin structure gives the positive half
turn `θ^{1/2}_{v⃗_a} : v⃗_a ⇝ -v⃗_a` of every edge `a` the sign `+1`, so no class differs from
another only in that sign (a disc with one arc has one structure, not two). -/
theorem arcSign_positiveHalfTurn (σ : RelativeSpinStructure hv) {a : S.Edge}
    {γ : @Quiver.Hom (TwistedGroupoid hv (Empty.elim : Empty → TangentBundle.nonzero 𝓝 F)) _
      (Sum.inl (a, true)) (Sum.inl (a, false))}
    (hγ : IsPositiveHalfTurn hv Empty.elim a true γ) :
    RelativeSpinStructure.arcSign hv σ γ = 1 :=
  Quot.ind (β := fun σ : RelativeSpinStructure hv => RelativeSpinStructure.arcSign hv σ γ = 1)
    (fun c => c.2 a γ hγ) σ

/-- `w_S` of an identity loop of `UΣ` is `+1`. -/
theorem loopSign_id (σ : RelativeSpinStructure hv)
    (x : FundamentalGroupoid (TangentBundle.nonzero 𝓝 F)) :
    RelativeSpinStructure.loopSign hv σ (𝟙 x) = 1 :=
  Quot.ind (β := fun σ : RelativeSpinStructure hv => RelativeSpinStructure.loopSign hv σ (𝟙 x) = 1)
    (fun c => by
    have h := c.1.sign_comp (𝟙 x) (𝟙 x)
    rw [Category.id_comp, left_eq_mul] at h
    exact h) σ

/-- `w_S` is multiplicative on loops of `UΣ`: `w_S(γ ≫ δ) = w_S(γ) w_S(δ)`. -/
theorem loopSign_comp (σ : RelativeSpinStructure hv)
    {x : FundamentalGroupoid (TangentBundle.nonzero 𝓝 F)} (γ δ : x ⟶ x) :
    RelativeSpinStructure.loopSign hv σ (γ ≫ δ) =
      RelativeSpinStructure.loopSign hv σ γ * RelativeSpinStructure.loopSign hv σ δ :=
  Quot.ind (β := fun σ : RelativeSpinStructure hv => RelativeSpinStructure.loopSign hv σ (γ ≫ δ) =
      RelativeSpinStructure.loopSign hv σ γ * RelativeSpinStructure.loopSign hv σ δ)
    (fun c => c.1.sign_comp γ δ) σ

/-- A velocity lift of a loop at `x` is based over `x`: `IsLoopLift γ δ` with `δ` a loop at `v`
forces `v` to lie in the fibre of `UΣ` over `x`. -/
theorem isLoopLift_proj {x : F} {γ : Path.Homotopic.Quotient x x}
    {v : TangentBundle.nonzero 𝓝 F}
    {δ : (⟨v⟩ : FundamentalGroupoid (TangentBundle.nonzero 𝓝 F)) ⟶ ⟨v⟩}
    (h : IsLoopLift γ δ) : (v : TangentBundle 𝓝 F).proj = x := by
  obtain ⟨c, ĉ, -, -, hĉ, -⟩ := h
  simpa using (hĉ 0).1

/-- Test (survey §4.5, `w_S(γ) = ω_S([γ]) + 1` at `[γ] = 0`), stated and not proved: for every
relative spin structure, the velocity lift of an embedded null-homotopic loop has sign `-1`. A
proof needs a homotopy in `UΣ` from that lift to a fibre loop (the loop bounds a disc, and its
rotation number is `±1`: Schoenflies and the Umlaufsatz), which neither Mathlib nor the library
has. -/
def LoopSignIsLoopLiftRefl : Prop :=
  ∀ (σ : RelativeSpinStructure hv) (x : F) (v : TangentBundle.nonzero 𝓝 F)
    (δ : (⟨v⟩ : FundamentalGroupoid (TangentBundle.nonzero 𝓝 F)) ⟶ ⟨v⟩),
    IsLoopLift (Path.Homotopic.Quotient.mk (Path.refl x)) δ →
      RelativeSpinStructure.loopSign hv σ δ = -1

/-- Degenerate case: the empty surface carries exactly one relative spin structure
(`H¹(∅; ℤ/2) = 0`). -/
theorem relativeSpinStructure_empty_unique [IsEmpty F] :
    Nonempty (RelativeSpinStructure hv) ∧ Subsingleton (RelativeSpinStructure hv) := by
  let c₀ : RelativeSpinCocycle 𝓝 F :=
    ⟨fun {x} => isEmptyElim x.as.1.proj, fun {x} => isEmptyElim x.as.1.proj,
      fun x => isEmptyElim x⟩
  refine ⟨⟨Quot.mk _ ⟨c₀, fun a => isEmptyElim (S.basepoint a)⟩⟩, ⟨fun a b => ?_⟩⟩
  induction a using Quot.ind with | mk c => ?_
  induction b using Quot.ind with | mk d => ?_
  congr 1
  obtain ⟨⟨c, -, -⟩, -⟩ := c
  obtain ⟨⟨d, -, -⟩, -⟩ := d
  congr
  funext x
  exact isEmptyElim x.as.1.proj

/-- Test for `arcSign`: `w_S` of a loop once around the fibre of `UΣ` at a point `±v⃗_a` of
`V̂`, as a class of `Π₁(UΣ, V̂)`, is `-1`; this rules out the constant fallback `1`, which
`arcSign_id` and `arcSign_positiveHalfTurn` do not see. Hypothesis-form on the input loop.
Catalogue: qt-def-relative-spin-structure. -/
theorem arcSign_fibre (σ : RelativeSpinStructure hv) (a : S.Edge) (b : Bool) (u u' : E)
    (hu : LinearIndependent ℝ ![u, u'])
    (c : Path (tangentBasepoint hv (a, b)) (tangentBasepoint hv (a, b)))
    (hc : ∀ t : unitInterval, (c t : TangentBundle 𝓝 F) =
      ⟨S.basepoint a, Real.cos (2 * Real.pi * t) • u + Real.sin (2 * Real.pi * t) • u'⟩) :
    RelativeSpinStructure.arcSign hv σ (twistedClass hv
      (Empty.elim : Empty → TangentBundle.nonzero 𝓝 F) (Sum.inl (a, b)) (Sum.inl (a, b)) c) =
      -1 :=
  Quot.ind (β := fun σ : RelativeSpinStructure hv => RelativeSpinStructure.arcSign hv σ
      (twistedClass hv (Empty.elim : Empty → TangentBundle.nonzero 𝓝 F) (Sum.inl (a, b))
        (Sum.inl (a, b)) c) = -1)
    (fun c' => c'.1.sign_fibre (S.basepoint a) u u' hu _ c hc) σ

end Spin

section UnitCircle

/-- The unit circle `c(t) = e^{2πit}` in `ℂ`, a loop at `1`. -/
def unitCircleLoop : Path (1 : ℂ) 1 where
  toFun t := Complex.exp (2 * Real.pi * Complex.I * (t : ℝ))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp [Complex.exp_two_pi_mul_I]

/-- The point `(a, b)` of `Tℂ = ℂ × ℂ`. -/
def tangentPoint (a b : ℂ) : TangentBundle 𝓘(ℝ, ℂ) ℂ :=
  (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm (a, b)

/-- The point `(1, 2πi)` of `Uℂ`. -/
def unitCircleBase : TangentBundle.nonzero 𝓘(ℝ, ℂ) ℂ :=
  ⟨tangentPoint 1 (2 * Real.pi * Complex.I), Complex.two_pi_I_ne_zero⟩

/-- The velocity lift `ĉ(t) = (c t, 2πi · c t)` of the unit circle, a loop of `Uℂ`. -/
def unitCircleLift : Path unitCircleBase unitCircleBase where
  toFun t := ⟨tangentPoint (unitCircleLoop t) (2 * Real.pi * Complex.I * unitCircleLoop t),
    show (2 * Real.pi * Complex.I * unitCircleLoop t : ℂ) ≠ 0 from
      mul_ne_zero Complex.two_pi_I_ne_zero (Complex.exp_ne_zero _)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm.continuous.comp
      (f := fun t => (unitCircleLoop t, (2 * Real.pi * Complex.I * unitCircleLoop t : ℂ)))
      (by fun_prop)
  source' := Subtype.ext (by simp only [unitCircleLoop.source, mul_one]; rfl)
  target' := Subtype.ext (by simp only [unitCircleLoop.target, mul_one]; rfl)

/-- The unit circle `c(t) = e^{2πit}` has velocity lift `ĉ(t) = (c t, 2πi · c t)`: `c` is
injective on `[0, 1)` and `ĉ` has the chart velocity of `c` at every `t ∈ [0, 1]`. -/
theorem isLoopLift_unitCircle :
    IsLoopLift (𝓝 := 𝓘(ℝ, ℂ)) (Path.Homotopic.Quotient.mk unitCircleLoop)
      (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk unitCircleLift)) := by
  refine ⟨unitCircleLoop, unitCircleLift, ?_, rfl, fun t => ⟨rfl, ?_⟩, rfl⟩
  · intro s hs t ht hst
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hst
    have h₁ : ((s : ℝ) : ℂ) = ((t : ℝ) : ℂ) + n :=
      mul_left_cancel₀ Complex.two_pi_I_ne_zero (by linear_combination hn)
    have h₂ : (s : ℝ) = t + n := by exact_mod_cast h₁
    have hs₁ : (s : ℝ) < 1 := hs.2
    have ht₁ : (t : ℝ) < 1 := ht.2
    have hn₁ : n < 1 := by
      have : (n : ℝ) < 1 := by linarith [t.2.1]
      exact_mod_cast this
    have hn₂ : -1 < n := by
      have : (-1 : ℝ) < n := by linarith [s.2.1]
      exact_mod_cast this
    obtain rfl : n = 0 := by omega
    exact Subtype.ext (by simpa using h₂)
  · have hd : HasDerivAt (fun s : ℝ => Complex.exp (2 * Real.pi * Complex.I * (s : ℂ)))
        (Complex.exp (2 * Real.pi * Complex.I * ((t : ℝ) : ℂ)) * (2 * Real.pi * Complex.I)) t := by
      simpa using ((hasDerivAt_id (t : ℝ)).ofReal_comp.const_mul
        (2 * Real.pi * Complex.I : ℂ)).cexp
    rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe]
    refine (hd.hasDerivWithinAt.congr (fun s hs => ?_) ?_).congr_deriv (mul_comm _ _)
    · simp only [id, unitCircleLoop, Path.coe_mk_mk, projIcc_of_mem _ hs]
    · simp only [id, unitCircleLoop, Path.coe_mk_mk, projIcc_val]

/-- Non-vacuity: `IsLoopLift` holds for the unit circle in `ℂ` and its velocity lift. -/
theorem exists_isLoopLift : ∃ (x : ℂ) (γ : Path.Homotopic.Quotient x x)
    (v : TangentBundle.nonzero 𝓘(ℝ, ℂ) ℂ)
    (δ : (⟨v⟩ : FundamentalGroupoid (TangentBundle.nonzero 𝓘(ℝ, ℂ) ℂ)) ⟶ ⟨v⟩),
    IsLoopLift (𝓝 := 𝓘(ℝ, ℂ)) γ δ :=
  ⟨_, _, _, _, isLoopLift_unitCircle⟩

end UnitCircle

section Fiber

/-- `ℂ` over itself at the identity character is a nonzero algebra. -/
theorem fiberQuotient_id_nontrivial :
    Nontrivial (AlgHom.FiberQuotient (AlgHom.id ℂ ℂ) (AlgHom.id ℂ ℂ)) := by
  let L : AlgHom.FiberQuotient (AlgHom.id ℂ ℂ) (AlgHom.id ℂ ℂ) →ₐ[ℂ] ℂ :=
    RingQuot.liftAlgHom ℂ (s := fun a b : ℂ => ∃ z, a = AlgHom.id ℂ ℂ z ∧
      b = algebraMap ℂ ℂ (AlgHom.id ℂ ℂ z)) ⟨AlgHom.id ℂ ℂ, by rintro _ _ ⟨z, rfl, rfl⟩; simp⟩
  exact ⟨⟨0, 1, fun h => by simpa using congrArg L h⟩⟩

/-- For `Ch : p(X) ↦ p(X²)` and `χ = ev₁`, `X ≠ 1` in `ℂ[X] / Ch(𝔪)`: the quotient is
`ℂ[X]/(X² - 1)`, not `ℂ[X]/(X - 1)`. -/
theorem fiberQuotient_sq_X_ne_one :
    (RingQuot.mkAlgHom ℂ _ Polynomial.X : AlgHom.FiberQuotient
      (Polynomial.aeval (R := ℂ) (Polynomial.X ^ 2 : Polynomial ℂ))
      (Polynomial.aeval (1 : ℂ))) ≠ 1 := by
  intro h
  let L := RingQuot.liftAlgHom ℂ (s := fun a b : Polynomial ℂ => ∃ z,
      a = Polynomial.aeval (R := ℂ) (Polynomial.X ^ 2 : Polynomial ℂ) z ∧
      b = algebraMap ℂ (Polynomial ℂ) (Polynomial.aeval (1 : ℂ) z)) ⟨Polynomial.aeval (-1 : ℂ), by
    rintro _ _ ⟨z, rfl, rfl⟩
    rw [← Polynomial.aeval_algHom_apply]
    simp⟩
  have := congrArg L h
  norm_num [L] at this

end Fiber

section Torus

/-- The loop `a = (t, 0)` of the square torus. -/
def loopA : C(Circle, UnitAddCircle × UnitAddCircle) :=
  ContinuousMap.prodMk (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm (.const _ 0)

/-- The loop `b = (0, t)` of the square torus. -/
def loopB : C(Circle, UnitAddCircle × UnitAddCircle) :=
  ContinuousMap.prodMk (.const _ 0) (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm

/-- The loop `ab = (t, t)` of the square torus. -/
def loopAB : C(Circle, UnitAddCircle × UnitAddCircle) :=
  ContinuousMap.prodMk (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm
    (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm

/-- `π(1, 1)` is the trivial character: traces `2` on `a`, `b`, `ab`. -/
theorem isSquareTorusCover_one_iff
    (r : sl2CharacterVarietyOfSpace (UnitAddCircle × UnitAddCircle)) :
    IsSquareTorusCover 1 r ↔
      HasLoopTrace r loopA 2 ∧ HasLoopTrace r loopB 2 ∧ HasLoopTrace r loopAB 2 := by
  simp only [IsSquareTorusCover, Prod.fst_one, Prod.snd_one, Units.val_one, inv_one, mul_one]
  norm_num [loopA, loopB, loopAB]

/-- `π` is invariant under the covering involution `z ↦ z⁻¹`. -/
theorem isSquareTorusCover_inv (z : ℂˣ × ℂˣ)
    (r : sl2CharacterVarietyOfSpace (UnitAddCircle × UnitAddCircle)) :
    IsSquareTorusCover z⁻¹ r ↔ IsSquareTorusCover z r := by
  have h (a : ℂ) : a⁻¹ + a⁻¹⁻¹ = a + a⁻¹ := by rw [inv_inv, add_comm]
  simp only [IsSquareTorusCover, Prod.fst_inv, Prod.snd_inv, Units.val_inv_eq_inv_val, ← mul_inv, h]

/-- `π(-1, 1)`, the character of a scalar representation, is not in `X¹`. -/
theorem not_mem_nonScalarLocus_neg_one
    (r : sl2CharacterVarietyOfSpace (UnitAddCircle × UnitAddCircle))
    (h : IsSquareTorusCover (-1, 1) r) : r ∉ squareTorusNonScalarLocus :=
  fun hr => hr (-1, 1) (by ext <;> simp) h

/-- `π(1, 1)`, the trivial character, is not in `X¹`. -/
theorem not_mem_nonScalarLocus_one
    (r : sl2CharacterVarietyOfSpace (UnitAddCircle × UnitAddCircle))
    (h : IsSquareTorusCover 1 r) : r ∉ squareTorusNonScalarLocus :=
  fun hr => hr 1 (one_pow 2) h

/-- At the trivial character `[1]` every loop has trace `2`. -/
theorem hasLoopTrace_mk_one {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    (ℓ : C(Circle, X)) :
    HasLoopTrace (sl2CharacterVariety.mk (1 : PathConnectedSpace.FundamentalGroup X →* SL(2, ℂ)))
      ℓ 2 := by
  refine ⟨(PathConnectedSpace.joined _ _).somePath, ?_⟩
  have key : ∀ γ, SLRepRing.lift (1 : PathConnectedSpace.FundamentalGroup X →* SL(2, ℂ))
      (characterTrace ℂ 2 (PathConnectedSpace.FundamentalGroup X) γ).1 = 2 := by
    intro γ
    change SLRepRing.lift 1
      (∑ i, Ideal.Quotient.mk (slRepIdeal ℂ 2 (PathConnectedSpace.FundamentalGroup X))
        (MvPolynomial.X (γ, i, i))) = _
    rw [map_sum]
    have hi (i : Fin 2) : SLRepRing.lift (1 : PathConnectedSpace.FundamentalGroup X →* SL(2, ℂ))
        (Ideal.Quotient.mk (slRepIdeal ℂ 2 (PathConnectedSpace.FundamentalGroup X))
          (MvPolynomial.X (γ, i, i))) = 1 := by
      refine (MvPolynomial.aeval_X (R := ℂ)
        (fun y : PathConnectedSpace.FundamentalGroup X × Fin 2 × Fin 2 =>
          ((1 : PathConnectedSpace.FundamentalGroup X →* SL(2, ℂ)) y.1 :
            Matrix (Fin 2) (Fin 2) ℂ) y.2.1 y.2.2) (γ, i, i)).trans ?_
      simp only [MonoidHom.one_apply, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq]
    simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, mul_one]
  change _ ∈ RingHom.ker _
  simp only [RingHom.mem_ker, map_sub, AlgHom.comp_apply, AlgHom.commutes, Subalgebra.coe_val,
    key, Algebra.algebraMap_self_apply, sub_self]

/-- Non-vacuity: the trivial character is `π(1, 1)`, so `IsSquareTorusCover` is satisfied. -/
theorem isSquareTorusCover_one_mk_one : IsSquareTorusCover 1 (sl2CharacterVariety.mk 1) :=
  (isSquareTorusCover_one_iff _).2
    ⟨hasLoopTrace_mk_one _, hasLoopTrace_mk_one _, hasLoopTrace_mk_one _⟩

/-- `X¹` is not empty of covered characters: a character `π(2, 1)` lies in `X¹`, since its trace
on `a` is `2 + 1/2 ≠ ±2`. -/
theorem mem_nonScalarLocus_two_one
    (r : sl2CharacterVarietyOfSpace (UnitAddCircle × UnitAddCircle))
    (h : IsSquareTorusCover (Units.mk0 2 two_ne_zero, 1) r) : r ∈ squareTorusNonScalarLocus := by
  intro z hz hzr
  have h₁ := hasLoopTrace_unique h.1 hzr.1
  have hz₁ : (z.1 : ℂ) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, show z.1 ^ 2 = 1 from congrArg Prod.fst hz, Units.val_one]
  rw [sq] at hz₁
  rcases mul_self_eq_one_iff.1 hz₁ with h1 | h1 <;>
    rw [Units.val_mk0, h1] at h₁ <;> norm_num at h₁

end Torus

section Schrodinger

local notation "𝔚" => Matrix.toBilin' !![(0 : ℤ), 0; -1, 0]

local notation "Θ[" q "]" => (LinearMap.BilinForm.QuantumTorus.map (-AddMonoidHom.id (Fin 2 → ℤ))
  (fun a b => congrArg (HPow.hPow q) (Eq.trans (LinearMap.map_neg₂ 𝔚 a (-b))
    (Eq.trans (congrArg Neg.neg (map_neg (𝔚 a) b)) (neg_neg _)))) :
    LinearMap.BilinForm.QuantumTorus ℂ q 𝔚 →ₐ[ℂ] LinearMap.BilinForm.QuantumTorus ℂ q 𝔚)

local notation "W⁺[" q "]" =>
  AlgHom.equalizer Θ[q] (AlgHom.id ℂ (LinearMap.BilinForm.QuantumTorus ℂ q 𝔚))

variable {N : ℕ} (q : ℂˣ) (hq : q ^ N = 1)

/-- `r_{x,y}(X) e_0 = x e_0` (`U e_0 = e_0`). -/
theorem schrodingerRep_X_single (x y : ℂˣ) :
    schrodingerRep q hq x y (monomial ℂ q 𝔚 ![1, 0])
      (Pi.single 0 1) = (x : ℂ) • Pi.single 0 1 := by
  funext j
  by_cases hj : j = 0 <;> simp [schrodingerRep, monomial, hj]

/-- `r_{x,y}(Y) e_0 = y e_1` (`V e_i = e_{i+1}`). -/
theorem schrodingerRep_Y_single (x y : ℂˣ) :
    schrodingerRep q hq x y (monomial ℂ q 𝔚 ![0, 1])
      (Pi.single 0 1) = (y : ℂ) • Pi.single 1 1 := by
  funext j
  simp [schrodingerRep, monomial, Pi.single_apply, sub_eq_zero]

/-- `r_{x,y}(X)^N = x^N · 1` (`U^N = 1` since `q^N = 1`). -/
theorem schrodingerRep_X_pow (x y : ℂˣ) :
    schrodingerRep q hq x y (monomial ℂ q 𝔚 ![1, 0]) ^ N = ((x : ℂ) ^ N) • 1 := by
  obtain ⟨u, hu, hX⟩ : ∃ u : ZMod N → ℂˣ, (∀ j, u j ^ N = 1) ∧
      ∀ f j, schrodingerRep q hq x y (monomial ℂ q 𝔚 ![1, 0]) f j = x * u j * f j := by
    refine ⟨fun j => Additive.toMul (ZMod.lift N ⟨zmultiplesHom _ (Additive.ofMul q), by
      rw [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow, hq, ofMul_one]⟩ j), fun j => ?_,
      fun f j => ?_⟩
    · rw [← toMul_nsmul, ← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero,
        toMul_zero]
    · simp [schrodingerRep, monomial]
  have key (n : ℕ) (f : ZMod N → ℂ) (j : ZMod N) :
      (schrodingerRep q hq x y (monomial ℂ q 𝔚 ![1, 0]) ^ n) f j = ((x : ℂ) * u j) ^ n * f j := by
    induction n generalizing f with
    | zero => rw [pow_zero, pow_zero, one_mul, Module.End.one_apply]
    | succ n ih => rw [pow_succ, Module.End.mul_apply, ih, hX, pow_succ]; ring
  refine LinearMap.ext fun f => funext fun j => ?_
  rw [key, mul_pow, ← Units.val_pow_eq_pow_val (u j), hu, Units.val_one, mul_one,
    LinearMap.smul_apply, Module.End.one_apply, Pi.smul_apply, smul_eq_mul]

/-- `r_{x,y}(Y)^N = y^N · 1` (`V^N = 1` on `ℂ^{ℤ/N}`). -/
theorem schrodingerRep_Y_pow (x y : ℂˣ) :
    schrodingerRep q hq x y (monomial ℂ q 𝔚 ![0, 1]) ^ N = ((y : ℂ) ^ N) • 1 := by
  have hY (f : ZMod N → ℂ) (j : ZMod N) :
      schrodingerRep q hq x y (monomial ℂ q 𝔚 ![0, 1]) f j = y * f (j - 1) := by
    simp [schrodingerRep, monomial]
  have key (n : ℕ) (f : ZMod N → ℂ) (j : ZMod N) :
      (schrodingerRep q hq x y (monomial ℂ q 𝔚 ![0, 1]) ^ n) f j = (y : ℂ) ^ n * f (j - n) := by
    induction n generalizing f j with
    | zero => rw [pow_zero, pow_zero, one_mul, Module.End.one_apply, Nat.cast_zero, sub_zero]
    | succ n ih =>
      rw [pow_succ, Module.End.mul_apply, ih, hY, pow_succ, Nat.cast_succ, sub_sub]; ring
  refine LinearMap.ext fun f => funext fun j => ?_
  rw [key, ZMod.natCast_self, sub_zero, LinearMap.smul_apply, Module.End.one_apply,
    Pi.smul_apply, smul_eq_mul]

/-- `T_n(a + b) = aⁿ + bⁿ` for `b` a two-sided inverse of `a` (`T_n` the track's Chebyshev
polynomial, Mathlib's `Polynomial.Chebyshev.C`). -/
theorem aeval_chebyshevC_add {A : Type*} [Ring A] [Algebra ℂ A] {a b : A} (hab : a * b = 1)
    (hba : b * a = 1) (n : ℕ) :
    Polynomial.aeval (a + b) (Polynomial.Chebyshev.C ℂ n) = a ^ n + b ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Polynomial.Chebyshev.C_zero, one_add_one_eq_two, map_ofNat]
  | one => simp [Polynomial.Chebyshev.C_one]
  | more n ih₁ ih₂ =>
    have h := Polynomial.Chebyshev.C_add_two ℂ (n : ℤ)
    push_cast at h ih₂ ⊢
    rw [h, map_sub, map_mul, Polynomial.aeval_X, ih₂, ih₁]
    have h₁ : a * b ^ (n + 1) = b ^ n := by rw [pow_succ', ← mul_assoc, hab, one_mul]
    have h₂ : b * a ^ (n + 1) = a ^ n := by rw [pow_succ', ← mul_assoc, hba, one_mul]
    rw [add_mul, mul_add, mul_add, h₁, h₂, ← pow_succ', ← pow_succ', add_add_add_comm,
      add_comm (a ^ n) (b ^ n)]
    abel

/-- If `aⁿ = c · 1` with `c ≠ 0` and `b` is a two-sided inverse of `a`, then `bⁿ = c⁻¹ · 1`. -/
theorem pow_eq_inv_smul_one {A : Type*} [Ring A] [Algebra ℂ A] {a b : A} (hab : a * b = 1)
    (hba : b * a = 1) {n : ℕ} {c : ℂ} (hc : c ≠ 0) (ha : a ^ n = c • 1) : b ^ n = c⁻¹ • 1 := by
  have h : c • b ^ n = 1 := by
    have h₁ : b ^ n * a ^ n = 1 := by rw [← Commute.mul_pow (hba.trans hab.symm), hba, one_pow]
    rwa [ha, mul_smul_comm, mul_one] at h₁
  rw [← h, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- `r_{x,y}(X) r_{x,y}(X⁻¹) = 1`. -/
theorem schrodingerRep_X_mul_inv (x y : ℂˣ) :
    schrodingerRep q hq x y (monomial ℂ q 𝔚 ![1, 0]) *
      schrodingerRep q hq x y (monomial ℂ q 𝔚 ![-1, 0]) = 1 := by
  refine LinearMap.ext fun f => funext fun j => ?_
  simp [schrodingerRep, monomial]
  field_simp

/-- `r_{x,y}(X⁻¹) r_{x,y}(X) = 1`. -/
theorem schrodingerRep_X_inv_mul (x y : ℂˣ) :
    schrodingerRep q hq x y (monomial ℂ q 𝔚 ![-1, 0]) *
      schrodingerRep q hq x y (monomial ℂ q 𝔚 ![1, 0]) = 1 := by
  refine LinearMap.ext fun f => funext fun j => ?_
  simp [schrodingerRep, monomial]
  field_simp

/-- `r_{x,y}(Y) r_{x,y}(Y⁻¹) = 1`. -/
theorem schrodingerRep_Y_mul_inv (x y : ℂˣ) :
    schrodingerRep q hq x y (monomial ℂ q 𝔚 ![0, 1]) *
      schrodingerRep q hq x y (monomial ℂ q 𝔚 ![0, -1]) = 1 := by
  refine LinearMap.ext fun f => funext fun j => ?_
  simp [schrodingerRep, monomial]

/-- `r_{x,y}(Y⁻¹) r_{x,y}(Y) = 1`. -/
theorem schrodingerRep_Y_inv_mul (x y : ℂˣ) :
    schrodingerRep q hq x y (monomial ℂ q 𝔚 ![0, -1]) *
      schrodingerRep q hq x y (monomial ℂ q 𝔚 ![0, 1]) = 1 := by
  refine LinearMap.ext fun f => funext fun j => ?_
  simp [schrodingerRep, monomial]

/-- Test, Chebyshev form: `T_N(r_{x,y}(X + X⁻¹)) = (x^N + x^{-N}) · 1`. -/
theorem schrodingerRep_chebyshev_X (x y : ℂˣ) :
    Polynomial.aeval (schrodingerRep q hq x y (monomial ℂ q 𝔚 ![1, 0] +
      monomial ℂ q 𝔚 ![-1, 0])) (Polynomial.Chebyshev.C ℂ N) =
      ((x : ℂ) ^ N + ((x : ℂ) ^ N)⁻¹) • 1 := by
  have hX := schrodingerRep_X_pow q hq x y
  rw [map_add, aeval_chebyshevC_add (schrodingerRep_X_mul_inv q hq x y)
    (schrodingerRep_X_inv_mul q hq x y), hX, pow_eq_inv_smul_one (schrodingerRep_X_mul_inv q hq x y)
    (schrodingerRep_X_inv_mul q hq x y) (pow_ne_zero _ x.ne_zero) hX, add_smul]

/-- Test, Chebyshev form: `T_N(r_{x,y}(Y + Y⁻¹)) = (y^N + y^{-N}) · 1`. -/
theorem schrodingerRep_chebyshev_Y (x y : ℂˣ) :
    Polynomial.aeval (schrodingerRep q hq x y (monomial ℂ q 𝔚 ![0, 1] +
      monomial ℂ q 𝔚 ![0, -1])) (Polynomial.Chebyshev.C ℂ N) =
      ((y : ℂ) ^ N + ((y : ℂ) ^ N)⁻¹) • 1 := by
  have hY := schrodingerRep_Y_pow q hq x y
  rw [map_add, aeval_chebyshevC_add (schrodingerRep_Y_mul_inv q hq x y)
    (schrodingerRep_Y_inv_mul q hq x y), hY, pow_eq_inv_smul_one (schrodingerRep_Y_mul_inv q hq x y)
    (schrodingerRep_Y_inv_mul q hq x y) (pow_ne_zero _ y.ne_zero) hY, add_smul]

/-- Degenerate case `N = 1` (`q = 1`, `V = ℂ`): `r_{x,y}(X) = x · 1`, the character `(x, y)`. -/
theorem schrodingerRep_one_X (x y : ℂˣ) :
    schrodingerRep (N := 1) 1 (one_pow 1) x y (monomial ℂ 1 𝔚 ![1, 0]) = (x : ℂ) • 1 := by
  refine LinearMap.ext fun f => funext fun j => ?_
  obtain rfl := Subsingleton.elim j 0
  simp [schrodingerRep, monomial]

/-- `e_0 ∈ V^+`. -/
theorem single_zero_mem_signSpace_one : Pi.single 0 1 ∈ schrodingerSignSpace N 1 := by
  rw [schrodingerSignSpace, Module.End.mem_eigenspace_iff]
  funext j
  simp [LinearMap.funLeft_apply, Pi.single_apply]

/-- `e_0 ∉ V^-`. -/
theorem single_zero_not_mem_signSpace_neg_one : Pi.single 0 1 ∉ schrodingerSignSpace N (-1) := by
  rw [schrodingerSignSpace, Module.End.mem_eigenspace_iff]
  intro h
  have := congrFun h 0
  norm_num [LinearMap.funLeft_apply] at this

/-- Degenerate case: `V^- = 0` on `ℂ^{ℤ/2}` (`-i = i` for every `i`), so `ρ^-` acts on the zero
space. -/
theorem schrodingerSignSpace_two_neg : schrodingerSignSpace 2 (-1) = ⊥ := by
  refine eq_bot_iff.2 fun f hf => ?_
  rw [schrodingerSignSpace, Module.End.mem_eigenspace_iff] at hf
  refine (Submodule.mem_bot ℂ).2 (funext fun j => ?_)
  have h := congrFun hf j
  simp only [LinearMap.funLeft_apply, ZMod.neg_eq_self_mod_two, Units.val_neg, Units.val_one,
    Int.cast_neg, Int.cast_one, Pi.smul_apply, smul_eq_mul, neg_mul, one_mul] at h
  simpa [CharZero.eq_neg_self_iff] using h

/-- `X + X⁻¹ ∈ W_q^+`. -/
theorem X_add_X_inv_mem : monomial ℂ q 𝔚 ![1, 0] + monomial ℂ q 𝔚 (-![1, 0]) ∈ W⁺[q] :=
  (AlgHom.mem_equalizer _ _ _).2 (by
    simp [LinearMap.BilinForm.QuantumTorus.map, monomial, add_comm])

/-- `ρ^+_{1,-1}(X + X⁻¹) v_0^+ = 2 ε₁ v_0^+ = 2 v_0^+` on `v_0^+ = e_0`. -/
theorem schrodingerSignRep_M_single :
    (schrodingerSignRep q hq 1 (-1) 1 ⟨_, X_add_X_inv_mem q⟩
      ⟨Pi.single 0 1, single_zero_mem_signSpace_one⟩ : ZMod N → ℂ) = (2 : ℂ) • Pi.single 0 1 := by
  funext j
  by_cases hj : j = 0 <;>
    simp [schrodingerSignRep, schrodingerRep, monomial, hj, one_add_one_eq_two]

/-- `Y + Y⁻¹ ∈ W_q^+`. -/
theorem Y_add_Y_inv_mem : monomial ℂ q 𝔚 ![0, 1] + monomial ℂ q 𝔚 (-![0, 1]) ∈ W⁺[q] :=
  (AlgHom.mem_equalizer _ _ _).2 (by
    simp [LinearMap.BilinForm.QuantumTorus.map, monomial, add_comm])

/-- The `L`-action: `ρ^+_{ε₁,ε₂}(Y + Y⁻¹) v_0^+ = ε₂ (e_1 + e_{-1})` on `v_0^+ = e_0`. -/
theorem schrodingerSignRep_L_single (ε₁ ε₂ : ℤˣ) :
    (schrodingerSignRep q hq ε₁ ε₂ 1 ⟨_, Y_add_Y_inv_mem q⟩
      ⟨Pi.single 0 1, single_zero_mem_signSpace_one⟩ : ZMod N → ℂ) =
      ((ε₂ : ℤ) : ℂ) • (Pi.single 1 1 + Pi.single (-1) 1) := by
  funext j
  simp [schrodingerSignRep, schrodingerRep, monomial, Pi.single_apply]
  simp only [sub_eq_zero, add_eq_zero_iff_eq_neg]
  rcases Int.units_eq_one_or ε₂ with rfl | rfl <;> split_ifs <;> simp

end Schrodinger

section Fibre

open QuantumSl2 QuantumSl2.BorelDouble ComplementaryLemmas.BorelDouble

/-- For `N = 1`, the fibre over the pair of `diag (2, 1/2)` and the unit matrix is one point. -/
theorem coverFiber_one_of_eq_diagonal (g : TriangularPair ℚ) (h₁ : g.1.1.1 = !![2, 0; 0, 1 / 2])
    (h₂ : g.1.2 = 1) : g.coverFiber 1 = {(-5 / 2, 2)} := by
  ext p
  have h : g.phi.1 = !![2, 0; 0, 1 / 2] := by rw [TriangularPair.phi, h₂, inv_one, one_mul, h₁]
  simp only [TriangularPair.coverFiber, Set.mem_ofPred_eq, h, h₂, one_mul, h₁, Nat.cast_one,
    Polynomial.Chebyshev.C_one, Polynomial.eval_X, pow_one, Set.mem_singleton_iff, Prod.ext_iff]
  norm_num [Matrix.trace_fin_two]

/-- For odd `N`, the fibre over the pair of unit matrices contains `(-2, 1)`. -/
theorem neg_two_one_mem_coverFiber {k : Type*} [Field k] {N : ℕ} (hN : Odd N) (g : TriangularPair k)
    (hg : g.1 = 1) : (-2, 1) ∈ g.coverFiber N := by
  simp [TriangularPair.coverFiber, TriangularPair.phi, hg, Polynomial.Chebyshev.C_eval_neg,
    Polynomial.Chebyshev.C_eval_two, hN.neg_one_pow]

/-- The fibre over `g` consists of the values of `γ = -(q - q⁻¹)² C H` and `H = K^(-1/2) L^(-1/2)`
at the central characters of `D_q B` over `g`. -/
theorem mem_coverFiber_iff_exists_character {k : Type*} [Field k] [IsAlgClosed k] {q : kˣ} {N : ℕ}
    (hq : IsPrimitiveRoot (q : k) N) (hN : Odd N) (hN1 : N ≠ 1) (g : TriangularPair k)
    (hγ : -(((q : k) - ((q⁻¹ : kˣ) : k)) ^ 2 • (casimir q * boundaryElement q)) ∈
      Subalgebra.center k (BorelDouble q)) (p : k × k) :
    p ∈ g.coverFiber N ↔ ∃ χ : Subalgebra.center k (BorelDouble q) →ₐ[k] k,
      TriangularPair.ofCharacter q N
        (χ.comp (Subalgebra.inclusion (adjoin_pow_le_center q hq hN hN1))) = g ∧
      χ ⟨_, hγ⟩ = p.1 ∧ χ ⟨boundaryElement q, boundaryElement_mem_center q⟩ = p.2 :=
  (exists_character_center_iff hq hN hN1 g hγ).symm

end Fibre

section PlaneSpinWitness

open scoped Real

namespace PlaneSpin

/-- The punctured plane `ℂ*`. -/
abbrev Punctured : Type := {z : ℂ // z ≠ 0}

/-- The squaring map of `ℂ*`. -/
def sqMap (z : Punctured) : Punctured := ⟨z.1 ^ 2, pow_ne_zero 2 z.2⟩

theorem isCoveringMap_sqMap : IsCoveringMap sqMap := isCoveringMap_npow (𝕜 := ℂ) 2 (by norm_num)

/-- Negation on `ℂ*`, the deck transformation of `sqMap`. -/
def negP (z : Punctured) : Punctured := ⟨-z.1, neg_ne_zero.2 z.2⟩

theorem sqMap_negP (z : Punctured) : sqMap (negP z) = sqMap z := Subtype.ext (by simp [sqMap, negP])

theorem negP_ne (z : Punctured) : negP z ≠ z := fun h => z.2 (by
  have := congrArg Subtype.val h
  simp only [negP] at this
  linear_combination -this / 2)

/-- The principal square root on `ℂ*`. -/
def sqRoot (y : Punctured) : Punctured :=
  ⟨y.1 ^ ((2 : ℂ)⁻¹), by rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => y.2 h.1⟩

theorem sqMap_sqRoot (y : Punctured) : sqMap (sqRoot y) = y :=
  Subtype.ext (by simp [sqMap, sqRoot])

theorem eq_sqRoot_or (y e : Punctured) (he : sqMap e = y) :
    e = sqRoot y ∨ e = negP (sqRoot y) := by
  have h := congrArg Subtype.val (he.trans (sqMap_sqRoot y).symm)
  simp only [sqMap] at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
  · exact .inl (Subtype.ext h)
  · exact .inr (Subtype.ext h)

theorem negP_negP (z : Punctured) : negP (negP z) = z := Subtype.ext (by simp [negP])

/-- `negP` as a continuous map. -/
def negPMap : C(Punctured, Punctured) :=
  ⟨negP, (continuous_neg.comp continuous_subtype_val).subtype_mk _⟩

@[simp] theorem negPMap_apply (z : Punctured) : negPMap z = negP z := rfl

/-- The sign of a square root `e` of `y`: `+1` at the principal root, `-1` at the other. -/
def rootSign (y e : Punctured) : ℤˣ := if e = sqRoot y then 1 else -1

theorem rootSign_sqRoot (y : Punctured) : rootSign y (sqRoot y) = 1 := if_pos rfl

theorem rootSign_negP_sqRoot (y : Punctured) : rootSign y (negP (sqRoot y)) = -1 :=
  if_neg (negP_ne _)

theorem rootSign_negP (y e : Punctured) (he : sqMap e = y) :
    rootSign y (negP e) = -rootSign y e := by
  rcases eq_sqRoot_or y e he with rfl | rfl
  · rw [rootSign_sqRoot, rootSign_negP_sqRoot]
  · rw [negP_negP, rootSign_sqRoot, rootSign_negP_sqRoot, neg_neg]

/-- Monodromy through `sqMap` commutes with the deck transformation `negP`. -/
theorem monodromy_negP {a b : Punctured} (δ : Path.Homotopic.Quotient a b)
    (e : sqMap ⁻¹' {a}) :
    (isCoveringMap_sqMap.monodromy δ ⟨negP e, (sqMap_negP e.1).trans e.2⟩ : Punctured) =
      negP (isCoveringMap_sqMap.monodromy δ e) := by
  obtain ⟨δ⟩ := δ
  change isCoveringMap_sqMap.liftPath δ (negP e) _ 1 =
    negP (isCoveringMap_sqMap.liftPath δ e _ 1)
  have h0 : δ 0 = sqMap e := δ.source.trans e.2.symm
  have key : negPMap.comp (isCoveringMap_sqMap.liftPath δ e h0) =
      isCoveringMap_sqMap.liftPath δ (negP e) (h0.trans (sqMap_negP e.1).symm) :=
    (isCoveringMap_sqMap.eq_liftPath_iff' _).2 ⟨funext fun t => by
      simpa [sqMap_negP] using congrFun (isCoveringMap_sqMap.liftPath_lifts δ e h0) t,
      by simp [isCoveringMap_sqMap.liftPath_zero]⟩
  exact (DFunLike.congr_fun key 1).symm

/-- The monodromy of a path read off an explicit lift. -/
theorem monodromy_eq_of_lift {a b : Punctured} (P : Path a b) (Γ : C(unitInterval, Punctured))
    (hΓ : sqMap ∘ Γ = P) (e : sqMap ⁻¹' {a}) (h0 : Γ 0 = e) :
    (isCoveringMap_sqMap.monodromy (Path.Homotopic.Quotient.mk P) e : Punctured) = Γ 1 := by
  change isCoveringMap_sqMap.liftPath P e _ 1 = Γ 1
  have key : Γ = isCoveringMap_sqMap.liftPath P e (P.source.trans e.2.symm) :=
    (isCoveringMap_sqMap.eq_liftPath_iff' _).2 ⟨hΓ, h0⟩
  exact (DFunLike.congr_fun key 1).symm

/-- A loop whose lift through `sqMap` ends at the other square root has sign `-1`. -/
theorem rootSign_monodromy_of_lift {a : Punctured} (P : Path a a)
    (Γ : C(unitInterval, Punctured)) (hΓ : sqMap ∘ Γ = P) (h1 : Γ 1 = negP (Γ 0)) :
    rootSign a (isCoveringMap_sqMap.monodromy (Path.Homotopic.Quotient.mk P)
      ⟨sqRoot a, sqMap_sqRoot a⟩) = -1 := by
  have hsq : sqMap (Γ 0) = a := (congrFun hΓ 0).trans P.source
  rcases eq_sqRoot_or a _ hsq with h | h
  · rw [monodromy_eq_of_lift P Γ hΓ _ h, h1, h, rootSign_negP_sqRoot]
  · rw [monodromy_eq_of_lift P (negPMap.comp Γ) (by
      funext t; simpa [sqMap_negP] using congrFun hΓ t) _ (by simp [h, negP_negP])]
    simp [h1, h, negP_negP, rootSign_negP_sqRoot]

open Complex in
/-- `cos θ • u + sin θ • u' = α e^{iθ} + β e^{-iθ}`, `α = (u - iu')/2`, `β = (u + iu')/2`. -/
theorem cos_smul_add_sin_smul (u u' : ℂ) (θ : ℝ) :
    Real.cos θ • u + Real.sin θ • u' =
      (u - I * u') / 2 * exp (θ * I) + (u + I * u') / 2 * exp (-(θ * I)) := by
  rw [← neg_mul, exp_mul_I, exp_mul_I, cos_neg, sin_neg, Complex.real_smul, Complex.real_smul,
    ofReal_cos, ofReal_sin]
  linear_combination (sin (θ : ℂ) * u') * I_sq

open Complex in
/-- An explicit square root of `α e^{2πist} + β e^{-2πist}` (`s = ±1`, `|β| < |α|`) along
`t ∈ ℝ`, changing sign from `t = 0` to `t = 1`. -/
theorem exists_sqrt_lift_aux (α β : ℂ) (s : ℝ) (hs : s = 1 ∨ s = -1) (h : ‖β‖ < ‖α‖) :
    ∃ L : ℝ → ℂ, Continuous L ∧
      (∀ t : ℝ, L t ^ 2 = α * exp (↑(2 * π * s * t) * I) + β * exp (-(↑(2 * π * s * t) * I))) ∧
      L 1 = -L 0 := by
  have hα : α ≠ 0 := by rintro rfl; simp at h; linarith [norm_nonneg β]
  set r := β / α
  have hr : ‖r‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.2 hα)]; exact h
  let z : ℝ → ℂ := fun t => 1 + r * exp (-(↑(4 * π * s * t) * I))
  have hz (t : ℝ) : 0 < (z t).re := by
    have h1 : ‖r * exp (-(↑(4 * π * s * t) * I))‖ = ‖r‖ := by
      rw [norm_mul, ← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, mul_one]
    have h2 := neg_abs_le (r * exp (-(↑(4 * π * s * t) * I))).re
    have h3 := abs_re_le_norm (r * exp (-(↑(4 * π * s * t) * I)))
    simp only [z, add_re, one_re]
    linarith
  refine ⟨fun t => α ^ ((2 : ℂ)⁻¹) * exp (↑(π * s * t) * I) * z t ^ ((2 : ℂ)⁻¹), ?_, ?_, ?_⟩
  · refine continuous_iff_continuousAt.2 fun t => ?_
    refine ContinuousAt.mul (by fun_prop) ?_
    exact (continuousAt_cpow_const (Or.inl (hz t))).comp (f := z) (by fun_prop)
  · intro t
    have hsq (w : ℂ) : (w ^ ((2 : ℂ)⁻¹)) ^ 2 = w := by
      simp
    rw [mul_pow, mul_pow, hsq, hsq, ← exp_nat_mul]
    have e1 : exp (↑(2 : ℕ) * (↑(π * s * t) * I)) = exp (↑(2 * π * s * t) * I) := by
      congr 1; push_cast; ring
    have e2 : exp (↑(2 * π * s * t) * I) * exp (-(↑(4 * π * s * t) * I)) =
        exp (-(↑(2 * π * s * t) * I)) := by
      rw [← exp_add]; congr 1; push_cast; ring
    rw [e1]
    simp only [z, r]
    rw [mul_add, mul_one, ← e2]
    field_simp
  · have hpi : exp (↑(π * s * 1) * I) = -1 := by
      rcases hs with rfl | rfl <;> push_cast
      · simp
      · simp
    have h4 : exp (-(↑(4 * π * s * 1) * I)) = exp (-(↑(4 * π * s * 0) * I)) := by
      rw [exp_eq_exp_iff_exists_int]
      rcases hs with rfl | rfl
      · exact ⟨-2, by push_cast; ring⟩
      · exact ⟨2, by push_cast; ring⟩
    simp only [z, hpi, h4]
    push_cast
    simp

open Complex in
/-- For `u, u'` linearly independent over `ℝ`, `|u - iu'| ≠ |u + iu'|`. -/
theorem norm_ne_of_linearIndependent (u u' : ℂ) (hu : LinearIndependent ℝ ![u, u']) :
    ‖(u - I * u') / 2‖ ≠ ‖(u + I * u') / 2‖ := by
  intro h
  have h2 : normSq ((u - I * u') / 2) = normSq ((u + I * u') / 2) := by
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq, h]
  have hdet : u.re * u'.im - u.im * u'.re = 0 := by
    simp only [normSq_apply, div_re, div_im, sub_re, sub_im, add_re, add_im, mul_re, mul_im,
      I_re, I_im] at h2
    norm_num at h2
    nlinarith [h2]
  rw [LinearIndependent.pair_iff] at hu
  have key (a b : ℝ) (hab : a • u + b • u' = 0) (hne : a ≠ 0 ∨ b ≠ 0) : False := by
    obtain ⟨ha, hb⟩ := hu a b hab
    rcases hne with hne | hne <;> contradiction
  by_cases hb : u.im = 0 ∧ u'.im = 0
  · by_cases ha : u.re = 0 ∧ u'.re = 0
    · exact key 1 0 (by apply Complex.ext <;> simp [ha.1, hb.1]) (.inl one_ne_zero)
    · refine key u'.re (-u.re) (by apply Complex.ext <;> simp [hb.1, hb.2]; ring) ?_
      by_contra! hc; exact ha ⟨neg_eq_zero.1 hc.2, hc.1⟩
  · refine key u'.im (-u.im) (by
      apply Complex.ext <;> simp
      all_goals first | ring1 | linear_combination hdet) ?_
    by_contra! hc; exact hb ⟨neg_eq_zero.1 hc.2, hc.1⟩

open Complex in
/-- The fibre loop `t ↦ cos(2πt) u + sin(2πt) u'` has a continuous square root that changes sign
from `t = 0` to `t = 1`: it winds an odd number of times around `0`. -/
theorem exists_sqrt_lift (u u' : ℂ) (hu : LinearIndependent ℝ ![u, u']) :
    ∃ L : ℝ → ℂ, Continuous L ∧
      (∀ t : ℝ, L t ^ 2 = Real.cos (2 * π * t) • u + Real.sin (2 * π * t) • u') ∧
      L 1 = -L 0 := by
  rcases lt_or_gt_of_ne (norm_ne_of_linearIndependent u u' hu) with h | h
  · obtain ⟨L, hL, hsq, h1⟩ := exists_sqrt_lift_aux _ _ (-1) (.inr rfl) h
    refine ⟨L, hL, fun t => ?_, h1⟩
    rw [hsq, cos_smul_add_sin_smul, add_comm]
    congr 3 <;> push_cast <;> ring
  · obtain ⟨L, hL, hsq, h1⟩ := exists_sqrt_lift_aux _ _ 1 (.inl rfl) h
    refine ⟨L, hL, fun t => ?_, h1⟩
    rw [hsq, cos_smul_add_sin_smul]
    congr 3 <;> push_cast <;> ring

/-- The fibre coordinate `Uℂ → ℂ*`, `(x, v) ↦ v`. -/
def fibreMap : C(TangentBundle.nonzero 𝓘(ℝ, ℂ) ℂ, Punctured) :=
  ⟨fun v => ⟨v.1.2, v.2⟩, ((continuous_snd.comp
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).continuous).comp
      continuous_subtype_val).subtype_mk _⟩

/-- The sign of a class of paths `γ : v ⟶ w` of `Uℂ`: `+1` if the lift of its fibre coordinate
through `z ↦ z²` from the principal root of `v` ends at the principal root of `w`, else `-1`. -/
def planeSign {x y : FundamentalGroupoid (TangentBundle.nonzero 𝓘(ℝ, ℂ) ℂ)} (γ : x ⟶ y) : ℤˣ :=
  rootSign (fibreMap y.as)
    (isCoveringMap_sqMap.monodromy (γ.map fibreMap) ⟨sqRoot (fibreMap x.as), sqMap_sqRoot _⟩)

theorem planeSign_comp {x y z : FundamentalGroupoid (TangentBundle.nonzero 𝓘(ℝ, ℂ) ℂ)}
    (γ : x ⟶ y) (δ : y ⟶ z) : planeSign (γ ≫ δ) = planeSign γ * planeSign δ := by
  have hm : (γ ≫ δ).map fibreMap = (γ.map fibreMap).trans (δ.map fibreMap) :=
    (FundamentalGroupoid.map fibreMap).map_comp γ δ
  simp only [planeSign, hm, IsCoveringMap.monodromy_trans_apply]
  obtain ⟨e, he⟩ : ∃ e, isCoveringMap_sqMap.monodromy (γ.map fibreMap)
      ⟨sqRoot (fibreMap x.as), sqMap_sqRoot _⟩ = e := ⟨_, rfl⟩
  rw [he]
  rcases eq_sqRoot_or _ e.1 e.2 with h | h
  · obtain rfl : e = ⟨sqRoot _, sqMap_sqRoot _⟩ := Subtype.ext h
    rw [rootSign_sqRoot, one_mul]
  · obtain rfl : e = ⟨negP (sqRoot _), (sqMap_negP _).trans (sqMap_sqRoot _)⟩ := Subtype.ext h
    rw [monodromy_negP _ ⟨sqRoot _, sqMap_sqRoot _⟩,
      rootSign_negP _ _ (IsCoveringMap.monodromy _ _ _).2, rootSign_negP_sqRoot, neg_one_mul]

theorem planeSign_fibre (x : ℂ) (u u' : ℂ) (hu : LinearIndependent ℝ ![u, u'])
    (v : TangentBundle.nonzero 𝓘(ℝ, ℂ) ℂ) (c : Path v v)
    (hc : ∀ t : unitInterval, (c t : TangentBundle 𝓘(ℝ, ℂ) ℂ) =
      ⟨x, Real.cos (2 * π * t) • u + Real.sin (2 * π * t) • u'⟩) :
    planeSign (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk c)) = -1 := by
  obtain ⟨L, hLc, hL2, hL1⟩ := exists_sqrt_lift u u' hu
  have hw (t : unitInterval) :
      (c t).1.2 = Real.cos (2 * π * t) • u + Real.sin (2 * π * t) • u' := by
    rw [hc t]
  have hne (t : unitInterval) : L t ≠ 0 := fun h0 => (c t).2 (by
    have h : L t ^ 2 = 0 := by rw [h0]; exact zero_pow two_ne_zero
    exact (hw t).trans ((hL2 t).symm.trans h))
  let Γ : C(unitInterval, Punctured) :=
    ⟨fun t => ⟨L t, hne t⟩, (hLc.comp continuous_subtype_val).subtype_mk _⟩
  exact rootSign_monodromy_of_lift (c.map fibreMap.continuous) Γ
    (funext fun t => Subtype.ext (by
      exact (hL2 t).trans (hw t).symm))
    (Subtype.ext (by simp [Γ, negP, hL1]))

end PlaneSpin

/-- The spin structure of the plane `ℂ = ℝ²` (Johnson's, unique since `H¹(Uℂ; ℤ/2) = ℤ/2`):
the sign of a class of paths of `Uℂ = ℂ × ℂ*` is the monodromy of its fibre coordinate through
the square-root double cover of `ℂ*`, so a loop winding `n` times in a fibre has sign `(-1)^n`.
Catalogue: qt-def-relative-spin-structure. -/
def planeSpin_prepWitness : RelativeSpinCocycle 𝓘(ℝ, ℂ) ℂ where
  sign := PlaneSpin.planeSign
  sign_comp := PlaneSpin.planeSign_comp
  sign_fibre := PlaneSpin.planeSign_fibre

/-- The plane spin cocycle is `-1` on the fibre loop `t ↦ e^{2πit}` over `0`.
Catalogue: qt-def-relative-spin-structure. -/
theorem planeSpin_prepWitness_sign_fibreLoop :
    planeSpin_prepWitness.sign
      (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk fibreLoop)) = -1 := by
  have hli : LinearIndependent ℝ ![(1 : ℂ), Complex.I] := by
    simpa only [Complex.coe_basisOneI] using Complex.basisOneI.linearIndependent
  exact planeSpin_prepWitness.sign_fibre 0 1 Complex.I hli basePoint fibreLoop (fun t => rfl)

end PlaneSpinWitness

end Skein.ShadowSanity
