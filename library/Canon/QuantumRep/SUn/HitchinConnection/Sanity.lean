/-
Tests for Hitchin's tensor, Hitchin's connection and the induced connection on endomorphisms.
-/
import Canon.QuantumRep.SUn.HitchinConnection
import Canon.QuantumRep.SUn.HitchinFlatness
import Canon.Lemmas.AdditionalLemmas.PrequantisedPlane
import Canon.Geometry.Manifold.FlatConnection.SUnModuli.Sanity
import Canon.Lemmas.Manifold.FlatKahlerPlane
import Mathlib.Analysis.Complex.Basic

/-!
# Tests for Hitchin's tensor and connection

On the complex line with `ω(x, y) = Im (x̄ y)` the variation `J' = conjugation` has the bivector
`-2i ∂_z ⊗ ∂_z`; the combination of the formula turns the curvature term into `-√-1/2`; the
connection obeys the rule of Leibniz, has the covariantly constant families as projectively
parallel ones, and the connection on endomorphisms is the commutator and is linear over functions.
On the prequantised plane the formula, read in Hamiltonian coordinates, solves Hitchin's equation,
and with a non-zero Ricci constant only with this sign of its first order term.
The Fubini–Study plane has the Ricci potentials of the constants one and two, and no constant one
but zero; on a compact connected manifold the potential of a complex structure is unique.

The sections of the endomorphism bundle can be added and composed, take smooth sections of the
Verlinde bundle to smooth sections, and are the same at all the markings of a point.
-/

noncomputable section

namespace QuantumRep.SUn.HitchinConnection.Sanity

open FlatConnection
open scoped Manifold ContDiff MatrixGroups Real ComplexConjugate

/-- The covector `ω(·, Y)` of the standard form `ω(x, y) = Im (x̄ y)` on the complex line. -/
def lineCovector (Y : ℂ) : ℂ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (Y.im • Complex.reCLM - Y.re • Complex.imCLM)

theorem lineCovector_apply (Y X : ℂ) : lineCovector Y X = (conj X * Y).im := by
  simp [lineCovector, Complex.mul_im]
  ring

/-- The part of a covector of the complex line that is complex linear, evaluated at `1`. -/
def holomorphicPart : (ℂ →L[ℝ] ℂ) →ₗ[ℂ] ℂ where
  toFun α := (1 / 2 : ℂ) * (α 1 - Complex.I * α Complex.I)
  map_add' α β := by simp; ring
  map_smul' a α := by simp; ring

/-- The bivector `-2i ∂_z ⊗ ∂_z`. -/
def lineBivector : LinearMap.BilinForm ℂ (ℂ →L[ℝ] ℂ) :=
  (-2 * Complex.I) • holomorphicPart.smulRight holomorphicPart

theorem lineBivector_apply (α β : ℂ →L[ℝ] ℂ) :
    lineBivector α β = -2 * Complex.I * (holomorphicPart α * holomorphicPart β) := by
  simp [lineBivector]

theorem apply_eq (α : ℂ →L[ℝ] ℂ) (z : ℂ) :
    α z = (z.re : ℂ) * α 1 + (z.im : ℂ) * α Complex.I := by
  have h : z = z.re • (1 : ℂ) + z.im • Complex.I := by simp
  have h2 : α (z.re • (1 : ℂ) + z.im • Complex.I) = z.re • α 1 + z.im • α Complex.I := by
    rw [map_add, map_smul, map_smul]
  rw [← h] at h2
  simpa [Complex.real_smul] using h2

/-- The bivector of the deformation of the standard complex structure by conjugation. -/
theorem isContractedBivector_line :
    IsContractedBivector (fun X => Complex.I * X) (fun Y => conj Y) lineCovector
      lineBivector where
  symm α β := by rw [lineBivector_apply, lineBivector_apply, mul_comm (holomorphicPart α)]
  vanish α β h := by
    have h1 := h 1
    rw [mul_one] at h1
    have h0 : holomorphicPart α = 0 := by
      show (1 / 2 : ℂ) * (α 1 - Complex.I * α Complex.I) = 0
      rw [h1]
      linear_combination (1 / 2 : ℂ) * α 1 * Complex.I_mul_I
    rw [lineBivector_apply, h0]
    ring
  contract α Y := by
    have hY : holomorphicPart (lineCovector Y) =
        (1 / 2 : ℂ) * ((Y.im : ℂ) + Complex.I * Y.re) := by
      show (1 / 2 : ℂ) * (lineCovector Y 1 - Complex.I * lineCovector Y Complex.I) = _
      rw [lineCovector_apply, lineCovector_apply]
      simp
    rw [lineBivector_apply, hY, apply_eq α (conj Y), apply_eq α (Complex.I * conj Y)]
    show -2 * Complex.I * ((1 / 2 : ℂ) * (α 1 - Complex.I * α Complex.I) * _) = _
    simp
    linear_combination (-(1 / 2 : ℂ) * (Y.re : ℂ) * (α 1 - Complex.I * α Complex.I) +
      (1 / 2 : ℂ) * (Y.im : ℂ) * α Complex.I) * Complex.I_mul_I

/-- The value at `(dx, dx)` is `-i/2`. -/
theorem lineBivector_dx : lineBivector (Complex.ofRealCLM.comp Complex.reCLM)
    (Complex.ofRealCLM.comp Complex.reCLM) = -Complex.I / 2 := by
  rw [lineBivector_apply]
  simp [holomorphicPart]
  ring

/-- The zero bivector does not belong to this deformation. -/
theorem not_isContractedBivector_zero :
    ¬ IsContractedBivector (fun X => Complex.I * X) (fun Y => conj Y) lineCovector 0 := by
  intro h
  have := h.contract (Complex.ofRealCLM.comp Complex.reCLM) 1
  simp at this

/-- The bivector of the opposite sign does not belong to this deformation. -/
theorem not_isContractedBivector_neg :
    ¬ IsContractedBivector (fun X => Complex.I * X) (fun Y => conj Y) lineCovector
      (-lineBivector) := by
  intro h
  have h1 := h.contract (Complex.ofRealCLM.comp Complex.reCLM) 1
  have h2 := isContractedBivector_line.contract (Complex.ofRealCLM.comp Complex.reCLM) 1
  simp only [LinearMap.neg_apply] at h1
  rw [h2] at h1
  simp at h1
  norm_num at h1

/-- The evaluation of a covector of the complex line at `1`. -/
def evalOne : (ℂ →L[ℝ] ℂ) →ₗ[ℂ] ℂ where
  toFun α := α 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Symmetry is not automatic: when nothing varies and the form is zero, a form on covectors
that is not symmetric has the two other properties. -/
theorem not_isContractedBivector_asymmetric :
    ¬ IsContractedBivector (fun X => Complex.I * X) (fun _ => 0) (fun _ => 0)
      (holomorphicPart.smulRight evalOne) := by
  intro h
  have := h.symm (Complex.ofRealCLM.comp Complex.imCLM) (Complex.ofRealCLM.comp Complex.reCLM)
  simp [holomorphicPart, evalOne] at this

/-- The vanishing on covectors of type `(0, 1)` is not automatic either. -/
theorem not_isContractedBivector_antiholomorphic :
    ¬ IsContractedBivector (fun X => Complex.I * X) (fun _ => 0) (fun _ => 0)
      (evalOne.smulRight evalOne) := by
  intro h
  have := h.vanish (Complex.conjCLE : ℂ →L[ℝ] ℂ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) (by simp)
  simp [evalOne] at this

/-- Twice the first order term cancels the second order term against each other. -/
theorem hitchinCombination_cancel : hitchinCombination 1 0 (-2) 1 0 0 = 0 := by
  simp [hitchinCombination]

/-- The operator is taken at the point that the path has at the given time. -/
theorem derivSubOperator_point (x : Unit) :
    derivSubOperator (fun _ t => t) (fun (a : ℝ) (_ : ℝ) => (a : ℂ) • LinearMap.id)
      (fun (_ : ℝ) (_ : Unit) => (1 : ℂ)) id 3 x = -3 := by
  simp [derivSubOperator]

/-- The derivatives of `x` and of `y` on the plane along the `(1, 0)`-part of `∂_x` are `1/2` and
`-√-1/2`: the paths along `v` and `Iv` carry `x` as `τ` and `0`, and `y` as `0` and `τ`. -/
theorem isHolomorphicDerivative_coordinates :
    IsHolomorphicDerivative id (fun _ => 0) (1 / 2) 0 ∧
      IsHolomorphicDerivative (fun _ => 0) id (-Complex.I / 2) 0 :=
  ⟨⟨1, 0, hasDerivAt_id 0, hasDerivAt_const _ _, by norm_num⟩,
    ⟨0, 1, hasDerivAt_const _ _, hasDerivAt_id 0, by norm_num⟩⟩

/-- The value is unique, and twice its real part is the derivative along the path itself. -/
theorem isHolomorphicDerivative_unique {F F' : ℝ → ℝ} {z z' : ℂ} {t : ℝ}
    (h : IsHolomorphicDerivative F F' z t) (h' : IsHolomorphicDerivative F F' z' t) :
    z = z' ∧ HasDerivAt F (2 * z.re) t := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  obtain ⟨a', b', ha', hb', rfl⟩ := h'
  rw [ha.unique ha', hb.unique hb']
  refine ⟨rfl, ?_⟩
  have e : 2 * (((a' : ℂ) - Complex.I * b') / 2).re = a' := by simp; ring
  rw [e]
  exact ha'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The contracted bivector is unique when the form is non-degenerate. -/
theorem isContractedBivector_unique {J J' : E → E} {cv : E → E →L[ℝ] ℂ}
    {G G' : LinearMap.BilinForm ℂ (E →L[ℝ] ℂ)}
    (hcv : ∀ β, ∃ Y Z, β = cv Y + Complex.I • cv Z)
    (h : IsContractedBivector J J' cv G) (h' : IsContractedBivector J J' cv G') : G = G' := by
  refine LinearMap.ext fun α => LinearMap.ext fun β => ?_
  obtain ⟨Y, Z, rfl⟩ := hcv β
  simp only [map_add, map_smul, h.contract, h'.contract]

/-- The bivector does not see the part of a covector of type `(0, 1)`, on either side. -/
theorem add_conjugateLinear {J J' : E → E} {cv : E → E →L[ℝ] ℂ}
    {G : LinearMap.BilinForm ℂ (E →L[ℝ] ℂ)} (h : IsContractedBivector J J' cv G)
    (α β γ : E →L[ℝ] ℂ) (hγ : ∀ X, γ (J X) = -Complex.I * γ X) :
    G (α + γ) β = G α β ∧ G β (α + γ) = G β α := by
  constructor
  · rw [map_add, LinearMap.add_apply, h.vanish γ β hγ, add_zero]
  · rw [map_add, h.symm β γ, h.vanish γ β hγ, add_zero]

/-- The combination turns the curvature term `4πi(k + l) X` of the equation into `-(i/2) X`. -/
theorem hitchinCombination_curvature (k l : ℕ) (hk : 0 < k) (X : ℂ) :
    hitchinCombination k l (4 * π * Complex.I * ((k : ℂ) + l) * X) 0 0 0 =
      -(Complex.I / 2) * X := by
  have h : ((k : ℂ) + l) ≠ 0 := by
    rw [← Nat.cast_add]
    exact Nat.cast_ne_zero.2 (by omega)
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [hitchinCombination]
  field_simp
  ring

/-- The values of the three terms at small levels. -/
theorem hitchinCombination_values :
    hitchinCombination 1 1 1 0 0 0 = -1 / (16 * π) ∧
      hitchinCombination 1 1 0 1 0 0 = -1 / (8 * π) ∧
      hitchinCombination 3 1 0 0 1 1 = -3 / 4 := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · simp only [hitchinCombination]
    norm_num
    field_simp
    norm_num
  · simp only [hitchinCombination]
    norm_num
    field_simp
  · simp only [hitchinCombination]
    norm_num
    field_simp

/-- The derivative of `τ ↦ τ` less the identity operator at time `3` is `-2`. -/
theorem derivSubOperator_value (x : Unit) :
    derivSubOperator (fun _ t => t) (fun (_ : ℝ) (_ : ℝ) => LinearMap.id)
      (fun (τ : ℝ) (_ : Unit) => (τ : ℂ)) id 3 x = -2 := by
  have h : deriv (fun τ : ℝ => (τ : ℂ)) 3 = 1 :=
    (Complex.ofRealCLM.hasDerivAt (x := (3 : ℝ))).deriv.trans (by simp)
  simp only [derivSubOperator, LinearMap.id_apply, id_eq]
  rw [h]
  norm_num

/-- On a constant section the endomorphism connection is `Φu - uΦ`: for the operators
`u(a, b) = (b, 0)` and `Φ(a, b) = (a, 0)` it sends `(0, 1)` to `(1, 0)`. -/
theorem derivSubOperatorHom_value :
    derivSubOperatorHom (fun _ t => t) (fun (_ : ℝ) (_ : ℝ) =>
      (LinearMap.pi ![LinearMap.proj (1 : Fin 2), 0] : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)))
      (fun (_ : ℝ) (s : Fin 2 → ℂ) => ![s 0, 0]) (fun _ => ![0, 1]) id 0 0 =
      1 := by
  simp [derivSubOperatorHom, derivSubOperator]

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}
  {u : (SurfaceGroupExtension g →* SL(2, ℝ)) →
    (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) →ₗ[ℂ]
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ)}
  {hu : Q.IsHitchinFormula k u} {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} {t : ℝ}

/-- Zero is Hitchin's tensor exactly where the complex structure does not vary. -/
theorem isHitchinTensor_zero_iff (hc : IsSmoothMarkingCurve c) :
    Q.IsHitchinTensor c hc t 0 ↔ ∀ m Y, Q.complexStructureVariation c hc t m Y = 0 := by
  constructor
  · intro h m Y
    ext i
    have e := (h m).contract (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) i)) Y
    simp only [Pi.zero_apply, LinearMap.zero_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply] at e
    have e' := congrArg Complex.re e
    simp at e'
    simpa using e'
  · intro h m
    refine ⟨fun α β => rfl, fun α β _ => rfl, fun α Y => ?_⟩
    have hJ : Q.complexStructure (c t) (hc.1 t) m 0 = 0 := by
      let := Q.charted
      exact map_zero (Q.J (c t) (hc.1 t) m)
    simp [h m Y, hJ]

/-- Where the form of Atiyah and Bott is non-degenerate, Hitchin's tensor is unique: the covectors
`ω(·, Y)` and their multiples by `√-1` span all complex covectors. -/
theorem isHitchinTensor_unique (hc : IsSmoothMarkingCurve c)
    (hnd : ∀ m Y, Q.formCovector m Y = 0 → Y = 0)
    {G G' : irreducibleModuli g n d →
      LinearMap.BilinForm ℂ (EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ)}
    (h : Q.IsHitchinTensor c hc t G) (h' : Q.IsHitchinTensor c hc t G') : G = G' := by
  funext m
  refine isContractedBivector_unique (fun β => ?_) (h m) (h' m)
  let := Q.charted
  let B : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ]
      EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ := Q.symplecticForm m
  let Φ : EuclideanSpace ℝ (Fin (moduliDim g n)) →ₗ[ℝ]
      Module.Dual ℝ (EuclideanSpace ℝ (Fin (moduliDim g n))) :=
    { toFun := fun Y => (B.flip Y).toLinearMap
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
  have hcv : ∀ X Y, Q.formCovector m Y X = ((B X Y : ℝ) : ℂ) := fun _ _ => rfl
  have hΦ : Function.Surjective Φ := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq).symm).1 ((injective_iff_map_eq_zero Φ).2 fun Y hY => hnd m Y ?_)
    refine ContinuousLinearMap.ext fun X => ?_
    have h0 : B X Y = 0 := LinearMap.congr_fun hY X
    rw [hcv, h0, Complex.ofReal_zero]
    rfl
  obtain ⟨Y, hY⟩ := hΦ (Complex.reCLM.comp β).toLinearMap
  obtain ⟨Z, hZ⟩ := hΦ (Complex.imCLM.comp β).toLinearMap
  refine ⟨Y, Z, ContinuousLinearMap.ext fun X => ?_⟩
  have hY' : B X Y = (β X).re := LinearMap.congr_fun hY X
  have hZ' : B X Z = (β X).im := LinearMap.congr_fun hZ X
  calc β X = ((B X Y : ℝ) : ℂ) + Complex.I * ((B X Z : ℝ) : ℂ) := by
        rw [hY', hZ', mul_comm, Complex.re_add_im]
    _ = _ := by rw [← hcv, ← hcv]; rfl

/-- Along a constant path Hitchin's tensor is zero. -/
theorem isHitchinTensor_zero_const (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (hc : IsSmoothMarkingCurve fun _ => h) : Q.IsHitchinTensor (fun _ => h) hc t 0 :=
  (isHitchinTensor_zero_iff hc).2 fun m Y => deriv_const t (Q.complexStructure h (hc.1 t) m Y)

/-- The symbol of Hitchin's operators over a singular moduli space is the value of Hitchin's tensor
at `ω(·, X)` and `ω(·, X)`, where the curvature form is `2π ω`. -/
theorem symbol_eq_hitchinTensor (hM : ¬ HasSmoothModuli g n d) (hc : IsSmoothMarkingCurve c)
    (hH : Q.IsProjectiveHitchinConnection k u)
    {G : irreducibleModuli g n d →
      LinearMap.BilinForm ℂ (EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ)}
    (hG : Q.IsHitchinTensor c hc t G) {s : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ}
        (hs : s ∈ Q.smoothSections k)
    {f : irreducibleModuli g n d → ℝ} (hf : Q.IsSmoothFunction f)
        (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d})
    (X : EuclideanSpace ℝ (Fin (moduliDim g n))) (hfp : f (Q.projIrr p) = 0)
    (hX : ∀ Y, Q.curvatureForm (Q.projIrr p) X Y = Q.dFunction f (Q.projIrr p) Y)
    (hJ : ∀ A B, Q.form (Q.projIrr p) (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p) A) B =
      -Q.form (Q.projIrr p) A (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p) B)) :
    u (c t) (markingVelocity c t) (fun q => (f (Q.projIrr q) ^ 2 : ℝ) * s q) p =
      -((2 * π : ℂ) *
          G (Q.projIrr p) (Q.formCovector (Q.projIrr p) X) (Q.formCovector (Q.projIrr p) X)) /
        (2 * ((k : ℕ) + Nat.gcd n d.val : ℂ)) * s p := by
  have e0 := (hH.hasSymbol hM c hc t).2 s hs f hf p X hfp hX
  beta_reduce at e0
  have e : ∀ Z, Q.formCovector (Q.projIrr p) X Z = (Q.form (Q.projIrr p) Z X : ℂ) := fun _ => rfl
  rw [e0, hitchinSymbolValue, hitchinTensorValue, (hG _).contract]
  simp only [QuantumModuli.curvatureForm, angularForm, Complex.ofReal_mul, Complex.ofReal_ofNat, ← e,
    show ∀ Z, Q.form (Q.projIrr p) Z (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p) X) =
      -Q.form (Q.projIrr p) (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p) Z) X from
      fun Z => by rw [hJ, neg_neg], Complex.ofReal_neg]
  ring

/-- The value that the symbol uses is that of Hitchin's tensor: a bivector `G` with `J' = Gω` has
the value `(ω(J'Y, Y) + √-1 ω(J'Y, JY)) / 2` at the covector `ω(·, Y)`. -/
theorem hitchinTensorValue_eq_contractedBivector {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {J J' : E → E} {η : E → E → ℝ} {covector : E → E →L[ℝ] ℂ}
    {G : LinearMap.BilinForm ℂ (E →L[ℝ] ℂ)} (hG : IsContractedBivector J J' covector G)
    (hcov : ∀ Y Z, covector Y Z = (η Z Y : ℂ)) (hJ : ∀ a b, η (J a) b = -η a (J b)) (Y : E) :
    G (covector Y) (covector Y) = hitchinTensorValue η J J' Y := by
  rw [hG.contract, hcov, hcov, hJ, hitchinTensorValue]
  push_cast
  ring

/-- The connection is the derivative less the operator. -/
theorem hitchinConnection_apply
    {S : (SurfaceGroupExtension g →* SL(2, ℝ)) → {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}
    → ℂ}
    {p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}} {D : ℂ}
        (h : HasDerivAt (fun τ => S (c τ) p) D t) :
    QuantumModuli.hitchinConnection hu S c t p =
      D - u (c t) (markingVelocity c t) (S (c t)) p := by
  simp [QuantumModuli.hitchinConnection, derivSubOperator, h.deriv]

/-- The rule of Leibniz. -/
theorem hitchinConnection_smul
    {S : (SurfaceGroupExtension g →* SL(2, ℝ)) → {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}
    → ℂ}
    {φ : (SurfaceGroupExtension g →* SL(2, ℝ)) → ℂ} {φ' : ℂ}
    (hφ : HasDerivAt (fun τ => φ (c τ)) φ' t)
    (hS : ∀ p, DifferentiableAt ℝ (fun τ => S (c τ) p) t) :
    QuantumModuli.hitchinConnection hu (fun h => φ h • S h) c t =
      φ' • S (c t) + φ (c t) • QuantumModuli.hitchinConnection hu S c t := by
  funext p
  have h1 : deriv (fun τ => φ (c τ) * S (c τ) p) t =
      φ' * S (c t) p + φ (c t) * deriv (fun τ => S (c τ) p) t :=
    (hφ.mul (hS p).hasDerivAt).deriv
  simp only [QuantumModuli.hitchinConnection, derivSubOperator, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, map_smul]
  rw [h1]
  ring

/-- The covariantly constant families are parallel up to scalars for Hitchin's connection. -/
theorem exists_smul_of_isCovariantConstant
    {S : (SurfaceGroupExtension g →* SL(2, ℝ)) → {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}
        → ℂ}
    (hu' : Q.IsHitchinOperator k u) (hS : Q.IsCovariantConstant k u hu' S)
    (hc : IsSmoothMarkingCurve c) :
    ∃ a : ℂ, QuantumModuli.hitchinConnection hu S c t = a • S (c t) := by
  obtain ⟨a, ha⟩ := hS.2.2 c hc t
  refine ⟨a, funext fun p => ?_⟩
  rw [hitchinConnection_apply (ha p)]
  simp

variable {Φ : (SurfaceGroupExtension g →* SL(2, ℝ)) →
    ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) →
    {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ}
  {hΦ : Q.IsEndomorphismSection k Φ}

/-- On a constant family the induced connection is the derivative of `Φ` plus `[Φ, u]`, for an
extension of `Φ` that is linear. -/
theorem endHitchinConnection_const
    (Ψ : (SurfaceGroupExtension g →* SL(2, ℝ)) →
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) →ₗ[ℂ]
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ))
    {hΨ : Q.IsEndomorphismSection k fun h => Ψ h}
        (s : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ)
    {hs : ∀ h hh, s ∈ Q.verlindeFibre k h hh} :
    QuantumModuli.endHitchinConnection hu (fun h => Ψ h) hΨ (fun _ => s) hs c t =
      (fun p => deriv (fun τ => Ψ (c τ) s p) t) +
        (Ψ (c t) (u (c t) (markingVelocity c t) s) -
          u (c t) (markingVelocity c t) (Ψ (c t) s)) := by
  have h0 : derivSubOperator markingVelocity u (fun _ => s) c t =
      -u (c t) (markingVelocity c t) s := by
    funext p
    simp [derivSubOperator]
  funext p
  simp only [QuantumModuli.endHitchinConnection, derivSubOperatorHom, Pi.sub_apply, h0, map_neg,
    Pi.neg_apply, Pi.add_apply]
  simp only [derivSubOperator]
  ring

/-- The value depends on the section `Φ` only through its restrictions to the fibres. -/
theorem endHitchinConnection_congr
    {S : (SurfaceGroupExtension g →* SL(2, ℝ)) → {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}
        → ℂ}
    {hS : ∀ h hh, S h ∈ Q.verlindeFibre k h hh}
    {Φ' : (SurfaceGroupExtension g →* SL(2, ℝ)) →
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) →
        {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ}
    {hΦ' : Q.IsEndomorphismSection k Φ'}
    (hc : IsSmoothMarkingCurve c)
    (he : ∀ h hh, ∀ s ∈ Q.verlindeFibre k h hh, Φ h s = Φ' h s)
    (hD : QuantumModuli.hitchinConnection hu S c t ∈ Q.verlindeFibre k (c t) (hc.1 t)) :
    QuantumModuli.endHitchinConnection hu Φ hΦ S hS c t =
      QuantumModuli.endHitchinConnection hu Φ' hΦ' S hS c t := by
  have e : derivSubOperator markingVelocity u (fun a => Φ a (S a)) c t =
      derivSubOperator markingVelocity u (fun a => Φ' a (S a)) c t := by
    funext p
    simp only [derivSubOperator, he (c t) (hc.1 t) _ (hS _ (hc.1 t))]
    congr 2
    funext τ
    rw [he (c τ) (hc.1 τ) _ (hS _ (hc.1 τ))]
  simp only [QuantumModuli.endHitchinConnection, derivSubOperatorHom, e]
  congr 1
  exact he _ _ _ hD

/-- The induced connection is linear over the functions of Teichmüller space in the section, so
that its value is an endomorphism. -/
theorem endHitchinConnection_smul
    (Ψ : (SurfaceGroupExtension g →* SL(2, ℝ)) →
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) →ₗ[ℂ]
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ))
    {hΨ : Q.IsEndomorphismSection k fun h => Ψ h}
    {S : (SurfaceGroupExtension g →* SL(2, ℝ)) → {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}
        → ℂ}
    {hS : ∀ h hh, S h ∈ Q.verlindeFibre k h hh}
    {φ : (SurfaceGroupExtension g →* SL(2, ℝ)) → ℂ}
    {hφS : ∀ h hh, φ h • S h ∈ Q.verlindeFibre k h hh} {φ' : ℂ}
    (hφ : HasDerivAt (fun τ => φ (c τ)) φ' t)
    (hdS : ∀ p, DifferentiableAt ℝ (fun τ => S (c τ) p) t)
    (hdΨS : ∀ p, DifferentiableAt ℝ (fun τ => Ψ (c τ) (S (c τ)) p) t) :
    QuantumModuli.endHitchinConnection hu (fun h => Ψ h) hΨ (fun h => φ h • S h) hφS c t =
      φ (c t) • QuantumModuli.endHitchinConnection hu (fun h => Ψ h) hΨ S hS c t := by
  have e1 : QuantumModuli.hitchinConnection hu (fun h => φ h • Ψ h (S h)) c t =
      φ' • Ψ (c t) (S (c t)) +
        φ (c t) • QuantumModuli.hitchinConnection hu (fun h => Ψ h (S h)) c t :=
    hitchinConnection_smul hφ hdΨS
  have e2 : QuantumModuli.hitchinConnection hu (fun h => φ h • S h) c t =
      φ' • S (c t) + φ (c t) • QuantumModuli.hitchinConnection hu S c t :=
    hitchinConnection_smul hφ hdS
  simp only [QuantumModuli.hitchinConnection] at e1 e2
  simp only [QuantumModuli.endHitchinConnection, derivSubOperatorHom, map_smul]
  rw [e1, e2]
  simp only [map_add, map_smul, smul_sub]
  abel

/-- The identity is a section of the endomorphisms, and it is parallel. -/
theorem endHitchinConnection_id
    {S : (SurfaceGroupExtension g →* SL(2, ℝ)) → {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}
    → ℂ}
    {hS : ∀ h hh, S h ∈ Q.verlindeFibre k h hh} :
    ∃ hid : Q.IsEndomorphismSection k fun _ s => s,
      QuantumModuli.endHitchinConnection hu (fun _ s => s) hid S hS c t = 0 :=
  ⟨⟨fun _ _ _ hs => ⟨hs, fun _ _ _ => rfl⟩, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ hs => hs⟩,
    sub_self _⟩

/-- Along a constant path the function in the formula has no real part. -/
theorem re_eq_zero_of_const (hu : Q.IsHitchinFormula k u)
    (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hc : IsSmoothMarkingCurve fun _ => h) :
    ∃ (G : irreducibleModuli g n d →
        LinearMap.BilinForm ℂ (EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ))
      (f : irreducibleModuli g n d → ℂ),
      Q.IsHitchinTensor (fun _ => h) hc t G ∧ ∀ m, (f m).re = 0 := by
  obtain ⟨F, _, hF⟩ := hu
  obtain ⟨G, f, c', _, hG, _, _, hf, _⟩ := hF _ hc t
  refine ⟨G, f, hG, fun m => ?_⟩
  obtain ⟨a, b, ha, -, hz⟩ := hf m
  have ha0 := ha.unique (hasDerivAt_const t (F h m))
  subst ha0
  simp [hz]

/-- The covariant derivative of a product with a function. -/
theorem cov_mul {φ f : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ}
    {p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}}
    (hφ : MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) φ p)
    (hf : MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) f p)
    (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) :
    Q.cov k (fun q => φ q * f q) p v =
      φ p * Q.cov k f p v +
        f p * (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) φ p v) : ℂ) := by
  have h := (hφ.hasMFDerivAt.mul hf.hasMFDerivAt).mfderiv
  simp only [QuantumModuli.cov, covDeriv]
  erw [h]
  change φ p * (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) f p v) : ℂ) +
      f p * (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) φ p v) : ℂ) +
      ((k : ℕ) * Q.θ p v : ℝ) * Complex.I * (φ p * f p) = _
  ring

/-- A real function on the moduli space, read on the bundle with complex values. -/
def pullBack (ψ : irreducibleModuli g n d → ℝ)
    (q : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}) : ℂ :=
  (ψ (Q.projIrr q) : ℂ)

/-- The differential of a function read on the bundle. -/
theorem mfderiv_pullBack {ψ : irreducibleModuli g n d → ℝ} (hψ : Q.IsSmoothFunction ψ)
    (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d})
        (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) :
    MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) (pullBack (Q := Q) ψ) p ∧
      (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) (pullBack (Q := Q) ψ) p v) : ℂ) =
        (Q.dFunction ψ (Q.projIrr p) (Q.dproj p v) : ℂ) := by
  let := Q.charted
  have hπ : MDifferentiableAt (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) Q.projIrr p :=
    Q.contMDiff_proj.mdifferentiableAt (by simp)
  have hψ' : MDifferentiableAt (𝓡 (moduliDim g n)) 𝓘(ℝ) ψ (Q.projIrr p) :=
    ContMDiff.mdifferentiableAt hψ (by simp)
  have h := Complex.ofRealCLM.hasMFDerivAt.comp p
    (hψ'.hasMFDerivAt.comp p hπ.hasMFDerivAt)
  refine ⟨h.mdifferentiableAt, ?_⟩
  erw [h.mfderiv]
  rfl

/-- The second order term of the formula on `ψ² s`, at a zero of `ψ`, is twice `dψ ⊗ dψ` paired
with the coefficient, times `s`.  With the factor `-1/8π(k + λ)` this gives the symbol of
Hitchin's operators. -/
theorem cov_cov_sq {ψ : irreducibleModuli g n d → ℝ} (hψ : Q.IsSmoothFunction ψ)
    {s : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ} (hs : s ∈ Q.smoothSections k)
        (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d})
    (h0 : ψ (Q.projIrr p) = 0) (b : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ)
    (W : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → EuclideanSpace ℝ
        (Fin (moduliDim g n + 1)))
    (hR : MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) (fun q => b q *
      (pullBack ψ q * Q.cov k s q (W q) +
        2 * s q * (Q.dFunction ψ (Q.projIrr q) (Q.dproj q (W q)) : ℂ))) p)
    (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) :
    Q.cov k (fun q => b q *
        Q.cov k (fun x => pullBack ψ x * (pullBack ψ x * s x)) q (W q)) p v =
      2 * b p * (Q.dFunction ψ (Q.projIrr p) (Q.dproj p v) : ℂ) *
        (Q.dFunction ψ (Q.projIrr p) (Q.dproj p (W p)) : ℂ) * s p := by
  have hd : ∀ q, MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) (pullBack (Q := Q) ψ) q :=
    fun q => (mfderiv_pullBack hψ q v).1
  have hsd : ∀ q, MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) s q :=
    fun q => hs.1.mdifferentiableAt (by simp)
  have hin : (fun q => b q *
      Q.cov k (fun x => pullBack ψ x * (pullBack ψ x * s x)) q (W q)) = fun q => pullBack ψ q *
      (b q * (pullBack ψ q * Q.cov k s q (W q) +
        2 * s q * (Q.dFunction ψ (Q.projIrr q) (Q.dproj q (W q)) : ℂ))) := by
    funext q
    have hm : MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ)
        (fun x => pullBack ψ x * s x) q :=
      ((hd q).hasMFDerivAt.mul (hsd q).hasMFDerivAt).mdifferentiableAt
    rw [cov_mul (hd q) hm, cov_mul (hd q) (hsd q), (mfderiv_pullBack hψ q (W q)).2]
    ring
  rw [hin, cov_mul (hd p) hR, (mfderiv_pullBack hψ p v).2]
  simp only [pullBack, h0]
  push_cast
  ring

/-- The factor of the formula turns twice the pairing of `dψ ⊗ dψ` into the symbol. -/
theorem hitchinCombination_sq (l : ℕ) (G s : ℂ) :
    hitchinCombination k l (2 * G * s) 0 0 0 = -G / (4 * π * ((k : ℕ) + l : ℂ)) * s := by
  simp only [hitchinCombination]
  rw [show (8 * π * ((k : ℕ) + l : ℂ)) = 2 * (4 * π * ((k : ℕ) + l : ℂ)) by ring]
  generalize (4 * π * ((k : ℕ) + l : ℂ)) = V
  ring

/-- The operators of Hitchin's formula have the second order symbol that
`IsProjectiveHitchinConnection` prescribes: on `ψ² s` at a zero of `ψ` they take the value of
`hitchinSymbolValue` with the same shift, in every Hamiltonian decomposition of Hitchin's tensor. -/
theorem apply_sq_of_isHitchinFormula (hu : Q.IsHitchinFormula k u) (hc : IsSmoothMarkingCurve c)
    {ψ : irreducibleModuli g n d → ℝ} (hψ : Q.IsSmoothFunction ψ)
    {s : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ} (hs : s ∈ Q.smoothSections k)
    (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}) (h0 : ψ (Q.projIrr p) = 0)
    (X : EuclideanSpace ℝ (Fin (moduliDim g n)))
    (hX : ∀ Y, Q.curvatureForm (Q.projIrr p) X Y = Q.dFunction ψ (Q.projIrr p) Y)
    (hskew : ∀ A B, Q.form (Q.projIrr p) A B = -Q.form (Q.projIrr p) B A)
    (hJ : ∀ A B, Q.form (Q.projIrr p) (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p) A) B =
      -Q.form (Q.projIrr p) A (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p) B)) :
    ∃ G : irreducibleModuli g n d →
        LinearMap.BilinForm ℂ (EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ),
      Q.IsHitchinTensor c hc t G ∧ ∀ (N : ℕ) (a : Fin N → Fin N → irreducibleModuli g n d → ℂ)
        (H : Fin N → irreducibleModuli g n d → ℝ)
        (W : Fin N → {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → EuclideanSpace ℝ
            (Fin (moduliDim g n + 1))),
        (∀ i j, Q.IsSmoothFunction (fun m => (a i j m).re) ∧
          Q.IsSmoothFunction fun m => (a i j m).im) →
        (∀ i, Q.IsSmoothFunction (H i)) →
        (∀ᶠ q in nhds p, ∀ i Y, Q.form (Q.projIrr q) (Q.dproj q (W i q)) Y =
          Q.dFunction (H i) (Q.projIrr q) Y) →
        (∀ᶠ q in nhds p, ∀ α Z, G (Q.projIrr q) α (Q.formCovector (Q.projIrr q) Z) = ∑ i, ∑ j,
          a i j (Q.projIrr q) * α (Q.dproj q (W i q)) *
            (Q.form (Q.projIrr q) (Q.dproj q (W j q)) Z : ℂ)) →
        (∀ i j, MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) (fun q =>
          a i j (Q.projIrr q) * (pullBack ψ q * Q.cov k s q (W j q) +
            2 * s q * (Q.dFunction ψ (Q.projIrr q) (Q.dproj q (W j q)) : ℂ))) p) →
        u (c t) (markingVelocity c t) (fun q => (ψ (Q.projIrr q) ^ 2 : ℝ) * s q) p =
          hitchinSymbolValue (Q.curvatureForm (Q.projIrr p))
            (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p))
            (Q.complexStructureVariation c hc t (Q.projIrr p)) k (Nat.gcd n d.val) X * s p := by
  obtain ⟨F, -, hF⟩ := hu
  obtain ⟨G, f, c', hc', hG, -, -, -, hf⟩ := hF c hc t
  refine ⟨G, hG, fun N a H W ha hH hW hdec hR => ?_⟩
  let := Q.charted
  let := Q.isManifold
  have hsq : (fun q : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} =>
      (ψ (Q.projIrr q) ^ 2 : ℝ) * s q) = fun q => pullBack ψ q * (pullBack ψ q * s q) := by
    funext q
    simp [pullBack, sq, mul_assoc]
  have hmem : (fun q => pullBack ψ q * (pullBack ψ q * s q)) ∈ Q.smoothSections k := by
    have hψc : ContMDiff (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞ (pullBack (Q := Q) ψ) :=
      Complex.ofRealCLM.contMDiff.comp (hψ.comp Q.contMDiff_proj)
    refine ⟨contDiff_mul.contMDiff.comp (hψc.prodMk_space
      (contDiff_mul.contMDiff.comp (hψc.prodMk_space hs.1))), fun e x y hxy => ?_⟩
    have he : Q.projIrr y = Q.projIrr x :=
      Subtype.ext ((Q.proj_eq_iff _ _).2 ⟨e, hxy⟩).symm
    simp only [pullBack, he, mul_assoc, hs.2 e x y hxy]
  rw [hsq, hf _ hmem p N a H W ha hH hW hdec, hitchinFormulaValue, ricciConstant]
  have hd : ∀ q v, MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) (pullBack (Q := Q) ψ) q :=
    fun q v => (mfderiv_pullBack hψ q v).1
  have hsd : ∀ q, MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) s q :=
    fun q => hs.1.mdifferentiableAt (by simp)
  have hp0 : pullBack (Q := Q) ψ p = 0 := by simp [pullBack, h0]
  have hD : ∀ v, Q.cov k (fun q => pullBack ψ q * (pullBack ψ q * s q)) p v = 0 := fun v => by
    have hm : MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ)
        (fun x => pullBack ψ x * s x) p :=
      ((hd p v).hasMFDerivAt.mul (hsd p).hasMFDerivAt).mdifferentiableAt
    rw [cov_mul (hd p v) hm, hp0]
    simp
  simp only [fun i j => cov_cov_sq hψ hs p h0 (fun q => a i j (Q.projIrr q)) (W j) (hR i j) (W i p),
    hD, mul_zero, Finset.sum_const_zero, hp0, zero_mul]
  -- the second order term is twice the value of `G` at `dψ ⊗ dψ`
  let α : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ :=
    ((-(2 * π) : ℝ) : ℂ) • Q.formCovector (Q.projIrr p) X
  have hΩ : ∀ A, Q.formCovector (Q.projIrr p) X A = (Q.form (Q.projIrr p) A X : ℂ) :=
    fun _ => rfl
  have hdψ : ∀ A, α A = (Q.dFunction ψ (Q.projIrr p) A : ℂ) := fun A => by
    rw [← hX, QuantumModuli.curvatureForm, angularForm, hskew, Complex.ofReal_mul,
      Complex.ofReal_neg, ← hΩ A]
    simp [α]
  have hform : ∀ A, (Q.form (Q.projIrr p) A X : ℂ) =
      -((Q.dFunction ψ (Q.projIrr p) A : ℂ) / (2 * π : ℂ)) := fun A => by
    rw [← hX, QuantumModuli.curvatureForm, angularForm, hskew A X]
    push_cast
    field_simp
  have hsum : (∑ i, ∑ j, a i j (Q.projIrr p) *
      (Q.dFunction ψ (Q.projIrr p) (Q.dproj p (W i p)) : ℂ) *
      (Q.dFunction ψ (Q.projIrr p) (Q.dproj p (W j p)) : ℂ)) =
      -(2 * π : ℂ) * G (Q.projIrr p) α (Q.formCovector (Q.projIrr p) X) := by
    rw [hdec.self_of_nhds α X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hdψ, hform]
    field_simp
  have hval : hitchinTensorValue (Q.curvatureForm (Q.projIrr p))
      (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p))
      (Q.complexStructureVariation c hc t (Q.projIrr p)) X = (2 * π : ℂ) *
        G (Q.projIrr p) (Q.formCovector (Q.projIrr p) X) (Q.formCovector (Q.projIrr p) X) := by
    rw [(hG _).contract, hitchinTensorValue]
    simp only [QuantumModuli.curvatureForm, angularForm]
    have e := hJ (Q.complexStructureVariation c hc t (Q.projIrr p) X) X
    rw [eq_neg_iff_add_eq_zero, add_eq_zero_iff_neg_eq] at e
    rw [← e]
    push_cast
    rw [← hΩ, ← hΩ]
    ring
  have hGα : G (Q.projIrr p) α (Q.formCovector (Q.projIrr p) X) =
      ((-(2 * π) : ℝ) : ℂ) *
        G (Q.projIrr p) (Q.formCovector (Q.projIrr p) X) (Q.formCovector (Q.projIrr p) X) := by
    simp [α]
  rw [hitchinSymbolValue, hval, hitchinCombination]
  have h2 : (∑ i, ∑ j, 2 * a i j (Q.projIrr p) *
      (Q.dFunction ψ (Q.projIrr p) (Q.dproj p (W i p)) : ℂ) *
      (Q.dFunction ψ (Q.projIrr p) (Q.dproj p (W j p)) : ℂ) * s p) =
      2 * s p * (-(2 * π : ℂ) * G (Q.projIrr p) α (Q.formCovector (Q.projIrr p) X)) := by
    rw [← hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h2, hGα]
  push_cast
  field_simp
  ring

/-- Ricci potentials are smooth, of integral zero, and make the complex structures those of
Kähler manifolds. -/
theorem areRicciPotentials_properties
    {F : (SurfaceGroupExtension g →* SL(2, ℝ)) → irreducibleModuli g n d → ℝ}
    (hF : Q.AreRicciPotentials F) (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (hh : IsTeichmullerPoint h) :
    Q.IsSmoothFunction (F h) ∧ ∀ m X, Q.complexStructure h hh m
      (Q.complexStructure h hh m X) = -X := by
  let := Q.charted
  have := Q.isManifold
  let : MeasurableSpace (irreducibleModuli g n d) := borel _
  have : BorelSpace (irreducibleModuli g n d) := ⟨rfl⟩
  obtain ⟨K, vol, ric, hK, -, hR⟩ := hF h hh
  refine ⟨hR.contMDiff, fun m X => ?_⟩
  have e := K.J_J m X
  rw [hK] at e
  exact e

end QuantumRep.SUn.HitchinConnection.Sanity

namespace QuantumRep.SUn.HitchinConnection.Sanity

open FlatConnection MeasureTheory Manifold
open FlatConnection.SUnModuli.Sanity FlatConnection.SUnModuli.Sanity.FubiniStudy
open scoped Manifold ContDiff Real

section Ricci

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
/-- A Kähler structure of a form is its complex structure. -/
theorem kahlerStructure_ext {Ω : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {K K' : KahlerStructure I Ω} (h : K.J = K'.J) : K = K' := by
  have hS : K.symplecticForm = K'.symplecticForm := by
    have e : K.symplecticForm.toFun = K'.symplecticForm.toFun := by
      funext x
      ext v
      have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
      rw [hv, K.symplecticForm_apply, K'.symplecticForm_apply]
    generalize hA : K.symplecticForm = A at e ⊢
    generalize hB : K'.symplecticForm = B at e ⊢
    cases A
    cases B
    cases e
    rfl
  cases K
  cases K'
  cases h
  cases hS
  rfl

/-- An invertible skew matrix has positive determinant: none on the segment to the identity is
singular. -/
theorem det_pos_of_transpose_eq_neg {N : Type*} [Fintype N] [DecidableEq N] {A : Matrix N N ℝ}
    (hA : A.transpose = -A) (hdet : A.det ≠ 0) : 0 < A.det := by
  let f : ℝ → ℝ := fun s => (s • A + (1 - s) • (1 : Matrix N N ℝ)).det
  have hf : ∀ s ∈ Set.Icc (0 : ℝ) 1, f s ≠ 0 := by
    intro s hs hz
    rcases hs.2.lt_or_eq with h1 | h1
    · obtain ⟨v, hv, hv'⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hz
      have hq : v ⬝ᵥ A.mulVec v = 0 := by
        have e : v ⬝ᵥ A.mulVec v = -(v ⬝ᵥ A.mulVec v) := by
          conv_lhs => rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA,
            Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
        linarith
      have e := congrArg (v ⬝ᵥ ·) hv'
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, hq, dotProduct_zero, smul_eq_mul] at e
      rw [mul_zero, zero_add, mul_eq_zero] at e
      exact hv (dotProduct_self_eq_zero.1 (e.resolve_left (by linarith)))
    · subst h1
      simp [f] at hz
      exact hdet hz
  have hc : Continuous f := by
    dsimp only [f]
    fun_prop
  have h0 : f 0 = 1 := by simp [f]
  have h1 : f 1 = A.det := by simp [f]
  by_contra hneg
  obtain ⟨s, hs, hz⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f 1) (f 0) from
      ⟨h1 ▸ not_lt.1 hneg, by rw [h0]; exact zero_le_one⟩)
  exact hf s hs hz

/-- A Kähler manifold without boundary has volume, wherever it is not empty. -/
theorem liouvilleMeasure_ne_zero [I.Boundaryless] [Nonempty M]
    {Ω : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} (K : KahlerStructure I Ω)
    (vol : LiouvilleMeasure I Ω) : vol.μ ≠ 0 := by
  intro h0
  obtain ⟨x⟩ := ‹Nonempty M›
  have e := vol.map_chart x
  rw [h0, Measure.restrict_zero, Measure.map_zero] at e
  have hG := K.symplecticForm.continuousAt_det_mfderiv_extChartAt_symm x
    (fun i => stdOrthonormalBasis ℝ E i)
  simp only [K.symplecticForm_apply] at hG
  have hskew : ∀ y v w, Ω y v w = -Ω y w v := fun y v w => by
    rw [← K.symplecticForm_apply, ← K.symplecticForm_apply]
    rw [show ![v, w] = ![w, v] ∘ Equiv.swap (0 : Fin 2) 1 by funext i; fin_cases i <;> rfl]
    exact (K.symplecticForm.toFun y).toAlternatingMap.map_swap ![w, v] (by decide)
  let L : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) I (extChartAt I x).symm (extChartAt I x x)
  let B : E →L[ℝ] E →L[ℝ] ℝ := Ω ((extChartAt I x).symm (extChartAt I x x))
  have hL : Function.Bijective L := by
    have h := isInvertible_mfderivWithin_extChartAt_symm (I := I) (mem_extChartAt_target x)
    rw [I.range_eq_univ, mfderivWithin_univ] at h
    exact h.bijective
  have hB : ∀ v, (∀ w, B w v = 0) → v = 0 := fun v hv => by
    by_contra hne
    have hpos := K.Ω_pos ((extChartAt I x).symm (extChartAt I x x)) v hne
    have e1 := hskew ((extChartAt I x).symm (extChartAt I x x)) v
      (K.J ((extChartAt I x).symm (extChartAt I x x)) v)
    have e2 : B (K.J ((extChartAt I x).symm (extChartAt I x x)) v) v = 0 := hv _
    exact absurd (e1.trans (neg_eq_zero.2 e2)) hpos.ne'
  let b := stdOrthonormalBasis ℝ E
  let A : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    Matrix.of fun i j => B (L (b i)) (L (b j))
  have hA : 0 < A.det := by
    refine det_pos_of_transpose_eq_neg (Matrix.ext fun i j => hskew _ _ _) fun hz => ?_
    obtain ⟨v, hv, hv'⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hz
    have hw : L (∑ j, v j • b j) = 0 := hB _ fun w => by
      obtain ⟨u, rfl⟩ := hL.2 w
      have hu : ∀ i, B (L (b i)) (L (∑ j, v j • b j)) = 0 := fun i => by
        have := congrFun hv' i
        simpa [A, Matrix.mulVec, dotProduct, map_sum, mul_comm] using this
      generalize L (∑ j, v j • b j) = z at hu ⊢
      rw [← b.sum_repr u]
      simp [map_sum, hu]
    have hs : ∑ j, v j • b j = 0 := hL.1 (hw.trans (map_zero L).symm)
    refine hv (funext fun i => ?_)
    exact Fintype.linearIndependent_iff.1 b.toBasis.linearIndependent v (by simpa using hs) i
  obtain ⟨U, hU, hUo, hUx⟩ := eventually_nhds_iff.1
    ((hG.eventually_const_lt (show A.det / 2 < _ from half_lt_self hA)).and
      ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)))
  have e' := congrArg (fun μ : Measure E => μ U) e
  simp only [Measure.coe_zero, Pi.zero_apply, withDensity_apply _ hUo.measurableSet,
    Measure.restrict_restrict hUo.measurableSet] at e'
  have hsub : U ∩ (extChartAt I x).target = U := Set.inter_eq_left.2 fun y hy => (hU y hy).2
  erw [hsub] at e'
  refine ((ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 (half_pos hA))).ne'
    (hUo.measure_pos volume ⟨_, hUx⟩).ne').trans_le ?_).ne e'
  rw [← setLIntegral_const]
  exact setLIntegral_mono' hUo.measurableSet fun y hy =>
    ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hU y hy).1.le)

/-- Read for one Kähler structure: the complex structure and the curvature form fix it. -/
theorem hasRicciPotential_iff_of_kahler
    {Ω Ω' : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (he : (fun x => (2 * π) • Ω x) = Ω') (K : KahlerStructure I Ω') {l : ℕ} {F : M → ℝ} :
    HasRicciPotential I Ω K.J l F ↔
      ∃ (vol : LiouvilleMeasure I Ω') (ric : _),
        Integrable F vol.μ ∧ IsRicciPotential K vol l ric F := by
  subst he
  constructor
  · rintro ⟨K', vol, ric, hK, hF, hR⟩
    exact ⟨vol, ric, hF, kahlerStructure_ext hK ▸ hR⟩
  · rintro ⟨vol, ric, hF, hR⟩
    exact ⟨K, vol, ric, rfl, hF, hR⟩

/-- On a compact connected manifold without boundary the Ricci potential of a complex structure
is unique. -/
theorem hasRicciPotential_unique [I.Boundaryless] [T2Space M] [CompactSpace M]
    [PreconnectedSpace M] {Ω : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {J : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x} {l : ℕ} {F F' : M → ℝ}
    (h : HasRicciPotential I Ω J l F) (h' : HasRicciPotential I Ω J l F') : F = F' := by
  obtain ⟨K, vol, ric, hK, -, hR⟩ := h
  obtain ⟨K', vol', ric', hK', -, hR'⟩ := h'
  obtain rfl := kahlerStructure_ext (hK.trans hK'.symm)
  obtain rfl := (liouvilleMeasure_subsingleton (I := I)).elim vol vol'
  cases isEmpty_or_nonempty M
  · exact funext isEmptyElim
  · exact isRicciPotential_unique (liouvilleMeasure_ne_zero K vol) hR hR'

/-- The average zero pins the constant: a potential stays one after a constant is added only when
the constant is zero.  Nothing is compact here. -/
theorem hasRicciPotential_add_const_iff [I.Boundaryless] [LindelofSpace M] [Nonempty M]
    {Ω : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {J : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x} {l : ℕ} {F : M → ℝ}
    (h : HasRicciPotential I Ω J l F) (c : ℝ) :
    HasRicciPotential I Ω J l (fun x => F x + c) ↔ c = 0 := by
  refine ⟨fun h' => ?_, fun hc => by simpa [hc] using h⟩
  obtain ⟨K, vol, ric, hK, hF, hR⟩ := h
  obtain ⟨K', vol', ric', hK', hF', hR'⟩ := h'
  obtain rfl := kahlerStructure_ext (hK.trans hK'.symm)
  obtain rfl := (liouvilleMeasure_subsingleton (I := I)).elim vol vol'
  by_contra hc
  have hi : Integrable (fun _ : M => c) vol.μ :=
    (hF'.sub hF).congr (Filter.Eventually.of_forall fun x => by simp)
  have hfin : IsFiniteMeasure vol.μ :=
    (integrable_const_iff.1 hi).resolve_left hc
  have e : ∫ x, (F x + c) ∂vol.μ = 0 := hR'.integral_eq_zero
  rw [integral_add hF hi, hR.integral_eq_zero, zero_add, integral_const, smul_eq_mul,
    mul_eq_zero] at e
  refine liouvilleMeasure_ne_zero K vol ?_
  have e0 := e.resolve_right hc
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at e0
  exact Measure.measure_univ_eq_zero.mp (e0.resolve_right (measure_ne_top _ _))

end Ricci

/-- The integral form of which the Fubini–Study form is `2π` times. -/
def fsIntegralForm (z : ℂ) :
    TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℝ :=
  (2 * π)⁻¹ • fsForm z

theorem two_pi_smul_fsIntegralForm : (fun z => (2 * π) • fsIntegralForm z) = fsForm := by
  funext z
  rw [fsIntegralForm, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

theorem hasRicciPotential_fubiniStudy_iff {l : ℕ} {F : ℂ → ℝ} :
    HasRicciPotential 𝓘(ℝ, ℂ) fsIntegralForm fsKahler.J l F ↔
      Integrable F fsLiouville.μ ∧ IsRicciPotential fsKahler fsLiouville l fsRicci F := by
  rw [hasRicciPotential_iff_of_kahler two_pi_smul_fsIntegralForm fsKahler]
  constructor
  · rintro ⟨vol, ric, hF, hR⟩
    obtain rfl := liouvilleMeasure_subsingleton.elim vol fsLiouville
    obtain rfl := isRicciForm_unique hR.isRicciForm fsRicci_isRicciForm
    exact ⟨hF, hR⟩
  · exact fun h => ⟨_, _, h⟩

theorem integrable_fubiniStudy_one_sub_log :
    Integrable (fun z : ℂ => 1 - Real.log (1 + ‖z‖ ^ 2)) fsLiouville.μ := by
  have hm : Measurable fun z : ℂ => ENNReal.ofReal (fsDensity z) := by
    unfold fsDensity; fun_prop
  change Integrable (fun z : ℂ => 1 - Real.log (1 + ‖z‖ ^ 2))
    (volume.withDensity fun z => ENNReal.ofReal (fsDensity z))
  rw [integrable_withDensity_iff_integrable_smul' hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine Complex.integrable_two_div_one_add_normSq_sq_mul_one_sub_log.congr
    (Filter.Eventually.of_forall fun z => ?_)
  simp only []
  rw [ENNReal.toReal_ofReal (fsDensity_pos z).le, smul_eq_mul, fsDensity]

/-- The Fubini–Study plane, of curvature form `2π` times the integral form: with the constant one
the potential is `0`, with the constant two it is `1 - log (1 + |z|²)`. -/
theorem hasRicciPotential_fubiniStudy :
    HasRicciPotential 𝓘(ℝ, ℂ) fsIntegralForm fsKahler.J 1 0 ∧
      HasRicciPotential 𝓘(ℝ, ℂ) fsIntegralForm fsKahler.J 2
        fun z => 1 - Real.log (1 + ‖z‖ ^ 2) :=
  ⟨hasRicciPotential_fubiniStudy_iff.2 ⟨integrable_zero _ _ _, fubiniStudy_isRicciPotential⟩,
    hasRicciPotential_fubiniStudy_iff.2
      ⟨integrable_fubiniStudy_one_sub_log, fubiniStudy_isRicciPotential_two⟩⟩

/-- A constant other than zero is none, and neither is the potential of another constant. -/
theorem not_hasRicciPotential_fubiniStudy :
    (¬ HasRicciPotential 𝓘(ℝ, ℂ) fsIntegralForm fsKahler.J 1 fun _ => 1) ∧
      ¬ HasRicciPotential 𝓘(ℝ, ℂ) fsIntegralForm fsKahler.J 1
        fun z => 1 - Real.log (1 + ‖z‖ ^ 2) :=
  ⟨fun h => not_isRicciPotential_fubiniStudy_const_one (hasRicciPotential_fubiniStudy_iff.1 h).2,
    fun h => not_isRicciPotential_fubiniStudy_one_sub_log
      (hasRicciPotential_fubiniStudy_iff.1 h).2⟩

/-- The integral form of which the area form of the plane is `2π` times. -/
def flatIntegralForm (z : ℂ) :
    TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℝ :=
  (2 * π)⁻¹ • FlatKahlerPlane.form z

theorem two_pi_smul_flatIntegralForm :
    (fun z => (2 * π) • flatIntegralForm z) = FlatKahlerPlane.form := by
  funext z
  rw [flatIntegralForm, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

theorem hasRicciPotential_flat_iff {l : ℕ} {F : ℂ → ℝ} :
    HasRicciPotential 𝓘(ℝ, ℂ) flatIntegralForm FlatKahlerPlane.kahler.J l F ↔
      Integrable F FlatKahlerPlane.liouville.μ ∧
        IsRicciPotential FlatKahlerPlane.kahler FlatKahlerPlane.liouville l (fun _ => 0) F := by
  rw [hasRicciPotential_iff_of_kahler two_pi_smul_flatIntegralForm FlatKahlerPlane.kahler]
  constructor
  · rintro ⟨vol, ric, hF, hR⟩
    obtain rfl := liouvilleMeasure_subsingleton.elim vol FlatKahlerPlane.liouville
    obtain rfl := isRicciForm_unique hR.isRicciForm FlatKahlerPlane.isRicciForm
    exact ⟨hF, hR⟩
  · exact fun h => ⟨_, _, h⟩

/-- On the flat plane zero is the potential of the constant zero and not of the constant one. -/
theorem hasRicciPotential_flat :
    HasRicciPotential 𝓘(ℝ, ℂ) flatIntegralForm FlatKahlerPlane.kahler.J 0 (fun _ => 0) ∧
      ¬ HasRicciPotential 𝓘(ℝ, ℂ) flatIntegralForm FlatKahlerPlane.kahler.J 1 (fun _ => 0) := by
  refine ⟨hasRicciPotential_flat_iff.2 ⟨integrable_zero _ _ _,
    FlatKahlerPlane.isRicciPotential_zero⟩, fun h => ?_⟩
  have e := (hasRicciPotential_flat_iff.1 h).2.ric_eq (fun _ => (1 : ℂ)) (fun _ => Complex.I)
    (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const)
    (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const) 0
  have e' : (0 : ℝ) = 2 * ((1 : ℕ) : ℝ) * FlatKahlerPlane.areaPair 1 Complex.I + 0 :=
    e.trans (congrArg (2 * ((1 : ℕ) : ℝ) * FlatKahlerPlane.areaPair 1 Complex.I + ·)
      (ddc_const FlatKahlerPlane.kahler 0 _ _ 0))
  simp [FlatKahlerPlane.areaPair_apply] at e'

/-- A function of infinite integral is none, although `dd^c (-|z|² / 2)` is right and Mathlib's
integral of it is zero. -/
theorem not_hasRicciPotential_potential :
    ¬ HasRicciPotential 𝓘(ℝ, ℂ) flatIntegralForm FlatKahlerPlane.kahler.J 1
      FlatKahlerPlane.potential :=
  fun h => FlatKahlerPlane.not_integrable_potential (hasRicciPotential_flat_iff.1 h).1

/-- The potential belongs to the complex structure: the opposite one has none, its metric being
negative. -/
theorem not_hasRicciPotential_neg (l : ℕ) (F : ℂ → ℝ) :
    ¬ HasRicciPotential 𝓘(ℝ, ℂ) flatIntegralForm (fun z => -FlatKahlerPlane.kahler.J z) l F := by
  rintro ⟨K, vol, ric, hK, -, -⟩
  let v : TangentSpace 𝓘(ℝ, ℂ) (0 : ℂ) := (1 : ℂ)
  have hv : v ≠ 0 := (one_ne_zero : (1 : ℂ) ≠ 0)
  have h1 := K.Ω_pos 0 v hv
  have h2 := FlatKahlerPlane.kahler.Ω_pos 0 v hv
  rw [hK, congrFun two_pi_smul_flatIntegralForm 0] at h1
  simp only [neg_apply, map_neg] at h1
  linarith

/-- The constant `λ` at degree zero, at coprime degree and in between; `λ` times the multiple of
the ample generator is the rank. -/
theorem ricciConstant_values :
    ricciConstant 3 0 = 3 ∧ ricciConstant 2 1 = 1 ∧ ricciConstant 6 4 = 2 ∧
      ∀ (n : ℕ) (d : ZMod n), ampleMultiple n d * ricciConstant n d = n :=
  ⟨by decide, by decide, by decide, fun n d => by
    rw [ampleMultiple, ricciConstant, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]⟩

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}
  {F F' : (SurfaceGroupExtension g →* Matrix.SpecialLinearGroup (Fin 2) ℝ) →
    irreducibleModuli g n d → ℝ}

/-- Where the moduli space has Ricci potentials its form is non-degenerate, and positive with each
of the complex structures. -/
theorem areRicciPotentials_form_pos (hF : Q.AreRicciPotentials F)
    (h : SurfaceGroupExtension g →* Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hh : IsTeichmullerPoint h) (m : irreducibleModuli g n d)
    (v : EuclideanSpace ℝ (Fin (moduliDim g n))) (hv : v ≠ 0) :
    0 < Q.form m v (Q.complexStructure h hh m v) ∧
      Q.form m (Q.complexStructure h hh m v) v < 0 := by
  let := Q.charted
  have := Q.isManifold
  let : MeasurableSpace (irreducibleModuli g n d) := borel _
  have : BorelSpace (irreducibleModuli g n d) := ⟨rfl⟩
  obtain ⟨K, vol, ric, hK, -, -⟩ := hF h hh
  have e := K.Ω_pos m v hv
  rw [hK] at e
  have e1 : 0 < Q.symplecticForm m v (Q.J h hh m v) :=
    (pos_iff_pos_of_mul_pos (show 0 < (2 * π) * Q.symplecticForm m v (Q.J h hh m v) from e)).1
      (by positivity)
  have e2 := K.Ω_J m v (Q.J h hh m v)
  have eJ : Q.J h hh m (Q.J h hh m v) = -v := by
    rw [← hK]
    exact K.J_J m v
  rw [hK] at e2
  erw [eJ, map_neg] at e2
  have e3 : -((2 * π) * Q.symplecticForm m (Q.J h hh m v) v) =
      (2 * π) * Q.symplecticForm m v (Q.J h hh m v) := e2
  refine ⟨e1, show Q.symplecticForm m (Q.J h hh m v) v < 0 from ?_⟩
  nlinarith [Real.pi_pos]

/-- So where there are Ricci potentials Hitchin's tensor is unique: the covectors `ω(·, Y)` and
their multiples by `√-1` span. -/
theorem isHitchinTensor_unique_of_areRicciPotentials (hF : Q.AreRicciPotentials F)
    {c : ℝ → SurfaceGroupExtension g →* Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hc : IsSmoothMarkingCurve c) {t : ℝ}
    {G G' : irreducibleModuli g n d →
      LinearMap.BilinForm ℂ (EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ)}
    (h : Q.IsHitchinTensor c hc t G) (h' : Q.IsHitchinTensor c hc t G') : G = G' := by
  refine isHitchinTensor_unique hc (fun m Y hY => ?_) h h'
  by_contra hne
  let := Q.charted
  have e := (areRicciPotentials_form_pos hF (c t) (hc.1 t) m Y hne).2
  have e' : (Q.form m (Q.complexStructure (c t) (hc.1 t) m Y) Y : ℂ) =
      Q.formCovector m Y (Q.complexStructure (c t) (hc.1 t) m Y) := rfl
  rw [hY, zero_apply, Complex.ofReal_eq_zero] at e'
  exact e.ne e'

/-- Along the reversed path Hitchin's tensor is the negative. -/
theorem isHitchinTensor_reverse
    {c : ℝ → SurfaceGroupExtension g →* Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hc : IsSmoothMarkingCurve c) (hc' : IsSmoothMarkingCurve fun τ => c (-τ)) {t : ℝ}
    {G : irreducibleModuli g n d →
      LinearMap.BilinForm ℂ (EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ)}
    (h : Q.IsHitchinTensor c hc t G) : Q.IsHitchinTensor (fun τ => c (-τ)) hc' (-t) (-G) := by
  intro m
  have eJ : ∀ X, Q.complexStructure ((fun τ => c (-τ)) (-t)) (hc'.1 (-t)) m X =
      Q.complexStructure (c t) (hc.1 t) m X := fun X => by
    simp only [neg_neg]
  have eV : ∀ X, Q.complexStructureVariation (fun τ => c (-τ)) hc' (-t) m X =
      -Q.complexStructureVariation c hc t m X := fun X => by
    simp only [QuantumModuli.complexStructureVariation]
    rw [deriv_comp_neg (f := fun τ => Q.complexStructure (c τ) (hc.1 τ) m X), neg_neg]
  refine ⟨fun α β => ?_, fun α β hα => ?_, fun α Y => ?_⟩
  · simp only [Pi.neg_apply, LinearMap.neg_apply, (h m).symm α β]
  · simp only [eJ] at hα
    simp only [Pi.neg_apply, LinearMap.neg_apply, (h m).vanish α β hα, neg_zero]
  · simp only [Pi.neg_apply, LinearMap.neg_apply, (h m).contract α Y, eJ, eV, map_neg]
    have eneg : ∀ X, Q.complexStructure (c t) (hc.1 t) m (-X) =
        -Q.complexStructure (c t) (hc.1 t) m X := fun X => by
      let := Q.charted
      exact map_neg (Q.J (c t) (hc.1 t) m) X
    rw [eneg, map_neg]
    ring

/-- Hitchin's tensor is complex linear in the tangent vector: where there are operators of
Hitchin's formula it is unique, and every path has one with the turned tangent vector, whose tensor
is `√-1` times that of the path. -/
theorem isHitchinTensor_I_smul {k : ℕ+} {u : (SurfaceGroupExtension g →*
      Matrix.SpecialLinearGroup (Fin 2) ℝ) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) →ₗ[ℂ]
        ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ)}
    (hu : Q.IsHitchinFormula k u)
    {c : ℝ → SurfaceGroupExtension g →* Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hc : IsSmoothMarkingCurve c) (t : ℝ) :
    ∃ G, (∀ G', Q.IsHitchinTensor c hc t G' ↔ G' = G) ∧
      ∃ c', ∃ hc' : IsSmoothMarkingCurve c', c' t = c t ∧
        ∀ G', Q.IsHitchinTensor c' hc' t G' ↔ G' = Complex.I • G := by
  obtain ⟨F, hF, h⟩ := hu
  obtain ⟨G, -, c', hc', hG, ht, hV, -⟩ := h c hc t
  have hu' : ∀ {c : ℝ → SurfaceGroupExtension g →* Matrix.SpecialLinearGroup (Fin 2) ℝ}
      {hc : IsSmoothMarkingCurve c} {G}, Q.IsHitchinTensor c hc t G →
      ∀ G', Q.IsHitchinTensor c hc t G' ↔ G' = G := fun hG G' =>
    ⟨fun h' => isHitchinTensor_unique_of_areRicciPotentials hF _ h' hG, fun h' => h' ▸ hG⟩
  refine ⟨G, hu' hG, c', hc', ht, hu' fun m => ?_⟩
  have eJ : ∀ X, Q.complexStructure (c' t) (hc'.1 t) m X =
      Q.complexStructure (c t) (hc.1 t) m X := fun X => by simp only [ht]
  have eJJ : ∀ X, Q.complexStructure (c t) (hc.1 t) m (Q.complexStructure (c t) (hc.1 t) m X) =
      -X := fun X => by
    let := Q.charted
    have := Q.isManifold
    let : MeasurableSpace (irreducibleModuli g n d) := borel _
    have : BorelSpace (irreducibleModuli g n d) := ⟨rfl⟩
    obtain ⟨K, vol, ric, hK, -, -⟩ := hF (c t) (hc.1 t)
    have e := K.J_J m X
    rw [hK] at e
    exact e
  refine ⟨fun α β => ?_, fun α β hα => ?_, fun α Y => ?_⟩
  · simp only [Pi.smul_apply, LinearMap.smul_apply, (hG m).symm α β]
  · simp only [eJ] at hα
    simp only [Pi.smul_apply, LinearMap.smul_apply, (hG m).vanish α β hα, smul_zero]
  · simp only [Pi.smul_apply, LinearMap.smul_apply, (hG m).contract α Y, eJ, hV m Y, eJJ, map_neg,
      smul_eq_mul]
    linear_combination (-1 / 2 : ℂ) * α (Q.complexStructure (c t) (hc.1 t) m
      (Q.complexStructureVariation c hc t m Y)) * Complex.I_mul_I

/-- Read out at a point of Teichmüller space: a Kähler structure with its complex structure and
the form `2πΩ`, its Ricci potential of the constant `gcd(n, d)`, an honest integral of value
zero. -/
theorem areRicciPotentials_equation (hF : Q.AreRicciPotentials F)
    (h : SurfaceGroupExtension g →* Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hh : IsTeichmullerPoint h) :
    letI := Q.charted
    letI := Q.isManifold
    letI : MeasurableSpace (irreducibleModuli g n d) := borel _
    haveI : BorelSpace (irreducibleModuli g n d) := ⟨rfl⟩
    ∃ (K : KahlerStructure (𝓡 (moduliDim g n))
        fun m : irreducibleModuli g n d => (2 * π) • Q.symplecticForm m)
      (vol : LiouvilleMeasure (𝓡 (moduliDim g n))
        fun m : irreducibleModuli g n d => (2 * π) • Q.symplecticForm m)
      (ric : _), K.J = Q.J h hh ∧ Integrable (F h) vol.μ ∧ ∫ m, F h m ∂vol.μ = 0 ∧
        IsRicciPotential K vol (Nat.gcd n d.val) ric (F h) := by
  let := Q.charted
  have := Q.isManifold
  let : MeasurableSpace (irreducibleModuli g n d) := borel _
  have : BorelSpace (irreducibleModuli g n d) := ⟨rfl⟩
  obtain ⟨K, vol, ric, hK, hi, hR⟩ := hF h hh
  exact ⟨K, vol, ric, hK, hi, hR.integral_eq_zero, hR⟩

/-- On a compact connected moduli space the Ricci potentials are unique at every
point of Teichmüller space. -/
theorem areRicciPotentials_unique [CompactSpace (irreducibleModuli g n d)]
    [PreconnectedSpace (irreducibleModuli g n d)] [T2Space (irreducibleModuli g n d)]
    (hF : Q.AreRicciPotentials F) (hF' : Q.AreRicciPotentials F')
    (h : SurfaceGroupExtension g →* Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (hh : IsTeichmullerPoint h) : F h = F' h := by
  let := Q.charted
  have := Q.isManifold
  let : MeasurableSpace (irreducibleModuli g n d) := borel _
  have : BorelSpace (irreducibleModuli g n d) := ⟨rfl⟩
  exact hasRicciPotential_unique (hF h hh) (hF' h hh)

/-- A constant added to the potential of one point of Teichmüller space spoils it, without any
compactness: the average is zero in earnest. -/
theorem areRicciPotentials_add_const_iff [LindelofSpace (irreducibleModuli g n d)]
    [Nonempty (irreducibleModuli g n d)] (hF : Q.AreRicciPotentials F) (c : ℝ)
    {h : SurfaceGroupExtension g →* Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hh : IsTeichmullerPoint h) :
    Q.AreRicciPotentials (fun h m => F h m + c) ↔ c = 0 := by
  let := Q.charted
  have := Q.isManifold
  let : MeasurableSpace (irreducibleModuli g n d) := borel _
  have : BorelSpace (irreducibleModuli g n d) := ⟨rfl⟩
  exact ⟨fun hc => (hasRicciPotential_add_const_iff (hF h hh) c).1 (hc h hh),
    fun hc => by simpa [hc] using hF⟩

/-- The sign and the size of the equation: where the potential is constant the Ricci form is
`4π gcd(n, d)` times the Chern form of `L`, positive with the complex structure. -/
theorem areRicciPotentials_ricci_of_const (hF : Q.AreRicciPotentials F)
    {h : SurfaceGroupExtension g →* Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hh : IsTeichmullerPoint h) {c : ℝ} (hc : F h = fun _ => c) :
    letI := Q.charted
    letI := Q.isManifold
    letI : MeasurableSpace (irreducibleModuli g n d) := borel _
    haveI : BorelSpace (irreducibleModuli g n d) := ⟨rfl⟩
    ∃ (K : KahlerStructure (𝓡 (moduliDim g n))
        fun m : irreducibleModuli g n d => (2 * π) • Q.symplecticForm m) (ric : _),
      K.J = Q.J h hh ∧ IsRicciForm K ric ∧
        ∀ X Y : Π m : irreducibleModuli g n d, TangentSpace (𝓡 (moduliDim g n)) m,
          ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)).tangent ∞ (fun m => (⟨m, X m⟩ :
              TangentBundle (𝓡 (moduliDim g n)) (irreducibleModuli g n d))) →
          ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)).tangent ∞ (fun m => (⟨m, Y m⟩ :
              TangentBundle (𝓡 (moduliDim g n)) (irreducibleModuli g n d))) → ∀ m,
            ric m (X m) (Y m) = 4 * π * Nat.gcd n d.val * Q.symplecticForm m (X m) (Y m) := by
  let := Q.charted
  have := Q.isManifold
  let : MeasurableSpace (irreducibleModuli g n d) := borel _
  have : BorelSpace (irreducibleModuli g n d) := ⟨rfl⟩
  obtain ⟨K, vol, ric, hK, -, hR⟩ := hF h hh
  refine ⟨K, ric, hK, hR.isRicciForm, fun X Y hX hY m => ?_⟩
  rw [hR.ric_eq X Y hX hY m, hc, ddc_const, add_zero, ricciConstant]
  simp only [smul_apply, smul_eq_mul]
  ring

/-- Ricci potentials read at a point of Teichmüller space are those of one complex structure, the
constant being `gcd(n, d)` and the Kähler form `2π` times the Chern form of `L`; on the sphere,
`O(1)` having the form `fsIntegralForm`, the same condition has `K⁻¹ = O(2)`, so `0` for the
constant one, and a curved potential for the constant two. -/
theorem areRicciPotentials_at_point_and_sphere :
    (∀ {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d) F, Q.AreRicciPotentials F →
      ∀ (h : SurfaceGroupExtension g →* Matrix.SpecialLinearGroup (Fin 2) ℝ)
        (hh : IsTeichmullerPoint h),
        letI := Q.charted
        letI := Q.isManifold
        letI : MeasurableSpace (irreducibleModuli g n d) := borel _
        haveI : BorelSpace (irreducibleModuli g n d) := ⟨rfl⟩
        HasRicciPotential (𝓡 (moduliDim g n)) Q.symplecticForm (Q.J h hh) (Nat.gcd n d.val) (F h)) ∧
      HasRicciPotential 𝓘(ℝ, ℂ) fsIntegralForm fsKahler.J 1 0 ∧
      HasRicciPotential 𝓘(ℝ, ℂ) fsIntegralForm fsKahler.J 2
        (fun z => 1 - Real.log (1 + ‖z‖ ^ 2)) ∧
      (¬ HasRicciPotential 𝓘(ℝ, ℂ) fsIntegralForm fsKahler.J 1 fun _ => 1) ∧
      (¬ HasRicciPotential 𝓘(ℝ, ℂ) fsIntegralForm fsKahler.J 1
        fun z => 1 - Real.log (1 + ‖z‖ ^ 2)) ∧
      (¬ HasRicciPotential 𝓘(ℝ, ℂ) flatIntegralForm FlatKahlerPlane.kahler.J 1
        FlatKahlerPlane.potential) ∧
      ∀ l F, ¬ HasRicciPotential 𝓘(ℝ, ℂ) flatIntegralForm
        (fun z => -FlatKahlerPlane.kahler.J z) l F :=
  ⟨fun _ _ hF => hF, hasRicciPotential_fubiniStudy.1, hasRicciPotential_fubiniStudy.2,
    not_hasRicciPotential_fubiniStudy.1, not_hasRicciPotential_fubiniStudy.2,
    not_hasRicciPotential_potential, not_hasRicciPotential_neg⟩

section Plane

open FlatConnection AdditionalLemmas.PrequantisedPlane
open scoped ComplexConjugate

/-- The covector of the area form is that of the standard form of the line. -/
theorem complexCovector_area (Y : ℂ) :
    complexCovector ((Complex.reCLM.smulRight Complex.imCLM) -
      (Complex.imCLM.smulRight Complex.reCLM) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) Y = lineCovector Y := by
  refine ContinuousLinearMap.ext fun X => ?_
  simp [complexCovector, lineCovector]
  ring

/-- The complex structure of the plane in which `1` and `τ = x + y√-1` go to `1` and `√-1`:
`i` carried back by `(a, b) ↦ a + τ b`. -/
def torusStructure (x y : ℝ) (v : ℂ) : ℂ :=
  ⟨-(x / y) * v.re - ((x ^ 2 + y ^ 2) / y) * v.im, v.re / y + x / y * v.im⟩

/-- Turning the velocity of the modulus of a torus by `√-1` turns the variation `J'` into `J J'`:
along `τ = i + s` and `τ = i + √-1 s`. -/
theorem isRotatedVariation_torus :
    IsRotatedVariation (fun v : ℂ => Complex.I * v)
      (fun v => deriv (fun s => torusStructure s 1 v) 0)
      fun v => deriv (fun s => torusStructure 0 (1 + s) v) 0 := by
  intro v
  have hx : HasDerivAt (fun s => torusStructure s 1 v) (⟨-v.re, v.im⟩ : ℂ) 0 := by
    have e : (fun s => torusStructure s 1 v) = fun s : ℝ =>
        ((-v.im : ℝ) : ℂ) + (v.re : ℂ) * Complex.I + (s : ℂ) * (⟨-v.re, v.im⟩ : ℂ) +
          ((s : ℂ)) ^ 2 * (-v.im : ℂ) := by
      funext s
      apply Complex.ext <;> simp [torusStructure, sq]
      ring
    rw [e]
    have hs := Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))
    refine HasDerivAt.congr_deriv (((hs.mul_const (⟨-v.re, v.im⟩ : ℂ)).const_add _).add
      ((hs.pow 2).mul_const (-v.im : ℂ))) ?_
    simp
  have hy : HasDerivAt (fun s => torusStructure 0 (1 + s) v) (⟨-v.im, -v.re⟩ : ℂ) 0 := by
    have e : (fun s => torusStructure 0 (1 + s) v) = fun s : ℝ =>
        -(v.im : ℂ) * ((1 + s : ℝ) : ℂ) + (v.re : ℂ) * Complex.I * (((1 + s)⁻¹ : ℝ) : ℂ) := by
      funext s
      apply Complex.ext
      · simp [torusStructure, -Complex.ofReal_add, -Complex.ofReal_inv]
        by_cases h : 1 + s = 0
        · simp [h]
        · field_simp
      · simp [torusStructure, div_eq_mul_inv, -Complex.ofReal_add, -Complex.ofReal_inv]
    rw [e]
    have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 0 := (hasDerivAt_id 0).const_add 1
    have h2 : HasDerivAt (fun s : ℝ => (1 + s)⁻¹) (-1) 0 :=
      HasDerivAt.congr_deriv (h1.inv (by norm_num)) (by norm_num)
    refine HasDerivAt.congr_deriv ((h1.ofReal_comp.const_mul (-(v.im : ℂ))).add
      (h2.ofReal_comp.const_mul ((v.re : ℂ) * Complex.I))) ?_
    apply Complex.ext <;> simp
  simp only [hx.deriv, hy.deriv]
  apply Complex.ext <;> simp

/-- The coefficient of a vector inside the derivative is differentiated, the one of the first
order term is not, and the differential of the potential is taken on the inner vector. -/
theorem hitchinFormulaValue_value :
    hitchinFormulaValue (fun (s : ℝ → ℂ) p (v : ℝ) => (v : ℂ) * deriv s p) 1 1
      (fun (i j : Fin 2) q => if i = 0 ∧ j = 1 then (q : ℂ) else 0)
      (fun (i : Fin 2) (_ : ℝ) => if i = 0 then (1 : ℝ) else 3) ![5, 7] 0 (fun q => (q : ℂ)) 2 =
      -(31 / (16 * π)) := by
  have hd : deriv (fun q : ℝ => (q : ℂ)) = fun _ => 1 := by
    funext q
    exact (Complex.ofRealCLM.hasDerivAt (x := q)).deriv.trans (by simp)
  have h3 : deriv (fun q : ℝ => (q : ℂ) * 3) 2 = 3 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (2 : ℝ))).mul_const (3 : ℂ)).deriv
  simp [hitchinFormulaValue, hitchinCombination, Fin.sum_univ_two, hd, h3]
  ring

/-- Coefficients of `2√-1 ∂_z ⊗ ∂_z` in the vectors `∂_x`, `∂_y`. -/
def shearCoefficient (i j : Fin 2) : ℂ :=
  Complex.I / 2 * (![1, -Complex.I] i * ![1, -Complex.I] j)

/-- With the shear's coefficients the formula is `-√-1/4πk ∇_{∂/∂z} ∇_{∂/∂z}`. -/
theorem hitchinFormulaValue_eq_planeOperator (k : ℕ) {s : ℂ × ℝ → ℂ} (hs : ContDiff ℝ ∞ s)
    (p : ℂ × ℝ) :
    hitchinFormulaValue (covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k) k 0
      (fun i j _ => shearCoefficient i j) (fun i _ => (![1, Complex.I] i, 0)) 0 0 s p =
      planeOperator k s p := by
  have hT : ∀ v : ℂ × ℝ, DifferentiableAt ℝ
      (fun q => covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k s q v) p := fun v => by
    have h1 : ContDiff ℝ ∞ fun q => fderiv ℝ s q v :=
      ((hs.fderiv_right (m := ∞) (by simp))).clm_apply contDiff_const
    have h2 : ContDiff ℝ ∞ fun q : ℂ × ℝ =>
        (((k : ℕ) * (v.2 - π * (q.1.re * v.1.im - q.1.im * v.1.re)) : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul (contDiff_const.sub (contDiff_const.mul
          (((Complex.reCLM.contDiff.comp contDiff_fst).mul contDiff_const).sub
            ((Complex.imCLM.contDiff.comp contDiff_fst).mul contDiff_const)))))
    simp only [covDeriv, mfderiv_eq_fderiv]
    exact (h1.add ((h2.mul contDiff_const).mul hs)).differentiable (by simp) p
  have hlin : ∀ (a b : ℂ) (F G : ℂ × ℝ → ℂ), DifferentiableAt ℝ F p → DifferentiableAt ℝ G p →
      ∀ w, covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k (fun q => a * F q + b * G q) p w =
        a * covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k F p w +
          b * covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k G p w := fun a b F G hF hG w => by
    simp only [covDeriv, mfderiv_eq_fderiv]
    erw [((hF.hasFDerivAt.const_mul a).add (hG.hasFDerivAt.const_mul b)).fderiv]
    have key : ∀ X Y P u v : ℂ,
        a * X + b * Y + P * (a * u + b * v) = a * (X + P * u) + b * (Y + P * v) :=
      fun _ _ _ _ _ => by ring
    exact key (fderiv ℝ F p w) (fderiv ℝ G p w) _ _ _
  have hz : planeDz k s = fun q => (1 / 2 : ℂ) * covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k s q
      ((1, 0) : ℂ × ℝ) + (-Complex.I / 2) * covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k s q
      ((Complex.I, 0) : ℂ × ℝ) := by
    funext q
    simp only [planeDz]
    ring
  have hc : ∀ (a : ℂ) (v w : ℂ × ℝ), covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k
      (fun q => a * covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k s q v) p w =
      a * covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k
        (fun q => covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k s q v) p w := fun a v w => by
    simpa using hlin a 0 _ _ (hT v) (hT v) w
  rw [planeOperator, hz]
  simp only [planeDz, hitchinFormulaValue, Fin.sum_univ_two, shearCoefficient,
    Matrix.cons_val_zero, Matrix.cons_val_one, hc]
  rw [hlin _ _ _ _ (hT _) (hT _), hlin _ _ _ _ (hT _) (hT _)]
  simp only [hitchinCombination, Pi.zero_apply, mul_zero, zero_mul, add_zero, Nat.cast_zero]
  ring_nf

/-- On the prequantised plane, sheared by `J' = -conj`, the bivector of Hitchin's tensor
decomposes into the constant Hamiltonian vectors `∂_x`, `∂_y`, and the formula is the operator
that solves Hitchin's equation at the Gaussian. -/
theorem hitchinFormulaValue_plane (k : ℕ) (hk : k ≠ 0) :
    IsContractedBivector (fun X => Complex.I * X) (fun Y => -conj Y) lineCovector (-lineBivector) ∧
    IsBivectorDecomposition (-lineBivector) lineCovector planeArea shearCoefficient
      ![1, Complex.I] ∧
    ∀ p, SatisfiesDeformationEquation Prod.fst (fun z : ℂ => Complex.I * z)
      (fun z => -(conj z))
      (covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k (planeSection k (-(π * k / 2))) p)
      (covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k
        (fun q => hitchinFormulaValue (covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k) k 0
          (fun i j _ => shearCoefficient i j) (fun i _ => (![1, Complex.I] i, 0)) 0 0
          (planeSection k (-(π * k / 2))) q) p) := by
  refine ⟨⟨fun α β => ?_, fun α β hα => ?_, fun α Y => ?_⟩, fun α Z => ?_, fun p => ?_⟩
  · simp only [LinearMap.neg_apply, isContractedBivector_line.symm α β]
  · simp only [LinearMap.neg_apply, isContractedBivector_line.vanish α β hα, neg_zero]
  · simp only [LinearMap.neg_apply, isContractedBivector_line.contract α Y, mul_neg, map_neg]
    ring
  · have hZ : holomorphicPart (lineCovector Z) =
        (1 / 2 : ℂ) * ((Z.im : ℂ) + Complex.I * Z.re) := by
      show (1 / 2 : ℂ) * (lineCovector Z 1 - Complex.I * lineCovector Z Complex.I) = _
      rw [lineCovector_apply, lineCovector_apply]
      simp
    simp only [LinearMap.neg_apply, lineBivector_apply, hZ, Fin.sum_univ_two, shearCoefficient]
    simp [holomorphicPart, planeArea]
    ring_nf
    simp only [Complex.I_sq, Complex.I_pow_three]
    ring
  · have hop : (fun q => hitchinFormulaValue (covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k) k 0
        (fun i j _ => shearCoefficient i j) (fun i _ => (![1, Complex.I] i, 0)) 0 0
        (planeSection k (-(π * k / 2))) q) = planeOperator k (planeSection k (-(π * k / 2))) := by
      funext q
      exact hitchinFormulaValue_eq_planeOperator k (contDiff_planeSection k _) q
    rw [hop]
    exact satisfiesDeformationEquation_planeOperator hk p

/-- The values on `∂_x`, `∂_y` of the differential of `-σπl|z|²`. -/
def planePotentialDeriv (σ : ℂ) (l : ℕ) (q : ℂ × ℝ) (j : Fin 2) : ℂ :=
  σ * (-2 * π * l * ![(q.1.re : ℂ), (q.1.im : ℂ)] j)

/-- `planePotentialDeriv 1` is the differential of `2πl` times the potential `-|z|²/2` that
`FlatKahlerPlane.isRicciPotential_potential` has for the constant one and the area form: for the
curvature form `2π dx ∧ dy` and the constant `l`, the solution of `0 = 2lω + 2√-1∂∂̄F`. -/
theorem planePotentialDeriv_eq (l : ℕ) (q : ℂ × ℝ) (j : Fin 2) :
    planePotentialDeriv 1 l q j = ((2 * π * l *
      fderiv ℝ Manifold.FlatKahlerPlane.potential q.1 (![1, Complex.I] j) : ℝ) : ℂ) := by
  have h := ((hasFDerivAt_id (𝕜 := ℝ) q.1).norm_sq).const_mul (-(1 / 2) : ℝ)
  rw [show fderiv ℝ Manifold.FlatKahlerPlane.potential q.1 = _ from HasFDerivAt.fderiv h]
  fin_cases j <;> simp [planePotentialDeriv, Complex.inner]

/-- In terms of `∇_{∂/∂z}` the formula of the shear is
`-(2i ∇∇ s + 2i (dF₀ - i dF₁) ∇ s + 8πk f s) / 8π(k + l)`. -/
theorem hitchinFormulaValue_shear {k : ℕ} (hk : k ≠ 0) (l : ℕ) {s : ℂ × ℝ → ℂ}
    (hs : ContDiff ℝ ∞ s) (dF : Fin 2 → ℂ) (f : ℂ) (p : ℂ × ℝ) :
    hitchinFormulaValue (covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k) k l
      (fun i j _ => shearCoefficient i j) (fun i _ => (![1, Complex.I] i, 0)) dF f s p =
      hitchinCombination k l (2 * Complex.I * planeDz k (planeDz k s) p)
        (Complex.I * (dF 0 - Complex.I * dF 1) * planeDz k s p) f (s p) := by
  have h := hitchinFormulaValue_eq_planeOperator k hs p
  simp only [hitchinFormulaValue, hitchinCombination, planeOperator, Pi.zero_apply, mul_zero,
    zero_mul, Finset.sum_const_zero, add_zero, Nat.cast_zero] at h
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have e : (8 * (π : ℂ) * k) ≠ 0 := by simp [hk', hπ]
  simp only [hitchinFormulaValue]
  congr 1
  · rw [← mul_right_inj' (neg_ne_zero.2 (one_div_ne_zero e))]
    refine h.trans ?_
    field_simp
    ring
  · simp [Fin.sum_univ_two, shearCoefficient, planeDz]
    ring_nf
    simp only [Complex.I_sq, Complex.I_pow_three]
    ring

/-- The value on `z` times the Gaussian, for a potential of sign `σ` and any function `f`. -/
theorem hitchinFormulaValue_coordinate {k : ℕ} (hk : k ≠ 0) (l : ℕ) (σ : ℂ) (f : ℂ)
    (q : ℂ × ℝ) :
    hitchinFormulaValue (covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k) k l
      (fun i j _ => shearCoefficient i j) (fun i _ => (![1, Complex.I] i, 0))
      (planePotentialDeriv σ l q) f (fun q => q.1 * planeSection k (-(π * k / 2)) q) q =
      (q.1 * ((-Complex.I * π * k * (k + 2 * σ * l) / (4 * (k + l))) * conj q.1 ^ 2 -
          k * f / (k + l)) + Complex.I * (k + σ * l) / (2 * (k + l)) * conj q.1) *
        planeSection k (-(π * k / 2)) q := by
  have hid : Differentiable ℝ fun z : ℂ => z := differentiable_id
  have hG : Differentiable ℝ fun z : ℂ => 1 - (π * k : ℝ) * conj z * z := by
    exact (differentiable_const _).sub
      (((differentiable_const _).mul (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiable).mul hid)
  have e1 : planeDz k (fun q : ℂ × ℝ => q.1 * planeSection k (-(π * k / 2)) q) =
      fun q => (1 - (π * k : ℝ) * conj q.1 * q.1) * planeSection k (-(π * k / 2)) q := by
    rw [planeDz_mul_planeSection k hid]
    funext q
    simp
  have d : ∀ z v : ℂ, fderiv ℝ (fun z : ℂ => 1 - (π * k : ℝ) * conj z * z) z v =
      -((π * k : ℝ) : ℂ) * (conj v * z + conj z * v) := by
    intro z v
    have h : HasFDerivAt (fun z : ℂ => 1 - (π * k : ℝ) * conj z * z) _ z :=
      ((((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt (x := z)).const_mul
        ((π * k : ℝ) : ℂ)).mul (hasFDerivAt_id (𝕜 := ℝ) z)).const_sub 1
    rw [h.fderiv]
    simp
    ring
  have hs : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1 * planeSection k (-(π * k / 2)) q :=
    contDiff_fst.mul (contDiff_planeSection k _)
  rw [hitchinFormulaValue_shear hk l hs, e1, planeDz_mul_planeSection k hG]
  simp only [d]
  have hkl : ((k : ℂ) + l) ≠ 0 := by
    rw [← Nat.cast_add]; exact Nat.cast_ne_zero.2 (by omega)
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hq : ((q.1.re : ℂ) - Complex.I * q.1.im) = conj q.1 := by
    apply Complex.ext <;> simp
  have hpot : planePotentialDeriv σ l q 0 - Complex.I * planePotentialDeriv σ l q 1 =
      σ * (-2 * π * l) * conj q.1 := by
    rw [← hq]; simp [planePotentialDeriv]; ring
  rw [hpot]
  simp only [hitchinCombination, map_one, Complex.conj_I]
  push_cast
  field_simp
  ring_nf
  simp only [Complex.I_pow_three]
  ring

/-- **The sign of `∇_{G∂F}`.**  On the plane the potential of the constant `l` is `-πl|z|²`.  With it
and `f = -√-1πl z̄²/4` the formula solves Hitchin's equation at the holomorphic section `z` times
the Gaussian; with the opposite sign of `∇_{G∂F}` it does for no function `f`. -/
theorem hitchinFormulaValue_plane_sign {k l : ℕ} (hk : k ≠ 0) :
    (∀ p, SatisfiesDeformationEquation Prod.fst (fun z : ℂ => Complex.I * z)
      (fun z => -(conj z))
      (covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k (fun q => q.1 * planeSection k (-(π * k / 2)) q) p)
      (covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k
        (fun q => hitchinFormulaValue (covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k) k l
          (fun i j _ => shearCoefficient i j) (fun i _ => (![1, Complex.I] i, 0))
          (planePotentialDeriv 1 l q) (-(Complex.I * π * l / 4) * conj q.1 ^ 2)
          (fun q => q.1 * planeSection k (-(π * k / 2)) q) q) p)) ∧
    (l ≠ 0 → ∀ f : ℂ → ℂ, Differentiable ℝ f →
      ¬ ∀ p, SatisfiesDeformationEquation Prod.fst (fun z : ℂ => Complex.I * z)
        (fun z => -(conj z))
        (covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k (fun q => q.1 * planeSection k (-(π * k / 2)) q) p)
        (covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k
          (fun q => hitchinFormulaValue (covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k) k l
            (fun i j _ => shearCoefficient i j) (fun i _ => (![1, Complex.I] i, 0))
            (planePotentialDeriv (-1) l q) (f q.1)
            (fun q => q.1 * planeSection k (-(π * k / 2)) q) q) p)) := by
  have hkl : ((k : ℂ) + l) ≠ 0 := by
    rw [← Nat.cast_add]; exact Nat.cast_ne_zero.2 (by omega)
  have hc := (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiable
  refine ⟨fun p w w' w'' h1 h2 => ?_, fun hl f hf h => ?_⟩
  · have e : ∀ q : ℂ × ℝ, hitchinFormulaValue (covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k) k l
        (fun i j _ => shearCoefficient i j) (fun i _ => (![1, Complex.I] i, 0))
        (planePotentialDeriv 1 l q) (-(Complex.I * π * l / 4) * conj q.1 ^ 2)
        (fun q => q.1 * planeSection k (-(π * k / 2)) q) q =
        (fun z : ℂ => -(Complex.I * π * k / 4) * (z * (conj z * conj z)) +
          Complex.I / 2 * conj z) q.1 * planeSection k (-(π * k / 2)) q := fun q => by
      rw [hitchinFormulaValue_coordinate hk]
      congr 1
      field_simp
      ring
    simp only [e]
    have hd : ∀ v : ℂ, fderiv ℝ (fun z : ℂ => -(Complex.I * π * k / 4) * (z * (conj z * conj z)) +
        Complex.I / 2 * conj z) p.1 v = -(Complex.I * π * k / 4) *
          (v * (conj p.1 * conj p.1) + 2 * p.1 * (conj p.1 * conj v)) +
          Complex.I / 2 * conj v := by
      intro v
      have hz := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt (x := p.1)
      have h' : HasFDerivAt (fun z : ℂ => -(Complex.I * π * k / 4) * (z * (conj z * conj z)) +
          Complex.I / 2 * conj z) _ p.1 :=
        (((hasFDerivAt_id (𝕜 := ℝ) p.1).mul (hz.mul hz)).const_mul _).add (hz.const_mul _)
      rw [h'.fderiv]
      simp
      ring
    have hne : Differentiable ℝ fun z : ℂ => -(Complex.I * π * k / 4) * (z * (conj z * conj z)) +
        Complex.I / 2 * conj z :=
      ((differentiable_id.mul (hc.mul hc)).const_mul _).add (hc.const_mul _)
    simp only [covDeriv_mul_planeSection k (hne p.1), hd]
    rw [covDeriv_mul_planeSection k (H := fun z => z) differentiableAt_id, h1, h2]
    simp
    ring_nf
    simp only [Complex.I_sq]
    ring
  · let H : ℂ → ℂ := fun z => z * ((-Complex.I * π * k * (k + 2 * (-1) * l) / (4 * (k + l))) *
      (conj z * conj z) - k * f z / (k + l)) + Complex.I * (k + (-1) * l) / (2 * (k + l)) * conj z
    have e : ∀ q : ℂ × ℝ, hitchinFormulaValue (covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k) k l
        (fun i j _ => shearCoefficient i j) (fun i _ => (![1, Complex.I] i, 0))
        (planePotentialDeriv (-1) l q) (f q.1)
        (fun q => q.1 * planeSection k (-(π * k / 2)) q) q =
        H q.1 * planeSection k (-(π * k / 2)) q := fun q => by
      rw [hitchinFormulaValue_coordinate hk]
      simp only [H]
      ring
    simp only [e] at h
    have hHd : HasFDerivAt H _ 0 :=
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).mul
        ((((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.mul
          (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt).const_mul _).sub
          (((hf 0).hasFDerivAt.const_mul (k : ℂ)).mul_const ((k : ℂ) + l)⁻¹))).add
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.const_mul _)
    have h0 := h (0, 0) (1, 0) (Complex.I, 0) (-1, 0) (by simp) (by simp)
    rw [covDeriv_mul_planeSection k (H := fun z => z) differentiableAt_id,
      covDeriv_mul_planeSection k hHd.differentiableAt,
      covDeriv_mul_planeSection k hHd.differentiableAt] at h0
    rw [hHd.fderiv] at h0
    simp [H, planeSection] at h0
    have hl' : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hl
    apply hl'
    field_simp at h0
    ring_nf at h0
    simp only [Complex.I_sq] at h0
    linear_combination (-1 / 4 : ℂ) * h0

end Plane

section Endomorphisms

open scoped MatrixGroups

/-- The zero map at one name of a point and the identity at the other are no section of the
endomorphisms. -/
theorem not_isSmoothEndomorphismFamily_two_names :
    ¬ IsSmoothEndomorphismFamily 𝓘(ℝ) (valid := fun _ : Bool => True)
      (fun _ _ => (⊤ : Submodule ℂ (ℝ → ℂ))) (fun _ _ => True) (fun Γ => ∃ a, ∀ σ τ, Γ σ τ = a)
      fun a s => if a then s else 0 := fun h => by
  have := congrFun (h.2.1 true false trivial trivial 1 trivial) 0
  simp at this

/-- Over the line, the translations of the functions on the line by the parameter are a section. -/
theorem isSmoothEndomorphismFamily_translation :
    IsSmoothEndomorphismFamily 𝓘(ℝ) (valid := fun _ : ℝ => True)
      (fun _ _ => (⊤ : Submodule ℂ (ℝ → ℂ))) Eq (fun Γ => ContDiff ℝ ∞ fun z : ℝ × ℝ => Γ z.1 z.2)
      fun a s p => s (p + a) := by
  refine ⟨fun _ _ _ _ => ⟨trivial, fun _ _ _ => rfl⟩, fun a a' h _ _ _ => by rw [h],
    fun Γ hΓ s _ hs => ?_⟩
  have h : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      fun q : (ℝ × ℝ) × ℝ => q.2 + Γ q.1.1 q.1.2 :=
    contMDiff_snd.add (hΓ.contMDiff.comp contMDiff_fst)
  exact hs.comp (contMDiff_fst.prodMk h)

/-- Over the line, the multiplications by the absolute value of the parameter are no section: they
do not vary smoothly. -/
theorem not_isSmoothEndomorphismFamily_abs :
    ¬ IsSmoothEndomorphismFamily 𝓘(ℝ) (valid := fun _ : ℝ => True)
      (fun _ _ => (⊤ : Submodule ℂ (ℝ → ℂ))) Eq (fun Γ => ContDiff ℝ ∞ fun z : ℝ × ℝ => Γ z.1 z.2)
      fun a s => ((|a| : ℝ) : ℂ) • s := fun h => by
  have h1 := h.2.2 (fun σ _ => σ) contDiff_fst (fun _ _ => 1) (fun _ => ⟨trivial, trivial⟩)
    contMDiff_const
  have h2 : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => ((|t| : ℝ) : ℂ) := by
    have h3 := h1.comp ((contMDiff_id.prodMk_space (contMDiff_const (c := (0 : ℝ)))).prodMk
      (contMDiff_const (c := (0 : ℝ))))
    simpa [Function.comp_def] using h3
  have h4 := (Complex.reCLM.differentiable.comp (h2.contDiff.differentiable (by simp))) 0
  exact not_differentiableAt_abs_zero (by simpa [Function.comp_def] using h4)

/-- Over the line, complex conjugation of the functions is no section: it is not complex linear. -/
theorem not_isSmoothEndomorphismFamily_conj :
    ¬ IsSmoothEndomorphismFamily 𝓘(ℝ) (valid := fun _ : ℝ => True)
      (fun _ _ => (⊤ : Submodule ℂ (ℝ → ℂ))) Eq (fun Γ => ContDiff ℝ ∞ fun z : ℝ × ℝ => Γ z.1 z.2)
      fun _ s p => (starRingEnd ℂ) (s p) := fun h => by
  have := congrFun ((h.1 0 trivial 1 trivial).2 0 trivial Complex.I) 0
  simp [Complex.ext_iff] at this
  norm_num at this

variable {k : ℕ+}

/-- The multiplications by a smooth function on Teichmüller space are a section of the endomorphisms
of the Verlinde bundle. -/
theorem isEndomorphismSection_smul {φ : (SurfaceGroupExtension g →* SL(2, ℝ)) → ℂ}
    (hφ : ∀ h h', SameMarkedStructure h h' → φ h' = φ h)
    (hd : ∀ Γ : ℝ → ℝ → SurfaceGroupExtension g →* SL(2, ℝ), (∀ σ, IsSmoothMarkingCurve (Γ σ)) →
      (∀ (x : Fin g × Fin 2) (i j : Fin 2),
        ContDiff ℝ ∞ fun z : ℝ × ℝ => (markedGenerator (Γ z.1 z.2) x).1 i j) →
      ContDiff ℝ ∞ fun z : ℝ × ℝ => φ (Γ z.1 z.2)) :
    Q.IsEndomorphismSection k fun h s => φ h • s :=
  ⟨fun _ _ _ hs => ⟨Submodule.smul_mem _ _ hs, fun _ _ _ => by
      beta_reduce; rw [smul_add, smul_comm]⟩,
    fun _ _ e _ s _ => congrArg (· • s) (hφ _ _ e),
    fun Γ hΓ _ _ hs => (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp
      (((hd Γ hΓ.1 hΓ.2).contMDiff.comp contMDiff_fst).prodMk_space hs)⟩

/-- If the multiplications by a function on the markings are a section, then the function has one
value at all the markings of a point where there is a non-zero holomorphic section. -/
theorem eq_of_isEndomorphismSection_smul {φ : (SurfaceGroupExtension g →* SL(2, ℝ)) → ℂ}
    (hφ : Q.IsEndomorphismSection k fun h s => φ h • s)
    {h h' : SurfaceGroupExtension g →* SL(2, ℝ)} (e : SameMarkedStructure h h')
    (h0 : Q.verlindeFibre k h e.1 ≠ ⊥) : φ h' = φ h := by
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  exact smul_left_injective ℂ hs0 (hφ.2.1 h h' e e.1 s hs)

variable {Φ Ψ : (SurfaceGroupExtension g →* SL(2, ℝ)) →
    ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) →
    {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ}

/-- The sum of two sections is one. -/
theorem isEndomorphismSection_add (hΦ : Q.IsEndomorphismSection k Φ)
    (hΨ : Q.IsEndomorphismSection k Ψ) :
    Q.IsEndomorphismSection k fun h s => Φ h s + Ψ h s := by
  refine ⟨fun h hh s hs => ⟨add_mem (hΦ.1 h hh s hs).1 (hΨ.1 h hh s hs).1, fun s' hs' z => ?_⟩,
    fun h h' e hh s hs => congrArg₂ (· + ·) (hΦ.2.1 h h' e hh s hs) (hΨ.2.1 h h' e hh s hs),
    fun Γ hΓ s hs hd => (hΦ.2.2 Γ hΓ s hs hd).add (hΨ.2.2 Γ hΓ s hs hd)⟩
  beta_reduce
  rw [(hΦ.1 h hh s hs).2 s' hs', (hΨ.1 h hh s hs).2 s' hs', smul_add]
  exact add_add_add_comm _ _ _ _

/-- The composite of two sections is one. -/
theorem isEndomorphismSection_comp (hΦ : Q.IsEndomorphismSection k Φ)
    (hΨ : Q.IsEndomorphismSection k Ψ) : Q.IsEndomorphismSection k fun h s => Φ h (Ψ h s) :=
  ⟨fun h hh s hs => ⟨(hΦ.1 h hh _ (hΨ.1 h hh s hs).1).1, fun s' hs' z =>
      (congrArg (Φ h) ((hΨ.1 h hh s hs).2 s' hs' z)).trans
        ((hΦ.1 h hh _ (hΨ.1 h hh s hs).1).2 _ (hΨ.1 h hh s' hs').1 z)⟩,
    fun h h' e hh s hs => (congrArg (Φ h') (hΨ.2.1 h h' e hh s hs)).trans
      (hΦ.2.1 h h' e hh _ (hΨ.1 h hh s hs).1),
    fun Γ hΓ s hs hd => hΦ.2.2 Γ hΓ (fun z => Ψ (Γ z.1 z.2) (s z))
      (fun z => (hs z).imp fun hz h => (hΨ.1 _ hz _ h).1) (hΨ.2.2 Γ hΓ s hs hd)⟩

variable {S : (SurfaceGroupExtension g →* SL(2, ℝ)) →
  {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ}

/-- A section of the endomorphism bundle takes smooth sections of the Verlinde bundle to smooth
sections. -/
theorem isSmoothVerlindeSection_apply (hΦ : Q.IsEndomorphismSection k Φ)
    (hS : Q.IsSmoothVerlindeSection k S) : Q.IsSmoothVerlindeSection k fun h => Φ h (S h) :=
  ⟨fun h hh => (hΦ.1 h hh _ (hS.1 h hh)).1,
    fun h h' e => (congrArg (Φ h') (hS.2.1 h h' e)).trans (hΦ.2.1 h h' e e.1 _ (hS.1 h e.1)),
    fun Γ hΓ => hΦ.2.2 Γ ⟨hΓ.1, hΓ.2.2⟩ (fun z => S (Γ z.1 z.2))
      (fun z => ⟨(hΓ.1 z.1).1 z.2, hS.1 _ _⟩) (hS.2.2 Γ hΓ)⟩

/-- So along a smooth path the derivatives in the connection induced on the endomorphisms exist. -/
theorem differentiable_of_isEndomorphismSection (hΦ : Q.IsEndomorphismSection k Φ)
    (hS : Q.IsSmoothVerlindeSection k S) {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : IsSmoothMarkingCurve c) (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}) :
    Differentiable ℝ fun τ => Φ (c τ) (S (c τ)) p := by
  have hΓ : IsSmoothMarkingFamily fun _ : ℝ => c :=
    ⟨fun _ => hc, fun τ => ⟨fun _ => hc.1 τ, fun x i j =>
      contDiff_const (c := (markedGenerator (c τ) x).1 i j)⟩,
      fun x i j => (hc.2 x i j).comp contDiff_snd⟩
  have h := ((isSmoothVerlindeSection_apply hΦ hS).2.2 _ hΓ).comp
    (((contMDiff_const (c := (0 : ℝ))).prodMk_space contMDiff_id).prodMk
      (contMDiff_const (c := p)))
  exact h.contDiff.differentiable (by simp)

end Endomorphisms

end QuantumRep.SUn.HitchinConnection.Sanity

end
