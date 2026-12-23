import Canon.Topology.VectorBundle.Classical.Operations
import Canon.Topology.VectorBundle.Classical.Examples
import Canon.Geometry.Manifold.Instances.Stiefel
import Canon.Topology.VectorBundle.Complex
import Canon.Topology.VectorBundle.Constructions
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Logic.Relation
import Mathlib.Topology.Compactification.OnePoint.Basic

open Bundle Topology Matrix OnePoint

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)
local notation "𝕊" n:max => Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 : ℝ)

namespace Bundle

section Sphere

variable (𝕜 : Type*) [RCLike 𝕜] {k n : ℕ}

/-- The height `x_{k+2}` of `x ∈ S^{k+1} ⊂ ℝ^{k+2}`: `D₊` is `height ≥ 0`, `D₋` is `height ≤ 0`.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.2.
See more: Randal-Williams, Characteristic classes and K-theory, §1.6; Cohen, Bundles, Homotopy, and
Manifolds, Theorem 4.7.
Catalogue: ht-con-clutching-construction-2. -/
def sphereHeight (x : 𝕊 (k + 1)) : ℝ := (x : 𝔼 (k + 2)) (Fin.last (k + 1))

/-- The radial retraction `x ↦ x'/|x'|`, `x' = (x₁, …, x_{k+1})`, of `S^{k+1}` minus the poles
onto the equator `Sᵏ`; at the poles (`x' = 0`, never on the overlap `|height| < 1/2` where it is
used) the junk value `e₁`.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.2.
See more: Randal-Williams, Characteristic classes and K-theory, §1.6; Cohen, Bundles, Homotopy, and
Manifolds, Theorem 4.7.
Catalogue: ht-con-clutching-construction-2. -/
noncomputable def equatorRetraction (x : 𝕊 (k + 1)) : 𝕊 k :=
  let y : 𝔼 (k + 1) := WithLp.toLp 2 fun i => (x : 𝔼 (k + 2)) (Fin.castSucc i)
  if h : y = 0 then
    ⟨EuclideanSpace.single 0 1, by
      simp only [mem_sphere_iff_norm, sub_zero, PiLp.norm_single, norm_one]⟩
  else ⟨‖y‖⁻¹ • y, by
    simp only [mem_sphere_iff_norm, sub_zero, norm_smul, norm_inv, norm_norm, ne_eq, norm_eq_zero,
      h, not_false_eq_true, inv_mul_cancel₀]⟩

/-- The transition functions of `E_f`: `D₋ → D₊` coordinates is `f(x'/|x'|)`, `D₊ → D₋` its
inverse, the identity otherwise.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.2.
See more: Randal-Williams, Characteristic classes and K-theory, §1.6; Cohen, Bundles, Manifolds, and
Homotopy, 1.3; Cohen, Bundles, Homotopy, and Manifolds.
Catalogue: ht-con-clutching-construction-2. -/
noncomputable def clutchingTransition (f : C(𝕊 k, GL (Fin n) 𝕜)) :
    Bool → Bool → 𝕊 (k + 1) → EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n)
  | false, true, x => toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) (f (equatorRetraction x))
  | true, false, x => toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) ↑(f (equatorRetraction x))⁻¹
  | _, _, _ => 1

/-- The *clutching construction* `E_f → S^{k+1}` of a clutching function `f : Sᵏ → GLₙ(𝕜)`
(`𝕜 = ℝ` or `ℂ`): trivial over the enlarged hemispheres `D₊ = {height > -1/2}` and
`D₋ = {height < 1/2}`, glued over the overlap `Sᵏ × (-1/2, 1/2)` by `f` in each slice — Hatcher's
`D₊ × 𝕜ⁿ ⊔ D₋ × 𝕜ⁿ / (x, v) ∼ (x, f(x) v)`. The bundle is `(clutchingCore 𝕜 f).Fiber`, of rank `n`.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.2.
See more: Randal-Williams, Characteristic classes and K-theory, §1.6; Cohen, Bundles, Homotopy, and
Manifolds, Theorem 4.7.
Catalogue: ht-con-clutching-construction-2. -/
noncomputable def clutchingCore (f : C(𝕊 k, GL (Fin n) 𝕜)) :
    VectorBundleCore 𝕜 (𝕊 (k + 1)) (EuclideanSpace 𝕜 (Fin n)) Bool where
  baseSet
    | true => {x | -(1 / 2) < sphereHeight x}
    | false => {x | sphereHeight x < 1 / 2}
  isOpen_baseSet i := by
    have hc : Continuous (sphereHeight (k := k)) := by unfold sphereHeight; fun_prop
    cases i
    exacts [isOpen_lt hc continuous_const, isOpen_lt continuous_const hc]
  indexAt x := decide (0 ≤ sphereHeight x)
  mem_baseSet_at x := by
    by_cases h : 0 ≤ sphereHeight x <;>
      simp only [h, decide_true, decide_false, one_div, Set.mem_ofPred_eq] <;> linarith
  coordChange := clutchingTransition 𝕜 f
  coordChange_self i _ _ _ := by cases i <;> rfl
  continuousOn_coordChange i j := by
    have hT : Continuous fun A : Matrix (Fin n) (Fin n) 𝕜 =>
        toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) A :=
      LinearMap.continuous_of_finiteDimensional
        { toFun A := toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) A
          map_add' := map_add _
          map_smul' := map_smul _ }
    have hp : Continuous fun x : 𝕊 (k + 1) =>
        (WithLp.toLp 2 fun i => (x : 𝔼 (k + 2)) (Fin.castSucc i) : 𝔼 (k + 1)) := by fun_prop
    have hne : ∀ x ∈ {x : 𝕊 (k + 1) | sphereHeight x < 1 / 2} ∩ {x | -(1 / 2) < sphereHeight x},
        (WithLp.toLp 2 fun i => (x : 𝔼 (k + 2)) (Fin.castSucc i) : 𝔼 (k + 1)) ≠ 0 := by
      rintro x ⟨h1, h2⟩ h0
      have hx : ‖(x : 𝔼 (k + 2))‖ ^ 2 = 1 := by simp only [norm_eq_of_mem_sphere x, one_pow]
      have h0' : ∀ i : Fin (k + 1), (x : 𝔼 (k + 2)) (Fin.castSucc i) = 0 := fun i => by
        simpa only [PiLp.zero_apply] using congrArg (fun y : 𝔼 (k + 1) => y i) h0
      simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc, h0'] at hx
      simp only [Set.mem_ofPred_eq, sphereHeight] at h1 h2
      norm_num at hx
      rcases hx with hx | hx <;> linarith
    have hr : ContinuousOn (equatorRetraction (k := k))
        ({x : 𝕊 (k + 1) | sphereHeight x < 1 / 2} ∩ {x | -(1 / 2) < sphereHeight x}) := by
      refine IsInducing.subtypeVal.continuousOn_iff.2 (ContinuousOn.congr
        ((hp.norm.continuousOn.inv₀ fun x hx => norm_ne_zero_iff.2 (hne x hx)).smul
          hp.continuousOn) fun x hx => ?_)
      simp only [Function.comp_apply, equatorRetraction, hne x hx, ↓reduceDIte, Pi.smul_apply',
        Pi.inv_apply]
    cases i <;> cases j
    · exact continuousOn_const
    · exact (hT.comp (Units.continuous_val.comp f.continuous)).comp_continuousOn hr
    · exact (hT.comp (Units.continuous_coe_inv.comp f.continuous)).comp_continuousOn
        (hr.mono fun x hx => ⟨hx.2, hx.1⟩)
    · exact continuousOn_const
  coordChange_comp i j l x _ v := by
    have h₁ (A : GL (Fin n) 𝕜) (v) : toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) (A : Matrix _ _ 𝕜)⁻¹
        (toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) A v) = v := by
      show (toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) (A : Matrix _ _ 𝕜)⁻¹ *
        toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) A) v = v
      rw [← map_mul, ← Matrix.coe_units_inv, Units.inv_mul, map_one]; rfl
    have h₂ (A : GL (Fin n) 𝕜) (v) : toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) A
        (toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) (A : Matrix _ _ 𝕜)⁻¹ v) = v := by
      show (toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) A *
        toEuclideanCLM (n := Fin n) (𝕜 := 𝕜) (A : Matrix _ _ 𝕜)⁻¹) v = v
      rw [← map_mul, ← Matrix.coe_units_inv, Units.mul_inv, map_one]; rfl
    cases i <;> cases j <;> cases l <;>
      simp only [clutchingTransition, coe_units_inv, h₁, h₂, one_apply_eq_self]

/-- Clutching functions `f, g : Sᵏ → GLₙ(𝕜)` are related when `E_f ≈ E_g` (the equivalence relation
generated by bundle isomorphism, which is already one); the quotient by this setoid corresponds
to the isomorphism classes of clutched bundles, the subset of `Vectⁿ(S^{k+1})` that `Φ` lands in.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.2.
See more: Randal-Williams, Characteristic classes and K-theory, §1.6; Cohen, Bundles, Manifolds, and
Homotopy, 1.3; Cohen, Bundles, Homotopy, and Manifolds.
Catalogue: ht-con-clutching-map. -/
def clutchingSetoid (k n : ℕ) : Setoid C(𝕊 k, GL (Fin n) 𝕜) :=
  Relation.EqvGen.setoid fun f g => Nonempty (VectorBundleIso 𝕜 (EuclideanSpace 𝕜 (Fin n))
    (clutchingCore 𝕜 f).Fiber (EuclideanSpace 𝕜 (Fin n)) (clutchingCore 𝕜 g).Fiber)

/-- The *clutching map* `Φ : [Sᵏ, GLₙ(𝕜)] → Vectⁿ(S^{k+1})`, `Φ[f] = [E_f]`, as the map together
with its defining law.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.2.
See more: Randal-Williams, Characteristic classes and K-theory, §1.6; Cohen, Bundles, Manifolds, and
Homotopy, 1.3; Cohen, Bundles, Homotopy, and Manifolds.
Catalogue: ht-con-clutching-map. -/
structure ClutchingMap (k n : ℕ) where
  /-- The map on free homotopy classes. -/
  toFun : ContinuousMap.HomotopyClasses (𝕊 k) (GL (Fin n) 𝕜) → Quotient (clutchingSetoid 𝕜 k n)
  /-- `Φ [f] = [E_f]`. -/
  toFun_mk (f : C(𝕊 k, GL (Fin n) 𝕜)) : toFun (Quotient.mk _ f) = Quotient.mk _ f

end Sphere

section Generalized

variable (R : Type*) [Semiring R] {X : Type*} [TopologicalSpace X] (F : Type*) (E : X → Type*)
  [∀ x, AddCommMonoid (E x)] [∀ x, Module R (E x)] [TopologicalSpace (TotalSpace F E)]

/-- A *clutching function* for `E → X`: an automorphism `f` of the bundle over `X × S¹` obtained
as the pullback of `E` along `X × S¹ → X`, `f(x, z) : E_x ≅ E_x`.
Original citation: Hatcher, Vector Bundles and K-Theory, §2.1.
See more: Randal-Williams, Characteristic classes and K-theory, §4.1.
Catalogue: ht-con-clutching-construction-3. -/
abbrev ClutchingFunction : Type _ :=
  VectorBundleIso R F ((Prod.fst : X × Circle → X) *ᵖ E) F ((Prod.fst : X × Circle → X) *ᵖ E)

/-- The two disks of `S² = ℂ ∪ {∞}`: `D₀ = {|z| ≤ 1}` by `z ↦ z` (`false`), and
`D∞ = {|z| ≥ 1} ∪ {∞}` by `z ↦ 1/z̄` (`true`, `0 ↦ ∞`); both are the identity on `S¹`.
Original citation: Hatcher, Vector Bundles and K-Theory, §2.1.
See more: Randal-Williams, Characteristic classes and K-theory, §4.1.
Catalogue: ht-con-clutching-construction-3. -/
noncomputable def clutchingDisk : Bool → Metric.closedBall (0 : ℂ) 1 → OnePoint ℂ
  | false, z => (z : ℂ)
  | true, z => if (z : ℂ) = 0 then ∞ else ((starRingEnd ℂ (z : ℂ))⁻¹ : ℂ)

variable {R F E}

/-- The fibres of `[E, f] → X × S²`: `E_x` over `(x, s)`. Indexed by `f` so that the total space
carries the topology glued by `f`.
Original citation: Hatcher, Vector Bundles and K-Theory, §2.1.
See more: Randal-Williams, Characteristic classes and K-theory, §4.1.
Catalogue: ht-con-clutching-construction-3. -/
@[nolint unusedArguments]
def ClutchedFiber (_f : ClutchingFunction R F E) (p : X × OnePoint ℂ) : Type _ := E p.1

/-- The fibres of `[E, f]` are the additive groups of `E`.
Original citation: Hatcher, Vector Bundles and K-Theory, §2.1.
See more: Randal-Williams, Characteristic classes and K-theory, §4.1.
Catalogue: ht-con-clutching-construction-3. -/
instance (f : ClutchingFunction R F E) (p : X × OnePoint ℂ) : AddCommMonoid (ClutchedFiber f p) :=
  inferInstanceAs (AddCommMonoid (E p.1))

/-- The fibres of `[E, f]` are the `R`-modules of `E`.
Original citation: Hatcher, Vector Bundles and K-Theory, §2.1.
See more: Randal-Williams, Characteristic classes and K-theory, §4.1.
Catalogue: ht-con-clutching-construction-3. -/
instance (f : ClutchingFunction R F E) (p : X × OnePoint ℂ) : Module R (ClutchedFiber f p) :=
  inferInstanceAs (Module R (E p.1))

/-- The fibres of `[E, f]` carry the topologies of the fibres of `E`, so that `[E, f]` can be
asked to be a fibre bundle or a vector bundle.
Original citation: Hatcher, Vector Bundles and K-Theory, §2.1.
See more: Randal-Williams, Characteristic classes and K-theory, §4.1.
Catalogue: ht-con-clutching-construction-3. -/
instance [∀ x, TopologicalSpace (E x)] (f : ClutchingFunction R F E) (p : X × OnePoint ℂ) :
    TopologicalSpace (ClutchedFiber f p) :=
  inferInstanceAs (TopologicalSpace (E p.1))

/-- The quotient map `E × D² ⊔ E × D² → [E, f]`: `(true, v, z)` is `v` over `(x, 1/z̄) ∈ X × D∞`;
`(false, v, z)` is `v` over `(x, z) ∈ X × D₀`, except that on `|z| = 1` it is identified with
`(true, f(x, z) v, z)`.
Original citation: Hatcher, Vector Bundles and K-Theory, §2.1.
See more: Randal-Williams, Characteristic classes and K-theory, §4.1.
Catalogue: ht-con-clutching-construction-3. -/
noncomputable def clutchingMk (f : ClutchingFunction R F E) :
    Bool × TotalSpace F E × Metric.closedBall (0 : ℂ) 1 → TotalSpace F (ClutchedFiber f)
  | (true, p, z) => ⟨(p.proj, clutchingDisk true z), p.2⟩
  | (false, p, z) => ⟨(p.proj, clutchingDisk false z), if h : ‖(z : ℂ)‖ = 1 then
      f.fiberEquiv (p.proj, (⟨z, mem_sphere_zero_iff_norm.2 h⟩ : Submonoid.unitSphere ℂ)) p.2
      else p.2⟩

/-- The *clutching construction* `[E, f] → X × S²`: two copies of `E × D²` with `E × S¹`
identified via `f`, i.e. the quotient topology of `clutchingMk f`.
Original citation: Hatcher, Vector Bundles and K-Theory, §2.1.
See more: Randal-Williams, Characteristic classes and K-theory, §4.1.
Catalogue: ht-con-clutching-construction-3. -/
noncomputable instance (f : ClutchingFunction R F E) :
    TopologicalSpace (TotalSpace F (ClutchedFiber f)) :=
  TopologicalSpace.coinduced (clutchingMk f) inferInstance

end Generalized

/-- The clutching function `z ↦ zᵐ` (scalar multiplication) of the trivial line bundle `1` over a
point; `[1, z] ≈ H` is the canonical line bundle over `S² = ℂP¹`.
Original citation: Hatcher, Vector Bundles and K-Theory, §2.1.
See more: Randal-Williams, Characteristic classes and K-theory, §4.3 and proof of Lemma 3.2.1.
Catalogue: ht-def-negative-tensor-power-h-of-the-canonical-line-bundle-over-s. -/
noncomputable def circlePowClutching (m : ℤ) : ClutchingFunction ℂ ℂ (Trivial Unit ℂ) := by
  have key (c : Circle → ℂ) (hc : Continuous c) : Continuous fun x : TotalSpace ℂ
      ((Prod.fst : Unit × Circle → Unit) *ᵖ (Trivial Unit ℂ)) => TotalSpace.mk' ℂ
        (E := (Prod.fst : Unit × Circle → Unit) *ᵖ (Trivial Unit ℂ)) x.proj
        (c x.proj.2 • x.snd) := by
    have hs : Continuous fun x : TotalSpace ℂ ((Prod.fst : Unit × Circle → Unit) *ᵖ
        (Trivial Unit ℂ)) => (x.snd : ℂ) := continuous_snd.comp
      ((Trivial.homeomorphProd Unit ℂ).continuous.comp (Pullback.continuous_lift ℂ _ _))
    refine (inducing_pullbackTotalSpaceEmbedding ℂ _ _).continuous_iff.2 ?_
    exact (Pullback.continuous_proj ℂ _ _).prodMk
      ((Trivial.homeomorphProd Unit ℂ).symm.continuous.comp
      ((continuous_fst.comp (Pullback.continuous_proj ℂ _ _)).prodMk ((hc.comp (continuous_snd.comp
        (Pullback.continuous_proj ℂ _ _))).mul hs)))
  have hz : Continuous fun z : Circle => ((z ^ m : Circle) : ℂ) :=
    continuous_subtype_val.comp (continuous_zpow m)
  exact { fiberEquiv := fun p =>
            { toFun := fun v => ((p.2 ^ m : Circle) : ℂ) • v
              invFun := fun v => ((p.2 ^ m : Circle) : ℂ)⁻¹ • v
              map_add' := fun v w => smul_add _ v w
              map_smul' := fun a v => smul_comm _ a v
              left_inv := fun v => inv_smul_smul₀ (Circle.coe_ne_zero _) v
              right_inv := fun v => smul_inv_smul₀ (Circle.coe_ne_zero _) v }
          continuous_toFun := key _ hz
          continuous_invFun := key _ (hz.inv₀ fun _ => Circle.coe_ne_zero _) }

/-- The *negative tensor power* `H⁻¹` of the canonical line bundle `H` over `S²`: the clutched
bundle over `pt × S²` of the trivial line bundle with clutching function `z ⁻¹`.
Original citation: Hatcher, Vector Bundles and K-Theory, §2.1.
See more: Randal-Williams, Characteristic classes and K-theory, §4.3 and proof of Lemma 3.2.1.
Catalogue: ht-def-negative-tensor-power-h-of-the-canonical-line-bundle-over-s. -/
abbrev CanonicalLineInv : Unit × OnePoint ℂ → Type := ClutchedFiber (circlePowClutching (-1))

section OperatorNorm

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedSpace ℂ F] {E : X → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, Module ℂ (E x)] [FiberBundle F E] [VectorBundle ℝ F E] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [VectorBundle ℂ F E]

/-- The *operator norm* `‖α‖ = sup_{|v| = 1} |α(v)|` of an endomorphism `α` of `E × S¹`, for the
Hermitian metric `g` on `E` (`|v|² = g(v, v)`). `0` for the zero bundle; for noncompact `X` and
unbounded `α` Lean's `sup` is the junk value `0` (Hatcher's standing `X` is compact Hausdorff).
Original citation: Hatcher, Vector Bundles and K-Theory, §2.1.
See more: Randal-Williams, Characteristic classes and K-theory, proof of Proposition 4.2.1.
Catalogue: ht-def-operator-norm. -/
noncomputable def clutchingOpNorm (g : HermitianMetric F E)
    (α : VectorBundleEnd ℂ F ((Prod.fst : X × Circle → X) *ᵖ E)) : ℝ :=
  ⨆ (p : X × Circle) (v : {v : E p.1 // g.inner p.1 v v = 1}),
    Real.sqrt (g.inner p.1 (α.fiberMap p (v : E p.1)) (α.fiberMap p (v : E p.1)))

end OperatorNorm

section Polynomial

variable {X : Type*} [TopologicalSpace X] (F : Type*) (E : X → Type*) [∀ x, AddCommMonoid (E x)]
  [∀ x, Module ℂ (E x)] [TopologicalSpace (TotalSpace F E)]

/-- A *Laurent polynomial clutching function* of degree `≤ n`: a clutching function
`ℓ(x, z) = Σ_{|i| ≤ n} aᵢ(x) zⁱ` with `aᵢ` endomorphisms of `E` (the sum is invertible since `ℓ`
is an automorphism).
Original citation: Hatcher, Vector Bundles and K-Theory, §2.1.
See more: Randal-Williams, Characteristic classes and K-theory, §4.2.
Catalogue: ht-def-laurent-polynomial-clutching-function. -/
structure LaurentClutchingFunction (n : ℕ) where
  /-- The clutching function `ℓ`. -/
  toClutchingFunction : ClutchingFunction ℂ F E
  /-- The coefficients `aᵢ`, `-n ≤ i ≤ n`. -/
  coeff : Finset.Icc (-(n : ℤ)) n → VectorBundleEnd ℂ F E
  /-- `ℓ(x, z) = Σ_{|i| ≤ n} zⁱ aᵢ(x)`. -/
  fiberEquiv_apply (x : X) (z : Circle) (v : E x) : (toClutchingFunction.fiberEquiv (x, z) v : E x)
    = ∑ i : Finset.Icc (-(n : ℤ)) n, ((z : ℂ) ^ (i : ℤ)) • (coeff i).fiberMap x v

/-- A *polynomial clutching function* of degree `≤ n`: `q(x, z) = Σ_{i ≤ n} aᵢ(x) zⁱ`.
Original citation: Hatcher, Vector Bundles and K-Theory, §2.1.
See more: Randal-Williams, Characteristic classes and K-theory, §4.3 and Proposition 4.4.1.
Catalogue: ht-def-polynomial-clutching-function. -/
structure PolynomialClutchingFunction (n : ℕ) where
  /-- The clutching function `q`. -/
  toClutchingFunction : ClutchingFunction ℂ F E
  /-- The coefficients `aᵢ`, `0 ≤ i ≤ n`. -/
  coeff : Fin (n + 1) → VectorBundleEnd ℂ F E
  /-- `q(x, z) = Σ_{i ≤ n} zⁱ aᵢ(x)`. -/
  fiberEquiv_apply (x : X) (z : Circle) (v : E x) : (toClutchingFunction.fiberEquiv (x, z) v : E x)
    = ∑ i : Fin (n + 1), ((z : ℂ) ^ (i : ℕ)) • (coeff i).fiberMap x v

/-- A *linear clutching function* `a(x) z + b(x)`, `a, b` endomorphisms of `E`.
Original citation: Hatcher, Vector Bundles and K-Theory, §2.1.
See more: Randal-Williams, Characteristic classes and K-theory, §4.4.
Catalogue: ht-def-linear-clutching-function. -/
structure LinearClutchingFunction where
  /-- The clutching function. -/
  toClutchingFunction : ClutchingFunction ℂ F E
  /-- The coefficient `a` of `z`. -/
  a : VectorBundleEnd ℂ F E
  /-- The constant coefficient `b`. -/
  b : VectorBundleEnd ℂ F E
  /-- The clutching function is `(x, z) ↦ a(x) z + b(x)`. -/
  fiberEquiv_apply (x : X) (z : Circle) (v : E x) :
    (toClutchingFunction.fiberEquiv (x, z) v : E x) = (z : ℂ) • a.fiberMap x v + b.fiberMap x v

end Polynomial

end Bundle
