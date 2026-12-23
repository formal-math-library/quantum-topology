/-
Tests for the Verlinde bundle, Hitchin's operators and the quantum representations.
-/
import Canon.QuantumRep.SUn.Representation
import Canon.QuantumRep.SUn.Teichmuller.Sanity
import Canon.Lemmas.FurtherTheory.Faithful.Assembly.QuantumModuli
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.FrameFlatness
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.ModuliTensor
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Topology
import Canon.Lemmas.FurtherTheory.Faithful.MappingClass.Action
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Order
import Canon.Lemmas.FurtherTheory.Faithful.Operator.SecondOrder
import Canon.Lemmas.FurtherTheory.Faithful.Operator.SmoothField
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.Quantum
import Canon.Lemmas.FurtherTheory.Faithful.Teichmuller.Coordinates
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Positivity
import Canon.Lemmas.FurtherNotions.ExplicitFormula.HitchinForm
import Canon.Lemmas.FurtherNotions.ExplicitFormula.HeatLaws
import Canon.Lemmas.FurtherNotions.HexagonFamily.ScalarForm
import Canon.Lemmas.FurtherNotions.HitchinFormula.RotatedCurve
import Canon.Lemmas.QuantisationTheory.HyperellipticKernel.ModuliAction
import Canon.Lemmas.QuantisationTheory.ModuliPush.Moves
import Canon.Lemmas.QuantumRep.HitchinOperator
import Canon.Lemmas.QuantumRep.SUnRankOne.Moduli
import Canon.Lemmas.Manifold.ExistsMFDerivEq
import Canon.Lemmas.Manifold.KahlerKoszul
import Canon.Lemmas.Surface.FlatTorusInduced
import Canon.Lemmas.Surface.PointPush.Exists
import Canon.Lemmas.Surface.PuncturedFlatTorus
import Canon.Lemmas.FurtherNotions.LeviCivita.Values
import Canon.Lemmas.Manifold.CechDeRham.WedgeDifferential
import Canon.Lemmas.Manifold.DifferentialForm.OpensSheaf
import Canon.Lemmas.Manifold.DifferentialOperator.FiniteVolume
import Canon.Lemmas.Manifold.DifferentialOperator.VolumePositive
import Canon.Lemmas.Riemannian.RoundSphere
import Canon.Lemmas.Riemannian.ConstantCurvatureTensors
import Canon.Lemmas.Riemannian.VolumeMeasure
import Canon.Lemmas.Riemannian.Geometrisation.MetricComap
import Canon.Lemmas.Geometry.SpaceForm.Metric
import Canon.Surface.ExtensionAut.Sanity
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Canon.Lemmas.Supplements.QuantumRep.HitchinExists
import Canon.Lemmas.Supplements.QuantumRep.TensorNormalisation
import Canon.Lemmas.FurtherProofs.HitchinFlatness.SmoothStructure
import Canon.Manifold.LeviCivita.Sanity
import Canon.Lemmas.FurtherNotions.ThetaIdentification.GenusTwo
import Canon.Lemmas.FurtherTheory.Faithful.MappingClass.Naturality

/-!
# Tests for `QuantumRep.SUn.QuantumModuli.IsHitchinOperator` and the representations built on it

The Gaussian sections of the prequantised plane are holomorphic and solve Hitchin's equation for a
shear of its complex structure with the symbol of Hitchin's operators, and one second order
operator on the plane has that symbol and solves the equation.  Hitchin's explicit formula solves
the equation over the plane with any metric and has that symbol on every moduli space, and its
Ricci potentials are computed on the sphere and on the disc.

Products of holomorphic sections are holomorphic at the sum of the levels and real multiples are
not.  A gauge change by a phase that is not constant is no lift, and two lifts of one mapping class
differ by a locally constant element of the circle.  Operators that differ by scalars on the fibres
have the same flat sections, and the automorphisms fixing the flat lines contain the identity and
are closed under products, inverses and conjugation.

On the flat torus, for `SU(2)` and `d = 0`, the elliptic involution induces the identity of the
moduli space and a shear does not, and in genus two the hyperelliptic involution induces it.  For
odd degree in genus two the trivial class induces it, although a push over it moves a point.
Forgetting the puncture is onto, and for `d = 0` the pushes of the puncture fix the moduli space
and the flat lines, so that these depend only on the class of the closed surface.  In every degree
they act as translations by `n`-torsion, and the moduli kernel can be computed from any one class
over the given one, in any marking that preserves the orientation.

The products of an operator form with a smooth function on the moduli space are an operator form;
its products with a function on the circle bundle, with an entry of the marking or with the values
at a point need not be one.  In genus two, for `SU(2)` and degree `0`, no automorphism of the line
bundle lies over a constant map, some operator form gives no connection in the Verlinde bundle, and
some connection in the bundle is not Hitchin's, whose formula fixes the operators up to the
derivative of a function.
-/

noncomputable section

namespace QuantumRep.SUn

open FlatConnection
open scoped MatrixGroups

/-- The transformation `T` of families of vectors fixes the lines of the families that satisfy
`flat`: at every point that satisfies `valid` it multiplies them by a non-zero scalar. -/
def FixesLines {X V : Type*} [SMul ℂ V] (flat : (X → V) → Prop) (valid : X → Prop)
    (T : (X → V) → X → V) : Prop :=
  ∀ S, flat S → ∀ x, valid x → ∃ a : ℂ, a ≠ 0 ∧ T S x = a • S x

namespace QuantumModuli

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)

/-- The families of operators on the functions on the circle bundle, one for every marking and
velocity of markings. -/
abbrev OperatorFamily : Type :=
  (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    (Q.CircleBundle → ℂ) →ₗ[ℂ] (Q.CircleBundle → ℂ)

/-- Translation by `φ`, with one of its lifts to the line bundle, fixes every covariantly constant
section of the projectivised Verlinde bundle of the connection with operators `u`. -/
def FixesFlatLines (k : ℕ+) (u : Q.OperatorFamily)
    (hu : Q.IsHitchinOperator k u) (φ : SurfaceGroupExtension.centreAut g) : Prop :=
  ∃ Ψ : Q.BundleLift fun m m' => m' = φ • m,
    FixesLines (Q.IsCovariantConstant k u hu) IsTeichmullerPoint (Q.translate φ Ψ)

end QuantumModuli

end QuantumRep.SUn

namespace QuantumRep.SUn.Representation.Sanity

open FlatConnection Filter Topology Asymptotics
open FurtherTheory.Faithful.Marking (isSmoothMarkingCurve_comp isTeichmullerPoint_comp)
open scoped Manifold ContDiff MatrixGroups Real

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)

/-- The rotation of the bundle over the irreducible locus by the angle `t`. -/
def rotate (t : ℝ) (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}) :
    {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} :=
  ⟨Circle.exp t • p.1, by
    rw [← (Q.proj_eq_iff p.1 (Circle.exp t • p.1)).2 ⟨_, rfl⟩]
    exact p.2⟩

theorem contMDiff_rotate (t : ℝ) :
    ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)) ∞ (rotate Q t) :=
  Q.contMDiff_rotation.comp
      (contMDiff_const.prodMk contMDiff_id
      (f := fun _ : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} => t))

theorem contMDiff_rotationMap :
    ContMDiff (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1))) (𝓡 (moduliDim g n + 1)) ∞
      fun q : ℝ × Q.CircleBundle => rotate Q q.1 q.2 :=
  Q.contMDiff_rotation

theorem contMDiff_rotationCurve (p : Q.CircleBundle) :
    ContMDiff 𝓘(ℝ) (𝓡 (moduliDim g n + 1)) ∞ fun t => rotate Q t p :=
  Q.contMDiff_rotation.comp (contMDiff_id.prodMk contMDiff_const (f := fun t : ℝ => t))

theorem rotate_add (a b : ℝ) (p : Q.CircleBundle) :
    rotate Q (a + b) p = rotate Q a (rotate Q b p) :=
  Subtype.ext (by simp [rotate, smul_smul])

/-- The rotation curve of a point has connection value one at every time. -/
theorem θ_rotationCurve (t : ℝ) (p : Q.CircleBundle) :
    Q.θ (rotate Q t p)
      (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n + 1)) (fun τ => rotate Q τ p) t (1 : ℝ)) = 1 := by
  have he : (fun τ => rotate Q τ p) =
      (fun τ => rotate Q τ (rotate Q t p)) ∘ fun τ : ℝ => τ - t := by
    funext τ
    simp [Function.comp_apply, ← rotate_add Q]
  have hd : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun τ : ℝ => τ - t) t (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id t).sub_const t).hasMFDerivAt
  have hc := ((contMDiff_rotationCurve Q (rotate Q t p)).mdifferentiableAt (by simp)
    (x := t - t)).hasMFDerivAt.comp (f := fun τ : ℝ => τ - t) t hd
  rw [he, hc.mfderiv]
  have key : ∀ τ : ℝ, τ = 0 → Q.θ (rotate Q t p)
      (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n + 1)) (fun σ => rotate Q σ (rotate Q t p)) τ (1 : ℝ)) =
        1 := by
    rintro τ rfl
    exact Q.θ_vertical (rotate Q t p)
  exact key _ (sub_self t)

/-- A gauge change by the phase `r` adds `dr` to the connection. -/
theorem θ_gauge {r : Q.CircleBundle → ℝ} {p : Q.CircleBundle}
    (hr : MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ) r p)
    (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) :
    Q.θ (rotate Q (r p) p)
      (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)) (fun q => rotate Q (r q) q) p v) =
      (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ) r p v) : ℝ) + Q.θ p v := by
  have hF := (contMDiff_rotationMap Q).mdifferentiableAt (by simp) (x := (r p, p))
  have hpair := hr.hasMFDerivAt.prodMk (hasMFDerivAt_id (I := 𝓡 (moduliDim g n + 1)) p)
  have hc := hF.hasMFDerivAt.comp (f := fun q => (r q, q)) p hpair
  rw [show (fun q => rotate Q (r q) q) =
      (fun q : ℝ × Q.CircleBundle => rotate Q q.1 q.2) ∘ fun q => (r q, q)
    from rfl, hc.mfderiv]
  refine (congrArg (Q.θ (rotate Q (r p) p)) (mfderiv_prod_eq_add_apply hF)).trans ?_
  refine ((Q.θ (rotate Q (r p) p)).map_add _ _).trans (congrArg₂ (· + ·) ?_ ?_)
  · have h1 := θ_rotationCurve Q (r p) p
    set a : ℝ := id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ) r p v) with ha
    refine Eq.trans (congrArg (Q.θ (rotate Q (r p) p)) ?_) (Eq.trans
      ((Q.θ (rotate Q (r p) p)).map_smul a _) (Eq.trans (congrArg (a • ·) h1) (mul_one a)))
    exact Eq.trans (congrArg _ (mul_one a).symm)
      ((mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n + 1)) (fun τ => rotate Q τ p) (r p)).map_smul a (1 : ℝ))
  · exact Q.θ_invariant (r p) p v

/-- A section of the `k`-th power is multiplied by `exp(-ikt)` under the rotation by `t`. -/
theorem apply_rotate {k : ℕ+} {f : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ}
    (hf : f ∈ Q.smoothSections k) (t : ℝ)
    (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}) : f (rotate Q t p) * Complex.exp
        (t * Complex.I) ^ (k : ℕ) = f p := by
  have h := hf.2 (Circle.exp t) p (rotate Q t p) rfl
  rwa [Circle.coe_exp] at h

/-- The rotation field at a point of the bundle. -/
def rotationField (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}) : EuclideanSpace ℝ
    (Fin (moduliDim g n + 1)) :=
  mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n + 1)) (fun t => rotate Q t p) 0 (1 : ℝ)

/-- The covariant derivative of a section along the rotation field vanishes. -/
theorem cov_rotation {k : ℕ+} {f : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ}
    (hf : f ∈ Q.smoothSections k) (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}) :
    Q.cov k f p (rotationField Q p) = 0 := by
  have h := mfderiv_comp (I' := 𝓡 (moduliDim g n + 1)) (0 : ℝ)
    (hf.1.mdifferentiableAt (by simp) (x := rotate Q 0 p))
    ((contMDiff_rotationCurve Q p).mdifferentiableAt (by simp) (x := (0 : ℝ)))
  have he : (f ∘ fun t => rotate Q t p) =
      fun t : ℝ => f p * Complex.exp ((t : ℂ) * (-((k : ℕ) : ℂ) * Complex.I)) := by
    funext t
    rw [← apply_rotate Q hf t p, Function.comp_apply, mul_assoc, ← Complex.exp_nat_mul,
      ← Complex.exp_add]
    simp [mul_comm, mul_left_comm, mul_assoc]
  have hd : HasDerivAt (fun t : ℝ => f p * Complex.exp ((t : ℂ) * (-((k : ℕ) : ℂ) * Complex.I)))
      (f p * (-((k : ℕ) : ℂ) * Complex.I)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * (-((k : ℕ) : ℂ) * Complex.I))
        (-((k : ℕ) : ℂ) * Complex.I) 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
        (-((k : ℕ) : ℂ) * Complex.I)
    simpa using h1.cexp.const_mul (f p)
  rw [he, mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv] at h
  have hf' : (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) f p (rotationField Q p)) : ℂ) =
      f p * (-((k : ℕ) : ℂ) * Complex.I) := by
    have key : ∀ q, q = rotate Q 0 p →
        (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) f q (rotationField Q p)) : ℂ) =
          f p * (-((k : ℕ) : ℂ) * Complex.I) := by
      rintro q rfl
      exact (DFunLike.congr_fun h (1 : ℝ)).symm.trans (one_smul ℝ _)
    exact key p (Subtype.ext (by simp [rotate]))
  have hv : Q.θ p (rotationField Q p) = 1 := Q.θ_vertical p
  simp only [QuantumModuli.cov, covDeriv]
  rw [hf', hv]
  push_cast
  ring

/-- Non-zero constants are no sections of a positive power. -/
theorem const_notMem_smoothSections (k : ℕ+)
    (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}) :
    (fun _ => 1 : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) ∉ Q.smoothSections k :=
        by
  intro h
  have h1 := apply_rotate Q h (π / (k : ℕ)) p
  rw [← Complex.exp_nat_mul, one_mul] at h1
  have h2 : ((k : ℕ) : ℂ) * (((π / (k : ℕ) : ℝ) : ℂ) * Complex.I) = π * Complex.I := by
    push_cast
    have : ((k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.pos.ne'
    field_simp
  rw [h2, Complex.exp_pi_mul_I] at h1
  norm_num at h1

/-- Holomorphic sections are sections. -/
theorem verlindeFibre_le (k : ℕ+) (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (hh : IsTeichmullerPoint h) : Q.verlindeFibre k h hh ≤ Q.smoothSections k :=
  fun _ hf => hf.1

/-- Ampleness gives a non-zero holomorphic section at every large level. -/
theorem exists_ne_zero_of_isAmple (hQ : Q.IsAmple)
    (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d})
    (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h) :
    ∃ k₀ : ℕ+, ∀ k, k₀ ≤ k → ∃ s ∈ Q.verlindeFibre k h hh, s p ≠ 0 := by
  obtain ⟨k₀, hk⟩ := Filter.eventually_atTop.1 (hQ h hh)
  refine ⟨k₀, fun k hk' => ?_⟩
  obtain ⟨F, ⟨-, hs⟩, hne⟩ := (hk k hk').1 p.1
  exact ⟨_, hs, hne⟩

/-- The operators of a connection restrict to linear endomorphisms of the smooth sections, whose
values turn as sections do under the rotations. -/
theorem restrict_apply_rotate {k : ℕ+} {u : Q.OperatorFamily}
    (hu : Q.IsConnectionForm k u) (c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ))
    (hc : IsSmoothMarkingCurve c) (t a : ℝ) (s : Q.smoothSections k)
        (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}) :
    ((u (c t) (markingVelocity c t)).restrict (hu.mem_smoothSections c hc t) s).1 (rotate Q a p) *
        Complex.exp (a * Complex.I) ^ (k : ℕ) =
      u (c t) (markingVelocity c t) s.1 p :=
  apply_rotate Q (hu.mem_smoothSections c hc t s.1 s.2) a p

/-- Two lifts of one mapping class differ at each point by an element of the circle. -/
theorem lift_eq_smul (α : SurfaceGroupExtension.centreAut g)
    (Ψ Ψ' : Q.BundleLift fun m m' => m' = α • m) (p : Q.Total) :
    ((Q.proj_eq_iff _ _).1 ((Ψ.rel_proj p).trans (Ψ'.rel_proj p).symm)).choose •
        Ψ.toHomeomorph p = Ψ'.toHomeomorph p :=
  ((Q.proj_eq_iff _ _).1 ((Ψ.rel_proj p).trans (Ψ'.rel_proj p).symm)).choose_spec

/-- The equation on open sets, the field `solvesLocally` of
`QuantumModuli.IsProjectiveHitchinConnection`. -/
abbrev SolvesLocally (Q : QuantumModuli g n d) (k : ℕ+) (u : Q.OperatorFamily) : Prop :=
  ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ (t : ℝ),
      HoldsWhereLocally (Q.smoothSections k) (Q.IsHolomorphicAt (c t) (hc.1 t) k) fun s p =>
        SatisfiesDeformationEquation (Q.dproj p)
          (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p))
          (Q.complexStructureVariation c hc t (Q.projIrr p))
          (Q.cov k s p) (Q.cov k (u (c t) (markingVelocity c t) s) p)

/-- The second order part, the field `hasSymbol` of
`QuantumModuli.IsProjectiveHitchinConnection`. -/
abbrev HasSymbol (Q : QuantumModuli g n d) (k : ℕ+) (u : Q.OperatorFamily) : Prop :=
  ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ (t : ℝ),
    HasSecondOrderSymbol Q.projIrr Q.IsSmoothFunction (Q.smoothSections k)
      (fun p f X => ∀ Y, Q.curvatureForm (Q.projIrr p) X Y = Q.dFunction f (Q.projIrr p) Y)
      (fun p X => hitchinSymbolValue (Q.curvatureForm (Q.projIrr p))
        (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p))
        (Q.complexStructureVariation c hc t (Q.projIrr p)) k (Nat.gcd n d.val) X)
      fun s => u (c t) (markingVelocity c t) s

/-- A one-form on Teichmüller space with complex values, written in markings and their velocities:
it is the same for two paths that give one path in Teichmüller space, linear in the velocity, and
smooth. -/
structure IsScalarOneForm
    (a : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) → ℂ) :
    Prop where
  congr_marking : ∀ c c', IsSmoothMarkingCurve c → IsSmoothMarkingCurve c' →
    (∀ t, SameMarkedStructure (c t) (c' t)) → ∀ t : ℝ,
      a (c' t) (markingVelocity c' t) = a (c t) (markingVelocity c t)
  linear_velocity : ∀ c c₁ c₂, IsSmoothMarkingCurve c → IsSmoothMarkingCurve c₁ →
    IsSmoothMarkingCurve c₂ → ∀ t : ℝ, c₁ t = c t → c₂ t = c t → ∀ x y : ℝ,
      markingVelocity c t = x • markingVelocity c₁ t + y • markingVelocity c₂ t →
        a (c t) (markingVelocity c t) =
          x * a (c₁ t) (markingVelocity c₁ t) + y * a (c₂ t) (markingVelocity c₂ t)
  smooth_velocity : ∀ Γ : ℝ → ℝ → SurfaceGroupExtension g →* SL(2, ℝ),
    (∀ τ, IsSmoothMarkingCurve (Γ τ)) →
    (∀ (x : Fin g × Fin 2) (i j : Fin 2),
      ContDiff ℝ ∞ fun z : ℝ × ℝ => (markedGenerator (Γ z.1 z.2) x).1 i j) →
    ContDiff ℝ ∞ fun τ => a (Γ τ 0) (markingVelocity (Γ τ) 0)

/-- Adding a scalar one-form on Teichmüller space keeps the properties of the operators: they
determine a connection up to scalars only. -/
theorem isConnectionForm_add_scalar {k : ℕ+} {u : Q.OperatorFamily} (hu : Q.IsConnectionForm k u)
    {a : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) → ℂ}
    (ha : IsScalarOneForm a) :
    Q.IsConnectionForm k fun h v => u h v + a h v • LinearMap.id := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro c hc t s hs
    exact add_mem (hu.mem_smoothSections c hc t s hs) (Submodule.smul_mem _ _ hs)
  · intro c c' hc hc' he t s hs
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      hu.congr_marking c c' hc hc' he t s hs, ha.congr_marking c c' hc hc' he t]
  · intro c c₁ c₂ hc hc₁ hc₂ t h₁ h₂ x y hv s hs p
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    have e := hu.linear_velocity c c₁ c₂ hc hc₁ hc₂ t h₁ h₂ x y hv s hs p
    simp only at e
    rw [e, ha.linear_velocity c c₁ c₂ hc hc₁ hc₂ t h₁ h₂ x y hv]
    ring
  · intro Γ hΓ hΓs s hs hss
    have ha' := (ha.smooth_velocity Γ hΓ hΓs).contMDiff.comp
      (contMDiff_fst (I := 𝓘(ℝ)) (J := 𝓡 (moduliDim g n + 1)) (M := ℝ) (N := Q.CircleBundle))
    exact (hu.smooth_velocity Γ hΓ hΓs s hs hss).add
      (contDiff_mul.contMDiff.comp (ha'.prodMk_space hss))
  · intro c hc t s hs a b e ha' hb he p h1 h2 h3
    exact (congrArg₂ (· + ·) (hu.order_le_two c hc t s hs a b e ha' hb he p h1 h2 h3)
      (by simp [h1])).trans (add_zero 0)
  · intro c hc t s hs p w w' w'' h1 h2
    have hus := hu.mem_smoothSections c hc t s hs.1
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
    rw [Q.cov_add k hus.1 (Submodule.smul_mem _ _ hs.1).1,
      Q.cov_add k hus.1 (Submodule.smul_mem _ _ hs.1).1, Q.cov_smul k hs.1.1, Q.cov_smul k hs.1.1,
      (show Q.cov k s p w' = Complex.I * Q.cov k s p w from hs.2.1 p w w' h1)]
    linear_combination hu.dbar_eq c hc t s hs p w w' w'' h1 h2
  · intro c hc t s hs
    obtain ⟨F, hF, hFu⟩ := hu.continuous_extension c hc t s hs
    obtain ⟨G, hG, hGs⟩ := hs.2.2
    exact ⟨fun x => F x + a (c t) (markingVelocity c t) * G x,
      hF.add (continuous_const.mul hG), fun p => by simp [hFu, hGs]⟩

/-- Adding scalars keeps the solution of the equation on open sets. -/
theorem solvesLocally_add_scalar {k : ℕ+} {u : Q.OperatorFamily}
    (hu : Q.IsConnectionForm k u) (hloc : SolvesLocally Q k u)
    (a : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) → ℂ) :
    SolvesLocally Q k fun h v => u h v + a h v • LinearMap.id := by
  intro c hc t s hs U hU hol p hp w w' w'' h1 h2
  have hus := hu.mem_smoothSections c hc t s hs
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
  rw [Q.cov_add k hus.1 (Submodule.smul_mem _ _ hs).1,
    Q.cov_add k hus.1 (Submodule.smul_mem _ _ hs).1, Q.cov_smul k hs.1, Q.cov_smul k hs.1,
    (show Q.cov k s p w' = Complex.I * Q.cov k s p w from hol p hp w w' h1)]
  linear_combination hloc c hc t s hs U hU hol p hp w w' w'' h1 h2

/-- Where the moduli space is smooth the connection is that of the operators of Hitchin's formula;
elsewhere the equation on open sets, the symbol and the invariance take its place. -/
theorem isProjectiveHitchinConnection_iff {k : ℕ+} {u : Q.OperatorFamily} :
    (HasSmoothModuli g n d → (Q.IsProjectiveHitchinConnection k u ↔
      Q.IsConnectionForm k u ∧ Q.HasExplicitFormula k u)) ∧
    (¬ HasSmoothModuli g n d → (Q.IsProjectiveHitchinConnection k u ↔
      Q.IsConnectionForm k u ∧ SolvesLocally Q k u ∧ HasSymbol Q k u ∧
        Q.CommutesWithTwists k u)) :=
  ⟨fun hM => ⟨fun h => ⟨h.toIsConnectionForm, h.2 hM⟩, fun h =>
      ⟨QuantumModuli.isHitchinOperator_iff.2 ⟨h.1, fun _ => h.2⟩, fun _ => h.2,
        fun h' => (h' hM).elim, fun h' => (h' hM).elim, fun h' => (h' hM).elim⟩⟩,
    fun hM => ⟨fun h => ⟨h.toIsConnectionForm, h.3 hM, h.4 hM, h.5 hM⟩, fun ⟨h₁, h₂, h₃, h₄⟩ =>
      ⟨QuantumModuli.isHitchinOperator_iff.2 ⟨h₁, fun h' => (hM h').elim⟩,
        fun h' => (hM h').elim, fun _ => h₂, fun _ => h₃, fun _ => h₄⟩⟩⟩

/-- Where the moduli space is a manifold, the connection of the projectivised bundle is the one that
Hitchin's connection induces. -/
theorem isProjectiveHitchinConnection_iff_isHitchinOperator (hM : HasSmoothModuli g n d) {k : ℕ+}
    {u : Q.OperatorFamily} : Q.IsProjectiveHitchinConnection k u ↔ Q.IsHitchinOperator k u :=
  ⟨fun h => h.toIsHitchinOperator, fun h =>
    ((isProjectiveHitchinConnection_iff Q).1 hM).2 ⟨h.toIsConnectionForm, h.formula hM⟩⟩

/-- Example: over the moduli space of rank two and odd degree on a surface of genus two, which is a
manifold, Hitchin's connection exists at every level. -/
theorem exists_isHitchinOperator_rankTwo : ∃ Q : QuantumModuli 2 2 (1 : ZMod 2),
    ∀ k : ℕ+, ∃ u : Q.OperatorFamily, Q.IsHitchinOperator k u ∧
      Q.IsProjectiveHitchinConnection k u := by
  obtain ⟨Q⟩ := FurtherTheory.Faithful.nonempty_quantumModuli le_rfl two_pos (1 : ZMod 2)
  refine ⟨Q, fun k => ?_⟩
  obtain ⟨u, hu⟩ := Supplements.exists_isProjectiveHitchinConnection Q le_rfl (by decide) k
  exact ⟨u, hu.toIsHitchinOperator, hu⟩

/-- For coprime rank and degree there is one Hitchin connection: its operators are determined on the
smooth sections. -/
theorem isHitchinOperator_unique (hn : 2 ≤ n) (hd : Nat.Coprime d.val n) {k : ℕ+}
    {u u' : Q.OperatorFamily} (hu : Q.IsHitchinOperator k u) (hu' : Q.IsHitchinOperator k u')
    {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c) (t : ℝ)
    {s : Q.CircleBundle → ℂ} (hs : s ∈ Q.smoothSections k) :
    u (c t) (markingVelocity c t) s = u' (c t) (markingVelocity c t) s :=
  Supplements.eq_of_hasExplicitFormula hn hd (hu.formula (.inl ⟨hn, hd⟩))
    (hu'.formula (.inl ⟨hn, hd⟩)) hc t hs

/-- Over the line the exponential is parallel for the connection with the operators `v`, along the
paths of all speeds. -/
theorem covDerivAlong_exp (a t : ℝ) :
    covDerivAlong deriv (fun _ v : ℝ => (v : ℂ) • (LinearMap.id : (Unit → ℂ) →ₗ[ℂ] (Unit → ℂ)))
      (fun τ => a * τ) (fun τ _ => Complex.exp (a * τ)) t = 0 := by
  have h1 : HasDerivAt (fun τ : ℝ => Complex.exp (a * τ)) (Complex.exp (a * t) * a) t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (a : ℂ)).cexp
  have h2 : deriv (fun τ => a * τ) t = a := by simp
  funext p
  simp [covDerivAlong, h1.deriv, h2, mul_comm]

/-- Solving the equation on open sets gives the equation at the holomorphic sections over the
whole moduli space, the one that a connection in the Verlinde bundle needs. -/
theorem dbar_eq_of_solvesLocally {k : ℕ+} {u : Q.OperatorFamily}
    (hloc : SolvesLocally Q k u) (c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ))
    (hc : IsSmoothMarkingCurve c) (t : ℝ) {s : Q.CircleBundle → ℂ}
    (hs : s ∈ Q.verlindeFibre k (c t) (hc.1 t)) (p : Q.CircleBundle) :
    SatisfiesDeformationEquation (Q.dproj p) (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p))
      (Q.complexStructureVariation c hc t (Q.projIrr p))
      (Q.cov k s p) (Q.cov k (u (c t) (markingVelocity c t) s) p) :=
  hloc c hc t s hs.1 Set.univ isOpen_univ (fun q _ => hs.2.1 q) p trivial

/-- The zero operators solve the equation on open sets only where the sections holomorphic on an
open set are killed along the first variation of the complex structure. -/
theorem cov_variation_eq_zero_of_zero_solvesLocally {k : ℕ+}
    (h0 : SolvesLocally Q k fun _ _ => 0) (c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ))
    (hc : IsSmoothMarkingCurve c) (t : ℝ) {s : Q.CircleBundle → ℂ} (hs : s ∈ Q.smoothSections k)
    {U : Set Q.CircleBundle} (hU : IsOpen U)
    (hol : ∀ q ∈ U, Q.IsHolomorphicAt (c t) (hc.1 t) k s q) {p : Q.CircleBundle} (hp : p ∈ U)
    (w w' w'' : EuclideanSpace ℝ (Fin (moduliDim g n + 1)))
    (h1 : Q.dproj p w' = Q.complexStructure (c t) (hc.1 t) (Q.projIrr p) (Q.dproj p w))
    (h2 : Q.dproj p w'' = Q.complexStructureVariation c hc t (Q.projIrr p) (Q.dproj p w)) :
    Q.cov k s p w'' = 0 := by
  have e := h0 c hc t s hs U hU hol p hp w w' w'' h1 h2
  have z : ∀ v, Q.cov k (0 : Q.CircleBundle → ℂ) p v = 0 := fun v => by
    have h := Q.cov_smul k (contMDiff_const (c := (0 : ℂ))) 0 p v
    rwa [zero_mul, show (0 : ℂ) • (fun _ : Q.CircleBundle => (0 : ℂ)) = 0 from zero_smul ℂ _] at h
  simpa [z] using e

/-- Adding scalars keeps the order and the symbol: both see only the second order term. -/
theorem hasSymbol_add_scalar {k : ℕ+} {u : Q.OperatorFamily} (h : HasSymbol Q k u)
    (a : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) → ℂ) :
    HasSymbol Q k fun h v => u h v + a h v • LinearMap.id := by
  refine fun c hc t => ⟨fun s hs a₁ b e ha hb he p h1 h2 h3 => ?_,
    fun s hs f hf p X h1 hX => ?_⟩
  · have e0 := (h c hc t).1 s hs a₁ b e ha hb he p h1 h2 h3
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, h1] at e0 ⊢
    rw [e0]
    simp
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    have e0 := (h c hc t).2 s hs f hf p X h1 hX
    beta_reduce at e0
    rw [e0]
    simp [h1]

/-- Adding scalars keeps the invariance under the twists. -/
theorem commutesWithTwists_add_scalar {k : ℕ+} {u : Q.OperatorFamily} (h : Q.CommutesWithTwists k u)
    (a : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) → ℂ) :
    Q.CommutesWithTwists k fun h v => u h v + a h v • LinearMap.id := by
  intro c hc t χ Ψ s hs
  funext p
  simp [h c hc t χ Ψ s hs]

/-- So on a singular moduli space the operators are given up to scalar one-forms only: adding one
gives others. -/
theorem isProjectiveHitchinConnection_add_scalar (hM : ¬ HasSmoothModuli g n d) {k : ℕ+}
    {u : Q.OperatorFamily} (hu : Q.IsProjectiveHitchinConnection k u)
    {a : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) → ℂ}
    (ha : IsScalarOneForm a) :
    Q.IsProjectiveHitchinConnection k fun h v => u h v + a h v • LinearMap.id :=
  ((isProjectiveHitchinConnection_iff Q).2 hM).2
    ⟨isConnectionForm_add_scalar Q hu.toIsConnectionForm ha,
      solvesLocally_add_scalar Q hu.toIsConnectionForm (hu.3 hM) a,
      hasSymbol_add_scalar Q (hu.4 hM) a, commutesWithTwists_add_scalar Q (hu.5 hM) a⟩

/-- Conversely the scalar that two such families differ by varies smoothly wherever some smooth
section does not vanish. -/
theorem contDiff_scalar_of_isConnectionForm {k : ℕ+} {u : Q.OperatorFamily}
    {a : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) → ℂ}
    (hu : Q.IsConnectionForm k u)
    (hua : Q.IsConnectionForm k fun h v => u h v + a h v • LinearMap.id)
    (Γ : ℝ → ℝ → SurfaceGroupExtension g →* SL(2, ℝ)) (hΓ : ∀ τ, IsSmoothMarkingCurve (Γ τ))
    (hΓs : ∀ (x : Fin g × Fin 2) (i j : Fin 2),
      ContDiff ℝ ∞ fun z : ℝ × ℝ => (markedGenerator (Γ z.1 z.2) x).1 i j)
    {s : Q.CircleBundle → ℂ} (hs : s ∈ Q.smoothSections k) {p : Q.CircleBundle} (hp : s p ≠ 0) :
    ContDiff ℝ ∞ fun τ => a (Γ τ 0) (markingVelocity (Γ τ) 0) := by
  have hs' : ContMDiff (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × Q.CircleBundle => s q.2) := hs.1.comp contMDiff_snd
  have h := ((hua.smooth_velocity Γ hΓ hΓs (fun _ => s) (fun _ => hs) hs').sub
    (hu.smooth_velocity Γ hΓ hΓs (fun _ => s) (fun _ => hs) hs')).comp
      (contMDiff_id.prodMk contMDiff_const (f := fun τ : ℝ => τ) (g := fun _ : ℝ => p))
  have h' : ContDiff ℝ ∞ fun τ => a (Γ τ 0) (markingVelocity (Γ τ) 0) * s p := by
    rw [← contMDiff_iff_contDiff]
    convert h using 1
    funext τ
    simp
  simpa [hp] using h'.mul (contDiff_const (c := (s p)⁻¹))

/-- Two forms of connections in the Verlinde bundle differ on every fibre by an endomorphism of it,
so that the connections differ by an endomorphism of the bundle. -/
theorem isConnectionForm_sub_mem_verlindeFibre {k : ℕ+} {u u' : Q.OperatorFamily}
    (hu : Q.IsConnectionForm k u) (hu' : Q.IsConnectionForm k u')
    {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c) (t : ℝ)
    {s : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ}
        (hs : s ∈ Q.verlindeFibre k (c t) (hc.1 t)) :
    u (c t) (markingVelocity c t) s - u' (c t) (markingVelocity c t) s ∈
      Q.verlindeFibre k (c t) (hc.1 t) := by
  have h1 := hu.mem_smoothSections c hc t s hs.1
  have h2 := hu'.mem_smoothSections c hc t s hs.1
  refine ⟨sub_mem h1 h2, fun p v w hvw => ?_, ?_⟩
  · obtain ⟨w'', hw''⟩ := Q.surjective_mfderiv_proj p
      (Q.complexStructureVariation c hc t (Q.projIrr p) (Q.dproj p v))
    have e := hu.dbar_eq c hc t s hs p
      v w w'' hvw hw''
    have e' := hu'.dbar_eq c hc t s hs p
      v w w'' hvw hw''
    have hn := Submodule.smul_mem (Q.smoothSections k) (-1 : ℂ) h2
    change Q.cov k _ p w = Complex.I * Q.cov k _ p v
    rw [sub_eq_add_neg, ← neg_one_smul ℂ (u' (c t) (markingVelocity c t) s),
      Q.cov_add k h1.1 hn.1, Q.cov_add k h1.1 hn.1, Q.cov_smul k h2.1, Q.cov_smul k h2.1]
    linear_combination e - e'
  · obtain ⟨F, hF, hFu⟩ := hu.continuous_extension c hc t s hs
    obtain ⟨F', hF', hFu'⟩ := hu'.continuous_extension c hc t s hs
    exact ⟨F - F', hF.sub hF', fun p => by simp [hFu, hFu']⟩

/-- The smooth sections that are holomorphic at every point of `U`. -/
def holomorphicOn (k : ℕ+) (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h)
    (U : Set Q.CircleBundle) : Submodule ℂ (Q.CircleBundle → ℂ) where
  carrier := {f | f ∈ Q.smoothSections k ∧ ∀ p ∈ U, Q.IsHolomorphicAt h hh k f p}
  zero_mem' := ⟨zero_mem _, fun p _ => (Q.verlindeFibre k h hh).zero_mem.2.1 p⟩
  add_mem' := by
    rintro f f' ⟨hf, hol⟩ ⟨hf', hol'⟩
    refine ⟨add_mem hf hf', fun p hp v w hvw => ?_⟩
    change Q.cov k _ p w = Complex.I * Q.cov k _ p v
    have e : Q.cov k f p w = Complex.I * Q.cov k f p v := hol p hp v w hvw
    have e' : Q.cov k f' p w = Complex.I * Q.cov k f' p v := hol' p hp v w hvw
    rw [Q.cov_add k hf.1 hf'.1, Q.cov_add k hf.1 hf'.1, e, e', mul_add]
  smul_mem' := by
    rintro a f ⟨hf, hol⟩
    refine ⟨Submodule.smul_mem _ a hf, fun p hp v w hvw => ?_⟩
    change Q.cov k _ p w = Complex.I * Q.cov k _ p v
    have e : Q.cov k f p w = Complex.I * Q.cov k f p v := hol p hp v w hvw
    rw [Q.cov_smul k hf.1, Q.cov_smul k hf.1, e, mul_left_comm]

/-- Two families that solve the equation on open sets differ by operators that map the sections
holomorphic on an open set to sections holomorphic there. -/
theorem sub_mem_holomorphicOn {k : ℕ+} {u u' : Q.OperatorFamily}
    (hu : Q.IsConnectionForm k u) (hu' : Q.IsConnectionForm k u')
    (hl : SolvesLocally Q k u) (hl' : SolvesLocally Q k u')
    {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c) (t : ℝ)
    {U : Set Q.CircleBundle} (hU : IsOpen U) :
    ∀ s ∈ holomorphicOn Q k (c t) (hc.1 t) U,
      (u (c t) (markingVelocity c t) - u' (c t) (markingVelocity c t)) s ∈
        holomorphicOn Q k (c t) (hc.1 t) U := by
  intro s hs
  have h1 := hu.mem_smoothSections c hc t s hs.1
  have h2 := hu'.mem_smoothSections c hc t s hs.1
  refine ⟨sub_mem h1 h2, fun p hp v w hvw => ?_⟩
  obtain ⟨w'', hw''⟩ := Q.surjective_mfderiv_proj p
    (Q.complexStructureVariation c hc t (Q.projIrr p) (Q.dproj p v))
  have e := hl c hc t s hs.1 U hU hs.2 p hp v w w'' hvw hw''
  have e' := hl' c hc t s hs.1 U hU hs.2 p hp v w w'' hvw hw''
  have hn := Submodule.smul_mem (Q.smoothSections k) (-1 : ℂ) h2
  change Q.cov k _ p w = Complex.I * Q.cov k _ p v
  rw [LinearMap.sub_apply, sub_eq_add_neg, ← neg_one_smul ℂ (u' (c t) (markingVelocity c t) s),
    Q.cov_add k h1.1 hn.1, Q.cov_add k h1.1 hn.1, Q.cov_smul k h2.1, Q.cov_smul k h2.1]
  linear_combination e - e'

/-- The laws of Hitchin's connection on a singular moduli space: its operators give a connection in
the Verlinde bundle, solve the equation on open sets, have the symbol of his formula and commute
with the twists. -/
structure HasConnectionLaws (k : ℕ+) (u : Q.OperatorFamily) : Prop where
  isHitchinOperator : Q.IsHitchinOperator k u
  solvesLocally : SolvesLocally Q k u
  hasSymbol : HasSymbol Q k u
  commutesWithTwists : Q.CommutesWithTwists k u

/-- At a zero of the function `f` on the moduli space below `p`, its Hamiltonian vector for the
curvature form is `X`. -/
def IsHamiltonianAtZero (f : irreducibleModuli g n d → ℝ) (p : Q.CircleBundle)
    (X : EuclideanSpace ℝ (Fin (moduliDim g n))) : Prop :=
  f (Q.projIrr p) = 0 ∧ ∀ Y, Q.curvatureForm (Q.projIrr p) X Y = Q.dFunction f (Q.projIrr p) Y

/-- The section `f² s`, for a function `f` on the moduli space. -/
def squareMul (f : irreducibleModuli g n d → ℝ) (s : Q.CircleBundle → ℂ) (p : Q.CircleBundle) : ℂ :=
  (f (Q.projIrr p) ^ 2 : ℝ) * s p

/-- The operator `D` is of order at most one and invariant under the torsion of the Jacobian, as the
difference of two of Hitchin's operators is: it keeps the sections holomorphic on open sets,
commutes with the twists and kills `f² s` at the zeros of `f`. -/
structure IsInvariantOfFirstOrder (k : ℕ+) (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (hh : IsTeichmullerPoint h) (D : (Q.CircleBundle → ℂ) →ₗ[ℂ] (Q.CircleBundle → ℂ)) : Prop where
  mem_holomorphicOn : ∀ U, IsOpen U → ∀ s ∈ holomorphicOn Q k h hh U, D s ∈ holomorphicOn Q k h hh U
  comp_restrict : ∀ (χ : Fin g × Fin 2 → ZMod n) (Ψ : Q.BundleLift (QuantumModuli.IsTwist χ)),
    ∀ s ∈ Q.smoothSections k, D (s ∘ Ψ.restrict) = D s ∘ Ψ.restrict
  apply_squareMul : ∀ s ∈ Q.smoothSections k, ∀ f, Q.IsSmoothFunction f → ∀ p X,
    IsHamiltonianAtZero Q f p X → D (squareMul Q f s) p = 0

variable {Q} in
/-- Two families with the laws of Hitchin's connection differ by operators of order at most one,
invariant under the torsion of the Jacobian.  This is why the connection is fixed up to scalar
one-forms. -/
theorem HasConnectionLaws.sub {k : ℕ+} {u u' : Q.OperatorFamily} (hu : HasConnectionLaws Q k u)
    (hu' : HasConnectionLaws Q k u') {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : IsSmoothMarkingCurve c) (t : ℝ) :
    IsInvariantOfFirstOrder Q k (c t) (hc.1 t)
      (u (c t) (markingVelocity c t) - u' (c t) (markingVelocity c t)) where
  mem_holomorphicOn _ hU := sub_mem_holomorphicOn Q hu.1.1 hu'.1.1 hu.2 hu'.2 hc t hU
  comp_restrict χ Ψ s hs := funext fun q => by
    have e := congrFun (hu.4 c hc t χ Ψ s hs) q
    have e' := congrFun (hu'.4 c hc t χ Ψ s hs) q
    simp only [Function.comp_apply] at e e' ⊢
    simp [e, e']
  apply_squareMul s hs f hf p X hX :=
    sub_eq_zero.2 (((hu.3 c hc t).2 s hs f hf p X hX.1 hX.2).trans
      ((hu'.3 c hc t).2 s hs f hf p X hX.1 hX.2).symm)

/-- Operators that differ by a scalar on every fibre of the Verlinde bundle have the same
covariantly constant sections. -/
theorem isCovariantConstant_congr {k : ℕ+} {u u' : Q.OperatorFamily}
    (hu : Q.IsHitchinOperator k u) (hu' : Q.IsHitchinOperator k u')
    (hd : ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t : ℝ, ∃ a : ℂ,
      ∀ s ∈ Q.verlindeFibre k (c t) (hc.1 t),
        u' (c t) (markingVelocity c t) s = u (c t) (markingVelocity c t) s + a • s)
    (S : (SurfaceGroupExtension g →* SL(2, ℝ)) → Q.CircleBundle → ℂ) :
    Q.IsCovariantConstant k u' hu' S ↔ Q.IsCovariantConstant k u hu S := by
  constructor <;> intro hS <;> refine ⟨hS.1, hS.2.1, fun c hc t => ?_⟩ <;>
    obtain ⟨b, hb⟩ := hS.2.2 c hc t <;> obtain ⟨a, ha⟩ := hd c hc t <;>
    have e := ha _ (hS.1 (c t) (hc.1 t)).1
  · refine ⟨b + a, fun p => ?_⟩
    have h := hb p
    simp only [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    convert h using 1
    ring
  · refine ⟨b - a, fun p => ?_⟩
    simp only [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    convert hb p using 1
    ring

/-- The laws fix the connection of `P(V_k)`: any two such families have the same covariantly
constant sections as soon as the only invariant operators of order at most one are scalars on the
fibres, as holds on a moduli space without holomorphic vector fields. -/
theorem isCovariantConstant_iff_of_firstOrder_scalar {k : ℕ+} {u u' : Q.OperatorFamily}
    (hu : HasConnectionLaws Q k u) (hu' : HasConnectionLaws Q k u')
    (H : ∀ h hh D, IsInvariantOfFirstOrder Q k h hh D →
      ∃ a : ℂ, ∀ s ∈ Q.verlindeFibre k h hh, D s = a • s)
    (S : (SurfaceGroupExtension g →* SL(2, ℝ)) → Q.CircleBundle → ℂ) :
    Q.IsCovariantConstant k u' hu'.1 S ↔ Q.IsCovariantConstant k u hu.1 S := by
  refine isCovariantConstant_congr Q hu.1 hu'.1 (fun c hc t => ?_) S
  obtain ⟨a, ha⟩ := H (c t) (hc.1 t) _ (hu'.sub hu hc t)
  exact ⟨a, fun s hs => sub_eq_iff_eq_add'.1 (by simpa using ha s hs)⟩

/-- The connection of `P(V_k)` is the one induced by `∇̂`: a family of holomorphic sections that
varies smoothly along paths is covariantly constant exactly when along every path some multiple of
it is parallel, `∇̂s = 0`. -/
theorem isCovariantConstant_iff_exists_parallel {k : ℕ+} {u : Q.OperatorFamily}
    (hu : Q.IsHitchinOperator k u)
    {S : (SurfaceGroupExtension g →* SL(2, ℝ)) → Q.CircleBundle → ℂ}
    (hS : ∀ h hh, S h ∈ Q.verlindeFibre k h hh ∧ S h ≠ 0)
    (hsame : ∀ h h', IsTeichmullerPoint h → IsTeichmullerPoint h' → SameMarkedStructure h h' →
      ∃ a : ℂ, S h' = a • S h)
    (hsm : ∀ c, IsSmoothMarkingCurve c → ContMDiff (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
      fun q : ℝ × Q.CircleBundle => S (c q.1) q.2) :
    Q.IsCovariantConstant k u hu S ↔ ∀ c, IsSmoothMarkingCurve c →
      ∃ f : ℝ → ℂ, Differentiable ℝ f ∧ ∀ t, f t ≠ 0 ∧
        covDerivAlong markingVelocity u c (fun τ => f τ • S (c τ)) t = 0 := by
  have hF : ∀ c, IsSmoothMarkingCurve c → ∀ p, ContDiff ℝ ∞ fun τ => S (c τ) p := fun c hc p =>
    ((hsm c hc).comp (contMDiff_id.prodMk contMDiff_const (f := fun τ : ℝ => τ)
      (g := fun _ : ℝ => p))).contDiff
  constructor
  · intro h c hc
    choose a ha using h.2.2 c hc
    have hcont : Continuous a := continuous_iff_continuousAt.2 fun t₀ => by
      obtain ⟨p, hp⟩ := Function.ne_iff.1 (hS (c t₀) (hc.1 t₀)).2
      have hG : Continuous fun τ => u (c τ) (markingVelocity c τ) (S (c τ)) p := by
        have h1 := (hu.smooth_velocity (fun τ σ => c (τ + σ))
          (fun τ => ⟨fun σ => hc.1 _, fun x i j => (hc.2 x i j).comp (by fun_prop)⟩)
          (fun x i j => (hc.2 x i j).comp (by fun_prop)) (fun τ => S (c τ))
          (fun τ => (hS _ (hc.1 τ)).1.1) (hsm c hc)).continuous.comp
            (Continuous.prodMk_left p)
        refine h1.congr fun τ => ?_
        have hv : markingVelocity (fun σ => c (τ + σ)) 0 = markingVelocity c τ := by
          funext x i j
          simpa [markingVelocity] using
            deriv_comp_const_add (fun σ => (markedGenerator (c σ) x).1 i j) τ 0
        simp [hv]
      have e : (fun τ => (deriv (fun τ => S (c τ) p) τ -
          u (c τ) (markingVelocity c τ) (S (c τ)) p) / S (c τ) p) =ᶠ[nhds t₀] a := by
        filter_upwards [(hF c hc p).continuous.continuousAt.eventually_ne hp] with τ hτ
        rw [(ha τ p).deriv, add_sub_cancel_left, mul_div_cancel_right₀ _ hτ]
      exact ((((hF c hc p).continuous_deriv (by simp)).sub hG).continuousAt.div
        (hF c hc p).continuous.continuousAt hp).congr e
    have hf : ∀ t, HasDerivAt (fun t => Complex.exp (-∫ τ in (0 : ℝ)..t, a τ))
        (Complex.exp (-∫ τ in (0 : ℝ)..t, a τ) * -a t) t := fun t =>
      ((hcont.integral_hasStrictDerivAt 0 t).hasDerivAt.neg).cexp
    refine ⟨_, fun t => (hf t).differentiableAt,
      fun t => ⟨Complex.exp_ne_zero _, funext fun p => ?_⟩⟩
    have e := ((hf t).mul (ha t p)).deriv
    simp only [covDerivAlong, Pi.smul_apply, smul_eq_mul, map_smul, Pi.zero_apply]
    rw [show (fun τ => Complex.exp (-∫ τ in (0 : ℝ)..τ, a τ) * S (c τ) p) = _ * _ from rfl, e]
    ring
  · refine fun h => ⟨hS, hsame, fun c hc t => ?_⟩
    obtain ⟨f, hf, h⟩ := h c hc
    refine ⟨-deriv f t / f t, fun p => ?_⟩
    have h1 := ((hF c hc p).differentiable (by simp) t).hasDerivAt
    have h2 := congrFun (h t).2 p
    have h3 : deriv (fun τ => f τ * S (c τ) p) t = _ := ((hf t).hasDerivAt.mul h1).deriv
    simp only [covDerivAlong, Pi.smul_apply, smul_eq_mul, map_smul, Pi.zero_apply, h3] at h2
    refine h1.congr_deriv ?_
    have := (h t).1
    field_simp
    linear_combination h2

/-- The zero operators have Hitchin's symbol only where the complex structure has no first
variation. -/
theorem form_variation_eq_zero_of_zero {k : ℕ+}
    (h0 : HasSymbol Q k fun _ _ => 0) (c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ))
    (hc : IsSmoothMarkingCurve c) (t : ℝ) (s : Q.CircleBundle → ℂ) (hs : s ∈ Q.smoothSections k)
    (f : irreducibleModuli g n d → ℝ) (hf : Q.IsSmoothFunction f) (p : Q.CircleBundle)
    (hsp : s p ≠ 0) (X : EuclideanSpace ℝ (Fin (moduliDim g n))) (hfp : f (Q.projIrr p) = 0)
    (hX : ∀ Y, Q.curvatureForm (Q.projIrr p) X Y = Q.dFunction f (Q.projIrr p) Y) :
    Q.form (Q.projIrr p) (Q.complexStructureVariation c hc t (Q.projIrr p) X) X = 0 := by
  have h := (h0 c hc t).2 s hs f hf p X hfp hX
  have hpos : ((k : ℕ) : ℂ) + (Nat.gcd n d.val : ℕ) ≠ 0 := by
    have h1 : 0 < (k : ℕ) + Nat.gcd n d.val := Nat.add_pos_left k.pos _
    exact_mod_cast h1.ne'
  simp only [hitchinSymbolValue, hitchinTensorValue, QuantumModuli.curvatureForm, angularForm,
    LinearMap.zero_apply, Pi.zero_apply] at h
  simp [hsp, hpos] at h
  have := congrArg Complex.re h
  simpa [Real.pi_ne_zero] using this

/-- The zero operators make the trivial connection preserve the Verlinde bundle only where the
holomorphic sections are killed along the first variation of the complex structure. -/
theorem cov_variation_eq_zero_of_zero {k : ℕ+}
    (h0 : Q.IsConnectionForm k fun _ _ => 0) (c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ))
    (hc : IsSmoothMarkingCurve c) (t : ℝ) {s : Q.CircleBundle → ℂ}
    (hs : s ∈ Q.verlindeFibre k (c t) (hc.1 t)) (p : Q.CircleBundle)
    (w w' w'' : EuclideanSpace ℝ (Fin (moduliDim g n + 1)))
    (h1 : Q.dproj p w' = Q.complexStructure (c t) (hc.1 t) (Q.projIrr p) (Q.dproj p w))
    (h2 : Q.dproj p w'' = Q.complexStructureVariation c hc t (Q.projIrr p) (Q.dproj p w)) :
    Q.cov k s p w'' = 0 := by
  have e := h0.dbar_eq c hc t s hs p
    w w' w'' h1 h2
  have z : ∀ v, Q.cov k (0 : Q.CircleBundle → ℂ) p v = 0 := fun v => by
    have h := Q.cov_smul k (contMDiff_const (c := (0 : ℂ))) 0 p v
    rwa [zero_mul, show (0 : ℂ) • (fun _ : Q.CircleBundle => (0 : ℂ)) = 0 from zero_smul ℂ _] at h
  simpa [z] using e

/-- The complex structure is differentiable along every path in Teichmüller space, and `J'` in the
equation of Hitchin's operators is its derivative in the direction of the path. -/
theorem hasDerivAt_complexStructure (c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ))
    (hc : IsSmoothMarkingCurve c) (t : ℝ) (m : irreducibleModuli g n d)
    (X : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    HasDerivAt (fun τ => Q.complexStructure (c τ) (hc.1 τ) m X)
      (Q.complexStructureVariation c hc t m X) t :=
  ((FurtherTheory.Faithful.contDiff_complexStructure
    (FurtherTheory.Faithful.hasHolomorphicFamilies_charted Q.toPrequantumModuli) hc.1 hc.2 m
    X).differentiable (by simp) t).hasDerivAt

/-- The derivative of the equation of the holomorphic sections along a path: the derivative of a
family of holomorphic sections satisfies `(√-1/2) J'∇¹·⁰ s + ∇⁰·¹ s' = 0`. -/
theorem satisfiesDeformationEquation_deriv {k : ℕ+}
    (c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)) (hc : IsSmoothMarkingCurve c) (t : ℝ)
    {s : ℝ → Q.CircleBundle → ℂ} {s' : Q.CircleBundle → ℂ}
    (hs : ∀ τ, s τ ∈ Q.verlindeFibre k (c τ) (hc.1 τ)) (p : Q.CircleBundle)
    (hd : ∀ v, HasDerivAt (fun τ => Q.cov k (s τ) p v) (Q.cov k s' p v) t)
    (hJ : ∀ X, HasDerivAt (fun τ => Q.complexStructure (c τ) (hc.1 τ) (Q.projIrr p) X)
      (Q.complexStructureVariation c hc t (Q.projIrr p) X) t) :
    SatisfiesDeformationEquation (Q.dproj p) (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p))
      (Q.complexStructureVariation c hc t (Q.projIrr p)) (Q.cov k (s t) p) (Q.cov k s' p) := by
  intro w w' w'' hw' hw''
  let := Q.charted
  let D : ℝ → EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →ₗ[ℝ] ℂ := fun τ =>
    (show EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] ℂ from
      mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) (s τ) p).toLinearMap +
    (show EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] ℝ from Q.θ p).toLinearMap.smulRight
      ((k : ℕ) * Complex.I * s τ p)
  have hD : ∀ τ v, D τ v = Q.cov k (s τ) p v := by
    intro τ v
    change _ + ((Q.θ p v : ℝ) • ((k : ℕ) * Complex.I * s τ p) : ℂ) = _ + _
    refine congrArg₂ (· + ·) rfl ?_
    rw [Complex.real_smul]
    push_cast
    ring
  let P : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (moduliDim g n)) :=
    mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) Q.projIrr p
  obtain ⟨L, hL⟩ := P.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (Q.surjective_mfderiv_proj p))
  have hL' : ∀ X, Q.dproj p (L X) = X := fun X => LinearMap.congr_fun hL X
  have hadd : ∀ a b, Q.dproj p (a + b) = Q.dproj p a + Q.dproj p b := fun a b =>
    map_add (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) Q.projIrr p) a b
  set X := Q.dproj p w
  set δ : ℝ → EuclideanSpace ℝ (Fin (moduliDim g n)) := fun τ =>
    Q.complexStructure (c τ) (hc.1 τ) (Q.projIrr p) X -
      Q.complexStructure (c t) (hc.1 t) (Q.projIrr p) X with hδ
  set b := EuclideanSpace.basisFun (Fin (moduliDim g n)) ℝ
  have hexp : ∀ τ Y, D τ (L Y) = ∑ i, (Y i : ℂ) * D τ (L (b i)) := by
    intro τ Y
    conv_lhs => rw [← b.sum_repr Y]
    simp [b, map_sum, Complex.real_smul]
  have hδd : HasDerivAt δ (Q.complexStructureVariation c hc t (Q.projIrr p) X) t :=
    (hJ X).sub_const _
  have hprod : HasDerivAt (fun τ => D τ (L (δ τ)))
      (D t (L (Q.complexStructureVariation c hc t (Q.projIrr p) X))) t := by
    have hi : ∀ i, HasDerivAt (fun τ => ((δ τ i : ℝ) : ℂ) * D τ (L (b i)))
        ((Q.complexStructureVariation c hc t (Q.projIrr p) X i : ℂ) * D t (L (b i))) t := by
      intro i
      simp only [hD]
      have h0 : δ t i = 0 := by simp [δ]
      have h1 :=
        (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hδd).ofReal_comp).mul
        (hd (L (b i)))
      change HasDerivAt (fun τ => ((δ τ i : ℝ) : ℂ) * Q.cov k (s τ) p (L (b i)))
        ((Q.complexStructureVariation c hc t (Q.projIrr p) X i : ℂ) * _ + ((δ t i : ℝ) : ℂ) * _)
        t at h1
      rw [h0, Complex.ofReal_zero, zero_mul, add_zero] at h1
      exact h1
    rw [funext fun τ => hexp τ (δ τ), hexp t]
    exact HasDerivAt.fun_sum fun i _ => hi i
  have hhol : ∀ τ, D τ w' + D τ (L (δ τ)) = Complex.I * D τ w := by
    intro τ
    rw [← map_add, hD, hD]
    refine (hs τ).2.1 p w (w' + L (δ τ)) ?_
    rw [hadd, hL', hw']
    simp [δ, X]
  have e1 : Q.cov k s' p w' + D t (L (Q.complexStructureVariation c hc t (Q.projIrr p) X)) =
      Complex.I * Q.cov k s' p w :=
    ((hd w').add hprod).unique
      (((hd w).const_mul Complex.I).congr_of_eventuallyEq
        (Eventually.of_forall fun τ => ((congrArg₂ (· + ·) (Eq.refl _) (hD τ _)).trans (by
          simpa only [hD] using hhol τ))))
  rw [hD] at e1
  have e3 : Q.cov k (s t) p w'' =
      Q.cov k (s t) p (L (Q.complexStructureVariation c hc t (Q.projIrr p) X)) := by
    have h0 := (hs t).2.1 p 0 (w'' - L (Q.complexStructureVariation c hc t (Q.projIrr p) X)) ?_
    · rw [← hD, ← hD, ← sub_eq_zero, ← map_sub, hD]
      have z : Q.cov k (s t) p 0 = 0 := (hD t 0).symm.trans (map_zero _)
      exact h0.trans (show Complex.I * Q.cov k (s t) p 0 = 0 by rw [z, mul_zero])
    · change P _ = Q.complexStructure _ _ _ (P 0)
      rw [map_sub, show P w'' = _ from hw'', show P (L _) = _ from hL' _, sub_self, map_zero]
      exact (map_zero _).symm
  rw [e3]
  linear_combination e1

/-- The operators `u` give a connection on the Verlinde bundle: for a family of holomorphic
sections along a path, the derivative minus `u` of the section is holomorphic for the complex
structure of the time, so `∇̂ᵗ - u` and not `∇̂ᵗ + u` carries the bundle to itself. -/
theorem hitchinDerivative_mem_verlindeFibre {k : ℕ+} {u : Q.OperatorFamily}
    (hu : Q.IsConnectionForm k u) (c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ))
    (hc : IsSmoothMarkingCurve c) (t : ℝ) {s : ℝ → Q.CircleBundle → ℂ} {s' : Q.CircleBundle → ℂ}
    (hs : ∀ τ, s τ ∈ Q.verlindeFibre k (c τ) (hc.1 τ)) (hs' : s' ∈ Q.smoothSections k)
    (hext : HasContinuousExtension (fun p : Q.CircleBundle => p.1) s')
    (hd : ∀ p v, HasDerivAt (fun τ => Q.cov k (s τ) p v) (Q.cov k s' p v) t)
    (hJ : ∀ m X, HasDerivAt (fun τ => Q.complexStructure (c τ) (hc.1 τ) m X)
      (Q.complexStructureVariation c hc t m X) t) :
    s' - u (c t) (markingVelocity c t) (s t) ∈ Q.verlindeFibre k (c t) (hc.1 t) := by
  set us := u (c t) (markingVelocity c t) (s t) with hus
  have hum : us ∈ Q.smoothSections k := hu.mem_smoothSections c hc t _ (hs t).1
  refine ⟨sub_mem hs' hum, fun p w w' hw => ?_, ?_⟩
  · have hsub : ∀ v, Q.cov k (s' - us) p v = Q.cov k s' p v - Q.cov k us p v := by
      intro v
      have h1 := Q.cov_add k hs'.1 (Submodule.smul_mem _ (-1 : ℂ) hum).1 p v
      rw [Q.cov_smul k hum.1] at h1
      rw [show s' - us = s' + (-1 : ℂ) • us by simp [sub_eq_add_neg], h1]
      ring
    have e1 := satisfiesDeformationEquation_deriv Q c hc t hs p (hd p) (hJ (Q.projIrr p))
    have hsurj := Q.surjective_mfderiv_proj p
    obtain ⟨w'', hw''⟩ : ∃ w'', Q.dproj p w'' =
        Q.complexStructureVariation c hc t (Q.projIrr p) (Q.dproj p w) := hsurj _
    have e1 := e1 w w' w'' hw hw''
    have e2 := hu.dbar_eq c hc t _ (hs t) p w w' w'' hw hw''
    change Q.cov k (s' - us) p w' = Complex.I * Q.cov k (s' - us) p w
    rw [hsub, hsub]
    change Q.cov k (s t) p w'' + Q.cov k us p w' - Complex.I * Q.cov k us p w = 0 at e2
    linear_combination e1 - e2
  · obtain ⟨F, hF, hFs⟩ := hext
    obtain ⟨F', hF', hFs'⟩ := hu.continuous_extension c hc t _ (hs t)
    exact ⟨F - F', hF.sub hF', fun q => by simp [hFs, hFs', us]⟩

/-- The identity is a lift of the trivial mapping class. -/
def idLift : Q.BundleLift fun m m' => m' = (1 : SurfaceGroupExtension.centreAut g) • m where
  toHomeomorph := Homeomorph.refl _
  map_smul _ _ := rfl
  rel_proj p := (one_smul _ _).symm
  restrict := Equiv.refl _
  restrict_apply _ := rfl
  contMDiff_restrict := contMDiff_id
  contMDiff_restrict_symm := contMDiff_id
  map_θ p v := by
    rw [Equiv.coe_refl, mfderiv_id]
    rfl

/-- Every rotation is another lift of the trivial mapping class. -/
def rotationLift (t : ℝ) :
    Q.BundleLift fun m m' => m' = (1 : SurfaceGroupExtension.centreAut g) • m where
  toHomeomorph := Homeomorph.smul (Circle.exp t)
  map_smul c p := smul_comm (Circle.exp t) c p
  rel_proj p := ((one_smul _ _).trans ((Q.proj_eq_iff p _).2 ⟨Circle.exp t, rfl⟩)).symm
  restrict :=
    { toFun := rotate Q t
      invFun := rotate Q (-t)
      left_inv := fun p => Subtype.ext (by simp [rotate, smul_smul])
      right_inv := fun p => Subtype.ext (by simp [rotate, smul_smul]) }
  restrict_apply _ := rfl
  contMDiff_restrict := contMDiff_rotate Q t
  contMDiff_restrict_symm := contMDiff_rotate Q (-t)
  map_θ p v := Q.θ_invariant t p v

/-- Translation by the trivial mapping class with the identity lift changes nothing. -/
theorem translate_idLift
    (S : (SurfaceGroupExtension g →* SL(2, ℝ)) → {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}
    → ℂ) :
    Q.translate 1 (idLift Q) S = S := by
  funext h p
  rfl

/-- The trivial automorphism fixes every flat line. -/
theorem fixesFlatLines_one {k : ℕ+} {u : Q.OperatorFamily}
    (hu : Q.IsHitchinOperator k u) : Q.FixesFlatLines k u hu 1 :=
  ⟨idLift Q, fun S _ h _ => ⟨1, one_ne_zero, by rw [translate_idLift, one_smul]⟩⟩

/-- Changing the lift by a rotation changes a translated section by a constant. -/
theorem translate_rotationLift {k : ℕ+} {u : Q.OperatorFamily} {hu : Q.IsHitchinOperator k u}
        {S : (SurfaceGroupExtension g →* SL(2, ℝ)) →
        {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ}
    (hS : Q.IsCovariantConstant k u hu S) (t : ℝ) (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (hh : IsTeichmullerPoint h) :
    Q.translate 1 (rotationLift Q t) S h = Complex.exp (t * Complex.I) ^ (k : ℕ) • S h := by
  funext p
  have e := apply_rotate Q (hS.1 h hh).1.1 (-t) p
  have h1 : Complex.exp (((-t : ℝ) : ℂ) * Complex.I) ^ (k : ℕ) *
      Complex.exp ((t : ℂ) * Complex.I) ^ (k : ℕ) = 1 := by
    rw [← mul_pow, ← Complex.exp_add]
    simp
  show S h (rotate Q (-t) p) = _
  rw [Pi.smul_apply, smul_eq_mul, ← e]
  linear_combination (-(S h (rotate Q (-t) p))) * h1

/-- The scalar of a translate of a flat section cannot vanish: asking it to be non-zero in the
kernel excludes nothing. -/
theorem scalar_ne_zero_of_translate_eq {k : ℕ+} {u : Q.OperatorFamily}
    {φ : SurfaceGroupExtension.centreAut g} {Ψ : Q.BundleLift fun m m' => m' = φ • m}
    {hu : Q.IsHitchinOperator k u}
        {S : (SurfaceGroupExtension g →* SL(2, ℝ)) →
        {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ}
    (hS : Q.IsCovariantConstant k u hu S) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hφ : IsTeichmullerPoint (h.comp φ.1.toMonoidHom)) {a : ℂ}
    (e : Q.translate φ Ψ S h = a • S h) : a ≠ 0 := by
  intro h0
  refine (hS.1 _ hφ).2 (funext fun p => ?_)
  have e' := congrFun e (Ψ.restrict p)
  simpa [QuantumRep.SUn.QuantumModuli.translate, translateFamily, h0] using e'

/-- A covariantly constant section is nowhere the zero section. -/
theorem not_isCovariantConstant_zero {k : ℕ+} (u : Q.OperatorFamily) (hu : Q.IsHitchinOperator k u)
    (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h) :
    ¬ Q.IsCovariantConstant k u hu fun _ => 0 :=
  fun hS => (hS.1 h hh).2 rfl

/-- The composite of lifts of `α` and of `β` is a lift of `α * β`. -/
def compLift {α β : SurfaceGroupExtension.centreAut g}
    (Ψ : Q.BundleLift fun m m' => m' = α • m) (Ψ' : Q.BundleLift fun m m' => m' = β • m) :
    Q.BundleLift fun m m' => m' = (α * β) • m where
  toHomeomorph := Ψ'.toHomeomorph.trans Ψ.toHomeomorph
  map_smul c p := by
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, Ψ'.map_smul c p, Ψ.map_smul c]
  rel_proj p := by
    rw [Homeomorph.trans_apply, Ψ.rel_proj, Ψ'.rel_proj, mul_smul]
  restrict := Ψ'.restrict.trans Ψ.restrict
  restrict_apply p := by
    rw [Equiv.trans_apply, Ψ.restrict_apply, Ψ'.restrict_apply]
    rfl
  contMDiff_restrict := Ψ.contMDiff_restrict.comp Ψ'.contMDiff_restrict
  contMDiff_restrict_symm := Ψ'.contMDiff_restrict_symm.comp Ψ.contMDiff_restrict_symm
  map_θ p v := by
    have hd := mfderiv_comp (I' := 𝓡 (moduliDim g n + 1)) p
      (Ψ.contMDiff_restrict.mdifferentiableAt (by simp) (x := Ψ'.restrict p))
      (Ψ'.contMDiff_restrict.mdifferentiableAt (by simp) (x := p))
    rw [Equiv.coe_trans, hd]
    exact (Ψ.map_θ _ _).trans (Ψ'.map_θ p v)

/-- The translates form a left action: the translate by `α * β` with the composite lift is the
translate by `α` of the translate by `β`.  So it is the point `h ∘ α`, and not `h ∘ α⁻¹`, whose
section is moved to `h`. -/
theorem translate_compLift {α β : SurfaceGroupExtension.centreAut g}
    (Ψ : Q.BundleLift fun m m' => m' = α • m) (Ψ' : Q.BundleLift fun m m' => m' = β • m)
    (S : (SurfaceGroupExtension g →* SL(2, ℝ)) → {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}
        → ℂ) :
    Q.translate (α * β) (compLift Q Ψ Ψ') S = Q.translate α Ψ (Q.translate β Ψ' S) :=
  rfl

/-- The translates of sums and multiples are the sums and multiples of the translates. -/
theorem translate_linear {α : SurfaceGroupExtension.centreAut g}
    (Ψ : Q.BundleLift fun m m' => m' = α • m)
    (S S' : (SurfaceGroupExtension g →* SL(2, ℝ)) →
        {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) (a : ℂ) :
    Q.translate α Ψ (a • S + S') = a • Q.translate α Ψ S + Q.translate α Ψ S' :=
  rfl

/-- The translate of a family of sections of the `k`-th power consists of sections of the `k`-th
power. -/
theorem translate_mem_smoothSections {k : ℕ+} {α : SurfaceGroupExtension.centreAut g}
    (Ψ : Q.BundleLift fun m m' => m' = α • m)
    {S : (SurfaceGroupExtension g →* SL(2, ℝ)) → {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}
        → ℂ}
    {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hS : S (h.comp α.1.toMonoidHom) ∈ Q.smoothSections k) :
    Q.translate α Ψ S h ∈ Q.smoothSections k := by
  refine ⟨hS.1.comp Ψ.contMDiff_restrict_symm, fun c p q hpq => hS.2 c _ _ ?_⟩
  apply Ψ.toHomeomorph.injective
  rw [Ψ.map_smul, ← Ψ.restrict_apply, ← Ψ.restrict_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  exact hpq

/-- Two lifts that differ by the rotation by `c` give translates that differ by `cᵏ`. -/
theorem translate_eq_smul_of_lift_eq_smul {k : ℕ+} {α : SurfaceGroupExtension.centreAut g}
    (Ψ Ψ' : Q.BundleLift fun m m' => m' = α • m) (c : Circle)
    (hc : ∀ p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}, c • (Ψ.restrict p).1 =
        (Ψ'.restrict p).1)
    {S : (SurfaceGroupExtension g →* SL(2, ℝ)) → {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}
        → ℂ}
    {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hS : S (h.comp α.1.toMonoidHom) ∈ Q.smoothSections k) :
    Q.translate α Ψ' S h = (c : ℂ) ^ (k : ℕ) • Q.translate α Ψ S h := by
  funext p
  have h1 : c • (Ψ'.restrict.symm p).1 = (Ψ.restrict.symm p).1 := by
    apply Ψ.toHomeomorph.injective
    rw [Ψ.map_smul, ← Ψ.restrict_apply, ← Ψ.restrict_apply, hc, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
  exact (hS.2 c _ _ h1).symm.trans (mul_comm _ _)

/-- A mapping class carries two markings of one point of Teichmüller space to two markings of one
point, so translation is compatible with that identification. -/
theorem sameMarkedStructure_comp {h h' : SurfaceGroupExtension g →* SL(2, ℝ)}
    (e : SameMarkedStructure h h') (α : SurfaceGroupExtension.centreAut g) :
    SameMarkedStructure (h.comp α.1.toMonoidHom) (h'.comp α.1.toMonoidHom) :=
  let ⟨hh, hh', a, ha⟩ := e
  ⟨isTeichmullerPoint_comp hh α, isTeichmullerPoint_comp hh' α, a, fun x => ha (α.1 x)⟩

/-- The translate of a family that is proportional at the markings of each point is again
proportional at them. -/
theorem translate_proportional {α : SurfaceGroupExtension.centreAut g}
    (Ψ : Q.BundleLift fun m m' => m' = α • m)
    {S : (SurfaceGroupExtension g →* SL(2, ℝ)) → {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}
        → ℂ}
    (hS : ∀ h h', SameMarkedStructure h h' → ∃ a : ℂ, S h' = a • S h)
    {h h' : SurfaceGroupExtension g →* SL(2, ℝ)} (e : SameMarkedStructure h h') :
    ∃ a : ℂ, Q.translate α Ψ S h' = a • Q.translate α Ψ S h := by
  obtain ⟨a, ha⟩ := hS _ _ (sameMarkedStructure_comp e α)
  refine ⟨a, ?_⟩
  simp only [QuantumModuli.translate, translateFamily, ha]
  rfl

/-- An automorphism of the permutations of three letters: conjugation by a transposition. -/
def conjSwap (i : Fin 3) : MulAut (Equiv.Perm (Fin 3)) :=
  MulAut.conj (Equiv.swap 0 i)

/-- The family that sends a homomorphism to its value at the transposition of `0` and `1`. -/
def swapValue (h : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3)) (q : Fin 3) : Fin 3 :=
  h (Equiv.swap 0 1) q

/-- Two translations by non-commuting automorphisms and bijections compose in their order: the
automorphism is `h ↦ h ∘ φ`, and the bijection pushes forward. -/
theorem translateFamily_mul :
    ∀ q, translateFamily (conjSwap 1 * conjSwap 2)
        ((Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap 0 1)) swapValue (MonoidHom.id _) q =
      translateFamily (conjSwap 1) (Equiv.swap (0 : Fin 3) 1)
        (translateFamily (conjSwap 2) (Equiv.swap (0 : Fin 3) 2) swapValue)
        (MonoidHom.id _) q := by
  decide +kernel

/-- The transposition of `0` and `1`, moved by a cyclic shift alone, is evaluated at the
preimage. -/
theorem translateFamily_finRotate :
    translateFamily (1 : MulAut (Equiv.Perm (Fin 3))) (finRotate 3) swapValue
      (MonoidHom.id _) 0 = 2 := by
  decide +kernel


/-- The inverse of a lift of `α` is a lift of `α⁻¹`. -/
def invLift {α : SurfaceGroupExtension.centreAut g}
    (Ψ : Q.BundleLift fun m m' => m' = α • m) :
    Q.BundleLift fun m m' => m' = α⁻¹ • m where
  toHomeomorph := Ψ.toHomeomorph.symm
  map_smul c p := Ψ.toHomeomorph.injective (by
    rw [Ψ.map_smul c, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply])
  rel_proj p := by
    conv_rhs => rw [← Ψ.toHomeomorph.apply_symm_apply p, Ψ.rel_proj, inv_smul_smul]
  restrict := Ψ.restrict.symm
  restrict_apply p := Ψ.toHomeomorph.injective (by
    rw [← Ψ.restrict_apply, Equiv.apply_symm_apply, Homeomorph.apply_symm_apply])
  contMDiff_restrict := Ψ.contMDiff_restrict_symm
  contMDiff_restrict_symm := Ψ.contMDiff_restrict
  map_θ p v := by
    have hd := mfderiv_comp (I' := 𝓡 (moduliDim g n + 1)) p
      (Ψ.contMDiff_restrict.mdifferentiableAt (by simp) (x := Ψ.restrict.symm p))
      (Ψ.contMDiff_restrict_symm.mdifferentiableAt (by simp) (x := p))
    rw [show Ψ.restrict ∘ Ψ.restrict.symm = id from funext Ψ.restrict.apply_symm_apply,
      mfderiv_id] at hd
    have key := Ψ.map_θ (Ψ.restrict.symm p)
      (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)) Ψ.restrict.symm p v)
    have hv := DFunLike.congr_fun hd v
    have hp : ∀ q, q = p → ∀ w : EuclideanSpace ℝ (Fin (moduliDim g n + 1)),
        Q.θ q w = Q.θ p w := by
      rintro q rfl w
      rfl
    exact key.symm.trans
      ((hp _ (Ψ.restrict.apply_symm_apply p) _).trans (congrArg (Q.θ p) hv.symm))

/-- A lift carries horizontal curves to horizontal curves: it commutes with parallel
transport. -/
theorem lift_isHorizontalAt {α : SurfaceGroupExtension.centreAut g}
    (Ψ : Q.BundleLift fun m m' => m' = α • m)
        (q : ℝ → {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}) (t : ℝ)
    (hq : IsHorizontalAt (𝓡 (moduliDim g n + 1)) Q.θ q t) :
    IsHorizontalAt (𝓡 (moduliDim g n + 1)) Q.θ (Ψ.restrict ∘ q) t := by
  have hΨ := Ψ.contMDiff_restrict.mdifferentiableAt (by simp) (x := q t)
  refine ⟨hΨ.comp t hq.1, ?_⟩
  rw [mfderiv_comp t hΨ hq.1]
  exact (Ψ.map_θ (q t) _).trans hq.2

/-- The connection form of the trivial circle bundle over the line, on the plane: the second
coordinate is the angle. -/
def angleForm : Π z : ℂ, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℝ :=
  fun _ => Complex.imCLM

/-- A translation of the trivial bundle preserves its connection. -/
theorem preservesForm_translation (a : ℂ) :
    PreservesForm 𝓘(ℝ, ℂ) angleForm fun z => a + z := by
  intro z v
  rw [mfderiv_eq_fderiv, fderiv_const_add, fderiv_fun_id]
  rfl

/-- A gauge change by a non-constant phase covers the identity of the base and commutes with the
rotations of the fibres, and it does not preserve the connection. -/
theorem not_preservesForm_gauge :
    ¬ PreservesForm 𝓘(ℝ, ℂ) angleForm
      ⇑(ContinuousLinearMap.id ℝ ℂ + Complex.reCLM.smulRight Complex.I) := by
  intro h
  have h1 := h 0 (1 : ℂ)
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h1
  change ((1 : ℂ) + (1 : ℂ).re • Complex.I).im = (1 : ℂ).im at h1
  simp at h1

/-- Twice the angle is not the connection: scaling the fibres is no lift. -/
theorem not_preservesForm_double :
    ¬ PreservesForm 𝓘(ℝ, ℂ) angleForm
      ⇑((2 : ℝ) • ContinuousLinearMap.id ℝ ℂ) := by
  intro h
  have h1 := h 0 Complex.I
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h1
  change ((2 : ℝ) • Complex.I).im = Complex.I.im at h1
  simp at h1


/-- A product of projectively trivial mapping classes is projectively trivial. -/
theorem fixesFlatLines_mul {k : ℕ+} {u : Q.OperatorFamily} (hu : Q.IsHitchinOperator k u)
    {α β : SurfaceGroupExtension.centreAut g}
    (ha : Q.FixesFlatLines k u hu α)
    (hb : Q.FixesFlatLines k u hu β) :
    Q.FixesFlatLines k u hu (α * β) := by
  obtain ⟨Ψ, hΨ⟩ := ha
  obtain ⟨Ψ', hΨ'⟩ := hb
  refine ⟨compLift Q Ψ Ψ', fun S hS h hh => ?_⟩
  obtain ⟨a, ha0, ha⟩ := hΨ S hS h hh
  obtain ⟨b, hb0, hb⟩ := hΨ' S hS _ (isTeichmullerPoint_comp hh α)
  refine ⟨b * a, mul_ne_zero hb0 ha0, ?_⟩
  rw [translate_compLift, mul_smul, ← ha]
  exact congrArg (fun f : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ => f ∘
      Ψ.restrict.symm) hb

/-- The diagonal operators with entries `1` and `0` on two coordinates. -/
def diagOp : (Bool → ℂ) →ₗ[ℂ] (Bool → ℂ) where
  toFun f := fun b => cond b (f b) 0
  map_add' f f' := by funext b; cases b <;> simp
  map_smul' a f := by funext b; cases b <;> simp

/-- The lines of `(exp τ, 1)` over the time line. -/
def expFamily (τ : ℝ) : Bool → ℂ :=
  fun b => cond b (Complex.exp τ) 1

/-- The lines of `(exp 2τ, exp τ)` over the time line. -/
def scaledFamily (τ : ℝ) : Bool → ℂ :=
  fun b => cond b (Complex.exp (2 * τ)) (Complex.exp τ)

theorem hasDerivAt_exp_mul (a : ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ => Complex.exp (a * τ)) (Complex.exp (a * t) * a) t := by
  simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul a).cexp

/-- Over the time line with the connection form `diag(1, 0)`, the lines of `(exp τ, 1)` are
flat. -/
theorem isFlatLineField_exp :
    IsFlatLineField (fun _ : ℝ => True) (fun _ _ => ⊤) (fun x y => x = y) (fun c => c = id)
      (fun _ _ => diagOp) expFamily := by
  refine ⟨fun x _ => ⟨Submodule.mem_top, fun h => one_ne_zero (congrFun h false)⟩,
    fun x x' _ _ e => ⟨1, by rw [e, one_smul]⟩, fun c hc t => ⟨0, fun p => ?_⟩⟩
  subst hc
  cases p
  · simpa [expFamily, diagOp] using hasDerivAt_const t (1 : ℂ)
  · simpa [expFamily, diagOp] using hasDerivAt_exp_mul 1 t

/-- The lines of `(exp 2τ, exp τ)` are flat too: only the line matters, not the vector. -/
theorem isFlatLineField_scaled :
    IsFlatLineField (fun _ : ℝ => True) (fun _ _ => ⊤) (fun x y => x = y) (fun c => c = id)
      (fun _ _ => diagOp) scaledFamily := by
  refine ⟨fun x _ => ⟨Submodule.mem_top, fun h => Complex.exp_ne_zero _ (congrFun h false)⟩,
    fun x x' _ _ e => ⟨1, by rw [e, one_smul]⟩, fun c hc t => ⟨1, fun p => ?_⟩⟩
  subst hc
  cases p
  · simpa [scaledFamily, diagOp] using hasDerivAt_exp_mul 1 t
  · have h := hasDerivAt_exp_mul 2 t
    have e : Complex.exp (2 * t) * 2 =
        diagOp (scaledFamily t) true + 1 * scaledFamily t true := by
      simp [scaledFamily, diagOp]
      ring
    exact h.congr_deriv e

/-- A constant family is no flat line field for `diag(1, 0)` unless it is an eigenvector. -/
theorem not_isFlatLineField_const :
    ¬ IsFlatLineField (fun _ : ℝ => True) (fun _ _ => ⊤) (fun x y => x = y) (fun c => c = id)
      (fun _ _ => diagOp) (fun _ _ => 1) := by
  intro h
  obtain ⟨a, ha⟩ := h.2.2 id rfl 0
  have h0 := (ha false).unique (hasDerivAt_const (0 : ℝ) (1 : ℂ))
  have h1 := (ha true).unique (hasDerivAt_const (0 : ℝ) (1 : ℂ))
  simp [diagOp] at h0 h1
  subst h0
  simp at h1

/-- A family whose lines differ at two markings of one point is no flat line field. -/
theorem not_isFlatLineField_of_same :
    ¬ IsFlatLineField (fun _ : ℝ => True) (fun _ _ => ⊤) (fun _ _ => True) (fun c => c = id)
      (fun _ _ => diagOp) expFamily := by
  intro h
  obtain ⟨a, ha⟩ := h.2.1 0 1 trivial trivial trivial
  have h0 := congrFun ha false
  have h1 := congrFun ha true
  simp [expFamily] at h0 h1
  subst h0
  rw [← Complex.ofReal_one, ← Complex.ofReal_exp] at h1
  have h2 : Real.exp 1 = 1 := by exact_mod_cast h1
  exact absurd h2 (ne_of_gt (Real.one_lt_exp_iff.2 one_pos))

/-- The families of non-zero vectors in the plane. -/
def IsNonzeroFamily (S : Unit → Bool → ℂ) : Prop :=
  S () ≠ 0

/-- Exchanging the two coordinates does not fix every line of the plane. -/
theorem not_fixesLines_swap :
    ¬ FixesLines IsNonzeroFamily (fun _ => True) (fun S x b => S x (!b)) := by
  intro h
  obtain ⟨a, -, ha⟩ := h (fun _ b => cond b 1 0) (fun e => one_ne_zero (congrFun e true)) () trivial
  simpa using congrFun ha false

/-- Multiplication by two fixes every line. -/
theorem fixesLines_double :
    FixesLines IsNonzeroFamily (fun _ => True) (fun S x => (2 : ℂ) • S x) :=
  fun _ _ _ _ => ⟨2, two_ne_zero, rfl⟩


/-- At every large level an ample bundle has non-zero fibres of the Verlinde bundle, provided
that there is an irreducible representation. -/
theorem verlindeFibre_ne_bot_of_isAmple (hQ : Q.IsAmple)
    (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d})
    (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h) :
    ∃ k₀ : ℕ+, ∀ k, k₀ ≤ k → Q.verlindeFibre k h hh ≠ ⊥ := by
  obtain ⟨k₀, hk⟩ := exists_ne_zero_of_isAmple Q hQ p h hh
  refine ⟨k₀, fun k hk' e => ?_⟩
  obtain ⟨s, hs, hne⟩ := hk k hk'
  rw [e, Submodule.mem_bot] at hs
  exact hne (by rw [hs]; rfl)

/-- The Verlinde numbers in rank and genus two.  There the moduli space is a projective space of
dimension three, and sections with poles along the surface of reducible classes do not count. -/
theorem finrank_verlindeFibre (Q : QuantumModuli 2 2 0) (k : ℕ+)
    {h : SurfaceGroupExtension 2 →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) :
    Module.finrank ℂ (Q.verlindeFibre k h hh) = ((k : ℕ) + 3).choose 3 :=
  FurtherNotions.ThetaIdentification.finrank_verlindeFibre Q k hh

/-- Where every point of the moduli space is irreducible, as for coprime `n` and `d`, the fibre of
the Verlinde bundle is the space of the holomorphic sections over the whole moduli space. -/
theorem mem_verlindeFibre_iff_of_forall_irreducible
    (hirr : ∀ m, m ∈ irreducibleModuli g n d) (k : ℕ+) (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (hh : IsTeichmullerPoint h) (f : Q.CircleBundle → ℂ) :
    f ∈ Q.verlindeFibre k h hh ↔ f ∈ Q.smoothSections k ∧ ∀ p (v w : EuclideanSpace ℝ
      (Fin (moduliDim g n + 1))),
      Q.dproj p w = Q.complexStructure h hh (Q.projIrr p) (Q.dproj p v) →
        Q.cov k f p w = Complex.I * Q.cov k f p v :=
  ⟨fun hf => ⟨hf.1, hf.2.1⟩, fun hf => ⟨hf.1, hf.2, fun x => f ⟨x, hirr _⟩,
    hf.1.1.continuous.comp (continuous_id.subtype_mk _), fun _ => rfl⟩⟩

/-- The Verlinde fibre is taken in a positive polarisation: its sections turn by `√-1` from a
direction `v` to the directions `w` over the image of `v`, and the curvature form on the two is not
negative, and vanishes only where `v` lies over a curve of representations with velocity zero. -/
theorem verlindeFibre_polarisation_nonneg (k : ℕ+) (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (hh : IsTeichmullerPoint h) {s : Q.CircleBundle → ℂ} (hs : s ∈ Q.verlindeFibre k h hh)
    (p : Q.CircleBundle) (v w : EuclideanSpace ℝ (Fin (moduliDim g n + 1)))
    (hvw : Q.dproj p w = Q.complexStructure h hh (Q.projIrr p) (Q.dproj p v)) :
    Q.cov k s p w = Complex.I * Q.cov k s p v ∧
      0 ≤ Q.curvatureForm (Q.projIrr p) (Q.dproj p v) (Q.dproj p w) ∧
      (Q.curvatureForm (Q.projIrr p) (Q.dproj p v) (Q.dproj p w) = 0 →
        ∃ γ : ℝ → IrreducibleRep g n d, IsSmoothRepCurve γ ∧ (γ 0).toModuli = Q.projIrr p ∧
          (∀ x, velocity γ (FreeGroup.of x) = 0) ∧
          letI := Q.charted
          Q.dproj p v = mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0 (1 : ℝ)) := by
  refine ⟨hs.2.1 p v w hvw, ?_⟩
  rw [hvw]
  generalize Q.projIrr p = m, Q.dproj p v = X
  let := Q.charted
  obtain ⟨-, hex, hrot⟩ := (Q.complexStructureData h hh m).2
  obtain ⟨w, hw⟩ := hex X
  rw [show Q.complexStructure h hh m X = w from hrot X w hw]
  obtain ⟨γ, γ', f, hγ, hγ', h₀, rfl, hf, e, e', hX, hY⟩ := hw
  have key : Q.curvatureForm (γ 0).toModuli X w = 2 * π * (2 * ampleMultiple n d *
      atiyahBottPairing (hγ.velocityCocycle rfl) (hγ'.velocityCocycle h₀.symm)) := by
    rw [hX, hY]
    exact congrArg (2 * π * ·) (Q.symplecticForm_eq γ γ' hγ hγ' h₀)
  have ha : (0 : ℝ) < ampleMultiple n d := Nat.cast_pos.2
    (Nat.div_pos (Nat.le_of_dvd Q.rank_pos (Nat.gcd_dvd_left _ _))
      (Nat.gcd_pos_of_pos_left _ Q.rank_pos))
  by_cases hne : ∃ z : UpperHalfPlane, f z ≠ 0
  · have hpos : 0 < Q.curvatureForm (γ 0).toModuli X w := key ▸ mul_pos (by positivity)
      (mul_pos (by positivity) (LowDimensionalTopology.TwistedHodge.atiyahBottPairing_harmonicPeriod_pos
        Q.two_le_genus hh hf (c := hγ.velocityCocycle rfl)
        (c' := hγ'.velocityCocycle h₀.symm) e e' hne))
    exact ⟨hpos.le, fun h0 => absurd h0 hpos.ne'⟩
  push Not at hne
  have hv : ∀ x, velocity γ (FreeGroup.of x) = 0 := by
    intro x
    rw [e x, harmonicPeriod, segmentPeriod]
    refine Matrix.ext fun i j => ?_
    rw [Matrix.of_apply, Matrix.zero_apply,
      intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) ?_, intervalIntegral.integral_zero]
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    set z : UpperHalfPlane := h (PresentedGroup.of (some x)) • UpperHalfPlane.I
    have hz : 0 < z.im := z.im_pos
    have him : 0 < (Complex.I + t * ((z : ℂ) - Complex.I)).im := by
      simp only [Complex.add_im, Complex.mul_im, Complex.sub_im, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, UpperHalfPlane.coe_im]
      rcases ht.2.lt_or_eq with h2 | h2
      · nlinarith [mul_nonneg ht.1 hz.le]
      · subst h2; linarith
    have h0 : f (Complex.I + t * ((z : ℂ) - Complex.I)) = 0 := hne ⟨_, him⟩
    simp [harmonicForm, h0]
  have hc : velocity γ = 0 := funext fun v => by
    induction v using FreeGroup.induction_on with
    | C1 => simpa [IrreducibleRep.holonomy] using hγ.velocity_mul 1 1
    | of x => exact hv x
    | inv_of x _ =>
      have h1 : velocity γ 1 = 0 := by
        simpa [IrreducibleRep.holonomy] using hγ.velocity_mul 1 1
      have := hγ.velocity_mul (FreeGroup.of x)⁻¹ (FreeGroup.of x)
      simpa [h1, hv x] using this.symm
    | mul a b ha hb => simp [hγ.velocity_mul a b, ha, hb]
  have h0 : Q.curvatureForm (γ 0).toModuli X w = 0 := by
    rw [key]
    simp [atiyahBottPairing, IsSmoothRepCurve.velocityCocycle, hc]
  exact ⟨h0.ge, fun _ => ⟨γ, hγ, rfl, hv, hX⟩⟩

/-- The identity as connection form of the circle bundle over a point, in the angle. -/
def dAngle : Π t : ℝ, TangentSpace 𝓘(ℝ) t →L[ℝ] ℝ :=
  fun _ => ContinuousLinearMap.id ℝ ℝ

/-- A function that turns as a section of the third power does is covariantly constant along the
fibres. -/
theorem covDeriv_fibre :
    covDeriv 𝓘(ℝ) dAngle 3 (fun t : ℝ => Complex.exp (-3 * Complex.I * t)) 0 (1 : ℝ) = 0 := by
  have h := hasDerivAt_exp_mul (-3 * Complex.I) 0
  simp only [covDeriv, mfderiv_eq_fderiv, h.hasFDerivAt.fderiv]
  change (1 : ℝ) • (Complex.exp (-3 * Complex.I * (0 : ℝ)) * (-3 * Complex.I)) +
    (((3 : ℕ) * (1 : ℝ) : ℝ) : ℂ) * Complex.I * Complex.exp (-3 * Complex.I * (0 : ℝ)) = 0
  simp

/-- The coordinate of the line bundle with the trivial connection over the complex line is
holomorphic. -/
theorem isComplexLinearOver_coordinate :
    IsComplexLinearOver id (fun z : ℂ => Complex.I * z) (fun v : ℂ => v) :=
  fun _ _ h => h

/-- Complex conjugation is not holomorphic. -/
theorem not_isComplexLinearOver_conj :
    ¬ IsComplexLinearOver id (fun z : ℂ => Complex.I * z) (starRingEnd ℂ) := by
  intro h
  have h1 := congrArg Complex.im (h 1 Complex.I (mul_one _).symm)
  norm_num at h1

/-- A function with a pole at a missing point has no continuous extension. -/
theorem not_hasContinuousExtension_inv :
    ¬ HasContinuousExtension (fun x : {x : ℝ // x ≠ 0} => (x : ℝ))
      (fun x => ((x : ℝ)⁻¹ : ℂ)) := by
  rintro ⟨F, hF, he⟩
  have h : Continuous fun x : ℝ => (x : ℂ) * F x := Complex.continuous_ofReal.mul hF
  have h1 : Set.EqOn (fun x : ℝ => (x : ℂ) * F x) (fun _ => 1) {0}ᶜ := fun x hx => by
    have := he ⟨x, hx⟩
    simp only at this ⊢
    rw [this, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hx)]
  have h2 := congrFun (h.ext_on (dense_compl_singleton (0 : ℝ)) continuous_const h1) 0
  simp at h2

/-- The coordinate alone has a zero. -/
theorem not_noCommonZero_coordinate : ¬ NoCommonZero {fun x : ℝ => (x : ℂ)} := by
  intro h
  obtain ⟨F, rfl, hF⟩ := h 0
  simp at hF

/-- The coordinate and a constant have no common zero. -/
theorem noCommonZero_coordinate_one :
    NoCommonZero {fun x : ℝ => (x : ℂ), fun _ => 1} :=
  fun _ => ⟨fun _ => 1, Or.inr rfl, one_ne_zero⟩

/-- A continuous solution of an equation with an invertible derivative is differentiable. -/
theorem hasFDerivAt_of_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : E → F} {f : F → G} {h : E → G} {x : E} (f' : F ≃L[ℝ] G) {h' : E →L[ℝ] G}
    (hk : ContinuousAt k x) (hf : HasFDerivAt f (f' : F →L[ℝ] G) (k x)) (hh : HasFDerivAt h h' x)
    (he : ∀ᶠ y in 𝓝 x, f (k y) = h y) :
    HasFDerivAt k ((f'.symm : G →L[ℝ] F).comp h') x := by
  have hx : f (k x) = h x := he.self_of_nhds
  have h1 : (fun y => f (k y) - f (k x) - f' (k y - k x)) =o[𝓝 x] fun y => k y - k x :=
    hf.isLittleO.comp_tendsto hk
  have hdiff : (fun y => f (k y) - f (k x)) =ᶠ[𝓝 x] fun y => h y - h x :=
    he.mono fun y hy => by simp only [hy, hx]
  have hO : (fun y => k y - k x) =O[𝓝 x] fun y => f' (k y - k x) :=
    ContinuousLinearEquiv.isBigO_comp_rev f' _ _
  have h2 : (fun y => f' (k y - k x)) =O[𝓝 x] fun y => y - x := by
    refine ((h1.trans_isBigO hO).right_isBigO_add.trans ?_)
    refine (IsBigO.congr' hh.isBigO_sub (hdiff.mono fun y hy => ?_) .rfl)
    simp only [sub_add_cancel, hy]
  refine HasFDerivAt.of_isLittleO ?_
  have h3 : (fun y => f' (k y - k x) - h' (y - x)) =o[𝓝 x] fun y => y - x := by
    have h4 := (h1.trans_isBigO (hO.trans h2)).symm.symm
    refine (hh.isLittleO.sub h4).congr' (hdiff.mono fun y hy => ?_) .rfl
    simp only at hy
    simp only [hy]
    abel
  refine ((ContinuousLinearEquiv.isBigO_comp_rev f' _ _).trans_isLittleO ?_)
  refine h3.congr_left fun y => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, map_sub,
    ContinuousLinearEquiv.apply_symm_apply]

/-- The element of the circle that carries one point of a fibre to another is continuous in the
two points. -/
theorem continuous_phase {Φ : Q.CircleBundle → Q.CircleBundle} (hΦ : Continuous Φ)
    {c : Q.CircleBundle → Circle}
    (hc : ∀ q, (Φ q).1 = c q • q.1) : Continuous c := by
  have hi : Function.Injective fun z : Circle × Q.Total => (z.1 • z.2, z.2) := by
    rintro ⟨a, x⟩ ⟨b, y⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    have := Q.free (b⁻¹ * a) x (by rw [mul_smul, h1, inv_smul_smul])
    simp [inv_mul_eq_one.1 this]
  have he : IsInducing fun z : Circle × Q.Total => (z.1 • z.2, z.2) :=
    (Continuous.isClosedEmbedding (by fun_prop) hi).isInducing
  have hcomp : Continuous fun q : Q.CircleBundle => (c q, q.1) := by
    rw [he.continuous_iff]
    have : ((fun z : Circle × Q.Total => (z.1 • z.2, z.2)) ∘ fun q : Q.CircleBundle => (c q, q.1)) =
        fun q => ((Φ q).1, q.1) := funext fun q => by simp [hc q]
    rw [this]
    exact (continuous_subtype_val.comp hΦ).prodMk continuous_subtype_val
  exact continuous_fst.comp hcomp

/-- A real phase that is continuous at a point is differentiable there, as the rotations move
every point with non-zero velocity. -/
theorem mdifferentiableAt_phase {Φ : Q.CircleBundle → Q.CircleBundle}
    (hΦ : ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)) ∞ Φ) {r : Q.CircleBundle → ℝ}
    (hr : ∀ q, rotate Q (r q) q = Φ q) {p : Q.CircleBundle} (hcont : ContinuousAt r p) :
    MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ) r p := by
  set E := EuclideanSpace ℝ (Fin (moduliDim g n + 1))
  set χ := extChartAt (𝓡 (moduliDim g n + 1)) p with hχ
  set ψ := extChartAt (𝓡 (moduliDim g n + 1)) (rotate Q (r p) p) with hψ
  set x₀ := χ p with hx₀
  have hp : χ.symm x₀ = p := χ.left_inv (mem_extChartAt_source p)
  have hS : MDifferentiableAt 𝓘(ℝ, E) (𝓡 (moduliDim g n + 1)) χ.symm x₀ :=
    (mdifferentiableWithinAt_extChartAt_symm (mem_extChartAt_target p)).mdifferentiableAt
      (by rw [ModelWithCorners.range_eq_univ]; exact univ_mem)
  let G : ℝ × E → E := fun z => ψ (rotate Q z.1 (χ.symm z.2))
  have hψd : MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, E) ψ (rotate Q (r p) p) :=
    mdifferentiableAt_extChartAt (mem_chart_source _ _)
  have hG : DifferentiableAt ℝ G (r p, x₀) := by
    rw [← mdifferentiableAt_iff_differentiableAt]
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × E) (𝓡 (moduliDim g n + 1))
        (fun z : ℝ × E => rotate Q z.1 (χ.symm z.2)) (r p, x₀) :=
      ((contMDiff_rotationMap Q).mdifferentiableAt (by simp)).comp (r p, x₀)
        (differentiableAt_fst.mdifferentiableAt.prodMk
          (hS.comp (r p, x₀) differentiableAt_snd.mdifferentiableAt))
    refine MDifferentiableAt.comp (r p, x₀) ?_ h1
    rw [hp]
    exact hψd
  set w : E := fderiv ℝ G (r p, x₀) (1, 0) with hw
  have hcurve : HasDerivAt (fun t => ψ (rotate Q t p)) w (r p) := by
    have h1 := hG.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, x₀)) (r p)
      (HasDerivAt.prodMk (hasDerivAt_id (r p)) (hasDerivAt_const (r p) x₀))
    simpa [G, Function.comp_def, hp] using h1
  have hmd := (contMDiff_rotationCurve Q p).mdifferentiableAt (by simp) (x := r p)
  have hw1 : Q.θ (rotate Q (r p) p) w = 1 := by
    have h1 : mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n + 1)) (fun t => rotate Q t p) (r p) (1 : ℝ) = w := by
      rw [hmd.mfderiv]
      have h2 : writtenInExtChartAt 𝓘(ℝ) (𝓡 (moduliDim g n + 1)) (r p) (fun t => rotate Q t p) =
          fun t => ψ (rotate Q t p) := by
        funext t
        simp [writtenInExtChartAt, hψ, chartAt_self_eq]
      rw [h2]
      have h3 := hcurve.hasFDerivAt.fderiv
      simp only [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ,
        extChartAt_self_apply]
      erw [h3]
      exact one_smul ℝ w
    exact h1 ▸ θ_rotationCurve Q (r p) p
  have hw0 : w ≠ 0 := fun h0 => zero_ne_one
    ((((Q.θ (rotate Q (r p) p)).map_zero).symm.trans (congrArg _ h0.symm)).trans hw1)
  obtain ⟨L, hL⟩ := SeparatingDual.exists_eq_one (R := ℝ) hw0
  set A : ℝ × E →L[ℝ] ℝ := L.comp (fderiv ℝ G (r p, x₀)) with hA
  set M : E →L[ℝ] ℝ := A.comp (ContinuousLinearMap.inr ℝ ℝ E) with hM
  have hAz : ∀ z : ℝ × E, A z = z.1 + M z.2 := by
    intro z
    have : z = z.1 • ((1 : ℝ), (0 : E)) + ((0 : ℝ), z.2) := by ext <;> simp
    conv_lhs => rw [this, map_add, map_smul]
    simp [hA, hM, ← hw, hL]
  let f' : (ℝ × E) ≃L[ℝ] (ℝ × E) := ContinuousLinearEquiv.equivOfInverse
    (A.prod (ContinuousLinearMap.snd ℝ ℝ E))
    ((ContinuousLinearMap.fst ℝ ℝ E - M.comp (ContinuousLinearMap.snd ℝ ℝ E)).prod
      (ContinuousLinearMap.snd ℝ ℝ E))
    (fun z => by ext <;> simp [hAz]) (fun z => by ext <;> simp [hAz])
  have hk : ContinuousAt (fun x => (r (χ.symm x), x)) x₀ :=
    ((hp.symm ▸ hcont).comp hS.continuousAt).prodMk continuousAt_id
  have hf : HasFDerivAt (fun z : ℝ × E => (L (G z), z.2)) (f' : ℝ × E →L[ℝ] ℝ × E)
      (r (χ.symm x₀), x₀) := by
    rw [hp]
    exact (L.hasFDerivAt.comp (r p, x₀) hG.hasFDerivAt).prodMk hasFDerivAt_snd
  have hΦd : DifferentiableAt ℝ (fun x => ψ (Φ (χ.symm x))) x₀ := by
    rw [← mdifferentiableAt_iff_differentiableAt]
    refine MDifferentiableAt.comp x₀ ?_ ((hΦ.mdifferentiableAt (by simp)).comp x₀ hS)
    rw [hp, ← hr p]
    exact hψd
  have hkd := hasFDerivAt_of_comp f' hk hf
    ((L.hasFDerivAt.comp x₀ hΦd.hasFDerivAt).prodMk (hasFDerivAt_id x₀))
    (Eventually.of_forall fun x => by simp [G, hr])
  have hrd : DifferentiableAt ℝ (fun x => r (χ.symm x)) x₀ :=
    hkd.fst.differentiableAt
  rw [mdifferentiableAt_iff]
  refine ⟨hcont, ?_⟩
  simpa [writtenInExtChartAt, Function.comp_def, hx₀, hχ, chartAt_self_eq] using
    hrd.differentiableWithinAt

/-- The phase between a map of the bundle that preserves the connection and the identity is
locally constant. -/
theorem isLocallyConstant_phase {Φ : Q.CircleBundle → Q.CircleBundle}
    (hΦ : ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)) ∞ Φ)
    (hθ : PreservesForm (𝓡 (moduliDim g n + 1)) Q.θ Φ) {c : Q.CircleBundle → Circle}
    (hc : ∀ q, (Φ q).1 = c q • q.1) : IsLocallyConstant c := by
  set E := EuclideanSpace ℝ (Fin (moduliDim g n + 1))
  rw [IsLocallyConstant.iff_eventually_eq]
  intro p
  have hcc := continuous_phase Q hΦ.continuous hc
  set a := c p with ha
  let r : Q.CircleBundle → ℝ := fun q =>
    Complex.arg ((c q * a⁻¹ : Circle) : ℂ) + Complex.arg (a : ℂ)
  have hexp : ∀ q, Circle.exp (r q) = c q := fun q => by
    simp only [r]
    rw [Circle.exp_add, Circle.exp_arg, Circle.exp_arg, inv_mul_cancel_right]
  have hr : ∀ q, rotate Q (r q) q = Φ q := fun q => Subtype.ext (by
    simp only [rotate, hexp, hc q])
  set U : Set Q.CircleBundle := {q | ((c q * a⁻¹ : Circle) : ℂ) ∈ Complex.slitPlane}
  have hU : IsOpen U := Complex.isOpen_slitPlane.preimage
    (continuous_subtype_val.comp (hcc.mul continuous_const))
  have hpU : p ∈ U := by simp [U, ha]
  have hrc : ∀ q ∈ U, ContinuousAt r q := fun q hq =>
    (((Complex.continuousAt_arg hq).comp
      (f := fun q' : Q.CircleBundle => ((c q' * a⁻¹ : Circle) : ℂ))
      (continuous_subtype_val.comp (hcc.mul continuous_const)).continuousAt).add continuousAt_const)
  have hd : ∀ q ∈ U, HasMFDerivAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ) r q 0 := fun q hq => by
    have h1 := mdifferentiableAt_phase Q hΦ hr (hrc q hq)
    have h2 : mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ) r q = 0 := by
      refine ContinuousLinearMap.ext fun v => ?_
      have h3 := θ_gauge Q h1 v
      have h4 : (fun q => rotate Q (r q) q) = Φ := funext hr
      rw [h4, hr q] at h3
      exact (add_eq_right.1 ((hθ q v).symm.trans h3).symm)
    exact h2 ▸ h1.hasMFDerivAt
  set χ := extChartAt (𝓡 (moduliDim g n + 1)) p with hχ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    ((continuousOn_extChartAt_symm p).isOpen_inter_preimage (isOpen_extChartAt_target p) hU)
    (χ p) ⟨mem_extChartAt_target p, by
      rw [Set.mem_preimage, χ.left_inv (mem_extChartAt_source p)]
      exact hpU⟩
  have hconst : ∀ x ∈ Metric.ball (χ p) ε, r (χ.symm x) = r (χ.symm (χ p)) := by
    have hder : ∀ x ∈ Metric.ball (χ p) ε,
        HasFDerivAt (fun x => r (χ.symm x)) (0 : E →L[ℝ] ℝ) x := fun x hx => by
      have hS : MDifferentiableAt 𝓘(ℝ, E) (𝓡 (moduliDim g n + 1)) χ.symm x :=
        (mdifferentiableWithinAt_extChartAt_symm (hball hx).1).mdifferentiableAt
          (by rw [ModelWithCorners.range_eq_univ]; exact univ_mem)
      have := ((hd _ (hball hx).2).comp x hS.hasMFDerivAt)
      rw [hasMFDerivAt_iff_hasFDerivAt] at this
      exact this.congr_fderiv (ContinuousLinearMap.zero_comp _)
    exact fun x hx => (convex_ball (χ p) ε).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun y hy => (hder y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [fderivWithin_of_isOpen Metric.isOpen_ball hy, (hder y hy).fderiv])
      hx (Metric.mem_ball_self hε)
  filter_upwards [(continuousAt_extChartAt (I := 𝓡 (moduliDim g n + 1)) p).preimage_mem_nhds
      (Metric.ball_mem_nhds _ hε),
    (isOpen_extChartAt_source (I := 𝓡 (moduliDim g n + 1)) p).mem_nhds
      (mem_extChartAt_source p)] with q hq hqs
  have h1 := hconst _ hq
  rw [χ.left_inv hqs, χ.left_inv (mem_extChartAt_source p)] at h1
  rw [← hexp q, h1, hexp p]

/-- A gauge change by a real phase with non-zero differential does not preserve the connection, so
it is no lift of the trivial mapping class. -/
theorem not_preservesForm_rotate {r : Q.CircleBundle → ℝ} {p : Q.CircleBundle}
    (hr : MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ) r p)
    (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1)))
    (hv : (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ) r p v) : ℝ) ≠ 0) :
    ¬ PreservesForm (𝓡 (moduliDim g n + 1)) Q.θ fun q => rotate Q (r q) q :=
  fun h => hv (add_eq_right.1 ((θ_gauge Q hr v).symm.trans (h p v)))

/-- No lift restricts to a gauge change by a phase that is not constant to first order. -/
theorem bundleLift_ne_rotate {α : SurfaceGroupExtension.centreAut g}
    (Ψ : Q.BundleLift fun m m' => m' = α • m) {r : Q.CircleBundle → ℝ} {p : Q.CircleBundle}
    (hr : MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ) r p)
    (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1)))
    (hv : (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ) r p v) : ℝ) ≠ 0) :
    ⇑Ψ.restrict ≠ fun q => rotate Q (r q) q :=
  fun e => not_preservesForm_rotate Q hr v hv (e ▸ Ψ.map_θ)

/-- The identity is a lift only of the automorphisms that fix every class that has a point of
the bundle over it. -/
theorem smul_eq_of_lift_eq_id {α : SurfaceGroupExtension.centreAut g}
    (Ψ : Q.BundleLift fun m m' => m' = α • m) (hΨ : ∀ p, Ψ.toHomeomorph p = p) (p : Q.Total) :
    α • Q.proj p = Q.proj p := by
  have h := Ψ.rel_proj p
  rwa [hΨ, eq_comm] at h

/-- Two lifts of one mapping class differ by an element of the circle that is locally constant
on the bundle over the irreducible locus. -/
theorem exists_isLocallyConstant_phase {α : SurfaceGroupExtension.centreAut g}
    (Ψ Ψ' : Q.BundleLift fun m m' => m' = α • m) :
    ∃ c : Q.CircleBundle → Circle, IsLocallyConstant c ∧
      ∀ p, (Ψ'.restrict p).1 = c p • (Ψ.restrict p).1 := by
  set L := compLift Q Ψ' (invLift Q Ψ)
  have h : ∀ q : Q.CircleBundle, ∃ c : Circle, c • q.1 = (L.restrict q).1 := fun q => by
    rw [← Q.proj_eq_iff, L.restrict_apply, L.rel_proj, mul_inv_cancel, one_smul]
  choose c hc using h
  refine ⟨c ∘ Ψ.restrict, (isLocallyConstant_phase Q L.contMDiff_restrict L.map_θ
    fun q => (hc q).symm).comp_continuous Ψ.contMDiff_restrict.continuous, fun p => ?_⟩
  rw [Function.comp_apply, hc]
  show _ = (Ψ'.restrict (Ψ.restrict.symm (Ψ.restrict p))).1
  rw [Equiv.symm_apply_apply]

/-- Where the bundle over the irreducible locus is connected, two lifts of one mapping class
differ by a single element of the circle. -/
theorem exists_lift_eq_smul [PreconnectedSpace Q.CircleBundle]
    {α : SurfaceGroupExtension.centreAut g}
    (Ψ Ψ' : Q.BundleLift fun m m' => m' = α • m) :
    ∃ c : Circle, ∀ p : Q.CircleBundle, c • (Ψ.restrict p).1 = (Ψ'.restrict p).1 := by
  obtain ⟨c, hc, he⟩ := exists_isLocallyConstant_phase Q Ψ Ψ'
  rcases isEmpty_or_nonempty Q.CircleBundle with h | ⟨⟨p₀⟩⟩
  · exact ⟨1, fun p => isEmptyElim p⟩
  · exact ⟨c p₀, fun p => by rw [he p, hc.apply_eq_of_preconnectedSpace p p₀]⟩

/-- If moreover the irreducible points are dense, the two lifts differ by that element on the
whole bundle. -/
theorem exists_toHomeomorph_eq_smul [PreconnectedSpace Q.CircleBundle]
    (hdense : DenseRange (Subtype.val : Q.CircleBundle → Q.Total))
    {α : SurfaceGroupExtension.centreAut g}
    (Ψ Ψ' : Q.BundleLift fun m m' => m' = α • m) :
    ∃ c : Circle, ∀ p, Ψ'.toHomeomorph p = c • Ψ.toHomeomorph p := by
  obtain ⟨c, hc⟩ := exists_lift_eq_smul Q Ψ Ψ'
  refine ⟨c, fun p => congrFun (hdense.equalizer Ψ'.toHomeomorph.continuous
    (Ψ.toHomeomorph.continuous.const_smul c) (funext fun q => ?_)) p⟩
  simp only [Function.comp_apply, Pi.smul_apply, ← Ψ.restrict_apply, ← Ψ'.restrict_apply]
  exact (hc q).symm

variable {k : ℕ+} {u : Q.OperatorFamily}
  {hu : Q.IsHitchinOperator k u}

/-- The choice of the lift is harmless: a projectively trivial mapping class fixes the flat
lines with every one of its lifts. -/
theorem fixesLines_of_fixesFlatLines [PreconnectedSpace Q.CircleBundle]
    {α : SurfaceGroupExtension.centreAut g}
    (ha : Q.FixesFlatLines k u hu α)
    (Ψ : Q.BundleLift fun m m' => m' = α • m) :
    FixesLines (Q.IsCovariantConstant k u hu) IsTeichmullerPoint (Q.translate α Ψ) := by
  obtain ⟨Ψ₀, hΨ₀⟩ := ha
  obtain ⟨c, hc⟩ := exists_lift_eq_smul Q Ψ₀ Ψ
  intro S hS h hh
  obtain ⟨a, ha0, ha⟩ := hΨ₀ S hS h hh
  refine ⟨(c : ℂ) ^ (k : ℕ) * a, mul_ne_zero (pow_ne_zero _ (Circle.coe_ne_zero c)) ha0, ?_⟩
  rw [translate_eq_smul_of_lift_eq_smul Q Ψ₀ Ψ c hc (hS.1 _ (isTeichmullerPoint_comp hh α)).1.1, ha,
    smul_smul]

/-- The kernel does not depend on the operators beyond their scalars on the fibres. -/
theorem fixesFlatLines_congr {u' : Q.OperatorFamily}
    {hu' : Q.IsHitchinOperator k u'}
    (hd : ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t : ℝ, ∃ a : ℂ,
      ∀ s ∈ Q.verlindeFibre k (c t) (hc.1 t),
        u' (c t) (markingVelocity c t) s = u (c t) (markingVelocity c t) s + a • s)
    (α : SurfaceGroupExtension.centreAut g) :
    Q.FixesFlatLines k u' hu' α ↔
      Q.FixesFlatLines k u hu α :=
  exists_congr fun _ => ⟨fun h S hS => h S ((isCovariantConstant_congr Q hu hu' hd S).2 hS),
    fun h S hS => h S ((isCovariantConstant_congr Q hu hu' hd S).1 hS)⟩

/-- The inverse of a projectively trivial mapping class is projectively trivial. -/
theorem fixesFlatLines_inv {α : SurfaceGroupExtension.centreAut g}
    (ha : Q.FixesFlatLines k u hu α) :
    Q.FixesFlatLines k u hu α⁻¹ := by
  obtain ⟨Ψ, hΨ⟩ := ha
  refine ⟨invLift Q Ψ, fun S hS h hh => ?_⟩
  obtain ⟨a, ha0, ha⟩ := hΨ S hS _ (isTeichmullerPoint_comp hh α⁻¹)
  refine ⟨a⁻¹, inv_ne_zero ha0, funext fun p => ?_⟩
  have e : (h.comp (α⁻¹).1.toMonoidHom).comp α.1.toMonoidHom = h :=
    MonoidHom.ext fun x => congrArg h (α.1.symm_apply_apply x)
  have hp := congrFun ha (Ψ.restrict p)
  simp only [QuantumModuli.translate, translateFamily, e, Function.comp_apply,
    Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul] at hp
  show S (h.comp (α⁻¹).1.toMonoidHom) (Ψ.restrict p) = a⁻¹ * S h p
  rw [hp, ← mul_assoc, inv_mul_cancel₀ ha0, one_mul]

/-- The kernel is normal, where mapping classes carry flat sections to flat sections. -/
theorem fixesFlatLines_conj {α β : SurfaceGroupExtension.centreAut g}
    (Ψ' : Q.BundleLift fun m m' => m' = β • m)
    (hpres : ∀ S, Q.IsCovariantConstant k u hu S →
      Q.IsCovariantConstant k u hu (Q.translate β⁻¹ (invLift Q Ψ') S))
    (ha : Q.FixesFlatLines k u hu α) :
    Q.FixesFlatLines k u hu (β * α * β⁻¹) := by
  obtain ⟨Ψ, hΨ⟩ := ha
  refine ⟨compLift Q (compLift Q Ψ' Ψ) (invLift Q Ψ'), fun S hS h hh => ?_⟩
  obtain ⟨a, ha0, ha⟩ := hΨ _ (hpres S hS) _ (isTeichmullerPoint_comp hh β)
  refine ⟨a, ha0, ?_⟩
  rw [translate_compLift, translate_compLift]
  funext p
  have hp := congrFun ha (Ψ'.restrict.symm p)
  refine hp.trans ?_
  simp only [Pi.smul_apply]
  congr 1
  show S ((h.comp β.1.toMonoidHom).comp (β⁻¹).1.toMonoidHom)
    (Ψ'.restrict (Ψ'.restrict.symm p)) = S h p
  rw [Equiv.apply_symm_apply]
  exact congrArg (fun h' => S h' p) (MonoidHom.ext fun x => congrArg h (β.1.apply_symm_apply x))

/-- For the constant families a transformation by a linear map fixes every line exactly when the
map is a non-zero scalar. -/
theorem fixesLines_const_iff {V : Type*} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (T : V →ₗ[ℂ] V) :
    FixesLines (fun S : Unit → V => S () ≠ 0) (fun _ => True) (fun S x => T (S x)) ↔
      ∃ a : ℂ, a ≠ 0 ∧ ∀ v, T v = a • v := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    obtain ⟨a, ha0, ha⟩ := h (fun _ => v) hv () trivial
    refine ⟨a, ha0, fun w => ?_⟩
    by_cases hw : ∃ b : ℂ, w = b • v
    · obtain ⟨b, rfl⟩ := hw
      rw [map_smul, show T v = a • v from ha, smul_comm]
    · have hw0 : w ≠ 0 := fun e => hw ⟨0, by rw [e, zero_smul]⟩
      obtain ⟨b, -, hb⟩ := h (fun _ => w) hw0 () trivial
      have hvw : v + w ≠ 0 := fun e => hw ⟨-1, by rw [neg_one_smul, eq_neg_of_add_eq_zero_right e]⟩
      obtain ⟨e, -, he⟩ := h (fun _ => v + w) hvw () trivial
      have he' : T (v + w) = e • (v + w) := he
      rw [map_add, show T v = a • v from ha, show T w = b • w from hb, smul_add] at he'
      have h2 : (a - e) • v = (e - b) • w := by
        rw [sub_smul, sub_smul, sub_eq_sub_iff_add_eq_add, he', add_comm]
      rcases eq_or_ne e b with rfl | heb
      · rw [sub_self, zero_smul, smul_eq_zero, sub_eq_zero] at h2
        rw [show T w = e • w from hb, h2.resolve_right hv]
      · exact absurd ⟨(e - b)⁻¹ * (a - e), by
          rw [mul_smul, h2, inv_smul_smul₀ (sub_ne_zero.2 heb)]⟩ hw
  · rintro ⟨a, ha0, ha⟩ S - x -
    exact ⟨a, ha0, ha _⟩

/-- The covariant derivative obeys the rule of Leibniz, the levels adding up. -/
theorem covDeriv_mul {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    (θ : Π x : X, TangentSpace I x →L[ℝ] ℝ) (i j : ℕ) {f f' : X → ℂ} {x : X}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x) (hf' : MDifferentiableAt I 𝓘(ℝ, ℂ) f' x) (v : E) :
    covDeriv I θ (i + j) (f * f') x v =
      covDeriv I θ i f x v * f' x + f x * covDeriv I θ j f' x v := by
  have h := (hf.hasMFDerivAt.mul hf'.hasMFDerivAt).mfderiv
  simp only [covDeriv, h]
  change f x * (id (mfderiv I 𝓘(ℝ, ℂ) f' x v) : ℂ) + f' x * (id (mfderiv I 𝓘(ℝ, ℂ) f x v) : ℂ) +
    (((i + j : ℕ) : ℝ) * θ x v : ℝ) * Complex.I * (f x * f' x) = _
  push_cast
  ring

/-- The product of holomorphic sections of the `k`-th and the `l`-th power is a holomorphic
section of the power `k + l`. -/
theorem mul_mem_verlindeFibre {k l : ℕ+} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    {hh : IsTeichmullerPoint h} {s s' : Q.CircleBundle → ℂ} (hs : s ∈ Q.verlindeFibre k h hh)
    (hs' : s' ∈ Q.verlindeFibre l h hh) : s * s' ∈ Q.verlindeFibre (k + l) h hh := by
  refine ⟨⟨contDiff_mul.contMDiff.comp (hs.1.1.prodMk_space hs'.1.1), fun c p q hpq => ?_⟩,
    fun p v w hvw => ?_, ?_⟩
  · rw [PNat.add_coe, pow_add, Pi.mul_apply, Pi.mul_apply, ← hs.1.2 c p q hpq,
      ← hs'.1.2 c p q hpq]
    ring
  · have e := covDeriv_mul Q.θ k l (hs.1.1.mdifferentiableAt (by simp) (x := p))
      (hs'.1.1.mdifferentiableAt (by simp) (x := p))
    simp only [PNat.add_coe, e]
    have h1 := hs.2.1 p v w hvw
    have h2 := hs'.2.1 p v w hvw
    rw [h1, h2]
    ring
  · obtain ⟨F, hF, hFs⟩ := hs.2.2
    obtain ⟨G, hG, hGs⟩ := hs'.2.2
    exact ⟨F * G, hF.mul hG, fun q => by simp [hFs, hGs]⟩

/-- A real function times a holomorphic section is holomorphic only where the differential of the
function vanishes or the section does. -/
theorem dFunction_eq_zero_of_mul_mem_verlindeFibre {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    {hh : IsTeichmullerPoint h} {s : Q.CircleBundle → ℂ} (hs : s ∈ Q.verlindeFibre k h hh)
    {f : irreducibleModuli g n d → ℝ} (hf : Q.IsSmoothFunction f)
    (hfs : (fun q : Q.CircleBundle => (f (Q.projIrr q) : ℂ) * s q) ∈ Q.verlindeFibre k h hh)
    {p : Q.CircleBundle}
    (hp : s p ≠ 0) (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) :
    Q.dFunction f (Q.projIrr p) (Q.dproj p v) = 0 := by
  let := Q.charted
  let := Q.isManifold
  have hF : MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ) (f ∘ Q.projIrr) p :=
    ((hf.comp Q.contMDiff_proj).mdifferentiableAt (by simp))
  have hG := (Complex.ofRealCLM.hasMFDerivAt (x := f (Q.projIrr p))).comp p hF.hasMFDerivAt
  have hcov : ∀ w, Q.cov k (fun q : Q.CircleBundle => (f (Q.projIrr q) : ℂ) * s q) p w =
      (Q.dFunction f (Q.projIrr p) (Q.dproj p w) : ℂ) * s p +
        (f (Q.projIrr p) : ℂ) * Q.cov k s p w := by
    intro w
    have e := covDeriv_mul Q.θ 0 k hG.mdifferentiableAt
      (hs.1.1.mdifferentiableAt (by simp) (x := p)) w
    rw [zero_add] at e
    refine e.trans ?_
    have hd : covDeriv (𝓡 (moduliDim g n + 1)) Q.θ 0 (Complex.ofRealCLM ∘ f ∘ Q.projIrr) p w =
        (Q.dFunction f (Q.projIrr p) (Q.dproj p w) : ℂ) := by
      have hc := mfderiv_comp (I' := 𝓡 (moduliDim g n)) p
        (hf.mdifferentiableAt (by simp) (x := Q.projIrr p))
        (Q.contMDiff_proj.mdifferentiableAt (by simp) (x := p))
      simp only [covDeriv, hG.mfderiv, hc, Nat.cast_zero, zero_mul, Complex.ofReal_zero, add_zero]
      rfl
    rw [hd]
    rfl
  obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace ℝ (Fin (moduliDim g n + 1)),
      Q.dproj p w = Q.complexStructure h hh (Q.projIrr p) (Q.dproj p v) :=
    Q.surjective_mfderiv_proj p (Q.complexStructure h hh (Q.projIrr p) (Q.dproj p v))
  have e : Q.cov k (fun q => (f (Q.projIrr q) : ℂ) * s q) p w =
      Complex.I * Q.cov k (fun q => (f (Q.projIrr q) : ℂ) * s q) p v := hfs.2.1 p v w hw
  rw [hcov, hcov, show Q.cov k s p w = Complex.I * Q.cov k s p v from hs.2.1 p v w hw] at e
  have e' : ((Q.dFunction f (Q.projIrr p) (Q.dproj p w) : ℂ) -
      Complex.I * (Q.dFunction f (Q.projIrr p) (Q.dproj p v) : ℂ)) * s p = 0 := by
    linear_combination e
  simpa using congrArg Complex.im (mul_eq_zero.1 e' |>.resolve_right hp)

/-- A smooth section that is no holomorphic one: a holomorphic section times a real function that
is not constant to first order. -/
theorem mul_mem_smoothSections_and_notMem_verlindeFibre
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h} {s : Q.CircleBundle → ℂ}
    (hs : s ∈ Q.verlindeFibre k h hh) {f : irreducibleModuli g n d → ℝ}
    (hf : Q.IsSmoothFunction f) {p : Q.CircleBundle} (hp : s p ≠ 0)
    {v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))}
    (hv : Q.dFunction f (Q.projIrr p) (Q.dproj p v) ≠ 0) :
    (fun q : Q.CircleBundle => (f (Q.projIrr q) : ℂ) * s q) ∈ Q.smoothSections k ∧
      (fun q : Q.CircleBundle => (f (Q.projIrr q) : ℂ) * s q) ∉ Q.verlindeFibre k h hh := by
  let := Q.charted
  let := Q.isManifold
  refine ⟨⟨contDiff_mul.contMDiff.comp
      ((Complex.ofRealCLM.contMDiff.comp (hf.comp Q.contMDiff_proj)).prodMk_space hs.1.1),
    fun c a b hab => ?_⟩,
      fun hfs => hv (dFunction_eq_zero_of_mul_mem_verlindeFibre Q hs hf hfs hp v)⟩
  have he : Q.projIrr b = Q.projIrr a :=
    Subtype.ext ((Q.proj_eq_iff _ _).2 ⟨c, hab⟩).symm
  simp only [he, mul_assoc, hs.1.2 c a b hab]

/-- The conjugate of a section of a positive power is no section of it, unless it is zero. -/
theorem conj_notMem_smoothSections {s : Q.CircleBundle → ℂ} (hs : s ∈ Q.smoothSections k)
    {p : Q.CircleBundle}
    (hp : s p ≠ 0) : (fun q => starRingEnd ℂ (s q)) ∉ Q.smoothSections k := by
  intro h
  have e1 := apply_rotate Q hs (π / 2 / (k : ℕ)) p
  have e2 := apply_rotate Q h (π / 2 / (k : ℕ)) p
  have h2 : Complex.exp (((π / 2 / (k : ℕ) : ℝ) : ℂ) * Complex.I) ^ (k : ℕ) = Complex.I := by
    have : ((k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.pos.ne'
    rw [← Complex.exp_nat_mul, show ((k : ℕ) : ℂ) * (((π / 2 / (k : ℕ) : ℝ) : ℂ) * Complex.I) =
      π / 2 * Complex.I by push_cast; field_simp]
    exact Complex.exp_pi_div_two_mul_I
  rw [h2] at e1 e2
  have e3 := congrArg (starRingEnd ℂ) e1
  simp only [map_mul, Complex.conj_I] at e3
  exact hp ((map_eq_zero (starRingEnd ℂ)).1 (by linear_combination (-(1 / 2 : ℂ)) * (e2 + e3)))

/-- An ample bundle has, in every large degree, two independent holomorphic sections if the
moduli space has two points in the image of the bundle. -/
theorem exists_independent_of_isAmple (hQ : Q.IsAmple) {x y : Q.Total}
    (hxy : Q.proj x ≠ Q.proj y) (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (hh : IsTeichmullerPoint h) :
    ∃ k₀ : ℕ+, ∀ k, k₀ ≤ k → ∃ F ∈ Q.globalSections k h hh, ∃ G ∈ Q.globalSections k h hh,
      LinearIndependent ℂ ![F, G] := by
  obtain ⟨k₀, hk⟩ := Filter.eventually_atTop.1 (hQ h hh)
  refine ⟨k₀, fun k hk' => ?_⟩
  obtain ⟨F, hF, hFx, hFy⟩ := (hk k hk').2 x y hxy
  obtain ⟨G, hG, hGy, hGx⟩ := (hk k hk').2 y x (Ne.symm hxy)
  refine ⟨F, hF, G, hG, LinearIndependent.pair_iff.2 fun a b e => ?_⟩
  have ex := congrFun e x
  have ey := congrFun e y
  simp [hFx, hGx, hFy, hGy] at ex ey
  exact ⟨ey, ex⟩

/-- Translation by a mapping class `α` carries the holomorphic sections at `α⁻¹ • h = h ∘ α`, and no
others, to the holomorphic sections at `h`. -/
theorem translate_mem_verlindeFibre_iff {α : SurfaceGroupExtension.centreAut g}
    (Ψ : Q.BundleLift fun m m' => m' = α • m) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) {S : (SurfaceGroupExtension g →* SL(2, ℝ)) → Q.CircleBundle → ℂ} :
    Q.translate α Ψ S h ∈ Q.verlindeFibre k h hh ↔
      S (h.comp α.1.toMonoidHom) ∈ Q.verlindeFibre k _ (isTeichmullerPoint_comp hh α) :=
  FurtherTheory.Faithful.comp_symm_mem_verlindeFibre_iff hh _ Ψ

/-- A change of lift by a rotation carries covariantly constant sections to covariantly constant
sections. -/
theorem isCovariantConstant_translate_rotationLift {k : ℕ+} {u : Q.OperatorFamily}
    {hu : Q.IsHitchinOperator k u}
    {S : (SurfaceGroupExtension g →* SL(2, ℝ)) → Q.CircleBundle → ℂ}
    (hS : Q.IsCovariantConstant k u hu S) (θ : ℝ) :
    Q.IsCovariantConstant k u hu (Q.translate 1 (rotationLift Q θ) S) := by
  have e : ∀ h, IsTeichmullerPoint h → Q.translate 1 (rotationLift Q θ) S h =
      Complex.exp (θ * Complex.I) ^ (k : ℕ) • S h :=
    fun h hh => translate_rotationLift Q hS θ h hh
  have hne : Complex.exp (θ * Complex.I) ^ (k : ℕ) ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  refine ⟨fun h hh => ⟨?_, ?_⟩, fun h h' hh hh' same => ?_, fun c hc t => ?_⟩
  · rw [e h hh]
    exact Submodule.smul_mem _ _ (hS.1 h hh).1
  · rw [e h hh]
    exact smul_ne_zero hne (hS.1 h hh).2
  · obtain ⟨a, ha⟩ := hS.2.1 h h' hh hh' same
    exact ⟨a, by rw [e h hh, e h' hh', ha, smul_comm]⟩
  · obtain ⟨a, ha⟩ := hS.2.2 c hc t
    refine ⟨a, fun p => ?_⟩
    have hd := (ha p).const_mul (Complex.exp (θ * Complex.I) ^ (k : ℕ))
    rw [e _ (hc.1 t)]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)).congr_deriv (by ring)
    show Q.translate 1 (rotationLift Q θ) S (c τ) p = _
    rw [e _ (hc.1 τ)]
    rfl

/-- The lift `Ψ` of a mapping class intertwines the operators `u(v)` at the points of Teichmüller
space and those at their images, up to the addition of scalars, on the holomorphic sections. -/
def CommutesUpToScalars (k : ℕ+) (u : Q.OperatorFamily) {α : SurfaceGroupExtension.centreAut g}
    (Ψ : Q.BundleLift fun m m' => m' = α • m) : Prop :=
  ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t : ℝ, ∃ b : ℂ,
    ∀ s ∈ Q.verlindeFibre k _ (isTeichmullerPoint_comp (hc.1 t) α), ∀ p,
      u ((c t).comp α.1.toMonoidHom) (markingVelocity (fun τ => (c τ).comp α.1.toMonoidHom) t) s
          (Ψ.restrict.symm p) =
        u (c t) (markingVelocity c t) (s ∘ Ψ.restrict.symm) p + b * s (Ψ.restrict.symm p)

/-- The mapping classes act on the covariantly constant sections: translation by `α` carries one
to another where the lift of `α` intertwines the operators up to scalars. -/
theorem isCovariantConstant_translate {k : ℕ+} {u : Q.OperatorFamily}
    {hu : Q.IsHitchinOperator k u} {α : SurfaceGroupExtension.centreAut g}
    (Ψ : Q.BundleLift fun m m' => m' = α • m) (hnat : CommutesUpToScalars Q k u Ψ)
    {S : (SurfaceGroupExtension g →* SL(2, ℝ)) → Q.CircleBundle → ℂ}
    (hS : Q.IsCovariantConstant k u hu S) :
    Q.IsCovariantConstant k u hu (Q.translate α Ψ S) := by
  have hmem : ∀ h, ∀ hh : IsTeichmullerPoint h,
      Q.translate α Ψ S h ∈ Q.verlindeFibre k h hh := by
    intro h hh
    have hm := (hS.1 _ (isTeichmullerPoint_comp hh α)).1
    open QuantumRep.SUn.QuantumModuli FurtherTheory.Faithful Supplements
      FurtherNotions.HitchinOperator FurtherNotions.ExplicitFormula in
    first
      | exact translate_mem_verlindeFibre Q Ψ hh hm
      | exact translate_mem_verlindeFibre Ψ hh hm
      | exact translate_mem_verlindeFibre Q Ψ hm
      | exact translate_mem_verlindeFibre Ψ hm
      | exact (translate_mem_verlindeFibre_iff Q Ψ hh).2 hm
      | exact (translate_mem_verlindeFibre_iff Ψ hh).2 hm
  refine ⟨fun h hh => ⟨hmem h hh,
    fun h0 => (hS.1 _ (isTeichmullerPoint_comp hh α)).2 (funext fun p => ?_)⟩,
    fun h h' _ _ same => translate_proportional Q Ψ
      (fun h h' e => hS.2.1 h h' e.1 e.2.1 e) same, fun c hc t => ?_⟩
  · have := congrFun h0 (Ψ.restrict p)
    simpa [QuantumModuli.translate, translateFamily] using this
  · have hc' := isSmoothMarkingCurve_comp hc α
    obtain ⟨a, ha⟩ := hS.2.2 _ hc' t
    obtain ⟨b, hb⟩ := hnat c hc t
    refine ⟨a + b, fun p => (ha (Ψ.restrict.symm p)).congr_deriv ?_⟩
    refine (congrArg (· + a * S ((c t).comp α.1.toMonoidHom) (Ψ.restrict.symm p))
      (hb _ (hS.1 _ (hc'.1 t)).1 p)).trans ?_
    rw [add_assoc, ← add_mul, add_comm b]
    rfl

/-- **The mapping classes act on the covariantly constant sections** of Hitchin's connection: in
genus two, for `SU(2)` and degree `0`, translation carries one to another, if the operators solve
Hitchin's equation at the local holomorphic sections, have his symbol and commute with the torsion
points of the Jacobian. -/
theorem isCovariantConstant_translate_genusTwo {Q : QuantumModuli 2 2 (0 : ZMod 2)} {k : ℕ+}
    {u : Q.OperatorFamily} {hu : Q.IsHitchinOperator k u}
    (hl : FurtherNotions.ExplicitFormula.HasHeatLaws Q k u)
    {α : SurfaceGroupExtension.centreAut 2} (Ψ : Q.BundleLift fun m m' => m' = α • m)
    {S : (SurfaceGroupExtension 2 →* SL(2, ℝ)) → Q.CircleBundle → ℂ}
    (hS : Q.IsCovariantConstant k u hu S) :
    Q.IsCovariantConstant k u hu (Q.translate α Ψ S) :=
  isCovariantConstant_translate Q Ψ (fun _ hc t =>
    FurtherTheory.Faithful.exists_operator_lift_eq (FurtherTheory.Faithful.isRigid_genusTwo Q k)
      (fun _ hc t m X => (FurtherProofs.HitchinFlatness.hasDerivAt_complexStructure
        hc t m X).differentiableAt)
      hl Ψ hc (isSmoothMarkingCurve_comp hc α) t) hS

/-- Hitchin's symbol determines the second order term: two such families agree on `f² s` at a
zero of `f`. -/
theorem symbol_unique {u' : Q.OperatorFamily} (h : HasSymbol Q k u) (h' : HasSymbol Q k u')
    {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c) (t : ℝ)
    {s : Q.CircleBundle → ℂ} (hs : s ∈ Q.smoothSections k) {f : irreducibleModuli g n d → ℝ}
    (hf : Q.IsSmoothFunction f) {p : Q.CircleBundle} {X : EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hfp : f (Q.projIrr p) = 0)
    (hX : ∀ Y, Q.curvatureForm (Q.projIrr p) X Y = Q.dFunction f (Q.projIrr p) Y) :
    u (c t) (markingVelocity c t) (fun q => (f (Q.projIrr q) ^ 2 : ℝ) * s q) p =
      u' (c t) (markingVelocity c t) (fun q => (f (Q.projIrr q) ^ 2 : ℝ) * s q) p :=
  ((h c hc t).2 s hs f hf p X hfp hX).trans ((h' c hc t).2 s hs f hf p X hfp hX).symm

/-- Multiplying by a real function that is not constant to first order spoils the equation: only
operators differing by endomorphisms of the bundle give connections of it. -/
theorem dFunction_eq_zero_of_isConnectionForm_add_mul {k : ℕ+} {u u' : Q.OperatorFamily}
    (hu : Q.IsConnectionForm k u) (hu' : Q.IsConnectionForm k u')
    {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c) (t : ℝ)
    {f : irreducibleModuli g n d → ℝ} (hf : Q.IsSmoothFunction f) {s : Q.CircleBundle → ℂ}
    (hs : s ∈ Q.verlindeFibre k (c t) (hc.1 t))
    (he : u' (c t) (markingVelocity c t) s =
      u (c t) (markingVelocity c t) s + fun q => (f (Q.projIrr q) : ℂ) * s q)
    {p : Q.CircleBundle} (hp : s p ≠ 0) (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) :
    Q.dFunction f (Q.projIrr p) (Q.dproj p v) = 0 := by
  have h := isConnectionForm_sub_mem_verlindeFibre Q hu' hu hc t hs
  rw [he, add_sub_cancel_left] at h
  exact dFunction_eq_zero_of_mul_mem_verlindeFibre Q hs hf h hp v

/-- A function that is not locally constant cannot be added to operators that solve the equation
locally: where a section that is holomorphic near `p` does not vanish, its differential is zero. -/
theorem dFunction_eq_zero_of_solvesLocally_add_mul {k : ℕ+} {u u' : Q.OperatorFamily}
    (hu : Q.IsConnectionForm k u) (hu' : Q.IsConnectionForm k u')
    (hloc : SolvesLocally Q k u) (hloc' : SolvesLocally Q k u')
    {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c) (t : ℝ)
    {f : irreducibleModuli g n d → ℝ} (hf : Q.IsSmoothFunction f) {s : Q.CircleBundle → ℂ}
    (hs : s ∈ Q.smoothSections k) {U : Set Q.CircleBundle} (hU : IsOpen U)
    (hol : ∀ q ∈ U, Q.IsHolomorphicAt (c t) (hc.1 t) k s q)
    (he : u' (c t) (markingVelocity c t) s =
      u (c t) (markingVelocity c t) s + fun q => (f (Q.projIrr q) : ℂ) * s q)
    {p : Q.CircleBundle} (hpU : p ∈ U) (hp : s p ≠ 0)
    (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) :
    Q.dFunction f (Q.projIrr p) (Q.dproj p v) = 0 := by
  let := Q.charted
  let := Q.isManifold
  have hus := hu.mem_smoothSections c hc t s hs
  have hfs : (fun q : Q.CircleBundle => (f (Q.projIrr q) : ℂ) * s q) ∈ Q.smoothSections k := by
    have h := sub_mem (hu'.mem_smoothSections c hc t s hs) hus
    rwa [he, add_sub_cancel_left] at h
  have hF : MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ) (f ∘ Q.projIrr) p :=
    ((hf.comp Q.contMDiff_proj).mdifferentiableAt (by simp))
  have hG := (Complex.ofRealCLM.hasMFDerivAt (x := f (Q.projIrr p))).comp p hF.hasMFDerivAt
  have hcov : ∀ w, Q.cov k (fun q : Q.CircleBundle => (f (Q.projIrr q) : ℂ) * s q) p w =
      (Q.dFunction f (Q.projIrr p) (Q.dproj p w) : ℂ) * s p +
        (f (Q.projIrr p) : ℂ) * Q.cov k s p w := by
    intro w
    have e := covDeriv_mul Q.θ 0 k hG.mdifferentiableAt
      (hs.1.mdifferentiableAt (by simp) (x := p)) w
    rw [zero_add] at e
    refine e.trans ?_
    have hd : covDeriv (𝓡 (moduliDim g n + 1)) Q.θ 0 (Complex.ofRealCLM ∘ f ∘ Q.projIrr) p w =
        (Q.dFunction f (Q.projIrr p) (Q.dproj p w) : ℂ) := by
      have hc := mfderiv_comp (I' := 𝓡 (moduliDim g n)) p
        (hf.mdifferentiableAt (by simp) (x := Q.projIrr p))
        (Q.contMDiff_proj.mdifferentiableAt (by simp) (x := p))
      simp only [covDeriv, hG.mfderiv, hc, Nat.cast_zero, zero_mul, Complex.ofReal_zero, add_zero]
      rfl
    rw [hd]
    rfl
  obtain ⟨w, hw⟩ : ∃ w, Q.dproj p w =
      Q.complexStructure (c t) (hc.1 t) (Q.projIrr p) (Q.dproj p v) :=
    Q.surjective_mfderiv_proj p _
  obtain ⟨w'', hw''⟩ : ∃ w, Q.dproj p w =
      Q.complexStructureVariation c hc t (Q.projIrr p) (Q.dproj p v) :=
    Q.surjective_mfderiv_proj p _
  have e := hloc c hc t s hs U hU hol p hpU v w w'' hw hw''
  have e' := hloc' c hc t s hs U hU hol p hpU v w w'' hw hw''
  rw [he, Q.cov_add k hus.1 hfs.1, Q.cov_add k hus.1 hfs.1, hcov, hcov,
    show Q.cov k s p w = Complex.I * Q.cov k s p v from hol p hpU v w hw] at e'
  have e'' : ((Q.dFunction f (Q.projIrr p) (Q.dproj p w) : ℂ) -
      Complex.I * (Q.dFunction f (Q.projIrr p) (Q.dproj p v) : ℂ)) * s p = 0 := by
    linear_combination e' - e
  simpa using congrArg Complex.im (mul_eq_zero.1 e'' |>.resolve_right hp)

/-- A non-zero constant added to the operators spoils the linearity in the tangent vector: along
a path run at twice the speed the operator doubles. -/
theorem eq_zero_of_isConnectionForm_add_const {k : ℕ+} {u : Q.OperatorFamily}
    (hu : Q.IsConnectionForm k u) (a : ℂ)
    (hua : Q.IsConnectionForm k fun h v => u h v + a • LinearMap.id)
    {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c)
    {s : Q.CircleBundle → ℂ} (hs : s ∈ Q.smoothSections k) {p : Q.CircleBundle} (hp : s p ≠ 0) :
    a = 0 := by
  have hc' : IsSmoothMarkingCurve fun τ => c (2 * τ) :=
    ⟨fun τ => hc.1 _, fun x i j => (hc.2 x i j).comp (contDiff_const.mul contDiff_id)⟩
  have hv : markingVelocity (fun τ => c (2 * τ)) 0 =
      (2 : ℝ) • markingVelocity c 0 + (0 : ℝ) • markingVelocity c 0 := by
    funext x
    ext i j
    simp only [markingVelocity, zero_smul, add_zero, Pi.smul_apply, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul]
    rw [deriv_comp_mul_left (f := fun τ => (markedGenerator (c τ) x).1 i j)]
    simp
  have e1 := hu.linear_velocity _ c c hc' hc hc 0 (by simp) (by simp) 2 0 hv s hs p
  have e2 := hua.linear_velocity _ c c hc' hc hc 0 (by simp) (by simp) 2 0 hv s hs p
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul] at e1 e2
  have e : a * s p = 0 := by
    push_cast at e1 e2
    linear_combination e1 - e2
  exact (mul_eq_zero.1 e).resolve_right hp

/-- Multiplying by a function that the twists do not fix spoils the invariance under them. -/
theorem apply_eq_of_commutesWithTwists_add_mul {k : ℕ+} {u u' : Q.OperatorFamily}
    (h : Q.CommutesWithTwists k u) (h' : Q.CommutesWithTwists k u')
    {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c) (t : ℝ)
    {f : Q.CircleBundle → ℂ}
    (he : ∀ s, u' (c t) (markingVelocity c t) s = u (c t) (markingVelocity c t) s + f * s)
    (χ : Fin g × Fin 2 → ZMod n) (Ψ : Q.BundleLift (QuantumModuli.IsTwist χ))
    {s : Q.CircleBundle → ℂ} (hs : s ∈ Q.smoothSections k) {p : Q.CircleBundle}
    (hp : s (Ψ.restrict p) ≠ 0) : f (Ψ.restrict p) = f p := by
  have e := congrFun (h c hc t χ Ψ s hs) p
  have e' := congrFun (h' c hc t χ Ψ s hs) p
  simp only [he, Function.comp_apply, Pi.add_apply, Pi.mul_apply, e, add_right_inj] at e'
  exact (mul_right_cancel₀ hp e').symm

/-- The twist by a character is a map of classes: it gives one class to each class. -/
theorem isTwist_unique {χ : Fin g × Fin 2 → ZMod n} {m m' m'' : SpecialUnitaryModuli g n d}
    (h : QuantumModuli.IsTwist χ m m') (h' : QuantumModuli.IsTwist χ m m'') : m' = m'' := by
  obtain ⟨ρ, ρ', rfl, rfl, hρ⟩ := h
  obtain ⟨σ, σ', hσm, rfl, hσ⟩ := h'
  obtain ⟨a, ha⟩ := Quotient.exact hσm
  refine Quotient.sound ⟨a⁻¹, Subtype.ext (funext fun o => ?_)⟩
  have hv : ∀ o, σ.1 o = ConjAct.ofConjAct a * ρ.1 o * (ConjAct.ofConjAct a)⁻¹ := fun o => by
    rw [← ha]
    rfl
  show ConjAct.ofConjAct a⁻¹ * σ'.1 o * (ConjAct.ofConjAct a⁻¹)⁻¹ = ρ'.1 o
  rcases o with _ | x
  · rw [σ'.2.2, ρ'.2.2, ConjAct.ofConjAct_inv, inv_inv, mul_assoc]
    rw [← Subgroup.mem_center_iff.1 (specialUnitaryCentre n d).2, inv_mul_cancel_left]
  · rw [hσ x, hρ x, hv, ConjAct.ofConjAct_inv, inv_inv]
    have hz := Subgroup.mem_center_iff.1 (specialUnitaryCentre n (χ x)).2
    rw [← mul_assoc, hz (ConjAct.ofConjAct a)⁻¹]
    simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]

/-- If one lift moves one flat line, the mapping class is not in the kernel. -/
theorem not_fixesFlatLines_of_lift [PreconnectedSpace Q.CircleBundle] {k : ℕ+}
    {u : Q.OperatorFamily} {hu : Q.IsHitchinOperator k u} {α : SurfaceGroupExtension.centreAut g}
    (Ψ : Q.BundleLift fun m m' => m' = α • m)
    {S : (SurfaceGroupExtension g →* SL(2, ℝ)) → Q.CircleBundle → ℂ}
    (hS : Q.IsCovariantConstant k u hu S) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) (hne : ∀ a : ℂ, Q.translate α Ψ S h ≠ a • S h) :
    ¬ Q.FixesFlatLines k u hu α := fun ha => by
  obtain ⟨a, -, e⟩ := fixesLines_of_fixesFlatLines Q ha Ψ S hS h hh
  exact hne a e

/-- An element of the kernel multiplies flat sections by one scalar: two independent ones whose
sum is flat get the same factor. -/
theorem scalar_eq_of_flat_add {k : ℕ+} {u : Q.OperatorFamily}
    {hu : Q.IsHitchinOperator k u} {α : SurfaceGroupExtension.centreAut g}
    {Ψ : Q.BundleLift fun m m' => m' = α • m}
    (hfix : FixesLines (Q.IsCovariantConstant k u hu) IsTeichmullerPoint (Q.translate α Ψ))
    {S T : (SurfaceGroupExtension g →* SL(2, ℝ)) → Q.CircleBundle → ℂ}
    (hST : Q.IsCovariantConstant k u hu (S + T)) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) (hind : LinearIndependent ℂ ![S h, T h]) {a b : ℂ}
    (ha : Q.translate α Ψ S h = a • S h) (hb : Q.translate α Ψ T h = b • T h) : a = b := by
  obtain ⟨e, -, he⟩ := hfix _ hST h hh
  have h1 : Q.translate α Ψ (S + T) h = Q.translate α Ψ S h + Q.translate α Ψ T h := rfl
  rw [h1, ha, hb, Pi.add_apply, smul_add] at he
  have h2 : (a - e) • S h + (b - e) • T h = 0 := by
    rw [sub_smul, sub_smul, sub_add_sub_comm, he, sub_self]
  obtain ⟨h3, h4⟩ := LinearIndependent.pair_iff.1 hind _ _ h2
  rw [sub_eq_zero.1 h3, sub_eq_zero.1 h4]

/-- An inner automorphism carries a point of Teichmüller space to another marking of it. -/
theorem sameMarkedStructure_inner (x : SurfaceGroupExtension g)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) :
    SameMarkedStructure h
      (h.comp (FlatConnection.SUnModuli.Sanity.innerCentreAut g x).1.toMonoidHom) := by
  have e : h.comp (FlatConnection.SUnModuli.Sanity.innerCentreAut g x).1.toMonoidHom =
      (MulAut.conj (h x)).toMonoidHom.comp h :=
    MonoidHom.ext fun y => by simp [FlatConnection.SUnModuli.Sanity.innerCentreAut]
  rw [e]
  exact Teichmuller.Sanity.sameMarkedStructure_conj hh (h x)

/-- Inner automorphisms of the central extension fix every flat line. -/
theorem fixesFlatLines_inner (x : SurfaceGroupExtension g) :
    Q.FixesFlatLines k u hu (FlatConnection.SUnModuli.Sanity.innerCentreAut g x) := by
  refine ⟨
    { toHomeomorph := Homeomorph.refl _
      map_smul := fun _ _ => rfl
      rel_proj := fun p =>
        (FlatConnection.SUnModuli.Sanity.innerCentreAut_smul_moduli g n d x (Q.proj p)).symm
      restrict := Equiv.refl _
      restrict_apply := fun _ => rfl
      contMDiff_restrict := contMDiff_id
      contMDiff_restrict_symm := contMDiff_id
      map_θ := (idLift Q).map_θ }, fun S hS h hh => ?_⟩
  have e := sameMarkedStructure_inner x hh
  obtain ⟨a, ha⟩ := hS.2.1 _ _ hh e.2.1 e
  refine ⟨a, fun h0 => (hS.1 _ e.2.1).2 (by rw [ha, h0, zero_smul]), ?_⟩
  exact ha

/-- Fixing the flat lines depends only on the class of an automorphism modulo inner ones. -/
theorem fixesFlatLines_inner_mul_iff (x : SurfaceGroupExtension g)
    (α : SurfaceGroupExtension.centreAut g) :
    Q.FixesFlatLines k u hu (FlatConnection.SUnModuli.Sanity.innerCentreAut g x * α) ↔
      Q.FixesFlatLines k u hu α := by
  refine ⟨fun ha => ?_, fixesFlatLines_mul Q hu (fixesFlatLines_inner Q x)⟩
  have e : FlatConnection.SUnModuli.Sanity.innerCentreAut g x⁻¹ *
      (FlatConnection.SUnModuli.Sanity.innerCentreAut g x * α) = α :=
    Subtype.ext (MulEquiv.ext fun y => by
      simp [FlatConnection.SUnModuli.Sanity.innerCentreAut])
  rw [← e]
  exact fixesFlatLines_mul Q hu (fixesFlatLines_inner Q x⁻¹) ha

/-! ### Hitchin's formula -/

/-- The rotation field is vertical. -/
theorem dproj_rotationField (p : Q.CircleBundle) : Q.dproj p (rotationField Q p) = 0 := by
  let := Q.charted
  have hπ : ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) ∞ Q.projIrr := Q.contMDiff_proj
  have h1 := mfderiv_comp (0 : ℝ) (hπ.mdifferentiableAt (by simp) (x := rotate Q 0 p))
    ((contMDiff_rotationCurve Q p).mdifferentiableAt (by simp) (x := (0 : ℝ)))
  have h2 : Q.projIrr ∘ (fun t => rotate Q t p) = fun _ => Q.projIrr p :=
    funext fun t => Subtype.ext ((Q.proj_eq_iff p.1 (rotate Q t p).1).2 ⟨_, rfl⟩).symm
  rw [h2, mfderiv_const] at h1
  have key : ∀ q, q = rotate Q 0 p → Q.dproj q (rotationField Q p) = 0 := by
    rintro q rfl
    exact (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)) => L 1) h1).symm
  exact key p (Subtype.ext (by simp [rotate]))

/-- A vector of the circle bundle is given by its image in the moduli space and its value under the
connection form, which are arbitrary. -/
theorem bijective_dproj_form (p : Q.CircleBundle) :
    Function.Bijective fun v : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) =>
      (Q.dproj p v, (id (Q.θ p v) : ℝ)) := by
  let := Q.charted
  let θ : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] ℝ := Q.θ p
  let D : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)) :=
    mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) Q.projIrr p
  let L := D.toLinearMap.prod θ.toLinearMap
  have h0 : D (rotationField Q p) = 0 := dproj_rotationField Q p
  have h1 : θ (rotationField Q p) = 1 := Q.θ_vertical p
  have hL : Function.Surjective L := fun ⟨Y, a⟩ => by
    obtain ⟨v, hv⟩ : ∃ v, D v = Y := Q.surjective_mfderiv_proj p Y
    refine ⟨v + (a - θ v) • rotationField Q p, Prod.ext ?_ ?_⟩
    · change D _ = Y
      rw [map_add, map_smul, h0, smul_zero, add_zero]
      exact hv
    · change θ _ = a
      rw [map_add, map_smul, h1, smul_eq_mul, mul_one, add_sub_cancel]
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hL, hL⟩
  simp

/-- The covariant derivative of a section along a vector of the base does not depend on the vector
of the circle bundle above it. -/
theorem covAlong_dproj {k : ℕ+} {s : Q.CircleBundle → ℂ} (hs : s ∈ Q.smoothSections k)
    (p : Q.CircleBundle) (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) :
    Q.covAlong k s p (Q.dproj p v) = Q.cov k s p v := by
  let := Q.charted
  set w := Function.surjInv (f := Q.dproj p) (Q.surjective_mfderiv_proj p) (Q.dproj p v) with hw
  have hpw : Q.dproj p w = Q.dproj p v := Function.surjInv_eq _ _
  let θ : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] ℝ := Q.θ p
  let D : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] ℂ :=
    mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) s p
  have hv : θ (rotationField Q p) = 1 := Q.θ_vertical p
  have h0 : w = v + θ (w - v) • rotationField Q p := by
    refine (bijective_dproj_form Q p).1 (Prod.ext ?_ ?_)
    · let L : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ]
          EuclideanSpace ℝ (Fin (moduliDim g n)) :=
        mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) Q.projIrr p
      have h2 : L (rotationField Q p) = 0 := dproj_rotationField Q p
      change L w = L _
      rw [map_add, map_smul, h2, smul_zero, add_zero]
      exact hpw
    · change θ w = θ _
      rw [map_add, map_smul, hv, map_sub, smul_eq_mul, mul_one, add_sub_cancel]
  have h1 : D (rotationField Q p) + ((k : ℕ) * θ (rotationField Q p) : ℝ) * Complex.I * s p = 0 :=
    cov_rotation Q hs p
  change D w + ((k : ℕ) * θ w : ℝ) * Complex.I * s p = D v + ((k : ℕ) * θ v : ℝ) * Complex.I * s p
  rw [hv] at h1
  have h3 : D w = D v + θ (w - v) * D (rotationField Q p) := by
    conv_lhs => rw [h0]
    rw [map_add, map_smul, Complex.real_smul]
  have h4 : θ w = θ v + θ (w - v) := by rw [map_sub]; ring
  rw [h3]
  conv_lhs => rw [h4]
  push_cast at h1 ⊢
  linear_combination (θ (w - v) : ℂ) * h1

/-- Smooth vector fields of the moduli space have smooth horizontal lifts. -/
theorem exists_horizontalField
    {Y : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hY : letI := Q.charted; letI := Q.isManifold;
      ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)).tangent ∞
        fun m => (⟨m, Y m⟩ : TangentBundle (𝓡 (moduliDim g n)) (irreducibleModuli g n d))) :
    ∃ W : Q.CircleBundle → EuclideanSpace ℝ (Fin (moduliDim g n + 1)),
      ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)).tangent ∞
        (fun p => (⟨p, W p⟩ : TangentBundle (𝓡 (moduliDim g n + 1)) Q.CircleBundle)) ∧
      ∀ p, Q.dproj p (W p) = Y (Q.projIrr p) ∧ Q.θ p (W p) = 0 := by
  let := Q.charted
  let := Q.isManifold
  have hπ : ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) ∞ Q.projIrr := Q.contMDiff_proj
  choose W hW' using fun p => (bijective_dproj_form Q p).2 (Y (Q.projIrr p), 0)
  have hW : ∀ p, Q.dproj p (W p) = Y (Q.projIrr p) ∧ Q.θ p (W p) = 0 := fun p =>
    ⟨congrArg Prod.fst (hW' p), congrArg Prod.snd (hW' p)⟩
  refine ⟨W, fun p₀ => ?_, hW⟩
  have : T2Space (SpecialUnitaryModuli g n d) := FurtherTheory.Faithful.t2Space_moduli
  choose h hh using fun i : Fin (moduliDim g n) =>
    Manifold.exists_contMDiffMap_mfderiv_eq (Q.projIrr p₀) (EuclideanSpace.proj (𝕜 := ℝ) i)
  have hcomp : ∀ i p v,
      (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ) (fun p => h i (Q.projIrr p)) p v : ℝ) =
      mfderiv (𝓡 (moduliDim g n)) 𝓘(ℝ) (h i) (Q.projIrr p) (Q.dproj p v) := fun i p v =>
    congrArg (fun T : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] ℝ => T v)
      (mfderiv_comp p ((h i).contMDiff.mdifferentiableAt (by simp))
        (hπ.mdifferentiableAt (by simp)))
  refine FurtherTheory.Faithful.contMDiffAt_field_of_forms (ι := Option (Fin (moduliDim g n)))
    (α := fun o p => o.elim (Q.θ p) fun i =>
      mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ) (fun p => h i (Q.projIrr p)) p)
    (fun o Z' hZ' => ?_) (fun o => ?_) fun v hv =>
      (bijective_dproj_form Q p₀).1 (Prod.ext ?_ ((hv none).trans (map_zero (Q.θ p₀)).symm))
  · cases o with
    | none => exact Q.contMDiff_θ _ hZ'
    | some i => exact FurtherTheory.Faithful.contMDiff_mfderiv_apply ((h i).contMDiff.comp hπ) hZ'
  · cases o with
    | none => exact contMDiffAt_const.congr_of_eventuallyEq (.of_forall fun p => (hW p).2)
    | some i =>
      refine ((FurtherTheory.Faithful.contMDiff_mfderiv_apply (h i).contMDiff hY).comp
        hπ).contMDiffAt.congr_of_eventuallyEq (.of_forall fun p => ?_)
      exact (hcomp i p _).trans (congrArg _ (hW p).1)
  · have h0 : Q.dproj p₀ v = 0 := PiLp.ext fun i => by
      have h1 := (hcomp i p₀ v).symm.trans (hv (some i))
      rw [hh i] at h1
      exact h1
    exact h0.trans (map_zero
      (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) Q.projIrr p₀)).symm

/-- The covariant derivative along a smooth vector field of the moduli space maps smooth sections to
smooth sections. -/
theorem covAlong_mem_smoothSections {k : ℕ+} {s : Q.CircleBundle → ℂ} (hs : s ∈ Q.smoothSections k)
    {Y : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hY : letI := Q.charted; letI := Q.isManifold;
      ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)).tangent ∞
        fun m => (⟨m, Y m⟩ : TangentBundle (𝓡 (moduliDim g n)) (irreducibleModuli g n d))) :
    (fun p => Q.covAlong k s p (Y (Q.projIrr p))) ∈ Q.smoothSections k := by
  let := Q.charted
  have hπ : ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) ∞ Q.projIrr := Q.contMDiff_proj
  obtain ⟨W, hW, hWY⟩ := exists_horizontalField Q hY
  have h1 : ∀ p, Q.covAlong k s p (Y (Q.projIrr p)) =
      mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) s p (W p) := by
    intro p
    rw [← (hWY p).1, covAlong_dproj Q hs]
    simp only [QuantumModuli.cov, covDeriv, (hWY p).2, mul_zero, Complex.ofReal_zero, zero_mul,
      add_zero]
    rfl
  refine ⟨?_, fun c p q hpq => ?_⟩
  · simp only [h1]
    exact FurtherTheory.Faithful.contMDiff_mfderiv_apply hs.1 hW
  · obtain ⟨t, rfl⟩ := Circle.exp_surjective c
    obtain rfl : rotate Q t p = q := Subtype.ext hpq
    obtain ⟨v, hv⟩ := Q.surjective_mfderiv_proj p (Y (Q.projIrr p))
    have hr := (contMDiff_rotate Q t).mdifferentiableAt (by simp) (x := p)
    let w : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) :=
      mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)) (rotate Q t) p v
    have h2 : Q.projIrr ∘ rotate Q t = Q.projIrr :=
      funext fun p => Subtype.ext ((Q.proj_eq_iff p.1 (rotate Q t p).1).2 ⟨_, rfl⟩).symm
    have h3 : Q.dproj (rotate Q t p) w = Y (Q.projIrr (rotate Q t p)) := by
      have h4 := mfderiv_comp p (hπ.mdifferentiableAt (by simp) (x := rotate Q t p)) hr
      rw [h2] at h4
      exact (congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin (moduliDim g n)) => L v) h4).symm.trans
          (hv.trans (congrArg Y (congrFun h2 p).symm))
    set e : ℂ := Complex.exp (t * Complex.I) ^ (k : ℕ) with he
    have h5 : ContinuousLinearMap.mul ℝ ℂ e ∘ (s ∘ rotate Q t) = s :=
      funext fun q => (mul_comm _ _).trans (apply_rotate Q hs t q)
    have h6 := (ContinuousLinearMap.mul ℝ ℂ e).hasMFDerivAt.comp p
      ((hs.1.mdifferentiableAt (by simp) (x := rotate Q t p)).hasMFDerivAt.comp p hr.hasMFDerivAt)
    rw [h5] at h6
    have h7 : Q.cov k s p v = Q.cov k s (rotate Q t p) w * e := by
      have h8 : (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) s p v) : ℂ) =
          e * (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) s (rotate Q t p) w) : ℂ) :=
        congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] ℂ => L v) h6.mfderiv
      have h9 : Q.θ (rotate Q t p) w = Q.θ p v := Q.θ_invariant t p v
      simp only [QuantumModuli.cov, covDeriv, h8, h9, ← apply_rotate Q hs t p]
      ring
    have h8 : Q.covAlong k s p (Y (Q.projIrr p)) = Q.cov k s p v :=
      (congrArg _ hv.symm).trans (covAlong_dproj Q hs p v)
    beta_reduce
    rw [← h3, covAlong_dproj Q hs, h8, h7, Circle.coe_exp]

include Q in
/-- The number `n / gcd(n, d)` is not zero. -/
theorem ampleMultiple_ne_zero : ampleMultiple n d ≠ 0 :=
  (Nat.div_pos (Nat.gcd_le_left _ Q.rank_pos) (Nat.gcd_pos_of_pos_left _ Q.rank_pos)).ne'

/-- The curvature form is linear in the first variable and alternating, and it is smooth. -/
theorem curvatureForm_laws :
    (∀ m Y, IsLinearMap ℝ fun X => Q.curvatureForm m X Y) ∧
      (∀ m X Y, Q.curvatureForm m X Y = -Q.curvatureForm m Y X) ∧
      letI := Q.charted
      letI := Q.isManifold
      ∀ X Y : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)),
        ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)).tangent ∞
          (fun m => (⟨m, X m⟩ : TangentBundle (𝓡 (moduliDim g n)) (irreducibleModuli g n d))) →
        ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)).tangent ∞
          (fun m => (⟨m, Y m⟩ : TangentBundle (𝓡 (moduliDim g n)) (irreducibleModuli g n d))) →
        ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ) ∞ fun m => Q.curvatureForm m (X m) (Y m) := by
  let := Q.charted
  let := Q.isManifold
  obtain ⟨σ, hσ⟩ := FurtherTheory.Faithful.IsAtiyahBottForm.exists_symplecticForm
    Q.symplecticForm_eq Q.smooth_iff (two_pos.trans_le Q.two_le_genus)
      (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 (ampleMultiple_ne_zero Q)))
  refine ⟨fun m Y => ⟨fun X X' => ?_, fun a X => ?_⟩, fun m X Y => ?_, fun X Y hX hY m => ?_⟩
  · refine (congrArg (2 * π * ·) ?_).trans (mul_add _ _ _)
    exact congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ => L Y)
      (map_add (Q.symplecticForm m) X X')
  · refine (congrArg (2 * π * ·) ?_).trans (mul_left_comm _ a _)
    exact congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ => L Y)
      (map_smul (Q.symplecticForm m) a X)
  · have h := (σ.toFun m).toAlternatingMap.map_swap ![Y, X] (show (0 : Fin 2) ≠ 1 by decide)
    have e : ![X, Y] = ![Y, X] ∘ Equiv.swap 0 1 := funext fun i => by fin_cases i <;> rfl
    have h1 : Q.form m X Y = -Q.form m Y X :=
      (hσ m X Y).symm.trans ((congrArg (fun u => σ.toFun m u) e).trans
        (h.trans (congrArg Neg.neg (hσ m Y X))))
    exact (congrArg (2 * π * ·) h1).trans (mul_neg _ _)
  · exact contMDiffAt_const.mul ((σ.contMDiffAt_apply (hX m) (hY m)).congr_of_eventuallyEq
      (.of_forall fun x => (hσ x _ _).symm))

/-- The form `ω` of Hitchin's formula is the curvature form of the line bundle over `n / gcd(n, d)`,
with its arguments exchanged. -/
theorem hitchinForm_eq (m : irreducibleModuli g n d)
    (X Y : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    Q.hitchinForm m X Y = Q.curvatureForm m Y X / ampleMultiple n d := by
  rw [FurtherNotions.ExplicitFormula.hitchinForm_eq, curvatureForm_laws Q |>.2.1 m Y X,
    show Q.curvatureForm m X Y = 2 * π * Q.form m X Y from rfl]
  ring

/-- **The level** of `L^k` is `kn / gcd(n, d)`. -/
theorem hasLevel_mul_ampleMultiple (k : ℕ+) : Q.HasLevel k (k * ampleMultiple n d) :=
    fun m X Y => by
  have h0 : (ampleMultiple n d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ampleMultiple_ne_zero Q)
  rw [hitchinForm_eq, curvatureForm_laws Q |>.2.1 m Y X]
  push_cast
  field_simp

variable {Q} in
/-- It has no other level, unless the curvature is zero. -/
theorem _root_.QuantumRep.SUn.QuantumModuli.HasLevel.eq_or {k : ℕ+} {κ : ℕ} (h : Q.HasLevel k κ)
    (m : irreducibleModuli g n d) :
    κ = k * ampleMultiple n d ∨ ∀ X Y, Q.curvatureForm m X Y = 0 := by
  have h0 : (ampleMultiple n d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ampleMultiple_ne_zero Q)
  refine or_iff_not_imp_right.2 fun h1 => ?_
  push Not at h1
  obtain ⟨X, Y, h1⟩ := h1
  have h2 := (h m X Y).symm.trans (hasLevel_mul_ampleMultiple Q k m X Y)
  have h3 : Q.hitchinForm m X Y ≠ 0 := by
    rw [hitchinForm_eq, curvatureForm_laws Q |>.2.1 m Y X]
    exact div_ne_zero (neg_ne_zero.2 h1) h0
  exact_mod_cast mul_right_cancel₀ h3 h2

/-- For rank at least two the level is therefore `kn / gcd(n, d)`. -/
theorem hasLevel_iff (hn : 2 ≤ n) (m : irreducibleModuli g n d) {k : ℕ+} {κ : ℕ} :
    Q.HasLevel k κ ↔ κ = k * ampleMultiple n d := by
  refine ⟨fun h => (h.eq_or m).resolve_right fun h0 => ?_, ?_⟩
  · obtain ⟨_, hσ⟩ := FurtherTheory.Faithful.exists_isTeichmullerPoint Q.two_le_genus
    have h1 : 0 < moduliDim g n := by
      have h2 := Q.two_le_genus
      have h3 : 2 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn 2
      exact Nat.mul_pos two_pos (Nat.mul_pos (by omega) (by omega))
    have h4 : (EuclideanSpace.single ⟨0, h1⟩ 1 : EuclideanSpace ℝ (Fin (moduliDim g n))) ≠ 0 := by
      simp
    exact (mul_pos (mul_pos two_pos Real.pi_pos)
      (FurtherTheory.Faithful.form_complexStructure_pos Q _ hσ m h4)).ne' (h0 _ _)
  · rintro rfl
    exact hasLevel_mul_ampleMultiple Q k

/-- The form `ω` of Hitchin's formula is `γ(·, J·)` for a metric `γ` on the moduli space and its
complex structure `J` at the point `h`. -/
def HasKahlerMetric (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h) : Prop :=
  letI := Q.charted
  letI := Q.isManifold
  ∃ γ : Bundle.ContMDiffRiemannianMetric (𝓡 (moduliDim g n)) ∞
      (EuclideanSpace ℝ (Fin (moduliDim g n)))
      (fun m : irreducibleModuli g n d => TangentSpace (𝓡 (moduliDim g n)) m),
    ∀ m X Y, Q.hitchinForm m X Y = γ.inner m X (Q.J h hh m Y)

variable {Q} in
/-- The curvature form is then invariant under the complex structure. -/
theorem HasKahlerMetric.curvatureForm_eq {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    {hh : IsTeichmullerPoint h} (hJ : HasKahlerMetric Q h hh) (m : irreducibleModuli g n d)
    (X Y : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    Q.curvatureForm m (Q.complexStructure h hh m X) (Q.complexStructure h hh m Y) =
      Q.curvatureForm m X Y := by
  let := Q.charted
  let := Q.isManifold
  obtain ⟨γ, hγ⟩ := hJ
  have h0 : (ampleMultiple n d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ampleMultiple_ne_zero Q)
  have h1 : ∀ X Y, Q.curvatureForm m Y X = ampleMultiple n d * γ.inner m X (Q.J h hh m Y) :=
    fun X Y => by rw [← hγ, hitchinForm_eq, mul_div_cancel₀ _ h0]
  have h2 : ∀ X Y : TangentSpace (𝓡 (moduliDim g n)) m,
      γ.inner m (Q.J h hh m Y) (Q.J h hh m (Q.J h hh m X)) = -γ.inner m X (Q.J h hh m Y) :=
    fun X Y => (congrArg (γ.inner m (Q.J h hh m Y)) ((Q.complexStructureData h hh m).2.1 X)).trans
      ((map_neg _ _).trans (congrArg Neg.neg (γ.symm m _ _)))
  refine (h1 (Q.J h hh m Y) (Q.J h hh m X)).trans ((congrArg _ (h2 X Y)).trans ?_)
  rw [curvatureForm_laws Q |>.2.1 m X Y, h1]
  exact mul_neg _ _

variable {Q} in
/-- The complex structure is then smooth. -/
theorem HasKahlerMetric.contMDiff {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    {hh : IsTeichmullerPoint h} (hJ : HasKahlerMetric Q h hh)
    {Y : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hY : letI := Q.charted; letI := Q.isManifold;
      ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)).tangent ∞
        fun m => (⟨m, Y m⟩ : TangentBundle (𝓡 (moduliDim g n)) (irreducibleModuli g n d))) :
    letI := Q.charted
    letI := Q.isManifold
    ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)).tangent ∞ fun m =>
      (⟨m, Q.complexStructure h hh m (Y m)⟩ :
        TangentBundle (𝓡 (moduliDim g n)) (irreducibleModuli g n d)) := by
  let := Q.charted
  let := Q.isManifold
  have : T2Space (SpecialUnitaryModuli g n d) := FurtherTheory.Faithful.t2Space_moduli
  obtain ⟨γ, hγ⟩ := hJ
  intro m₀
  choose Z hZ hZe using fun i : Fin (moduliDim g n) =>
    exists_contMDiff_vectorField_eq (I := 𝓡 (moduliDim g n)) (x := m₀)
      (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin (moduliDim g n)))
  refine FurtherTheory.Faithful.contMDiffAt_field_of_forms (α := fun i m => γ.inner m (Z i m))
    (fun i W hW m => ?_) (fun i => ?_) fun v hv => ?_
  · have h1 := (γ.contMDiff.clm_bundle_apply₂ (F₁ := EuclideanSpace ℝ (Fin (moduliDim g n)))
      (F₂ := EuclideanSpace ℝ (Fin (moduliDim g n))) (F₃ := ℝ)
      (E₃ := Bundle.Trivial (irreducibleModuli g n d) ℝ) (hZ i) hW) m
    simp only [Bundle.contMDiffAt_totalSpace] at h1
    exact h1.2
  · refine ContMDiffAt.congr_of_eventuallyEq (((curvatureForm_laws Q).2.2 Y (Z i) hY (hZ i)
      m₀).mul (contMDiffAt_const (c := (ampleMultiple n d : ℝ)⁻¹)))
      (.of_forall fun m => ((hγ m (Z i m) (Y m)).symm.trans
        (hitchinForm_eq Q m _ _)).trans (div_eq_mul_inv _ _))
  · by_contra h0
    let L : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ := γ.inner m₀ v
    have h1 : ∀ w, L w = 0 := fun w => by
      rw [← (EuclideanSpace.basisFun (Fin (moduliDim g n)) ℝ).sum_repr w, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, EuclideanSpace.basisFun_apply]
      exact (congrArg _ ((congrArg L (hZe i).symm).trans
        ((γ.symm m₀ _ _).trans (hv i)))).trans (smul_zero _)
    exact (γ.pos m₀ v h0).ne' (h1 v)

/-- The part of type `(1, 0)` of the covariant derivative along a smooth vector field is the
restriction to the sections of a derivation of the smooth functions on the circle bundle. -/
theorem exists_derivation {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h}
    (hJ : HasKahlerMetric Q h hh)
    {Y : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hY : letI := Q.charted; letI := Q.isManifold;
      ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)).tangent ∞
        fun m => (⟨m, Y m⟩ : TangentBundle (𝓡 (moduliDim g n)) (irreducibleModuli g n d)))
    (k : ℕ+) :
    ∃ D : (Q.CircleBundle → ℂ) → Q.CircleBundle → ℂ,
      (∀ φ ψ, ContMDiff (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞ φ →
        ContMDiff (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞ ψ →
          ContMDiff (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞ (D φ) ∧ D (φ + ψ) = D φ + D ψ ∧
            D (φ * ψ) = D φ * ψ + φ * D ψ) ∧
      (∀ f, Q.IsSmoothFunction f → D (fun p => f (Q.projIrr p)) = fun p =>
        partOneZero (Q.complexStructure h hh (Q.projIrr p))
          (fun Z => Q.dFunction f (Q.projIrr p) Z) (Y (Q.projIrr p))) ∧
      ∀ s ∈ Q.smoothSections k, D s ∈ Q.smoothSections k ∧
        D s = fun p => partOneZero (Q.complexStructure h hh (Q.projIrr p)) (Q.covAlong k s p)
          (Y (Q.projIrr p)) := by
  let := Q.charted
  let := Q.isManifold
  obtain ⟨W, hW, hWY⟩ := exists_horizontalField Q hY
  obtain ⟨W', hW', hWY'⟩ := exists_horizontalField Q (hJ.contMDiff hY)
  let D : (Q.CircleBundle → ℂ) → Q.CircleBundle → ℂ := fun φ p =>
    (FurtherTheory.Faithful.fieldDeriv W φ p -
    Complex.I * FurtherTheory.Faithful.fieldDeriv W' φ p) / 2
  have hs : ∀ s ∈ Q.smoothSections k, D s = fun p =>
      partOneZero (Q.complexStructure h hh (Q.projIrr p)) (Q.covAlong k s p)
        (Y (Q.projIrr p)) := fun s hs => funext fun p => by
    rw [partOneZero, ← (hWY p).1, covAlong_dproj Q hs, (hWY p).1, ← (hWY' p).1,
      covAlong_dproj Q hs]
    simp only [QuantumModuli.cov, covDeriv, (hWY p).2, (hWY' p).2, mul_zero, Complex.ofReal_zero,
      zero_mul, add_zero]
    rfl
  have hD : ∀ φ, ContMDiff (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞ φ →
      ContMDiff (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞ (D φ) := fun φ hφ => by
    have h1 := (FurtherTheory.Faithful.contMDiff_fieldDeriv hφ hW).sub
      ((ContinuousLinearMap.mul ℝ ℂ Complex.I).contMDiff.comp
        (FurtherTheory.Faithful.contMDiff_fieldDeriv hφ hW'))
    exact (ContinuousLinearMap.mul ℝ ℂ 2⁻¹).contMDiff.comp h1 |>.congr fun p =>
      div_eq_inv_mul _ _
  refine ⟨D, fun φ ψ hφ hψ => ⟨hD φ hφ, funext fun p => ?_, funext fun p => ?_⟩,
    fun f hf => funext fun p => ?_, fun s hs' => ⟨⟨hD s hs'.1, ?_⟩, hs s hs'⟩⟩
  · have h1 := FurtherTheory.Faithful.fieldDeriv_add W (hφ.mdifferentiableAt (by simp) (x := p))
      (hψ.mdifferentiableAt (by simp))
    have h2 := FurtherTheory.Faithful.fieldDeriv_add W' (hφ.mdifferentiableAt (by simp) (x := p))
      (hψ.mdifferentiableAt (by simp))
    change (FurtherTheory.Faithful.fieldDeriv W (fun y => φ y + ψ y) p -
      Complex.I * FurtherTheory.Faithful.fieldDeriv W' (fun y => φ y + ψ y) p) / 2 = _
    rw [h1, h2]
    simp only [Pi.add_apply, D]
    ring
  · have h1 := FurtherTheory.Faithful.fieldDeriv_mul W (hφ.mdifferentiableAt (by simp) (x := p))
      (hψ.mdifferentiableAt (by simp))
    have h2 := FurtherTheory.Faithful.fieldDeriv_mul W' (hφ.mdifferentiableAt (by simp) (x := p))
      (hψ.mdifferentiableAt (by simp))
    change (FurtherTheory.Faithful.fieldDeriv W (fun y => φ y * ψ y) p -
      Complex.I * FurtherTheory.Faithful.fieldDeriv W' (fun y => φ y * ψ y) p) / 2 = _
    rw [h1, h2]
    simp only [Pi.add_apply, Pi.mul_apply, D]
    ring
  · have hπ : ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) ∞ Q.projIrr := Q.contMDiff_proj
    have h1 := (Complex.ofRealCLM.hasMFDerivAt.comp p
      ((hf.mdifferentiableAt (by simp) (x := Q.projIrr p)).hasMFDerivAt.comp p
        (hπ.mdifferentiableAt (by simp)).hasMFDerivAt)).mfderiv
    have h2 : ∀ v, (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ)
        (fun p => (f (Q.projIrr p) : ℂ)) p v) : ℂ) =
          Q.dFunction f (Q.projIrr p) (Q.dproj p v) := fun v =>
      congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] ℂ => L v) h1
    have h3 := h2 (W p)
    have h4 := h2 (W' p)
    rw [(hWY p).1] at h3
    rw [(hWY' p).1] at h4
    rw [partOneZero, ← h3, ← h4]
    rfl
  · rw [hs s hs']
    have h1 := covAlong_mem_smoothSections Q hs' hY
    have h2 := covAlong_mem_smoothSections Q hs' (hJ.contMDiff hY)
    have h3 := Submodule.smul_mem _ (2⁻¹ : ℂ) (sub_mem h1 (Submodule.smul_mem _ Complex.I h2))
    exact fun c p q hpq => by simpa [partOneZero, div_eq_inv_mul] using h3.2 c p q hpq

/-- Hitchin's operator at a section that vanishes at a point with its derivative of type `(1, 0)`
sees only the second order term. -/
theorem hitchinOperatorValue_of_eq_zero {M E P ι : Type*} [Fintype ι] {J : M → E → E}
    {div : (M → E) → M → ℝ} {proj : P → M} {D : (P → ℂ) → P → E → ℂ} {K N : ℕ} {X : ι → M → E}
    {dF : M → E → ℝ} {f : M → ℂ} {s : P → ℂ} {p : P} (h0 : s p = 0)
    (h1 : ∀ r, partOneZero (J (proj p)) (D s p) (X r (proj p)) = 0) :
    hitchinOperatorValue J div proj D K N X dF f s p = 1 / (2 * (K + N)) * ∑ r,
      partOneZero (J (proj p)) (D (fun q => partOneZero (J (proj q)) (D s q) (X r (proj q))) p)
        (X r (proj p)) := by
  simp [hitchinOperatorValue, h0, h1]

/-- In real terms the contraction of the tensor `∑ X_r ⊗ X_r` with the form `η` is
`∑ (η(X_r, Z) X_r - η(J X_r, Z) J X_r)`. -/
theorem isContractionOfSquares_iff {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]
    {η : E → E → ℝ} {J J' : E → E} {X : ι → E} : IsContractionOfSquares η J J' X ↔
      ∀ Z, J' Z = ∑ r, (η (X r) Z • X r - η (J (X r)) Z • J (X r)) := by
  simp [IsContractionOfSquares, complexLinearForm, sub_eq_add_neg]

/-- The value that the symbol uses is that of the tensor `∑ X_r ⊗ X_r` with `J' = G η` at `Ω(Z, ·)`,
where `Ω` is the multiple by `-a` of the form `η` of the contraction. -/
theorem hitchinTensorValue_eq_sum {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]
    {Ω : E → E → ℝ} (hl : ∀ Y, IsLinearMap ℝ fun X => Ω X Y) (hΩ : ∀ X Y, Ω X Y = -Ω Y X)
    {J J' : E → E} (hJ : ∀ X, J (J X) = -X) (hΩJ : ∀ X Y, Ω (J X) (J Y) = Ω X Y) {X : ι → E} {a : ℝ}
    (h : IsContractionOfSquares (fun X Y => Ω Y X / a) J J' X) (Z : E) :
    hitchinTensorValue Ω J J' Z =
      -2 / a * ∑ r, partOneZero J (fun Y => (Ω Z Y : ℂ)) (X r) ^ 2 := by
  have h1 : ∀ Y, Ω (J' Z) Y =
      ∑ r, (Ω Z (X r) / a * Ω (X r) Y - Ω Z (J (X r)) / a * Ω (J (X r)) Y) :=
    fun Y => by
    have h2 : ∀ Y, Ω (J' Z) Y = (hl Y).mk' _ (J' Z) := fun _ => rfl
    rw [h2, isContractionOfSquares_iff.1 h Z, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_sub, map_smul, map_smul]
    rfl
  have h2 : ∀ r, Ω (X r) (J Z) = Ω Z (J (X r)) := fun r => by
    rw [hΩ, ← hΩJ, hJ, (hl _).map_neg, neg_neg]
  rw [hitchinTensorValue, h1, h1, Finset.mul_sum]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hΩJ, h2, hΩ (X r) Z, hΩ (J (X r)) Z, partOneZero]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- A function of the base times a smooth section is one. -/
theorem ofReal_mul_mem_smoothSections {k : ℕ+} {f : irreducibleModuli g n d → ℝ}
    (hf : Q.IsSmoothFunction f) {s : Q.CircleBundle → ℂ} (hs : s ∈ Q.smoothSections k) :
    (fun q => (f (Q.projIrr q) : ℂ)) * s ∈ Q.smoothSections k := by
  let := Q.charted
  have hπ : ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) ∞ Q.projIrr := Q.contMDiff_proj
  refine ⟨contDiff_mul.contMDiff.comp
    ((Complex.ofRealCLM.contMDiff.comp (hf.comp hπ)).prodMk_space hs.1), fun c p q hpq => ?_⟩
  have h1 : Q.projIrr q = Q.projIrr p := Subtype.ext ((Q.proj_eq_iff p.1 q.1).2 ⟨c, hpq⟩).symm
  simp only [Pi.mul_apply, h1, mul_assoc, hs.2 c p q hpq]

/-- **Hitchin's formula has the second order part that the fields ask for elsewhere**: of order two,
with `-(ω(J'X, X) + √-1 ω(J'X, JX)) / 4(k + l)` at `ω(X, ·)`, where `l = gcd(n, d)`. -/
theorem hasSymbol_of_hasExplicitFormula {k : ℕ+}
    {u : Q.OperatorFamily} (h : Q.HasExplicitFormula k u) :
    HasSymbol Q k u := by
  let := Q.charted
  have hπ : ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) ∞ Q.projIrr := Q.contMDiff_proj
  intro c hc t
  obtain ⟨γ, F, κ, hκ, hF, h⟩ := h
  have hγ : HasKahlerMetric Q (c t) (hc.1 t) :=
    ⟨γ (c t), fun m X Y => ((hF _ (hc.1 t)).2.2.2 m X Y).1⟩
  obtain ⟨R, X, φ, hX, hJ, -, h⟩ := h c hc t
  choose D hD hDf hDs using fun r => exists_derivation Q hγ (hX r) k
  have hsm : ∀ f, Q.IsSmoothFunction f →
      ContMDiff (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞ fun q => (f (Q.projIrr q) : ℂ) := fun f hf =>
    Complex.ofRealCLM.contMDiff.comp (hf.comp hπ)
  -- the value at a section of which the derivatives vanish
  have hu : ∀ s ∈ Q.smoothSections k, ∀ p, s p = 0 → (∀ r, D r s p = 0) →
      u (c t) (markingVelocity c t) s p =
        1 / (2 * ((κ : ℂ) + n)) * ∑ r, D r (D r s) p := fun s hs p h0 h1 => by
    rw [h s hs p, hitchinOperatorValue_of_eq_zero h0 fun r => by
      rw [← congrFun (hDs r s hs).2 p]; exact h1 r]
    refine congrArg _ (Finset.sum_congr rfl fun r _ => ?_)
    rw [(hDs r _ (hDs r s hs).1).2, (hDs r s hs).2]
  -- the derivative of a product with a function of the base
  have hm : ∀ r f, Q.IsSmoothFunction f → ∀ s ∈ Q.smoothSections k, ∀ p,
      D r ((fun q => (f (Q.projIrr q) : ℂ)) * s) p =
        D r (fun q => (f (Q.projIrr q) : ℂ)) p * s p + f (Q.projIrr p) * D r s p :=
    fun r f hf s hs p => congrFun (hD r _ _ (hsm f hf) hs.1).2.2 p
  -- the second derivative of such a product at a zero of the function
  have hmm : ∀ r f, Q.IsSmoothFunction f → ∀ s ∈ Q.smoothSections k, ∀ p, f (Q.projIrr p) = 0 →
      D r (D r ((fun q => (f (Q.projIrr q) : ℂ)) * s)) p =
        D r (D r fun q => (f (Q.projIrr q) : ℂ)) p * s p +
          2 * D r (fun q => (f (Q.projIrr q) : ℂ)) p * D r s p := fun r f hf s hs p h0 => by
    have h1 := hD r _ s (hsm f hf) hs.1
    have h2 := hD r _ (D r s) (hsm f hf) (hD r s s hs.1 hs.1).1
    have h3 := hD r _ s h1.1 hs.1
    have h4 := hD r (D r (fun q => (f (Q.projIrr q) : ℂ)) * s)
      ((fun q => (f (Q.projIrr q) : ℂ)) * D r s)
      (contDiff_mul.contMDiff.comp (h1.1.prodMk_space hs.1))
      (contDiff_mul.contMDiff.comp ((hsm f hf).prodMk_space (hD r s s hs.1 hs.1).1))
    rw [h1.2.2, h4.2.1, h3.2.2, h2.2.2]
    simp only [Pi.add_apply, Pi.mul_apply, h0]
    push_cast
    ring
  refine ⟨fun s hs a b e ha hb he p ha0 hb0 he0 => ?_, fun s hs f hf p Z h0 hZ => ?_⟩
  · have hes := ofReal_mul_mem_smoothSections Q he hs
    have hbes := ofReal_mul_mem_smoothSections Q hb hes
    have h1 : (fun q => ((a (Q.projIrr q) * b (Q.projIrr q) * e (Q.projIrr q) : ℝ) : ℂ) * s q) =
        (fun q => (a (Q.projIrr q) : ℂ)) * ((fun q => (b (Q.projIrr q) : ℂ)) *
          ((fun q => (e (Q.projIrr q) : ℂ)) * s)) := funext fun q => by
      simp only [Pi.mul_apply]
      push_cast
      ring
    have h2 : ∀ r, D r ((fun q => (b (Q.projIrr q) : ℂ)) *
        ((fun q => (e (Q.projIrr q) : ℂ)) * s)) p = 0 := fun r => by
      rw [hm r b hb _ hes, Pi.mul_apply, he0, hb0]
      simp
    beta_reduce
    rw [h1, hu _ (ofReal_mul_mem_smoothSections Q ha hbes) p (by simp [ha0]) fun r => by
      rw [hm r a ha _ hbes, h2, ha0]
      simp [hb0]]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ => ?_)
    rw [hmm r a ha _ hbes p ha0, h2]
    simp [hb0]
  · have hfs := ofReal_mul_mem_smoothSections Q hf hs
    have h1 : (fun q => ((f (Q.projIrr q) ^ 2 : ℝ) : ℂ) * s q) =
        (fun q => (f (Q.projIrr q) : ℂ)) * ((fun q => (f (Q.projIrr q) : ℂ)) * s) :=
      funext fun q => by
        simp only [Pi.mul_apply]
        push_cast
        ring
    beta_reduce
    rw [h1, hu _ (ofReal_mul_mem_smoothSections Q hf hfs) p (by simp [h0]) fun r => by
      rw [hm r f hf _ hfs, h0]
      simp [h0]]
    have h2 : ∀ r, D r (D r ((fun q => (f (Q.projIrr q) : ℂ)) *
        ((fun q => (f (Q.projIrr q) : ℂ)) * s))) p =
          2 * D r (fun q => (f (Q.projIrr q) : ℂ)) p ^ 2 * s p := fun r => by
      rw [hmm r f hf _ hfs p h0, hm r f hf _ hs, h0]
      simp only [Pi.mul_apply, h0]
      push_cast
      ring
    have h3 : ∀ r, D r (fun q => (f (Q.projIrr q) : ℂ)) p =
        partOneZero (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p))
          (fun Y => (Q.curvatureForm (Q.projIrr p) Z Y : ℂ)) (X r (Q.projIrr p)) := fun r => by
      simp only [hZ]
      exact congrFun (hDf r f hf) p
    obtain ⟨hl, hΩ, -⟩ := curvatureForm_laws Q
    have h4 := hitchinTensorValue_eq_sum (hl (Q.projIrr p)) (hΩ _)
      (J := Q.complexStructure (c t) (hc.1 t) (Q.projIrr p))
      (fun X => (Q.complexStructureData (c t) (hc.1 t) _).2.1 X) (hγ.curvatureForm_eq _)
      (funext₂ (hitchinForm_eq Q (Q.projIrr p)) ▸ hJ (Q.projIrr p)) Z
    rcases hκ.eq_or (Q.projIrr p) with rfl | h0
    swap
    · simp [h2, h3, hitchinSymbolValue, h4, h0, partOneZero]
    have h5 : (n : ℂ) = ampleMultiple n d * Nat.gcd n d.val :=
      mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_left n d.val)).symm
    have h6 : (ampleMultiple n d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (ampleMultiple_ne_zero Q)
    have h7 : ((k : ℕ) : ℂ) + (Nat.gcd n d.val : ℕ) ≠ 0 :=
      mod_cast (Nat.add_pos_left k.pos _).ne'
    simp only [h2, h3, hitchinSymbolValue, h4, ← Finset.sum_mul, ← Finset.mul_sum]
    push_cast
    rw [h5]
    field_simp

variable {Q} in
/-- Hitchin's connection has in all cases the symbol of Hitchin's operators. -/
theorem _root_.QuantumRep.SUn.QuantumModuli.IsProjectiveHitchinConnection.symbol {k : ℕ+}
    {u : Q.OperatorFamily} (hu : Q.IsProjectiveHitchinConnection k u) :
    HasSymbol Q k u := by
  by_cases hM : HasSmoothModuli g n d
  · exact hasSymbol_of_hasExplicitFormula Q (hu.formula hM)
  · exact hu.hasSymbol hM

/-- **The second order part of Hitchin's connection**: where the moduli space is a manifold, the
covariant derivative of the fixed section `f² s` along a path is at a zero of `f` minus the symbol
of his formula times `s`. -/
theorem covDerivAlong_sq_mul (hM : HasSmoothModuli g n d) {k : ℕ+} {u : Q.OperatorFamily}
    (hu : Q.IsHitchinOperator k u) {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : IsSmoothMarkingCurve c) (t : ℝ) {s : Q.CircleBundle → ℂ} (hs : s ∈ Q.smoothSections k)
    {f : irreducibleModuli g n d → ℝ} (hf : Q.IsSmoothFunction f) {p : Q.CircleBundle}
    {X : EuclideanSpace ℝ (Fin (moduliDim g n))} (hfp : f (Q.projIrr p) = 0)
    (hX : ∀ Y, Q.curvatureForm (Q.projIrr p) X Y = Q.dFunction f (Q.projIrr p) Y) :
    covDerivAlong markingVelocity u c (fun _ q => (f (Q.projIrr q) ^ 2 : ℝ) * s q) t p =
      -(hitchinSymbolValue (Q.curvatureForm (Q.projIrr p))
        (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p))
        (Q.complexStructureVariation c hc t (Q.projIrr p)) k (Nat.gcd n d.val) X * s p) := by
  have h := (hasSymbol_of_hasExplicitFormula Q (hu.formula hM) c hc t).2 s hs f hf p X hfp hX
  beta_reduce at h
  rw [covDerivAlong, deriv_const, h, zero_sub]

/-- **The trivial connection is not Hitchin's** if along some path the variation `J'` of the complex
structure is not zero, with `ω(J'X, X) ≠ 0` below a point at which some section does not vanish. -/
theorem not_isProjectiveHitchinConnection_zero {k : ℕ+}
    {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c) (t : ℝ)
    {s : Q.CircleBundle → ℂ} (hs : s ∈ Q.smoothSections k) {p : Q.CircleBundle} (hp : s p ≠ 0)
    {X : EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hX : Q.curvatureForm (Q.projIrr p)
      (Q.complexStructureVariation c hc t (Q.projIrr p) X) X ≠ 0) :
    ¬ Q.IsProjectiveHitchinConnection k fun _ _ => 0 := by
  intro h
  let := Q.charted
  let := Q.isManifold
  have : T2Space (SpecialUnitaryModuli g n d) := FurtherTheory.Faithful.t2Space_moduli
  let α : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ :=
    (2 * π) • (Q.symplecticForm (Q.projIrr p) X :
      EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ)
  obtain ⟨φ, hφ⟩ := Manifold.exists_contMDiffMap_mfderiv_eq (Q.projIrr p) α
  have h1 := (h.symbol c hc t).2 s hs (fun m => φ m - φ (Q.projIrr p))
    (φ.contMDiff.sub contMDiff_const) p X (sub_self _) fun Y => by
      have h2 := ((φ.contMDiff.mdifferentiableAt (by simp) (x := Q.projIrr p)).hasMFDerivAt.sub
        (hasMFDerivAt_const (φ (Q.projIrr p)) _)).mfderiv.trans ((sub_zero _).trans hφ)
      exact (congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ => L Y) h2).symm
  have h2 : hitchinTensorValue (Q.curvatureForm (Q.projIrr p))
      (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p))
      (Q.complexStructureVariation c hc t (Q.projIrr p)) X = 0 := by
    have h3 : ((k : ℕ) : ℂ) + (Nat.gcd n d.val : ℕ) ≠ 0 :=
      mod_cast (Nat.add_pos_left k.pos _).ne'
    simpa [hitchinSymbolValue, hp, h3] using h1
  exact hX (by simpa [hitchinTensorValue] using congrArg Complex.re h2)

/-- The metric of the moduli space at a point of Teichmüller space in an instance of Hitchin's
formula. -/
def formulaMetric {k : ℕ+} {u} (hu : Q.HasExplicitFormula k u)
    (h : SurfaceGroupExtension g →* SL(2, ℝ)) (m : irreducibleModuli g n d)
    (X Y : EuclideanSpace ℝ (Fin (moduliDim g n))) : ℝ :=
  letI := Q.charted
  letI := Q.isManifold
  (hu.choose h).inner m X Y

/-- **The metrics in the formula of the connection** do not depend on a choice, nor on the level or
the operators. -/
theorem isProjectiveHitchinConnection_metric_unique (hM : HasSmoothModuli g n d) {k l : ℕ+} {u v}
    (hu : Q.IsProjectiveHitchinConnection k u) (hv : Q.IsProjectiveHitchinConnection l v)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) :
    formulaMetric Q (hu.formula hM) h = formulaMetric Q (hv.formula hM) h := by
  have hJ : ∀ {k : ℕ+} {u} (hu : Q.HasExplicitFormula k u) m X Y,
      formulaMetric Q hu h m X Y = Q.hitchinForm m X (-Q.complexStructure h hh m Y) := by
    intro k u hu m X Y
    obtain ⟨F, -, -, hF, -⟩ := hu.choose_spec
    have h1 := ((hF h hh).2.2.2 m X (-Q.complexStructure h hh m Y)).1
    have h2 : Q.complexStructure h hh m (-Q.complexStructure h hh m Y) = Y :=
      (map_neg (Q.J h hh m) _).trans
        ((congrArg Neg.neg ((Q.complexStructureData h hh m).2.1 Y)).trans (neg_neg Y))
    exact (congrArg (formulaMetric Q hu h m X) h2).symm.trans h1.symm
  funext m X Y
  rw [hJ, hJ]

/-! ### The prequantised plane -/

/-- The connection form `dt - π (x dy - y dx)` of the circle bundle over the plane, in the
angle. -/
def planeForm : Π p : ℂ × ℝ, TangentSpace 𝓘(ℝ, ℂ × ℝ) p →L[ℝ] ℝ :=
  fun p => ContinuousLinearMap.snd ℝ ℂ ℝ -
    π • ((p.1.re • Complex.imCLM - p.1.im • Complex.reCLM).comp (ContinuousLinearMap.fst ℝ ℂ ℝ))

/-- The Gaussian `exp(a|z|² - ikt)` over the plane. -/
def planeSection (k : ℕ) (a : ℝ) (p : ℂ × ℝ) : ℂ :=
  Complex.exp ((a * (p.1.re * p.1.re + p.1.im * p.1.im) : ℝ) - ((k : ℝ) * p.2 : ℝ) * Complex.I)

/-- The curvature is `-2π dx ∧ dy`: the prequantum bundle of the area form. -/
theorem planeForm_curvature :
    deriv (fun x : ℝ => (planeForm ((x : ℂ), 0) (Complex.I, 0) : ℝ)) 0 -
      deriv (fun y : ℝ => (planeForm ((y : ℂ) * Complex.I, 0) ((1 : ℂ), 0) : ℝ)) 0 = -(2 * π) := by
  have h1 : (fun x : ℝ => (planeForm ((x : ℂ), 0) (Complex.I, 0) : ℝ)) = fun x => -π * x := by
    funext x
    change (0 : ℝ) - π * (((x : ℂ)).re * Complex.I.im - ((x : ℂ)).im * Complex.I.re) = _
    simp
  have h2 : (fun y : ℝ => (planeForm ((y : ℂ) * Complex.I, 0) ((1 : ℂ), 0) : ℝ)) =
      fun y => π * y := by
    funext y
    change (0 : ℝ) - π * (((y : ℂ) * Complex.I).re * (1 : ℂ).im -
      ((y : ℂ) * Complex.I).im * (1 : ℂ).re) = _
    simp
  rw [h1, h2, deriv_const_mul_field, deriv_const_mul_field, deriv_id'']
  ring

theorem covDeriv_planeSection (k : ℕ) (a : ℝ) (p v : ℂ × ℝ) :
    covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k (planeSection k a) p v =
      ((2 * a * (p.1.re * v.1.re + p.1.im * v.1.im) : ℝ) -
        ((k : ℝ) * π * (p.1.re * v.1.im - p.1.im * v.1.re) : ℝ) * Complex.I) *
        planeSection k a p := by
  have hx := Complex.reCLM.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (E := ℂ) (F := ℝ) (p := p))
  have hy := Complex.imCLM.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (E := ℂ) (F := ℝ) (p := p))
  have h1 := Complex.ofRealCLM.hasFDerivAt.comp p (((hx.mul hx).add (hy.mul hy)).const_mul a)
  have h2 := (Complex.ofRealCLM.hasFDerivAt.comp p
    ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℂ) (F := ℝ) (p := p)).const_mul (k : ℝ))).mul_const Complex.I
  have h := (h1.sub h2).cexp
  have e : planeSection k a = fun x : ℂ × ℝ => Complex.exp
      ((a * (x.1.re * x.1.re + x.1.im * x.1.im) : ℝ) - ((k : ℝ) * x.2 : ℝ) * Complex.I) := rfl
  have hθ : (planeForm p v : ℝ) = v.2 - π * (p.1.re * v.1.im - p.1.im * v.1.re) := rfl
  have h' : HasFDerivAt (planeSection k a) _ p := e ▸ h
  have hd : fderiv ℝ (planeSection k a) p v =
      (((2 * a * (p.1.re * v.1.re + p.1.im * v.1.im) : ℝ) : ℂ) -
        ((k : ℝ) * v.2 : ℝ) * Complex.I) * planeSection k a p := by
    rw [h'.fderiv]
    simp [planeSection]
    ring
  simp only [covDeriv, mfderiv_eq_fderiv]
  change (fderiv ℝ (planeSection k a) p v : ℂ) +
    ((k : ℕ) * (planeForm p v : ℝ) : ℝ) * Complex.I * planeSection k a p = _
  rw [hd, hθ]
  push_cast
  ring

/-- The decaying Gaussian is a holomorphic section of the `k`-th power. -/
theorem isComplexLinearOver_planeSection (k : ℕ) (p : ℂ × ℝ) :
    IsComplexLinearOver Prod.fst (fun z : ℂ => Complex.I * z)
      (covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k (planeSection k (-(π * k / 2))) p) := by
  intro v w h
  rw [covDeriv_planeSection, covDeriv_planeSection, ← mul_assoc]
  congr 1
  apply Complex.ext <;> simp only [h, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring

/-- So it is holomorphic as a section, and not antiholomorphic. -/
theorem isHolomorphicSectionAt_planeSection :
    IsHolomorphicSectionAt 𝓘(ℝ, ℂ × ℝ) planeForm 1 Prod.fst (fun z : ℂ => Complex.I * z)
      (planeSection 1 (-(π * (1 : ℕ) / 2))) ((1 : ℂ), 0) :=
  isComplexLinearOver_planeSection 1 _

/-- The growing Gaussian is not: the curvature is positive. -/
theorem not_isComplexLinearOver_planeSection :
    ¬ IsComplexLinearOver Prod.fst (fun z : ℂ => Complex.I * z)
      (covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm 1 (planeSection 1 (π / 2)) ((1 : ℂ), 0)) := by
  intro h
  have e := h ((1 : ℂ), 0) (Complex.I, 0) (mul_one _).symm
  rw [covDeriv_planeSection, covDeriv_planeSection, ← mul_assoc] at e
  have e' := mul_right_cancel₀ (b := planeSection 1 (π / 2) ((1 : ℂ), 0)) (Complex.exp_ne_zero _) e
  have := congrArg Complex.im e'
  simp at this
  linarith [Real.pi_pos]

/-- The area form of the plane. -/
def planeArea (A B : ℂ) : ℝ :=
  A.re * B.im - A.im * B.re

/-- The curvature form `2π dx ∧ dy` of the prequantised plane. -/
def planeCurvature (A B : ℂ) : ℝ :=
  angularForm planeArea A B

/-- `-√-1 / 2π` is the vector `X` with `df = ω(X, ·)` for `f = x`. -/
theorem planeCurvature_negI (Y : ℂ) : planeCurvature (⟨0, -(1 / (2 * π))⟩ : ℂ) Y = Y.re := by
  simp [planeCurvature, angularForm, planeArea]
  field_simp

/-- The symbol at `f = x` for the shear `J' z = -conj z` of the complex structure of the
plane. -/
theorem hitchinSymbolValue_plane (k l : ℕ) :
    hitchinSymbolValue planeCurvature (fun z : ℂ => Complex.I * z) (fun z => -(starRingEnd ℂ z))
      k l (⟨0, -(1 / (2 * π))⟩ : ℂ) = -Complex.I / (8 * π * ((k : ℂ) + l)) := by
  simp [hitchinSymbolValue, hitchinTensorValue, planeCurvature, angularForm, planeArea]
  field_simp
  ring

/-- With twice this symbol as the coefficient of the second holomorphic derivative, `π²k² z̄²`
times the Gaussian is the variation of the Gaussian under the shear: Hitchin's equation holds on
the plane, where the shift of the level is zero. -/
theorem satisfiesDeformationEquation_planeSection (k : ℕ) (hk : k ≠ 0) (p : ℂ × ℝ) :
    SatisfiesDeformationEquation Prod.fst (fun z : ℂ => Complex.I * z)
      (fun z => -(starRingEnd ℂ z))
      (covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k (planeSection k (-(π * k / 2))) p)
      (covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k
        (fun q => 2 * hitchinSymbolValue planeCurvature (fun z : ℂ => Complex.I * z)
            (fun z => -(starRingEnd ℂ z)) k 0 (⟨0, -(1 / (2 * π))⟩ : ℂ) *
          ((π * k : ℝ) * starRingEnd ℂ q.1) ^ 2 * planeSection k (-(π * k / 2)) q) p) := by
  intro w w' w'' h1 h2
  rw [hitchinSymbolValue_plane]
  set C : ℂ := 2 * (-Complex.I / (8 * π * ((k : ℂ) + (0 : ℕ)))) * ((π * k : ℝ) : ℂ) ^ 2 with hC
  have hz := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp p
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℂ) (F := ℝ) (p := p))
  have hpoly := ((hz.mul hz).const_mul C)
  have hds : DifferentiableAt ℝ (planeSection k (-(π * k / 2))) p := by
    unfold planeSection
    fun_prop
  have hfun : (fun q : ℂ × ℝ => 2 * (-Complex.I / (8 * π * ((k : ℂ) + (0 : ℕ)))) *
      ((π * k : ℝ) * starRingEnd ℂ q.1) ^ 2 * planeSection k (-(π * k / 2)) q) =
      (fun q : ℂ × ℝ => C * (starRingEnd ℂ q.1 * starRingEnd ℂ q.1)) *
        planeSection k (-(π * k / 2)) := by
    funext q
    simp only [Pi.mul_apply, hC]
    ring
  have hus : ∀ v : ℂ × ℝ, covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k
      ((fun q : ℂ × ℝ => C * (starRingEnd ℂ q.1 * starRingEnd ℂ q.1)) *
        planeSection k (-(π * k / 2))) p v =
      C * (2 * (starRingEnd ℂ p.1 * starRingEnd ℂ v.1)) * planeSection k (-(π * k / 2)) p +
        C * (starRingEnd ℂ p.1 * starRingEnd ℂ p.1) *
          covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k (planeSection k (-(π * k / 2))) p v := by
    intro v
    have e := covDeriv_mul planeForm 0 k hpoly.differentiableAt.mdifferentiableAt
      hds.mdifferentiableAt v
    rw [zero_add] at e
    refine e.trans ?_
    have hd : fderiv ℝ (fun q : ℂ × ℝ => C * (starRingEnd ℂ q.1 * starRingEnd ℂ q.1)) p v =
        C * (2 * (starRingEnd ℂ p.1 * starRingEnd ℂ v.1)) := by
      have h' : HasFDerivAt (fun q : ℂ × ℝ => C * (starRingEnd ℂ q.1 * starRingEnd ℂ q.1)) _ p :=
        hpoly
      rw [h'.fderiv]
      simp
      ring
    have hc0 : covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm 0
        (fun q : ℂ × ℝ => C * (starRingEnd ℂ q.1 * starRingEnd ℂ q.1)) p v =
        C * (2 * (starRingEnd ℂ p.1 * starRingEnd ℂ v.1)) := by
      simp only [covDeriv, mfderiv_eq_fderiv, Nat.cast_zero, zero_mul, Complex.ofReal_zero,
        add_zero]
      exact hd
    exact congrArg (fun z => z * planeSection k (-(π * k / 2)) p +
      C * (starRingEnd ℂ p.1 * starRingEnd ℂ p.1) *
        covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k (planeSection k (-(π * k / 2))) p v) hc0
  have key : ∀ v : ℂ × ℝ, covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k (planeSection k (-(π * k / 2))) p v =
      -((π * k : ℝ) : ℂ) * (starRingEnd ℂ p.1 * v.1) * planeSection k (-(π * k / 2)) p := by
    intro v
    rw [covDeriv_planeSection]
    congr 1
    apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.conj_re, Complex.conj_im] <;> ring
  rw [hfun, hus, hus, key, key, key, h1, h2]
  simp only [map_mul, Complex.conj_I]
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hC' : C = -Complex.I * (π * k) / 4 := by
    rw [hC]
    push_cast
    rw [add_zero]
    field_simp
    ring
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  rw [hC']
  push_cast
  linear_combination ((π : ℂ) * k * starRingEnd ℂ p.1 * starRingEnd ℂ w.1 *
    planeSection k (-(π * k / 2)) p) * hI

/-- The equation pins the terms of lower order too: next to an operator that solves it, one with
a further multiple of `z̄` times the Gaussian does not. -/
theorem not_satisfiesDeformationEquation_planeSection_add (k : ℕ) (p : ℂ × ℝ) {a : ℂ} (ha : a ≠ 0)
    {D' : ℂ × ℝ → ℂ}
    (h : SatisfiesDeformationEquation Prod.fst (fun z : ℂ => Complex.I * z)
      (fun z => -(starRingEnd ℂ z))
      (covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k (planeSection k (-(π * k / 2))) p) D') :
    ¬ SatisfiesDeformationEquation Prod.fst (fun z : ℂ => Complex.I * z)
      (fun z => -(starRingEnd ℂ z))
      (covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k (planeSection k (-(π * k / 2))) p)
      fun v => D' v + a * covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k
        ((fun q : ℂ × ℝ => starRingEnd ℂ q.1) * planeSection k (-(π * k / 2))) p v := by
  intro h'
  have hz := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp p
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℂ) (F := ℝ) (p := p))
  have hds : DifferentiableAt ℝ (planeSection k (-(π * k / 2))) p := by
    unfold planeSection
    fun_prop
  have he : ∀ v : ℂ × ℝ, covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k
      ((fun q : ℂ × ℝ => starRingEnd ℂ q.1) * planeSection k (-(π * k / 2))) p v =
      starRingEnd ℂ v.1 * planeSection k (-(π * k / 2)) p +
        starRingEnd ℂ p.1 *
          covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k (planeSection k (-(π * k / 2))) p v := fun v => by
    have hd : HasFDerivAt (fun q : ℂ × ℝ => starRingEnd ℂ q.1) _ p := hz
    have e := covDeriv_mul planeForm 0 k hd.differentiableAt.mdifferentiableAt
      hds.mdifferentiableAt v
    rw [zero_add] at e
    refine e.trans ?_
    simp [covDeriv, mfderiv_eq_fderiv, hd.fderiv]
    exact Or.inl rfl
  have hol : covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k (planeSection k (-(π * k / 2))) p
        ((Complex.I, 0) : ℂ × ℝ) =
      Complex.I * covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k (planeSection k (-(π * k / 2))) p
        ((1, 0) : ℂ × ℝ) :=
    isComplexLinearOver_planeSection k p _ _ (by simp)
  have e := h ((1, 0) : ℂ × ℝ) (Complex.I, 0) (-1, 0) (by simp) (by simp)
  have e' := h' ((1, 0) : ℂ × ℝ) (Complex.I, 0) (-1, 0) (by simp) (by simp)
  beta_reduce at e'
  rw [he, he, hol] at e'
  simp only [Complex.conj_I, map_one] at e'
  have h0 : a * (-2 * Complex.I) * planeSection k (-(π * k / 2)) p = 0 := by
    linear_combination e' - e
  exact (mul_ne_zero (mul_ne_zero ha (by simp)) (Complex.exp_ne_zero _)) h0

/-- The derivative `∇_{∂/∂z}` of the sections of the `k`-th power over the plane. -/
def planeDz (k : ℕ) (f : ℂ × ℝ → ℂ) (p : ℂ × ℝ) : ℂ :=
  (covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k f p ((1, 0) : ℂ × ℝ) -
    Complex.I * covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k f p ((Complex.I, 0) : ℂ × ℝ)) / 2

/-- The derivative in terms of the differential and the connection form. -/
theorem planeDz_eq (k : ℕ) (f : ℂ × ℝ → ℂ) (p : ℂ × ℝ) :
    planeDz k f p = ((fderiv ℝ f p ((1, 0) : ℂ × ℝ) +
        ((k : ℝ) * (planeForm p ((1, 0) : ℂ × ℝ) : ℝ) : ℝ) * Complex.I * f p) -
      Complex.I * (fderiv ℝ f p ((Complex.I, 0) : ℂ × ℝ) +
        ((k : ℝ) * (planeForm p ((Complex.I, 0) : ℂ × ℝ) : ℝ) : ℝ) * Complex.I * f p)) / 2 := by
  simp only [planeDz, covDeriv, mfderiv_eq_fderiv]
  rfl

/-- The product rule, the levels adding. -/
theorem planeDz_mul (i j : ℕ) {G H : ℂ × ℝ → ℂ} {p : ℂ × ℝ} (hG : DifferentiableAt ℝ G p)
    (hH : DifferentiableAt ℝ H p) :
    planeDz (i + j) (G * H) p = planeDz i G p * H p + G p * planeDz j H p := by
  simp only [planeDz]
  rw [covDeriv_mul planeForm i j hG.mdifferentiableAt hH.mdifferentiableAt,
    covDeriv_mul planeForm i j hG.mdifferentiableAt hH.mdifferentiableAt]
  ring

/-- The derivative is additive. -/
theorem planeDz_add (k : ℕ) {G H : ℂ × ℝ → ℂ} {p : ℂ × ℝ} (hG : DifferentiableAt ℝ G p)
    (hH : DifferentiableAt ℝ H p) :
    planeDz k (G + H) p = planeDz k G p + planeDz k H p := by
  simp only [planeDz_eq, fderiv_add hG hH, add_apply, Pi.add_apply]
  ring

/-- The derivative of a smooth section is smooth. -/
theorem contDiff_planeDz (k : ℕ) {G : ℂ × ℝ → ℂ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (planeDz k G) := by
  have hd : ∀ v : ℂ × ℝ, ContDiff ℝ ∞ fun q => covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k G q v := by
    intro v
    have h1 : ContDiff ℝ ∞ fun q => fderiv ℝ G q v :=
      ((hG.fderiv_right (m := ∞) (by simp))).clm_apply contDiff_const
    have h2 : ContDiff ℝ ∞ fun q : ℂ × ℝ =>
        (((k : ℕ) * (v.2 - π * (q.1.re * v.1.im - q.1.im * v.1.re)) : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul (contDiff_const.sub (contDiff_const.mul
          (((Complex.reCLM.contDiff.comp contDiff_fst).mul contDiff_const).sub
            ((Complex.imCLM.contDiff.comp contDiff_fst).mul contDiff_const)))))
    simp only [covDeriv, mfderiv_eq_fderiv]
    exact h1.add ((h2.mul contDiff_const).mul hG)
  exact ((hd _).sub (contDiff_const.mul (hd _))).div_const 2

/-- On the holomorphic Gaussian it is multiplication by `-πk z̄`. -/
theorem planeDz_planeSection (k : ℕ) :
    planeDz k (planeSection k (-(π * k / 2))) =
      (fun q : ℂ × ℝ => -((π * k : ℝ) : ℂ) * starRingEnd ℂ q.1) *
        planeSection k (-(π * k / 2)) := by
  funext q
  simp only [planeDz, covDeriv_planeSection, Pi.mul_apply]
  rw [← mul_assoc, ← sub_mul, div_eq_mul_inv, mul_right_comm]
  congr 1
  apply Complex.ext <;> simp <;> ring

/-- The operator `-√-1/4πk ∇_{∂/∂z} ∇_{∂/∂z}` on the sections over the plane. -/
def planeOperator (k : ℕ) (f : ℂ × ℝ → ℂ) (p : ℂ × ℝ) : ℂ :=
  -Complex.I / (4 * π * k) * planeDz k (planeDz k f) p

/-- One local operator on the prequantised plane, whose curvature form is `-dθ`, has Hitchin's
symbol and solves his equation at the Gaussian: the sign that ties the connection to the form in
the symbol is that of the equation. -/
theorem planeOperator_symbol_and_equation (k : ℕ) (hk : k ≠ 0) :
    HasSecondOrderSymbol (Prod.fst : ℂ × ℝ → ℂ) (ContDiff ℝ ∞) {s | ContDiff ℝ ∞ s}
        (fun p f X => ∀ Y, planeCurvature X Y = fderiv ℝ f p.1 Y)
        (fun _ X => hitchinSymbolValue planeCurvature (fun z : ℂ => Complex.I * z)
          (fun z => -(starRingEnd ℂ z)) k 0 X)
        (planeOperator k) ∧
      ∀ p, SatisfiesDeformationEquation Prod.fst (fun z : ℂ => Complex.I * z)
        (fun z => -(starRingEnd ℂ z))
        (covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k (planeSection k (-(π * k / 2))) p)
        (covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k
          (planeOperator k (planeSection k (-(π * k / 2)))) p) := by
  have lift : ∀ f : ℂ → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun q : ℂ × ℝ => (f q.1 : ℂ) :=
    fun f hf => Complex.ofRealCLM.contDiff.comp (hf.comp contDiff_fst)
  have second : ∀ (G s : ℂ × ℝ → ℂ), ContDiff ℝ ∞ G → ContDiff ℝ ∞ s → ∀ p,
      planeDz k (planeDz k (G * s)) p = planeDz 0 (planeDz 0 G) p * s p +
        2 * planeDz 0 G p * planeDz k s p + G p * planeDz k (planeDz k s) p := by
    intro G s hG hs p
    have hG' := contDiff_planeDz 0 hG
    have hs' := contDiff_planeDz k hs
    have d : ∀ {H : ℂ × ℝ → ℂ}, ContDiff ℝ ∞ H → ∀ q, DifferentiableAt ℝ H q :=
      fun h q => h.differentiable (by simp) q
    have e : planeDz k (G * s) = planeDz 0 G * s + G * planeDz k s := funext fun q => by
      simpa using planeDz_mul 0 k (d hG q) (d hs q)
    rw [e, planeDz_add k (G := planeDz 0 G * s) (H := G * planeDz k s) (d (hG'.mul hs) p)
      (d (hG.mul hs') p)]
    have e1 := planeDz_mul 0 k (d hG' p) (d hs p)
    have e2 := planeDz_mul 0 k (d hG p) (d hs' p)
    rw [zero_add] at e1 e2
    rw [e1, e2]
    ring
  have prod0 : ∀ (G H : ℂ × ℝ → ℂ), ContDiff ℝ ∞ G → ContDiff ℝ ∞ H →
      planeDz 0 (G * H) = planeDz 0 G * H + G * planeDz 0 H := fun G H hG hH =>
    funext fun q => planeDz_mul 0 0 (hG.differentiable (by simp) q) (hH.differentiable (by simp) q)
  have first : ∀ (G H : ℂ × ℝ → ℂ), ContDiff ℝ ∞ G → ContDiff ℝ ∞ H → ∀ p, G p = 0 → H p = 0 →
      planeDz 0 (G * H) p = 0 ∧
        planeDz 0 (planeDz 0 (G * H)) p = 2 * planeDz 0 G p * planeDz 0 H p := by
    intro G H hG hH p hGp hHp
    have hG' := contDiff_planeDz 0 hG
    have hH' := contDiff_planeDz 0 hH
    rw [prod0 G H hG hH]
    refine ⟨by simp [hGp, hHp], ?_⟩
    rw [planeDz_add 0 (G := planeDz 0 G * H) (H := G * planeDz 0 H)
      ((hG'.mul hH).differentiable (by simp) p) ((hG.mul hH').differentiable (by simp) p),
      prod0 _ _ hG' hH, prod0 _ _ hG hH']
    simp [hGp, hHp]
    ring
  have hd : ∀ f : ℂ → ℝ, ContDiff ℝ ∞ f → ∀ p : ℂ × ℝ,
      planeDz 0 (fun q : ℂ × ℝ => (f q.1 : ℂ)) p =
        ((fderiv ℝ f p.1 1 : ℝ) - Complex.I * (fderiv ℝ f p.1 Complex.I : ℝ)) / 2 := by
    intro f hf p
    have h : HasFDerivAt (fun q : ℂ × ℝ => (f q.1 : ℂ)) _ p := Complex.ofRealCLM.hasFDerivAt.comp p
      ((hf.differentiable (by simp) p.1).hasFDerivAt.comp p hasFDerivAt_fst)
    simp [planeDz_eq, h.fderiv]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro s hs a b e ha hb he p ha0 hb0 he0
    have hab : ContDiff ℝ ∞ ((fun q : ℂ × ℝ => (a q.1 : ℂ)) * fun q => (b q.1 : ℂ)) :=
      (lift a ha).mul (lift b hb)
    have habe : ContDiff ℝ ∞
        (((fun q : ℂ × ℝ => (a q.1 : ℂ)) * fun q => (b q.1 : ℂ)) * fun q => (e q.1 : ℂ)) :=
      hab.mul (lift e he)
    have hz := (first _ _ (lift a ha) (lift b hb) p (by simp [ha0]) (by simp [hb0])).1
    obtain ⟨h1, h2⟩ := first _ _ hab (lift e he) p (by simp [ha0]) (by simp [he0])
    have heq : (fun q : ℂ × ℝ =>
        ((a (Prod.fst q) * b (Prod.fst q) * e (Prod.fst q) : ℝ) : ℂ) * s q) =
        ((fun q : ℂ × ℝ => (a q.1 : ℂ)) * (fun q => (b q.1 : ℂ)) * fun q => (e q.1 : ℂ)) * s := by
      funext q
      simp
    show planeOperator k _ p = 0
    rw [planeOperator, heq, second _ _ habe hs, h1, h2, hz]
    simp [ha0]
  · intro s hs f hf p X hf0 hX
    obtain ⟨h1, h2⟩ := first _ _ (lift f hf) (lift f hf) p (by simp [hf0]) (by simp [hf0])
    have heq : (fun q : ℂ × ℝ => ((f q.1 ^ 2 : ℝ) : ℂ) * s q) =
        ((fun q : ℂ × ℝ => (f q.1 : ℂ)) * fun q => (f q.1 : ℂ)) * s := by
      funext q
      simp [sq]
    have hff : ContDiff ℝ ∞ ((fun q : ℂ × ℝ => (f q.1 : ℂ)) * fun q => (f q.1 : ℂ)) :=
      (lift f hf).mul (lift f hf)
    show planeOperator k _ p = _
    rw [planeOperator, heq, second _ _ hff hs, h1, h2, hd f hf p,
      ← hX 1, ← hX Complex.I]
    simp only [Pi.mul_apply, hf0, Complex.ofReal_zero, zero_mul, mul_zero, add_zero]
    rw [← mul_assoc]
    congr 1
    have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    simp [hitchinSymbolValue, hitchinTensorValue, planeCurvature, angularForm, planeArea]
    field_simp
    ring_nf
    simp only [Complex.I_sq, Complex.I_pow_three]
    ring
  · intro p
    have hs : ContDiff ℝ ∞ (planeSection k (-(π * k / 2))) := by
      unfold planeSection
      exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
        (((Complex.reCLM.contDiff.comp contDiff_fst).mul
          (Complex.reCLM.contDiff.comp contDiff_fst)).add
        ((Complex.imCLM.contDiff.comp contDiff_fst).mul
          (Complex.imCLM.contDiff.comp contDiff_fst))))).sub
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)).mul
          contDiff_const)).cexp
    have hl : ContDiff ℝ ∞ fun q : ℂ × ℝ => -((π * k : ℝ) : ℂ) * starRingEnd ℂ q.1 :=
      contDiff_const.mul ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp contDiff_fst)
    have hval : planeOperator k (planeSection k (-(π * k / 2))) = fun q : ℂ × ℝ =>
        2 * hitchinSymbolValue planeCurvature (fun z : ℂ => Complex.I * z)
            (fun z => -(starRingEnd ℂ z)) k 0 (⟨0, -(1 / (2 * π))⟩ : ℂ) *
          ((π * k : ℝ) * starRingEnd ℂ q.1) ^ 2 * planeSection k (-(π * k / 2)) q := by
      funext q
      have e := planeDz_mul 0 k (hl.differentiable (by simp) q) (hs.differentiable (by simp) q)
      have h0 : planeDz 0 (fun q : ℂ × ℝ => -((π * k : ℝ) : ℂ) * starRingEnd ℂ q.1) q = 0 := by
        have h : HasFDerivAt (fun q : ℂ × ℝ => -((π * k : ℝ) : ℂ) * starRingEnd ℂ q.1) _ q :=
          ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp q
            (hasFDerivAt_fst (𝕜 := ℝ) (E := ℂ) (F := ℝ) (p := q))).const_mul _
        rw [planeDz_eq, h.fderiv]
        simp
        ring_nf
        simp only [Complex.I_sq]
        ring
      rw [zero_add] at e
      rw [planeOperator, planeDz_planeSection, e, h0, congrFun (planeDz_planeSection k) q,
        hitchinSymbolValue_plane]
      simp only [Pi.mul_apply, Nat.cast_zero, add_zero]
      ring
    rw [hval]
    exact satisfiesDeformationEquation_planeSection k hk p

/-- No other multiple of the operator with Hitchin's symbol solves the derivative of
`(1 + √-1 I)∇s = 0` of p.6, which is `√-1 I′∇¹·⁰s + 2∇⁰·¹(us) = 0`: in particular not the one
with `-2` times the symbol, which is formula (3) as printed (and not `2` times it, as the display
of p.6 without the factor `2` would have). -/
theorem not_satisfiesDeformationEquation_planeOperator_mul (k : ℕ) (hk : k ≠ 0) (p : ℂ × ℝ)
    (hp : p.1 ≠ 0) {c : ℂ} (hc : c ≠ 1) :
    ¬ SatisfiesDeformationEquation Prod.fst (fun z : ℂ => Complex.I * z)
      (fun z => -(starRingEnd ℂ z))
      (covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k (planeSection k (-(π * k / 2))) p)
      fun v => c * covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k
        (planeOperator k (planeSection k (-(π * k / 2)))) p v := by
  intro h'
  have e := (planeOperator_symbol_and_equation k hk).2 p ((1, 0) : ℂ × ℝ) (Complex.I, 0) (-1, 0)
    (by simp) (by simp)
  have e' := h' ((1, 0) : ℂ × ℝ) (Complex.I, 0) (-1, 0) (by simp) (by simp)
  beta_reduce at e'
  have hD : covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k (planeSection k (-(π * k / 2))) p
      ((-1, 0) : ℂ × ℝ) = (π * k : ℂ) * starRingEnd ℂ p.1 * planeSection k (-(π * k / 2)) p := by
    rw [covDeriv_planeSection]
    congr 1
    apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.natCast_re, Complex.natCast_im,
      Complex.one_re, Complex.one_im] <;> ring
  have h0 : (c - 1) * ((π * k : ℂ) * starRingEnd ℂ p.1 * planeSection k (-(π * k / 2)) p) = 0 := by
    rw [← hD]
    linear_combination c * e - e'
  refine mul_ne_zero (sub_ne_zero.2 hc) (mul_ne_zero (mul_ne_zero ?_ (by simpa using hp))
    (Complex.exp_ne_zero _)) h0
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) (Nat.cast_ne_zero.2 hk)

/-- The operators of Hitchin's connection have in all cases the order and the symbol of his
formula. -/
def ConnectionHasSymbol : Prop :=
  ∀ (g n : ℕ) (d : ZMod n) (Q : QuantumModuli g n d) (k : ℕ+) u,
    Q.IsProjectiveHitchinConnection k u → HasSymbol Q k u

/-- The laws of `IsProjectiveHitchinConnection` on the symbol and on holomorphic sections, read on
the prequantised plane, where the form of the symbol is `-dθ`, are met by one operator. -/
theorem isProjectiveHitchinConnection_laws_on_plane (k : ℕ+) :
    ConnectionHasSymbol ∧
    (deriv (fun x : ℝ => (planeForm ((x : ℂ), 0) (Complex.I, 0) : ℝ)) 0 -
      deriv (fun y : ℝ => (planeForm ((y : ℂ) * Complex.I, 0) ((1 : ℂ), 0) : ℝ)) 0 =
        -planeCurvature 1 Complex.I) ∧
    HasSecondOrderSymbol (Prod.fst : ℂ × ℝ → ℂ) (ContDiff ℝ ∞) {s | ContDiff ℝ ∞ s}
        (fun p f X => ∀ Y, planeCurvature X Y = fderiv ℝ f p.1 Y)
        (fun _ X => hitchinSymbolValue planeCurvature (fun z : ℂ => Complex.I * z)
          (fun z => -(starRingEnd ℂ z)) k 0 X)
        (planeOperator k) ∧
      ∀ p, SatisfiesDeformationEquation Prod.fst (fun z : ℂ => Complex.I * z)
        (fun z => -(starRingEnd ℂ z))
        (covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k (planeSection k (-(π * k / 2))) p)
        (covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k
          (planeOperator k (planeSection k (-(π * k / 2)))) p) :=
  ⟨fun _ _ _ _ _ _ h => h.symbol,
    planeForm_curvature.trans (by simp [planeCurvature, angularForm, planeArea]),
    planeOperator_symbol_and_equation k k.ne_zero⟩

/-- The symbol of `IsProjectiveHitchinConnection` is forced by its equation on the plane: the
operator with this symbol solves it, and no other multiple of it does, so neither that with the
printed `Δ_G / 2(k + n)`, which is `-2` times it, nor that of the other sign. -/
theorem isProjectiveHitchinConnection_symbol_forced_on_plane (k : ℕ+) :
    ConnectionHasSymbol ∧
    ∀ (p : ℂ × ℝ), p.1 ≠ 0 → ∀ c : ℂ, c = -2 ∨ c = -1 →
      ¬ SatisfiesDeformationEquation Prod.fst (fun z : ℂ => Complex.I * z)
        (fun z => -(starRingEnd ℂ z))
        (covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k (planeSection k (-(π * k / 2))) p)
        fun v => c * covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm k
          (planeOperator k (planeSection k (-(π * k / 2)))) p v :=
  ⟨fun _ _ _ _ _ _ h => h.symbol, fun p hp c hc =>
    not_satisfiesDeformationEquation_planeOperator_mul k k.ne_zero p hp
      (by rcases hc with rfl | rfl <;> norm_num)⟩

/-! ### Hitchin's formula on surfaces -/

section SurfaceFormula

open scoped ComplexConjugate Laplacian

/-- The part of type `(1, 0)` of a complex linear map is the map itself, and that of an antilinear
map is zero. -/
theorem partOneZero_linear {E : Type*} (J : E → E) (A : E → ℂ) (X : E) :
    (A (J X) = Complex.I * A X → partOneZero J A X = A X) ∧
      (A (J X) = -Complex.I * A X → partOneZero J A X = 0) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> rw [partOneZero, h]
  · linear_combination -(A X / 2) * Complex.I_sq
  · linear_combination (A X / 2) * Complex.I_sq

/-- On the complex line the tensor `1 ⊗ 1` has the contraction `-√-1 z̄` with the form
`-Im (x̄ y)`, and `1 ⊗ 1 + √-1 ⊗ √-1` is zero. -/
theorem isContractionOfSquares_line :
    IsContractionOfSquares (fun A B : ℂ => -(conj A * B).im) (fun z => Complex.I * z)
        (fun z => -Complex.I * conj z) (fun _ : Unit => 1) ∧
      IsContractionOfSquares (fun A B : ℂ => -(conj A * B).im) (fun z => Complex.I * z)
        (fun _ => 0) ![1, Complex.I] := by
  refine ⟨isContractionOfSquares_iff.2 fun z => ?_, isContractionOfSquares_iff.2 fun z => ?_⟩
  · apply Complex.ext <;> simp
  · apply Complex.ext <;> simp [Fin.sum_univ_two]

/-- Over the plane with the metric `|dz|²`, in the holomorphic frame in which the connection is
`d - (k/2) z̄ dz`, the formula has at the frame the value `k z̄² / 8`.  This does not depend on `n`,
because the terms with the Ricci potential `n |z|² / 2` make up for it. -/
theorem hitchinOperatorValue_plane (k n : ℕ) (hk : k + n ≠ 0) (z : ℂ) :
    hitchinOperatorValue (fun _ v => Complex.I * v) (fun _ _ => 0) id
      (fun s z v => fderiv ℝ s z v - k / 2 * conj z * v * s z) k n (fun (_ : Unit) _ => 1)
      (fun z v => n * (conj z * v).re) (fun z => Complex.I * n / 4 * conj z ^ 2) (fun _ => 1) z =
        k / 8 * conj z ^ 2 := by
  have h : ∀ (c : ℂ) v, fderiv ℝ (fun z : ℂ => c * conj z) z v = c * conj v := by
    intro c v
    have h := ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt (x := z)).const_mul c
    exact congrArg (fun l : ℂ →L[ℝ] ℂ => l v) h.fderiv
  have h' : (k : ℂ) + n ≠ 0 := by exact_mod_cast hk
  have e : ∀ z : ℂ, partOneZero (fun v => Complex.I * v)
      (fun v => fderiv ℝ (fun _ : ℂ => (1 : ℂ)) z v - k / 2 * conj z * v * 1) 1 =
        -(k / 2 : ℂ) * conj z := by
    intro z
    simp [partOneZero]
    ring_nf
    simp
    ring
  simp only [hitchinOperatorValue, id, Finset.univ_unique, Finset.sum_singleton, e]
  simp only [partOneZero, h]
  rw [one_div, inv_mul_eq_iff_eq_mul₀ (mul_ne_zero two_ne_zero h')]
  have hz : (z.re : ℂ) - Complex.I * z.im = conj z := by
    apply Complex.ext <;> simp
  rw [show (conj z * 1).re = z.re by simp, show (conj z * (Complex.I * 1)).re = z.im by simp]
  push_cast
  simp only [map_one, map_mul, Complex.conj_I]
  linear_combination n * k / 2 * conj z * hz +
    (-(k / 4) - k ^ 2 / 8 * conj z ^ 2 + k * n / 4 * conj z ^ 2) * Complex.I_sq

/-- The divergence for the metric `exp L |dz|²` of the plane. -/
def planeDivergence (L : ℂ → ℝ) (Y : ℂ → ℂ) (z : ℂ) : ℝ :=
  (fderiv ℝ (fun q => Real.exp (L q) * (Y q).re) z 1 +
    fderiv ℝ (fun q => Real.exp (L q) * (Y q).im) z Complex.I) / Real.exp (L z)

/-- With the metric `exp x |dz|²`, which is flat, the Ricci potential `x` and the connection
`d - k exp x dz` the value is `k exp (2x) / 2`: the divergence makes up for the potential. -/
theorem hitchinOperatorValue_expPlane (k : ℕ) (hk : k ≠ 0) (z : ℂ) :
    hitchinOperatorValue (fun _ v => Complex.I * v) (planeDivergence fun q => q.re) id
      (fun s z v => fderiv ℝ s z v - k * Real.exp z.re * v * s z) k 0 (fun (_ : Unit) _ => 1)
      (fun _ v => v.re) (fun _ => 0) (fun _ => 1) z = k / 2 * Real.exp z.re ^ 2 := by
  have hx : ∀ v, fderiv ℝ (fun q : ℂ => Real.exp q.re) z v = Real.exp z.re * v.re := by
    intro v
    have h := (Complex.reCLM.hasFDerivAt (x := z)).exp
    exact congrArg (fun l : ℂ →L[ℝ] ℝ => l v) h.fderiv
  have hc : ∀ (c : ℂ) v, fderiv ℝ (fun q : ℂ => c * (Real.exp q.re : ℂ)) z v =
      c * (Real.exp z.re * v.re : ℝ) := by
    intro c v
    have h := (Complex.ofRealCLM.hasFDerivAt.comp z
      (Complex.reCLM.hasFDerivAt (x := z)).exp).const_mul c
    exact congrArg (fun l : ℂ →L[ℝ] ℂ => l v) h.fderiv
  have e : ∀ z : ℂ, partOneZero (fun v => Complex.I * v)
      (fun v => fderiv ℝ (fun _ : ℂ => (1 : ℂ)) z v - k * Real.exp z.re * v * 1) 1 =
        -(k : ℂ) * (Real.exp z.re : ℂ) := by
    intro z
    simp [partOneZero]
    ring_nf
    simp
    ring
  have e0 : Real.exp z.re ≠ 0 := (Real.exp_pos _).ne'
  simp only [hitchinOperatorValue, planeDivergence, id, Finset.univ_unique, Finset.sum_singleton, e]
  simp only [partOneZero, hc]
  simp only [mul_one, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, mul_zero,
    fderiv_fun_const, hx, Pi.zero_apply, zero_apply, add_zero, div_self e0, zero_div]
  have hk' : (k : ℂ) + (0 : ℕ) ≠ 0 := by simpa using hk
  rw [one_div, inv_mul_eq_iff_eq_mul₀ (mul_ne_zero two_ne_zero hk')]
  push_cast
  linear_combination (-(k ^ 2 / 2 * Complex.exp z.re ^ 2)) * Complex.I_sq

/-- The covariant derivative in the trivial line bundle over the plane. -/
theorem covDeriv_complexPlane (θ : ℂ → ℂ →L[ℝ] ℝ) (k : ℕ) (g : ℂ → ℂ) (z v : ℂ) :
    covDeriv 𝓘(ℝ, ℂ) θ k g z v = fderiv ℝ g z v + k * (θ z v : ℂ) * Complex.I * g z := by
  simp only [covDeriv, mfderiv_eq_fderiv, id]
  push_cast
  rfl

/-- The part of type `(1, 0)` of a real linear map on the complex line is complex linear. -/
theorem partOneZero_complexLine (A : ℂ →L[ℝ] ℂ) (w : ℂ) :
    partOneZero (fun v => Complex.I * v) A w = w * partOneZero (fun v => Complex.I * v) A 1 := by
  have hA : ∀ v : ℂ, A v = v.re * A 1 + v.im * A Complex.I := fun v => by
    have e : v = v.re • (1 : ℂ) + v.im • Complex.I := by simp
    exact (congrArg A e).trans (by rw [map_add, map_smul, map_smul, Complex.real_smul,
      Complex.real_smul])
  simp only [partOneZero, mul_one]
  rw [hA w, hA (Complex.I * w), show (Complex.I * w).re = -w.im by simp,
    show (Complex.I * w).im = w.re by simp]
  conv_rhs => rw [← Complex.re_add_im w]
  push_cast
  linear_combination (w.im * A Complex.I / 2 : ℂ) * Complex.I_sq

/-- **Hitchin's formula in a coordinate** of a surface with the metric `exp L |dz|²`: with the
function `G = ∑ X_r²` it is `(G ∇∇s + (∂G + G ∂L) ∇s - 2 G ∂F ∇s + √-1 k f s) / 2(k + n)`. -/
theorem hitchinOperatorValue_complexPlane {ι : Type*} [Fintype ι] {X : ι → ℂ → ℂ}
    (hX : ∀ r, ContDiff ℝ ∞ (X r)) {θ : ℂ → ℂ →L[ℝ] ℝ} (hθ : ContDiff ℝ ∞ θ) {L : ℂ → ℝ}
    (hL : ContDiff ℝ ∞ L) (F : ℂ → ℝ) (k n : ℕ) (f : ℂ → ℂ) {s : ℂ → ℂ} (hs : ContDiff ℝ ∞ s)
    (z : ℂ) :
    let del (A : ℂ → ℂ) : ℂ := partOneZero (fun v => Complex.I * v) A 1
    let nabla (s : ℂ → ℂ) (z : ℂ) : ℂ := del (covDeriv 𝓘(ℝ, ℂ) θ k s z)
    let G (z : ℂ) : ℂ := ∑ r, X r z ^ 2
    hitchinOperatorValue (fun _ v => Complex.I * v) (planeDivergence L) id (covDeriv 𝓘(ℝ, ℂ) θ k) k
      n X (fun z v => fderiv ℝ F z v) f s z =
    1 / (2 * (k + n)) * (G z * nabla (nabla s) z +
      (del (fderiv ℝ G z) + G z * del fun v => fderiv ℝ L z v) * nabla s z -
        2 * (G z * (del fun v => fderiv ℝ F z v) * nabla s z) + Complex.I * k * f z * s z) := by
  intro del nabla G
  have df : ∀ {g : ℂ → ℂ}, ContDiff ℝ ∞ g → ∀ z, DifferentiableAt ℝ g z :=
    fun hg z => hg.differentiable (by simp) z
  have re : ∀ {g : ℂ → ℝ}, ContDiff ℝ ∞ g → ContDiff ℝ ∞ fun q => (g q : ℂ) :=
    fun hg => Complex.ofRealCLM.contDiff.comp hg
  have hcov : ∀ (s : ℂ → ℂ) z, ∃ A : ℂ →L[ℝ] ℂ, ∀ v, covDeriv 𝓘(ℝ, ℂ) θ k s z v = A v :=
    fun s z => ⟨fderiv ℝ s z + (k * Complex.I * s z) • Complex.ofRealCLM.comp (θ z), fun v => by
      rw [covDeriv_complexPlane]
      simp
      ring⟩
  have hdel : ∀ (s : ℂ → ℂ) z w, partOneZero (fun v => Complex.I * v) (covDeriv 𝓘(ℝ, ℂ) θ k s z) w =
      w * nabla s z := fun s z w => by
    obtain ⟨A, hA⟩ := hcov s z
    simp only [nabla, del, funext hA]
    exact partOneZero_complexLine A w
  have hns : ContDiff ℝ ∞ (nabla s) := by
    have h : ∀ v, ContDiff ℝ ∞ fun z => covDeriv 𝓘(ℝ, ℂ) θ k s z v := fun v => by
      simp only [covDeriv_complexPlane]
      exact ((hs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).add
        (((contDiff_const.mul (re (hθ.clm_apply contDiff_const))).mul contDiff_const).mul hs)
    exact ((h 1).sub (contDiff_const.mul (h _))).div_const 2
  have hmul : ∀ {a b : ℂ → ℂ}, ContDiff ℝ ∞ a → ContDiff ℝ ∞ b → nabla (fun q => a q * b q) z =
      del (fderiv ℝ a z) * b z + a z * nabla b z := fun {a b} ha hb => by
    simp only [nabla, del, partOneZero, covDeriv_complexPlane]
    rw [fderiv_fun_mul (df ha z) (df hb z)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hexp : ∀ {a : ℂ → ℂ} (T : ℂ →L[ℝ] ℝ), ContDiff ℝ ∞ a → ∀ v,
      fderiv ℝ (fun q => Real.exp (L q) * T (a q)) z v =
        Real.exp (L z) * (fderiv ℝ L z v * T (a z) + T (fderiv ℝ a z v)) := fun {a} T ha v => by
    have h := ((hL.differentiable (by simp) z).hasFDerivAt.exp).mul
      (T.hasFDerivAt.comp z (df ha z).hasFDerivAt)
    refine (congrArg (fun A : ℂ →L[ℝ] ℝ => A v) h.fderiv).trans ?_
    simp
    ring
  have hplane : ∀ {a : ℂ → ℂ}, ContDiff ℝ ∞ a → planeDivergence L a z =
      fderiv ℝ L z 1 * (a z).re + (fderiv ℝ a z 1).re +
        (fderiv ℝ L z Complex.I * (a z).im + (fderiv ℝ a z Complex.I).im) := fun {a} ha => by
    rw [planeDivergence, div_eq_iff (Real.exp_pos _).ne']
    refine (congrArg₂ (· + ·) (hexp Complex.reCLM ha 1) (hexp Complex.imCLM ha Complex.I)).trans ?_
    simp only [Complex.reCLM_apply, Complex.imCLM_apply]
    ring
  have hdiv : ∀ r, partOneZero (fun (Z : ℂ → ℂ) m => Complex.I * Z m)
      (fun Z => (planeDivergence L Z z : ℂ)) (X r) =
        del (fderiv ℝ (X r) z) + X r z * del fun v => fderiv ℝ L z v := fun r => by
    have h := fderiv_const_mul (𝕜 := ℝ) (df (hX r) z) Complex.I
    simp only [partOneZero, hplane (hX r), hplane (contDiff_const.mul (hX r)), h, del, mul_one]
    apply Complex.ext <;> simp <;> ring
  have hG : del (fderiv ℝ G z) = 2 * ∑ r, X r z * del (fderiv ℝ (X r) z) := by
    have h := (HasFDerivAt.fun_sum fun r (_ : r ∈ Finset.univ) =>
      ((df (hX r) z).hasFDerivAt.pow 2)).fderiv
    simp only [G, h, del, partOneZero, sum_apply, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp
    ring
  have h1 : ∀ r, nabla (fun q => X r q * nabla s q) z =
      del (fderiv ℝ (X r) z) * nabla s z + X r z * nabla (nabla s) z := fun r => hmul (hX r) hns
  have h2 : partOneZero (fun v => Complex.I * v) (fun v => (fderiv ℝ F z v : ℂ)) = fun w =>
      w * del fun v => fderiv ℝ F z v := funext fun w =>
    partOneZero_complexLine (Complex.ofRealCLM.comp (fderiv ℝ F z)) w
  simp only [hitchinOperatorValue, id, hdel, h1, hdiv, hG, h2]
  have h3 : ∀ a b c : ℂ, ∑ r, (X r z * (del (fderiv ℝ (X r) z) * a + X r z * b) +
      (del (fderiv ℝ (X r) z) + X r z * c) * (X r z * a)) =
        G z * b + (2 * ∑ r, X r z * del (fderiv ℝ (X r) z) + G z * c) * a := fun a b c => by
    simp only [G, Finset.sum_mul, Finset.mul_sum, add_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  have h4 : ∀ a b : ℂ, ∑ r, X r z * a * (X r z * b) = G z * a * b := fun a b => by
    simp only [G, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [h3, h4]

/-- **Hitchin's formula depends on the tensor `G = ∑ X_r ⊗ X_r` alone**, not on the fields `X_r`: on
such a surface it has the same value for two families of fields with the same sum of squares. -/
theorem hitchinOperatorValue_congr {ι κ : Type*} [Fintype ι] [Fintype κ] {X : ι → ℂ → ℂ}
    {Y : κ → ℂ → ℂ} (hX : ∀ r, ContDiff ℝ ∞ (X r)) (hY : ∀ r, ContDiff ℝ ∞ (Y r))
    (h : ∀ z, ∑ r, X r z ^ 2 = ∑ r, Y r z ^ 2) {θ : ℂ → ℂ →L[ℝ] ℝ} (hθ : ContDiff ℝ ∞ θ)
    {L : ℂ → ℝ} (hL : ContDiff ℝ ∞ L) (F : ℂ → ℝ) (k n : ℕ) (f : ℂ → ℂ) {s : ℂ → ℂ}
    (hs : ContDiff ℝ ∞ s) (z : ℂ) :
    hitchinOperatorValue (fun _ v => Complex.I * v) (planeDivergence L) id (covDeriv 𝓘(ℝ, ℂ) θ k) k
      n X (fun z v => fderiv ℝ F z v) f s z =
    hitchinOperatorValue (fun _ v => Complex.I * v) (planeDivergence L) id (covDeriv 𝓘(ℝ, ℂ) θ k) k
      n Y (fun z v => fderiv ℝ F z v) f s z := by
  rw [hitchinOperatorValue_complexPlane hX hθ hL F k n f hs z,
    hitchinOperatorValue_complexPlane hY hθ hL F k n f hs z, funext h]

/-- The derivative by `z̄` of an operator `(∇_z ∇_z + m ∇_z + √-1 k f) / (2(k + n))` at a
holomorphic section, in terms of the coefficients: of the second order part only `√-1 W ∇_z s` is
left. -/
theorem dbar_hitchinFormula {k n : ℕ} (hk : k + n ≠ 0) {A B W m f s : ℂ → ℂ}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (hW : ContDiff ℝ ∞ W) (hm : ContDiff ℝ ∞ m)
    (hf : ContDiff ℝ ∞ f) (hs : ContDiff ℝ ∞ s)
    (hcurv : ∀ z, fderiv ℝ B z 1 - fderiv ℝ A z Complex.I = -W z)
    (hric : ∀ z, fderiv ℝ m z Complex.I - Complex.I * fderiv ℝ m z 1 = 2 * Complex.I * n * W z)
    (hvar : ∀ z, fderiv ℝ f z Complex.I - Complex.I * fderiv ℝ f z 1 =
      -(fderiv ℝ W z 1 - Complex.I * fderiv ℝ W z Complex.I) / 2 - m z * W z)
    {s₁ : ℂ → ℂ} (hs₁ : s₁ = fun z => fderiv ℝ s z 1 + k * A z * Complex.I * s z)
    (hol : ∀ z, fderiv ℝ s z Complex.I + k * B z * Complex.I * s z = Complex.I * s₁ z)
    {u : ℂ → ℂ} (hu : u = fun z => 1 / (2 * (k + n)) *
      (((fderiv ℝ s₁ z 1 + k * A z * Complex.I * s₁ z) -
        Complex.I * (fderiv ℝ s₁ z Complex.I + k * B z * Complex.I * s₁ z)) / 2 + m z * s₁ z +
          Complex.I * k * f z * s z)) (z : ℂ) :
    (fderiv ℝ u z Complex.I + k * B z * Complex.I * u z) -
      Complex.I * (fderiv ℝ u z 1 + k * A z * Complex.I * u z) = Complex.I * W z * s₁ z := by
  have sm : ∀ {g : ℂ → ℂ}, ContDiff ℝ ∞ g → ∀ v, ContDiff ℝ ∞ fun q => fderiv ℝ g q v :=
    fun hg v => (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have df : ∀ {g : ℂ → ℂ}, ContDiff ℝ ∞ g → ∀ z, DifferentiableAt ℝ g z :=
    fun hg z => hg.differentiable (by simp) z
  have sy : ∀ {g : ℂ → ℂ}, ContDiff ℝ ∞ g → ∀ z, fderiv ℝ (fun q => fderiv ℝ g q 1) z Complex.I =
      fderiv ℝ (fun q => fderiv ℝ g q Complex.I) z 1 := by
    intro g hg z
    have h1 := (hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
    have h2 := (hg.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).contDiffAt.isSymmSndFDerivAt
      (x := z) (by simp)
    rw [fderiv_clm_apply h1 (differentiableAt_const _),
      fderiv_clm_apply h1 (differentiableAt_const _)]
    simpa using h2.eq Complex.I 1
  have pm : ∀ {g h : ℂ → ℂ}, ContDiff ℝ ∞ g → ContDiff ℝ ∞ h → ∀ z v,
      fderiv ℝ (fun q => g q * h q) z v = fderiv ℝ g z v * h z + g z * fderiv ℝ h z v := by
    intro g h hg hh z v
    rw [fderiv_fun_mul (df hg z) (df hh z)]
    simp
    ring
  have pa : ∀ {g h : ℂ → ℂ}, ContDiff ℝ ∞ g → ContDiff ℝ ∞ h → ∀ z v,
      fderiv ℝ (fun q => g q + h q) z v = fderiv ℝ g z v + fderiv ℝ h z v := by
    intro g h hg hh z v
    rw [fderiv_fun_add (df hg z) (df hh z)]
    simp
  have pc : ∀ (c : ℂ) {g : ℂ → ℂ}, ContDiff ℝ ∞ g → ∀ z v,
      fderiv ℝ (fun q => c * g q) z v = c * fderiv ℝ g z v := by
    intro c g hg z v
    rw [fderiv_const_mul (df hg z)]
    simp
  have hs₁s : ContDiff ℝ ∞ s₁ := by
    rw [hs₁]
    exact (sm hs 1).add (((contDiff_const.mul hA).mul contDiff_const).mul hs)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℂ → ℂ, Q = fun z => fderiv ℝ s₁ z 1 + k * Complex.I * (A z * s₁ z) :=
    ⟨_, rfl⟩
  have hQs : ContDiff ℝ ∞ Q := by
    rw [hQ]
    exact (sm hs₁s 1).add (contDiff_const.mul (hA.mul hs₁s))
  have d1 : ∀ z v, fderiv ℝ s₁ z v = fderiv ℝ (fun q => fderiv ℝ s q 1) z v +
      k * Complex.I * (fderiv ℝ A z v * s z + A z * fderiv ℝ s z v) := by
    intro z v
    have e : s₁ = fun z => fderiv ℝ s z 1 + k * Complex.I * (A z * s z) := by
      rw [hs₁]
      funext z
      ring
    rw [e, pa (sm hs 1) (contDiff_const.mul (hA.mul hs)), pc _ (hA.mul hs), pm hA hs]
  have d2 : ∀ z v, fderiv ℝ (fun q => fderiv ℝ s q Complex.I) z v + k * Complex.I *
      (fderiv ℝ B z v * s z + B z * fderiv ℝ s z v) = Complex.I * fderiv ℝ s₁ z v := by
    intro z v
    have e : (fun q => fderiv ℝ s q Complex.I + k * Complex.I * (B q * s q)) =
        fun q => Complex.I * s₁ q := by
      funext q
      linear_combination hol q
    have e' := congrArg (fun g : ℂ → ℂ => fderiv ℝ g z v) e
    beta_reduce at e'
    rwa [pa (sm hs _) (contDiff_const.mul (hB.mul hs)), pc _ (hB.mul hs), pm hB hs, pc _ hs₁s] at e'
  have e2 : ∀ z, fderiv ℝ s₁ z Complex.I + k * Complex.I * (B z * s₁ z) =
      Complex.I * Q z + Complex.I * k * (W z * s z) := by
    intro z
    rw [d1 z Complex.I, sy hs z, hQ]
    linear_combination d2 z 1 - k * Complex.I * s z * hcurv z +
      k * Complex.I * B z * congrFun hs₁ z + k * Complex.I * A z * hol z
  have d3 : ∀ z v, fderiv ℝ Q z v = fderiv ℝ (fun q => fderiv ℝ s₁ q 1) z v +
      k * Complex.I * (fderiv ℝ A z v * s₁ z + A z * fderiv ℝ s₁ z v) := by
    intro z v
    rw [hQ, pa (sm hs₁s 1) (contDiff_const.mul (hA.mul hs₁s)), pc _ (hA.mul hs₁s), pm hA hs₁s]
  have d4 : ∀ z v, fderiv ℝ (fun q => fderiv ℝ s₁ q Complex.I) z v +
      k * Complex.I * (fderiv ℝ B z v * s₁ z + B z * fderiv ℝ s₁ z v) = Complex.I * fderiv ℝ Q z v +
        Complex.I * k * (fderiv ℝ W z v * s z + W z * fderiv ℝ s z v) := by
    intro z v
    have e' := congrArg (fun g : ℂ → ℂ => fderiv ℝ g z v) (funext e2)
    beta_reduce at e'
    rwa [pa (sm hs₁s _) (contDiff_const.mul (hB.mul hs₁s)), pc _ (hB.mul hs₁s), pm hB hs₁s,
      pa (contDiff_const.mul hQs) (contDiff_const.mul (hW.mul hs)), pc _ hQs, pc _ (hW.mul hs),
      pm hW hs] at e'
  have e3 : fderiv ℝ Q z Complex.I + k * Complex.I * (B z * Q z) -
      Complex.I * (fderiv ℝ Q z 1 + k * Complex.I * (A z * Q z)) =
        Complex.I * k * (fderiv ℝ W z 1 * s z + 2 * W z * s₁ z) := by
    rw [d3 z Complex.I, sy hs₁s z]
    linear_combination d4 z 1 - k * Complex.I * s₁ z * hcurv z +
      k * Complex.I * B z * congrFun hQ z + k * Complex.I * A z * e2 z -
        k * Complex.I * W z * congrFun hs₁ z
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = 1 / (2 * (k + n)) := ⟨_, rfl⟩
  have hc' : c * (2 * (k + n)) = 1 := by
    rw [hc]
    exact one_div_mul_cancel (mul_ne_zero two_ne_zero (by exact_mod_cast hk))
  have hu' : u = fun z => c * (Q z + (k / 2 * (W z * s z) + (m z * s₁ z +
      Complex.I * k * (f z * s z)))) := by
    rw [hu, hc]
    funext z
    linear_combination 1 / (2 * (k + n) : ℂ) * (-(Complex.I / 2) * e2 z -
      1 / 2 * congrFun hQ z - (Q z + k * W z * s z) / 2 * Complex.I_sq)
  have hus : ∀ v, fderiv ℝ u z v = c * (fderiv ℝ Q z v + (k / 2 * (fderiv ℝ W z v * s z +
      W z * fderiv ℝ s z v) + ((fderiv ℝ m z v * s₁ z + m z * fderiv ℝ s₁ z v) +
        Complex.I * k * (fderiv ℝ f z v * s z + f z * fderiv ℝ s z v)))) := by
    intro v
    have h1 : ContDiff ℝ ∞ fun z => (k / 2 * (W z * s z) : ℂ) := contDiff_const.mul (hW.mul hs)
    have h2 : ContDiff ℝ ∞ fun z => (Complex.I * k * (f z * s z) : ℂ) :=
      contDiff_const.mul (hf.mul hs)
    rw [hu', pc c (hQs.add (h1.add ((hm.mul hs₁s).add h2))), pa hQs (h1.add ((hm.mul hs₁s).add h2)),
      pa h1 ((hm.mul hs₁s).add h2), pa (hm.mul hs₁s) h2, pc _ (hW.mul hs), pc _ (hf.mul hs),
      pm hW hs, pm hm hs₁s, pm hf hs]
  rw [hus, hus, congrFun hu' z]
  linear_combination c * e3 + c * (k / 2 * W z + Complex.I * k * f z) *
    (hol z + Complex.I * congrFun hs₁ z) + c * m z * (e2 z + Complex.I * congrFun hQ z) +
      c * s₁ z * hric z + c * Complex.I * k * s z * hvar z + Complex.I * W z * s₁ z * hc' +
        c * k * s z / 2 * fderiv ℝ W z Complex.I * Complex.I_sq

/-- The setting of Hitchin's formula over the plane, with the metric `exp L |dz|²`: the form `θ` of
a connection whose curvature is the area form, a Ricci potential `F`, and a function `f` that
satisfies for `G = ∂_x ⊗ ∂_x` the equation of the variation of the Ricci potential. -/
structure IsPlaneSetting (n : ℕ) (θ : ℂ → ℂ →L[ℝ] ℝ) (L F : ℂ → ℝ) (f : ℂ → ℂ) : Prop where
  contDiff_form : ContDiff ℝ ∞ θ
  contDiff_metric : ContDiff ℝ ∞ L
  contDiff_potential : ContDiff ℝ ∞ F
  contDiff_variation : ContDiff ℝ ∞ f
  curvature : ∀ z, fderiv ℝ θ z 1 Complex.I - fderiv ℝ θ z Complex.I 1 = -Real.exp (L z)
  ricci : ∀ z, -(Δ L z) / 2 = 2 * n * Real.exp (L z) - Δ F z
  variation : ∀ z, Complex.I * (fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I) =
    Real.exp (L z) * ((fderiv ℝ L z 1 - fderiv ℝ F z 1 : ℝ) -
      Complex.I * (fderiv ℝ L z Complex.I - fderiv ℝ F z Complex.I : ℝ))

/-- **Hitchin's formula solves his equation** on every Kähler surface, seen over the plane. -/
theorem satisfiesDeformationEquation_hitchinOperatorValue {k n : ℕ} (hk : k + n ≠ 0)
    {θ : ℂ → ℂ →L[ℝ] ℝ} {L F : ℂ → ℝ} {f : ℂ → ℂ} (h : IsPlaneSetting n θ L F f) {s : ℂ → ℂ}
    (hs : ContDiff ℝ ∞ s)
    (hol : ∀ z, IsComplexLinearOver id (fun v => Complex.I * v) (covDeriv 𝓘(ℝ, ℂ) θ k s z))
    (z : ℂ) :
    SatisfiesDeformationEquation id (fun v => Complex.I * v)
      (fun v => -Complex.I * Real.exp (L z) * conj v) (covDeriv 𝓘(ℝ, ℂ) θ k s z)
      (covDeriv 𝓘(ℝ, ℂ) θ k (hitchinOperatorValue (fun _ v => Complex.I * v) (planeDivergence L)
        id (covDeriv 𝓘(ℝ, ℂ) θ k) k n (fun (_ : Unit) _ => 1) (fun y v => fderiv ℝ F y v) f s)
          z) := by
  obtain ⟨hθ, hL, hF, hf, hcurv, hric, hvar⟩ := h
  have re : ∀ {g : ℂ → ℝ}, ContDiff ℝ ∞ g → ContDiff ℝ ∞ fun q => (g q : ℂ) :=
    fun hg => Complex.ofRealCLM.contDiff.comp hg
  have dre : ∀ {g : ℂ → ℝ}, ContDiff ℝ ∞ g → ∀ z v, fderiv ℝ (fun q => (g q : ℂ)) z v =
      (fderiv ℝ g z v : ℝ) := by
    intro g hg z v
    have h := Complex.ofRealCLM.hasFDerivAt.comp z (hg.differentiable (by simp) z).hasFDerivAt
    exact congrArg (fun l : ℂ →L[ℝ] ℂ => l v) h.fderiv
  have hA : ∀ v, ContDiff ℝ ∞ fun q => (θ q v : ℂ) := fun v => re (hθ.clm_apply contDiff_const)
  have sm : ∀ {g : ℂ → ℝ}, ContDiff ℝ ∞ g → ∀ v, ContDiff ℝ ∞ fun q => (fderiv ℝ g q v : ℂ) :=
    fun hg v => re ((hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
  obtain ⟨m, hm⟩ : ∃ m : ℂ → ℂ, m = fun q => ((fderiv ℝ L q 1 : ℂ) -
      Complex.I * (fderiv ℝ L q Complex.I : ℂ)) / 2 -
        ((fderiv ℝ F q 1 : ℂ) - Complex.I * (fderiv ℝ F q Complex.I : ℂ)) := ⟨_, rfl⟩
  obtain ⟨s₁, hs₁⟩ : ∃ s₁ : ℂ → ℂ,
      s₁ = fun q => fderiv ℝ s q 1 + k * (θ q 1 : ℂ) * Complex.I * s q := ⟨_, rfl⟩
  have dd : ∀ {g : ℂ → ℝ}, ContDiff ℝ ∞ g → ∀ z u v, fderiv ℝ (fun q => (fderiv ℝ g q u : ℂ)) z v =
      (fderiv ℝ (fderiv ℝ g) z v u : ℝ) := by
    intro g hg z u v
    have h := hg.fderiv_right (m := ∞) (by simp)
    rw [dre (h.clm_apply contDiff_const) z v, fderiv_clm_apply (h.differentiable (by simp) z)
      (differentiableAt_const _)]
    simp
  have sy : ∀ {g : ℂ → ℝ}, ContDiff ℝ ∞ g → ∀ z, fderiv ℝ (fderiv ℝ g) z Complex.I 1 =
      fderiv ℝ (fderiv ℝ g) z 1 Complex.I := fun hg z =>
    ((hg.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).contDiffAt.isSymmSndFDerivAt
      (x := z) (by simp)).eq Complex.I 1
  have lap : ∀ {g : ℂ → ℝ} z, Δ g z = fderiv ℝ (fderiv ℝ g) z 1 1 +
      fderiv ℝ (fderiv ℝ g) z Complex.I Complex.I := by
    intro g z
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
    simp [iteratedFDeriv_two_apply]
  have h1 : ∀ z, fderiv ℝ (fun q => (θ q Complex.I : ℂ)) z 1 -
      fderiv ℝ (fun q => (θ q 1 : ℂ)) z Complex.I = -(Real.exp (L z) : ℂ) := by
    intro z
    have h : ∀ u v, fderiv ℝ (fun q => (θ q u : ℂ)) z v = (fderiv ℝ θ z v u : ℝ) := by
      intro u v
      rw [dre (hθ.clm_apply contDiff_const) z v, fderiv_clm_apply (hθ.differentiable (by simp) z)
        (differentiableAt_const _)]
      simp
    rw [h, h]
    exact_mod_cast hcurv z
  have hms : ContDiff ℝ ∞ m := by
    rw [hm]
    exact (((sm hL 1).sub (contDiff_const.mul (sm hL _))).div_const 2).sub
      ((sm hF 1).sub (contDiff_const.mul (sm hF _)))
  have h2 : ∀ z, fderiv ℝ m z Complex.I - Complex.I * fderiv ℝ m z 1 =
      2 * Complex.I * n * (Real.exp (L z) : ℂ) := by
    intro z
    have e : ∀ v, fderiv ℝ m z v = ((fderiv ℝ (fderiv ℝ L) z v 1 : ℝ) -
        Complex.I * (fderiv ℝ (fderiv ℝ L) z v Complex.I : ℝ)) / 2 - ((fderiv ℝ (fderiv ℝ F) z v 1 :
          ℝ) - Complex.I * (fderiv ℝ (fderiv ℝ F) z v Complex.I : ℝ)) := by
      intro v
      have a1 := ((sm hL 1).differentiable (by simp) z).hasFDerivAt
      have a2 := ((sm hL Complex.I).differentiable (by simp) z).hasFDerivAt
      have a3 := ((sm hF 1).differentiable (by simp) z).hasFDerivAt
      have a4 := ((sm hF Complex.I).differentiable (by simp) z).hasFDerivAt
      have a := ((a1.sub (a2.const_mul Complex.I)).mul_const (1 / 2 : ℂ)).sub
        (a3.sub (a4.const_mul Complex.I))
      have a' : m = fun q => ((fderiv ℝ L q 1 : ℂ) - Complex.I * (fderiv ℝ L q Complex.I : ℂ)) *
          (1 / 2) - ((fderiv ℝ F q 1 : ℂ) - Complex.I * (fderiv ℝ F q Complex.I : ℂ)) := by
        rw [hm]
        funext q
        ring
      rw [(a.congr_of_eventuallyEq (f₁ := m) (Eventually.of_forall fun q => congrFun a' q)).fderiv,
        ← dd hL, ← dd hL, ← dd hF, ← dd hF]
      simp
      ring
    have h := congrArg (fun a : ℝ => (a : ℂ)) (hric z)
    rw [lap, lap] at h
    push_cast at h
    rw [e, e, sy hL, sy hF]
    push_cast
    linear_combination Complex.I * h + ((fderiv ℝ (fderiv ℝ L) z 1 Complex.I : ℂ) / 2 -
      (fderiv ℝ (fderiv ℝ F) z 1 Complex.I : ℂ)) * Complex.I_sq
  have hW : ∀ z v, fderiv ℝ (fun q => (Real.exp (L q) : ℂ)) z v =
      Real.exp (L z) * (fderiv ℝ L z v : ℝ) := by
    intro z v
    rw [dre (g := fun q => Real.exp (L q)) (Real.contDiff_exp.comp hL),
      fderiv_exp (hL.differentiable (by simp) z)]
    simp
  have h3 : ∀ z, fderiv ℝ f z Complex.I - Complex.I * fderiv ℝ f z 1 =
      -(fderiv ℝ (fun q => (Real.exp (L q) : ℂ)) z 1 -
        Complex.I * fderiv ℝ (fun q => (Real.exp (L q) : ℂ)) z Complex.I) / 2 -
          m z * (Real.exp (L z) : ℂ) := by
    intro z
    have h := hvar z
    rw [hW, hW, hm]
    push_cast at h ⊢
    linear_combination -h + fderiv ℝ f z Complex.I * Complex.I_sq
  have h4 : ∀ z, fderiv ℝ s z Complex.I + k * (θ z Complex.I : ℂ) * Complex.I * s z =
      Complex.I * s₁ z := by
    intro z
    have h := hol z 1 Complex.I (mul_one _).symm
    rw [covDeriv_complexPlane, covDeriv_complexPlane] at h
    rw [h, hs₁]
  have key := dbar_hitchinFormula hk (hA 1) (hA Complex.I)
    (W := fun q => (Real.exp (L q) : ℂ)) (re (Real.contDiff_exp.comp hL)) hms hf hs h1 h2 h3
      hs₁ h4 rfl z
  have hdel : ∀ q, partOneZero (fun v => Complex.I * v) (covDeriv 𝓘(ℝ, ℂ) θ k s q) 1 = s₁ q := by
    intro q
    rw [partOneZero, covDeriv_complexPlane, covDeriv_complexPlane, mul_one, h4, hs₁]
    linear_combination -(1 / 2) * (fderiv ℝ s q 1 + k * (θ q 1 : ℂ) * Complex.I * s q) *
      Complex.I_sq
  have hu : hitchinOperatorValue (fun _ v => Complex.I * v) (planeDivergence L)
        id (covDeriv 𝓘(ℝ, ℂ) θ k) k n (fun (_ : Unit) _ => 1) (fun y v => fderiv ℝ F y v) f s =
      fun z => 1 / (2 * (k + n)) * (((fderiv ℝ s₁ z 1 + k * (θ z 1 : ℂ) * Complex.I * s₁ z) -
        Complex.I * (fderiv ℝ s₁ z Complex.I + k * (θ z Complex.I : ℂ) * Complex.I * s₁ z)) / 2 +
          m z * s₁ z + Complex.I * k * f z * s z) := by
    funext q
    have ex : ∀ v, fderiv ℝ (fun q => Real.exp (L q)) q v = Real.exp (L q) * fderiv ℝ L q v := by
      intro v
      rw [fderiv_exp (hL.differentiable (by simp) q)]
      simp
    have e0 : Real.exp (L q) ≠ 0 := (Real.exp_pos _).ne'
    simp only [hitchinOperatorValue, planeDivergence, id, hdel, Finset.univ_unique,
      Finset.sum_singleton]
    simp only [partOneZero, covDeriv_complexPlane, mul_one, Complex.one_re, Complex.one_im,
      Complex.I_re, Complex.I_im, mul_zero, fderiv_fun_const, ex, Pi.zero_apply, zero_apply,
      add_zero, zero_add, hm, mul_div_cancel_left₀ _ e0]
    ring
  have hlin : ∀ (g : ℂ → ℂ) v, covDeriv 𝓘(ℝ, ℂ) θ k g z v = v.re * covDeriv 𝓘(ℝ, ℂ) θ k g z 1 +
      v.im * covDeriv 𝓘(ℝ, ℂ) θ k g z Complex.I := by
    intro g v
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by simp
    rw [covDeriv_complexPlane, covDeriv_complexPlane, covDeriv_complexPlane]
    conv_lhs => rw [hv]
    simp only [map_add, map_smul, smul_eq_mul]
    simp
    ring
  intro v v' v'' hv' hv''
  simp only [id] at hv' hv''
  rw [hu, hlin s v'', hlin _ v', hlin _ v, hol z 1 Complex.I (mul_one _).symm, hv', hv'']
  rw [← covDeriv_complexPlane, ← covDeriv_complexPlane] at key
  rw [show covDeriv 𝓘(ℝ, ℂ) θ k s z 1 = s₁ z by rw [covDeriv_complexPlane, hs₁],
    show (-Complex.I * Real.exp (L z) * conj v).re = -(Real.exp (L z) * v.im) by
      simp [-Complex.ofReal_exp],
    show (-Complex.I * Real.exp (L z) * conj v).im = -(Real.exp (L z) * v.re) by
      simp [-Complex.ofReal_exp],
    show (Complex.I * v).re = -v.im by simp, show (Complex.I * v).im = v.re by simp]
  generalize covDeriv 𝓘(ℝ, ℂ) θ k _ z 1 = a at key ⊢
  generalize covDeriv 𝓘(ℝ, ℂ) θ k _ z Complex.I = b at key ⊢
  push_cast at key ⊢
  linear_combination (v.re - Complex.I * v.im) * key -
    v.im * (a + Complex.exp (L z) * s₁ z) * Complex.I_sq

/-- Over the complex plane, with complex structures that vary by `c' z̄` along a path `c`, the
function `-√-1 v[F]` is `-√-1 G'(c) c'` if `F` is the real part of a holomorphic function `G`. -/
theorem isPotentialVariation_holomorphic {G : ℂ → ℂ} (hG : Differentiable ℂ G) {c : ℝ → ℂ}
    (hc : Differentiable ℝ c) (t : ℝ) (f : Unit → ℂ) :
    IsPotentialVariation (fun c : ℝ → ℂ => Differentiable ℝ c) (fun _ _ _ _ z => Complex.I * z)
      (fun c _ t _ z => deriv c t * conj z) (fun z _ => (G z).re) c hc t f ↔
        f = fun _ => -Complex.I * (deriv G (c t) * deriv c t) := by
  have hd : ∀ {γ : ℝ → ℂ} {w : ℂ}, HasDerivAt γ w t → γ t = c t →
      HasDerivAt (fun τ => (G (γ τ)).re) (deriv G (c t) * w).re t := fun {γ w} hγ h0 => by
    have h := (hG (γ t)).hasDerivAt.comp t hγ
    rw [h0] at h
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  constructor
  · rintro ⟨c', hc', h0, h⟩
    obtain ⟨h1, a, b, ha, hb, hf⟩ := h ()
    have hw : deriv c' t = Complex.I * deriv c t := by simpa using h1 1
    rw [ha.unique (hd (hc t).hasDerivAt rfl), hb.unique (hd (hc' t).hasDerivAt h0), hw] at hf
    refine funext fun _ => hf.trans ?_
    congr 1
    apply Complex.ext <;> simp
    ring
  · rintro rfl
    have hl : ∀ r : ℝ, HasDerivAt (fun τ : ℝ => c t + (τ - t : ℝ) * (Complex.I * deriv c t))
        (Complex.I * deriv c t) r := fun r => by
      simpa using (((hasDerivAt_id r).sub_const t).ofReal_comp.mul_const
        (Complex.I * deriv c t)).const_add (c t)
    refine ⟨_, fun r => (hl r).differentiableAt, by simp, fun _ =>
      ⟨fun z => ?_, _, _, hd (hc t).hasDerivAt rfl, hd (hl t) (by simp), ?_⟩⟩
    · exact (congrArg (· * conj z) (hl t).deriv).trans (mul_assoc _ _ _)
    · apply congrArg (-Complex.I * ·)
      apply Complex.ext <;> simp
      ring

end SurfaceFormula

/-! ### Smooth moduli spaces, divergence and Ricci potentials -/

/-- The moduli spaces of the source: rank two or more and coprime degree, or `CP³`. -/
theorem hasSmoothModuli_values :
    HasSmoothModuli 2 3 1 ∧ HasSmoothModuli 2 2 0 ∧ ¬ HasSmoothModuli 3 2 0 ∧
      ¬ HasSmoothModuli 2 3 0 ∧ ¬ HasSmoothModuli 2 4 2 ∧ ¬ HasSmoothModuli 2 1 0 := by
  refine ⟨Or.inl ⟨by norm_num, by decide⟩, Or.inr ⟨rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_⟩ <;>
    · rintro (⟨h, h'⟩ | ⟨h, h', h''⟩) <;> revert h h' <;> decide

/-- Rank two and odd degree, the first case of the source in which the moduli space is smooth. -/
theorem hasSmoothModuli_two_one : HasSmoothModuli 2 2 1 ∧ HasSmoothModuli 3 2 1 :=
  ⟨Or.inl ⟨le_rfl, by decide⟩, Or.inl ⟨le_rfl, by decide⟩⟩

section RicciPotentials

open Bundle MeasureTheory

section Divergence

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [IsManifold (𝓡 m) ∞ M]
  (γ : ContMDiffRiemannianMetric (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
    (fun x : M => TangentSpace (𝓡 m) x))

/-- On Euclidean space the divergence is the trace of the derivative. -/
theorem divergence_euclidean (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin m)) :
    divergence (Riemannian.flatMetric (EuclideanSpace ℝ (Fin m))) f x =
      ∑ i, fderiv ℝ f x (EuclideanSpace.single i 1) i :=
  Finset.sum_congr rfl fun i _ => congrArg (fun v : EuclideanSpace ℝ (Fin m) => v i)
    (FurtherNotions.LeviCivita.leviCivita_flatMetric f x _)

/-- On the line with the metric `exp (2t) dt²` the field `∂_t` has the divergence one. -/
theorem divergence_expLine (x : EuclideanSpace ℝ (Fin 1)) :
    divergence Manifold.expLineMetric (fun _ => EuclideanSpace.single 0 1) x = 1 := by
  refine (Fin.sum_univ_one _).trans ?_
  refine (congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0)
    (FurtherNotions.LeviCivita.leviCivita_expLineMetric x)).trans ?_
  simp

/-- The divergence of a multiple `fY` of a field is `df(Y) + f div Y`. -/
theorem divergence_smul {f : M → ℝ} {Y : M → EuclideanSpace ℝ (Fin m)} {x : M}
    (hf : MDifferentiableAt (𝓡 m) 𝓘(ℝ, ℝ) f x)
    (hY : MDifferentiableAt (𝓡 m) (𝓡 m).tangent (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 m) M)) x) :
    divergence γ (fun y => f y • Y y) x =
      (id (mfderiv (𝓡 m) 𝓘(ℝ, ℝ) f x (Y x)) : ℝ) + f x * divergence γ Y x := by
  let D : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := mfderiv (𝓡 m) 𝓘(ℝ, ℝ) f x
  have h1 : ∀ i, EuclideanSpace.proj (𝕜 := ℝ) i (Manifold.leviCivita γ (fun y => f y • Y y) x
      (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin m))) =
        D (EuclideanSpace.single i 1) * Y x i + f x * EuclideanSpace.proj (𝕜 := ℝ) i
          (Manifold.leviCivita γ Y x (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin m))) :=
    fun i => congrArg (fun v : EuclideanSpace ℝ (Fin m) => v i)
      (FurtherNotions.LeviCivita.leviCivita_smul γ hf hY _)
  have h2 : D (Y x) = ∑ i, D (EuclideanSpace.single i 1) * Y x i := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr (Y x), map_sum]
    simp [mul_comm]
  change _ = D (Y x) + _
  rw [divergence, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, ← h2,
    ← Finset.mul_sum]
  rfl

end Divergence

/-- The Ricci potential of a closed surface of constant curvature `2K` is constant for `n = K`
alone, and then it is zero. -/
theorem isKahlerPotential_const_iff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] [MeasurableSpace M]
    [BorelSpace M] [CompactSpace M] [T2Space M] [Nonempty M]
    {γ : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : M => TangentSpace (𝓡 2) x)} {K : ℕ} (h : Riemannian.HasConstantCurvature γ (2 * K))
    {J : Π x : M, TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x} (hJ : ∀ x v, J x (J x v) = -v)
    (n : ℕ) (c : ℝ) :
    IsKahlerPotential γ J (fun x X Y => γ.inner x X (J x Y)) n (fun _ => c) ↔ n = K ∧ c = 0 := by
  have h1 : (fun y : M => ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace (𝓡 2) y) ℝ
      (0 : Fin 1) (-(mfderiv (𝓡 2) 𝓘(ℝ) (fun _ : M => c) y).comp (J y))) = 0 := by
    funext y
    rw [mfderiv_const]
    ext v
    simp
    rfl
  have h2 : ∀ x X Y, (Riemannian.ricciTensor γ x X (J x Y) : ℝ) = 2 * K * γ.inner x X (J x Y) := by
    intro x X Y
    refine (h.ricciTensor_eq x X (J x Y)).trans ?_
    push_cast
    ring
  have hpos := Riemannian.volumeMeasure_isOpenPosMeasure (g := γ)
  have hfin := Riemannian.volumeMeasure_isFiniteMeasure (g := γ)
  rw [IsKahlerPotential, h1, CechDeRham.extDeriv_zero]
  constructor
  · rintro ⟨-, -, hc, hR⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨x⟩ := ‹Nonempty M›
      obtain ⟨v, hv⟩ : ∃ v : TangentSpace (𝓡 2) x, v ≠ 0 :=
        exists_ne (0 : EuclideanSpace ℝ (Fin 2))
      have hv' : J x v ≠ 0 := fun h0 =>
        hv (neg_eq_zero.1 ((hJ x v).symm.trans ((congrArg (J x) h0).trans (map_zero _))))
      have e := (h2 x (J x v) v).symm.trans (hR x (J x v) v).2
      have e' : (2 * K * γ.inner x (J x v) (J x v) : ℝ) = 2 * n * γ.inner x (J x v) (J x v) :=
        e.trans (add_zero _)
      have e'' := mul_right_cancel₀ (γ.pos x _ hv').ne' e'
      exact_mod_cast (mul_left_cancel₀ two_ne_zero e'').symm
    · rw [integral_const, smul_eq_mul, mul_eq_zero] at hc
      refine hc.resolve_left fun h0 => ?_
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h0
      exact h0.elim (isOpen_univ.measure_pos _ Set.univ_nonempty).ne' (measure_ne_top _ _)
  · rintro ⟨rfl, rfl⟩
    refine ⟨contMDiff_const, integrable_zero _ _ _, by simp, fun x X Y => ⟨rfl, ?_⟩⟩
    exact (h2 x X Y).trans (add_zero _).symm

/-- On the sphere of curvature two the Ricci potential is zero for `n = 1`, and no other constant
is one. -/
theorem isKahlerPotential_sphere {J : Π x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x} (hJ : ∀ x v, J x (J x v) = -v)
    (n : ℕ) (c : ℝ) :
    IsKahlerPotential (Riemannian.scaleMetric (Riemannian.sphereRoundMetric 2) (1 / 2)) J
      (fun x X Y =>
        (Riemannian.scaleMetric (Riemannian.sphereRoundMetric 2) (1 / 2)).inner x X (J x Y))
      n (fun _ => c) ↔ n = 1 ∧ c = 0 := by
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  refine isKahlerPotential_const_iff ?_ hJ n c
  convert (Riemannian.hasConstantCurvature_sphereRoundMetric 2).scaleMetric (c := 1 / 2)
    (by norm_num) using 1
  norm_num

/-- The open unit disc. -/
def disc : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- The disc has a flat metric. -/
theorem exists_flatMetric_disc : ∃ γ : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
    (fun x : disc => TangentSpace (𝓡 2) x), Riemannian.HasConstantCurvature γ 0 ∧
      ∀ x (v w : EuclideanSpace ℝ (Fin 2)), γ.inner x v w = inner ℝ v w := by
  have hι : ContMDiff (𝓡 2) (𝓡 2) ∞ (Subtype.val : disc → EuclideanSpace ℝ (Fin 2)) :=
    contMDiff_subtype_val
  have hd : ∀ x : disc, mfderiv (𝓡 2) (𝓡 2) (Subtype.val : disc → EuclideanSpace ℝ (Fin 2)) x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
    fun x => Manifold.mfderiv_opens_subtype_val _ x
  have hinj : ∀ x : disc, Function.Injective
      (mfderiv (𝓡 2) (𝓡 2) (Subtype.val : disc → EuclideanSpace ℝ (Fin 2)) x) := fun x => by
    rw [hd]
    exact Function.injective_id
  obtain ⟨γ, hγ⟩ := Riemannian.exists_metric_comap
    (Riemannian.flatMetric (EuclideanSpace ℝ (Fin 2))) hι hinj
  have h0 : Riemannian.HasConstantCurvature (Riemannian.flatMetric (EuclideanSpace ℝ (Fin 2))) 0 :=
    fun e he y hy u v huv => SpaceForm.sectionalCurvature_innerSL he hy huv
  refine ⟨γ, h0.of_comap hι hγ, fun x v w => (hγ x v w).trans ?_⟩
  exact congrArg₂ (fun a b : EuclideanSpace ℝ (Fin 2) => inner ℝ a b)
    (congrArg (fun l : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => l v) (hd x))
    (congrArg (fun l : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => l w) (hd x))

/-- The area of the disc is finite. -/
theorem isFiniteMeasure_disc {γ : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
    (fun x : disc => TangentSpace (𝓡 2) x)}
    (hγ : ∀ x (v w : EuclideanSpace ℝ (Fin 2)), γ.inner x v w = inner ℝ v w) :
    IsFiniteMeasure (Riemannian.volumeMeasure γ) := by
  let x₀ : disc := ⟨0, Metric.mem_ball_self one_pos⟩
  have hs : (chartAt (EuclideanSpace ℝ (Fin 2)) x₀).source = Set.univ :=
    Set.eq_univ_of_forall fun x => mem_chart_source (EuclideanSpace ℝ (Fin 2)) x
  have ht : chartAt (EuclideanSpace ℝ (Fin 2)) x₀ '' Set.univ ⊆ Metric.ball 0 1 := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  have hv : ∀ y ∈ chartAt (EuclideanSpace ℝ (Fin 2)) x₀ '' Set.univ,
      Riemannian.chartVolumeDensity γ (chartAt (EuclideanSpace ℝ (Fin 2)) x₀) y = 1 := by
    rintro _ ⟨x, -, rfl⟩
    have h := Riemannian.LocalModels.chartMetric_chartAt γ.inner x
    have h' : ∀ i j : Fin 2, Riemannian.AdmitsCompleteMetricWithCurvatureIn.chartMetric γ.inner
        (chartAt (EuclideanSpace ℝ (Fin 2)) x₀) (chartAt (EuclideanSpace ℝ (Fin 2)) x₀ x)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
            (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
      intro i j
      refine (congrArg (fun B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ =>
        B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) h).trans ?_
      refine (hγ x _ _).trans ?_
      simp [Matrix.one_apply, EuclideanSpace.inner_single_left]
    rw [Riemannian.chartVolumeDensity, funext₂ h']
    exact (congrArg (fun a : ℝ => ENNReal.ofReal √a) Matrix.det_one).trans (by simp)
  have hm : MeasurableSet (chartAt (EuclideanSpace ℝ (Fin 2)) x₀ '' Set.univ) := by
    rw [← hs, OpenPartialHomeomorph.image_source_eq_target]
    exact (chartAt (EuclideanSpace ℝ (Fin 2)) x₀).open_target.measurableSet
  refine ⟨?_⟩
  rw [Riemannian.volumeMeasure_apply_of_subset_source (chart_mem_atlas _ x₀) MeasurableSet.univ
    hs.ge]
  refine (setLIntegral_mono' hm fun y hy => (hv y hy).le).trans_lt ?_
  rw [setLIntegral_one]
  exact (measure_mono ht).trans_lt measure_ball_lt_top

/-- On the flat disc the Ricci potential is `n |z|² / 2` up to a constant: its second derivatives
make up for `2n` times the Kähler form. -/
theorem isKahlerPotential_disc {J : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hJ : ∀ v w, inner ℝ (J v) w = -(inner ℝ v (J w) : ℝ)) (n : ℕ) :
    ∃ γ : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : disc => TangentSpace (𝓡 2) x),
      (∀ x (v w : EuclideanSpace ℝ (Fin 2)), γ.inner x v w = inner ℝ v w) ∧
        ∃ c : ℝ, IsKahlerPotential γ (fun _ => J) (fun _ X Y => inner ℝ X (J Y)) n
          fun x => n / 2 * ‖(x : EuclideanSpace ℝ (Fin 2))‖ ^ 2 - c := by
  obtain ⟨γ, h0, hγ⟩ := exists_flatMetric_disc
  have hfin := isFiniteMeasure_disc hγ
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => n / 2 * ‖x‖ ^ 2
  have hf : ContDiff ℝ ∞ f := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hfm : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ fun x : disc => f x :=
    hf.contMDiff.comp contMDiff_subtype_val
  have hfi : Integrable (fun x : disc => f x) (Riemannian.volumeMeasure γ) := by
    refine (integrable_const (n / 2 : ℝ)).mono' hfm.continuous.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    have hx : ‖(x : EuclideanSpace ℝ (Fin 2))‖ < 1 := mem_ball_zero_iff.1 x.2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hx.le)
  let c : ℝ := ⨍ x : disc, f x ∂(Riemannian.volumeMeasure γ)
  refine ⟨γ, hγ, c, hfm.sub contMDiff_const, hfi.sub (integrable_const _),
    integral_sub_average _ _, fun x X Y => ⟨(hγ x X (J Y)).symm, ?_⟩⟩
  have h1 : (Riemannian.ricciTensor γ x X (J Y) : ℝ) = 0 :=
    (h0.ricciTensor_eq x X (J Y)).trans (by simp)
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun y => ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
          (0 : Fin 1) ((n : ℝ) • innerSL ℝ (J y))
        map_add' := fun y z => by
          ext v
          simp
        map_smul' := fun a y => by
          ext v
          simp
          ring }
  have hL : ∀ y v, L y v = n * inner ℝ (J y) (v 0) := fun y v => rfl
  have hm : ∀ (y : disc) (w : EuclideanSpace ℝ (Fin 2)),
      (mfderiv (𝓡 2) 𝓘(ℝ) (fun x : disc => f x - c) y : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) w =
        (n : ℝ) * inner ℝ (y : EuclideanSpace ℝ (Fin 2)) w := by
    intro y w
    have a1 : HasFDerivAt (fun x => f x - c) _ (y : EuclideanSpace ℝ (Fin 2)) :=
      ((hasStrictFDerivAt_norm_sq (y : EuclideanSpace ℝ (Fin 2))).hasFDerivAt.const_mul
        (n / 2 : ℝ)).sub_const c
    have a2 : HasMFDerivAt (𝓡 2) (𝓡 2) (Subtype.val : disc → EuclideanSpace ℝ (Fin 2)) y
        (mfderiv (𝓡 2) (𝓡 2) (Subtype.val : disc → EuclideanSpace ℝ (Fin 2)) y) :=
      (contMDiff_subtype_val.mdifferentiableAt one_ne_zero).hasMFDerivAt
    have a3 := (a1.hasMFDerivAt.comp y a2).mfderiv
    have a4 := congrArg (fun l : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
      (n / 2 : ℝ) * (2 * inner ℝ (y : EuclideanSpace ℝ (Fin 2)) (l w)))
        (Manifold.mfderiv_opens_subtype_val (I := 𝓡 2) disc y)
    refine (congrArg (fun l : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => l w) a3).trans
      (Eq.trans ?_ (a4.trans ?_))
    · have a5 : ∀ u, ((n / 2 : ℝ) • 2 • innerSL ℝ (y : EuclideanSpace ℝ (Fin 2))) u =
          n / 2 * (2 * inner ℝ (y : EuclideanSpace ℝ (Fin 2)) u) := fun u => by simp
      exact a5 _
    · rw [ContinuousLinearMap.id_apply]
      ring
  have h2 : (fun y : disc => ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace (𝓡 2) y) ℝ
      (0 : Fin 1) (-(mfderiv (𝓡 2) 𝓘(ℝ) (fun x : disc => f x - c) y).comp J)) =
        Manifold.pullback (𝓡 2) (𝓡 2) (Subtype.val : disc → EuclideanSpace ℝ (Fin 2)) L := by
    funext y
    refine Eq.trans ?_ (Manifold.pullback_subtypeVal_apply disc L y).symm
    refine ContinuousAlternatingMap.ext fun v => ?_
    have a : ∀ y w : EuclideanSpace ℝ (Fin 2),
        -((n : ℝ) * inner ℝ y (J w)) = n * inner ℝ (J y) w := fun y w => by
      rw [hJ]
      ring
    exact (congrArg Neg.neg (hm y (J (v 0)))).trans (a y (v 0))
  have h3 : Manifold.extDeriv (𝓡 2) (Manifold.pullback (𝓡 2) (𝓡 2)
      (Subtype.val : disc → EuclideanSpace ℝ (Fin 2)) L) x = _root_.extDeriv L x := by
    have a : Manifold.IsSmoothForm (𝓡 2) (M := EuclideanSpace ℝ (Fin 2)) L :=
      (Manifold.isSmoothForm_self_iff L).2 L.contDiff
    rw [Manifold.extDeriv_pullback a contMDiff_subtype_val]
    refine (Manifold.pullback_subtypeVal_apply disc _ x).trans ?_
    exact congrFun (Manifold.extDeriv_self (L : _ → _)) (x : EuclideanSpace ℝ (Fin 2))
  have h4 : _root_.extDeriv L (x : EuclideanSpace ℝ (Fin 2)) ![X, Y] =
      -(2 * n * inner ℝ X (J Y)) := by
    have a : ∀ (w : Fin 1 → EuclideanSpace ℝ (Fin 2)) v, fderiv ℝ (fun y => L y w)
        (x : EuclideanSpace ℝ (Fin 2)) v = n * inner ℝ (J v) (w 0) := by
      intro w v
      have b : HasFDerivAt (fun y => L y w) (((n : ℝ) • innerSL ℝ (w 0)).comp J)
          (x : EuclideanSpace ℝ (Fin 2)) := by
        refine (((n : ℝ) • innerSL ℝ (w 0)).comp J).hasFDerivAt.congr_of_eventuallyEq
          (Eventually.of_forall fun y => ?_)
        simp [hL, real_inner_comm]
      rw [b.fderiv]
      simp [real_inner_comm]
    rw [_root_.extDeriv_apply L.differentiableAt, Fin.sum_univ_two, a, a]
    have b : inner ℝ Y (J X) = -(inner ℝ X (J Y) : ℝ) := by rw [real_inner_comm, hJ]
    have e0 : (![X, Y] : Fin 2 → EuclideanSpace ℝ (Fin 2)) (Fin.succAbove 0 0) = Y := rfl
    have e1 : (![X, Y] : Fin 2 → EuclideanSpace ℝ (Fin 2)) (Fin.succAbove 1 0) = X := rfl
    simp only [Fin.removeNth, hJ, e0, e1]
    simp [b]
    ring
  have h5 := congrFun (congrArg (Manifold.extDeriv (𝓡 2)) h2) x
  have h6 : ∀ a b c d : ℝ, a = 0 → c = d → d = -b → a = b + c := fun a b c d h1 h2 h3 => by
    rw [h1, h2, h3]
    ring
  exact h6 _ _ _ _ h1 (congrArg (fun η : EuclideanSpace ℝ (Fin 2) [⋀^Fin 2]→L[ℝ] ℝ => η ![X, Y])
    (h5.trans h3)) h4

end RicciPotentials

/-! ### The formula of the connection on examples -/

section FormulaExamples

open Bundle
open scoped ComplexConjugate Laplacian

/-- In the cases of the source the operators of Hitchin's connection are given by his formula. -/
def ConnectionHasFormula : Prop :=
  ∀ (g n : ℕ) (d : ZMod n) (Q : QuantumModuli g n d) (k : ℕ+) u, HasSmoothModuli g n d →
    Q.IsProjectiveHitchinConnection k u → Q.HasExplicitFormula k u

/-- Hitchin's formula has the order and the symbol of his operators. -/
def FormulaHasSymbol : Prop :=
  ∀ (g n : ℕ) (d : ZMod n) (Q : QuantumModuli g n d) (k : ℕ+) u,
    Q.HasExplicitFormula k u → HasSymbol Q k u

/-- **The cases of the connection.** Its operators are given by Hitchin's formula for `SU(3)` in
degree one and over `CP³`; for `SU(2)` and trivial determinant in genus three the moduli space is
singular, and they solve Hitchin's equation and commute with the twists. -/
theorem isProjectiveHitchinConnection_cases (k : ℕ+) :
    (∀ (Q : QuantumModuli 2 3 1) u, Q.IsProjectiveHitchinConnection k u →
      Q.HasExplicitFormula k u) ∧
    (∀ (Q : QuantumModuli 2 2 0) u, Q.IsProjectiveHitchinConnection k u →
      Q.HasExplicitFormula k u) ∧
    (∀ (Q : QuantumModuli 3 2 0) u, Q.IsProjectiveHitchinConnection k u →
      Q.CommutesWithTwists k u) :=
  ⟨fun _ _ hu => hu.formula hasSmoothModuli_values.1,
    fun _ _ hu => hu.formula hasSmoothModuli_values.2.1,
    fun _ _ hu => hu.isTwistInvariant hasSmoothModuli_values.2.2.1⟩

/-- For rank two and odd degree the operators of Hitchin's connection are given by his formula. -/
theorem isProjectiveHitchinConnection_two_one (k : ℕ+) (Q : QuantumModuli 3 2 1)
    {u : Q.OperatorFamily} (hu : Q.IsProjectiveHitchinConnection k u) :
    Q.HasExplicitFormula k u :=
  hu.formula hasSmoothModuli_two_one.2

/-- **The formula of the connection at a holomorphic frame.** In the cases of the source its
operators are the values of Hitchin's formula; over the flat plane this has at a holomorphic frame
the value `k z̄² / 8`, for every Ricci potential `n |z|² / 2`. -/
theorem isProjectiveHitchinConnection_formula_at_frame :
    ConnectionHasFormula ∧
    ∀ k n : ℕ, k + n ≠ 0 → ∀ z : ℂ,
      hitchinOperatorValue (fun _ v => Complex.I * v) (fun _ _ => 0) id
        (fun s z v => fderiv ℝ s z v - k / 2 * conj z * v * s z) k n (fun (_ : Unit) _ => 1)
        (fun z v => n * (conj z * v).re) (fun z => Complex.I * n / 4 * conj z ^ 2) (fun _ => 1) z =
          k / 8 * conj z ^ 2 :=
  ⟨fun _ _ _ _ _ _ hM hu => hu.formula hM, fun k n hk z => hitchinOperatorValue_plane k n hk z⟩

/-- **The formula of the connection does not depend on the fields `X_r`**, but on the tensor
`∑ X_r ⊗ X_r` alone, here over the plane with any metric `exp L |dz|²`. -/
theorem isProjectiveHitchinConnection_formula_congr :
    ConnectionHasFormula ∧
    ∀ (R R' : ℕ) (X : Fin R → ℂ → ℂ) (Y : Fin R' → ℂ → ℂ), (∀ r, ContDiff ℝ ∞ (X r)) →
      (∀ r, ContDiff ℝ ∞ (Y r)) → (∀ z, ∑ r, X r z ^ 2 = ∑ r, Y r z ^ 2) →
      ∀ (θ : ℂ → ℂ →L[ℝ] ℝ) (L F : ℂ → ℝ) (k n : ℕ) (f s : ℂ → ℂ), ContDiff ℝ ∞ θ →
        ContDiff ℝ ∞ L → ContDiff ℝ ∞ s →
        hitchinOperatorValue (fun _ v => Complex.I * v) (planeDivergence L) id
            (covDeriv 𝓘(ℝ, ℂ) θ k) k n X (fun z v => fderiv ℝ F z v) f s =
          hitchinOperatorValue (fun _ v => Complex.I * v) (planeDivergence L) id
            (covDeriv 𝓘(ℝ, ℂ) θ k) k n Y (fun z v => fderiv ℝ F z v) f s :=
  ⟨fun _ _ _ _ _ _ hM hu => hu.formula hM, fun _ _ _ _ hX hY h _ _ F k n f _ hθ hL hs =>
    funext fun z => hitchinOperatorValue_congr hX hY h hθ hL F k n f hs z⟩

/-- **The formula of the connection solves Hitchin's equation**, here over the plane with any metric
`exp L |dz|²` and any Ricci potential `F`. -/
theorem isProjectiveHitchinConnection_formula_solves :
    ConnectionHasFormula ∧
    ∀ k n : ℕ, k + n ≠ 0 → ∀ θ L F f, IsPlaneSetting n θ L F f → ∀ s : ℂ → ℂ, ContDiff ℝ ∞ s →
      (∀ z, IsComplexLinearOver id (fun v => Complex.I * v) (covDeriv 𝓘(ℝ, ℂ) θ k s z)) →
      ∀ z, SatisfiesDeformationEquation id (fun v => Complex.I * v)
        (fun v => -Complex.I * Real.exp (L z) * conj v) (covDeriv 𝓘(ℝ, ℂ) θ k s z)
        (covDeriv 𝓘(ℝ, ℂ) θ k (hitchinOperatorValue (fun _ v => Complex.I * v) (planeDivergence L)
          id (covDeriv 𝓘(ℝ, ℂ) θ k) k n (fun (_ : Unit) _ => 1) (fun y v => fderiv ℝ F y v) f s)
            z) :=
  ⟨fun _ _ _ _ _ _ hM hu => hu.formula hM, fun _ _ hk _ _ _ _ h _ hs hol z =>
    satisfiesDeformationEquation_hitchinOperatorValue hk h hs hol z⟩

/-- **The potential in the formula of the connection, on the sphere** of curvature two: it is zero
for `n = 1`, and no other constant is one. -/
theorem isProjectiveHitchinConnection_potential_sphere :
    ConnectionHasFormula ∧
    ∀ J : Π x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x, (∀ x v, J x (J x v) = -v) →
      ∀ (n : ℕ) (c : ℝ),
        IsKahlerPotential (Riemannian.scaleMetric (Riemannian.sphereRoundMetric 2) (1 / 2)) J
          (fun x X Y =>
            (Riemannian.scaleMetric (Riemannian.sphereRoundMetric 2) (1 / 2)).inner x X (J x Y))
          n (fun _ => c) ↔ n = 1 ∧ c = 0 :=
  ⟨fun _ _ _ _ _ _ hM hu => hu.formula hM, fun _ hJ n c => isKahlerPotential_sphere hJ n c⟩

/-- **The potential in the formula of the connection, on the flat disc**: it is `n |z|² / 2` up to a
constant. -/
theorem isProjectiveHitchinConnection_potential_disc :
    ConnectionHasFormula ∧
    ∀ J : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      (∀ v w, inner ℝ (J v) w = -(inner ℝ v (J w) : ℝ)) → ∀ n : ℕ,
      ∃ γ : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
        (fun x : disc => TangentSpace (𝓡 2) x),
        (∀ x (v w : EuclideanSpace ℝ (Fin 2)), γ.inner x v w = inner ℝ v w) ∧
          ∃ c : ℝ, IsKahlerPotential γ (fun _ => J) (fun _ X Y => inner ℝ X (J Y)) n
            fun x => n / 2 * ‖(x : EuclideanSpace ℝ (Fin 2))‖ ^ 2 - c :=
  ⟨fun _ _ _ _ _ _ hM hu => hu.formula hM, fun _ hJ n => isKahlerPotential_disc hJ n⟩

/-- **The variation of the potential in the formula of the connection**: over the complex plane,
with complex structures that vary by `c' z̄` along a path `c`, the function `-√-1 v[F]` is
`-√-1 G'(c) c'` if `F` is the real part of a holomorphic function `G`. -/
theorem isProjectiveHitchinConnection_variation :
    ConnectionHasFormula ∧
    ∀ G : ℂ → ℂ, Differentiable ℂ G → ∀ (c : ℝ → ℂ) (hc : Differentiable ℝ c) (t : ℝ)
      (f : Unit → ℂ),
      IsPotentialVariation (fun c : ℝ → ℂ => Differentiable ℝ c) (fun _ _ _ _ z => Complex.I * z)
        (fun c _ t _ z => deriv c t * conj z) (fun z _ => (G z).re) c hc t f ↔
          f = fun _ => -Complex.I * (deriv G (c t) * deriv c t) :=
  ⟨fun _ _ _ _ _ _ hM hu => hu.formula hM, fun _ hG _ hc t f =>
    isPotentialVariation_holomorphic hG hc t f⟩

/-- **The meaning of `v[I] = G(v)ω` in Hitchin's formula.** Over the plane with any metric
`exp L |dz|²`, the formula for the tensor `∂_x ⊗ ∂_x` solves Hitchin's equation for the derivative
`c z̄` of the complex structure exactly when this is the contraction of the tensor with the form;
neither its half nor its double will do. -/
theorem hasExplicitFormula_contraction :
    FormulaHasSymbol ∧
    ∀ k n : ℕ, k + n ≠ 0 → ∀ θ L F f, IsPlaneSetting n θ L F f → ∀ s : ℂ → ℂ, ContDiff ℝ ∞ s →
      (∀ z, IsComplexLinearOver id (fun v => Complex.I * v) (covDeriv 𝓘(ℝ, ℂ) θ k s z)) →
      ∀ z, covDeriv 𝓘(ℝ, ℂ) θ k s z 1 ≠ 0 → ∀ c : ℂ,
        (SatisfiesDeformationEquation id (fun v => Complex.I * v) (fun v => c * conj v)
          (covDeriv 𝓘(ℝ, ℂ) θ k s z) (covDeriv 𝓘(ℝ, ℂ) θ k (hitchinOperatorValue
            (fun _ v => Complex.I * v) (planeDivergence L) id (covDeriv 𝓘(ℝ, ℂ) θ k) k n
              (fun (_ : Unit) _ => 1) (fun y v => fderiv ℝ F y v) f s) z) ↔
        IsContractionOfSquares (fun A B : ℂ => -(Real.exp (L z) * (conj A * B).im))
          (fun v => Complex.I * v) (fun v => c * conj v) fun _ : Unit => 1) := by
  refine ⟨fun _ _ _ Q _ _ h => hasSymbol_of_hasExplicitFormula Q h,
    fun k n hk θ L F f h s hs hol z hz c => ?_⟩
  have key := satisfiesDeformationEquation_hitchinOperatorValue hk h hs hol z
  have hlin : ∀ w, covDeriv 𝓘(ℝ, ℂ) θ k s z w = w * covDeriv 𝓘(ℝ, ℂ) θ k s z 1 := by
    intro w
    have h2 := hol z 1 Complex.I (mul_one _).symm
    have h3 : covDeriv 𝓘(ℝ, ℂ) θ k s z w = w.re * covDeriv 𝓘(ℝ, ℂ) θ k s z 1 +
        w.im * covDeriv 𝓘(ℝ, ℂ) θ k s z Complex.I := by
      have h4 : w = w.re • (1 : ℂ) + w.im • Complex.I := by simp
      simp only [covDeriv_complexPlane]
      conv_lhs => rw [h4]
      rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul]
      simp only [smul_eq_mul, Complex.real_smul]
      push_cast
      ring
    rw [h3, h2]
    linear_combination covDeriv 𝓘(ℝ, ℂ) θ k s z 1 * Complex.re_add_im w
  have h1 : IsContractionOfSquares (fun A B : ℂ => -(Real.exp (L z) * (conj A * B).im))
      (fun v => Complex.I * v) (fun v => c * conj v) (fun _ : Unit => 1) ↔
        c = -Complex.I * Real.exp (L z) := by
    rw [isContractionOfSquares_iff]
    refine ⟨fun h => ?_, ?_⟩
    · have := h 1
      simp at this
      rw [this, Complex.ofReal_exp]
      ring
    · rintro rfl v
      apply Complex.ext <;> simp
  rw [h1]
  refine ⟨fun h' => ?_, fun h => h ▸ key⟩
  have e1 := key 1 _ _ rfl rfl
  have e2 := h' 1 _ _ rfl rfl
  simp only [id, map_one, mul_one] at e1 e2
  rw [hlin] at e1 e2
  exact mul_right_cancel₀ hz (by linear_combination e2 - e1)

/-- **The level in Hitchin's formula** is `κ = kn / gcd(n, d)` for the `k`-th power of the line
bundle: `k` if the determinant is trivial, and `kn` if `n` and `d` are coprime. -/
theorem hasExplicitFormula_level (g n : ℕ) (d : ZMod n) (Q : QuantumModuli g n d) (k : ℕ+) :
    FormulaHasSymbol ∧
      (2 ≤ n → Nonempty (irreducibleModuli g n d) → ∀ κ : ℕ,
        (Q.HasLevel k κ ↔ κ * Nat.gcd n d.val = k * n)) ∧
      (d = 0 → Q.HasLevel k k) ∧ (Nat.Coprime d.val n → Q.HasLevel k (k * n)) := by
  have hn := Q.rank_pos
  have h0 : ampleMultiple n d * Nat.gcd n d.val = n := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have h1 := Nat.gcd_pos_of_pos_left d.val hn
  refine ⟨fun _ _ _ Q _ _ => hasSymbol_of_hasExplicitFormula Q, fun hn ⟨m⟩ κ => ?_, fun hd => ?_,
    fun hd => ?_⟩
  · have h2 : (k : ℕ) * n = k * ampleMultiple n d * Nat.gcd n d.val := by rw [mul_assoc, h0]
    rw [hasLevel_iff Q hn m, h2, Nat.mul_left_inj h1.ne']
  · have h2 := hasLevel_mul_ampleMultiple Q k
    have h3 : ampleMultiple n d = 1 := by
      subst hd
      simp [ampleMultiple, Nat.div_self hn]
    rwa [h3, mul_one] at h2
  · have h2 := hasLevel_mul_ampleMultiple Q k
    have h3 : ampleMultiple n d = n := by
      simp [ampleMultiple, Nat.gcd_comm n, Nat.Coprime.gcd_eq_one hd]
    rwa [h3] at h2

/-- Along the path `c'` the complex structure `I` of the moduli space has at the time `t` the
derivative `I v[I]`, where `v[I]` is its derivative along `c`. -/
def IsTurnedVariation {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)
    (c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)) (hc : IsSmoothMarkingCurve c)
    (c' : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)) (hc' : IsSmoothMarkingCurve c') (t : ℝ) : Prop :=
  ∀ m X, Q.complexStructureVariation c' hc' t m X =
    Q.complexStructure (c t) (hc.1 t) m (Q.complexStructureVariation c hc t m X)

/-- **The direction `√-1 v` in `f_G = -√-1 v[F]`** exists for every path in Teichmüller space: at
each time there is a path through the same point along which the complex structures of the moduli
space have the derivative `I v[I]`.  So the functions `f_G` exist as soon as the potentials `F` are
differentiable along the paths, and only then. -/
theorem hasExplicitFormula_variation (g n : ℕ) (d : ZMod n) (Q : QuantumModuli g n d) :
    FormulaHasSymbol ∧
      (∀ c hc t, ∃ c' hc', c' t = c t ∧ IsTurnedVariation Q c hc c' hc' t) ∧
      ∀ F : (SurfaceGroupExtension g →* SL(2, ℝ)) → irreducibleModuli g n d → ℝ,
        (∀ c hc t, ∃ f, IsPotentialVariation IsSmoothMarkingCurve
          (fun c hc t => Q.complexStructure (c t) (hc.1 t)) Q.complexStructureVariation F c hc t
            f) ↔
        ∀ c, IsSmoothMarkingCurve c → ∀ m, Differentiable ℝ fun t => F (c t) m := by
  have h1 : ∀ c hc t, ∃ c' hc', c' t = c t ∧ IsTurnedVariation Q c hc c' hc' t :=
    fun c hc t => FurtherNotions.HitchinFormula.exists_isRotatedVariation Q hc t
  refine ⟨fun _ _ _ Q _ _ => hasSymbol_of_hasExplicitFormula Q, h1, fun F => ⟨fun h c hc m t => ?_,
    fun h c hc t => ?_⟩⟩
  · obtain ⟨f, c', hc', -, hf⟩ := h c hc t
    obtain ⟨-, a, -, ha, -⟩ := hf m
    exact ha.differentiableAt
  · obtain ⟨c', hc', e, hJ⟩ := h1 c hc t
    exact ⟨_, c', hc', e, fun m => ⟨hJ m, _, _, (h c hc m t).hasDerivAt, (h c' hc' m t).hasDerivAt,
      rfl⟩⟩

end FormulaExamples

/-! ### The helpers on small examples -/

/-- A claim at the functions that vanish near a point says nothing about the identity, which
vanishes near no point. -/
theorem holdsWhereLocally_coordinate :
    HoldsWhereLocally {fun x : ℝ => (x : ℂ)} (fun s q => s q = 0) fun _ _ => False := by
  intro s hs U hU h p hp
  rw [Set.mem_singleton_iff] at hs
  subst hs
  have hU0 : U ⊆ {0} := fun q hq => Complex.ofReal_eq_zero.1 (h q hq)
  have : (0 : ℝ) ∈ interior ({0} : Set ℝ) := by
    have hp0 : p = 0 := hU0 hp
    exact interior_maximal hU0 hU (hp0 ▸ hp)
  simp at this

/-- It does at the positive part, which vanishes on an open set and not everywhere. -/
theorem not_holdsWhereLocally_posPart :
    ¬ HoldsWhereLocally {fun x : ℝ => ((max x 0 : ℝ) : ℂ)} (fun s q => s q = 0)
      fun _ _ => False := fun h =>
  h _ rfl (Set.Iio 0) isOpen_Iio (fun q hq => by simp [max_eq_right (le_of_lt (Set.mem_Iio.1 hq))])
    (-1) (Set.mem_Iio.2 (by norm_num))

/-- The derivative `y` of the coordinates `x + (i + τ) y` solves the equation for the shear
`J' z = -conj z` of their complex structures. -/
theorem satisfiesDeformationEquation_shear :
    SatisfiesDeformationEquation id (fun z : ℂ => Complex.I * z) (fun z => -(starRingEnd ℂ z))
      (fun z : ℂ => z) (fun z : ℂ => (z.im : ℂ)) := by
  intro w w' w'' h1 h2
  simp only [id] at h1 h2
  subst h1 h2
  apply Complex.ext <;> simp

/-- A complex structure that varies is not kept by the trivial connection. -/
theorem not_satisfiesDeformationEquation_zero :
    ¬ SatisfiesDeformationEquation id (fun z : ℂ => Complex.I * z) (fun z => -(starRingEnd ℂ z))
      (fun z : ℂ => z) (fun _ => 0) := by
  intro h
  simpa using h 1 Complex.I (-1) (by simp) (by simp)

/-- The second derivative has order at most two. -/
theorem hasOrderAtMostTwo_deriv_deriv :
    HasOrderAtMostTwo (id : ℝ → ℝ) (ContDiff ℝ ∞) {s | ContDiff ℝ ∞ s}
      (fun s => deriv (deriv s)) := by
  intro s hs a b e ha hb he p hap hbp hep
  simp only [id] at hap hbp hep ⊢
  have hA : ContDiff ℝ ∞ fun q => ((a q * b q : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (ha.mul hb)
  have hB : ContDiff ℝ ∞ fun q => (e q : ℂ) * s q := (Complex.ofRealCLM.contDiff.comp he).mul hs
  have hA1 := hA.differentiable (by simp)
  have hB1 := hB.differentiable (by simp)
  have hA2 := (contDiff_infty_iff_deriv.1 hA).2.differentiable (by simp)
  have hB2 := (contDiff_infty_iff_deriv.1 hB).2.differentiable (by simp)
  have hA0 : deriv (fun q => ((a q * b q : ℝ) : ℂ)) p = 0 := by
    have h := ((ha.differentiable (by simp) p).hasDerivAt.mul
      (hb.differentiable (by simp) p).hasDerivAt).ofReal_comp
    refine h.deriv.trans ?_
    simp [hap, hbp]
  have hprod : (fun q => ((a q * b q * e q : ℝ) : ℂ) * s q) =
      fun q => ((a q * b q : ℝ) : ℂ) * ((e q : ℂ) * s q) := by
    funext q
    push_cast
    ring
  have h1 : deriv (fun q => ((a q * b q : ℝ) : ℂ) * ((e q : ℂ) * s q)) =
      fun q => deriv (fun q => ((a q * b q : ℝ) : ℂ)) q * ((e q : ℂ) * s q) +
        ((a q * b q : ℝ) : ℂ) * deriv (fun q => (e q : ℂ) * s q) q :=
    funext fun q => deriv_fun_mul (hA1 q) (hB1 q)
  rw [hprod, h1, deriv_fun_add ((hA2 p).fun_mul (hB1 p)) ((hA1 p).fun_mul (hB2 p)),
    deriv_fun_mul (hA2 p) (hB1 p), deriv_fun_mul (hA1 p) (hB2 p), hA0]
  simp [hap, hep]

/-- The third derivative does not. -/
theorem not_hasOrderAtMostTwo_third :
    ¬ HasOrderAtMostTwo (id : ℝ → ℝ) (ContDiff ℝ ∞) {s | ContDiff ℝ ∞ s}
      (fun s => deriv (deriv (deriv s))) := by
  intro h
  have h0 := h (fun _ => (1 : ℂ)) (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ => (1 : ℂ)) id id id
    contDiff_id contDiff_id contDiff_id 0 rfl rfl rfl
  have e : (fun q : ℝ => ((id (id q) * id (id q) * id (id q) : ℝ) : ℂ) * 1) =
      fun q : ℝ => (q : ℂ) ^ 3 := by
    funext q
    simp
    ring
  have d : ∀ (n : ℕ) (x : ℝ), HasDerivAt (fun q : ℝ => (q : ℂ) ^ n) (n * (x : ℂ) ^ (n - 1)) x :=
    fun n x => ((Complex.ofRealCLM.hasDerivAt (x := x)).pow n).congr_deriv (by simp)
  rw [e] at h0
  beta_reduce at h0
  rw [show deriv (fun q : ℝ => (q : ℂ) ^ 3) = fun q : ℝ => 3 * (q : ℂ) ^ 2 from
      funext fun x => by simpa using (d 3 x).deriv,
    show deriv (fun q : ℝ => 3 * (q : ℂ) ^ 2) = fun q : ℝ => 6 * (q : ℂ) from
      funext fun x => ((d 2 x).const_mul 3).deriv.trans (by simp; ring)] at h0
  have h6 : deriv (fun q : ℝ => 6 * (q : ℂ)) 0 = 6 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul 6).deriv
  rw [h6] at h0
  norm_num at h0

/-- The linear functions and their slopes. -/
def IsLinearWith (f : ℝ → ℝ) (m : ℝ) : Prop :=
  ∀ x, f x = m * x

/-- On constants and linear functions the second derivative has the symbol `2 m²`. -/
theorem hasSecondOrderSymbol_deriv_deriv :
    HasSecondOrderSymbol (id : ℝ → ℝ) (fun f => ∃ m, IsLinearWith f m)
      {s : ℝ → ℂ | ∃ a, s = fun _ => a} (fun _ f m => IsLinearWith f m)
      (fun _ m => 2 * (m : ℂ) ^ 2) (fun s => deriv (deriv s)) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a, rfl⟩ f f' f'' ⟨m, hm⟩ ⟨m', hm'⟩ ⟨m'', hm''⟩ p h1 h2 h3
    exact hasOrderAtMostTwo_deriv_deriv _
      (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ => a) f f' f''
      ((funext hm : f = _) ▸ contDiff_const.mul contDiff_id)
      ((funext hm' : f' = _) ▸ contDiff_const.mul contDiff_id)
      ((funext hm'' : f'' = _) ▸ contDiff_const.mul contDiff_id) p h1 h2 h3
  · rintro _ ⟨a, rfl⟩ f - p m - hm
    have hd : ∀ x : ℝ, HasDerivAt (fun q : ℝ => (((f (id q)) ^ 2 : ℝ) : ℂ) * a)
        ((2 * m ^ 2 * x : ℝ) * a) x := fun x => by
      simp only [id, hm _]
      exact ((((hasDerivAt_id x).const_mul m).pow 2).ofReal_comp.mul_const a).congr_deriv
        (congrArg (fun z : ℝ => (z : ℂ) * a) (by simp; ring))
    show deriv (deriv fun q : ℝ => (((f (id q)) ^ 2 : ℝ) : ℂ) * a) p = 2 * (m : ℂ) ^ 2 * a
    rw [funext fun x => (hd x).deriv]
    exact ((((hasDerivAt_id p).const_mul (2 * m ^ 2)).ofReal_comp).mul_const a).deriv.trans
      (by simp)

/-- The cube of the coordinate excludes the third derivative, although its value on squares of
linear functions is zero. -/
theorem not_hasSecondOrderSymbol_third :
    ¬ HasSecondOrderSymbol (id : ℝ → ℝ) (fun f => ∃ m, IsLinearWith f m)
      {s : ℝ → ℂ | ∃ a, s = fun _ => a} (fun _ f m => IsLinearWith f m)
      (fun _ _ => 0) (fun s => deriv (deriv (deriv s))) := by
  intro h
  have h0 := h.1 (fun _ => (1 : ℂ)) ⟨1, rfl⟩ id id id ⟨1, fun x => (one_mul x).symm⟩
    ⟨1, fun x => (one_mul x).symm⟩ ⟨1, fun x => (one_mul x).symm⟩ 0 rfl rfl rfl
  have e : (fun q : ℝ => ((id (id q) * id (id q) * id (id q) : ℝ) : ℂ) * 1) =
      fun q : ℝ => (q : ℂ) ^ 3 := by
    funext q
    simp
    ring
  have d : ∀ (n : ℕ) (x : ℝ), HasDerivAt (fun q : ℝ => (q : ℂ) ^ n) (n * (x : ℂ) ^ (n - 1)) x :=
    fun n x => ((Complex.ofRealCLM.hasDerivAt (x := x)).pow n).congr_deriv (by simp)
  rw [e] at h0
  beta_reduce at h0
  rw [show deriv (fun q : ℝ => (q : ℂ) ^ 3) = fun q : ℝ => 3 * (q : ℂ) ^ 2 from
      funext fun x => by simpa using (d 3 x).deriv,
    show deriv (fun q : ℝ => 3 * (q : ℂ) ^ 2) = fun q : ℝ => 6 * (q : ℂ) from
      funext fun x => ((d 2 x).const_mul 3).deriv.trans (by simp; ring)] at h0
  have h6 : deriv (fun q : ℝ => 6 * (q : ℂ)) 0 = 6 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul 6).deriv
  rw [h6] at h0
  norm_num at h0

/-- Multiplication by the velocity is linear in it. -/
theorem isLinearAlong_deriv :
    IsLinearAlong (fun c : ℝ → ℝ => Differentiable ℝ c) (fun c t => deriv c t)
      (Set.univ : Set (Unit → ℂ)) (fun _ v s q => (v : ℂ) * s q) := by
  intro c c₁ c₂ _ _ _ t _ _ a b h s _ p
  simp only [h, smul_eq_mul]
  push_cast
  ring

/-- Multiplication by its square is not. -/
theorem not_isLinearAlong_sq :
    ¬ IsLinearAlong (fun c : ℝ → ℝ => Differentiable ℝ c) (fun c t => deriv c t)
      (Set.univ : Set (Unit → ℂ)) (fun _ v s q => (v : ℂ) ^ 2 * s q) := by
  intro h
  have := h (fun τ => 2 * τ) id id (differentiable_id.const_mul 2) differentiable_id
    differentiable_id 0 (by simp) (by simp) 1 1 (by simp; norm_num) (fun _ => 1) trivial ()
  simp at this
  norm_num at this

/-- Left multiplication commutes with the action of the circle on itself. -/
theorem commutesWithAction_mul (a : Circle) : CommutesWithAction Circle fun p : Circle => a * p :=
  fun c p => mul_left_comm a c p

/-- The inversion does not. -/
theorem not_commutesWithAction_inv : ¬ CommutesWithAction Circle fun p : Circle => p⁻¹ := by
  intro h
  have e : ((Circle.exp (π / 2) • (1 : Circle))⁻¹ : Circle) = Circle.exp (π / 2) • (1 : Circle)⁻¹ :=
    h (Circle.exp (π / 2)) 1
  have e' := congrArg (fun z : Circle => (z : ℂ).im) e
  simp [Circle.coe_exp, Complex.exp_mul_I] at e'
  norm_num at e'

/-- Multiplication by a constant commutes with every composition. -/
theorem commutesWithPullback_smul (a : ℂ) (e : ℝ → ℝ) :
    CommutesWithPullback Set.univ (fun (s : ℝ → ℂ) => a • s) e :=
  fun _ _ => rfl

/-- Multiplication by the coordinate does not commute with a translation. -/
theorem not_commutesWithPullback_coordinate :
    ¬ CommutesWithPullback Set.univ (fun (s : ℝ → ℂ) q => (q : ℂ) * s q) (fun q => q + 1) := by
  intro h
  simpa using congrFun (h (fun _ => 1) trivial) 0

/-- The constant families of a trivial bundle pass through all its vectors. -/
theorem hasMembersThrough_const :
    HasMembersThrough (fun _ : ℝ => True) (fun _ _ => (⊤ : Submodule ℂ (Bool → ℂ)))
      (fun T => ∀ x y, T x = T y) :=
  fun _ _ s _ _ => ⟨fun _ => s, fun _ _ => rfl, rfl⟩

/-- One family does not. -/
theorem not_hasMembersThrough_single :
    ¬ HasMembersThrough (fun _ : ℝ => True) (fun _ _ => (⊤ : Submodule ℂ (Bool → ℂ)))
      (fun T => T = fun _ _ => 1) := by
  intro h
  obtain ⟨T, rfl, e⟩ := h 0 trivial (fun b => cond b 1 0) trivial
    (fun e => one_ne_zero (congrFun e true))
  simpa using congrFun e false

/-- The pole at a missing point has no continuous extension among the functions on the line. -/
theorem continuousExtensions_inv :
    continuousExtensions (fun x : {x : ℝ // x ≠ 0} => (x : ℝ))
      {fun x : {x : ℝ // x ≠ 0} => ((x : ℝ)⁻¹ : ℂ)} = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun F hF =>
    not_hasContinuousExtension_inv ⟨F, hF.1, congrFun hF.2⟩

/-- The points of the complex plane without the origin. -/
abbrev PlanePoint : Type := {v : ℂ × ℂ // v ≠ 0}

/-- The point of the projective line: the span. -/
def lineOf (v : PlanePoint) : Submodule ℂ (ℂ × ℂ) :=
  ℂ ∙ v.1

/-- The powers of the linear forms. -/
def formPowers (k : ℕ+) : Set (PlanePoint → ℂ) :=
  Set.range fun l : ℂ × ℂ => fun v => (l.1 * v.1.1 + l.2 * v.1.2) ^ (k : ℕ)

theorem noCommonZero_formPowers (k : ℕ+) : NoCommonZero (formPowers k) := by
  rintro ⟨⟨a, b⟩, hv⟩
  rcases eq_or_ne a 0 with ha | ha
  · have hb : b ≠ 0 := fun hb => hv (by simp [ha, hb])
    exact ⟨_, ⟨(0, 1), rfl⟩, by simp [hb]⟩
  · exact ⟨_, ⟨(1, 0), rfl⟩, by simp [ha]⟩

/-- The bundle `O(1)` of the projective line is ample: in every degree the powers of the linear
forms separate the points. -/
theorem eventuallyEmbeds_formPowers : EventuallyEmbeds lineOf formPowers := by
  refine Filter.Eventually.of_forall fun k => ⟨noCommonZero_formPowers k, fun x y hxy => ?_⟩
  refine ⟨_, ⟨(x.1.2, -x.1.1), rfl⟩, by simp [mul_comm], fun e => hxy ?_⟩
  have e' : x.1.2 * y.1.1 + -x.1.1 * y.1.2 = 0 := pow_eq_zero_iff k.pos.ne' |>.1 e
  obtain ⟨⟨a, b⟩, hx⟩ := x
  obtain ⟨⟨a', b'⟩, hy⟩ := y
  simp only at e'
  refine Submodule.span_singleton_eq_span_singleton.2 ?_
  rcases eq_or_ne a 0 with ha | ha
  · have hb : b ≠ 0 := fun hb => hx (by simp [ha, hb])
    have ha' : a' = 0 := by simpa [ha, hb] using e'
    have hb' : b' ≠ 0 := fun hb' => hy (by simp [ha', hb'])
    exact ⟨Units.mk0 (b' / b) (div_ne_zero hb' hb), by simp [ha, ha', hb]⟩
  · have ha' : a' ≠ 0 := by
      intro ha'
      have hb' : b' = 0 := by simpa [ha, ha'] using e'
      exact hy (by simp [ha', hb'])
    refine ⟨Units.mk0 (a' / a) (div_ne_zero ha' ha), Prod.ext (by simp [ha]) ?_⟩
    simp only [Units.smul_mk0, Prod.smul_snd, smul_eq_mul]
    field_simp
    linear_combination e'

/-- The trivial bundle is not ample: constants have no common zero and separate nothing. -/
theorem not_eventuallyEmbeds_const :
    ¬ EventuallyEmbeds lineOf fun _ => Set.range fun a : ℂ => fun _ : PlanePoint => a := by
  intro h
  obtain ⟨k, -, hk⟩ := h.exists
  obtain ⟨F, ⟨a, rfl⟩, h1, h2⟩ := hk ⟨(1, 0), by simp⟩ ⟨(0, 1), by simp⟩ (by
    simp [lineOf, Submodule.span_singleton_eq_span_singleton])
  exact h2 h1

/-- Separation in one degree alone is no ampleness. -/
theorem not_eventuallyEmbeds_one_degree :
    ¬ EventuallyEmbeds lineOf fun k => {F | k = 1 ∧ F ∈ formPowers k} := by
  intro h
  obtain ⟨k₀, hk⟩ := Filter.eventually_atTop.1 h
  obtain ⟨F, ⟨hF, -⟩, -⟩ := (hk (k₀ + 1) (PNat.lt_add_right k₀ 1).le).1 ⟨(1, 0), by simp⟩
  exact (lt_of_le_of_lt (one_le : 1 ≤ k₀) (PNat.lt_add_right k₀ 1)).ne' hF

/-- The powers of the linear forms, except in the first degree, where the constants stand. -/
def formPowersFromTwo (k : ℕ+) : Set (PlanePoint → ℂ) :=
  if k = 1 then Set.range fun a : ℂ => fun _ => a else formPowers k

/-- Ampleness is asked in the large degrees only: it holds where the first degree alone fails to
separate, so it is not very ampleness. -/
theorem eventuallyEmbeds_fromTwo :
    EventuallyEmbeds lineOf formPowersFromTwo ∧
      ¬ SeparatesFibres lineOf (formPowersFromTwo 1) := by
  refine ⟨?_, fun h => ?_⟩
  · obtain ⟨k₀, hk⟩ := Filter.eventually_atTop.1 eventuallyEmbeds_formPowers
    refine Filter.eventually_atTop.2 ⟨max k₀ 2, fun k hk' => ?_⟩
    have h1 : k ≠ 1 := by
      rintro rfl
      exact absurd ((le_max_right k₀ 2).trans hk') (by decide)
    simp only [formPowersFromTwo, if_neg h1]
    exact hk k ((le_max_left _ _).trans hk')
  · obtain ⟨F, hF, h1, h2⟩ := h ⟨(1, 0), by simp⟩ ⟨(0, 1), by simp⟩ (by
      simp [lineOf, Submodule.span_singleton_eq_span_singleton])
    rw [formPowersFromTwo, if_pos rfl] at hF
    obtain ⟨a, rfl⟩ := hF
    exact h2 h1

/-- The twist by the trivial character relates every class to itself. -/
theorem isTwist_zero (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)) :
    QuantumModuli.IsTwist (fun _ => (0 : ZMod n)) (Quotient.mk'' ρ : SpecialUnitaryModuli g n d)
      (Quotient.mk'' ρ) := by
  refine ⟨ρ, ρ, rfl, rfl, fun x => ?_⟩
  have h : (specialUnitaryCentre n (0 : ZMod n)).1 = 1 := Subtype.ext (by
    simp [specialUnitaryCentre])
  rw [h, one_mul]

/-- A rotation is a lift of the twist by the zero character. -/
def rotationTwistLift (θ : ℝ) : Q.BundleLift (QuantumModuli.IsTwist fun _ => (0 : ZMod n)) where
  toHomeomorph := (rotationLift Q θ).toHomeomorph
  map_smul := (rotationLift Q θ).map_smul
  rel_proj p := by
    rw [((rotationLift Q θ).rel_proj p).trans (one_smul _ _)]
    induction Q.proj p using Quotient.inductionOn' with
    | h ρ => exact isTwist_zero ρ
  restrict := (rotationLift Q θ).restrict
  restrict_apply := (rotationLift Q θ).restrict_apply
  contMDiff_restrict := (rotationLift Q θ).contMDiff_restrict
  contMDiff_restrict_symm := (rotationLift Q θ).contMDiff_restrict_symm
  map_θ := (rotationLift Q θ).map_θ

/-- Scalar operators, among them the zero operators, commute with every twist. -/
theorem commutesWithTwists_scalar (k : ℕ+)
    (a : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) → ℂ) :
    Q.CommutesWithTwists k fun h v => a h v • LinearMap.id :=
  fun _ _ _ _ _ _ _ => rfl

open Classical in
/-- Multiplication by the indicator of one point does not commute with the twists, wherever a
section is non-zero there: a rotation, a lift of the zero twist, moves the point. -/
theorem not_commutesWithTwists_indicator {k : ℕ+}
    {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c) (t : ℝ)
    {s : Q.CircleBundle → ℂ} (hs : s ∈ Q.smoothSections k) {p : Q.CircleBundle} (hp : s p ≠ 0) :
    ¬ Q.CommutesWithTwists k fun _ _ =>
      LinearMap.mulLeft ℂ (fun q : Q.CircleBundle => if q = p then (1 : ℂ) else 0) := by
  intro h
  have hne : rotate Q (-π) p ≠ p := fun e => by
    have e' := Q.free (Circle.exp (-π)) p.1 (congrArg Subtype.val e)
    have := congrArg Subtype.val e'
    simp [Circle.coe_exp] at this
    norm_num at this
  have e := congrFun (h c hc t _ (rotationTwistLift Q π) s hs) (rotate Q (-π) p)
  have hr : (rotationTwistLift Q π).restrict (rotate Q (-π) p) = p := by
    show rotate Q π (rotate Q (-π) p) = p
    exact Subtype.ext (by simp [rotate, smul_smul])
  simp [Function.comp_apply, LinearMap.mulLeft_apply, hr, hne] at e
  exact hp e.symm

/-- The class of the trivial representation of the torus group in `SU(2)`. -/
def trivialClass : SpecialUnitaryModuli 1 2 (0 : ZMod 2) :=
  Quotient.mk'' ⟨fun _ => 1, fun r _ =>
    DFunLike.congr_fun (FreeGroup.ext_hom _ (1 : _ →* Matrix.specialUnitaryGroup (Fin 2) ℂ)
      fun x => by simp) r,
    Subtype.ext (by simp [specialUnitaryCentre])⟩

/-- A non-trivial character moves the trivial class. -/
theorem not_isTwist_trivialClass :
    ¬ QuantumModuli.IsTwist (fun x : Fin 1 × Fin 2 => if x.2 = 0 then (1 : ZMod 2) else 0)
      trivialClass trivialClass := by
  rintro ⟨ρ, ρ', h, h', he⟩
  obtain ⟨a, ha⟩ := Quotient.exact h
  obtain ⟨b, hb⟩ := Quotient.exact h'
  have hρ : ρ.1 (some ((0 : Fin 1), 0)) = 1 := by
    rw [← ha]
    exact smul_one a
  have hρ' : ρ'.1 (some ((0 : Fin 1), 0)) = 1 := by
    rw [← hb]
    exact smul_one b
  have e := he ((0 : Fin 1), 0)
  rw [hρ, hρ', mul_one] at e
  simp only [↓reduceIte] at e
  have e' := congrArg (fun z : Matrix.specialUnitaryGroup (Fin 2) ℂ => z.1 0 0) e
  simp only [specialUnitaryCentre, ZMod.val_one] at e'
  simp [Complex.exp_pi_mul_I] at e'
  norm_num at e'


/-- The trace of the value at a generator, a function on the moduli space. -/
def traceAt (x : Fin g × Fin 2) : SpecialUnitaryModuli g n d → ℂ :=
  fun m => Quotient.liftOn' m (fun ρ => Matrix.trace (ρ.1 (some x)).1) <| by
    rintro ρ ρ' ⟨a, rfl⟩
    show Matrix.trace (ConjAct.ofConjAct a * ρ'.1 (some x) * (ConjAct.ofConjAct a)⁻¹).1 = _
    rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.trace_mul_comm, ← mul_assoc,
      ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one, one_mul]

/-- Tensoring with a character `χ` multiplies the trace at `x` by `exp(2πiχ(x)/n)`. -/
theorem traceAt_twist {χ : Fin g × Fin 2 → ZMod n} {m m' : SpecialUnitaryModuli g n d}
    (h : QuantumModuli.IsTwist χ m m') (x : Fin g × Fin 2) :
    traceAt x m' = Complex.exp ((2 * π * (χ x).val / n : ℝ) * Complex.I) * traceAt x m := by
  obtain ⟨ρ, ρ', rfl, rfl, he⟩ := h
  show Matrix.trace (ρ'.1 (some x)).1 = _ * Matrix.trace (ρ.1 (some x)).1
  rw [he, Submonoid.coe_mul]
  simp [specialUnitaryCentre]

/-- A non-zero residue gives a factor other than `1`. -/
theorem exp_zmod_ne_one [NeZero n] {j : ZMod n} (hj : j ≠ 0) :
    Complex.exp ((2 * π * j.val / n : ℝ) * Complex.I) ≠ 1 := by
  intro e
  obtain ⟨l, hl⟩ := Complex.exp_eq_one_iff.1 e
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hl' := congrArg Complex.im hl
  simp only [Complex.mul_im, Complex.I_im, Complex.I_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.intCast_re, Complex.intCast_im, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    mul_zero, mul_one, zero_mul, add_zero, sub_zero] at hl'
  field_simp at hl'
  have h1 : ((j.val : ℤ) : ℝ) = ((l * n : ℤ) : ℝ) := by push_cast; linarith
  have h2 : (j.val : ℤ) = l * n := by exact_mod_cast h1
  have h3 : (j.val : ℤ) < n := by exact_mod_cast j.val_lt
  have h4 : (0 : ℤ) ≤ (j.val : ℤ) := Int.natCast_nonneg _
  have hn' : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rcases lt_trichotomy l 0 with hl0 | rfl | hl0
  · nlinarith
  · rw [zero_mul, Nat.cast_eq_zero, ZMod.val_eq_zero] at h2
    exact hj h2
  · nlinarith

/-- The squared absolute value of a trace is invariant under every twist, so multiplying by it,
an operator that is no scalar, commutes with all the twists. -/
theorem commutesWithTwists_traceNormSq (k : ℕ+) (x : Fin g × Fin 2) :
    Q.CommutesWithTwists k fun _ _ =>
      LinearMap.mulLeft ℂ
        (fun q : Q.CircleBundle => (Complex.normSq (traceAt x (Q.proj q.1)) : ℂ)) := by
  intro c hc t χ Ψ s hs
  funext q
  have e := traceAt_twist (Ψ.rel_proj q.1) x
  rw [← Ψ.restrict_apply] at e
  simp [e, Complex.normSq_eq_norm_sq, Complex.norm_exp]

/-- Only the values at the sections matter: of two families of operators that agree on the smooth
sections either both commute with the twists or neither does. -/
theorem commutesWithTwists_congr {k : ℕ+} {u u' : Q.OperatorFamily}
    (h : ∀ τ v, ∀ s ∈ Q.smoothSections k, u' τ v s = u τ v s) :
    Q.CommutesWithTwists k u' ↔ Q.CommutesWithTwists k u := by
  refine forall₅_congr fun c _ t χ Ψ => forall₂_congr fun s hs => ?_
  beta_reduce
  rw [h _ _ s hs, h _ _ _ (FurtherTheory.Faithful.comp_restrict_mem_smoothSections Ψ hs)]

/-- Multiplying by the trace itself does not commute with the lift of a twist whose character is
non-zero at the generator: it picks up the root of unity. -/
theorem not_commutesWithTwists_trace [NeZero n] {k : ℕ+}
    {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c) (t : ℝ)
    {x : Fin g × Fin 2} {χ : Fin g × Fin 2 → ZMod n} (hχ : χ x ≠ 0)
    (Ψ : Q.BundleLift (QuantumModuli.IsTwist χ)) {s : Q.CircleBundle → ℂ}
    (hs : s ∈ Q.smoothSections k) {p : Q.CircleBundle} (hp : s (Ψ.restrict p) ≠ 0)
    (hx : traceAt x (Q.proj p.1) ≠ 0) :
    ¬ Q.CommutesWithTwists k fun _ _ =>
      LinearMap.mulLeft ℂ (fun q : Q.CircleBundle => traceAt x (Q.proj q.1)) := by
  intro h
  have e := congrFun (h c hc t χ Ψ s hs) p
  simp only [Function.comp_apply, LinearMap.mulLeft_apply, Pi.mul_apply,
    Ψ.restrict_apply, traceAt_twist (Ψ.rel_proj p.1) x] at e
  have e' := mul_right_cancel₀ (b := s (Ψ.restrict p)) hp (by
    simpa only [Ψ.restrict_apply] using e)
  exact exp_zmod_ne_one hχ (mul_right_cancel₀ hx (by simpa using e'.symm))

/-- The curvature form is the one of the connection: `dθ(X, Y) = -ω(X, Y)` on lifts, so that the
curvature of `L` is `-√-1 ω`. -/
theorem curvatureForm_eq_neg_dθ
    {X Y : Π p : Q.CircleBundle, TangentSpace (𝓡 (moduliDim g n + 1)) p}
    (hX : ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)).tangent ∞
      fun p => (⟨p, X p⟩ : TangentBundle (𝓡 (moduliDim g n + 1)) Q.CircleBundle))
    (hY : ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)).tangent ∞
      fun p => (⟨p, Y p⟩ : TangentBundle (𝓡 (moduliDim g n + 1)) Q.CircleBundle))
    (p : Q.CircleBundle) :
    (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ) (fun q => Q.θ q (Y q)) p (X p)) : ℝ) -
        (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ) (fun q => Q.θ q (X q)) p (Y p)) : ℝ) -
        Q.θ p (VectorField.mlieBracket (𝓡 (moduliDim g n + 1)) X Y p) =
      -Q.curvatureForm (Q.projIrr p) (Q.dproj p (X p)) (Q.dproj p (Y p)) :=
  (Q.curvature X Y hX hY p).trans (by rw [neg_mul]; rfl)

/-- For trivial determinant Hitchin's connection has the `k + n` of the source: on `f²s` at a
zero of `f` its operators are `-(ω(J'X, X) + √-1 ω(J'X, JX)) / 4(k + n)` times `s`. -/
theorem isProjectiveHitchinConnection_zero_apply (Q : QuantumModuli g n (0 : ZMod n)) {k : ℕ+}
    {u : Q.OperatorFamily} (h : Q.IsProjectiveHitchinConnection k u)
    {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c) (t : ℝ)
    {s : Q.CircleBundle → ℂ} (hs : s ∈ Q.smoothSections k)
    {f : irreducibleModuli g n (0 : ZMod n) → ℝ} (hf : Q.IsSmoothFunction f) {p : Q.CircleBundle}
    {X : EuclideanSpace ℝ (Fin (moduliDim g n))} (hfp : f (Q.projIrr p) = 0)
    (hX : ∀ Y, Q.curvatureForm (Q.projIrr p) X Y = Q.dFunction f (Q.projIrr p) Y) :
    u (c t) (markingVelocity c t) (fun q => (f (Q.projIrr q) ^ 2 : ℝ) * s q) p =
      -((Q.curvatureForm (Q.projIrr p) (Q.complexStructureVariation c hc t (Q.projIrr p) X) X : ℂ) +
        Complex.I * Q.curvatureForm (Q.projIrr p)
          (Q.complexStructureVariation c hc t (Q.projIrr p) X)
          (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p) X)) /
        (4 * ((k : ℂ) + n)) * s p := by
  refine ((h.symbol c hc t).2 s hs f hf p X hfp hX).trans ?_
  simp only [hitchinSymbolValue, hitchinTensorValue, ZMod.val_zero, Nat.gcd_zero_right]
  generalize ((k : ℂ) + n) = w
  ring

/-- For a degree prime to the rank the same operators have `k + 1`: the anticanonical class is
then twice the generator. -/
theorem isProjectiveHitchinConnection_coprime_apply (Q : QuantumModuli g n d)
    (hd : Nat.Coprime d.val n) {k : ℕ+}
    {u : Q.OperatorFamily} (h : Q.IsProjectiveHitchinConnection k u)
    {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c) (t : ℝ)
    {s : Q.CircleBundle → ℂ} (hs : s ∈ Q.smoothSections k)
    {f : irreducibleModuli g n d → ℝ} (hf : Q.IsSmoothFunction f) {p : Q.CircleBundle}
    {X : EuclideanSpace ℝ (Fin (moduliDim g n))} (hfp : f (Q.projIrr p) = 0)
    (hX : ∀ Y, Q.curvatureForm (Q.projIrr p) X Y = Q.dFunction f (Q.projIrr p) Y) :
    u (c t) (markingVelocity c t) (fun q => (f (Q.projIrr q) ^ 2 : ℝ) * s q) p =
      -((Q.curvatureForm (Q.projIrr p) (Q.complexStructureVariation c hc t (Q.projIrr p) X) X : ℂ) +
        Complex.I * Q.curvatureForm (Q.projIrr p)
          (Q.complexStructureVariation c hc t (Q.projIrr p) X)
          (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p) X)) /
        (4 * ((k : ℂ) + 1)) * s p := by
  refine ((h.symbol c hc t).2 s hs f hf p X hfp hX).trans ?_
  simp only [hitchinSymbolValue, hitchinTensorValue, Nat.coprime_iff_gcd_eq_one.1 hd.symm,
    Nat.cast_one]
  generalize ((k : ℂ) + 1) = w
  ring

section MappingClasses

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] (Sg : Surface.ClosedOriented S g) {p : S} {q : ({p}ᶜ : Set S)}
  (μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g)

/-- Every mapping class of the punctured surface gives one of the closed surface. -/
theorem exists_forgetsTo (φ : Surface.Mod Sg.orientation ({p} : Set S)) :
    ∃ φ₀ : Surface.Mod Sg.orientation (∅ : Set S), ForgetsTo φ φ₀ := by
  induction φ using QuotientGroup.induction_on with
  | H f => exact ⟨_, f, ⟨f, f.2.1, Set.image_empty _⟩, rfl, rfl, rfl⟩

/-- It gives one only: forgetting the puncture is a map of mapping classes. -/
theorem forgetsTo_unique {φ : Surface.Mod Sg.orientation ({p} : Set S)}
    {a b : Surface.Mod Sg.orientation (∅ : Set S)} (ha : ForgetsTo φ a) (hb : ForgetsTo φ b) :
    a = b := by
  obtain ⟨f, f₀, hf, rfl, rfl⟩ := ha
  obtain ⟨f', f₀', hf', e, rfl⟩ := hb
  rw [Surface.Mod.mk_eq_mk_iff] at e ⊢
  obtain ⟨F, hF, hs, h0, h1⟩ := e.symm
  rw [hf, hf']
  exact ⟨F, fun t => ⟨(hF t).1, Set.image_empty _⟩, hs, h0, h1⟩

/-- It respects products. -/
theorem forgetsTo_mul {φ ψ : Surface.Mod Sg.orientation ({p} : Set S)}
    {a b : Surface.Mod Sg.orientation (∅ : Set S)} (ha : ForgetsTo φ a) (hb : ForgetsTo ψ b) :
    ForgetsTo (φ * ψ) (a * b) := by
  obtain ⟨f, f₀, hf, rfl, rfl⟩ := ha
  obtain ⟨k, k₀, hk, rfl, rfl⟩ := hb
  exact ⟨f * k, f₀ * k₀, by rw [Subgroup.coe_mul, Subgroup.coe_mul, hf, hk], rfl, rfl⟩

/-- The trivial class induces the trivial automorphism. -/
theorem induces_one : Surface.Mod.InducesExtensionAut Sg μ 1 1 :=
  map_one _

/-- Products of classes induce products. -/
theorem induces_mul {φ ψ : Surface.Mod Sg.orientation ({p} : Set S)}
    {α β : SurfaceGroupExtension.centreAut g} (ha : Surface.Mod.InducesExtensionAut Sg μ φ α)
    (hb : Surface.Mod.InducesExtensionAut Sg μ ψ β) :
    Surface.Mod.InducesExtensionAut Sg μ (φ * ψ) (α * β) := by
  unfold Surface.Mod.InducesExtensionAut at *
  rw [map_mul, ha, hb, Subgroup.coe_mul, QuotientGroup.mk_mul]

/-- Two automorphisms induced by one class differ by an inner one. -/
theorem exists_inner_of_induces {φ : Surface.Mod Sg.orientation ({p} : Set S)}
    {α β : SurfaceGroupExtension.centreAut g} (ha : Surface.Mod.InducesExtensionAut Sg μ φ α)
    (hb : Surface.Mod.InducesExtensionAut Sg μ φ β) :
    ∃ x, β = FlatConnection.SUnModuli.Sanity.innerCentreAut g x * α := by
  have e := (QuotientGroup.eq).1 (ha.symm.trans hb)
  obtain ⟨x, hx⟩ := e
  refine ⟨(α : MulAut (SurfaceGroupExtension g)) x, Subtype.ext (MulEquiv.ext fun y => ?_)⟩
  have hy : (β : MulAut (SurfaceGroupExtension g)) y =
      (α : MulAut (SurfaceGroupExtension g)) (x * y * x⁻¹) := by
    rw [← MulAut.conj_apply, hx, MulAut.mul_apply, MulAut.inv_apply, MulEquiv.apply_symm_apply]
  simp [hy, FlatConnection.SUnModuli.Sanity.innerCentreAut, map_mul, map_inv]

/-- So the action on the moduli space is that of the class, whichever automorphism represents
it. -/
theorem smul_eq_of_induces {φ : Surface.Mod Sg.orientation ({p} : Set S)}
    {α β : SurfaceGroupExtension.centreAut g} (ha : Surface.Mod.InducesExtensionAut Sg μ φ α)
    (hb : Surface.Mod.InducesExtensionAut Sg μ φ β) (x : SpecialUnitaryModuli g n d) :
    α • x = β • x := by
  obtain ⟨y, rfl⟩ := exists_inner_of_induces Sg μ ha hb
  rw [mul_smul, FlatConnection.SUnModuli.Sanity.innerCentreAut_smul_moduli]

/-- The identity induces the identity of the moduli space. -/
theorem one_mem_moduliKernel :
    (1 : Surface.Mod Sg.orientation (∅ : Set S)) ∈ moduliKernel Sg μ n d :=
  ⟨1, ⟨1, 1, rfl, rfl, rfl⟩, 1, induces_one Sg μ, one_smul _⟩

/-- A class over which every induced automorphism moves some point of the moduli space does not
induce its identity. -/
theorem notMem_moduliKernel {a : Surface.Mod Sg.orientation (∅ : Set S)}
    (h : ∀ φ α, ForgetsTo φ a → Surface.Mod.InducesExtensionAut Sg μ φ α →
      ∃ x : SpecialUnitaryModuli g n d, α • x ≠ x) :
    a ∉ moduliKernel Sg μ n d :=
  fun ⟨φ, hφ, α, hα, h'⟩ => let ⟨x, hx⟩ := h φ α hφ hα; hx (h' x)

/-- The classes that induce the identity of the moduli space are closed under products. -/
theorem mul_mem_moduliKernel {a b : Surface.Mod Sg.orientation (∅ : Set S)}
    (ha : a ∈ moduliKernel Sg μ n d) (hb : b ∈ moduliKernel Sg μ n d) :
    a * b ∈ moduliKernel Sg μ n d := by
  obtain ⟨φ, hφ, α, hα, h⟩ := ha
  obtain ⟨ψ, hψ, β, hβ, h'⟩ := hb
  exact ⟨φ * ψ, forgetsTo_mul Sg hφ hψ, α * β, induces_mul Sg μ hα hβ,
    fun x => by rw [mul_smul, h' x, h x]⟩

/-- The classes that induce the identity of the moduli space are closed under inverses, so with
products and the identity they form a subgroup, whichever classes over them are taken. -/
theorem inv_mem_moduliKernel {a : Surface.Mod Sg.orientation (∅ : Set S)}
    (ha : a ∈ moduliKernel Sg μ n d) : a⁻¹ ∈ moduliKernel Sg μ n d := by
  obtain ⟨φ, ⟨f, f₀, hf, rfl, rfl⟩, α, hα, h⟩ := ha
  exact ⟨(QuotientGroup.mk f)⁻¹, ⟨f⁻¹, f₀⁻¹, by simp [hf], rfl, rfl⟩, α⁻¹,
    Surface.Mod.InducesExtensionAut.inv hα, fun x => inv_smul_eq_iff.2 (h x).symm⟩

end MappingClasses

section Pushes

open Surface.PunctureMarking

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {g : ℕ} (Sg : Surface.ClosedOriented S g) {p : S} {q : ({p}ᶜ : Set S)}
  {μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g}
  {m : FundamentalGroup.Concat S q ≃* PresentedGroup {FreeGroup.mk (surfaceWord g)}}

/-- A class fixing the puncture that is the identity on the closed surface, as a push of the
puncture, induces automorphisms over inner automorphisms of the surface group. -/
theorem covers_inner_of_forgetsTo_one (hl : LiesOver μ m)
    {φ : Surface.Mod Sg.orientation ({p} : Set S)} (hφ : ForgetsTo φ 1)
    {α : SurfaceGroupExtension.centreAut g} (hα : Surface.Mod.InducesExtensionAut Sg μ φ α) :
    ∃ c, ∀ x, SurfaceGroupExtension.toSurfaceGroup g
        ((α : MulAut (SurfaceGroupExtension g)) x) =
      c * SurfaceGroupExtension.toSurfaceGroup g x * c⁻¹ := by
  obtain ⟨f, f₀, hf, rfl, hf₀⟩ := hφ
  have : PathConnectedSpace ({p}ᶜ : Set S) :=
    (Sg.isOfType.compl_of_closed (Set.finite_singleton p)).pathConnectedSpace
  obtain ⟨F, -, hs, hF₀, hF₁⟩ := (QuotientGroup.eq_one_iff f₀).1 hf₀
  let H : ContinuousMap.Homotopy ((f : S ≃ₜ S) : C(S, S)) (((1 : S ≃ₜ S)) : C(S, S)) :=
    { toFun := fun z => F z.1 z.2
      continuous_toFun := hs.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun x => (congrArg (fun e : S ≃ₜ S => e x) hF₀).trans
        (congrArg (fun e : S ≃ₜ S => e x) hf)
      map_one_left := fun x => congrArg (fun e : S ≃ₜ S => e x) hF₁ }
  let γ := PathConnectedSpace.somePath (Surface.puncturedHomeo f q) q
  let γ' : Path ((f : S ≃ₜ S) (q : S)) (q : S) := γ.map (inclusion p).continuous
  let δ : Path ((1 : S ≃ₜ S) (q : S)) (q : S) := Path.refl _
  let c : FundamentalGroup.Concat S q :=
    FundamentalGroup.Concat.mk (γ'.symm.trans ((H.evalAt (q : S)).trans δ))
  have h1 : ∀ u : FundamentalGroup.Concat S q,
      (1 : S ≃ₜ S).mulAutFundamentalGroup δ u = u := fun u => by
    obtain ⟨a, ha⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath u.unop)
    obtain rfl : FundamentalGroup.Concat.mk a = u := by rw [FundamentalGroup.Concat.mk, ha]; rfl
    refine (Homeomorph.mulAutFundamentalGroup_concatMk _ δ a).trans
      (Homeomorph.concatMk_eq_concatMk (Quotient.sound ?_))
    exact ⟨(Path.Homotopy.reflTrans _).trans (Path.Homotopy.transRefl a)⟩
  have key : ∀ w, SurfaceGroupExtension.toSurfaceGroup g
      (MulAut.congr μ (Surface.puncturedExtensionAut (Surface.puncturedHomeo f) f (fun _ => rfl) γ)
        w) = m c * SurfaceGroupExtension.toSurfaceGroup g w * (m c)⁻¹ := by
    intro w
    obtain ⟨z, rfl⟩ := μ.surjective w
    induction z using QuotientGroup.induction_on with
    | _ y =>
      have e : MulAut.congr μ (Surface.puncturedExtensionAut (Surface.puncturedHomeo f) f
          (fun _ => rfl) γ) (μ (QuotientGroup.mk y)) =
          μ (QuotientGroup.mk ((Surface.puncturedHomeo f).mulAutFundamentalGroup γ y)) := by
        simp only [MulAut.congr]
        exact congrArg μ (congrArg _ (μ.symm_apply_apply _))
      rw [e, hl, hl]
      let u : FundamentalGroup.Concat S (q : S) := FundamentalGroup.Concat.map (inclusion p) rfl y
      refine (congrArg m (a₂ := c * u * c⁻¹) ?_).trans
        ((map_mul m _ _).trans (congrArg₂ (· * ·) (map_mul m _ _) (map_inv m _)))
      obtain ⟨a, ha⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath y.unop)
      obtain rfl : FundamentalGroup.Concat.mk a = y := by rw [FundamentalGroup.Concat.mk, ha]; rfl
      have hf' : (f : S ≃ₜ S).mulAutFundamentalGroup γ' =
          MulAut.conj c * (1 : S ≃ₜ S).mulAutFundamentalGroup δ := by
        rw [← Homeomorph.mulAutFundamentalGroup_of_homotopy H δ]
        exact Homeomorph.mulAutFundamentalGroup_change_path _ _ _
      have hincl : FundamentalGroup.Concat.map (inclusion p) rfl
          ((Surface.puncturedHomeo f).mulAutFundamentalGroup γ (FundamentalGroup.Concat.mk a)) =
          (f : S ≃ₜ S).mulAutFundamentalGroup γ'
            (FundamentalGroup.Concat.mk (a.map (inclusion p).continuous)) := by
        rw [Homeomorph.mulAutFundamentalGroup_concatMk, concatMap_mk]
        refine Eq.trans ?_ (Homeomorph.mulAutFundamentalGroup_concatMk _ γ' _).symm
        refine congrArg FundamentalGroup.Concat.mk ?_
        ext t
        simp only [γ', Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply]
        erw [Path.trans_apply]
        split_ifs
        · rfl
        all_goals
          erw [Path.trans_apply]
          first
          | (rw [dif_pos (by assumption)]; rfl)
          | (rw [dif_neg (by assumption)]; rfl)
      rw [hincl, hf', MulAut.mul_apply, h1, MulAut.conj_apply]
      refine congrArg (c * · * c⁻¹) (Eq.trans ?_ (concatMap_mk (inclusion p) rfl a).symm)
      rfl
  obtain ⟨b, hb⟩ := QuotientGroup.eq.1
    ((Surface.diffeoExtensionClass_eq Sg μ f γ).symm.trans hα)
  refine ⟨m c * SurfaceGroupExtension.toSurfaceGroup g b, fun x => ?_⟩
  have hx : (α : MulAut (SurfaceGroupExtension g)) x =
      MulAut.congr μ (Surface.puncturedExtensionAut (Surface.puncturedHomeo f) f (fun _ => rfl) γ)
        (b * x * b⁻¹) := by
    rw [← MulAut.conj_apply, hb, ← MulAut.mul_apply, mul_inv_cancel_left]
  rw [hx, key, map_mul, map_mul, map_inv]
  group

omit [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] in
/-- An automorphism over a conjugation of the surface group is one of the extension up to powers
of the central generator. -/
theorem exists_conj_mul_centre_zpow {α : MulAut (SurfaceGroupExtension g)}
    {c : PresentedGroup {FreeGroup.mk (surfaceWord g)}}
    (h : ∀ x, SurfaceGroupExtension.toSurfaceGroup g (α x) =
      c * SurfaceGroupExtension.toSurfaceGroup g x * c⁻¹) :
    ∃ b, ∀ x, ∃ i : ℤ, α x = b * x * b⁻¹ * SurfaceGroupExtension.centre g ^ i := by
  obtain ⟨b, rfl⟩ := Surface.Mod.InducesExtensionAut.HalfTurn.toSurfaceGroup_surjective g c
  refine ⟨b, fun x => ?_⟩
  have hk : (b * x * b⁻¹)⁻¹ * α x ∈ (SurfaceGroupExtension.toSurfaceGroup g).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, h, map_mul, map_mul, map_inv]
    group
  rw [FlatConnection.SUnModuli.Sanity.ker_toSurfaceGroup] at hk
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 hk
  exact ⟨i, by rw [hi, mul_inv_cancel_left]⟩

/-- For `d = 0` the classes that are the identity on the closed surface act trivially on the
moduli space: which class over a class is taken makes no difference. -/
theorem smul_eq_self_of_forgetsTo_one (hl : LiesOver μ m)
    {φ : Surface.Mod Sg.orientation ({p} : Set S)} (hφ : ForgetsTo φ 1)
    {α : SurfaceGroupExtension.centreAut g} (hα : Surface.Mod.InducesExtensionAut Sg μ φ α)
    {n : ℕ} (x : SpecialUnitaryModuli g n (0 : ZMod n)) : α • x = x := by
  obtain ⟨c, hc⟩ := covers_inner_of_forgetsTo_one Sg hl hφ hα
  obtain ⟨b, hb⟩ := exists_conj_mul_centre_zpow hc
  induction x using Quotient.inductionOn' with
  | h ρ =>
    set ψ := PresentedGroup.toGroup ρ.2.1 with hψ
    have hJ : ψ (SurfaceGroupExtension.centre g) = 1 := by
      rw [hψ, SurfaceGroupExtension.centre, PresentedGroup.toGroup.of, ρ.2.2]
      exact Subtype.ext (by simp [specialUnitaryCentre])
    refine Quotient.sound' ⟨ConjAct.toConjAct (ψ b)⁻¹, Subtype.ext (funext fun o => ?_)⟩
    change ConjAct.ofConjAct (ConjAct.toConjAct (ψ b)⁻¹) * ρ.1 o *
      (ConjAct.ofConjAct (ConjAct.toConjAct (ψ b)⁻¹))⁻¹ = ψ ((α⁻¹).1 (PresentedGroup.of o))
    rw [ConjAct.ofConjAct_toConjAct, inv_inv]
    obtain ⟨i, hi⟩ := hb ((α⁻¹).1 (PresentedGroup.of o))
    rw [show (α : MulAut (SurfaceGroupExtension g)) ((α⁻¹).1 (PresentedGroup.of o)) =
      PresentedGroup.of o from MulEquiv.apply_symm_apply _ _] at hi
    have hi' := congrArg ψ hi
    rw [map_mul, map_mul, map_mul, map_inv, map_zpow, hJ, one_zpow, mul_one, hψ,
      PresentedGroup.toGroup.of] at hi'
    rw [hψ, hi']
    group

/-- Forgetting the puncture is onto: every mapping class of the closed surface has one fixing the
puncture over it, a representative followed by a push of the image of the puncture back to it. -/
theorem exists_forgetsTo_of (a : Surface.Mod Sg.orientation (∅ : Set S)) :
    ∃ φ : Surface.Mod Sg.orientation ({p} : Set S), ForgetsTo φ a := by
  induction a using QuotientGroup.induction_on with
  | H f₀ =>
    have : T2Space S := Sg.isOfType.isTopologicalManifold.t2Space
    have : PathConnectedSpace S := Sg.isOfType.pathConnectedSpace
    obtain ⟨F, r, hF, hs, h0, hr, -⟩ := Surface.exists_isotopy_tracking Sg.orientation
      (PathConnectedSpace.somePath ((f₀ : S ≃ₜ S) p) p)
      (fun _ => BoundarylessManifold.isInteriorPoint)
    have hp : F 1 ((f₀ : S ≃ₜ S) p) = p := by
      have := hr 1
      rw [r.target] at this
      exact this.symm
    have hmem : (F 1 * (f₀ : S ≃ₜ S)) ∈ Surface.diffeoGroup Sg.orientation ({p} : Set S) :=
      ⟨(mul_mem (hF 1) f₀.2).1, by
        change _ '' _ = _
        rw [Set.image_singleton]
        exact congrArg _ hp⟩
    refine ⟨QuotientGroup.mk ⟨_, hmem⟩, ⟨_, hmem⟩, ⟨_, mul_mem (hF 1) f₀.2⟩, rfl, rfl, ?_⟩
    refine (Surface.Mod.mk_eq_mk_iff.2 ⟨fun t => F t * (f₀ : S ≃ₜ S),
      fun t => mul_mem (hF t) f₀.2, ?_, ?_, rfl⟩).symm
    · exact hs.comp (contMDiff_fst.prodMk
        ((Surface.contMDiff_of_mem_diffeoGroup f₀.2).comp contMDiff_snd))
    · simp [h0]

/-- So for `d = 0` membership of the kernel of the action on the moduli space holds with every
class over the given one, as soon as with one. -/
theorem mem_moduliKernel_iff_forall (hl : LiesOver μ m) {n : ℕ}
    {a : Surface.Mod Sg.orientation (∅ : Set S)} :
    a ∈ moduliKernel Sg μ n (0 : ZMod n) ↔ ∀ φ α, ForgetsTo φ a →
      Surface.Mod.InducesExtensionAut Sg μ φ α →
        ∀ x : SpecialUnitaryModuli g n (0 : ZMod n), α • x = x := by
  constructor
  · rintro ⟨φ, hφ, α, hα, h⟩ φ' α' hφ' hα' x
    obtain ⟨f, f₀, hf, rfl, rfl⟩ := hφ
    obtain ⟨f', f₀', hf', rfl, e⟩ := hφ'
    have h1 : ForgetsTo (QuotientGroup.mk (f⁻¹ * f') : Surface.Mod Sg.orientation ({p} : Set S))
        (1 : Surface.Mod Sg.orientation (∅ : Set S)) :=
      ⟨f⁻¹ * f', f₀⁻¹ * f₀', by simp [hf, hf'], rfl, by
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, e, inv_mul_cancel]⟩
    have h2 := smul_eq_self_of_forgetsTo_one Sg hl h1
      (Surface.Mod.InducesExtensionAut.mul (Surface.Mod.InducesExtensionAut.inv hα) hα') x
    rwa [mul_smul, inv_smul_eq_iff, h] at h2
  · intro h
    obtain ⟨φ, hφ⟩ : ∃ φ : Surface.Mod Sg.orientation ({p} : Set S), ForgetsTo φ a :=
      exists_forgetsTo_of Sg a
    obtain ⟨α, hα⟩ := Surface.Mod.InducesExtensionAut.exists_induces hl φ
    exact ⟨φ, hφ, α, hα, h φ α hφ hα⟩

/-- For `d = 0` a class over the identity of the closed surface fixes the flat lines of every
connection: on Teichmüller space it composes with a conjugation, and it fixes the moduli space. -/
theorem fixesFlatLines_of_forgetsTo_one (hl : LiesOver μ m) {n : ℕ}
    {Q : QuantumModuli g n (0 : ZMod n)} {k : ℕ+} {u : Q.OperatorFamily}
    {hu : Q.IsHitchinOperator k u}
    {φ : Surface.Mod Sg.orientation ({p} : Set S)} (hφ : ForgetsTo φ 1)
    {α : SurfaceGroupExtension.centreAut g} (hα : Surface.Mod.InducesExtensionAut Sg μ φ α) :
    Q.FixesFlatLines k u hu α ∧
      ∀ τ, IsTeichmullerPoint τ → IsTeichmullerPoint (τ.comp α.1.toMonoidHom) := by
  obtain ⟨c, hc⟩ := covers_inner_of_forgetsTo_one Sg hl hφ hα
  obtain ⟨b, hb⟩ := exists_conj_mul_centre_zpow hc
  have hsame : ∀ τ, IsTeichmullerPoint τ → SameMarkedStructure τ (τ.comp α.1.toMonoidHom) := by
    intro τ hτ
    have e : τ.comp α.1.toMonoidHom =
        τ.comp (FlatConnection.SUnModuli.Sanity.innerCentreAut g b).1.toMonoidHom :=
      MonoidHom.ext fun x => by
        obtain ⟨i, hi⟩ := hb x
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hi, map_mul, map_zpow]
        rw [show τ (SurfaceGroupExtension.centre g) = 1 from hτ.1]
        simp [FlatConnection.SUnModuli.Sanity.innerCentreAut]
    rw [e]
    exact sameMarkedStructure_inner b hτ
  refine ⟨⟨
    { toHomeomorph := Homeomorph.refl _
      map_smul := fun _ _ => rfl
      rel_proj := fun r => (smul_eq_self_of_forgetsTo_one Sg hl hφ hα (Q.proj r)).symm
      restrict := Equiv.refl _
      restrict_apply := fun _ => rfl
      contMDiff_restrict := contMDiff_id
      contMDiff_restrict_symm := contMDiff_id
      map_θ := (idLift Q).map_θ }, fun T hT τ hτ => ?_⟩, fun τ hτ => (hsame τ hτ).2.1⟩
  obtain ⟨a, ha⟩ := hT.2.1 _ _ hτ (hsame τ hτ).2.1 (hsame τ hτ)
  exact ⟨a, fun h0 => (hT.1 _ (hsame τ hτ).2.1).2 (by rw [ha, h0, zero_smul]), ha⟩

end Pushes

open Surface in
/-- On the flat torus the elliptic involution of the pointed torus forgets to that of the torus,
which is not the image of the identity. -/
theorem forgetsTo_torus :
    ForgetsTo (QuotientGroup.mk PuncturedFlatTorus.neg :
        Surface.Mod (Manifold.FlatTorus.orientation 2)
          ({PuncturedFlatTorus.puncture} : Set (Manifold.FlatTorus 2))) (flatModHom (-1)) ∧
      ¬ ForgetsTo (1 : Surface.Mod (Manifold.FlatTorus.orientation 2)
          ({PuncturedFlatTorus.puncture} : Set (Manifold.FlatTorus 2))) (flatModHom (-1)) := by
  refine ⟨⟨PuncturedFlatTorus.neg, flatSL (-1), rfl, rfl, (flatModHom_apply _).symm⟩, fun h => ?_⟩
  have e := forgetsTo_unique flatTorusClosedOriented h ⟨1, 1, rfl, rfl, rfl⟩
  have e' := flatModHom_injective (e.trans (map_one flatModHom).symm)
  exact absurd (congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) ℤ => A.1 0 0) e') (by simp)

section Torus

open Surface PunctureMarking PuncturedFlatTorus
open Manifold (FlatTorus)

variable {μ : PuncturedExtension puncture baseOff ≃* SurfaceGroupExtension 1}
  {m : FundamentalGroup.Concat (FlatTorus 2) baseOff.1 ≃*
    PresentedGroup {FreeGroup.mk (surfaceWord 1)}}

/-- The homomorphism of a point of the variety for `d = 0` kills the central generator. -/
theorem toGroup_centre_eq_one
    (ρ : centralHolonomyVariety 1 (Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (specialUnitaryCentre 2 0)) :
    PresentedGroup.toGroup ρ.2.1 (SurfaceGroupExtension.centre 1) = 1 := by
  rw [SurfaceGroupExtension.centre, PresentedGroup.toGroup.of, ρ.2.2]
  exact Subtype.ext (by simp [specialUnitaryCentre])

/-- For `SU(2)` and `d = 0` the elliptic involution of the torus induces the identity of the
moduli space: a commuting pair is conjugate to the pair of the inverses.  So a class other than
the identity lies in the kernel. -/
theorem flatNeg_mem_moduliKernel (hl : LiesOver μ m) :
    flatModHom (-1) ∈ moduliKernel flatTorusClosedOriented μ 2 (0 : ZMod 2) ∧
      flatModHom (-1) ≠ 1 := by
  obtain ⟨-, α, hα, hw⟩ := (Mod.InducesExtensionAut.Torus.flatNeg_induces_inversion).2 μ m hl
  refine ⟨⟨_, forgetsTo_torus.1, α, hα, fun x => ?_⟩, fun e => ?_⟩
  swap
  · have e' := flatModHom_injective (e.trans (map_one flatModHom).symm)
    exact absurd (congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) ℤ => A.1 0 0) e') (by simp)
  induction x using Quotient.inductionOn' with
  | h ρ =>
    set ψ := PresentedGroup.toGroup ρ.2.1 with hψdef
    have hJ := toGroup_centre_eq_one ρ
    have hinv : ∀ y, ψ ((α⁻¹).1 y) = (ψ y)⁻¹ := fun y => by
      have h := hw ((α⁻¹).1 y)
      rw [show (α : MulAut (SurfaceGroupExtension 1)) ((α⁻¹).1 y) = y from
        MulEquiv.apply_symm_apply _ y] at h
      have hk : SurfaceGroupExtension.toSurfaceGroup 1 ((α⁻¹).1 y * y) = 1 :=
        (Mod.InducesExtensionAut.Torus.toSurfaceGroup_eq_of_winding (m := m) (v := 1)
          (by rw [map_mul, map_one, h, mul_inv_cancel])).trans (map_one _)
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1
        ((FlatConnection.SUnModuli.Sanity.ker_toSurfaceGroup 1).le (MonoidHom.mem_ker.2 hk))
      have h' := congrArg ψ hi
      rw [map_zpow, hJ, one_zpow, map_mul] at h'
      exact eq_inv_of_mul_eq_one_left h'.symm
    have hcomm : ρ.1 (some (0, 0)) * ρ.1 (some (0, 1)) = ρ.1 (some (0, 1)) * ρ.1 (some (0, 0)) := by
      have h := congrArg ψ Mod.InducesExtensionAut.Torus.centre_eq
      rw [hJ] at h
      simp only [map_mul, map_inv, hψdef, PresentedGroup.toGroup.of] at h
      exact mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 h.symm)
    obtain ⟨K, hA, hB⟩ := Matrix.SpecialUnitaryGroup.exists_conj_inv_of_commute _ _ hcomm
    refine Quotient.sound' ⟨ConjAct.toConjAct K, Subtype.ext (funext fun o => ?_)⟩
    change ConjAct.ofConjAct (ConjAct.toConjAct K) * ρ.1 o *
      (ConjAct.ofConjAct (ConjAct.toConjAct K))⁻¹ = ψ ((α⁻¹).1 (PresentedGroup.of o))
    rw [hinv, hψdef, PresentedGroup.toGroup.of, ConjAct.ofConjAct_toConjAct]
    rcases o with - | ⟨i, j⟩
    · have h1 : ρ.1 none = 1 := (PresentedGroup.toGroup.of ρ.2.1).symm.trans hJ
      rw [h1, mul_one, mul_inv_cancel, inv_one]
    · fin_cases i
      fin_cases j
      · exact hA
      · exact hB

/-- A shear of the torus does not: it carries `(-1, 1)` to `(-1, -1)`, whichever class of the
punctured torus over it is taken. -/
theorem flatShear_notMem_moduliKernel (hl : LiesOver μ m) :
    flatModHom (FlatTorusShear.shear 1) ∉
      moduliKernel flatTorusClosedOriented μ 2 (0 : ZMod 2) := by
  rintro ⟨φ, ⟨f, f₀, hf, rfl, hf₀⟩, α, hα, hfix⟩
  obtain ⟨F, -, hs, hF₀, hF₁⟩ :=
    Mod.mk_eq_mk_iff.1 ((flatModHom_apply (FlatTorusShear.shear 1)).symm.trans hf₀.symm)
  let H : (((flatSL (FlatTorusShear.shear 1) :
      diffeoGroup (FlatTorus.orientation 2) (∅ : Set (FlatTorus 2))) :
        FlatTorus 2 ≃ₜ FlatTorus 2) : C(FlatTorus 2, FlatTorus 2)).Homotopy
      ((f : FlatTorus 2 ≃ₜ FlatTorus 2) : C(FlatTorus 2, FlatTorus 2)) :=
    { toFun := fun z => F z.1 z.2
      continuous_toFun := hs.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun x => congrArg (fun e : FlatTorus 2 ≃ₜ FlatTorus 2 => e x) hF₀
      map_one_left := fun x => (congrArg (fun e : FlatTorus 2 ≃ₜ FlatTorus 2 => e x) hF₁).trans
        (congrArg (fun e : FlatTorus 2 ≃ₜ FlatTorus 2 => e x) hf) }
  have hw : ∀ z, winding m ((α : MulAut (SurfaceGroupExtension 1)) z) =
      ((winding m z).1 * (winding m z).2, (winding m z).2) := fun z =>
    (winding_apply_of_induces hl f _ (FlatTorusShear.flatSL_shear_base 1) H hα z).trans
      ((coord_map_shear 1 _).trans (by rw [zpow_one]; rfl))
  set A := (specialUnitaryCentre 2 (1 : ZMod 2)).1 with hAdef
  let ψ : SurfaceGroupExtension 1 →* Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    (zpowersHom _ A).comp ((MonoidHom.fst _ _).comp (winding m))
  have hJ : ψ (SurfaceGroupExtension.centre 1) = (specialUnitaryCentre 2 (0 : ZMod 2)).1 := by
    have h0 : winding m (SurfaceGroupExtension.centre 1) = 1 := by
      change coord (m.symm _) = 1
      rw [FlatConnection.SUnModuli.Sanity.toSurfaceGroup_centre]
      exact (congrArg coord (map_one m.symm)).trans (map_one coord)
    change zpowersHom _ A (winding m (SurfaceGroupExtension.centre 1)).1 = _
    rw [h0, Prod.fst_one, map_one]
    exact Subtype.ext (by simp [specialUnitaryCentre])
  obtain ⟨K, hK⟩ := Quotient.exact' (hfix (Quotient.mk''
    ⟨_, FlatConnection.SUnModuli.Sanity.hom_mem ψ hJ⟩))
  have hK' : ∀ o, ConjAct.ofConjAct K * ψ (PresentedGroup.of o) * (ConjAct.ofConjAct K)⁻¹ =
      ψ ((α⁻¹).1 (PresentedGroup.of o)) := fun o => by
    have h := congrFun (congrArg Subtype.val hK) o
    refine h.trans ?_
    change PresentedGroup.toGroup _ _ = _
    exact PresentedGroup.toGroup.unique _ ψ (fun _ => rfl) |>.symm
  have hall : ∀ y, ConjAct.ofConjAct K * ψ y * (ConjAct.ofConjAct K)⁻¹ = ψ ((α⁻¹).1 y) :=
    DFunLike.congr_fun (PresentedGroup.ext
      (φ := (MulAut.conj (ConjAct.ofConjAct K)).toMonoidHom.comp ψ)
      (ψ := ψ.comp (α⁻¹).1.toMonoidHom) hK')
  obtain ⟨y, hy⟩ := Mod.InducesExtensionAut.Torus.exists_winding_eq (m := m) 0 1
  have h1 : winding m ((α⁻¹).1 y) = (Multiplicative.ofAdd (-1), Multiplicative.ofAdd 1) := by
    have h := hw ((α⁻¹).1 y)
    rw [show (α : MulAut (SurfaceGroupExtension 1)) ((α⁻¹).1 y) = y from
      MulEquiv.apply_symm_apply _ y, hy] at h
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h
    simp only at h2 h3
    refine Prod.ext ?_ h3.symm
    rw [← h3] at h2
    refine Multiplicative.toAdd.injective ?_
    have h4 := congrArg Multiplicative.toAdd h2
    simp at h4 ⊢
    omega
  have h := hall y
  simp only [ψ, MonoidHom.comp_apply, MonoidHom.coe_fst, hy, h1, zpowersHom_apply, toAdd_ofAdd,
    zpow_zero, mul_one, mul_inv_cancel, zpow_neg, zpow_one] at h
  have h' := congrArg (fun z : Matrix.specialUnitaryGroup (Fin 2) ℂ => z.1 0 0)
    (inv_eq_one.1 h.symm)
  simp [hAdef, specialUnitaryCentre, show (1 : ZMod 2).val = 1 from rfl, -ZMod.natCast_val,
    Complex.exp_pi_mul_I] at h'
  norm_num at h'

/-- Markings of the punctured torus exist, so the two values are of classes in a real kernel: it
holds the elliptic involution, which is not the identity, and not the shear. -/
theorem exists_marking_moduliKernel_torus :
    ∃ μ : PuncturedExtension puncture baseOff ≃* SurfaceGroupExtension 1,
      flatModHom (-1) ∈ moduliKernel flatTorusClosedOriented μ 2 (0 : ZMod 2) ∧
        flatModHom (-1) ≠ 1 ∧
        flatModHom (FlatTorusShear.shear 1) ∉
          moduliKernel flatTorusClosedOriented μ 2 (0 : ZMod 2) := by
  obtain ⟨μ, m, hl⟩ := Mod.InducesExtensionAut.Torus.exists_marking
  exact ⟨μ, (flatNeg_mem_moduliKernel hl).1, (flatNeg_mem_moduliKernel hl).2,
    flatShear_notMem_moduliKernel hl⟩

end Torus

/-- One element over a class with the property is enough. -/
theorem imagesOf_two_lifts :
    imagesOf (fun (_ : Bool) (_ : Unit) => True) (fun b => b = true) = Set.univ :=
  Set.eq_univ_of_forall fun _ => ⟨true, trivial, rfl⟩

/-- The element with the property has to lie over the class. -/
theorem imagesOf_graph : imagesOf (fun b c : Bool => b = c) (fun b => b = true) = {true} :=
  Set.ext fun _ => ⟨fun ⟨_, e, h⟩ => e.symm.trans h, fun h => ⟨true, h.symm, rfl⟩⟩

/-- The centre of `SU(n)` is indexed additively by `ZMod n`. -/
theorem specialUnitaryCentre_natCast_mul [NeZero n] (c : ℕ) (d : ZMod n) :
    (specialUnitaryCentre n ((c : ZMod n) * d)).1 = (specialUnitaryCentre n d).1 ^ c := by
  refine Subtype.ext ?_
  simp only [specialUnitaryCentre, SubmonoidClass.coe_pow, smul_pow, one_pow, ← Complex.exp_nat_mul]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hv : ((c : ZMod n) * d).val = c * d.val % n := by
    rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
  have hm : ((c * d.val % n : ℕ) : ℂ) = (c : ℂ) * d.val - n * ((c * d.val / n : ℕ) : ℂ) := by
    have h := congrArg (Nat.cast : ℕ → ℂ) (Nat.mod_add_div (c * d.val) n)
    push_cast at h
    linear_combination h
  generalize c * d.val / n = q at hm
  refine ⟨-(q : ℤ), ?_⟩
  rw [hv]
  push_cast
  rw [hm]
  field_simp
  ring

/-- An automorphism that multiplies every generator by a power of the central one, as the pushes
of the puncture do, acts on the moduli space as the tensor product with a character. -/
theorem isTwist_of_central [NeZero n] (α : SurfaceGroupExtension.centreAut g)
    (c : Fin g × Fin 2 → ℕ)
    (hα : ∀ x, (α⁻¹).1 (PresentedGroup.of (some x)) =
      SurfaceGroupExtension.centre g ^ c x * PresentedGroup.of (some x))
    (m : SpecialUnitaryModuli g n d) :
    QuantumModuli.IsTwist (fun x => (c x : ZMod n) * d) m (α • m) := by
  induction m using Quotient.inductionOn' with
  | h ρ =>
    refine ⟨ρ, α • ρ, rfl, rfl, fun x => ?_⟩
    change PresentedGroup.toGroup ρ.2.1 ((α⁻¹).1 (PresentedGroup.of (some x))) = _
    rw [hα, map_mul, map_pow, SurfaceGroupExtension.centre, PresentedGroup.toGroup.of,
      PresentedGroup.toGroup.of, ρ.2.2, specialUnitaryCentre_natCast_mul]

/-- So for `d = 0` such automorphisms act trivially, and the closed surface's mapping class group
acts on the moduli space itself. -/
theorem smul_eq_self_of_central [NeZero n] (α : SurfaceGroupExtension.centreAut g)
    (c : Fin g × Fin 2 → ℕ)
    (hα : ∀ x, (α⁻¹).1 (PresentedGroup.of (some x)) =
      SurfaceGroupExtension.centre g ^ c x * PresentedGroup.of (some x))
    (m : SpecialUnitaryModuli g n (0 : ZMod n)) : α • m = m := by
  induction m using Quotient.inductionOn' with
  | h ρ =>
    refine congrArg Quotient.mk'' (Subtype.ext <| funext fun o => ?_)
    change PresentedGroup.toGroup ρ.2.1 ((α⁻¹).1 (PresentedGroup.of o)) = ρ.1 o
    rcases o with - | x
    · change PresentedGroup.toGroup ρ.2.1 ((α⁻¹).1 • SurfaceGroupExtension.centre g) = _
      rw [(α⁻¹).2, SurfaceGroupExtension.centre, PresentedGroup.toGroup.of]
    · rw [hα, map_mul, map_pow, SurfaceGroupExtension.centre, PresentedGroup.toGroup.of,
        PresentedGroup.toGroup.of, ρ.2.2]
      have h : (specialUnitaryCentre n (0 : ZMod n)).1 = 1 := Subtype.ext (by
        simp [specialUnitaryCentre])
      rw [h, one_pow, one_mul]

/-- The class of the representation sending `a` to `-1` and `b` to `1`. -/
theorem exists_isTwist_trivialClass :
    ∃ m, QuantumModuli.IsTwist (fun x : Fin 1 × Fin 2 => if x.2 = 0 then (1 : ZMod 2) else 0)
        trivialClass m ∧ traceAt ((0 : Fin 1), 0) m = -2 ∧ m ≠ trivialClass := by
  set e : Option (Fin 1 × Fin 2) → Matrix.specialUnitaryGroup (Fin 2) ℂ := fun o =>
    o.elim 1 fun x => (specialUnitaryCentre 2 (if x.2 = 0 then (1 : ZMod 2) else 0)).1 with he
  have h0 : (specialUnitaryCentre 2 (0 : ZMod 2)).1 = 1 :=
    Subtype.ext (by simp [specialUnitaryCentre])
  have hrel : ∀ r ∈ surfaceExtensionRels 1, FreeGroup.lift e r = 1 := by
    rintro r (rfl | ⟨x, rfl⟩)
    · simp only [surfaceWord, List.finRange_succ, List.finRange_zero, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, FreeGroup.map.mk, List.map_cons,
        map_mul, map_inv, FreeGroup.lift_mk, List.prod_cons, List.prod_nil, mul_one, cond,
        FreeGroup.lift_apply_of]
      simp [he, h0]
    · simp [he]
  have ht : traceAt ((0 : Fin 1), (0 : Fin 2)) (Quotient.mk'' (α := _)
      ⟨e, hrel, h0.symm⟩ : SpecialUnitaryModuli 1 2 (0 : ZMod 2)) = -2 := by
    show Matrix.trace (e (some ((0 : Fin 1), 0))).1 = -2
    simp [he, specialUnitaryCentre, show (1 : ZMod 2).val = 1 from rfl, -ZMod.natCast_val]
  refine ⟨_, ⟨_, ⟨e, hrel, h0.symm⟩, rfl, rfl, fun x => ?_⟩, ht, fun h => ?_⟩
  · simp [he]
  · rw [h] at ht
    change Matrix.trace ((1 : Matrix.specialUnitaryGroup (Fin 2) ℂ)).1 = -2 at ht
    norm_num at ht

open Surface.Mod.InducesExtensionAut.GenusTwo in
/-- Value for `d ≠ 0`: in genus two an automorphism over the identity of the surface group, as a
push of the puncture induces, moves a point of the moduli space of `SU(2)` with holonomy `-1`. So
not every class over a class that induces the identity can be asked to fix the moduli space. -/
theorem exists_covers_id_moves : ∃ (α : SurfaceGroupExtension.centreAut 2)
    (m : SpecialUnitaryModuli 2 2 (1 : ZMod 2)),
    (∀ x, SurfaceGroupExtension.toSurfaceGroup 2 ((α : MulAut (SurfaceGroupExtension 2)) x) =
      SurfaceGroupExtension.toSurfaceGroup 2 x) ∧ α • m ≠ m := by
  let T (e : ℤ) : SurfaceGroupExtension 2 →* SurfaceGroupExtension 2 :=
    PresentedGroup.toGroup (twistGen_rels e)
  have hT : ∀ e, (T (-e)).comp (T e) = MonoidHom.id _ := fun e => by
    refine PresentedGroup.ext fun o => ?_
    rcases o with - | x
    · simp [T, twistGen, SurfaceGroupExtension.centre]
    · rcases eq_or_ne x (0, 0) with rfl | hx <;>
        simp [T, twistGen, SurfaceGroupExtension.centre, map_zpow, *]
  let α : MulAut (SurfaceGroupExtension 2) :=
    MonoidHom.toMulEquiv (T (-1)) (T 1) (by simpa using hT (-1)) (hT 1)
  have hαc : α ∈ SurfaceGroupExtension.centreAut 2 := by
    rw [MulAction.mem_stabilizer_iff, MulAut.smul_def]
    exact PresentedGroup.toGroup.of (x := none) (twistGen_rels (-1))
  have hcov : ∀ x, SurfaceGroupExtension.toSurfaceGroup 2 (α x) =
      SurfaceGroupExtension.toSurfaceGroup 2 x := by
    refine fun x => DFunLike.congr_fun (f := (SurfaceGroupExtension.toSurfaceGroup 2).comp (T (-1)))
      ?_ x
    refine PresentedGroup.ext fun o => ?_
    rcases o with - | x
    · simp [T, twistGen, SurfaceGroupExtension.toSurfaceGroup, SurfaceGroupExtension.centre]
    · simp only [T, MonoidHom.comp_apply, PresentedGroup.toGroup.of, twistGen, Option.elim_some]
      split <;> simp [SurfaceGroupExtension.toSurfaceGroup, SurfaceGroupExtension.centre]
  let A : Matrix.specialUnitaryGroup (Fin 2) ℂ := ⟨!![Complex.I, 0; 0, -Complex.I], by
    refine Matrix.mem_specialUnitaryGroup_iff.2 ⟨Matrix.mem_unitaryGroup_iff.2 ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.det_fin_two]⟩
  let B : Matrix.specialUnitaryGroup (Fin 2) ℂ := ⟨!![0, 1; -1, 0], by
    refine Matrix.mem_specialUnitaryGroup_iff.2 ⟨Matrix.mem_unitaryGroup_iff.2 ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.det_fin_two]⟩
  set c := (specialUnitaryCentre 2 (1 : ZMod 2)).1 with hc
  let e : Option (Fin 2 × Fin 2) → Matrix.specialUnitaryGroup (Fin 2) ℂ := fun o =>
    o.elim c fun x => if x = (1, 0) then A else if x = (1, 1) then B else 1
  have hcval : c.1 = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hc, specialUnitaryCentre, show (1 : ZMod 2).val = 1 from rfl, -ZMod.natCast_val,
        Complex.exp_pi_mul_I]
  have hrel : ∀ r ∈ surfaceExtensionRels 2, FreeGroup.lift e r = 1 := by
    rintro r (rfl | ⟨x, rfl⟩)
    · simp only [surfaceWord, List.finRange_succ, List.finRange_zero, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, FreeGroup.map.mk, List.map_cons,
        map_mul, map_inv, FreeGroup.lift_mk, List.prod_cons, List.prod_nil, mul_one, cond,
        FreeGroup.lift_apply_of, List.cons_append, List.nil_append]
      simp only [e, Option.elim_some, Option.elim_none, Fin.succ_zero_eq_one, Prod.mk.injEq,
        zero_ne_one, one_ne_zero, and_true, and_false, ↓reduceIte, inv_one,
        one_mul, mul_inv_eq_one]
      refine Subtype.ext ?_
      rw [hcval]
      simp only [Submonoid.coe_mul, ← Matrix.star_eq_inv]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_iff_eq_mul, one_mul]
      change c * _ = _ * c
      refine Subtype.ext ?_
      rw [Submonoid.coe_mul, Submonoid.coe_mul, hcval]
      simp
  let m : SpecialUnitaryModuli 2 2 (1 : ZMod 2) := Quotient.mk'' ⟨e, hrel, rfl⟩
  let t : Fin 2 × Fin 2 → ℕ := fun x => if x = (0, 0) then 1 else 0
  have htw := isTwist_of_central (n := 2) (d := (1 : ZMod 2)) ⟨α, hαc⟩ t (fun x => by
    show T 1 (PresentedGroup.of (some x)) = _
    simp only [T, PresentedGroup.toGroup.of, twistGen, Option.elim_some, t]
    split
    · rw [zpow_one, pow_one, (commute_centre_of x).eq]
    · rw [pow_zero, mul_one, one_mul]) m
  refine ⟨⟨α, hαc⟩, m, hcov, fun h => ?_⟩
  have h1 := traceAt_twist htw ((0 : Fin 2), (0 : Fin 2))
  rw [h] at h1
  have h2 : traceAt ((0 : Fin 2), (0 : Fin 2)) m = 2 := by
    show Matrix.trace (e (some (0, 0))).1 = 2
    simp [e]
  rw [h2] at h1
  simp [t, show (1 : ZMod 2).val = 1 from rfl, -ZMod.natCast_val, Complex.exp_pi_mul_I] at h1
  norm_num at h1

section PushTwists

open Surface.PunctureMarking

/-- The integer powers of the central holonomy are the central elements of the multiples. -/
theorem specialUnitaryCentre_intCast_mul [NeZero n] (c : ℤ) (d : ZMod n) :
    (specialUnitaryCentre n ((c : ZMod n) * d)).1 = (specialUnitaryCentre n d).1 ^ c := by
  have h0 : (specialUnitaryCentre n d).1 ^ n = 1 := by
    rw [← specialUnitaryCentre_natCast_mul, ZMod.natCast_self, zero_mul]
    exact Subtype.ext (by simp [specialUnitaryCentre])
  obtain ⟨k, hk⟩ : ∃ k : ℕ, c % (n : ℤ) = k :=
    ⟨(c % (n : ℤ)).toNat, (Int.toNat_of_nonneg (Int.emod_nonneg _ (by simp [NeZero.ne n]))).symm⟩
  have hc : c = (k : ℤ) + (n : ℤ) * (c / n) := by rw [← hk, Int.emod_add_mul_ediv]
  rw [hc]
  push_cast
  rw [ZMod.natCast_self, zero_mul, add_zero, zpow_add, zpow_natCast, zpow_mul, zpow_natCast, h0,
    one_zpow, mul_one, specialUnitaryCentre_natCast_mul]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] (Sg : Surface.ClosedOriented S g) {p : S} {q : ({p}ᶜ : Set S)}
  {μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g}
  {m : FundamentalGroup.Concat S q ≃* PresentedGroup {FreeGroup.mk (surfaceWord g)}}

/-- In every degree a class over the identity of the closed surface acts on the moduli space as
the tensor product with one character with values in the centre, a point of order `n` of the
Jacobian. -/
theorem exists_isTwist_of_forgetsTo_one [NeZero n] (hl : LiesOver μ m)
    {φ : Surface.Mod Sg.orientation ({p} : Set S)} (hφ : ForgetsTo φ 1)
    {α : SurfaceGroupExtension.centreAut g} (hα : Surface.Mod.InducesExtensionAut Sg μ φ α) :
    ∃ χ : Fin g × Fin 2 → ZMod n,
      ∀ x : SpecialUnitaryModuli g n d, QuantumModuli.IsTwist χ x (α • x) := by
  obtain ⟨c, hc⟩ := covers_inner_of_forgetsTo_one Sg hl hφ hα
  obtain ⟨b, hb⟩ := exists_conj_mul_centre_zpow hc
  choose i hi using hb
  refine ⟨fun y => ((-i ((α⁻¹).1 (PresentedGroup.of (some y))) : ℤ) : ZMod n) * d, fun x => ?_⟩
  induction x using Quotient.inductionOn' with
  | h ρ =>
    set ψ := PresentedGroup.toGroup ρ.2.1 with hψ
    refine ⟨ρ, ConjAct.toConjAct (ψ b) • (α • ρ), rfl, Quotient.sound' ⟨_, rfl⟩, fun y => ?_⟩
    change ConjAct.ofConjAct (ConjAct.toConjAct (ψ b)) *
      ψ ((α⁻¹).1 (PresentedGroup.of (some y))) *
      (ConjAct.ofConjAct (ConjAct.toConjAct (ψ b)))⁻¹ = _
    rw [ConjAct.ofConjAct_toConjAct, specialUnitaryCentre_intCast_mul]
    have e := congrArg ψ (hi ((α⁻¹).1 (PresentedGroup.of (some y))))
    rw [show (α : MulAut (SurfaceGroupExtension g)) ((α⁻¹).1 (PresentedGroup.of (some y))) =
      PresentedGroup.of (some y) from MulEquiv.apply_symm_apply _ _] at e
    have hJ : ψ (SurfaceGroupExtension.centre g) = (specialUnitaryCentre n d).1 := by
      rw [hψ, SurfaceGroupExtension.centre, PresentedGroup.toGroup.of]
      exact ρ.2.2
    rw [map_mul, map_mul, map_mul, map_inv, map_zpow, hJ] at e
    conv_rhs => rw [← PresentedGroup.toGroup.of (x := some y) ρ.2.1, ← hψ, e]
    rw [← (Subgroup.mem_center_iff.1 (Subgroup.zpow_mem _ (specialUnitaryCentre n d).2 _) _),
      zpow_neg, mul_inv_cancel_right]

/-- So the class over a given one that is asked in `moduliKernel` matters only up to these
translations: over a class in the kernel every class acts as one of them. -/
theorem isTwist_of_mem_moduliKernel [NeZero n] (hl : LiesOver μ m)
    {a : Surface.Mod Sg.orientation (∅ : Set S)} (ha : a ∈ moduliKernel Sg μ n d)
    {φ : Surface.Mod Sg.orientation ({p} : Set S)} (hφ : ForgetsTo φ a)
    {α : SurfaceGroupExtension.centreAut g} (hα : Surface.Mod.InducesExtensionAut Sg μ φ α) :
    ∃ χ : Fin g × Fin 2 → ZMod n,
      ∀ x : SpecialUnitaryModuli g n d, QuantumModuli.IsTwist χ x (α • x) := by
  obtain ⟨φ₁, ⟨f, f₀, hf, rfl, rfl⟩, β, hβ, h⟩ := ha
  obtain ⟨f', f₀', hf', rfl, e⟩ := hφ
  have h1 : ForgetsTo (QuotientGroup.mk (f⁻¹ * f') : Surface.Mod Sg.orientation ({p} : Set S))
      (1 : Surface.Mod Sg.orientation (∅ : Set S)) :=
    ⟨f⁻¹ * f', f₀⁻¹ * f₀', by simp [hf, hf'], rfl, by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, e, inv_mul_cancel]⟩
  obtain ⟨χ, hχ⟩ := exists_isTwist_of_forgetsTo_one Sg (d := d) hl h1
    (Surface.Mod.InducesExtensionAut.mul (Surface.Mod.InducesExtensionAut.inv hβ) hα)
  refine ⟨χ, fun x => ?_⟩
  have hx := hχ x
  rwa [mul_smul, inv_smul_eq_iff.2 (h (α • x)).symm] at hx

/-- Whichever class over a class of the closed surface is taken, that class lies in the kernel
exactly when this one acts on the moduli space as a class over the identity does. -/
theorem mem_moduliKernel_iff_exists_push {a : Surface.Mod Sg.orientation (∅ : Set S)}
    {φ : Surface.Mod Sg.orientation ({p} : Set S)} (hφ : ForgetsTo φ a)
    {α : SurfaceGroupExtension.centreAut g} (hα : Surface.Mod.InducesExtensionAut Sg μ φ α) :
    a ∈ moduliKernel Sg μ n d ↔ ∃ ψ β, ForgetsTo ψ (1 : Surface.Mod Sg.orientation (∅ : Set S)) ∧
      Surface.Mod.InducesExtensionAut Sg μ ψ β ∧
        ∀ x : SpecialUnitaryModuli g n d, α • x = β • x := by
  obtain ⟨f, f₀, hf, rfl, rfl⟩ := hφ
  constructor
  · rintro ⟨φ₁, ⟨f', f₀', hf', rfl, e⟩, α', hα', h⟩
    exact ⟨_, α'⁻¹ * α, ⟨f'⁻¹ * f, f₀'⁻¹ * f₀, by simp [hf, hf'], rfl, by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, e, inv_mul_cancel]⟩,
      Surface.Mod.InducesExtensionAut.mul (Surface.Mod.InducesExtensionAut.inv hα') hα,
      fun x => by rw [mul_smul, inv_smul_eq_iff.2 (h (α • x)).symm]⟩
  · rintro ⟨ψ, β, ⟨f', f₀', hf', rfl, e⟩, hβ, h⟩
    exact ⟨_, ⟨f * f'⁻¹, f₀ * f₀'⁻¹, by simp [hf, hf'], rfl, by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, e, inv_one, mul_one]⟩, α * β⁻¹,
      Surface.Mod.InducesExtensionAut.mul hα (Surface.Mod.InducesExtensionAut.inv hβ),
      fun x => by rw [mul_smul, h, smul_inv_smul]⟩

/-- The kernel does not depend on the marking: two markings that differ by an automorphism fixing
the central generator, as two that preserve the orientation do, give the same classes. -/
theorem moduliKernel_trans_marking (τ : SurfaceGroupExtension.centreAut g) :
    moduliKernel Sg (μ.trans τ.1) n d = moduliKernel Sg μ n d := by
  have key : ∀ (μ' : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g)
      (σ : SurfaceGroupExtension.centreAut g),
      moduliKernel Sg μ' n d ⊆ moduliKernel Sg (μ'.trans σ.1) n d := by
    rintro μ' σ a ⟨φ, hφ, α, hα, h⟩
    exact ⟨φ, hφ, σ * α * σ⁻¹,
      Surface.Mod.InducesExtensionAut.trans_marking σ.1 rfl hα,
      fun x => by rw [mul_smul, mul_smul, h, smul_inv_smul]⟩
  refine Set.Subset.antisymm ?_ (key μ τ)
  have e : (μ.trans τ.1).trans (τ⁻¹).1 = μ := MulEquiv.ext fun z => τ.1.symm_apply_apply (μ z)
  exact (key (μ.trans τ.1) τ⁻¹).trans (by rw [e])

end PushTwists

section GenusTwoKernel

open FlatConnection Surface QuantisationTheory

/-- Example: in genus two, for `SU(2)` and degree `0`, the hyperelliptic involution is not the
trivial class and induces the identity of the moduli space. -/
theorem exists_hyperelliptic_ne_one_mem_moduliKernel :
    ∃ (p : standard 2) (q : ({p}ᶜ : Set (standard 2)))
      (μ : PuncturedExtension p q ≃* SurfaceGroupExtension 2)
      (H : Mod (Hyperelliptic.standardClosedOriented 2).orientation (∅ : Set (standard 2))),
      IsHyperellipticInvolution (Hyperelliptic.standardClosedOriented 2) H ∧ H ≠ 1 ∧
        H ∈ moduliKernel (Hyperelliptic.standardClosedOriented 2) μ 2 (0 : ZMod 2) := by
  obtain ⟨μ, -, H, -, h⟩ := HyperellipticKernel.exists_hyperelliptic_mem_moduliKernel
  exact ⟨_, _, μ, H, h⟩

/-- Value: in genus two, for `SU(2)` and odd degree, the trivial class is in the kernel although
a push of the puncture over it moves a point of the moduli space: one class over a class is
enough, and not all the classes over it act trivially. -/
theorem exists_mem_moduliKernel_lift_moves :
    ∃ (p : standard 2) (q : ({p}ᶜ : Set (standard 2)))
      (μ : PuncturedExtension p q ≃* SurfaceGroupExtension 2)
      (φ : Mod (Hyperelliptic.standardClosedOriented 2).orientation ({p} : Set (standard 2))),
      ForgetsTo φ
          (1 : Mod (Hyperelliptic.standardClosedOriented 2).orientation (∅ : Set (standard 2))) ∧
        (∀ α, Mod.InducesExtensionAut (Hyperelliptic.standardClosedOriented 2) μ φ α →
          ∃ x : SpecialUnitaryModuli 2 2 (1 : ZMod 2), α • x ≠ x) ∧
        (1 : Mod (Hyperelliptic.standardClosedOriented 2).orientation (∅ : Set (standard 2))) ∈
          moduliKernel (Hyperelliptic.standardClosedOriented 2) μ 2 (1 : ZMod 2) := by
  obtain ⟨p, q, μ, φ, hφ, -, h⟩ := ModuliPush.exists_forgetsTo_one_moves_standard
  exact ⟨p, q, μ, φ, hφ, h, one_mem_moduliKernel _ μ⟩

end GenusTwoKernel

section CovariantPowers

/-- The function `f` on the moduli space, as a function on the circle bundle. -/
def baseFunction (f : irreducibleModuli g n d → ℝ) (p : Q.CircleBundle) : ℂ :=
  f (Q.projIrr p)

variable {Q} in
/-- Its products with smooth sections are smooth sections. -/
theorem baseFunction_mul_mem {k : ℕ+} {f : irreducibleModuli g n d → ℝ} (hf : Q.IsSmoothFunction f)
    {s : Q.CircleBundle → ℂ} (hs : s ∈ Q.smoothSections k) :
    baseFunction Q f * s ∈ Q.smoothSections k :=
  ofReal_mul_mem_smoothSections Q hf hs

variable {Q} in
/-- So are the products with its powers. -/
theorem baseFunction_pow_mul_mem {k : ℕ+} {f : irreducibleModuli g n d → ℝ}
    (hf : Q.IsSmoothFunction f) {s : Q.CircleBundle → ℂ} (hs : s ∈ Q.smoothSections k) (m : ℕ) :
    baseFunction Q f ^ m * s ∈ Q.smoothSections k := by
  induction m with
  | zero => simpa
  | succ m ih =>
    rw [pow_succ', mul_assoc]
    exact baseFunction_mul_mem hf ih

/-- The covariant derivative along a smooth vector field of the moduli space is the restriction to
the sections of a linear operator that obeys the rule of Leibniz. -/
theorem exists_linearMap_covAlong
    {Y : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hY : letI := Q.charted; letI := Q.isManifold;
      ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)).tangent ∞
        fun m => (⟨m, Y m⟩ : TangentBundle (𝓡 (moduliDim g n)) (irreducibleModuli g n d)))
    (k : ℕ+) : ∃ N : Module.End ℂ (Q.CircleBundle → ℂ),
      (∀ s ∈ Q.smoothSections k, N s ∈ Q.smoothSections k ∧
        N s = (fun p => Q.covAlong k s p (Y (Q.projIrr p))) ∧
        ∀ f, Q.IsSmoothFunction f → N (baseFunction Q f * s) = baseFunction Q f * N s +
          baseFunction Q (fun m => Q.dFunction f m (Y m)) * s) ∧
      ∀ s : ℝ → Q.CircleBundle → ℂ, (∀ τ, s τ ∈ Q.smoothSections k) →
        ContMDiff (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
          (fun q : ℝ × Q.CircleBundle => s q.1 q.2) →
        ContMDiff (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
          fun q : ℝ × Q.CircleBundle => N (s q.1) q.2 := by
  let := Q.charted
  let := Q.isManifold
  obtain ⟨W, hW, hWY⟩ := exists_horizontalField Q hY
  let f : Q.smoothSections k →ₗ[ℂ] (Q.CircleBundle → ℂ) :=
    { toFun := fun s p => Q.covAlong k s.1 p (Y (Q.projIrr p))
      map_add' := fun s s' => funext fun p => Q.cov_add k s.2.1 s'.2.1 p _
      map_smul' := fun a s => funext fun p => Q.cov_smul k s.2.1 a p _ }
  obtain ⟨N, hN⟩ := f.exists_extend
  have hN : ∀ s ∈ Q.smoothSections k, N s = fun p => Q.covAlong k s p (Y (Q.projIrr p)) :=
    fun s hs => LinearMap.congr_fun hN ⟨s, hs⟩
  have h1 : ∀ s ∈ Q.smoothSections k, N s = FurtherTheory.Faithful.fieldDeriv W s :=
    fun s hs => (hN s hs).trans (funext fun p => by
      rw [← (hWY p).1, covAlong_dproj Q hs]
      simp only [QuantumModuli.cov, covDeriv, (hWY p).2, mul_zero, Complex.ofReal_zero, zero_mul,
        add_zero]
      rfl)
  have hπ : ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) ∞ Q.projIrr := Q.contMDiff_proj
  refine ⟨N, fun s hs => ⟨hN s hs ▸ covAlong_mem_smoothSections Q hs hY, hN s hs,
    fun f hf => funext fun p => ?_⟩, fun s hs hss => ?_⟩
  · have h2 : MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) (baseFunction Q f) p :=
      (Complex.ofRealCLM.contMDiff.comp (hf.comp hπ)).mdifferentiableAt (by simp)
    have h3 := (Complex.ofRealCLM.hasMFDerivAt.comp p
      ((hf.mdifferentiableAt (by simp) (x := Q.projIrr p)).hasMFDerivAt.comp p
        (hπ.mdifferentiableAt (by simp)).hasMFDerivAt)).mfderiv
    have h4 : FurtherTheory.Faithful.fieldDeriv W (baseFunction Q f) p =
        Q.dFunction f (Q.projIrr p) (Y (Q.projIrr p)) := by
      rw [← (hWY p).1]
      exact congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] ℂ => L (W p)) h3
    rw [h1 _ (baseFunction_mul_mem hf hs), h1 s hs]
    exact (FurtherTheory.Faithful.fieldDeriv_mul W h2 (hs.1.mdifferentiableAt (by simp))).trans
      (by rw [h4]; rfl)
  · exact (FurtherTheory.Faithful.contMDiff_fieldDeriv_family hss hW).congr fun q => by
      rw [h1 _ (hs q.1)]

/-- The powers of an operator that obeys the rule of Leibniz: the `j`-th power sends `f ^ m s`, for
`j ≤ m` and a zero `p` of `f`, to zero at `p`, unless `j = m`. -/
theorem pow_apply_baseFunction_pow {k : ℕ+} {N : Module.End ℂ (Q.CircleBundle → ℂ)}
    {f f' : irreducibleModuli g n d → ℝ} (hf : Q.IsSmoothFunction f) (hf' : Q.IsSmoothFunction f')
    (hN : ∀ s ∈ Q.smoothSections k, N s ∈ Q.smoothSections k ∧
      N (baseFunction Q f * s) = baseFunction Q f * N s + baseFunction Q f' * s)
    {p : Q.CircleBundle} (hp : f (Q.projIrr p) = 0) (j : ℕ) :
    ∀ m, j ≤ m → ∀ s ∈ Q.smoothSections k, (N ^ j) (baseFunction Q f ^ m * s) p =
      if j = m then (m.factorial : ℂ) * f' (Q.projIrr p) ^ m * s p else 0 := by
  have h1 : ∀ m, ∀ s ∈ Q.smoothSections k, N (baseFunction Q f ^ (m + 1) * s) =
      baseFunction Q f ^ m * (baseFunction Q f * N s + ((m + 1 : ℕ) : ℂ) •
        (baseFunction Q f' * s)) := by
    intro m
    induction m with
    | zero => exact fun s hs => by simp [(hN s hs).2]
    | succ m ih =>
      intro s hs
      rw [pow_succ', mul_assoc, (hN _ (baseFunction_pow_mul_mem hf hs _)).2, ih s hs]
      funext q
      simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
  induction j with
  | zero =>
    intro m _ s _
    rcases m with _ | m
    · simp
    · simp [baseFunction, hp]
  | succ j ih =>
    intro m hm s hs
    obtain ⟨m, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
    rw [pow_succ, Module.End.mul_apply, h1 m s hs, ih m (by omega) _
      (add_mem (baseFunction_mul_mem hf (hN s hs).1)
        (Submodule.smul_mem _ _ (baseFunction_mul_mem hf' hs)))]
    simp only [Nat.add_right_cancel_iff]
    split_ifs
    · simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, baseFunction, hp,
        Nat.factorial_succ]
      push_cast
      ring
    · rfl

end CovariantPowers

section OperatorForms

/-- The operators `0`, with which the connection is the trivial one, are an operator form. -/
theorem isOperatorForm_zero (k : ℕ+) : Q.IsOperatorForm k 0 where
  mem_smoothSections _ _ _ _ _ := zero_mem _
  congr_marking _ _ _ _ _ _ _ _ := rfl
  linear_velocity _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := by simp
  smooth_velocity _ _ _ _ _ _ := contMDiff_const
  order_le_two _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := rfl

variable {Q}

/-- The products of an operator form with a smooth function on the moduli space are an operator
form. -/
theorem isOperatorForm_mul {k : ℕ+} {u : Q.OperatorFamily} (hu : Q.IsOperatorForm k u)
    {f : irreducibleModuli g n d → ℂ}
    (hf : letI := Q.charted; ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) ∞ f) :
    Q.IsOperatorForm k fun h v => LinearMap.mulLeft ℂ (f ∘ Q.projIrr) ∘ₗ u h v where
  mem_smoothSections c hc t s hs :=
    FurtherTheory.Faithful.complex_mul_mem_smoothSections Q hf (hu.mem_smoothSections c hc t s hs)
  congr_marking c c' hc hc' e t s hs := by
    simp only [LinearMap.comp_apply, hu.congr_marking c c' hc hc' e t s hs]
  linear_velocity c c₁ c₂ hc hc₁ hc₂ t e₁ e₂ a b hv s hs p := by
    have e := hu.linear_velocity c c₁ c₂ hc hc₁ hc₂ t e₁ e₂ a b hv s hs p
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, Pi.mul_apply] at e ⊢
    rw [e]
    ring
  smooth_velocity Γ hΓ hs s hs₁ hs₂ := by
    let := Q.charted
    have hπ : ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) ∞ Q.projIrr :=
      Q.contMDiff_proj
    exact contDiff_mul.contMDiff.comp (((hf.comp hπ).comp contMDiff_snd).prodMk_space
      (hu.smooth_velocity Γ hΓ hs s hs₁ hs₂))
  order_le_two c hc t s hs a b e ha hb he p h1 h2 h3 :=
    mul_eq_zero_of_right _ (hu.order_le_two c hc t s hs a b e ha hb he p h1 h2 h3)

open FurtherNotions.HexagonFamily in
/-- The multiples of the identity by a one-form on Teichmüller space are an operator form. -/
theorem isOperatorForm_traceForm {n : ℕ} {d : ZMod n} (Q : QuantumModuli 2 n d) (k : ℕ+) :
    Q.IsOperatorForm k fun h v => (traceForm h v : ℂ) • LinearMap.id where
  mem_smoothSections _ _ _ _ hs := Submodule.smul_mem _ _ hs
  congr_marking c c' hc hc' e t s _ := by simp only [traceForm_congr hc hc' e]
  linear_velocity c c₁ c₂ _ _ _ t e₁ e₂ a b hv s _ p := by
    simp only [traceForm, e₁, e₂, hv, Pi.add_apply, Pi.smul_apply, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul, LinearMap.smul_apply, LinearMap.id_apply]
    push_cast
    ring
  smooth_velocity Γ _ hΓ s _ hs := contDiff_mul.contMDiff.comp
    ((Complex.ofRealCLM.contMDiff.comp ((contDiff_traceForm hΓ).contMDiff.comp
      contMDiff_fst)).prodMk_space hs)
  order_le_two c _ t s _ a b e _ _ _ p ha _ _ := by simp [ha]

open FurtherNotions.HexagonFamily in
/-- The one-form does not vanish on some path, at a marking that sends `b₂` to a hyperbolic
matrix. -/
theorem exists_traceForm_ne_zero : ∃ c : ℝ → SurfaceGroupExtension 2 →* SL(2, ℝ),
    IsSmoothMarkingCurve c ∧ traceForm (c 0) (markingVelocity c 0) ≠ 0 ∧
      4 < (markedGenerator (c 0) (1, 1)).1.trace ^ 2 := by
  have hc : IsSmoothMarkingCurve fun τ : ℝ => family (0, 1 + τ) :=
    ⟨fun τ => isTeichmullerPoint_family _, fun x i j => (contDiff_family x i j).comp
      (contDiff_const.prodMk (contDiff_const.add contDiff_id))⟩
  refine ⟨_, hc, ?_, by rw [(trace_family _).1]; norm_num⟩
  have h3 := hasDerivAt_trace_sq hc 0
  simp only [(trace_family _).1] at h3
  have h4 : HasDerivAt (fun τ : ℝ => 4 * (25 / 9 + (1 + τ) ^ 2)) 8 0 :=
    (((((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).const_add (25 / 9)).const_mul 4).congr_deriv
      (by norm_num)
  simp only [traceForm, h3.unique h4, (trace_family _).2]
  norm_num

/-- The rotation of the circle bundle by `-1` changes the sign of a section of odd power; in general
a rotation changes the sign of the sections of any power. -/
theorem exists_eq_neg (k : ℕ+) (p : Q.CircleBundle) :
    ∃ q : Q.CircleBundle, Q.proj q.1 = Q.proj p.1 ∧ ∀ s ∈ Q.smoothSections k, s q = -s p := by
  let c := Circle.exp (π / (k : ℕ))
  have hq : Q.proj (c • p.1) = Q.proj p.1 := ((Q.proj_eq_iff p.1 _).2 ⟨c, rfl⟩).symm
  refine ⟨⟨c • p.1, hq ▸ p.2⟩, hq, fun s hs => ?_⟩
  have h := hs.2 c p ⟨c • p.1, hq ▸ p.2⟩ rfl
  rw [Circle.coe_exp, ← Complex.exp_nat_mul,
    show ((k : ℕ) : ℂ) * ((π / (k : ℕ) : ℝ) * Complex.I) = π * Complex.I by
      have : ((k : ℕ) : ℂ) ≠ 0 := by simp
      push_cast
      field_simp, Complex.exp_pi_mul_I] at h
  rw [← h]
  ring

/-- Non-example: the product of an operator form with a smooth function on the circle bundle need
not be one, since it need not send sections to sections. -/
theorem exists_not_isOperatorForm_mul (k : ℕ+) :
    ∃ (Q : QuantumModuli 2 2 0) (u : Q.OperatorFamily) (φ : Q.CircleBundle → ℂ),
      Q.IsOperatorForm k u ∧ ContMDiff (𝓡 (moduliDim 2 2 + 1)) 𝓘(ℝ, ℂ) ∞ φ ∧
        ¬ Q.IsOperatorForm k fun h v => LinearMap.mulLeft ℂ φ ∘ₗ u h v := by
  obtain ⟨Q⟩ := FurtherTheory.Faithful.nonempty_quantumModuli le_rfl two_pos (0 : ZMod 2)
  obtain ⟨p⟩ := FurtherTheory.Faithful.nonempty_irrTotal Q
  obtain ⟨c, hc, h0, -⟩ := exists_traceForm_ne_zero
  obtain ⟨s, hs, h1⟩ := FurtherTheory.Faithful.exists_frame Q _ (hc.1 0) k (Q.projIrr p)
  refine ⟨Q, _, s, isOperatorForm_traceForm Q k, hs.1, fun H => ?_⟩
  obtain ⟨q, -, hq⟩ := exists_eq_neg k p
  have h2 := hq _ (H.mem_smoothSections c hc 0 s hs)
  have h3 : s p ≠ 0 := ((eventually_comap.1 h1).self_of_nhds p rfl).1
  simp [hq s hs, h0, h3, self_eq_neg] at h2

open FurtherNotions.HexagonFamily in
/-- Non-example: the product of an operator form with a matrix entry of the marking need not be one,
since it depends on the marking and not on the point of Teichmüller space alone. -/
theorem exists_not_isOperatorForm_entry (k : ℕ+) :
    ∃ (Q : QuantumModuli 2 2 0) (u : Q.OperatorFamily), Q.IsOperatorForm k u ∧
      ¬ Q.IsOperatorForm k fun h v => ((markedGenerator h (1, 1)).1 0 1 : ℂ) • u h v := by
  obtain ⟨Q⟩ := FurtherTheory.Faithful.nonempty_quantumModuli le_rfl two_pos (0 : ZMod 2)
  obtain ⟨p⟩ := FurtherTheory.Faithful.nonempty_irrTotal Q
  obtain ⟨c, hc, h0, h2⟩ := exists_traceForm_ne_zero
  obtain ⟨s, hs, h1⟩ := FurtherTheory.Faithful.exists_frame Q _ (hc.1 0) k (Q.projIrr p)
  refine ⟨Q, _, isOperatorForm_traceForm Q k, fun H => ?_⟩
  have h3 : s p ≠ 0 := ((eventually_comap.1 h1).self_of_nhds p rfl).1
  have h4 : ∀ a : SL(2, ℝ), (a * markedGenerator (c 0) (1, 1) * a⁻¹).1 0 1 =
      (markedGenerator (c 0) (1, 1)).1 0 1 := fun a => by
    let c' (t : ℝ) := (MulAut.conj a).toMonoidHom.comp (c t)
    have e (t) : SameMarkedStructure (c t) (c' t) :=
      Teichmuller.Sanity.sameMarkedStructure_conj (hc.1 t) a
    have hc' : IsSmoothMarkingCurve c' := ⟨fun t => (e t).2.1, fun x i j => by
      have h := hc.2 x
      simp only [c', markedGenerator, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
        Fin.sum_univ_two] at h ⊢
      fun_prop⟩
    have h5 := congrFun (H.congr_marking c c' hc hc' e 0 s hs) p
    simp only [LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul,
      traceForm_congr hc hc' e] at h5
    exact Complex.ofReal_injective (mul_right_cancel₀ (mul_ne_zero (by exact_mod_cast h0) h3) h5)
  have h5 (x : ℝ) : (!![1, x; 0, 1] * (markedGenerator (c 0) (1, 1)).1 * !![1, -x; 0, 1]) 0 1 =
      (markedGenerator (c 0) (1, 1)).1 0 1 := by
    obtain ⟨a, ha⟩ : ∃ a : SL(2, ℝ), a.1 = !![1, x; 0, 1] := ⟨⟨_, by simp⟩, rfl⟩
    have h := h4 a
    rwa [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv, ha, Matrix.adjugate_fin_two_of, neg_zero] at h
  generalize markedGenerator (c 0) (1, 1) = A at h2 h5
  have h6 := A.2
  rw [Matrix.det_fin_two] at h6
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h5
  have h7 := h5 1
  have h8 := h5 (-1)
  have h9 : A.1 1 0 = 0 := by linarith
  have h10 : A.1 0 0 = A.1 1 1 := by linarith
  rw [Matrix.trace_fin_two, h10] at h2
  rw [h9, h10] at h6
  nlinarith

/-- Some class of the moduli space of genus two, rank two and degree zero differs from a given
irreducible one, and is irreducible. -/
theorem exists_projIrr_ne (Q : QuantumModuli 2 2 0) (q : Q.CircleBundle) :
    ∃ p : Q.CircleBundle, Q.projIrr p ≠ Q.projIrr q := by
  let := Q.charted
  have := Q.isManifold
  have : Nontrivial (EuclideanSpace ℝ (Fin (moduliDim 2 2))) :=
    inferInstanceAs (Nontrivial (EuclideanSpace ℝ (Fin 6)))
  let e := chartAt (EuclideanSpace ℝ (Fin (moduliDim 2 2))) (Q.projIrr q)
  obtain ⟨v, hv, hv'⟩ := Filter.nonempty_of_mem (f := 𝓝[≠] e (Q.projIrr q))
    (Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (e.open_target.mem_nhds (e.map_source (mem_chart_source _ _)))))
  obtain ⟨p, hp⟩ := FurtherTheory.Faithful.surjective_projIrr Q (e.symm v)
  exact ⟨p, fun h => hv ((e.right_inv hv').symm.trans (congrArg e (hp.symm.trans h)))⟩

/-- Non-example: the values at one point of what an operator form gives, times a fixed section, are
no operator form, since they are not local. -/
theorem exists_not_isOperatorForm_value (k : ℕ+) :
    ∃ (Q : QuantumModuli 2 2 0) (u : Q.OperatorFamily) (q : Q.CircleBundle), Q.IsOperatorForm k u ∧
      ∃ s₀ ∈ Q.smoothSections k,
        ¬ Q.IsOperatorForm k fun h v => (LinearMap.proj q).smulRight s₀ ∘ₗ u h v := by
  obtain ⟨Q⟩ := FurtherTheory.Faithful.nonempty_quantumModuli le_rfl two_pos (0 : ZMod 2)
  obtain ⟨q⟩ := FurtherTheory.Faithful.nonempty_irrTotal Q
  obtain ⟨p, hp⟩ := exists_projIrr_ne Q q
  let := Q.charted
  have := Q.isManifold
  have : T2Space (SpecialUnitaryModuli 2 2 0) := FurtherTheory.Faithful.t2Space_moduli
  obtain ⟨c, hc, h0, -⟩ := exists_traceForm_ne_zero
  obtain ⟨s₀, hs₀, h1⟩ := FurtherTheory.Faithful.exists_frame Q _ (hc.1 0) k (Q.projIrr p)
  obtain ⟨s, hs, h2⟩ := FurtherTheory.Faithful.exists_frame Q _ (hc.1 0) k (Q.projIrr q)
  obtain ⟨ρ, -, hρ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 (moduliDim 2 2))
    (Q.projIrr q)).mem_iff.1 (isOpen_compl_singleton.mem_nhds hp.symm)
  refine ⟨Q, _, q, isOperatorForm_traceForm Q k, s₀, hs₀, fun H => ?_⟩
  have h3 := H.isLocal _ hc 0 _ (FurtherTheory.Faithful.complex_mul_mem_smoothSections Q
    (Complex.ofRealCLM.contMDiff.comp ρ.contMDiff) hs) p ?_
  · have h4 : s q ≠ 0 := ((eventually_comap.1 h2).self_of_nhds q rfl).1
    have h5 : s₀ p ≠ 0 := ((eventually_comap.1 h1).self_of_nhds p rfl).1
    simp [h0, h4, h5] at h3
  · have h4 : Q.projIrr p ∉ tsupport ρ := fun h => hρ h rfl
    filter_upwards [Q.contMDiff_proj.continuous.continuousAt.eventually
      ((isClosed_tsupport ρ).isOpen_compl.mem_nhds h4)] with x hx
    have h5 : ρ (Q.projIrr x) = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [h5]

/-- Operators that commute with the twists need not do so on functions that are no sections. -/
theorem exists_commutesWithTwists_and_comp_ne (k : ℕ+) :
    ∃ (Q : QuantumModuli 2 2 0) (u : Q.OperatorFamily), Q.CommutesWithTwists k u ∧
      ∃ c, IsSmoothMarkingCurve c ∧ ∃ (t : ℝ) (χ : Fin 2 × Fin 2 → ZMod 2)
        (Ψ : Q.BundleLift (QuantumModuli.IsTwist χ)) (s : Q.CircleBundle → ℂ),
        u (c t) (markingVelocity c t) (s ∘ Ψ.restrict) ≠
          u (c t) (markingVelocity c t) s ∘ Ψ.restrict := by
  classical
  obtain ⟨Q⟩ := FurtherTheory.Faithful.nonempty_quantumModuli le_rfl two_pos (0 : ZMod 2)
  obtain ⟨p⟩ := FurtherTheory.Faithful.nonempty_irrTotal Q
  obtain ⟨c, hc, -⟩ := exists_traceForm_ne_zero
  obtain ⟨l, h1, h0⟩ := Submodule.exists_le_ker_of_notMem (const_notMem_smoothSections Q k p)
  have hne : rotate Q π p ≠ p := fun e => by
    have e' := Q.free (Circle.exp π) p.1 (congrArg Subtype.val e)
    have := congrArg Subtype.val e'
    simp [Circle.coe_exp] at this
    norm_num at this
  refine ⟨Q, fun _ _ => l.smulRight fun q => if q = p then 1 else 0,
    (commutesWithTwists_congr Q (u := fun _ _ => 0) fun _ _ s hs => ?_).2 fun _ _ _ _ _ _ _ => rfl,
    c, hc, 0, _, rotationTwistLift Q π, fun _ => 1, fun e => h1 ?_⟩
  · rw [LinearMap.smulRight_apply, show l s = 0 from h0 hs, zero_smul, LinearMap.zero_apply]
  · have e' := congrFun e p
    have hr : (rotationTwistLift Q π).restrict p = rotate Q π p := rfl
    simpa [LinearMap.smulRight_apply, hr, hne, Function.comp_def] using e'

/-- At every point of the irreducible locus some smooth function on the moduli space that vanishes
near the reducible classes has a differential that is not zero. -/
theorem exists_compactSupport_dFunction_ne_zero (Q : QuantumModuli 2 2 0)
    (m : irreducibleModuli 2 2 0) : ∃ f : irreducibleModuli 2 2 0 → ℝ, Q.IsSmoothFunction f ∧
      HasCompactSupport f ∧ ∃ X, Q.dFunction f m X ≠ 0 := by
  let := Q.charted
  have := Q.isManifold
  have : T2Space (SpecialUnitaryModuli 2 2 0) := FurtherTheory.Faithful.t2Space_moduli
  let α : EuclideanSpace ℝ (Fin (moduliDim 2 2)) →L[ℝ] ℝ :=
    EuclideanSpace.proj (𝕜 := ℝ) (⟨0, by decide⟩ : Fin (moduliDim 2 2))
  obtain ⟨φ, hφ⟩ := Manifold.exists_contMDiffMap_mfderiv_eq m α
  obtain ⟨ρ⟩ : Nonempty (SmoothBumpFunction (𝓡 (moduliDim 2 2)) m) := inferInstance
  refine ⟨fun x => ρ x * φ x, ρ.contMDiff.mul φ.contMDiff, ρ.hasCompactSupport.mul_right,
    EuclideanSpace.single ⟨0, by decide⟩ 1, ?_⟩
  have h1 : (fun x => ρ x * φ x) =ᶠ[𝓝 m] φ := by
    filter_upwards [ρ.eventuallyEq_one] with x hx
    rw [hx, Pi.one_apply, one_mul]
  have h2 : mfderiv (𝓡 (moduliDim 2 2)) 𝓘(ℝ) (fun x => ρ x * φ x) m = α := by
    rw [h1.mfderiv_eq]
    exact hφ
  intro h
  have h3 : α (EuclideanSpace.single ⟨0, by decide⟩ 1) = 0 := (congrArg
    (fun L : EuclideanSpace ℝ (Fin (moduliDim 2 2)) →L[ℝ] ℝ => L (EuclideanSpace.single _ 1))
    h2).symm.trans h
  simp [α] at h3

open FurtherNotions.HexagonFamily in
/-- **The order is at most two**: the powers `∇_Y ^ j` of the covariant derivative along a smooth
vector field of the moduli space that is not zero, multiplied by a one-form on Teichmüller space,
are an operator form exactly for `j ≤ 2`. -/
theorem exists_isOperatorForm_pow_iff (k : ℕ+) :
    ∃ (Q : QuantumModuli 2 2 0)
      (Y : irreducibleModuli 2 2 0 → EuclideanSpace ℝ (Fin (moduliDim 2 2)))
      (N : Module.End ℂ (Q.CircleBundle → ℂ)), Y ≠ 0 ∧
      (∀ s ∈ Q.smoothSections k, N s = fun p => Q.covAlong k s p (Y (Q.projIrr p))) ∧
        ∀ j : ℕ, (Q.IsOperatorForm k fun h v => (traceForm h v : ℂ) • N ^ j) ↔ j ≤ 2 := by
  obtain ⟨Q⟩ := FurtherTheory.Faithful.nonempty_quantumModuli le_rfl two_pos (0 : ZMod 2)
  obtain ⟨p⟩ := FurtherTheory.Faithful.nonempty_irrTotal Q
  obtain ⟨c, hc, h0, -⟩ := exists_traceForm_ne_zero
  obtain ⟨s₀, hs₀, h1⟩ := FurtherTheory.Faithful.exists_frame Q _ (hc.1 0) k (Q.projIrr p)
  have h1 : s₀ p ≠ 0 := ((eventually_comap.1 h1).self_of_nhds p rfl).1
  let := Q.charted
  have := Q.isManifold
  have : T2Space (SpecialUnitaryModuli 2 2 0) := FurtherTheory.Faithful.t2Space_moduli
  obtain ⟨f, hf, -, X, hX⟩ := exists_compactSupport_dFunction_ne_zero Q (Q.projIrr p)
  obtain ⟨Y, hY, hYp⟩ :=
    exists_contMDiff_vectorField_eq (I := 𝓡 (moduliDim 2 2)) (x := Q.projIrr p) X
  obtain ⟨N, hN, hNs⟩ := exists_linearMap_covAlong Q hY k
  have hd : ∀ f, Q.IsSmoothFunction f → Q.IsSmoothFunction fun m => Q.dFunction f m (Y m) :=
    fun f hf => FurtherTheory.Faithful.contMDiff_mfderiv_apply hf hY
  have hm : ∀ j, ∀ s ∈ Q.smoothSections k, (N ^ j) s ∈ Q.smoothSections k := by
    intro j
    induction j with
    | zero => exact fun s hs => hs
    | succ j ih => exact fun s hs => pow_succ N j ▸ ih _ (hN s hs).1
  refine ⟨Q, Y, N, ?_, fun s hs => (hN s hs).2.1, fun j => ⟨fun H => ?_, fun hj => ?_⟩⟩
  · rintro rfl
    refine hX (hYp ▸ ?_)
    exact map_zero (mfderiv (𝓡 (moduliDim 2 2)) 𝓘(ℝ) f (Q.projIrr p))
  · by_contra! hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 3 := ⟨j - 3, by omega⟩
    let f₀ (m : irreducibleModuli 2 2 0) : ℝ := f m - f (Q.projIrr p)
    have hf₀ : Q.IsSmoothFunction f₀ := hf.sub contMDiff_const
    have hp : f₀ (Q.projIrr p) = 0 := sub_self _
    have h2 : Q.dFunction f₀ (Q.projIrr p) (Y (Q.projIrr p)) = Q.dFunction f (Q.projIrr p) X := by
      have h3 := ((hf.mdifferentiableAt (by simp) (x := Q.projIrr p)).hasMFDerivAt.sub
        (hasMFDerivAt_const (f (Q.projIrr p)) _)).mfderiv.trans (sub_zero _)
      exact (congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim 2 2)) →L[ℝ] ℝ => L _) h3).trans
        (congrArg _ hYp)
    have h3 := pow_apply_baseFunction_pow Q hf₀ (hd f₀ hf₀)
      (fun s hs => ⟨(hN s hs).1, (hN s hs).2.2 f₀ hf₀⟩) hp (i + 3)
    have h5 := H.order_le_two c hc 0 _ (baseFunction_pow_mul_mem hf₀ hs₀ i) f₀ f₀ f₀ hf₀ hf₀ hf₀ p
      hp hp hp
    have h6 : (fun q => ((f₀ (Q.projIrr q) * f₀ (Q.projIrr q) * f₀ (Q.projIrr q) : ℝ) : ℂ) *
        (baseFunction Q f₀ ^ i * s₀) q) = baseFunction Q f₀ ^ (i + 3) * s₀ := funext fun q => by
      simp only [Pi.mul_apply, Pi.pow_apply, baseFunction]
      push_cast
      ring
    beta_reduce at h5
    rw [h6, LinearMap.smul_apply, Pi.smul_apply, h3 _ le_rfl _ hs₀, if_pos rfl, h2] at h5
    simp [h0, h1, hX, Nat.factorial_ne_zero] at h5
  · have hL : ∀ f, Q.IsSmoothFunction f → ∀ s ∈ Q.smoothSections k, N (baseFunction Q f * s) =
        baseFunction Q f * N s + baseFunction Q (fun m => Q.dFunction f m (Y m)) * s :=
      fun f hf s hs => (hN s hs).2.2 f hf
    have hsm : ∀ (j : ℕ) (s : ℝ → Q.CircleBundle → ℂ), (∀ τ, s τ ∈ Q.smoothSections k) →
        ContMDiff (𝓘(ℝ).prod (𝓡 (moduliDim 2 2 + 1))) 𝓘(ℝ, ℂ) ∞
          (fun q : ℝ × Q.CircleBundle => s q.1 q.2) →
        ContMDiff (𝓘(ℝ).prod (𝓡 (moduliDim 2 2 + 1))) 𝓘(ℝ, ℂ) ∞
          fun q : ℝ × Q.CircleBundle => (N ^ j) (s q.1) q.2 := by
      intro j
      induction j with
      | zero => exact fun s _ hss => hss
      | succ j ih =>
        intro s hs hss
        rw [pow_succ]
        exact ih (fun τ => N (s τ)) (fun τ => (hN _ (hs τ)).1) (hNs s hs hss)
    refine ⟨fun c _ t s hs => Submodule.smul_mem _ _ (hm j s hs),
      fun c c' hc hc' e t s _ => by simp only [traceForm_congr hc hc' e],
      fun c c₁ c₂ _ _ _ t e₁ e₂ a b hv s _ p => ?_,
      fun Γ _ hΓ s hs hss => contDiff_mul.contMDiff.comp
        ((Complex.ofRealCLM.contMDiff.comp ((contDiff_traceForm hΓ).contMDiff.comp
          contMDiff_fst)).prodMk_space (hsm j s hs hss)),
      fun c _ t s hs a b e ha hb he p ha0 hb0 he0 => ?_⟩
    · simp only [traceForm, e₁, e₂, hv, Pi.add_apply, Pi.smul_apply, Matrix.trace_add,
        Matrix.trace_smul, smul_eq_mul, LinearMap.smul_apply]
      push_cast
      ring
    · have hes := baseFunction_mul_mem he hs
      have ht := baseFunction_mul_mem hb hes
      have h2 : (fun q => ((a (Q.projIrr q) * b (Q.projIrr q) * e (Q.projIrr q) : ℝ) : ℂ) * s q) =
          baseFunction Q a * (baseFunction Q b * (baseFunction Q e * s)) := funext fun q => by
        simp only [Pi.mul_apply, baseFunction]
        push_cast
        ring
      refine mul_eq_zero_of_right _ ?_
      rw [h2]
      interval_cases j
      · simp [baseFunction, ha0]
      · simp [hL a ha _ ht, baseFunction, ha0, hb0]
      · rw [pow_two, Module.End.mul_apply, hL a ha _ ht, map_add, hL a ha _ (hN _ ht).1,
          hL _ (hd a ha) _ ht, hL b hb _ hes]
        simp [baseFunction, ha0, hb0, he0]

/-- Non-example: an operator form that sends holomorphic sections to sections that are continuous at
the reducible classes need not solve Hitchin's equation. -/
theorem exists_not_isConnectionForm :
    ∃ (Q : QuantumModuli 2 2 0) (k : ℕ+) (u : Q.OperatorFamily), Q.IsOperatorForm k u ∧
      (∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t : ℝ, ∀ s ∈ Q.verlindeFibre k (c t) (hc.1 t),
        HasContinuousExtension (fun p : Q.CircleBundle => p.1)
          (u (c t) (markingVelocity c t) s)) ∧ ¬ Q.IsConnectionForm k u := by
  obtain ⟨Q⟩ := FurtherTheory.Faithful.nonempty_quantumModuli le_rfl two_pos (0 : ZMod 2)
  obtain ⟨p⟩ := FurtherTheory.Faithful.nonempty_irrTotal Q
  obtain ⟨c, hc, h0, -⟩ := exists_traceForm_ne_zero
  obtain ⟨k, hk⟩ := (FurtherTheory.Faithful.isAmple_genusTwo Q (c 0) (hc.1 0)).exists
  obtain ⟨F, ⟨-, hF⟩, hp⟩ := hk.1 p.1
  obtain ⟨f, hf, hf', X, hX⟩ := exists_compactSupport_dFunction_ne_zero Q (Q.projIrr p)
  have : T2Space (SpecialUnitaryModuli 2 2 0) := FurtherTheory.Faithful.t2Space_moduli
  let := Q.charted
  by_cases H : Q.IsConnectionForm k 0
  swap
  · exact ⟨Q, k, 0, isOperatorForm_zero Q k,
      fun _ _ _ _ _ => ⟨0, continuous_const, fun _ => rfl⟩, H⟩
  refine ⟨Q, k, _, isOperatorForm_mul (isOperatorForm_traceForm Q k)
    (Complex.ofRealCLM.contMDiff.comp hf), fun c hc t s hs => ?_, fun H' => hX ?_⟩
  · obtain ⟨S, hS, e⟩ := hs.2.2
    have h1 := hf'.continuous_extend_zero FurtherTheory.Faithful.isOpen_irreducibleModuli
      hf.continuous
    refine ⟨fun x => ((Subtype.val.extend f 0 (Q.proj x) : ℝ) : ℂ) *
      (FurtherNotions.HexagonFamily.traceForm (c t) (markingVelocity c t) * S x),
      (Complex.continuous_ofReal.comp (h1.comp Q.isQuotientMap_proj.continuous)).mul
        (continuous_const.mul hS), fun q => ?_⟩
    have h2 : Subtype.val.extend f 0 (Q.proj q.1) = f (Q.projIrr q) :=
      Subtype.val_injective.extend_apply f 0 (Q.projIrr q)
    simp [h2, e, mul_left_comm]
  · obtain ⟨w, hw⟩ : ∃ w, Q.dproj p w = X := Q.surjective_mfderiv_proj p _
    have h1 := dFunction_eq_zero_of_isConnectionForm_add_mul Q H H' hc 0
      (f := FurtherNotions.HexagonFamily.traceForm (c 0) (markingVelocity c 0) • f)
      (contMDiff_const.mul hf) hF (by funext q; simp; ring) hp w
    have h2 := const_smul_mfderiv (hf.mdifferentiableAt (by simp) (x := Q.projIrr p))
      (FurtherNotions.HexagonFamily.traceForm (c 0) (markingVelocity c 0))
    rw [hw, QuantumModuli.dFunction, h2] at h1
    exact (mul_eq_zero.1 h1).resolve_left h0

end OperatorForms

section ConjugateFrame

variable {E H P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace P] [ChartedSpace H P]
  {θ : Π p : P, TangentSpace I p →L[ℝ] ℝ}

/-- The covariant derivative of a power of the inverse conjugate of a section. -/
theorem covDeriv_conj_inv_pow {f : P → ℂ} {p : P} (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f p)
    (h0 : f p ≠ 0) (k : ℕ) (v : E) :
    covDeriv I θ k (fun q => (starRingEnd ℂ (f q))⁻¹ ^ k) p v =
      -(k * (starRingEnd ℂ (f p))⁻¹ ^ (k + 1) * starRingEnd ℂ (covDeriv I θ 1 f p v)) := by
  have h1 : HasMFDerivAt I 𝓘(ℝ, ℂ) f p (mfderiv I 𝓘(ℝ, ℂ) f p) := hf.hasMFDerivAt
  have h0' : starRingEnd ℂ (f p) ≠ 0 := (map_ne_zero _).2 h0
  have h2 : HasFDerivAt (fun z : ℂ => (starRingEnd ℂ z)⁻¹ ^ k)
      ((-(k * (starRingEnd ℂ (f p))⁻¹ ^ (k + 1) : ℂ)) • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) (f p) := by
    have h3 := (((hasDerivAt_inv h0').pow k).hasFDerivAt.restrictScalars ℝ).comp (f p)
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt
    refine h3.congr_fderiv (ContinuousLinearMap.ext fun z => ?_)
    change starRingEnd ℂ z *
        (k * (starRingEnd ℂ (f p))⁻¹ ^ (k - 1) * -((starRingEnd ℂ (f p)) ^ 2)⁻¹) =
      -(k * (starRingEnd ℂ (f p))⁻¹ ^ (k + 1)) * starRingEnd ℂ z
    rcases k with _ | k
    · simp
    · rw [Nat.add_sub_cancel, pow_succ _ (k + 1), pow_succ _ k, ← inv_pow]
      ring
  have h4 : mfderiv I 𝓘(ℝ, ℂ) (fun q => (starRingEnd ℂ (f q))⁻¹ ^ k) p = _ :=
    (h2.hasMFDerivAt.comp p h1).mfderiv
  let D : ℂ := mfderiv I 𝓘(ℝ, ℂ) f p v
  rw [covDeriv, h4, covDeriv]
  change -(k * (starRingEnd ℂ (f p))⁻¹ ^ (k + 1) : ℂ) * starRingEnd ℂ D +
    ((k * θ p v : ℝ) : ℂ) * Complex.I * (starRingEnd ℂ (f p))⁻¹ ^ k =
      -(k * (starRingEnd ℂ (f p))⁻¹ ^ (k + 1) * starRingEnd ℂ (D +
        (((1 : ℕ) * θ p v : ℝ) : ℂ) * Complex.I * f p))
  have h5 : (starRingEnd ℂ (f p))⁻¹ ^ (k + 1) * starRingEnd ℂ (f p) =
      (starRingEnd ℂ (f p))⁻¹ ^ k := by
    rw [pow_succ, mul_assoc, inv_mul_cancel₀ h0', mul_one]
  simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_mul,
    Complex.ofReal_natCast, Nat.cast_one, one_mul]
  linear_combination (-(k * θ p v * Complex.I : ℂ)) * h5

end ConjugateFrame

section FormulaFixesOperators

/-- Near every point of the circle bundle some smooth section without zeros is conjugate to a
holomorphic one: its covariant derivative is antilinear for the complex structure. -/
theorem exists_conjugateFrame (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h)
    (k : ℕ+) (p₀ : Q.CircleBundle) : ∃ s ∈ Q.smoothSections k, s p₀ ≠ 0 ∧ ∀ᶠ p in 𝓝 p₀,
      ∀ v w, Q.dproj p w = Q.complexStructure h hh (Q.projIrr p) (Q.dproj p v) →
        Q.cov k s p w = -Complex.I * Q.cov k s p v := by
  let := Q.charted
  have := Q.isManifold
  have : T2Space (SpecialUnitaryModuli g n d) := FurtherTheory.Faithful.t2Space_moduli
  obtain ⟨U, f, hU, hp₀, hf, hrot, hol⟩ := Q.exists_holomorphic_frame h hh p₀
  have hsat : ∀ p q : Q.CircleBundle, Q.projIrr p = Q.projIrr q → p ∈ U → q ∈ U :=
    fun p q hpq hp => by
      obtain ⟨c, hc⟩ := (Q.proj_eq_iff p.1 q.1).1 (congrArg Subtype.val hpq)
      exact (hrot c p q hp hc).1
  obtain ⟨ρ, -, hρ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 (moduliDim g n))
    (Q.projIrr p₀)).mem_iff.1 (FurtherTheory.Faithful.exists_projIrr_eq_mem_nhds Q hU hp₀)
  have hρU : ∀ p, Q.projIrr p ∈ tsupport ρ → p ∈ U := fun p hp => by
    obtain ⟨q, hq, hqp⟩ := hρ hp
    exact hsat q p hqp hq
  have hπ : ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) ∞ Q.projIrr := Q.contMDiff_proj
  have hfd : ∀ q ∈ U, MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) f q := fun q hq =>
    (hf.contMDiffAt (hU.mem_nhds hq)).mdifferentiableAt (by simp)
  have h0 : ∀ q ∈ U, starRingEnd ℂ (f q) ≠ 0 := fun q hq => (map_ne_zero _).2 (hol q hq).1
  have hev : ∀ᶠ p in 𝓝 p₀,
      (fun q => (ρ (Q.projIrr q) : ℂ) * (starRingEnd ℂ (f q))⁻¹ ^ (k : ℕ)) =ᶠ[𝓝 p]
        fun q => (starRingEnd ℂ (f q))⁻¹ ^ (k : ℕ) := by
    have h1 := (hπ.continuous.continuousAt (x := p₀)).eventually ρ.eventuallyEq_one
    filter_upwards [h1.eventually_nhds] with p hp
    filter_upwards [hp] with q hq
    rw [hq, Pi.one_apply, Complex.ofReal_one, one_mul]
  refine ⟨fun q => (ρ (Q.projIrr q) : ℂ) * (starRingEnd ℂ (f q))⁻¹ ^ (k : ℕ),
    ⟨fun q => ?_, fun c p q hpq => ?_⟩, ?_, ?_⟩
  · by_cases hq : Q.projIrr q ∈ tsupport ρ
    · have h1 : ContMDiffAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞ (fun q => (ρ (Q.projIrr q) : ℂ)) q :=
        Complex.ofRealCLM.contMDiff.contMDiffAt.comp q (ρ.contMDiffAt.comp q (hπ q))
      have h2 : ContMDiffAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞
          (fun q => (starRingEnd ℂ (f q))⁻¹ ^ (k : ℕ)) q := by
        have h3 : ContDiffAt ℝ ∞ (fun z : ℂ => (starRingEnd ℂ z)⁻¹ ^ (k : ℕ)) (f q) :=
          ((Complex.conjCLE.contDiff.contDiffAt).inv (h0 q (hρU q hq))).pow _
        exact h3.contMDiffAt.comp q (hf.contMDiffAt (hU.mem_nhds (hρU q hq)))
      exact contDiff_mul.contMDiff.contMDiffAt.comp q (h1.prodMk_space h2)
    · refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hπ.continuous.continuousAt.eventually
        ((isClosed_tsupport ρ).isOpen_compl.mem_nhds hq)] with x hx
      rw [image_eq_zero_of_notMem_tsupport hx, Complex.ofReal_zero, zero_mul]
  · have h1 : Q.projIrr p = Q.projIrr q := Subtype.ext ((Q.proj_eq_iff _ _).2 ⟨c, hpq⟩)
    change (ρ (Q.projIrr q) : ℂ) * (starRingEnd ℂ (f q))⁻¹ ^ (k : ℕ) * (c : ℂ) ^ (k : ℕ) =
      (ρ (Q.projIrr p) : ℂ) * (starRingEnd ℂ (f p))⁻¹ ^ (k : ℕ)
    by_cases hp : p ∈ U
    · have h2 : starRingEnd ℂ (c : ℂ) * c = 1 := by
        rw [← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe, Complex.ofReal_one]
      rw [← (hrot c p q hp hpq).2, h1, map_mul, mul_inv, inv_eq_of_mul_eq_one_right h2]
      ring
    · rw [← h1, image_eq_zero_of_notMem_tsupport fun h => hp (hρU p h), Complex.ofReal_zero,
        zero_mul, zero_mul, zero_mul]
  · rw [hev.self_of_nhds.self_of_nhds]
    exact pow_ne_zero _ (inv_ne_zero (h0 p₀ hp₀))
  · filter_upwards [hev, hU.mem_nhds hp₀] with p hp hpU v w hvw
    have h1 : ∀ v,
        Q.cov k (fun q => (ρ (Q.projIrr q) : ℂ) * (starRingEnd ℂ (f q))⁻¹ ^ (k : ℕ)) p v =
          -(k * (starRingEnd ℂ (f p))⁻¹ ^ ((k : ℕ) + 1) *
            starRingEnd ℂ (covDeriv (𝓡 (moduliDim g n + 1)) Q.θ 1 f p v)) := fun v => by
      rw [← covDeriv_conj_inv_pow (hfd p hpU) (hol p hpU).1]
      simp only [QuantumModuli.cov, covDeriv, hp.mfderiv_eq, hp.self_of_nhds]
      rfl
    rw [h1, h1, (hol p hpU).2 v w hvw, map_mul, Complex.conj_I]
    ring

/-- On a section that is conjugate to a holomorphic one near a point Hitchin's formula is a
multiple: only the term with the function is left. -/
theorem hitchinOperatorValue_of_conjugate {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    {hh : IsTeichmullerPoint h} {k : ℕ+} {s : Q.CircleBundle → ℂ} {p : Q.CircleBundle}
    (hs : ∀ᶠ q in 𝓝 p, ∀ v w, Q.dproj q w = Q.complexStructure h hh (Q.projIrr q) (Q.dproj q v) →
      Q.cov k s q w = -Complex.I * Q.cov k s q v) {ι : Type*} [Fintype ι]
    (div : (irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))) →
      irreducibleModuli g n d → ℝ) (l m : ℕ)
    (X : ι → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)))
    (dF : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) → ℝ)
    (f : irreducibleModuli g n d → ℂ) :
    hitchinOperatorValue (Q.complexStructure h hh) div Q.projIrr (Q.covAlong k) l m X dF f s p =
      1 / (2 * (l + m)) * (Complex.I * l * f (Q.projIrr p) * s p) := by
  have h1 : ∀ᶠ q in 𝓝 p, ∀ Z, partOneZero (Q.complexStructure h hh (Q.projIrr q))
      (Q.covAlong k s q) Z = 0 := by
    filter_upwards [hs] with q hq Z
    have hsurj := Function.surjInv_eq (Q.surjective_mfderiv_proj q)
    have h2 := hq (Function.surjInv (f := Q.dproj q) (Q.surjective_mfderiv_proj q) Z)
      (Function.surjInv (f := Q.dproj q) (Q.surjective_mfderiv_proj q)
        (Q.complexStructure h hh (Q.projIrr q) Z)) ((hsurj _).trans (congrArg _ (hsurj Z).symm))
    rw [partOneZero, QuantumModuli.covAlong, QuantumModuli.covAlong, h2]
    linear_combination (Q.cov k s q (Function.surjInv (f := Q.dproj q)
      (Q.surjective_mfderiv_proj q) Z) / 2) * Complex.I_sq
  have h2 : ∀ r, (fun q => partOneZero (Q.complexStructure h hh (Q.projIrr q)) (Q.covAlong k s q)
      (X r (Q.projIrr q))) =ᶠ[𝓝 p] 0 := fun r => h1.mono fun q hq => hq _
  have h3 : ∀ r, Q.covAlong k (fun q => partOneZero (Q.complexStructure h hh (Q.projIrr q))
      (Q.covAlong k s q) (X r (Q.projIrr q))) p = 0 := fun r => funext fun Z => by
    simp only [QuantumModuli.covAlong, QuantumModuli.cov, covDeriv, (h2 r).mfderiv_eq,
      (h2 r).self_of_nhds]
    have h5 := Q.cov_smul k (contMDiff_const (c := (0 : ℂ))) 0 p
      (Function.surjInv (f := Q.dproj p) (Q.surjective_mfderiv_proj p) Z)
    rwa [zero_mul, zero_smul] at h5
  have h4 : ∀ r, partOneZero (Q.complexStructure h hh (Q.projIrr p)) (Q.covAlong k s p)
      (X r (Q.projIrr p)) = 0 := fun r => (h2 r).self_of_nhds
  simp only [hitchinOperatorValue, h3, h4]
  simp [partOneZero]

/-- **Hitchin's formula does not leave the operators free up to scalars**: if adding the multiples
by a one-form on Teichmüller space gives operators of the formula again, then the one-form is the
derivative of a function. -/
theorem exists_hasDerivAt_of_hasExplicitFormula_add {k : ℕ+} {u : Q.OperatorFamily}
    {a : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) → ℝ}
    (h₀ : Q.HasExplicitFormula k u)
    (h₁ : Q.HasExplicitFormula k fun h v => u h v + (a h v : ℂ) • LinearMap.id)
    (p : Q.CircleBundle) : ∃ G : (SurfaceGroupExtension g →* SL(2, ℝ)) → ℝ,
      ∀ c, IsSmoothMarkingCurve c → ∀ t : ℝ,
        HasDerivAt (fun τ => G (c τ)) (a (c t) (markingVelocity c t)) t := by
  obtain ⟨γ, F, κ, -, -, h₀⟩ := h₀
  obtain ⟨γ', F', κ', -, -, h₁⟩ := h₁
  refine ⟨fun h => κ' / (2 * (κ' + n)) * F' h (Q.projIrr p) -
    κ / (2 * (κ + n)) * F h (Q.projIrr p), fun c hc t => ?_⟩
  obtain ⟨R, X, f, -, -, ⟨c₁, hc₁, -, hf⟩, hu⟩ := h₀ c hc t
  obtain ⟨R', X', f', -, -, ⟨c₂, hc₂, -, hf'⟩, hu'⟩ := h₁ c hc t
  obtain ⟨-, x, y, hx, -, hxy⟩ := hf (Q.projIrr p)
  obtain ⟨-, x', y', hx', -, hxy'⟩ := hf' (Q.projIrr p)
  obtain ⟨s, hs, hs0, hsp⟩ := exists_conjugateFrame Q (c t) (hc.1 t) k p
  have e := hu s hs p
  have e' := hu' s hs p
  rw [hitchinOperatorValue_of_conjugate Q hsp, hxy] at e
  rw [hitchinOperatorValue_of_conjugate Q hsp, hxy', LinearMap.add_apply, Pi.add_apply, e] at e'
  have h2 : (a (c t) (markingVelocity c t) : ℂ) = κ' / (2 * (κ' + n)) * (x' - Complex.I * y') -
      κ / (2 * (κ + n)) * (x - Complex.I * y) := by
    refine mul_right_cancel₀ hs0 ?_
    have e2 : ((a (c t) (markingVelocity c t) : ℂ) • LinearMap.id (R := ℂ)) s p =
      a (c t) (markingVelocity c t) * s p := rfl
    rw [e2] at e'
    linear_combination e' - (κ' / (2 * (κ' + n)) * (x' - Complex.I * y') -
      κ / (2 * (κ + n)) * (x - Complex.I * y)) * s p * Complex.I_sq
  refine ((hx'.const_mul _).sub (hx.const_mul _)).congr_deriv ?_
  have h3 : ∀ m : ℕ, (m / (2 * (m + n)) : ℂ) = (m / (2 * (m + n)) : ℝ) := fun m => by
    push_cast
    rfl
  rw [h3, h3] at h2
  have h4 := congrArg Complex.re h2
  rw [Complex.ofReal_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at h4
  rw [h4]
  simp

open FurtherTheory.Faithful FurtherNotions in
/-- In genus two, for `SU(2)` and degree `0`, the operators of some connection in the Verlinde
bundle do not give Hitchin's connection: they are not those of his formula. -/
theorem exists_isConnectionForm_and_not_isHitchinOperator :
    ∃ (Q : QuantumModuli 2 2 (0 : ZMod 2)) (k : ℕ+) (u : Q.OperatorFamily),
      Q.IsConnectionForm k u ∧ ¬ Q.IsHitchinOperator k u := by
  obtain ⟨Q⟩ := nonempty_quantumModuli le_rfl two_pos (0 : ZMod 2)
  obtain ⟨N, ⟨C⟩⟩ := exists_teichmullerCoordinates le_rfl
  obtain ⟨u, hu, -⟩ := exists_isProjectivelyFlat_of_isHitchinFrame
    (hasProjectiveFrames_genusTwo Q).nonempty (exists_isHitchinFrame_genusTwo Q C) 1
  obtain ⟨p⟩ := nonempty_irrTotal Q
  by_contra! H
  have hM : HasSmoothModuli 2 2 (0 : ZMod 2) := .inr ⟨rfl, rfl, rfl⟩
  have h₁ := H Q 1 _ (isConnectionForm_add_scalar Q hu.toIsConnectionForm
    (a := fun h v => (HexagonFamily.traceForm h v : ℂ))
    ⟨fun c c' hc hc' e t => congrArg _ (HexagonFamily.traceForm_congr hc hc' e t),
    fun c c₁ c₂ _ _ _ t e₁ e₂ x y hv => by
      simp only [HexagonFamily.traceForm, e₁, e₂, hv, Pi.add_apply, Pi.smul_apply, Matrix.trace_add,
        Matrix.trace_smul, smul_eq_mul]
      push_cast
      ring, fun Γ _ hΓ => Complex.ofRealCLM.contDiff.comp (HexagonFamily.contDiff_traceForm hΓ)⟩)
  obtain ⟨G, hG⟩ := exists_hasDerivAt_of_hasExplicitFormula_add Q
    ((H Q 1 u hu.toIsConnectionForm).formula hM) (h₁.formula hM) p
  refine HexagonFamily.not_hasDerivAt_traceForm (S := fun h => Complex.exp (G h))
    (fun _ _ => Complex.exp_ne_zero _) fun c hc t => ?_
  exact ((hG c hc t).ofReal_comp.cexp).congr_deriv (mul_comm _ _)

/-- In genus two, for `SU(2)` and degree `0`, no automorphism of the line bundle lies over a
constant map of the moduli space. -/
theorem exists_isEmpty_bundleLift :
    ∃ (Q : QuantumModuli 2 2 (0 : ZMod 2)) (m₀ : SpecialUnitaryModuli 2 2 (0 : ZMod 2)),
      IsEmpty (Q.BundleLift fun _ m => m = m₀) := by
  obtain ⟨Q⟩ := FurtherTheory.Faithful.nonempty_quantumModuli le_rfl two_pos (0 : ZMod 2)
  obtain ⟨p⟩ := FurtherTheory.Faithful.nonempty_irrTotal Q
  obtain ⟨m₀, hm⟩ := Moduli.Sanity.trivial_notMem_irreducibleModuli 2
  refine ⟨Q, m₀, ⟨fun Φ => hm ?_⟩⟩
  have h := Φ.rel_proj (Φ.toHomeomorph.symm p.1)
  rw [Homeomorph.apply_symm_apply] at h
  exact h ▸ p.2

end FormulaFixesOperators

end QuantumRep.SUn.Representation.Sanity

end
