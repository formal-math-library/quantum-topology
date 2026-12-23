/-
Tests of smooth sections of the Verlinde bundle and of the curvature of connections in it.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Assembly.QuantumModuli
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.IrreducibleClass
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.Quantum
import Canon.Lemmas.FurtherNotions.HexagonFamily.ScalarForm
import Canon.Lemmas.QuantisationTheory.FlatnessClauses
import Canon.Lemmas.QuantisationTheory.HitchinCurvature
import Canon.Lemmas.QuantisationTheory.HitchinSections
import Canon.Lemmas.QuantisationTheory.SmoothSlices
import Canon.Lemmas.QuantumRep.RightAngledHexagon
import Canon.Lemmas.FurtherProofs.HitchinFlatness.SmoothStructure
import Canon.QuantumRep.SUn.HitchinConnection.Sanity
import Canon.QuantumRep.SUn.HitchinFlatness
import Canon.QuantumRep.SUn.Representation.Sanity
import Canon.QuantumRep.SUn.Teichmuller.Sanity
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Canon.Lemmas.AdditionalLemmas.PrequantisedPlane

/-!
# Tests of the curvature

The covariant derivative along a path is that of Hitchin's connection; for constant operators
the curvature on constant families is their commutator, so it is zero for scalar ones and not
scalar for two matrices that do not commute; the zero section is smooth and sums of smooth
sections are smooth; a scalar curvature is one alternating number for all sections, and a section
has one value at two markings of one point.  For Hitchin operators the iterated covariant
derivatives exist and the curvature is linear over the functions on Teichmüller space.

Differentiating the equation of holomorphic sections along a path gives the equation of
Hitchin's operators, so these preserve the bundle where all points are irreducible.  Operators that
depend linearly on the tangent vector need not preserve it, such as multiples of a function on the
moduli space whose product with a holomorphic section is not holomorphic, and operators that read a
section at another point are not local, so they are no differential operators.  For `SU(1)`
in genus two the unit section and its multiples by squared traces are smooth sections, the zero
operators are a connection with curvature zero, a one-form made of squared traces keeps
the curvature scalar, and the identity at every tangent vector, though it preserves the fibres
and has commutator zero, is no connection, nor are the multiples of the identity by an entry of the
velocity, which depend on the marking.  Sections of the wrong level, sections that change
with the marking, steps, families that are smooth only separately or differentiable only finitely
often are no smooth sections, the derivative takes sections out of lines that move, and a curvature
form has to be smooth and linear in the velocities.

With the sign that p.7 of the source prints at `∇_{G∂F}` no multiple of the operator gives a
connection on the holomorphic sections of the prequantised plane.
-/

noncomputable section

namespace QuantumRep.SUn.HitchinFlatness.Sanity

open FlatConnection
open scoped Manifold ContDiff MatrixGroups Topology

/-- Along a path the covariant derivative is that of the connection `∇̂ᵗ - u`. -/
theorem covDerivAlong_eq_derivSubOperator {A V X : Type*} (velocity : (ℝ → A) → ℝ → V)
    (u : A → V → (X → ℂ) →ₗ[ℂ] (X → ℂ)) (S : A → X → ℂ) (c : ℝ → A) (t : ℝ) :
    covDerivAlong velocity u c (fun τ => S (c τ)) t = derivSubOperator velocity u S c t :=
  rfl

/-- The family `τ + 1` has derivative `1` at `0` along any path. -/
theorem covDerivAlong_zero :
    covDerivAlong (fun (_ : ℝ → Unit) _ => ()) (fun _ _ => (0 : (Unit → ℂ) →ₗ[ℂ] (Unit → ℂ)))
      (fun _ => ()) (fun τ _ => (τ : ℂ) + 1) 0 () = 1 := by
  have h : HasDerivAt (fun τ : ℝ => (τ : ℂ) + 1) 1 0 :=
    (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).add_const 1
  simp [covDerivAlong, h.deriv]

/-- Where the operators do not depend on the point, the curvature on a constant family of
vectors is the commutator of the operators. -/
theorem curvatureOnFamily_const {A V X : Type*} (velocity : (ℝ → A) → ℝ → V)
    (u : A → V → (X → ℂ) →ₗ[ℂ] (X → ℂ)) (Γ : ℝ → ℝ → A) (v w : V) (U W : (X → ℂ) →ₗ[ℂ] (X → ℂ))
    (hv : ∀ σ τ, velocity (fun σ' => Γ σ' τ) σ = v) (hw : ∀ σ τ, velocity (Γ σ) τ = w)
    (hU : ∀ a, u a v = U) (hW : ∀ a, u a w = W) (s : X → ℂ) (σ τ : ℝ) :
    curvatureOnFamily velocity u Γ (fun _ => s) σ τ = U (W s) - W (U s) := by
  have h1 : ∀ σ', covDerivAlong velocity u (Γ σ') (fun _ => s) τ = -W s := fun σ' =>
    funext fun q => by simp [covDerivAlong, hw, hW]
  have h2 : ∀ τ', covDerivAlong velocity u (fun σ' => Γ σ' τ') (fun _ => s) σ = -U s := fun τ' =>
    funext fun q => by simp [covDerivAlong, hv, hU]
  simp only [curvatureOnFamily, h1, h2]
  funext q
  simp only [covDerivAlong, Pi.sub_apply, hv, hw, hU, hW, deriv_const, map_neg, Pi.neg_apply]
  ring

/-- The projection to the first coordinate, put in the second. -/
def raiseOp : (Bool → ℂ) →ₗ[ℂ] (Bool → ℂ) where
  toFun s b := bif b then s false else 0
  map_add' s t := funext fun b => by cases b <;> simp
  map_smul' a s := funext fun b => by cases b <;> simp

/-- The projection to the second coordinate, put in the first. -/
def lowerOp : (Bool → ℂ) →ₗ[ℂ] (Bool → ℂ) where
  toFun s b := bif b then 0 else s true
  map_add' s t := funext fun b => by cases b <;> simp
  map_smul' a s := funext fun b => by cases b <;> simp

/-- Two operators that do not commute give a curvature that is no scalar. -/
theorem not_scalar_curvature :
    ¬ ∃ a : ℂ, ∀ (s : Bool → ℂ) (p : Bool),
      curvatureOnFamily
        (fun (c : ℝ → ℝ × ℝ) t => deriv (fun τ => (c τ).1) t)
        (fun _ v => bif decide (v = 1) then raiseOp else lowerOp)
        (fun σ τ => (σ, τ)) (fun _ => s) 0 0 p = a * s p := by
  rintro ⟨a, ha⟩
  have h : ∀ s : Bool → ℂ, curvatureOnFamily
      (fun (c : ℝ → ℝ × ℝ) t => deriv (fun τ => (c τ).1) t)
      (fun _ v => bif decide (v = 1) then raiseOp else lowerOp)
      (fun σ τ => (σ, τ)) (fun _ => s) 0 0 = raiseOp (lowerOp s) - lowerOp (raiseOp s) :=
    fun s => curvatureOnFamily_const _ _ _ 1 0 raiseOp lowerOp (fun _ _ => by simp)
      (fun _ _ => by simp) (fun _ => by simp) (fun _ => by simp) s 0 0
  have h1 := ha (fun b => bif b then 1 else 0) true
  have h2 := ha (fun b => bif b then 0 else 1) false
  rw [h] at h1 h2
  simp [raiseOp, lowerOp] at h1 h2
  rw [← h1] at h2
  norm_num at h2

/-- Along two equal velocities a scalar curvature vanishes, the two-form being alternating. -/
theorem curvatureOnFamily_eq_zero_of_velocity_eq :
    ∀ (A X V : Type) [AddCommGroup V] [Module ℝ V] (family : (ℝ → ℝ → A) → Prop)
      (velocity : (ℝ → A) → ℝ → V) (u : A → V → (X → ℂ) →ₗ[ℂ] (X → ℂ))
      (sec : (A → X → ℂ) → Prop), HasScalarCurvatureOn family velocity u sec →
      ∀ Γ, family Γ → ∀ S, sec S → ∀ σ τ : ℝ,
        velocity (fun σ' => Γ σ' τ) σ = velocity (Γ σ) τ →
        curvatureOnFamily velocity u Γ S σ τ = 0 := by
  intro A X V _ _ family velocity u sec h Γ hΓ S hS σ τ e
  obtain ⟨α, hα, -, hc⟩ := h
  funext p
  rw [hc Γ hΓ S hS σ τ p, e, hα, zero_mul, Pi.zero_apply]

/-- The curvature multiplies all sections by one number. -/
theorem curvatureOnFamily_mul_comm :
    ∀ (A X V : Type) [AddCommGroup V] [Module ℝ V] (family : (ℝ → ℝ → A) → Prop)
      (velocity : (ℝ → A) → ℝ → V) (u : A → V → (X → ℂ) →ₗ[ℂ] (X → ℂ))
      (sec : (A → X → ℂ) → Prop), HasScalarCurvatureOn family velocity u sec →
      ∀ Γ, family Γ → ∀ S T, sec S → sec T → ∀ (σ τ : ℝ) (p q : X),
        curvatureOnFamily velocity u Γ S σ τ p * T (Γ σ τ) q =
          curvatureOnFamily velocity u Γ T σ τ q * S (Γ σ τ) p := by
  intro A X V _ _ family velocity u sec h Γ hΓ S T hS hT σ τ p q
  obtain ⟨α, -, -, hc⟩ := h
  rw [hc Γ hΓ S hS σ τ p, hc Γ hΓ T hT σ τ q]
  ring

/-- Non-example: operators that do not commute, on a plane of parameters, have no scalar
curvature. -/
theorem not_hasScalarCurvatureOn_raise_lower :
    ¬ HasScalarCurvatureOn (fun Γ : ℝ → ℝ → ℝ × ℝ => Γ = fun σ τ => (σ, τ))
      (fun (c : ℝ → ℝ × ℝ) t => deriv (fun τ => (c τ).1) t)
      (fun _ v => bif decide (v = 1) then raiseOp else lowerOp)
      (fun S : ℝ × ℝ → Bool → ℂ => ∃ s : Bool → ℂ, S = fun _ => s) := by
  rintro ⟨α, -, -, hc⟩
  refine not_scalar_curvature ⟨α (0, 0) (deriv (fun τ : ℝ => τ) 0) (deriv (fun _ : ℝ => (0 : ℝ)) 0),
    fun s p => ?_⟩
  have := hc _ rfl (fun _ => s) ⟨s, rfl⟩ 0 0 p
  simpa using this

/-- A connection that preserves the fibres has operators that map a constant section's value into
its fibre. -/
theorem apply_mem_of_preservesFibres :
    ∀ (A X V : Type) (valid : A → Prop) (path : (ℝ → A) → Prop)
      (hpath : ∀ c, path c → ∀ t, valid (c t)) (fibre : ∀ a, valid a → Submodule ℂ (X → ℂ))
      (velocity : (ℝ → A) → ℝ → V) (u : A → V → (X → ℂ) →ₗ[ℂ] (X → ℂ))
      (sec : (A → X → ℂ) → Prop), PreservesFibres hpath fibre velocity u sec →
      ∀ s : X → ℂ, sec (fun _ => s) → ∀ c, ∀ hc : path c, ∀ t : ℝ,
        u (c t) (velocity c t) s ∈ fibre (c t) (hpath c hc t) := by
  intro A X V valid path hpath fibre velocity u sec h s hs c hc t
  have h' := h _ hs c hc t
  have e : derivSubOperator velocity u (fun _ => s) c t = -u (c t) (velocity c t) s := by
    funext q
    simp [derivSubOperator]
  rw [e] at h'
  simpa using h'

/-- The trivial connection preserves the trivial sub-bundle of one line. -/
theorem preservesFibres_zero :
    PreservesFibres (A := Unit) (valid := fun _ => True) (path := fun _ => True)
      (fun _ _ _ => trivial) (fun _ _ => LinearMap.ker (LinearMap.proj true : (Bool → ℂ) →ₗ[ℂ] ℂ))
      (fun _ _ => ()) (fun _ _ => 0) (fun S => ∃ s : Bool → ℂ, s true = 0 ∧ S = fun _ => s) := by
  rintro S ⟨s, hs, rfl⟩ c - t
  simp [derivSubOperator]

/-- Non-example: two values at the markings of one point make no section. -/
theorem not_isSmoothFamilyOfSections_two_values :
    ¬ IsSmoothFamilyOfSections 𝓘(ℝ) (fun (_ : Bool) (_ : True) => (⊤ : Submodule ℂ (ℝ → ℂ)))
      (fun _ _ => True) (fun _ => False) (fun b _ => bif b then 1 else 2) := fun h => by
  have := congrFun (h.2.1 true false trivial) 0
  norm_num at this

/-- Example: a constant family is a smooth section. -/
theorem isSmoothFamilyOfSections_const :
    IsSmoothFamilyOfSections 𝓘(ℝ) (fun (_ : Bool) (_ : True) => (⊤ : Submodule ℂ (ℝ → ℂ)))
      (fun _ _ => True) (fun _ => True) (fun _ _ => 1) :=
  ⟨fun _ _ => Submodule.mem_top, fun _ _ _ => rfl, fun _ _ => contMDiff_const⟩

/-- Example: on a plane the one-form `x dy` gives a curvature that is scalar and not zero. -/
theorem hasScalarCurvatureOn_not_flat :
    HasScalarCurvatureOn (fun Γ : ℝ → ℝ → ℝ × ℝ => Γ = fun σ τ => (σ, τ))
      (fun (c : ℝ → ℝ × ℝ) t => deriv c t)
      (fun a v => ((a.1 * v.2 : ℝ) : ℂ) • (LinearMap.id : (Unit → ℂ) →ₗ[ℂ] (Unit → ℂ)))
      (fun S : ℝ × ℝ → Unit → ℂ => S = fun _ _ => 1) := by
  have hσ : ∀ s t : ℝ, deriv (fun σ' : ℝ => (σ', t)) s = (1, 0) := fun s t =>
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s t)).deriv
  have hτ : ∀ s t : ℝ, deriv (fun τ' : ℝ => (s, τ')) t = (0, 1) := fun s t =>
    ((hasDerivAt_const t s).prodMk (hasDerivAt_id t)).deriv
  have hc : ∀ s : ℝ, deriv (fun σ' : ℝ => (σ' : ℂ)) s = 1 := fun s =>
    ((Complex.ofRealCLM.hasDerivAt (x := s)).congr_deriv (by simp)).deriv
  refine ⟨fun _ => LinearMap.mk₂ ℝ
      (fun v w : ℝ × ℝ => ((v.2 * w.1 - v.1 * w.2 : ℝ) : ℂ)) ?_ ?_ ?_ ?_, ?_, ?_, ?_⟩
  · intros; simp; ring
  · intros; simp; ring
  · intros; simp; ring
  · intros; simp; ring
  · intro a v
    simp [mul_comm]
  · rintro _ rfl
    simpa [hσ, hτ] using contDiff_const
  · rintro _ rfl _ rfl σ τ p
    simp [curvatureOnFamily, covDerivAlong, hσ, hτ, hc]

/-- Example: a section that moves in a sub-bundle that moves, the lines through `x ↦ x + a`, is
smooth. -/
theorem isSmoothFamilyOfSections_moving_line :
    IsSmoothFamilyOfSections 𝓘(ℝ)
      (fun (a : ℝ) (_ : True) => Submodule.span ℂ {fun x : ℝ => ((x + a : ℝ) : ℂ)})
      Eq (fun Γ => Γ = fun σ τ => σ + τ) (fun a x => ((x + a : ℝ) : ℂ)) := by
  refine ⟨fun a _ => Submodule.mem_span_singleton_self _, fun a a' h => by rw [h], ?_⟩
  rintro _ rfl
  exact Complex.ofRealCLM.contMDiff.comp
    (contMDiff_snd.add ((contDiff_fst.add contDiff_snd).contMDiff.comp contMDiff_fst))

/-- Non-example: a step in the parameter is no smooth family of sections. -/
theorem not_isSmoothFamilyOfSections_step :
    ¬ IsSmoothFamilyOfSections 𝓘(ℝ) (fun (_ : ℝ) (_ : True) => (⊤ : Submodule ℂ (ℝ → ℂ)))
      Eq (fun Γ => Γ = fun σ _ => σ) (fun a _ => if a < 0 then 0 else 1) := fun h => by
  have hc := (h.2.2 _ rfl).continuous.comp
    (show Continuous fun σ : ℝ => ((σ, (0 : ℝ)), (0 : ℝ)) by fun_prop)
  have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Iio (0 : ℝ)))
  have h1 : Filter.Tendsto (fun σ : ℝ => if σ < 0 then (0 : ℂ) else 1) (𝓝[<] (0 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun σ (hσ : σ < 0) =>
      (if_pos hσ).symm)
  simpa using tendsto_nhds_unique h0 h1

/-- Non-example: a value outside the fibre is no section. -/
theorem not_isSmoothFamilyOfSections_outside :
    ¬ IsSmoothFamilyOfSections 𝓘(ℝ) (fun (_ : Bool) (_ : True) => (⊥ : Submodule ℂ (ℝ → ℂ)))
      (fun _ _ => True) (fun _ => True) (fun _ _ => 1) := fun h => by
  simpa using congrFun ((Submodule.mem_bot ℂ).1 (h.1 true trivial)) 0

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}

/-- The functions on the circle bundle over the irreducible locus. -/
abbrev IrrSections (Q : QuantumModuli g n d) : Type :=
  {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ

/-- The zero section is smooth. -/
theorem isSmoothVerlindeSection_zero : Q.IsSmoothVerlindeSection k 0 :=
  ⟨fun _ _ => zero_mem _, fun _ _ _ => rfl, fun _ _ => contMDiff_const⟩

/-- The sum of two smooth sections is smooth. -/
theorem isSmoothVerlindeSection_add
    {S T : (SurfaceGroupExtension g →* SL(2, ℝ)) →
      {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ}
    (hS : Q.IsSmoothVerlindeSection k S) (hT : Q.IsSmoothVerlindeSection k T) :
    Q.IsSmoothVerlindeSection k (S + T) :=
  ⟨fun h hh => add_mem (hS.1 h hh) (hT.1 h hh),
    fun h h' e => by simp [hS.2.1 h h' e, hT.2.1 h h' e],
    fun Γ hΓ => (hS.2.2 Γ hΓ).add (hT.2.2 Γ hΓ)⟩

/-- A value outside the fibre is no smooth section. -/
theorem not_isSmoothVerlindeSection
    {S : (SurfaceGroupExtension g →* SL(2, ℝ)) →
      {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ}
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h}
    (hS : S h ∉ Q.verlindeFibre k h hh) : ¬ Q.IsSmoothVerlindeSection k S :=
  fun H => hS (H.1 h hh)

/-- The trivial connection has curvature zero. -/
theorem hasScalarCurvatureOn_zero :
    HasScalarCurvatureOn IsSmoothMarkingFamily markingVelocity
      (fun _ _ => (0 : IrrSections Q →ₗ[ℂ] IrrSections Q)) (Q.IsSmoothVerlindeSection k) := by
  refine ⟨0, fun _ _ => rfl, fun _ _ => contDiff_const, fun Γ hΓ S hS σ τ p => ?_⟩
  simp only [curvatureOnFamily, covDerivAlong, Pi.sub_apply, LinearMap.zero_apply,
    Pi.zero_apply, sub_zero, zero_mul]
  set F : ℝ × ℝ → ℂ := fun z => S (Γ z.1 z.2) p with hFdef
  have hF : ContDiff ℝ ∞ F :=
    contMDiff_iff_contDiff.1 ((hS.2.2 Γ hΓ).comp (contMDiff_id.prodMk contMDiff_const))
  have hF1 : Differentiable ℝ F := hF.differentiable (by simp)
  have hF2 : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have lσ : ∀ a b : ℝ, HasDerivAt (fun x : ℝ => (x, b)) ((1 : ℝ), (0 : ℝ)) a := fun a b =>
    (hasDerivAt_id a).prodMk (hasDerivAt_const a b)
  have lτ : ∀ a b : ℝ, HasDerivAt (fun y : ℝ => (a, y)) ((0 : ℝ), (1 : ℝ)) b := fun a b =>
    (hasDerivAt_const b a).prodMk (hasDerivAt_id b)
  have hD : ∀ z, HasFDerivAt F (fderiv ℝ F z) z := fun z => (hF1 z).hasFDerivAt
  have hD2 : ∀ (z v : ℝ × ℝ), HasFDerivAt (fun y => fderiv ℝ F y v)
      ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ F) z)) z := fun z v =>
    (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp z (hF2 z).hasFDerivAt
  have dσ : ∀ a b, deriv (fun x => F (x, b)) a = fderiv ℝ F (a, b) (1, 0) := fun a b =>
    by
      have := (hD (a, b)).comp_hasDerivAt a (lσ a b)
      exact this.deriv
  have dτ : ∀ a b, deriv (fun y => F (a, y)) b = fderiv ℝ F (a, b) (0, 1) := fun a b =>
    HasDerivAt.deriv (HasFDerivAt.comp_hasDerivAt b (hD (a, b)) (lτ a b))
  have eσ : deriv (fun x => fderiv ℝ F (x, τ) (0, 1)) σ =
      fderiv ℝ (fderiv ℝ F) (σ, τ) (1, 0) (0, 1) :=
    by
      have := (hD2 (σ, τ) (0, 1)).comp_hasDerivAt σ (lσ σ τ)
      exact this.deriv
  have eτ : deriv (fun y => fderiv ℝ F (σ, y) (1, 0)) τ =
      fderiv ℝ (fderiv ℝ F) (σ, τ) (0, 1) (1, 0) :=
    HasDerivAt.deriv (HasFDerivAt.comp_hasDerivAt τ (hD2 (σ, τ) (1, 0)) (lτ σ τ))
  change deriv (fun σ' => deriv (fun τ' => F (σ', τ')) τ) σ -
    deriv (fun τ' => deriv (fun σ' => F (σ', τ')) σ) τ = 0
  simp only [dσ, dτ]
  rw [eσ, eτ, sub_eq_zero]
  exact (hF.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.2 le_top)).eq _ _

/-- An entry of the matrix of a generator in a family of marked Fuchsian representations. -/
private theorem contDiff_entry {Γ : ℝ → ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hΓ : IsSmoothMarkingFamily Γ) (x : (Fin g × Fin 2) × Fin 2 × Fin 2) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ => (markedGenerator (Γ z.1 z.2) x.1).1 x.2.1 x.2.2 :=
  hΓ.2.2 x.1 x.2.1 x.2.2

/-- The partial derivatives of a smooth function of two parameters are smooth and have equal
mixed derivatives. -/
private theorem partials {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ × ℝ → E}
    (hF : ContDiff ℝ ∞ F) :
    (ContDiff ℝ ∞ fun z : ℝ × ℝ => deriv (fun a => F (a, z.2)) z.1) ∧
      (ContDiff ℝ ∞ fun z : ℝ × ℝ => deriv (fun b => F (z.1, b)) z.2) ∧
      ∀ σ τ : ℝ, deriv (fun a => deriv (fun b => F (a, b)) τ) σ =
        deriv (fun b => deriv (fun a => F (a, b)) σ) τ := by
  have hD : ∀ z, HasFDerivAt F (fderiv ℝ F z) z := fun z =>
    ((hF.differentiable (by simp)) z).hasFDerivAt
  have d1 : ∀ a b, deriv (fun x => F (x, b)) a = fderiv ℝ F (a, b) (1, 0) := fun a b =>
    HasDerivAt.deriv (HasFDerivAt.comp_hasDerivAt a (hD (a, b))
      ((hasDerivAt_id a).prodMk (hasDerivAt_const a b)))
  have d2 : ∀ a b, deriv (fun y => F (a, y)) b = fderiv ℝ F (a, b) (0, 1) := fun a b =>
    HasDerivAt.deriv (HasFDerivAt.comp_hasDerivAt b (hD (a, b))
      ((hasDerivAt_const b a).prodMk (hasDerivAt_id b)))
  have hF' : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (m := ∞) (by simp)
  refine ⟨by simpa only [d1] using hF'.clm_apply (contDiff_const (c := ((1 : ℝ), (0 : ℝ)))),
    by simpa only [d2] using hF'.clm_apply (contDiff_const (c := ((0 : ℝ), (1 : ℝ)))),
    fun σ τ => ?_⟩
  have hD2 : ∀ z v : ℝ × ℝ, HasFDerivAt (fun y => fderiv ℝ F y v)
      ((ContinuousLinearMap.apply ℝ E v).comp (fderiv ℝ (fderiv ℝ F) z)) z := fun z v =>
    (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp z
      ((hF'.differentiable (by simp)) z).hasFDerivAt
  have e1 : deriv (fun a => fderiv ℝ F (a, τ) (0, 1)) σ =
      fderiv ℝ (fderiv ℝ F) (σ, τ) (1, 0) (0, 1) := by
    have := HasFDerivAt.comp_hasDerivAt σ (hD2 (σ, τ) (0, 1))
      ((hasDerivAt_id σ).prodMk (hasDerivAt_const σ τ))
    exact this.deriv
  have e2 : deriv (fun b => fderiv ℝ F (σ, b) (1, 0)) τ =
      fderiv ℝ (fderiv ℝ F) (σ, τ) (0, 1) (1, 0) := by
    have := HasFDerivAt.comp_hasDerivAt τ (hD2 (σ, τ) (1, 0))
      ((hasDerivAt_const τ σ).prodMk (hasDerivAt_id τ))
    exact this.deriv
  simp only [d1, d2, e1, e2]
  exact (hF.contDiffAt.isSymmSndFDerivAt
    (by simp; exact WithTop.coe_le_coe.2 le_top)).eq _ _

/-- The operators `φ · e dE` for the entries `e` at `x` and `E` at `y` of the generators: a
one-form on Teichmüller space with values in the multiplication operators. -/
def formOp (φ : IrrSections Q) (x y : (Fin g × Fin 2) × Fin 2 × Fin 2)
    (h : SurfaceGroupExtension g →* SL(2, ℝ)) (v : Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) :
    IrrSections Q →ₗ[ℂ] IrrSections Q :=
  LinearMap.mulLeft ℂ fun p =>
    φ p * (((markedGenerator h x.1).1 x.2.1 x.2.2 * v y.1 y.2.1 y.2.2 : ℝ) : ℂ)

/-- The two-form `dE ∧ de` of the entries `e` at `x` and `E` at `y`. -/
def entryTwoForm (x y : (Fin g × Fin 2) × Fin 2 × Fin 2)
    (v w : Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  v y.1 y.2.1 y.2.2 * w x.1 x.2.1 x.2.2 - v x.1 x.2.1 x.2.2 * w y.1 y.2.1 y.2.2

/-- The curvature of `∇̂ᵗ - φ e dE` on a smooth section is `φ dE ∧ de` times the section. -/
theorem curvatureOnFamily_formOp {S : (SurfaceGroupExtension g →* SL(2, ℝ)) → IrrSections Q}
    (hS : Q.IsSmoothVerlindeSection k S) {Γ : ℝ → ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hΓ : IsSmoothMarkingFamily Γ) (φ : IrrSections Q)
    (x y : (Fin g × Fin 2) × Fin 2 × Fin 2) (σ τ : ℝ)
    (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}) :
    curvatureOnFamily markingVelocity (formOp φ x y) Γ S σ τ p =
      φ p * (entryTwoForm x y (markingVelocity (fun σ' => Γ σ' τ) σ)
        (markingVelocity (Γ σ) τ) : ℂ) * S (Γ σ τ) p := by
  have he := contDiff_entry hΓ x
  have hE := contDiff_entry hΓ y
  set e : ℝ × ℝ → ℝ := fun z => (markedGenerator (Γ z.1 z.2) x.1).1 x.2.1 x.2.2 with hedef
  set E : ℝ × ℝ → ℝ := fun z => (markedGenerator (Γ z.1 z.2) y.1).1 y.2.1 y.2.2 with hEdef
  set F : ℝ × ℝ → ℂ := fun z => S (Γ z.1 z.2) p with hFdef
  have hF : ContDiff ℝ ∞ F :=
    contMDiff_iff_contDiff.1 ((hS.2.2 Γ hΓ).comp (contMDiff_id.prodMk contMDiff_const))
  obtain ⟨hE1, hE2, hE3⟩ := partials hE
  obtain ⟨hF1, hF2, hF3⟩ := partials hF
  have sl : ∀ {G : ℝ × ℝ → ℂ}, ContDiff ℝ ∞ G → ∀ a b : ℝ,
      DifferentiableAt ℝ (fun a' => G (a', b)) a ∧ DifferentiableAt ℝ (fun b' => G (a, b')) b :=
    fun {G} hG a b =>
      ⟨((hG.differentiable (by simp)) (a, b)).comp a (differentiableAt_id.prodMk
          (differentiableAt_const b)),
        ((hG.differentiable (by simp)) (a, b)).comp b ((differentiableAt_const a).prodMk
          differentiableAt_id)⟩
  have slr : ∀ {G : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ G → ∀ a b : ℝ,
      DifferentiableAt ℝ (fun a' => G (a', b)) a ∧ DifferentiableAt ℝ (fun b' => G (a, b')) b :=
    fun {G} hG a b =>
      ⟨((hG.differentiable (by simp)) (a, b)).comp a (differentiableAt_id.prodMk
          (differentiableAt_const b)),
        ((hG.differentiable (by simp)) (a, b)).comp b ((differentiableAt_const a).prodMk
          differentiableAt_id)⟩
  have cast : ∀ {f : ℝ → ℝ} {a : ℝ}, DifferentiableAt ℝ f a →
      deriv (fun t => (f t : ℂ)) a = ((deriv f a : ℝ) : ℂ) :=
    fun hf => hf.hasDerivAt.ofReal_comp.deriv
  have castd : ∀ {f : ℝ → ℝ} {a : ℝ}, DifferentiableAt ℝ f a →
      DifferentiableAt ℝ (fun t => (f t : ℂ)) a :=
    fun hf => hf.hasDerivAt.ofReal_comp.differentiableAt
  set Eσ : ℝ × ℝ → ℝ := fun z => deriv (fun a => E (a, z.2)) z.1 with hEσdef
  set Eτ : ℝ × ℝ → ℝ := fun z => deriv (fun b => E (z.1, b)) z.2 with hEτdef
  set Fσ : ℝ × ℝ → ℂ := fun z => deriv (fun a => F (a, z.2)) z.1 with hFσdef
  set Fτ : ℝ × ℝ → ℂ := fun z => deriv (fun b => F (z.1, b)) z.2 with hFτdef
  have key : curvatureOnFamily markingVelocity (formOp φ x y) Γ S σ τ p =
      (deriv (fun a => Fτ (a, τ) - φ p * ((e (a, τ) * Eτ (a, τ) : ℝ) : ℂ) * F (a, τ)) σ -
        φ p * ((e (σ, τ) * Eσ (σ, τ) : ℝ) : ℂ) *
          (Fτ (σ, τ) - φ p * ((e (σ, τ) * Eτ (σ, τ) : ℝ) : ℂ) * F (σ, τ))) -
      (deriv (fun b => Fσ (σ, b) - φ p * ((e (σ, b) * Eσ (σ, b) : ℝ) : ℂ) * F (σ, b)) τ -
        φ p * ((e (σ, τ) * Eτ (σ, τ) : ℝ) : ℂ) *
          (Fσ (σ, τ) - φ p * ((e (σ, τ) * Eσ (σ, τ) : ℝ) : ℂ) * F (σ, τ))) := rfl
  rw [key, deriv_fun_sub (sl hF2 σ τ).1
      (((castd ((slr he σ τ).1.fun_mul (slr hE2 σ τ).1)).const_mul _).fun_mul (sl hF σ τ).1),
    deriv_fun_sub (sl hF1 σ τ).2
      (((castd ((slr he σ τ).2.fun_mul (slr hE1 σ τ).2)).const_mul _).fun_mul (sl hF σ τ).2),
    deriv_fun_mul ((castd ((slr he σ τ).1.fun_mul (slr hE2 σ τ).1)).const_mul _) (sl hF σ τ).1,
    deriv_fun_mul ((castd ((slr he σ τ).2.fun_mul (slr hE1 σ τ).2)).const_mul _) (sl hF σ τ).2,
    deriv_const_mul_field, deriv_const_mul_field,
    cast ((slr he σ τ).1.fun_mul (slr hE2 σ τ).1), cast ((slr he σ τ).2.fun_mul (slr hE1 σ τ).2),
    deriv_fun_mul (slr he σ τ).1 (slr hE2 σ τ).1, deriv_fun_mul (slr he σ τ).2 (slr hE1 σ τ).2]
  simp only [entryTwoForm, markingVelocity, Matrix.of_apply]
  change _ = φ p * ((Eσ (σ, τ) * deriv (fun b => e (σ, b)) τ -
    deriv (fun a => e (a, τ)) σ * Eτ (σ, τ) : ℝ) : ℂ) * F (σ, τ)
  simp only [hFτdef, hFσdef, hEτdef, hEσdef, hF3 σ τ, hE3 σ τ]
  push_cast
  ring

/-- Example: for a scalar one-form `e dE` the curvature is the scalar two-form `dE ∧ de`, which
is not zero where the two entries are independent. -/
theorem hasScalarCurvatureOn_formOp_one (x y : (Fin g × Fin 2) × Fin 2 × Fin 2) :
    HasScalarCurvatureOn IsSmoothMarkingFamily markingVelocity (formOp (1 : IrrSections Q) x y)
      (Q.IsSmoothVerlindeSection k) := by
  refine ⟨fun _ => LinearMap.mk₂ ℝ (fun v w => (entryTwoForm x y v w : ℂ)) ?_ ?_ ?_ ?_, ?_, ?_,
    fun Γ hΓ S hS σ τ p => by simpa using curvatureOnFamily_formOp hS hΓ 1 x y σ τ p⟩
  · intros; simp [entryTwoForm]; ring
  · intros; simp [entryTwoForm]; ring
  · intros; simp [entryTwoForm]; ring
  · intros; simp [entryTwoForm]; ring
  · intro a v
    simp [entryTwoForm, mul_comm]
  · intro Γ hΓ
    obtain ⟨he1, he2, -⟩ := partials (contDiff_entry hΓ x)
    obtain ⟨hE1, hE2, -⟩ := partials (contDiff_entry hΓ y)
    exact Complex.ofRealCLM.contDiff.comp ((hE1.mul he2).sub (he1.mul hE2))

/-- Non-example: if the one-form varies over the moduli space its curvature is not scalar. -/
theorem not_hasScalarCurvatureOn_formOp
    {S : (SurfaceGroupExtension g →* SL(2, ℝ)) → IrrSections Q}
    (hS : Q.IsSmoothVerlindeSection k S) {Γ : ℝ → ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hΓ : IsSmoothMarkingFamily Γ) {φ : IrrSections Q}
    {x y : (Fin g × Fin 2) × Fin 2 × Fin 2} {σ τ : ℝ}
    (hform : entryTwoForm x y (markingVelocity (fun σ' => Γ σ' τ) σ)
      (markingVelocity (Γ σ) τ) ≠ 0)
    {p q : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}}
    (hp : S (Γ σ τ) p ≠ 0) (hq : S (Γ σ τ) q ≠ 0) (hφ : φ p ≠ φ q) :
    ¬ HasScalarCurvatureOn IsSmoothMarkingFamily markingVelocity (formOp φ x y)
      (Q.IsSmoothVerlindeSection k) := by
  rintro ⟨α, -, -, hα⟩
  have hcp := hα Γ hΓ S hS σ τ p
  have hcq := hα Γ hΓ S hS σ τ q
  rw [curvatureOnFamily_formOp hS hΓ] at hcp hcq
  exact hφ (mul_right_cancel₀ (Complex.ofReal_ne_zero.2 hform)
    ((mul_right_cancel₀ hp hcp).trans (mul_right_cancel₀ hq hcq).symm))

/-- A scalar curvature moves every section along its own line, so it is no curvature for the
bundle of lines. -/
theorem hasScalarCurvature_mul_comm
    {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      IrrSections Q →ₗ[ℂ] IrrSections Q}
    (hu : Q.HasScalarCurvature k u) {Γ : ℝ → ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hΓ : IsSmoothMarkingFamily Γ) {S : (SurfaceGroupExtension g →* SL(2, ℝ)) → IrrSections Q}
    (hS : Q.IsSmoothVerlindeSection k S) (σ τ : ℝ)
    (p q : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}) :
    curvatureOnFamily markingVelocity u Γ S σ τ p * S (Γ σ τ) q =
      curvatureOnFamily markingVelocity u Γ S σ τ q * S (Γ σ τ) p := by
  obtain ⟨-, α, -, -, hα⟩ := hu
  rw [hα Γ hΓ S hS σ τ p, hα Γ hΓ S hS σ τ q]
  ring

/-- Operators that differ by an endomorphism of the fibres preserve the bundle together. -/
theorem preservesFibres_add_iff
    {u Φ : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      IrrSections Q →ₗ[ℂ] IrrSections Q}
    (hΦ : ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t : ℝ, ∀ s ∈ Q.verlindeFibre k (c t) (hc.1 t),
      Φ (c t) (markingVelocity c t) s ∈ Q.verlindeFibre k (c t) (hc.1 t)) :
    PreservesFibres (path := IsSmoothMarkingCurve) (fun _ hc => hc.1)
        (fun h hh => Q.verlindeFibre k h hh) markingVelocity (u + Φ)
        (Q.IsSmoothVerlindeSection k) ↔
      PreservesFibres (path := IsSmoothMarkingCurve) (fun _ hc => hc.1)
        (fun h hh => Q.verlindeFibre k h hh) markingVelocity u
        (Q.IsSmoothVerlindeSection k) := by
  refine forall₂_congr fun S hS => forall₃_congr fun c hc t => ?_
  have e : derivSubOperator markingVelocity (u + Φ) S c t =
      derivSubOperator markingVelocity u S c t - Φ (c t) (markingVelocity c t) (S (c t)) := by
    funext p
    simp [derivSubOperator, sub_sub]
  rw [e]
  exact Submodule.sub_mem_iff_left _ (hΦ c hc t _ (hS.1 _ (hc.1 t)))

/-- Example: where the fibres are one space of finite rank the trivial connection preserves
them. -/
theorem preservesFibres_zero_of_fixed
    (hfix : ∀ h hh h' hh', Q.verlindeFibre k h hh = Q.verlindeFibre k h' hh')
    (hfin : ∀ h hh, FiniteDimensional ℂ (Q.verlindeFibre k h hh)) :
    PreservesFibres (path := IsSmoothMarkingCurve) (fun _ hc => hc.1)
      (fun h hh => Q.verlindeFibre k h hh) markingVelocity (fun _ _ => 0)
      (Q.IsSmoothVerlindeSection k) := by
  intro S hS c hc t
  have := hfin _ (hc.1 t)
  have hd : ∀ p, HasDerivAt (fun τ => S (c τ) p) (deriv (fun τ => S (c τ) p) t) t := by
    intro p
    have hΓ : IsSmoothMarkingFamily fun σ _ => c σ :=
      ⟨fun σ => ⟨fun _ => hc.1 σ, fun _ _ _ => contDiff_const⟩, fun _ => hc,
        fun x i j => (hc.2 x i j).comp contDiff_fst⟩
    have hF : ContDiff ℝ ∞ fun z : ℝ × ℝ => S (c z.1) p :=
      contMDiff_iff_contDiff.1 ((hS.2.2 _ hΓ).comp (contMDiff_id.prodMk contMDiff_const))
    exact (((hF.comp (contDiff_id.prodMk contDiff_const : ContDiff ℝ ∞ fun τ : ℝ => (τ, (0 : ℝ)))
      ).differentiable (by simp)) t).hasDerivAt
  have hlim : Filter.Tendsto (slope (fun τ => S (c τ)) t) (𝓝[≠] t)
      (𝓝 (derivSubOperator markingVelocity (fun _ _ => 0) S c t)) := by
    refine tendsto_pi_nhds.2 fun p => ?_
    have := hasDerivAt_iff_tendsto_slope.1 (hd p)
    simp only [derivSubOperator, LinearMap.zero_apply, Pi.zero_apply, sub_zero]
    exact this.congr fun τ => by simp [slope_def_module]
  refine (Submodule.closed_of_finiteDimensional (𝕜 := ℂ) (Q.verlindeFibre k (c t) (hc.1 t))
    ).mem_of_tendsto hlim (Filter.Eventually.of_forall fun τ => ?_)
  rw [slope_def_module]
  exact Submodule.smul_of_tower_mem _ _ (sub_mem
    (hfix (c τ) (hc.1 τ) (c t) (hc.1 t) ▸ hS.1 _ (hc.1 τ)) (hS.1 _ (hc.1 t)))

/-- A function smooth in a parameter and in a point of a manifold together has a derivative in
the parameter that is smooth in the point, and whose differential is the derivative in the
parameter of the differential. -/
private theorem paramDeriv {N : ℕ} {P : Type*} [TopologicalSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin N)) P] [IsManifold (𝓡 N) ∞ P] {F : ℝ × P → ℂ}
    (hF : ContMDiff (𝓘(ℝ).prod (𝓡 N)) 𝓘(ℝ, ℂ) ∞ F) (t : ℝ) :
    ContMDiff (𝓡 N) 𝓘(ℝ, ℂ) ∞ (fun p => deriv (fun τ => F (τ, p)) t) ∧
      ∀ (p : P) (v : EuclideanSpace ℝ (Fin N)),
        HasDerivAt (fun τ => (id (mfderiv (𝓡 N) 𝓘(ℝ, ℂ) (fun q => F (τ, q)) p v) : ℂ))
          (id (mfderiv (𝓡 N) 𝓘(ℝ, ℂ) (fun q => deriv (fun τ => F (τ, q)) t) p v)) t := by
  let φ : P → PartialEquiv P (EuclideanSpace ℝ (Fin N)) := fun p => extChartAt (𝓡 N) p
  let G : P → ℝ × EuclideanSpace ℝ (Fin N) → ℂ := fun p z => F (z.1, (φ p).symm z.2)
  have hG : ∀ p, ∀ τ : ℝ, ∀ x ∈ (φ p).target, ContDiffAt ℝ ∞ (G p) (τ, x) := by
    intro p τ x hx
    have hop : IsOpen ((Set.univ : Set ℝ) ×ˢ (φ p).target) :=
      isOpen_univ.prod (isOpen_extChartAt_target p)
    have : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin N)) 𝓘(ℝ, ℂ) ∞ (G p)
        ((Set.univ : Set ℝ) ×ˢ (φ p).target) :=
      hF.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
        ((contMDiffOn_extChartAt_symm p).comp contDiff_snd.contMDiff.contMDiffOn
          fun z hz => hz.2))
    exact (contMDiffOn_iff_contDiffOn.1 this).contDiffAt (hop.mem_nhds ⟨trivial, hx⟩)
  have hfd : ∀ p, ∀ τ : ℝ, ∀ x ∈ (φ p).target,
      HasFDerivAt (G p) (fderiv ℝ (G p) (τ, x)) (τ, x) := fun p τ x hx =>
    ((hG p τ x hx).differentiableAt (by simp)).hasFDerivAt
  have hfd' : ∀ p, ∀ τ : ℝ, ∀ x ∈ (φ p).target,
      ContDiffAt ℝ ∞ (fderiv ℝ (G p)) (τ, x) := fun p τ x hx =>
    (hG p τ x hx).fderiv_right (m := ∞) (by simp)
  have hder : ∀ p, ∀ x ∈ (φ p).target, deriv (fun τ => F (τ, (φ p).symm x)) t =
      fderiv ℝ (G p) (t, x) (1, 0) := fun p x hx => by
    have h := (hfd p t x hx).comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    exact h.deriv
  have hs : ContMDiff (𝓡 N) 𝓘(ℝ, ℂ) ∞ fun p => deriv (fun τ => F (τ, p)) t := by
    intro p
    have hx := mem_extChartAt_target (I := 𝓡 N) p
    have h1 : ContDiffAt ℝ ∞ (fun x => fderiv ℝ (G p) (t, x) (1, 0)) (φ p p) :=
      ((hfd' p t _ hx).comp (φ p p) (contDiffAt_const.prodMk contDiffAt_id)).clm_apply
        contDiffAt_const
    refine (h1.comp_contMDiffAt contMDiffAt_extChartAt).congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 N) p] with q hq
    have := hder p (φ p q) ((φ p).map_source hq)
    rwa [(φ p).left_inv hq] at this
  refine ⟨hs, fun p v => ?_⟩
  have hx := mem_extChartAt_target (I := 𝓡 N) p
  set x₀ := φ p p
  have hm : ∀ (f : P → ℂ) (D : EuclideanSpace ℝ (Fin N) →L[ℝ] ℂ),
      MDifferentiableAt (𝓡 N) 𝓘(ℝ, ℂ) f p → HasFDerivAt (f ∘ (φ p).symm) D x₀ →
      (id (mfderiv (𝓡 N) 𝓘(ℝ, ℂ) f p v) : ℂ) = D v := by
    intro f D hf hD
    have h := congrArg (fun L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℂ => L v) hD.fderiv
    rw [hf.mfderiv]
    simp [writtenInExtChartAt, φ, x₀, chartAt_self_eq, Function.comp_def] at h ⊢
    exact h
  have hl : ∀ τ, (id (mfderiv (𝓡 N) 𝓘(ℝ, ℂ) (fun q => F (τ, q)) p v) : ℂ) =
      fderiv ℝ (G p) (τ, x₀) (0, v) := fun τ =>
    (hm _ _ ((hF.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp))
      ((hfd p τ x₀ hx).comp x₀ ((hasFDerivAt_const τ x₀).prodMk (hasFDerivAt_id x₀)))).trans rfl
  have h2 := ((hfd' p t x₀ hx).differentiableAt (by simp)).hasFDerivAt
  have hr : (id (mfderiv (𝓡 N) 𝓘(ℝ, ℂ) (fun q => deriv (fun τ => F (τ, q)) t) p v) : ℂ) =
      fderiv ℝ (fderiv ℝ (G p)) (t, x₀) (0, v) (1, 0) := by
    have he : (fun x => deriv (fun τ => F (τ, (φ p).symm x)) t) =ᶠ[𝓝 x₀]
        fun x => fderiv ℝ (G p) (t, x) (1, 0) :=
      Filter.eventuallyEq_of_mem ((isOpen_extChartAt_target p).mem_nhds hx) (hder p)
    exact (hm _ _ ((hs p).mdifferentiableAt (by simp))
      (((ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin N)))).hasFDerivAt.comp
        x₀ (h2.comp x₀ ((hasFDerivAt_const t x₀).prodMk (hasFDerivAt_id x₀)))
        ).congr_of_eventuallyEq he)).trans rfl
  rw [hr]
  simp only [hl]
  rw [((hG p t x₀ hx).isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.2 le_top)).eq
    (0, v) (1, 0)]
  exact ((ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), v)).hasFDerivAt.comp_hasDerivAt t
    (h2.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x₀))))

/-- The derivative along a path of a smooth section is a smooth section over the irreducible
locus, and differentiation commutes with the covariant derivative on the moduli space. -/
private theorem deriv_section {S : (SurfaceGroupExtension g →* SL(2, ℝ)) → IrrSections Q}
    (hS : Q.IsSmoothVerlindeSection k S) {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : IsSmoothMarkingCurve c) (t : ℝ) :
    (fun p => deriv (fun τ => S (c τ) p) t) ∈ Q.smoothSections k ∧
      ∀ p v, HasDerivAt (fun τ => Q.cov k (S (c τ)) p v)
        (Q.cov k (fun p => deriv (fun τ => S (c τ) p) t) p v) t := by
  have hΓ : IsSmoothMarkingFamily fun σ _ => c σ :=
    ⟨fun σ => ⟨fun _ => hc.1 σ, fun _ _ _ => contDiff_const⟩, fun _ => hc,
      fun x i j => (hc.2 x i j).comp contDiff_fst⟩
  have hF : ContMDiff (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
      fun q : ℝ × {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} => S (c q.1) q.2 :=
    (hS.2.2 _ hΓ).comp (((contDiff_id.prodMk (contDiff_const (c := (0 : ℝ)))).contMDiff.comp
      contMDiff_fst).prodMk contMDiff_snd)
  obtain ⟨h1, h2⟩ := paramDeriv hF t
  have hd : ∀ p, HasDerivAt (fun τ => S (c τ) p) (deriv (fun τ => S (c τ) p) t) t := fun p =>
    ((contMDiff_iff_contDiff.1 (hF.comp (contMDiff_id.prodMk (contMDiff_const (c := p)))))
      |>.differentiable (by simp) t).hasDerivAt
  refine ⟨⟨h1, fun a p q e => ?_⟩, fun p v => (h2 p v).add ((hd p).const_mul _)⟩
  exact (((hd q).mul_const _).congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ =>
    ((hS.1 _ (hc.1 τ)).1.2 a p q e).symm)).unique (hd p) |>.trans rfl

/-- Differentiating the equation of the holomorphic sections: along a path on which the complex
structure is differentiable, the derivative of a smooth section `S` of the Verlinde bundle
satisfies `(√-1/2) J'∇¹·⁰ S + ∇⁰·¹ (dS/dt) = 0`. -/
theorem satisfiesDeformationEquation_of_isSmoothVerlindeSection
    {S : (SurfaceGroupExtension g →* SL(2, ℝ)) → IrrSections Q}
    (hS : Q.IsSmoothVerlindeSection k S) {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : IsSmoothMarkingCurve c) (t : ℝ)
    (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d})
    (hJ : ∀ X, HasDerivAt (fun τ => Q.complexStructure (c τ) (hc.1 τ) (Q.projIrr p) X)
      (Q.complexStructureVariation c hc t (Q.projIrr p) X) t) :
    SatisfiesDeformationEquation (Q.dproj p) (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p))
      (Q.complexStructureVariation c hc t (Q.projIrr p)) (Q.cov k (S (c t)) p)
      (Q.cov k (fun q => deriv (fun τ => S (c τ) q) t) p) :=
  Representation.Sanity.satisfiesDeformationEquation_deriv Q c hc t
    (fun τ => hS.1 _ (hc.1 τ)) p ((deriv_section hS hc t).2 p) hJ

/-- The source's criterion: where all points of the moduli space are irreducible, operators that
solve `(√-1/2) J'∇¹·⁰ s + ∇⁰·¹(u(v)s) = 0` make `∇̂ᵗ - u` a connection in the Verlinde bundle. -/
theorem preservesVerlindeBundle_of_isConnectionForm
    (hirr : irreducibleModuli g n d = Set.univ)
    {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      IrrSections Q →ₗ[ℂ] IrrSections Q}
    (hu : Q.IsConnectionForm k u) : Q.PreservesVerlindeBundle k u := by
  refine ⟨hu.toIsOperatorForm, fun S hS c hc t => ?_⟩
  obtain ⟨hs', hd⟩ := deriv_section hS hc t
  have irr : ∀ x : Q.Total, Q.proj x ∈ irreducibleModuli g n d := fun x => by rw [hirr]; trivial
  exact Representation.Sanity.hitchinDerivative_mem_verlindeFibre Q hu c hc t
    (fun τ => hS.1 _ (hc.1 τ)) hs'
    ⟨fun x => deriv (fun τ => S (c τ) ⟨x, irr x⟩) t,
      Continuous.comp' hs'.1.continuous (continuous_id'.subtype_mk irr), fun _ => rfl⟩ hd
    fun m X => FurtherProofs.HitchinFlatness.hasDerivAt_complexStructure hc t m X

/-- Two connections that differ by a scalar one-form: if one preserves the bundle, so does the
other. -/
theorem preservesVerlindeBundle_add_scalar
    {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      IrrSections Q →ₗ[ℂ] IrrSections Q}
    (a : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) → ℂ)
    (hu : Q.PreservesVerlindeBundle k u)
    (ha : Q.IsOperatorForm k fun h v => u h v + a h v • LinearMap.id) :
    Q.PreservesVerlindeBundle k fun h v => u h v + a h v • LinearMap.id :=
  ⟨ha, (preservesFibres_add_iff (Φ := fun h v => a h v • LinearMap.id)
    fun _ _ _ _ hs => Submodule.smul_mem _ _ hs).2 hu.2⟩

/-- No junk value of `deriv` enters the curvature: the covariant derivative in one parameter of
a family is differentiable in the other. -/
theorem differentiable_covDerivAlong_of_preservesVerlindeBundle
    {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      IrrSections Q →ₗ[ℂ] IrrSections Q}
    (hu : Q.PreservesVerlindeBundle k u)
    {S : (SurfaceGroupExtension g →* SL(2, ℝ)) → IrrSections Q}
    (hS : Q.IsSmoothVerlindeSection k S) {Γ : ℝ → ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hΓ : IsSmoothMarkingFamily Γ) (τ : ℝ)
    (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}) :
    Differentiable ℝ fun s => covDerivAlong markingVelocity u (Γ s) (fun t => S (Γ s t)) τ p :=
  QuantisationTheory.differentiable_covDerivAlong hu.1 hS hΓ τ p

/-- The curvature of a connection is linear over the functions on Teichmüller space. -/
theorem curvatureOnFamily_smul_of_hasScalarCurvature
    {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      IrrSections Q →ₗ[ℂ] IrrSections Q}
    (hu : Q.HasScalarCurvature k u)
    {S : (SurfaceGroupExtension g →* SL(2, ℝ)) → IrrSections Q}
    (hS : Q.IsSmoothVerlindeSection k S) {Γ : ℝ → ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hΓ : IsSmoothMarkingFamily Γ) {f : (SurfaceGroupExtension g →* SL(2, ℝ)) → ℂ}
    (hf : ContDiff ℝ ∞ fun z : ℝ × ℝ => f (Γ z.1 z.2)) (σ τ : ℝ)
    (p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}) :
    curvatureOnFamily markingVelocity u Γ (fun h => f h • S h) σ τ p =
      f (Γ σ τ) * curvatureOnFamily markingVelocity u Γ S σ τ p :=
  QuantisationTheory.curvatureOnFamily_smul_section hu.1.1 hS hΓ hf σ τ p

/-- Non-example: operators linear in the sections but equal to the identity at every tangent
vector are not linear in the tangent vector, so they are no connection in a bundle with a section
that is not zero. -/
theorem not_preservesVerlindeBundle_id
    {S : (SurfaceGroupExtension g →* SL(2, ℝ)) → IrrSections Q}
    (hS : Q.IsSmoothVerlindeSection k S) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) (h0 : S h ≠ 0) :
    ¬ Q.PreservesVerlindeBundle k fun _ _ => LinearMap.id := by
  intro H
  obtain ⟨p, hp⟩ := Function.ne_iff.1 h0
  have hc : IsSmoothMarkingCurve fun _ : ℝ => h := ⟨fun _ => hh, fun _ _ _ => contDiff_const⟩
  have hv : markingVelocity (fun _ : ℝ => h) 0 = 0 := by
    funext x
    ext i j
    simp [markingVelocity]
  have e := H.1.linear_velocity _ _ _ hc hc hc 0 rfl rfl 1 1 (by simp [hv]) (S h) (hS.1 h hh).1 p
  simp at e
  exact hp e

/-- Non-example: where the bundle has a section that is not zero, some operators do not preserve
it. -/
theorem exists_not_preservesVerlindeBundle
    {S : (SurfaceGroupExtension g →* SL(2, ℝ)) → IrrSections Q}
    (hS : Q.IsSmoothVerlindeSection k S) {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : IsSmoothMarkingCurve c) {t : ℝ} (h0 : S (c t) ≠ 0) :
    ∃ u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      IrrSections Q →ₗ[ℂ] IrrSections Q, ¬ Q.PreservesVerlindeBundle k u := by
  obtain ⟨p, hp⟩ := Function.ne_iff.1 h0
  by_contra hall
  simp only [not_exists, not_not] at hall
  have h1 := (hall fun _ _ => 0).2 S hS c hc t
  have h2 := (hall fun _ _ => ((S (c t) p)⁻¹ •
    (LinearMap.proj p : IrrSections Q →ₗ[ℂ] ℂ)).smulRight 1).2 S hS c hc t
  have h3 : (1 : IrrSections Q) ∈ Q.verlindeFibre k (c t) (hc.1 t) := by
    convert sub_mem h1 h2 using 1
    funext q
    simp [derivSubOperator, inv_mul_cancel₀ hp]
  have h4 := h3.1.2 (Circle.exp (Real.pi / (k : ℕ))) p
    ⟨Circle.exp (Real.pi / (k : ℕ)) • p.1, by
      rw [← (Q.proj_eq_iff p.1 _).2 ⟨_, rfl⟩]
      exact p.2⟩ rfl
  rw [Circle.coe_exp, ← Complex.exp_nat_mul,
    show ((k : ℕ) : ℂ) * ((Real.pi / (k : ℕ) : ℝ) * Complex.I) = Real.pi * Complex.I by
      have : ((k : ℕ) : ℂ) ≠ 0 := by simp
      push_cast
      field_simp, Complex.exp_pi_mul_I] at h4
  norm_num at h4

/-- Non-example: operators that do not preserve the bundle have no scalar curvature in it, so
wherever the bundle has a non-zero section some operators have none. -/
theorem exists_not_hasScalarCurvature
    {S : (SurfaceGroupExtension g →* SL(2, ℝ)) → IrrSections Q}
    (hS : Q.IsSmoothVerlindeSection k S) {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : IsSmoothMarkingCurve c) {t : ℝ} (h0 : S (c t) ≠ 0) :
    ∃ u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      IrrSections Q →ₗ[ℂ] IrrSections Q, ¬ Q.HasScalarCurvature k u :=
  (exists_not_preservesVerlindeBundle hS hc h0).imp fun _ hu h => hu h.1

/-- The square of the trace of a generator does not change with the marking of a point. -/
private theorem trace_sq_eq {h h' : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hsame : SameMarkedStructure h h') (x : Fin g × Fin 2) :
    (Matrix.trace (markedGenerator h' x).1) ^ 2 = (Matrix.trace (markedGenerator h x).1) ^ 2 := by
  obtain ⟨-, -, a, ha⟩ := hsame
  obtain ⟨A, rfl⟩ := QuotientGroup.mk'_surjective _ a
  have := ha (PresentedGroup.of (some x))
  simp only [projectiveHom, MonoidHom.comp_apply] at this
  have he : (h' (PresentedGroup.of (some x)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) =
      ((A * h (PresentedGroup.of (some x)) * A⁻¹ : SL(2, ℝ)) :
        Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) := this
  obtain ⟨r, hr, hZ⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 (QuotientGroup.eq.1 he)
  have hm : A * h (PresentedGroup.of (some x)) * A⁻¹ = markedGenerator h' x *
      ((h' (PresentedGroup.of (some x)))⁻¹ * (A * h (PresentedGroup.of (some x)) * A⁻¹)) := by
    rw [markedGenerator, mul_inv_cancel_left]
  have htr := congrArg (fun B : SL(2, ℝ) => Matrix.trace B.1) hm
  simp only [Matrix.SpecialLinearGroup.coe_mul] at htr hZ
  rw [Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, one_mul] at htr
  rw [← hZ, show Matrix.scalar (Fin 2) r = r • (1 : Matrix (Fin 2) (Fin 2) ℝ) from
    (Matrix.smul_one_eq_diagonal r).symm, Matrix.mul_smul, mul_one, Matrix.trace_smul,
    smul_eq_mul] at htr
  rw [show markedGenerator h x = h (PresentedGroup.of (some x)) from rfl, htr, mul_pow,
    show r ^ 2 = 1 by simpa using hr, one_mul]

/-- Squares of traces, functions on Teichmüller space that are not constant, multiply sections to
sections. -/
theorem isSmoothVerlindeSection_traceSq_smul
    {S : (SurfaceGroupExtension g →* SL(2, ℝ)) → IrrSections Q}
    (hS : Q.IsSmoothVerlindeSection k S) (x : Fin g × Fin 2) :
    Q.IsSmoothVerlindeSection k
      fun h => (((Matrix.trace (markedGenerator h x).1) ^ 2 : ℝ) : ℂ) • S h := by
  refine ⟨fun h hh => Submodule.smul_mem _ _ (hS.1 h hh), fun h h' e => ?_, fun Γ hΓ => ?_⟩
  · show _ • S h' = _ • S h
    rw [trace_sq_eq e, hS.2.1 h h' e]
  · have hc : ContDiff ℝ ∞ fun z : ℝ × ℝ =>
        (((Matrix.trace (markedGenerator (Γ z.1 z.2) x).1) ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.trace_fin_two]
      exact Complex.ofRealCLM.contDiff.comp (((hΓ.2.2 x 0 0).add (hΓ.2.2 x 1 1)).pow 2)
    exact ((ContinuousLinearMap.mul ℝ ℂ).contMDiff.comp
      (hc.contMDiff.comp contMDiff_fst)).clm_apply (hS.2.2 Γ hΓ)

/-- Non-example: an operator form need not preserve the bundle. If the product of a holomorphic
section with a smooth function `φ` of the moduli space is not holomorphic, then either the trivial
connection does not preserve the bundle, or the connection whose operators multiply by `φ` times
the derivative of the squared trace of a generator does not. -/
theorem exists_isOperatorForm_not_preservesVerlindeBundle {φ : IrrSections Q}
    (hφ : ContMDiff (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞ φ)
    (hφ' : ∀ p q, Q.proj p.1 = Q.proj q.1 → φ q = φ p)
    {S : (SurfaceGroupExtension g →* SL(2, ℝ)) → IrrSections Q}
    (hS : Q.IsSmoothVerlindeSection k S) {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : IsSmoothMarkingCurve c) {t : ℝ} (hφS : φ * S (c t) ∉ Q.verlindeFibre k (c t) (hc.1 t))
    {x : Fin g × Fin 2}
    (hx : deriv (fun τ => Matrix.trace (markedGenerator (c τ) x).1 ^ 2) t ≠ 0) :
    ∃ u : _ → _ → IrrSections Q →ₗ[ℂ] IrrSections Q,
      Q.IsOperatorForm k u ∧ ¬ Q.PreservesVerlindeBundle k u := by
  let D (h : SurfaceGroupExtension g →* SL(2, ℝ)) (v : Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) :
      ℝ := 2 * Matrix.trace (markedGenerator h x).1 * Matrix.trace (v x)
  have hD : ∀ c, IsSmoothMarkingCurve c → ∀ t,
      HasDerivAt (fun τ => Matrix.trace (markedGenerator (c τ) x).1 ^ 2)
        (D (c t) (markingVelocity c t)) t := by
    intro c hc t
    have he : ∀ i, HasDerivAt (fun τ => (markedGenerator (c τ) x).1 i i)
        (markingVelocity c t x i i) t := fun i =>
      (((hc.2 x i i).differentiable (by simp)) t).hasDerivAt
    simpa [D, Matrix.trace_fin_two] using ((he 0).fun_add (he 1)).fun_pow 2
  have h0 : Q.IsOperatorForm k fun _ _ => 0 :=
    ⟨fun _ _ _ _ _ => zero_mem _, fun _ _ _ _ _ _ _ _ => rfl,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by simp, fun _ _ _ _ _ _ => contMDiff_const,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
  have h1 : Q.IsOperatorForm k fun h v => LinearMap.mulLeft ℂ fun p => φ p * D h v := by
    refine ⟨fun c hc t s hs => ⟨((ContinuousLinearMap.mul ℝ ℂ).contMDiff.comp
      (((ContinuousLinearMap.mul ℝ ℂ).contMDiff.comp hφ).clm_apply contMDiff_const)).clm_apply hs.1,
        fun a p q e => ?_⟩,
      fun c c' hc hc' e t s _ => ?_, fun c c₁ c₂ _ _ _ t e₁ e₂ a b hv s _ p => ?_,
      fun Γ hΓ hs s _ hs' => ?_, fun c hc t s _ f f' f'' _ _ _ p hf _ _ => by simp [hf]⟩
    · have := hs.2 a p q e
      simp only [LinearMap.mulLeft_apply, Pi.mul_apply, hφ' p q ((Q.proj_eq_iff _ _).2 ⟨a, e⟩),
        mul_assoc, this]
    · have : D (c' t) (markingVelocity c' t) = D (c t) (markingVelocity c t) := by
        rw [← (hD c hc t).deriv, ← (hD c' hc' t).deriv]
        simp only [fun τ => trace_sq_eq (e τ) x]
      simp only [this]
    · simp only [D, hv, e₁, e₂, LinearMap.mulLeft_apply, Pi.mul_apply, Pi.add_apply, Pi.smul_apply,
        Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
      push_cast
      ring
    · have hp : ∀ i : Fin 2, ContDiff ℝ ∞ fun τ : ℝ => (markedGenerator (Γ τ 0) x).1 i i :=
        fun i => (hs x i i).comp (contDiff_id.prodMk contDiff_const)
      have hq : ∀ i : Fin 2, ContDiff ℝ ∞ fun τ : ℝ =>
          deriv (fun r => (markedGenerator (Γ τ r) x).1 i i) 0 := fun i =>
        (partials (hs x i i)).2.1.comp (contDiff_id.prodMk contDiff_const)
      have hd : ContDiff ℝ ∞ fun τ : ℝ => (D (Γ τ 0) (markingVelocity (Γ τ) 0) : ℂ) := by
        simp only [D, Matrix.trace_fin_two, markingVelocity, Matrix.of_apply]
        exact Complex.ofRealCLM.contDiff.comp
          ((contDiff_const.mul ((hp 0).add (hp 1))).mul ((hq 0).add (hq 1)))
      exact ((ContinuousLinearMap.mul ℝ ℂ).contMDiff.comp
        (((ContinuousLinearMap.mul ℝ ℂ).contMDiff.comp (hφ.comp contMDiff_snd)).clm_apply
          (hd.contMDiff.comp contMDiff_fst))).clm_apply hs'
  by_contra H
  push Not at H
  have h2 := (H _ h0).2 S hS c hc t
  have h3 := (H _ h1).2 S hS c hc t
  refine hφS ?_
  have h4 := Submodule.smul_mem _ ((D (c t) (markingVelocity c t) : ℂ)⁻¹) (sub_mem h2 h3)
  have h5 : (D (c t) (markingVelocity c t) : ℂ) ≠ 0 := by
    rw [(hD c hc t).deriv] at hx
    exact_mod_cast hx
  convert h4 using 1
  funext p
  simp [derivSubOperator]
  field_simp

/-- Non-example: the value of a section at a point, times a fixed section, times a one-form, is no
differential operator, since it is not local. -/
theorem exists_not_isOperatorForm_value (k : ℕ+) :
    ∃ (Q : QuantumModuli 2 2 0) (q : {p : Q.Total // Q.proj p ∈ irreducibleModuli 2 2 0}),
      ∃ s₀ ∈ Q.smoothSections k, ¬ Q.IsOperatorForm k fun h v =>
        (FurtherNotions.HexagonFamily.traceForm h v : ℂ) • (LinearMap.proj q).smulRight s₀ := by
  obtain ⟨Q⟩ := FurtherTheory.Faithful.nonempty_quantumModuli le_rfl two_pos (0 : ZMod 2)
  obtain ⟨q⟩ := FurtherTheory.Faithful.nonempty_irrTotal Q
  let := Q.charted
  have := Q.isManifold
  have : T2Space (SpecialUnitaryModuli 2 2 0) := FurtherTheory.Faithful.t2Space_moduli
  have hc : IsSmoothMarkingCurve fun τ : ℝ => FurtherNotions.HexagonFamily.family (0, 1 + τ) :=
    ⟨fun τ => FurtherNotions.HexagonFamily.isTeichmullerPoint_family _, fun x i j =>
      (FurtherNotions.HexagonFamily.contDiff_family x i j).comp
        (contDiff_const.prodMk (contDiff_const.add contDiff_id))⟩
  obtain ⟨m, hm⟩ : ∃ m, m ≠ Q.projIrr q := by
    have : Nontrivial (EuclideanSpace ℝ (Fin (moduliDim 2 2))) :=
      inferInstanceAs (Nontrivial (EuclideanSpace ℝ (Fin 6)))
    let e := chartAt (EuclideanSpace ℝ (Fin (moduliDim 2 2))) (Q.projIrr q)
    obtain ⟨v, hv, hv'⟩ := Filter.nonempty_of_mem (f := 𝓝[≠] e (Q.projIrr q))
      (Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
        (e.open_target.mem_nhds (e.map_source (mem_chart_source _ _)))))
    exact ⟨e.symm v, fun h => hv (h ▸ (e.right_inv hv').symm)⟩
  obtain ⟨p, rfl⟩ := FurtherTheory.Faithful.surjective_projIrr Q m
  obtain ⟨s₀, hs₀, h0⟩ := FurtherTheory.Faithful.exists_frame Q _ (hc.1 0) k (Q.projIrr p)
  obtain ⟨s, hs, h1⟩ := FurtherTheory.Faithful.exists_frame Q _ (hc.1 0) k (Q.projIrr q)
  obtain ⟨ρ, -, hρ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 (moduliDim 2 2))
    (Q.projIrr q)).mem_iff.1 (isOpen_compl_singleton.mem_nhds hm.symm)
  refine ⟨Q, q, s₀, hs₀, fun H => ?_⟩
  have h2 := H.isLocal _ hc 0 _ (FurtherTheory.Faithful.complex_mul_mem_smoothSections Q
    (Complex.ofRealCLM.contMDiff.comp ρ.contMDiff) hs) p ?_
  · have h3 := FurtherNotions.HexagonFamily.hasDerivAt_trace_sq hc 0
    simp only [(FurtherNotions.HexagonFamily.trace_family _).1] at h3
    have h4 : HasDerivAt (fun τ : ℝ => 4 * (25 / 9 + (1 + τ) ^ 2)) 8 0 :=
      (((((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).const_add (25 / 9)).const_mul 4).congr_deriv
        (by norm_num)
    simp only [FurtherNotions.HexagonFamily.traceForm, h3.unique h4,
      (FurtherNotions.HexagonFamily.trace_family _).2, LinearMap.smul_apply, LinearMap.smulRight_apply,
      LinearMap.proj_apply, Pi.smul_apply, Function.comp_apply, ρ.eq_one, smul_eq_mul] at h2
    norm_num at h2
    exact h2.elim ((Filter.eventually_comap.1 h1).self_of_nhds q rfl).1
      ((Filter.eventually_comap.1 h0).self_of_nhds p rfl).1
  · have h3 : Q.projIrr p ∉ tsupport ρ := fun h => hρ h rfl
    filter_upwards [Q.contMDiff_proj.continuous.continuousAt.eventually
      ((isClosed_tsupport ρ).isOpen_compl.mem_nhds h3)] with x hx
    have h4 : ρ (Q.projIrr x) = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [h4]

/-- Non-example: a factor that differs at two markings of one point makes no section. -/
theorem not_isSmoothVerlindeSection_marking
    {S : (SurfaceGroupExtension g →* SL(2, ℝ)) → IrrSections Q}
    (hS : Q.IsSmoothVerlindeSection k S) {h h' : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hsame : SameMarkedStructure h h') (h0 : S h ≠ 0) {x : Fin g × Fin 2} {i j : Fin 2}
    (hne : (markedGenerator h' x).1 i j ≠ (markedGenerator h x).1 i j) :
    ¬ Q.IsSmoothVerlindeSection k
      fun h => (((markedGenerator h x).1 i j : ℝ) : ℂ) • S h := fun H => by
  have e := H.2.1 h h' hsame
  simp only [hS.2.1 h h' hsame] at e
  exact hne (Complex.ofReal_injective (smul_left_injective ℂ h0 e))

/-- Non-example: a section cut off where a squared trace is less than a bound is not smooth. -/
theorem not_isSmoothVerlindeSection_step
    {S : (SurfaceGroupExtension g →* SL(2, ℝ)) → IrrSections Q}
    {Γ : ℝ → ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hΓ : IsSmoothMarkingFamily Γ) {x : Fin g × Fin 2} {r : ℝ}
    (hbelow : ∀ σ < 0, (Matrix.trace (markedGenerator (Γ σ 0) x).1) ^ 2 < r)
    (hat : r ≤ (Matrix.trace (markedGenerator (Γ 0 0) x).1) ^ 2) (h0 : S (Γ 0 0) ≠ 0) :
    ¬ Q.IsSmoothVerlindeSection k
      fun h => if (Matrix.trace (markedGenerator h x).1) ^ 2 < r then 0 else S h := fun H => by
  obtain ⟨p, hp⟩ := Function.ne_iff.1 h0
  have hcont : Continuous fun σ : ℝ =>
      (if (Matrix.trace (markedGenerator (Γ σ 0) x).1) ^ 2 < r then 0 else S (Γ σ 0) :
        IrrSections Q) p :=
    (H.2.2 Γ hΓ).continuous.comp ((continuous_id.prodMk continuous_const).prodMk
      (continuous_const (y := p)) : Continuous fun σ : ℝ => ((σ, (0 : ℝ)), p))
  have h1 := tendsto_nhds_unique ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds)
    ((tendsto_const_nhds (x := (0 : ℂ))).congr' (eventually_nhdsWithin_of_forall
      fun σ (hσ : σ ∈ Set.Iio (0 : ℝ)) => by simp [hbelow σ hσ]))
  rw [if_neg (not_lt.2 hat)] at h1
  exact hp h1

/-- Non-example: a fixed function in lines that move with the parameter is no section, though it
lies in the span of all the lines. -/
theorem not_isSmoothFamilyOfSections_fixed_in_moving_line :
    ¬ IsSmoothFamilyOfSections 𝓘(ℝ)
      (fun (a : ℝ) (_ : True) => Submodule.span ℂ {fun x : ℝ => ((x + a : ℝ) : ℂ)})
      Eq (fun Γ => Γ = fun σ τ => σ + τ) (fun _ x => (x : ℂ)) := fun h => by
  obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.1 (h.1 1 trivial)
  have h0 := congrFun hz 0
  have h1 := congrFun hz 1
  simp at h0 h1
  simp [h0] at h1

/-- Non-example: a family that is smooth in the parameter and smooth in the point, but not in the
two together, is no smooth family of sections. -/
theorem not_isSmoothFamilyOfSections_separately :
    ¬ IsSmoothFamilyOfSections 𝓘(ℝ) (fun (_ : ℝ) (_ : True) => (⊤ : Submodule ℂ (ℝ → ℂ)))
      Eq (fun Γ => Γ = fun σ _ => σ)
      (fun a x => ((a * x / (a ^ 2 + x ^ 2) : ℝ) : ℂ)) := fun h => by
  have hc := (h.2.2 _ rfl).continuous.comp
    (show Continuous fun t : ℝ => ((t, (0 : ℝ)), t) by fun_prop)
  have hlim := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  have hhalf : ∀ t : ℝ, t ≠ 0 → ((t * t / (t ^ 2 + t ^ 2) : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) :=
    fun t ht => by
      congr 1
      field_simp
      norm_num
  have h2 := tendsto_nhds_unique hlim ((tendsto_const_nhds (x := ((1 / 2 : ℝ) : ℂ))).congr'
    (eventually_nhdsWithin_of_forall fun t (ht : t ∈ ({(0 : ℝ)}ᶜ : Set ℝ)) => (hhalf t ht).symm))
  norm_num at h2

/-- Non-example: the trivial connection does not preserve lines that move, as the derivative of a
section leaves them. -/
theorem not_preservesFibres_moving_line :
    ¬ PreservesFibres (A := ℝ) (valid := fun _ => True) (path := fun c => c = id)
      (fun _ _ _ => trivial) (fun a _ => Submodule.span ℂ {fun x : ℝ => ((x + a : ℝ) : ℂ)})
      (fun c t => deriv c t) (fun _ _ => 0)
      (fun S => S = fun a x => ((x + a : ℝ) : ℂ)) :=
  QuantisationTheory.FlatnessClauses.not_preservesFibres_movingLine

/-- Non-example: a family of sections that is differentiable finitely often only is not smooth. -/
theorem not_isSmoothFamilyOfSections_finite_order : ∀ m : ℕ,
    ¬ IsSmoothFamilyOfSections 𝓘(ℝ) (fun (_ : ℝ) (_ : True) => (⊤ : Submodule ℂ (ℝ → ℂ)))
      Eq (fun Γ => Γ = fun σ _ => σ) (fun a _ => ((a ^ m * |a| : ℝ) : ℂ)) :=
  QuantisationTheory.FlatnessClauses.not_isSmoothFamilyOfSections_pow_mul_abs

/-- Non-example: on a plane the one-form `x ^ (m + 1) |x| dy` has a scalar curvature with `m`
continuous derivatives, which is not smooth. -/
theorem not_hasScalarCurvatureOn_finite_order : ∀ m : ℕ,
    ¬ HasScalarCurvatureOn (fun Γ : ℝ → ℝ → ℝ × ℝ => Γ = fun σ τ => (σ, τ))
      (fun (c : ℝ → ℝ × ℝ) t => deriv c t)
      (fun a v => ((a.1 ^ (m + 1) * |a.1| * v.2 : ℝ) : ℂ) •
        (LinearMap.id : (Unit → ℂ) →ₗ[ℂ] (Unit → ℂ)))
      (fun S : ℝ × ℝ → Unit → ℂ => S = fun _ _ => 1) :=
  QuantisationTheory.FlatnessClauses.not_hasScalarCurvatureOn_pow_mul_abs

/-- A scalar curvature is linear in the velocity in the first parameter: on three families through
one point, with one velocity in the second parameter, the curvatures are related as the velocities
in the first. -/
theorem curvatureOnFamily_linear_velocity :
    ∀ (A X V : Type) [AddCommGroup V] [Module ℝ V] (family : (ℝ → ℝ → A) → Prop)
      (velocity : (ℝ → A) → ℝ → V) (u : A → V → (X → ℂ) →ₗ[ℂ] (X → ℂ))
      (sec : (A → X → ℂ) → Prop), HasScalarCurvatureOn family velocity u sec →
      ∀ Γ : Fin 3 → ℝ → ℝ → A, (∀ i, family (Γ i)) → ∀ S, sec S → ∀ σ τ r : ℝ,
        (∀ i, Γ i σ τ = Γ 0 σ τ ∧ velocity (Γ i σ) τ = velocity (Γ 0 σ) τ) →
        velocity (fun σ' => Γ 2 σ' τ) σ =
          r • velocity (fun σ' => Γ 0 σ' τ) σ + velocity (fun σ' => Γ 1 σ' τ) σ →
        curvatureOnFamily velocity u (Γ 2) S σ τ =
          r • curvatureOnFamily velocity u (Γ 0) S σ τ + curvatureOnFamily velocity u (Γ 1) S σ τ :=
  fun _ _ _ _ _ _ _ _ _ h _ hΓ _ hS σ τ _ hi hr =>
    QuantisationTheory.FlatnessClauses.curvatureOnFamily_linear_velocity h hΓ hS (σ := fun _ => σ)
      (τ := fun _ => τ) (fun i => (hi i).1) (fun _ => rfl) (fun i => (hi i).2) hr

/-- Value: the connection `∇̂ᵗ - x dy` on the plane has curvature `-dx ∧ dy`, the derivative of
the operators along the family, though the operators commute. -/
theorem curvatureOnFamily_xdy_eq_neg_one :
    curvatureOnFamily (fun (c : ℝ → ℝ × ℝ) t => deriv c t)
      (fun a v => ((a.1 * v.2 : ℝ) : ℂ) • (LinearMap.id : (Unit → ℂ) →ₗ[ℂ] (Unit → ℂ)))
      (fun σ τ => (σ, τ)) (fun _ _ => 1) 0 0 () = -1 := by
  have hσ : ∀ s t : ℝ, deriv (fun σ' : ℝ => (σ', t)) s = (1, 0) := fun s t =>
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s t)).deriv
  have hτ : ∀ s t : ℝ, deriv (fun τ' : ℝ => (s, τ')) t = (0, 1) := fun s t =>
    ((hasDerivAt_const t s).prodMk (hasDerivAt_id t)).deriv
  have hc : deriv (fun σ' : ℝ => (σ' : ℂ)) 0 = 1 :=
    ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).congr_deriv (by simp)).deriv
  simp [curvatureOnFamily, covDerivAlong, hσ, hτ, hc]

section RankOne

open QuantumRep.SUn.RankOne QuantisationTheory
open QuantumRep.SUn.Teichmuller.Sanity

/-- The squared trace of a marked generator. -/
def traceSq (x : Fin 2 × Fin 2) (h : SurfaceGroupExtension 2 →* SL(2, ℝ)) : ℝ :=
  (Matrix.trace (markedGenerator h x).1) ^ 2

/-- Its differential. -/
def dTraceSq (x : Fin 2 × Fin 2) (h : SurfaceGroupExtension 2 →* SL(2, ℝ)) :
    (Fin 2 × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →ₗ[ℝ] ℝ :=
  (2 * Matrix.trace (markedGenerator h x).1) •
    (Matrix.traceLinearMap (Fin 2) ℝ ℝ ∘ₗ LinearMap.proj x)

/-- The derivative of the squared trace along a path is its differential at the velocity. -/
theorem hasDerivAt_traceSq {c : ℝ → SurfaceGroupExtension 2 →* SL(2, ℝ)}
    (hc : IsSmoothMarkingCurve c) (x : Fin 2 × Fin 2) (t : ℝ) :
    HasDerivAt (fun τ => traceSq x (c τ)) (dTraceSq x (c t) (markingVelocity c t)) t := by
  have he : ∀ i, HasDerivAt (fun τ => (markedGenerator (c τ) x).1 i i)
      (markingVelocity c t x i i) t := fun i =>
    (((hc.2 x i i).differentiable (by simp)) t).hasDerivAt
  simpa [traceSq, dTraceSq, Matrix.trace_fin_two] using ((he 0).fun_add (he 1)).fun_pow 2

/-- The squared trace of a smooth family is smooth, and the derivatives along its two parameters
are the partial ones. -/
theorem contDiff_traceSq {Γ : ℝ → ℝ → SurfaceGroupExtension 2 →* SL(2, ℝ)}
    (hΓ : IsSmoothMarkingFamily Γ) (x : Fin 2 × Fin 2) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ => traceSq x (Γ z.1 z.2) := by
  simp only [traceSq, Matrix.trace_fin_two]
  exact ((hΓ.2.2 x 0 0).add (hΓ.2.2 x 1 1)).pow 2

/-- The one-form `T_x dT_y` on Teichmüller space made of the squared traces `T`. -/
def traceForm (x y : Fin 2 × Fin 2) (h : SurfaceGroupExtension 2 →* SL(2, ℝ))
    (v : Fin 2 × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) : ℂ :=
  ((traceSq x h * dTraceSq y h v : ℝ) : ℂ)

/-- Example: the unit section to the power `k` is a smooth section of the Verlinde bundle of
`SU(1)` of level `k`. -/
theorem isSmoothVerlindeSection_conjPow (k : ℕ+) :
    quantumModuli.IsSmoothVerlindeSection k fun _ => conjPow k :=
  ⟨fun h hh => conjPow_mem_verlindeFibre k h hh, fun _ _ _ => rfl,
    fun _ _ => (contMDiff_conjPow k).comp contMDiff_snd⟩

/-- Example: its multiple by a squared trace is a smooth section. -/
theorem isSmoothVerlindeSection_traceSq_conjPow (k : ℕ+) (x : Fin 2 × Fin 2) :
    quantumModuli.IsSmoothVerlindeSection k fun h => ((traceSq x h : ℝ) : ℂ) • conjPow k :=
  isSmoothVerlindeSection_traceSq_smul (isSmoothVerlindeSection_conjPow k) x

/-- Non-example: the power `m` of the unit section is no section of a higher level. -/
theorem not_isSmoothVerlindeSection_conjPow {k : ℕ+} {m : ℕ} (hm : m < k) :
    ¬ quantumModuli.IsSmoothVerlindeSection k fun _ => conjPow m :=
  fun H => conjPow_notMem_verlindeFibre isTeichmullerPoint_hexagonMarking hm (H.1 _ _)

/-- Non-example: the multiple by the trace itself changes sign with the lift of the monodromy to
`SL(2, ℝ)`, so it is no section. -/
theorem not_isSmoothVerlindeSection_trace_conjPow (k : ℕ+) :
    ¬ quantumModuli.IsSmoothVerlindeSection k
      fun h => ((Matrix.trace (markedGenerator h (0, 0)).1 : ℝ) : ℂ) • conjPow k := fun H => by
  obtain ⟨s, -, hs⟩ := exists_extensionHom_of_commute (g := 2) (fun _ => (-1 : ℤˣ))
    fun _ _ => Commute.refl _
  have hc : ∀ (u : ℤˣ) (a : SL(2, ℝ)),
      (if u = 1 then (1 : SL(2, ℝ)) else -1) * a = a * (if u = 1 then 1 else -1) := fun u a => by
    split_ifs <;> simp
  let h' : SurfaceGroupExtension 2 →* SL(2, ℝ) :=
    MonoidHom.mk' (fun x => (if s x = 1 then 1 else -1) * hexagonMarking x) fun x y => by
      rcases Int.units_eq_one_or (s x) with e | e <;>
        rcases Int.units_eq_one_or (s y) with e' | e' <;> simp [e, e']
  have hsame : SameMarkedStructure hexagonMarking h' :=
    sameMarkedStructure_of_sign isTeichmullerPoint_hexagonMarking fun x => by
      rcases Int.units_eq_one_or (s x) with e | e <;> simp [h', e]
  have e := smul_left_injective ℂ (conjPow_ne_zero k) (H.2.1 _ _ hsame)
  simp [markedGenerator, h', hs, hexagonMarking, Hexagon.extensionRep_of, Hexagon.genMatrix,
    Matrix.trace_fin_two] at e
  erw [Matrix.SpecialLinearGroup.coe_neg] at e
  norm_num at e

/-- Non-example: some family of marked Fuchsian representations of genus two has smooth slices of
both kinds and is no smooth family, so joint smoothness is asked. -/
theorem exists_smooth_slices_not_isSmoothMarkingFamily :
    ∃ Γ : ℝ → ℝ → SurfaceGroupExtension 2 →* SL(2, ℝ),
      (∀ σ, IsSmoothMarkingCurve (Γ σ)) ∧ (∀ τ, IsSmoothMarkingCurve fun σ => Γ σ τ) ∧
        ¬ IsSmoothMarkingFamily Γ := by
  refine exists_smooth_slices_not_family
    (fun a => (sameMarkedStructure_conj isTeichmullerPoint_hexagonMarking a).2.1) (x := (0, 0)) ?_
  rw [markedGenerator_hexagonMarking]
  norm_num [Hexagon.genMatrix]

/-- Where the bundle is one line at all points, every connection in the trivial bundle preserves
it. -/
theorem preservesVerlindeBundle_iff_of_rankOne (k : ℕ+)
    (u : (SurfaceGroupExtension 2 →* SL(2, ℝ)) → (Fin 2 × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      IrrSections quantumModuli →ₗ[ℂ] IrrSections quantumModuli) :
    quantumModuli.PreservesVerlindeBundle k u ↔ quantumModuli.IsOperatorForm k u := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun S hS c hc t => ?_⟩⟩
  have hs := fun τ => (hS.1 _ (hc.1 τ)).1
  refine sub_mem (deriv_mem_verlindeFibre hs t _ (hc.1 t)) ?_
  rw [eq_smul_conjPow (h.mem_smoothSections c hc t _ (hs t))]
  exact Submodule.smul_mem _ _ (conjPow_mem_verlindeFibre k _ _)

/-- Example: the trivial connection of `SU(1)` is a connection in the Verlinde bundle with
curvature zero. -/
theorem hasScalarCurvature_rankOne_zero (k : ℕ+) :
    quantumModuli.HasScalarCurvature k fun _ _ => 0 :=
  ⟨(preservesVerlindeBundle_iff_of_rankOne k _).2
    (isProjectiveHitchinConnection_zero quantumModuli k).toIsOperatorForm,
    hasScalarCurvatureOn_zero⟩

/-- Example: adding the scalar one-form `T_x dT_y` to it gives a connection with scalar curvature:
some two-form gives it, the proof using `dT_y ∧ dT_x`, which is not shown to be non-zero. -/
theorem hasScalarCurvature_rankOne_traceForm (k : ℕ+) (x y : Fin 2 × Fin 2) :
    quantumModuli.HasScalarCurvature k fun h v => 0 + traceForm x y h v • LinearMap.id := by
  have h0 := (hasScalarCurvature_rankOne_zero k)
  refine ⟨preservesVerlindeBundle_add_scalar _ h0.1
    (Representation.Sanity.isConnectionForm_add_scalar quantumModuli
      (isProjectiveHitchinConnection_zero quantumModuli k).toIsConnectionForm
      ⟨?_, ?_, ?_⟩).toIsOperatorForm, ?_⟩
  · intro c c' hc hc' he t
    have e : ∀ z τ, traceSq z (c' τ) = traceSq z (c τ) := fun z τ => trace_sq_eq (he τ) z
    simp only [traceForm, ← (hasDerivAt_traceSq hc' y t).deriv, e,
      (hasDerivAt_traceSq hc y t).deriv]
  · intro c c₁ c₂ _ _ _ t e₁ e₂ a b hv
    simp only [traceForm, hv, e₁, e₂, map_add, map_smul, smul_eq_mul]
    push_cast
    ring
  · intro Γ hΓ hs
    simp only [traceForm, traceSq, dTraceSq, LinearMap.smul_apply, LinearMap.comp_apply,
      Matrix.traceLinearMap_apply, LinearMap.proj_apply, Matrix.trace_fin_two, smul_eq_mul,
      markingVelocity, Matrix.of_apply]
    have hp : ∀ (z : Fin 2 × Fin 2) (i : Fin 2),
        ContDiff ℝ ∞ fun τ : ℝ => (markedGenerator (Γ τ 0) z).1 i i := fun z i =>
      (hs z i i).comp (contDiff_id.prodMk contDiff_const)
    have hq : ∀ i : Fin 2, ContDiff ℝ ∞ fun τ : ℝ =>
        deriv (fun r => (markedGenerator (Γ τ r) y).1 i i) 0 := fun i =>
      (partials (hs y i i)).2.1.comp (contDiff_id.prodMk contDiff_const)
    exact Complex.ofRealCLM.contDiff.comp ((((hp x 0).add (hp x 1)).pow 2).mul
      ((contDiff_const.mul ((hp y 0).add (hp y 1))).mul ((hq 0).add (hq 1))))
  refine hasScalarCurvatureOn_add_scalar h0.1.1 h0.2 ?_
    (fun h => LinearMap.mk₂ ℝ (fun v w => ((dTraceSq y h v * dTraceSq x h w -
      dTraceSq x h v * dTraceSq y h w : ℝ) : ℂ)) ?_ ?_ ?_ ?_) ?_ ?_ ?_
  · intro Γ hΓ τ
    have h1 := (contDiff_traceSq hΓ x).comp (contDiff_id.prodMk (contDiff_const (c := τ)))
    have h2 := (partials (contDiff_traceSq hΓ y)).2.1.comp
      (contDiff_id.prodMk (contDiff_const (c := τ)))
    simp only [traceForm, ← fun s => (hasDerivAt_traceSq (hΓ.1 s) y τ).deriv]
    exact (Complex.ofRealCLM.contDiff.comp (h1.mul h2)).differentiable (by simp)
  · intros; simp; ring
  · intros; simp; ring
  · intros; simp; ring
  · intros; simp; ring
  · intro h v
    simp [mul_comm]
  · intro Γ hΓ
    obtain ⟨hx1, hx2, -⟩ := partials (contDiff_traceSq hΓ x)
    obtain ⟨hy1, hy2, -⟩ := partials (contDiff_traceSq hΓ y)
    simp only [LinearMap.mk₂_apply, ← fun s t => (hasDerivAt_traceSq (hΓ.1 s) x t).deriv,
      ← fun s t => (hasDerivAt_traceSq (hΓ.1 s) y t).deriv,
      ← fun s t => (hasDerivAt_traceSq (hΓ.2.1 t) x s).deriv,
      ← fun s t => (hasDerivAt_traceSq (hΓ.2.1 t) y s).deriv]
    exact Complex.ofRealCLM.contDiff.comp ((hy1.mul hx2).sub (hx1.mul hy2))
  · intro Γ hΓ σ τ
    have hX := contDiff_traceSq hΓ x
    have hY := contDiff_traceSq hΓ y
    obtain ⟨hY1, hY2, hY3⟩ := partials hY
    have dX := hX.differentiable (by simp)
    have d1 := (hY1.differentiable (by simp))
    have d2 := (hY2.differentiable (by simp))
    have A : DifferentiableAt ℝ (fun t => traceSq x (Γ σ t)) τ :=
      (dX.comp ((differentiable_const σ).prodMk differentiable_id)) τ
    have B : DifferentiableAt ℝ (fun s => traceSq x (Γ s τ)) σ :=
      (dX.comp (differentiable_id.prodMk (differentiable_const τ))) σ
    have C : DifferentiableAt ℝ (fun t => deriv (fun s => traceSq y (Γ s t)) σ) τ :=
      (d1.comp ((differentiable_const σ).prodMk differentiable_id)) τ
    have D : DifferentiableAt ℝ (fun s => deriv (fun t => traceSq y (Γ s t)) τ) σ :=
      (d2.comp (differentiable_id.prodMk (differentiable_const τ))) σ
    simp only [LinearMap.mk₂_apply, traceForm]
    simp only [← fun t => (hasDerivAt_traceSq (hΓ.2.1 t) y σ).deriv,
      ← fun s => (hasDerivAt_traceSq (hΓ.1 s) y τ).deriv,
      ← fun t => (hasDerivAt_traceSq (hΓ.2.1 t) x σ).deriv,
      ← fun s => (hasDerivAt_traceSq (hΓ.1 s) x τ).deriv]
    rw [((A.fun_mul C).hasDerivAt.ofReal_comp).deriv, ((B.fun_mul D).hasDerivAt.ofReal_comp).deriv,
      deriv_fun_mul A C, deriv_fun_mul B D, hY3 σ τ]
    push_cast
    ring

/-- Non-example: the identity at every tangent vector is not linear in the tangent vector, so it
gives no connection on the bundle of `SU(1)`. -/
theorem not_preservesVerlindeBundle_rankOne_id (k : ℕ+) :
    ¬ quantumModuli.PreservesVerlindeBundle k fun _ _ => LinearMap.id :=
  not_preservesVerlindeBundle_id (isSmoothVerlindeSection_conjPow k)
    isTeichmullerPoint_hexagonMarking (conjPow_ne_zero k)

/-- Non-example: multiplying by an entry of the velocity depends on the marking of a path in
Teichmüller space, so it gives no connection, though it preserves the fibres. -/
theorem not_preservesVerlindeBundle_entry (k : ℕ+) :
    ¬ quantumModuli.PreservesVerlindeBundle k
      fun _ v => ((v (0, 0) 0 0 : ℝ) : ℂ) • LinearMap.id := fun H => by
  let c : ℝ → SurfaceGroupExtension 2 →* SL(2, ℝ) := fun t =>
    (MulAut.conj (translation t)).toMonoidHom.comp hexagonMarking
  have hent : ∀ t y, (markedGenerator (c t) y).1 =
      (translation t * markedGenerator hexagonMarking y * (translation t)⁻¹).1 := fun _ _ => rfl
  have hsame := sameMarkedStructure_conj isTeichmullerPoint_hexagonMarking
  have hc : IsSmoothMarkingCurve c := ⟨fun t => (hsame _).2.1, fun y i j => by
    simp only [hent, translation_conj_apply]
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop⟩
  have e := H.1.congr_marking (fun _ => hexagonMarking) c
    ⟨fun _ => isTeichmullerPoint_hexagonMarking, fun _ _ _ => contDiff_const⟩ hc
    (fun t => hsame _) 0 (conjPow k)
    (conjPow_mem_verlindeFibre k _ isTeichmullerPoint_hexagonMarking).1
  have h0 : markingVelocity (fun _ : ℝ => hexagonMarking) 0 (0, 0) 0 0 = 0 := by
    simp [markingVelocity]
  have h1 : markingVelocity c 0 (0, 0) 0 0 = 305 / 168 := by
    simp only [markingVelocity, hent, translation_conj_apply, markedGenerator_hexagonMarking]
    simp [Hexagon.genMatrix]
  simp [h0, h1, conjPow_ne_zero] at e

/-- Non-example: nor has it a scalar curvature, though it preserves the fibres and commutes with
itself. -/
theorem not_hasScalarCurvature_rankOne_id (k : ℕ+) :
    ¬ quantumModuli.HasScalarCurvature k fun _ _ => LinearMap.id :=
  fun H => not_preservesVerlindeBundle_rankOne_id k H.1

end RankOne

section Printed

open QuantumRep.SUn.HitchinConnection.Sanity AdditionalLemmas.PrequantisedPlane
open scoped ComplexConjugate Real

/-- At level `k = n ≥ 1` no multiple `c` of the combination `Δ_G - 2∇_{G∂F} + k f`, read on the
sheared plane with the Ricci potential of the constant `n`, solves the equation of a connection at
the holomorphic section `z` times the Gaussian, whatever the differentiable function `f`. -/
theorem not_satisfiesDeformationEquation_printed {n : ℕ} (hn : n ≠ 0) (c : ℂ) {f : ℂ → ℂ}
    (hf : Differentiable ℝ f) :
    ¬ ∀ p, SatisfiesDeformationEquation Prod.fst (fun z : ℂ => Complex.I * z)
      (fun z => -(conj z))
      (covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm n (fun q => q.1 * planeSection n (-(π * n / 2)) q) p)
      (covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm n
        (fun q => c * hitchinFormulaValue (covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm n) n n
          (fun i j _ => shearCoefficient i j) (fun i _ => (![1, Complex.I] i, 0))
          (planePotentialDeriv (-1) n q) (f q.1)
          (fun q => q.1 * planeSection n (-(π * n / 2)) q) q) p) := by
  intro h
  let H : ℂ → ℂ := fun z =>
    z * (c * ((-Complex.I * π * n * (n + 2 * (-1) * n) / (4 * (n + n))) *
      (conj z * conj z) - n * f z / (n + n)))
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have e : ∀ q : ℂ × ℝ, c * hitchinFormulaValue (covDeriv 𝓘(ℝ, ℂ × ℝ) planeForm n) n n
      (fun i j _ => shearCoefficient i j) (fun i _ => (![1, Complex.I] i, 0))
      (planePotentialDeriv (-1) n q) (f q.1)
      (fun q => q.1 * planeSection n (-(π * n / 2)) q) q =
      H q.1 * planeSection n (-(π * n / 2)) q := fun q => by
    rw [hitchinFormulaValue_coordinate hn]
    simp only [H]
    ring
  simp only [e] at h
  have hHd : HasFDerivAt H _ 0 :=
    (hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).mul
      (((((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.mul
        (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt).const_mul _).sub
        (((hf 0).hasFDerivAt.const_mul (n : ℂ)).mul_const ((n : ℂ) + n)⁻¹)).const_mul c)
  have h0 := h (0, 0) (1, 0) (Complex.I, 0) (-1, 0) (by simp) (by simp)
  rw [covDeriv_mul_planeSection n (H := fun z => z) differentiableAt_id,
    covDeriv_mul_planeSection n hHd.differentiableAt,
    covDeriv_mul_planeSection n hHd.differentiableAt, hHd.fderiv] at h0
  simp [H, planeSection] at h0
  exact one_ne_zero (α := ℂ) (by linear_combination -h0)

end Printed

end QuantumRep.SUn.HitchinFlatness.Sanity

end
