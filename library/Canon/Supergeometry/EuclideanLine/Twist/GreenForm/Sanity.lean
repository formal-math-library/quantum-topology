/-
Tests for the Clifford algebras of the spinors on the cores of objects of dimension 1|1.
-/
import Canon.Supergeometry.EuclideanLine.Twist.GreenForm
import Canon.Lemmas.Supergeometry.Line.CliffordAlgebra
import Canon.Lemmas.Supergeometry.Line.EmptyObject
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Tests for the Clifford algebra of an object of dimension `1|1`
-/

namespace Supermanifold.GreenFormTests

open TopologicalSpace Set Topology

/-- Example.  The core of every object over the point has exactly one such form. -/
theorem existsUnique_isGreenForm (Y : LineObject (superDomain 0 0 ⊤)) :
    ∃! Q : QuadraticForm ℝ Y.Spinor, Y.IsGreenForm Q :=
  Y.existsUnique_isGreenForm isPoint_superDomain

/-- Value.  If the core is a point and the positive side is that of positive time, the form is the
square of the coefficient of the odd coordinate. -/
theorem isGreenForm_point_iff {Q : QuadraticForm ℝ pointObject.Spinor} :
    pointObject.IsGreenForm Q ↔ ∀ r, Q (pointSpinor r) = r ^ 2 := by
  refine isGreenForm_pointObject_iff.trans ⟨fun h r => h ▸ pointGreenForm_pointSpinor r, fun h =>
    QuadraticMap.ext fun a => ?_⟩
  obtain ⟨r, rfl⟩ := pointSpinor.surjective a
  exact (h r).trans (pointGreenForm_pointSpinor r).symm

/-- Property.  Exchanging the two sides of an object changes the sign of the form. -/
theorem isGreenForm_reverse_iff (Y : LineObject (superDomain 0 0 ⊤))
    {Q : QuadraticForm ℝ Y.Spinor} : Y.reverse.IsGreenForm Q ↔ Y.IsGreenForm (-Q) :=
  ⟨fun h => h.reverse, fun h => neg_neg Q ▸ h.reverse⟩

/-- Value.  If the core is a point and the positive side is that of negative time, the form is minus
the square of the coefficient. -/
theorem isGreenForm_reverse_pointObject_iff {Q : QuadraticForm ℝ pointObject.Spinor} :
    pointObject.reverse.IsGreenForm Q ↔ ∀ r, Q (pointSpinor r) = -r ^ 2 :=
  (isGreenForm_reverse_iff _).trans (isGreenForm_point_iff.trans
    (forall_congr' fun _ => neg_eq_iff_eq_neg))

/-- Green's formula.  On `[a, b]` the Dirac operator takes the spinor `f θ` to `f' θ`, and twice the
integral of `f' f` is the boundary term, the sum of the forms at the two ends. -/
theorem two_mul_integral_deriv_mul {Q : QuadraticForm ℝ pointObject.Spinor}
    {Q' : QuadraticForm ℝ pointObject.reverse.Spinor} (hQ : pointObject.IsGreenForm Q)
    (hQ' : pointObject.reverse.IsGreenForm Q') {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (a b : ℝ) :
    2 * ∫ t in a..b, deriv f t * f t = Q (pointSpinor (f b)) + Q' (pointSpinor (f a)) := by
  have hd := fun t => (hf.differentiable one_ne_zero t).hasDerivAt
  have hi := (hf.continuous_deriv le_rfl).intervalIntegrable (μ := MeasureTheory.volume) a b
  have h := intervalIntegral.integral_deriv_mul_eq_sub (fun t _ => hd t) (fun t _ => hd t) hi hi
  refine Eq.trans ?_ (congrArg₂ (· + ·) (isGreenForm_point_iff.1 hQ (f b))
    (isGreenForm_reverse_pointObject_iff.1 hQ' (f a))).symm
  simp only [mul_comm (f _) (deriv f _), ← two_mul, intervalIntegral.integral_const_mul] at h
  rw [h]
  ring

/-- Non-example.  The form of a point is not zero. -/
theorem not_isGreenForm_zero : ¬ pointObject.IsGreenForm 0 := fun h => by
  have := isGreenForm_point_iff.1 h 1
  norm_num at this

/-- Degenerate case.  An object without a core has the zero form. -/
theorem isGreenForm_emptyObject (Q : QuadraticForm ℝ (emptyObject (superDomain 0 0 ⊤)).Spinor) :
    (emptyObject (superDomain 0 0 ⊤)).IsGreenForm Q := by
  have : IsEmpty (emptyObject (superDomain 0 0 ⊤)).core.space := inferInstance
  obtain ⟨Q', h, -⟩ :=
    (emptyObject (superDomain 0 0 ⊤)).existsUnique_isGreenForm isPoint_superDomain
  rwa [show Q = Q' from QuadraticMap.ext fun a => by
    rw [Subsingleton.elim a 0, map_zero, map_zero]]

/-- Example.  Every object over the point has a Clifford algebra. -/
theorem exists_isCliffordAlgebra (Y : LineObject (superDomain 0 0 ⊤)) :
    ∃ Q : QuadraticForm ℝ Y.Spinor,
      Y.IsCliffordAlgebra (.mul ℝ (CliffordAlgebra Q)) 1 (CliffordAlgebra.ι Q) :=
  (existsUnique_isGreenForm Y).exists.imp fun _ h => h.isCliffordAlgebra

/-- The base.  The empty object over `ℝ^{p|q}` has the real numbers as its Clifford algebra if
`p = q = 0`, and over all others it has none, as they are no points. -/
theorem isCliffordAlgebra_emptyObject_iff {p q : ℕ} :
    (emptyObject (superDomain p q ⊤)).IsCliffordAlgebra (.mul ℝ ℝ) 1 0 ↔ p = 0 ∧ q = 0 := by
  have key : ∀ {S : Supermanifold.{0}} {Y : LineObject S},
      Y.IsCliffordAlgebra (.mul ℝ ℝ) 1 0 → S.IsPoint := fun ⟨_, _, h, _⟩ => h.1
  refine ⟨fun h => ⟨(key h).1, (key h).2.1⟩, ?_⟩
  rintro ⟨rfl, rfl⟩
  exact LineObject.isCliffordAlgebra_real isPoint_superDomain

section

variable {A A' : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup A'] [Module ℝ A']

/-- Property.  There is exactly one isomorphism between two Clifford algebras of an object. -/
theorem existsUnique_linearEquiv {Y : LineObject (superDomain 0 0 ⊤)} {m : A →ₗ[ℝ] A →ₗ[ℝ] A}
    {e : A} {j : Y.Spinor →ₗ[ℝ] A} {m' : A' →ₗ[ℝ] A' →ₗ[ℝ] A'} {e' : A'} {j' : Y.Spinor →ₗ[ℝ] A'}
    (h : Y.IsCliffordAlgebra m e j) (h' : Y.IsCliffordAlgebra m' e' j') :
    ∃! φ : A ≃ₗ[ℝ] A', φ e = e' ∧ (∀ a b, φ (m a b) = m' (φ a) (φ b)) ∧ ∀ a, φ (j a) = j' a :=
  h.existsUnique_linearEquiv h'

/-- Value.  If the core is a point and the positive side is that of positive time, the spinor of
coefficient `r` has the square `r²`. -/
theorem mul_self_pointSpinor {m : A →ₗ[ℝ] A →ₗ[ℝ] A} {e : A} {j : pointObject.Spinor →ₗ[ℝ] A}
    (h : pointObject.IsCliffordAlgebra m e j) (r : ℝ) :
    m (j (pointSpinor r)) (j (pointSpinor r)) = r ^ 2 • e :=
  (h.mul_self (isGreenForm_pointObject_iff.2 rfl) _).trans
    (congrArg (· • e) (pointGreenForm_pointSpinor r))

end

/-- Value.  If the core is a point and the positive side is that of negative time, the Clifford
algebra is the field of complex numbers, with the spinor of coefficient one as `i`. -/
theorem isCliffordAlgebra_complex : pointObject.reverse.IsCliffordAlgebra (.mul ℝ ℂ) 1
    (LinearMap.toSpanSingleton ℝ ℂ Complex.I ∘ₗ pointSpinor.symm.toLinearMap) :=
  Supermanifold.isCliffordAlgebra_complex

/-- Non-example.  If the positive side is that of positive time, it is not. -/
theorem not_isCliffordAlgebra_complex (j : pointObject.Spinor →ₗ[ℝ] ℂ) :
    ¬ pointObject.IsCliffordAlgebra (.mul ℝ ℂ) 1 j := fun h =>
  (h.nonempty_algEquiv (isGreenForm_pointObject_iff.2 rfl)).elim
    (CliffordAlgebra.isEmpty_equiv_complex ((pointGreenForm_pointSpinor 1).trans (one_pow 2))).elim

end Supermanifold.GreenFormTests
