/-
Tests for the Fock modules of bordisms of dimension 1|1.
-/
import Canon.Supergeometry.EuclideanLine.Twist.FockModule
import Canon.Lemmas.Supergeometry.Line.FockSpace
import Canon.Lemmas.Supergeometry.Line.IntervalAndCircleFock

/-!
# Tests for the Fock module of a bordism of dimension `1|1`
-/

noncomputable section

namespace Supermanifold.FockModuleTests

open CliffordAlgebra (ι)
open LineBordism (multiples)

/-- Example.  The Fock module of the identity bordism of an object over the point is the Clifford
algebra of the spinors on its core, with multiplication from the left and from the right. -/
theorem isFockModule_refl (Y : LineObject (superDomain 0 0 ⊤)) {Q : QuadraticForm ℝ Y.Spinor}
    (hQ : Y.IsGreenForm Q) :
    Y.refl.IsFockModule (.mul ℝ (CliffordAlgebra Q)) 1 (ι Q) (.mul ℝ (CliffordAlgebra Q)) 1 (ι Q)
      (.mul ℝ _) (.mul ℝ _) (multiples _ 1) :=
  LineBordism.isFockModule_refl hQ

/-- Example.  So is that of an interval, on which the multiplication from the right changes the sign
of spinors if the odd coordinate changes its sign. -/
theorem isFockModule_pointInterval {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (ε : ℤˣ) :
    let A := CliffordAlgebra pointGreenForm
    (pointInterval hℓ ε).IsFockModule (.mul ℝ A) 1 (ι _) (.mul ℝ A) 1 (ι _) (.mul ℝ A)
      ((LinearMap.mul ℝ A).compl₂ (CliffordAlgebra.map (pointSign ε).toIsometry).toLinearMap)
      (multiples _ 1) :=
  LineBordism.isFockModule_of_isometry (closedSpinors_pointInterval hℓ ε)
    (isGreenForm_pointObject_iff.2 rfl) (isGreenForm_pointObject_iff.2 rfl) (pointSign ε)
    fun _ _ => isBoundaryValue_pointInterval_iff hℓ ε

/-- Example.  The Fock module of a bordism without closed components from an object without a core
is the Fock space, the Clifford algebra of the spinors at the outgoing end modulo the left ideal
that the boundary values of harmonic spinors generate. -/
theorem isFockModule_quotient {Y₀ Y₁ : LineObject (superDomain 0 0 ⊤)} [IsEmpty Y₀.core.space]
    {B : LineBordism Y₀ Y₁} (hB : B.closedSpinors = ⊥) {Q : QuadraticForm ℝ Y₁.Spinor}
    (hQ : Y₁.IsGreenForm Q) :
    let V := CliffordAlgebra Q ⧸ Ideal.span (ι Q '' {a | B.IsBoundaryValue a 0})
    B.IsFockModule (V := V) (.mul ℝ ℝ) 1 0 (.mul ℝ (CliffordAlgebra Q)) 1 (ι Q)
      (Algebra.lsmul ℝ ℝ V).toLinearMap (LinearMap.lsmul ℝ V).flip
      (multiples _ (Submodule.Quotient.mk 1)) :=
  LineBordism.isFockModule_quotient isPoint_superDomain hB hQ

/-- Example.  Beside a circle with a harmonic spinor the vacua anticommute with the boundary values:
the Fock module of an interval and a circle with the periodic spin structure is the Clifford
algebra, on which the spinors at the incoming end act from the right with the sign `-1`. -/
theorem exists_isFockModule_intervalAndCircle {ℓ r : ℝ} (hℓ : 0 ≤ ℓ) (hr : 0 < r) :
    let A := CliffordAlgebra pointGreenForm
    ∃ v, (intervalAndCircle hℓ hr).IsFockModule (k := 1) (.mul ℝ A) 1 (ι _) (.mul ℝ A) 1 (ι _)
      (.mul ℝ A) ((LinearMap.mul ℝ A).compl₂ CliffordAlgebra.involute.toLinearMap) v :=
  Supermanifold.exists_isFockModule_intervalAndCircle hℓ hr

/-- Non-example.  Without the sign the Clifford algebra is not their Fock module. -/
theorem not_isFockModule_intervalAndCircle {ℓ r : ℝ} (hℓ : 0 ≤ ℓ) (hr : 0 < r) (v) :
    let A := CliffordAlgebra pointGreenForm
    ¬ (intervalAndCircle hℓ hr).IsFockModule (k := 1) (.mul ℝ A) 1 (ι _) (.mul ℝ A) 1 (ι _)
      (.mul ℝ A) (.mul ℝ A) v :=
  Supermanifold.not_isFockModule_intervalAndCircle hℓ hr v

variable {Y₀ Y₁ : LineObject (superDomain 0 0 ⊤)} {B : LineBordism Y₀ Y₁} {A₀ A₁ V V' : Type}
  [AddCommGroup A₀] [Module ℝ A₀] [AddCommGroup A₁] [Module ℝ A₁] [AddCommGroup V] [Module ℝ V]
  [AddCommGroup V'] [Module ℝ V'] {m₀ : A₀ →ₗ[ℝ] A₀ →ₗ[ℝ] A₀} {e₀ : A₀} {j₀ : Y₀.Spinor →ₗ[ℝ] A₀}
  {m₁ : A₁ →ₗ[ℝ] A₁ →ₗ[ℝ] A₁} {e₁ : A₁} {j₁ : Y₁.Spinor →ₗ[ℝ] A₁} {l : A₁ →ₗ[ℝ] V →ₗ[ℝ] V}
  {r : V →ₗ[ℝ] A₀ →ₗ[ℝ] V} {l' : A₁ →ₗ[ℝ] V' →ₗ[ℝ] V'} {r' : V' →ₗ[ℝ] A₀ →ₗ[ℝ] V'} {k : ℕ}
  {v : (B.closedSpinors [⋀^Fin k]→ₗ[ℝ] ℝ) →ₗ[ℝ] V}
  {v' : (B.closedSpinors [⋀^Fin k]→ₗ[ℝ] ℝ) →ₗ[ℝ] V'}

/-- Value.  The Fock module of a closed bordism is the dual of the top exterior power of its
harmonic spinors. -/
theorem isFockModule_closed_iff [IsEmpty Y₀.core.space] [IsEmpty Y₁.core.space]
    (h₀ : Y₀.IsCliffordAlgebra m₀ e₀ j₀) (h₁ : Y₁.IsCliffordAlgebra m₁ e₁ j₁)
    (hk : Module.rank ℝ B.closedSpinors = k) (hb : LineBordism.IsBimodule m₀ e₀ m₁ e₁ l r) :
    B.IsFockModule m₀ e₀ j₀ m₁ e₁ j₁ l r v ↔ Function.Bijective v :=
  LineBordism.isFockModule_iff_bijective h₀ h₁ hk hb

/-- Value.  So it is a line. -/
theorem finrank_closed [IsEmpty Y₀.core.space] [IsEmpty Y₁.core.space]
    (h : B.IsFockModule m₀ e₀ j₀ m₁ e₁ j₁ l r v) : Module.finrank ℝ V = 1 :=
  h.finrank_eq_one

/-- Property.  There is exactly one isomorphism between two Fock modules of a bordism over the same
Clifford algebras. -/
theorem existsUnique_linearEquiv (h : B.IsFockModule m₀ e₀ j₀ m₁ e₁ j₁ l r v)
    (h' : B.IsFockModule m₀ e₀ j₀ m₁ e₁ j₁ l' r' v') :
    ∃! e : V ≃ₗ[ℝ] V', (∀ a x, e (l a x) = l' a (e x)) ∧ (∀ x a, e (r x a) = r' (e x) a) ∧
      ∀ d, e (v d) = v' d :=
  h.existsUnique_linearEquiv h'

/-- Non-example.  The vacuum of an interval is not zero. -/
theorem not_isFockModule_zero {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (l r) :
    let A := CliffordAlgebra pointGreenForm
    ¬ (pointInterval hℓ 1).IsFockModule (V := A) (k := 0) (.mul ℝ A) 1 (ι _) (.mul ℝ A) 1 (ι _) l r
      0 := fun h => by
  obtain ⟨e, he, -⟩ := existsUnique_linearEquiv h (isFockModule_pointInterval hℓ 1)
  have := (he.2.2 (.constOfIsEmpty ℝ _ _ 1)).symm.trans (map_zero e)
  exact one_ne_zero ((one_smul ℝ _).symm.trans this)

end Supermanifold.FockModuleTests

end
