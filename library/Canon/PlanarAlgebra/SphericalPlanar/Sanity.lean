import Canon.PlanarAlgebra.SphericalPlanar
import Canon.PlanarAlgebra.Basic.Sanity

namespace PlanarAlgebraB.SphericalPlanarSanity

open PlanarAlgebraB.BasicSanity Presentation

section General

universe u v w

variable {K : Type w} [Field K] {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- The notion is the conjunction of the two notions of the theorem library: a planar algebra
that is spherical. -/
theorem isSphericalPlanar_iff (Φ : Presentation K L P incl) :
    Φ.IsSphericalPlanar ↔ Φ.IsPlanar ∧ Φ.IsSpherical :=
  Iff.rfl

/-- In a spherical planar algebra the closed networks span a one-dimensional space. -/
theorem IsSphericalPlanar.finrank_zero {Φ : Presentation K L P incl}
    (h : Φ.IsSphericalPlanar) : Module.finrank K (P 0) = 1 :=
  h.1.1

/-- In a spherical planar algebra the two loop parameters, the values of the closed loop with
unshaded and with shaded outer region, are equal and not zero. -/
theorem IsSphericalPlanar.loop_eq {Φ : Presentation K L P incl} (h : Φ.IsSphericalPlanar) :
    Φ.partitionFunction false
        (MonoidAlgebra.of K _ (TangleB.closeRight (1 : TangleB L false 1 1))) =
      Φ.partitionFunction true
        (MonoidAlgebra.of K _ (TangleB.closeRight (1 : TangleB L true 1 1))) ∧
    Φ.partitionFunction false
        (MonoidAlgebra.of K _ (TangleB.closeRight (1 : TangleB L false 1 1))) ≠ 0 :=
  ⟨BasicSanity.IsSpherical.loop_eq h.2,
    BasicSanity.IsPlanar.partitionFunction_loop_ne_zero h.1 false⟩

/-- In a spherical planar algebra the closures of a tangle with all strings around the right and
with all strings around the left, which differ by an isotopy on the sphere through the point at
infinity, have the same partition function. -/
theorem IsSphericalPlanar.closure_eq_closureLeft {Φ : Presentation K L P incl}
    (h : Φ.IsSphericalPlanar) (k : ℕ) (s : Bool) (T : TangleB L s k k) :
    Φ.partitionFunction s (MonoidAlgebra.of K _ (TangleB.closure k T)) =
      Φ.partitionFunction (shade s k) (MonoidAlgebra.of K _ (TangleB.closureLeft k T)) :=
  (isSpherical_iff_closure_eq_closureLeft Φ).1 h.2 k s T

end General

section Examples

/-- The planar algebra of tensors on a non-empty finite set of colours is a spherical planar
algebra exactly when the number of colours is not zero in the field. -/
theorem tensor_isSphericalPlanar_iff (K : Type*) [Field K] (I : Type*) [Fintype I]
    [DecidableEq I] [Nonempty I] :
    (tensor K I).IsSphericalPlanar ↔ (Fintype.card I : K) ≠ 0 :=
  ⟨fun h => (tensor_isPlanar_iff K I).1 h.1,
    fun h => ⟨(tensor_isPlanar_iff K I).2 h, tensor_isSpherical K I⟩⟩

/-- Over the rationals the planar algebra of tensors on two colours is a spherical planar
algebra. -/
theorem tensor_rat_isSphericalPlanar : (tensor ℚ (Fin 2)).IsSphericalPlanar :=
  ⟨tensor_isPlanar ℚ (Fin 2), tensor_isSpherical ℚ (Fin 2)⟩

/-- The planar algebra of charges, whose loop parameters are a unit `c` and its inverse, is a
spherical planar algebra exactly when `c` is its own inverse. -/
theorem charged_isSphericalPlanar_iff {K : Type*} [Field K] (L : ℕ → Type*) (c : Kˣ) :
    (charged L c).IsSphericalPlanar ↔ (c : K) = ((c⁻¹ : Kˣ) : K) :=
  ⟨fun h => (charged_isSpherical_iff L c).1 h.2,
    fun h => ⟨charged_isPlanar L c, (charged_isSpherical_iff L c).2 h⟩⟩

/-- A planar algebra that is not spherical: over the rationals, with loop parameters `2` and
`1 / 2`. -/
theorem charged_two_not_isSphericalPlanar (L : ℕ → Type*) :
    (charged L (Units.mk0 (2 : ℚ) two_ne_zero)).IsPlanar ∧
      ¬ (charged L (Units.mk0 (2 : ℚ) two_ne_zero)).IsSphericalPlanar := by
  refine ⟨charged_isPlanar L _, fun h => ?_⟩
  have h1 := (charged_isSphericalPlanar_iff L _).1 h
  rw [Units.val_inv_eq_inv_val, Units.val_mk0] at h1
  norm_num at h1

/-- Sphericity alone does not suffice: the presentation all of whose levels are zero is
spherical, by the default value of its partition function, and is not a spherical planar
algebra. -/
theorem exists_isSpherical_not_isSphericalPlanar (K : Type*) [Field K] (L : ℕ → Type*) :
    ∃ Φ : Presentation K L (fun _ => PUnit) (fun _ => AlgHom.id K PUnit),
      Φ.IsSpherical ∧ ¬ Φ.IsSphericalPlanar := by
  obtain ⟨Φ, h1, h2⟩ := exists_isSpherical_not_isPlanar K L
  exact ⟨Φ, h1, fun h => h2 h.1⟩

/-- The first level of a spherical planar algebra need not be a line: in the planar algebra of
tensors on two colours over the rationals it is the algebra of the matrices of size two, of
dimension four.  Only the tangles on one straight string are asked to span a line. -/
theorem not_forall_finrank_one_eq_one :
    ¬ ∀ {L : ℕ → Type} {P : ℕ → Type} [∀ k, Ring (P k)] [∀ k, Algebra ℚ (P k)]
      {incl : ∀ k, P k →ₐ[ℚ] P (k + 1)} (Φ : Presentation ℚ L P incl),
      Φ.IsSphericalPlanar → Module.finrank ℚ (P 1) = 1 := by
  intro h
  have h1 := h (tensor ℚ (Fin 2)) tensor_rat_isSphericalPlanar
  rw [Module.finrank_matrix, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Module.finrank_self] at h1
  norm_num at h1

/-- The closures of the tangles on one string of a spherical planar algebra do not all have the
partition function of the closed loop: in the planar algebra of tensors on two colours over the
rationals the loop has the value two, and the closure of the box of the zero matrix the value
zero. -/
theorem not_forall_closeRight_eq_loop :
    ¬ ∀ {L : ℕ → Type} {P : ℕ → Type} [∀ k, Ring (P k)] [∀ k, Algebra ℚ (P k)]
      {incl : ∀ k, P k →ₐ[ℚ] P (k + 1)} (Φ : Presentation ℚ L P incl),
      Φ.IsSphericalPlanar → ∀ T : TangleB L false 1 1,
        Φ.partitionFunction false (MonoidAlgebra.of ℚ _ T.closeRight) =
          Φ.partitionFunction false
            (MonoidAlgebra.of ℚ _ (TangleB.closeRight (1 : TangleB L false 1 1))) := by
  intro h
  have h1 := h (tensor ℚ (Fin 2)) tensor_rat_isSphericalPlanar (TangleB.box 0)
  have h2 := tensor_partitionFunction_closure ℚ (Fin 2) 1 (TangleB.box 0)
  rw [tensor_toFun_box, Matrix.trace_zero] at h2
  rw [tensor_partitionFunction_loop] at h1
  have h3 : (0 : ℚ) = (Fintype.card (Fin 2) : ℚ) := h2.symm.trans h1
  norm_num at h3

end Examples

end PlanarAlgebraB.SphericalPlanarSanity
