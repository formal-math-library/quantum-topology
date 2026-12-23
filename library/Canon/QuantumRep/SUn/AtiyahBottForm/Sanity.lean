/-
Tests for the symplectic form of the moduli space of flat SU(n)-connections.
-/
import Canon.Lemmas.FurtherTheory.Faithful.MappingClass.Symplectomorphism
import Canon.Lemmas.FurtherTheory.Faithful.Teichmuller.Existence
import Canon.QuantumRep.SUn.AtiyahBottForm
import Canon.QuantumRep.SUn.Prequantum.Sanity
import Canon.Lemmas.Supplements.QuantumRep.AtiyahBottForm
import Canon.Lemmas.Supplements.QuantumRep.SurfaceIntegral

/-!
# Tests for `QuantumRep.SUn.atiyahBottForm`

The form of Atiyah and Bott has the value `∫ {φ₁ ∧ φ₂}` on the classes of two closed forms on the
surface, for every identification of these classes with the tangent vectors, and it is the only form
with these values on the velocities of curves of representations.  It is a symplectic form, the
mapping classes preserve it, and every point of Teichmüller space makes the moduli space a Kähler
manifold with this form.  Its multiple by `2n / gcd(n, d)` is the Chern form of the prequantum line
bundle.  In rank two, genus two and odd degree it has the value `-1/4π²` on two velocities and the
area `1/4` on a sphere, and in rank one it is zero, as the moduli space is a point.
-/

noncomputable section

namespace QuantumRep.SUn.AtiyahBottForm.Sanity

open FurtherTheory.Faithful FlatConnection LowDimensionalTopology.TwistedHodge Supplements MeasureTheory
  Prequantum.Sanity
open scoped Manifold ContDiff MatrixGroups Real UpperHalfPlane

section General

variable {g n : ℕ} {d : ZMod n} [hg : Fact (2 ≤ g)]

/-- **The values do not depend on the choices** in the definition: at the class of every
representation `ρ`, and for every identification `L` of the cohomology of `ρ` with the tangent
space, the form is the pairing of the cocycles. -/
theorem atiyahBottForm_tangentMap {ρ : IrreducibleRep g n d}
    {L : ρ.tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))} (hL : IsTangentMap ρ L)
    (c c' : ρ.tangentCocycles) :
    atiyahBottForm n d ρ.toModuli (L c) (L c') = atiyahBottPairing c c' := by
  rw [atiyahBottForm_eq]
  exact moduliForm_eq_atiyahBottPairing hg.out hL rfl rfl rfl

/-- A copy in the half-plane of the surface that a point `h` of Teichmüller space gives: a measurable
set with one point on every orbit. -/
def IsSurfaceCopy (h : SurfaceGroupExtension g →* SL(2, ℝ)) (D : Set ℂ) : Prop :=
  MeasurableSet D ∧ D ⊆ {z | 0 < z.im} ∧ ∀ z : ℍ, ∃! w : ℍ, (w : ℂ) ∈ D ∧ ∃ y, h y • z = w

/-- **The form is `∫ {φ₁ ∧ φ₂}`** for `{X, Y} = tr(XY)/8π²`.  A point of Teichmüller space makes the
surface a quotient of the half-plane, which has a copy `D` there.  Two closed forms `φ₁` and `φ₂`
with values in the adjoint bundle are the differentials of maps `P` and `Q` on the half-plane, and
their classes are those of the periods `c` and `c'` of these maps. -/
theorem atiyahBottForm_eq_integral {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) {ρ : IrreducibleRep g n d}
    {L : ρ.tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))} (hL : IsTangentMap ρ L)
    {c c' : ρ.tangentCocycles} {P Q : ℂ → EuclideanSpace ℂ (Fin n × Fin n)}
    (hPd : ContDiffOn ℝ 2 P {z | 0 < z.im}) (hQd : ContDiffOn ℝ 2 Q {z | 0 < z.im})
    (hP : ∀ x, ∀ z : ℍ, P (markedGenerator h x • z : ℍ) =
      toVec (c.1 (FreeGroup.of x)) + adjointRep ρ (PresentedGroup.of x) (P z))
    (hQ : ∀ x, ∀ z : ℍ, Q (markedGenerator h x • z : ℍ) =
      toVec (c'.1 (FreeGroup.of x)) + adjointRep ρ (PresentedGroup.of x) (Q z)) :
    (∃ D, IsSurfaceCopy h D) ∧ ∀ D, IsSurfaceCopy h D →
      atiyahBottForm n d ρ.toModuli (L c) (L c') = ∫ z in D,
        (Matrix.trace (toVec.symm (fderiv ℝ P z 1) * toVec.symm (fderiv ℝ Q z Complex.I) -
          toVec.symm (fderiv ℝ P z Complex.I) * toVec.symm (fderiv ℝ Q z 1))).re / (8 * π ^ 2) := by
  refine ⟨exists_surfaceDomain hg.out hh, fun D ⟨hD, hDU, hfund⟩ => ?_⟩
  rw [atiyahBottForm_tangentMap hL,
    atiyahBottPairing_eq_setIntegral hg.out hh hPd hQd hP hQ hD hDU hfund, integral_div]
  exact one_div_mul_eq_div _ _

/-- The tangent vector of a curve of representations. -/
def velocityVector (γ : ℝ → IrreducibleRep g n d) : EuclideanSpace ℝ (Fin (moduliDim g n)) :=
  mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0 (1 : ℝ)

/-- On the velocities of two curves of representations the form is the pairing of the cocycles that
represent them. -/
theorem atiyahBottForm_velocityVector (γ γ' : ℝ → IrreducibleRep g n d) (hγ : IsSmoothRepCurve γ)
    (hγ' : IsSmoothRepCurve γ') (h : γ 0 = γ' 0) :
    atiyahBottForm n d (γ 0).toModuli (velocityVector γ) (velocityVector γ') =
      atiyahBottPairing (hγ.velocityCocycle rfl) (hγ'.velocityCocycle h.symm) := by
  rw [atiyahBottForm_eq]
  exact (moduliForm hg.out n d).2.2 γ γ' hγ hγ' h

/-- It is the only form with these values. -/
theorem atiyahBottForm_unique (hn : 0 < n)
    (F : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) →
      EuclideanSpace ℝ (Fin (moduliDim g n)) → ℝ)
    (hF : ∀ (γ γ' : ℝ → IrreducibleRep g n d) (hγ : IsSmoothRepCurve γ)
      (hγ' : IsSmoothRepCurve γ') (h : γ 0 = γ' 0),
      F (γ 0).toModuli (velocityVector γ) (velocityVector γ') =
        atiyahBottPairing (hγ.velocityCocycle rfl) (hγ'.velocityCocycle h.symm)) :
    F = fun m X Y => atiyahBottForm n d m X Y := by
  obtain ⟨K⟩ := Prequantum.Sanity.nonempty_quantumModuli hg.out hn d
  obtain ⟨ι, hι⟩ := exists_isTeichmullerPoint hg.out
  simp only [atiyahBottForm_eq]
  exact atiyahBott_unique K _ hι F hF

/-- It is the form of which the prequantum line bundle is made. -/
theorem atiyahBottForm_eq_moduliForm (m : irreducibleModuli g n d) :
    atiyahBottForm n d m = (moduliForm hg.out n d).1 m :=
  atiyahBottForm_eq m

/-- It is a symplectic form: closed and nondegenerate. -/
theorem exists_symplecticForm :
    ∃ σ : SymplecticForm (𝓡 (moduliDim g n)) (irreducibleModuli g n d),
      ∀ m v w, σ.toFun m ![v, w] = atiyahBottForm n d m v w := by
  simp only [atiyahBottForm_eq]
  exact (moduliForm hg.out n d).2.1

/-- The mapping classes act on the irreducible locus by symplectomorphisms for this form. -/
theorem exists_isSymplectomorphism_smul (α : SurfaceGroupExtension.centreAut g) :
    ∃ f : irreducibleModuli g n d → irreducibleModuli g n d, (∀ m, (f m).1 = α • m.1) ∧
      FurtherTheory.IsSymplectomorphism (I := 𝓡 (moduliDim g n)) (I' := 𝓡 (moduliDim g n))
        (atiyahBottForm n d) (atiyahBottForm n d) f :=
  (exists_isSymplectomorphism α).2

/-- The complex structure `-*` of a point of Teichmüller space preserves the form, which is positive
for it: the moduli space is a Kähler manifold. -/
theorem atiyahBottForm_kaehler (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h)
    (m : irreducibleModuli g n d) (v w : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    atiyahBottForm n d m ((moduliComplexStructure hg.out h hh).1 m v)
        ((moduliComplexStructure hg.out h hh).1 m w) = atiyahBottForm n d m v w ∧
      (v ≠ 0 → 0 < atiyahBottForm n d m v ((moduliComplexStructure hg.out h hh).1 m v)) :=
  have e : ∀ v w : EuclideanSpace ℝ (Fin (moduliDim g n)),
      atiyahBottForm n d m v w = (moduliForm hg.out n d).1 m v w := fun v w =>
    congrArg (fun B : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ]
      EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ => B v w) (atiyahBottForm_eq m)
  have h := (moduliComplexStructure hg.out h hh).2.2
  ⟨(e _ _).trans ((h.1 m v w).trans (e _ _).symm), fun hv => (h.2.1 m v hv).trans_eq (e _ _).symm⟩

/-- The Chern form of the prequantum line bundle is `2n / gcd(n, d)` times the form. -/
theorem symplecticForm_eq_atiyahBottForm (Q : PrequantumModuli g n d) (m : irreducibleModuli g n d)
    (v w : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    Q.symplecticForm m v w = 2 * (n / Nat.gcd n d.val : ℕ) * atiyahBottForm n d m v w := by
  rw [atiyahBottForm_eq]
  exact Q.symplecticForm_apply m v w

/-- In rank one the moduli space is a point, and the form is zero. -/
theorem atiyahBottForm_rank_one (d : ZMod 1) (m : irreducibleModuli g 1 d) :
    atiyahBottForm 1 d m = 0 := by
  have : Subsingleton (TangentSpace (𝓡 (moduliDim g 1)) m) := by
    have h : moduliDim g 1 = 0 := by simp [moduliDim]
    show Subsingleton (EuclideanSpace ℝ (Fin (moduliDim g 1)))
    rw [h]
    infer_instance
  ext v
  rw [Subsingleton.elim v 0, map_zero]
  rfl

end General

section GenusTwo

variable [Fact (2 ≤ 2)]

/-- In rank two, genus two and odd degree the form has the value `-1/4π²` on the velocities of two
curves of representations. -/
theorem atiyahBottForm_twist :
    atiyahBottForm 2 1 (twist 0 0).toModuli (velocityVector (twist 0)) (velocityVector (twist 1)) =
      -(1 / (4 * π ^ 2)) := by
  obtain ⟨K⟩ := Prequantum.Sanity.nonempty_quantumModuli (n := 2) le_rfl two_pos 1
  rw [atiyahBottForm_eq]
  exact atiyahBott_twist K.toPrequantumModuli

/-- It has the area `1/4` on the sphere `sphere_closed`, so it is not the Chern form of a line
bundle. -/
theorem integral_atiyahBottForm_sphere :
    (∫ θ in (0 : ℝ)..π, ∫ α in (0 : ℝ)..2 * π, atiyahBottForm 2 1 (cylinder θ α).toModuli
        (velocityVector fun t => cylinder (θ + t) α)
        (velocityVector fun t => cylinder θ (α + t))) = 1 / 4 := by
  obtain ⟨K⟩ := Prequantum.Sanity.nonempty_quantumModuli (n := 2) le_rfl two_pos 1
  simp only [atiyahBottForm_eq]
  exact (curvature_sphere K.toPrequantumModuli).2.2.2

end GenusTwo

end QuantumRep.SUn.AtiyahBottForm.Sanity

end
