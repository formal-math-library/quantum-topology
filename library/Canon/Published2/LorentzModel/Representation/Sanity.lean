import Canon.Lemmas.Hyperbolic.AffineMatrix
import Canon.Published2.LorentzModel.Hyperboloid.Sanity
import Canon.Published2.LorentzModel.Representation

/-!
# Tests of the Lorentz representation of the isometries of hyperbolic 3-space
-/

noncomputable section

open ComplexConjugate Hyperbolic Matrix UpperHalfSpace

open scoped MatrixGroups

namespace Published2.LorentzModelTests

open LorentzModel

/-- The Lorentz transformation of an isometry extends it. -/
theorem lorentzRepresentation_hyperboloidPoint
    (g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) (p : Hyperbolic.UpperHalfSpace) :
    (lorentzRepresentation g).1 (hyperboloidPoint p) = hyperboloidPoint (g p) :=
  (existsUnique_lorentz g).choose_spec.1 p

/-- Only the Lorentz transformation of an isometry extends it. -/
theorem eq_lorentzRepresentation {g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
    {A : MinkowskiSpace.orthogonalGroup 4}
    (h : ∀ p, A.1 (hyperboloidPoint p) = hyperboloidPoint (g p)) : A = lorentzRepresentation g :=
  (existsUnique_lorentz g).choose_spec.2 A h

/-- The Lorentz representation is faithful. -/
theorem lorentzRepresentation_injective : Function.Injective lorentzRepresentation := by
  intro g h e
  refine IsometryEquiv.ext fun p => toHyperboloid_injective ?_
  rw [← hyperboloidPoint_eq, ← hyperboloidPoint_eq, ← lorentzRepresentation_hyperboloidPoint, e,
    lorentzRepresentation_hyperboloidPoint]

/-- The Lorentz transformations of isometries of hyperbolic space are those that preserve the
direction of time. -/
theorem mem_range_lorentzRepresentation_iff (A : MinkowskiSpace.orthogonalGroup 4) :
    A ∈ lorentzRepresentation.range ↔ 0 < A.1 ![1, 0, 0, 0] 0 := by
  rw [← hyperboloidPoint_zero_one]
  constructor
  · rintro ⟨g, rfl⟩
    rw [lorentzRepresentation_hyperboloidPoint, hyperboloidPoint_eq]
    exact toHyperboloid_zero_pos _
  · intro h
    obtain ⟨b, hb⟩ := (exists_hyperboloidPoint_eq_iff _).2 ⟨by
      rw [A.2, form_hyperboloidPoint, dist_self, Real.cosh_zero], h⟩
    rw [hyperboloidPoint_eq, hyperboloidPoint_eq] at hb
    obtain ⟨g, hg⟩ := exists_isometryEquiv_toHyperboloid A.1 (fun x y => by
      have := A.2 x y
      rw [form_eq, form_eq] at this
      linarith) hb.symm
    refine ⟨g, (eq_lorentzRepresentation fun p => ?_).symm⟩
    rw [hyperboloidPoint_eq, hyperboloidPoint_eq, hg]

/-- The dilation `(z, t) ↦ (e^u z, e^u t)` is the Lorentz boost that sends `(1, 0, 0, 0)` to
`(cosh u, 0, 0, sinh u)`. -/
theorem lorentzRepresentation_dilation (u : ℝ) :
    (lorentzRepresentation (moebius (affineMatrix u 0))).1 ![1, 0, 0, 0] =
      ![Real.cosh u, 0, 0, Real.sinh u] := by
  have e : moebius (affineMatrix u 0) (mk 0 1 one_pos) = mk 0 (Real.exp u) (Real.exp_pos u) := by
    refine UpperHalfSpace.ext ?_ ?_
    · exact (affineMatrix_smul_z u 0 _).trans (by simp)
    · exact (affineMatrix_smul_t u 0 _).trans (by simp)
  rw [← hyperboloidPoint_zero_one, lorentzRepresentation_hyperboloidPoint, e, hyperboloidPoint]
  have h1 : (Real.exp u ^ 2 + 1) / (2 * Real.exp u) = Real.cosh u := by
    rw [Real.cosh_eq, Real.exp_neg]
    field_simp
  have h2 : (Real.exp u ^ 2 - 1) / (2 * Real.exp u) = Real.sinh u := by
    rw [Real.sinh_eq, Real.exp_neg]
    field_simp
  simp [h1, h2]

/-- A matrix of `SL(2, ℂ)` acts on Hermitian matrices by the Lorentz transformation of its Möbius
transformation. -/
theorem hermitianAction_hermitianMatrix (g : SL(2, ℂ)) (x : Fin 4 → ℝ) :
    hermitianAction g.1 (hermitianMatrix x) =
      hermitianMatrix ((lorentzRepresentation (moebius g)).1 x) := by
  have h : ∀ p, (hermitianMatrix.symm.toLinearMap ∘ₗ hermitianAction g.1 ∘ₗ
      hermitianMatrix.toLinearMap) (toHyperboloid p) = toHyperboloid (moebius g p) := fun p => by
    rw [← hyperboloidPoint_eq, ← hyperboloidPoint_eq, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_eq]
    exact hermitianAction_hyperboloidPoint g p
  have h' : ∀ p, (lorentzRepresentation (moebius g)).1.toLinearMap (toHyperboloid p) =
      toHyperboloid (moebius g p) := fun p => by
    rw [← hyperboloidPoint_eq, ← hyperboloidPoint_eq]
    exact lorentzRepresentation_hyperboloidPoint _ _
  exact hermitianMatrix.symm_apply_eq.1
    ((lorentzMap_eq_of_forall h x).symm.trans (lorentzMap_eq_of_forall h' x))

end Published2.LorentzModelTests

end
