/-
Symplectic subvarieties of the cotangent bundle of a complex algebraic group.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Slice

/-!
# Symplectic subvarieties of `T*G`

A closed subvariety of the cotangent bundle `T*G ≅ G × 𝔤*` is symplectic if the restriction of the
symplectic form is.  If it is stable under left translations it is a Hamiltonian variety of `G`,
such as `G × S` for an affine slice `S` of the regular coadjoint orbits.

## Main definitions

* `StatementNotions.SymplecticSubvariety G`: the symplectic subvarieties of `T*G` that are stable
  under left translations.
-/

noncomputable section

open HopfAlgebra ComplexAlgebraicGroup

namespace StatementNotions

/-- **A symplectic subvariety** of the cotangent bundle `T*G ≅ G × 𝔤*` that is stable under left
translations, as a Hamiltonian variety of `G`: a closed set of points `(g, ν)` and the functions on
it, with the bracket of the restricted symplectic form, the action of `G` by left translation of the
first factor and the restricted moment map `(g, ν) ↦ Ad*_g ν`.  The sets of points are the closed
smooth ones, stable under left translations, on whose tangent spaces the symplectic form is
nondegenerate: `StatementNotions.exists_points_eq_iff_smooth_and_nondegenerate`.

See more: standard notion (symplectic subvariety)
Convention: a closed subvariety is symplectic when each function on it has an extension with tangent Hamiltonian field; it is then smooth, and these extensions give the bracket of the restricted form. -/
structure SymplecticSubvariety (G : ComplexAlgebraicGroup) where
  /-- The points. -/
  points : Set ((G.functions →ₐ[ℂ] ℂ) × Module.Dual ℂ (PointDerivation ℂ G.functions))
  /-- They are the zeros of functions on `T*G`. -/
  isClosed : ∃ I : Set G.CotangentFunctions, points = {y | ∀ x ∈ I, cotangentEval y.1 y.2 x = 0}
  /-- The functions on the subvariety. -/
  functions : HamiltonianAlgebra fun _ : Unit ↦ G
  /-- The functions on `T*G`. -/
  cotangent : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) (fun _ : Unit ↦ G))
  /-- A function on `G × 𝔤*` as a function on `T*G`. -/
  trivialization : G.CotangentFunctions ≃ₐ[ℂ] cotangent.carrier
  isCotangentTrivialization : cotangent.IsCotangentTrivialization trivialization
  /-- The restriction of functions. -/
  restrict : cotangent.carrier →ₐ[ℂ] functions.carrier
  /-- The functions that vanish at the points are zero on the subvariety. -/
  restrict_eq_zero_iff : ∀ x, restrict (trivialization x) = 0 ↔
    ∀ y ∈ points, cotangentEval y.1 y.2 x = 0
  /-- Each function extends to one whose Hamiltonian field restricts to that of the function. -/
  exists_extension : ∀ f, ∃ a, restrict a = f ∧
    ∀ b, restrict (cotangent.poisson.bracket a b) = functions.poisson.bracket f (restrict b)
  /-- The group acts by left translations. -/
  restrict_act : ∀ g a, restrict ((cotangent.action (.inl ())).act g a) =
    (functions.action ()).act g (restrict a)
  /-- The moment map is the restriction of that of the left translations. -/
  restrict_comoment : ∀ ξ, restrict ((cotangent.action (.inl ())).comoment ξ) =
    (functions.action ()).comoment ξ

end StatementNotions
