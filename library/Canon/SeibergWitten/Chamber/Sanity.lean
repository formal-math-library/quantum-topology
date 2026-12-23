/-
Tests of the homology class of a spin-c structure, of chambers and of the limit invariant.
-/
import Canon.SeibergWitten.Chamber
import Canon.Lemmas.EulerStructure.FrameField
import Canon.Lemmas.SeibergWitten.ChernFormClosed
import Canon.Lemmas.SeibergWitten.ChernFormCurvature
import Canon.Lemmas.SeibergWitten.HalfChernIndependence
import Canon.Lemmas.SeibergWitten.HalfTurnDual
import Canon.Lemmas.SeibergWitten.HalfTurnLargePerturbation
import Canon.Lemmas.SeibergWitten.HalfTurnWall
import Canon.Lemmas.SeibergWitten.PillowClass
import Canon.Lemmas.SeibergWitten.PillowClassHalfSpace
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Canon.Lemmas.CWComplex.CircleReal
import Canon.Lemmas.Manifold.HalfTurnHomology
import Canon.Lemmas.Manifold.HalfTurnOrientation
import Canon.Lemmas.Manifold.TorusFrameHalfSpace
import Canon.Lemmas.SeibergWitten.HalfTurnPillow
import Canon.Lemmas.SeibergWitten.SphereField
import Canon.Lemmas.SingularHomology.Betti
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Manifold.Integral.Sanity
import Canon.SeibergWitten.Count.Sanity
import Canon.SeibergWitten.Invariant.Sanity
import Canon.SeibergWitten.Spinor.Sanity
import Canon.Lemmas.Manifold.PeriodDual

/-!
# Tests for chambers of perturbations and the class of a spin-c structure

* Lying in the same chamber is symmetric and transitive, a perturbation lies in the chamber of
  itself exactly when it is a restricted perturbation, and both ends of a pair in one chamber
  are restricted perturbations: an equivalence relation on the restricted perturbation space.
  A perturbation on the wall lies in no chamber.
* When the wall is an affine hyperplane of the space of closed two-forms, the situation of a
  closed manifold with first Betti number one, two closed forms lie in the same chamber exactly
  when they lie in the same open half-space: the description of the source.  Then there are at
  most two chambers, and the chamber of `η₀ + μ`, for `η₀` on the wall and `μ` off its
  direction, consists of the `η₀' + t μ` with `t > 0`: the positive chamber of the source.
* The positive chamber (`s = 1`) and the negative chamber (`s = -1`) for a form `μ` and a point
  `η₀` of the wall consist of restricted perturbations and are unions of chambers.  The positive
  chamber is one chamber, a class of the relation, and contains `η₀ + μ` when this is a
  restricted perturbation; the negative chamber is then the complement of the positive chamber
  in the restricted perturbation space, and the closed two-forms are the disjoint union of the
  negative chamber, the wall and the positive chamber.  Both are empty when the base point is a
  restricted perturbation, off the wall, or when `μ = 0`.  For `μ = -η₀` the positive chamber
  is the chamber of the zero perturbation, the chamber of small perturbations.  When the wall
  is an affine hyperplane `ℓ η = a`, the chamber of sign `s` is the open half-space of the
  closed forms `η` with `s ℓ(μ) (ℓ(η) - a) > 0`: the positive chamber is the side into which
  `μ` points, the negative chamber is the other side; they do not depend on the point of the
  wall nor on `μ` up to positive multiples, so only on the orientation; the opposite form `-μ`
  exchanges them; each chamber is open along every line of closed forms; and the line
  `t ↦ η₀' + t μ` through a point of the wall lies in the chamber of sign `s` exactly for
  `s t > 0`.
* For the spin-c structure of a field of the frame the zero perturbation lies on the wall, so it
  lies in no chamber.
* The two-form representing `c₁(det S) / 2` is half the form `n^* (area form) / 2π`.  It
  vanishes where the direction of the vector field is constant in the frame, and then the
  classes dual to it are exactly those on which every integral period vanishes: the class of a
  parallel field is zero modulo torsion.
* Where the direction of the vector field is differentiable, the form `n^* (area form) / 2π` is
  `(i / 2π) F_{A₀}` on the frame fields, for the curvature `F_{A₀}` of the base gauge field of
  the Seiberg-Witten equations (`SeibergWitten.curvature`), and the form of `c₁(det S) / 2` is
  `(i / 4π) F_{A₀}`: the normalisation and the factor one half are those of Chern-Weil theory.
* For the field of spherical coordinates on flat space, whose direction is not constant, the
  form `n^* (area form) / 2π` is the area form of the unit sphere in spherical coordinates
  divided by `2π`, and the form of `c₁(det S) / 2` is this area form divided by `4π`.
* The class `c₁(det S) / 2` is only determined modulo torsion: a representative may be changed
  by a class of finite order, and multiples of the form and of the class correspond.
* The limit invariant has at most one value, and it is a Seiberg-Witten count
  (`SeibergWitten.IsCount`) of a perturbation of every Sobolev class, hence equal to every
  count where the count does not depend on the data; it exists only on a compact
  manifold; for every metric and every closed one-form `η₁` of the class, it is the count of
  the perturbation `r ⋆η₁` itself for all large `r` for which that perturbation is suitable.
  On the empty manifold, where no perturbation is suitable, no integer is the limit invariant.
* The count in a chamber, positive or negative, has at most one value and is a Seiberg-Witten
  count, equal to the invariant where there is one.  The count in the positive chamber is the
  count of the perturbation `η₀ + μ` itself whenever `η₀` is a point of the wall and `η₀ + μ` is
  suitable; for `μ = -η₀` this is the count of the unperturbed equations.  A count exists only
  on a compact manifold and only if `η₀` lies on the wall and `η₀ + μ` off it; it depends only
  on the chamber; where the wall is an affine hyperplane through `η₀`, the count depends neither
  on the point of the wall nor on the form `μ` up to positive multiples, so only on the
  orientation, and the count in the negative chamber for `μ` is the count in the positive
  chamber for `-μ`: `sw^-` is `sw^+` for the opposite orientation; and the count in the
  positive chamber is the limit invariant when the perturbations `r ⋆η₁` which are restricted
  perturbations lie in the positive chamber for large `r`, and for every metric some form of
  the class has such multiples for arbitrarily large `r`.  On the empty manifold no integer is
  the count in a chamber.
* On the flat three-torus, a closed manifold with first Betti number three, for the spin-c
  structure of a coordinate field: the wall meets the forms with constant components in the zero
  form only, and it has codimension three, so all non-zero constant forms lie in one chamber.
  In particular a constant form and its negative lie in one chamber, although the straight
  segment joining them passes through the wall, and no constant form lies in the chamber of the
  zero form.  More generally any two restricted perturbations lie in the same chamber: the
  wall consists of the closed forms with vanishing periods, and the restricted perturbation
  space is connected, as in the source for first Betti number greater than one.  So the
  positive chamber, for a point `η₀` of the wall and a form `μ` with `η₀ + μ` off the wall, is
  the whole restricted perturbation space, the negative chamber is empty, and a constant form
  and its negative are both positive.
* Still on the flat three-torus, for every vector field whose base gauge field has a closed
  curvature form `F_{A₀} = i F` of class `L²`, any two restricted perturbations lie in the same
  chamber: the wall is the affine subspace of the closed forms with the periods of `-F`, of
  codimension three.  For the pillowcase field, whose class `c(σ)` is not zero, the wall does
  not pass through zero, and the chamber of the zero perturbation, the chamber of small
  perturbations, is the whole restricted perturbation space; it is the positive chamber for
  the form `-η₀`, for every point `η₀` of the wall.
* For the pillowcase field the form of `c₁(det S) / 2` has a positive period over a coordinate
  two-torus, so its class is not zero; and for every vector field on the flat three-torus with
  differentiable direction and closed base curvature of class `L²`, the wall is the class
  `2π c₁(det S)`: a closed form `η` is a restricted perturbation exactly when `η - 4π ω` has a
  non-zero period, `ω` being the form of `c₁(det S) / 2`.
* For the pillowcase field on the flat three-torus, whose direction has degree two on a
  coordinate two-torus, the classes dual to the form of `c₁(det S) / 2` are those which agree on
  `H¹` with twice the third coordinate circle; that circle pairs to one with the class of
  `dq₂`, so the class is not zero modulo torsion, and the zero class is not dual to the form.
* On flat space with the coordinate frame, for the spin-c structure of the field of spherical
  coordinates, the curvature of the base gauge field is not square integrable, so there is no
  wall: the restricted perturbations are all the closed two-forms of the Sobolev class, they
  make up a single chamber, and the zero perturbation lies in it.  (Flat space is not a closed
  manifold, the setting of the source: this describes the definition on a space of infinite
  volume; the closed example is the torus.)
* On a closed oriented three-manifold with a positive global frame, for the spin-c structure of
  a field of the frame, every class on which all integral periods vanish is dual to
  `c₁(det S) / 2`.  A closed example: on the flat three-torus charted over the half-space, with
  its standard orientation and the spin-c structure of a coordinate vector field, the zero class
  is dual to `c₁(det S) / 2`, and likewise for the conjugate structure.
* A closed example with a class which is not zero: on the flat three-torus charted over the
  half-space, for the spin-c structure of the pillowcase field, twice the class of the third
  coordinate circle is dual to `c₁(det S) / 2`; a closed one-form with integral periods has
  period one on that circle, so the class is not zero modulo torsion, and for the coordinate
  frame and this field the zero class is not dual to the form of `c₁(det S) / 2`.
* Conjugating the spin-c structure changes the sign of the class: the form
  `n^* (area form) / 4π` of the opposite vector field is the opposite form.
* The form `n^* (area form) / 4π` of the definition is smooth and closed: it represents a de
  Rham class.
* A class is dual to `c₁(det S) / 2` only on a compact manifold without boundary; on flat space
  charted over the half-space, which is not compact, no class is.
* The chamber invariant of a homology class (`SeibergWitten.IsChamberInvariant`) agrees with the
  limit invariant and with the count in a chamber where the spin-c structure has a
  Seiberg-Witten invariant, the common value of all counts.
* On the half-turn manifold, a closed flat three-manifold with first Betti number one, with its
  twisted orthonormal frame `e` and the spin-c structure of the field `e 0`: the wall is the
  hyperplane of the closed forms whose period, the integral of `η (e 1, e 2)` over the
  manifold, vanishes, and two perturbations lie in the same chamber exactly when both are
  closed with periods non-zero of the same sign.  So there are exactly two chambers, the two
  open half-spaces, as in the source for first Betti number one.  The forms with constant
  components `c` in the frame are closed; they lie on the wall exactly when `c 0 = 0`, two of
  them lie in one chamber exactly when `c 0` and `c' 0` are non-zero of the same sign, and a
  constant form and its negative never lie in one chamber, whereas on the three-torus they do.
  For `η₀`, `η₀'` on the wall and a closed form `μ` of non-zero period, `η₀' + t μ` lies in the
  chamber of `η₀ + μ` exactly when `t > 0`: the positive chamber of the source.  The chamber
  of sign `s` for a closed form `μ`, based at a closed form of period zero, is the open
  half-space of the closed forms whose period times the period of `μ` has the sign `s`; it is
  the same for all base points and all `μ` with periods of one sign; the opposite form `-μ`
  exchanges the positive and the negative chamber; the form `η₀ + μ` is positive, and never
  negative, exactly when the period of `μ` is not zero, and `η₀' + t μ` lies in the chamber of
  sign `s` exactly when `s t > 0`; a closed form lies in neither chamber exactly when its
  period vanishes, so the wall is a hyperplane; adding a closed form of period zero does not
  change the chamber; both chambers are open along every line of closed forms; and the form
  with constant components `c` lies in the chamber of sign `s` for the form with constant
  components `m` exactly when `s (m 0) (c 0) > 0`.
* The choices of the frame and of the vector field are harmless: on an oriented
  three-manifold, connected or not, for two positive global frames and two smooth nowhere
  vanishing fields of the same Euler structure, the forms `n^* (area form) / 4π` have the same
  integrals against all closed one-forms with integral periods, so the same homology classes
  are Poincaré dual to them.  Hence a class is dual to `c₁(det S) / 2` exactly when the form of
  EVERY positive frame and EVERY smooth field of the class `S` is Poincaré dual to it.
* The class is unique modulo torsion: two classes dual to `c₁(det S) / 2` for one spin-c
  structure have the same image under every integral class of closed one-forms, on a connected
  manifold or not.  On the flat three-torus charted over the half-space the zero class is
  therefore not dual to `c₁(det S) / 2` for the structure of the pillowcase field, twice the
  third circle is not dual to it for the structure of a coordinate field, and the two
  structures differ.
* The perturbation `r ⋆η₁` of the limit invariant: for a metric with a positively oriented
  orthonormal frame `e` its value on `(e (i + 1), e (i + 2))` is `r η₁ (e i)`.  On the half-turn
  manifold, for the one-form `dx₀` dual to the field `e 0`, it is `r ⋆dx₀ = r θ¹ ∧ θ²`; a
  perturbation lies in the chamber of `r ⋆η₁` exactly when its period has the sign of `r` times
  the integral of `η₁ (e 0)`; so the large perturbations `r ⋆dx₀`, `r > 0`, lie in the chamber
  of the forms of positive period, and `r ⋆dx₀` lies in the chamber of sign `s` for the form
  with constant components `m` exactly when `s (m 0) r > 0`: in the positive chamber for the
  orientation of `⋆dx₀`.
* The sign of the large perturbation: on the line where Clifford multiplication by `η₁ / |η₁|`
  is `-i` the spinor of squared norm `4 r t` balances `r ⋆η₁` in the curvature equation.
-/

namespace SeibergWitten

open IsHalfChernClass (halfChernForm)

open scoped Manifold ContDiff
open Set Module Manifold

universe u

section Form

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The form of `c₁(det S) / 2` is half the form `n^* (area form) / 2π` of `c₁(det S)`. -/
theorem halfChernForm_eq_smul (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M) :
    halfChernForm he u x = (2 : ℝ)⁻¹ • detChernForm he u x :=
  rfl

/-- Value: where the direction of `u` in the frame does not depend on the point, the two-form
`n^* (area form) / 2π` vanishes. -/
theorem detChernForm_eq_zero_of_direction_eq (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (v : Fin 3 → ℝ) (hv : ∀ y, direction he u y = v) :
    detChernForm he u = 0 := by
  funext x
  have h0 : ∀ j : Fin 3, mfderiv I 𝓘(ℝ) (fun y => direction he u y j) x = 0 := by
    intro j
    have : (fun y => direction he u y j) = fun _ => v j := by
      funext y
      rw [hv y]
    rw [this]
    exact mfderiv_const
  unfold detChernForm
  have h1 : ∀ i : Fin 3, wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
        (show E →L[ℝ] ℝ from mfderiv I 𝓘(ℝ) (fun y => direction he u y (i + 1)) x))
      (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
        (show E →L[ℝ] ℝ from mfderiv I 𝓘(ℝ) (fun y => direction he u y (i + 2)) x)) = 0 := by
    intro i
    have h2 : (show E →L[ℝ] ℝ from mfderiv I 𝓘(ℝ) (fun y => direction he u y (i + 2)) x) = 0 :=
      h0 (i + 2)
    have h4 : ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (0 : E →L[ℝ] ℝ) = 0 :=
      norm_eq_zero.mp (by rw [ContinuousAlternatingMap.norm_ofSubsingleton, norm_zero])
    rw [h2, h4]
    have h3 := wedgeOneAt_smul_right (E := E) (k := 1) (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
        (show E →L[ℝ] ℝ from mfderiv I 𝓘(ℝ) (fun y => direction he u y (i + 1)) x)) (0 : ℝ)
      (0 : E [⋀^Fin 1]→L[ℝ] ℝ)
    rw [zero_smul, zero_smul] at h3
    exact h3
  show (2 * Real.pi)⁻¹ • ∑ i : Fin 3, direction he u x i • _ = (0 : E [⋀^Fin 2]→L[ℝ] ℝ)
  simp only [h1, smul_zero, Finset.sum_const_zero]

/-- Value: where the direction of `u` in the frame does not depend on the point, the two-form
`n^* (area form) / 4π` vanishes. -/
theorem halfChernForm_eq_zero_of_direction_eq (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (v : Fin 3 → ℝ) (hv : ∀ y, direction he u y = v) :
    halfChernForm he u = 0 := by
  funext x
  rw [halfChernForm_eq_smul, detChernForm_eq_zero_of_direction_eq he u v hv]
  exact smul_zero _

/-- **The normalisation of the form of `c₁(det S)`.**  Where the direction of the vector field
`u` is differentiable, the value of the two-form `n^* (area form) / 2π` on the frame fields
`e i, e j` is `-1 / 2π` times `SeibergWitten.curvature he u x 0 0 i j`, the curvature of the
base gauge field `A₀` of the Seiberg-Witten equations divided by `i`: the form is
`(i / 2π) F_{A₀}`, which represents the first Chern class of the determinant line bundle in
Chern-Weil theory. -/
theorem detChernForm_apply_frame_eq_curvature (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M)
    (hd : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) x) (i j : Fin 3) :
    detChernForm he u x ![e i x, e j x] = -(2 * Real.pi)⁻¹ * curvature he u x 0 0 i j :=
  detChernForm_apply_frame he u x hd i j

/-- **The factor one half.**  Where the direction of the vector field `u` is differentiable, the
value of the two-form of `c₁(det S) / 2` on the frame fields `e i, e j` is `-1 / 4π` times the
curvature of the base gauge field `A₀` divided by `i`: the form is `(i / 4π) F_{A₀}`, half the
form `(i / 2π) F_{A₀}` of the first Chern class of the determinant line bundle. -/
theorem halfChernForm_apply_frame_eq_curvature (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M)
    (hd : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) (direction he u) x) (i j : Fin 3) :
    halfChernForm he u x ![e i x, e j x] = -(4 * Real.pi)⁻¹ * curvature he u x 0 0 i j :=
  halfChernForm_apply_frame he u x hd i j

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]

/-- Two perturbations lie in the same chamber if the straight segment joining them consists of
restricted perturbations: a polygonal path with one segment. -/
theorem chamber.SameComponent.of_segment {he : IsLocalFrameOn I E ∞ e univ}
    {u : (x : M) → TangentSpace I x} {k : ℕ}
    {η η' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • η + s • η' ∈ restrictedPerturbations he u k) :
    chamber.SameComponent he u k η η' :=
  Relation.TransGen.single h

/-- Lying in the same chamber is transitive: polygonal paths are composed. -/
theorem chamber.SameComponent.trans {he : IsLocalFrameOn I E ∞ e univ}
    {u : (x : M) → TangentSpace I x} {k : ℕ}
    {η η' η'' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (h : chamber.SameComponent he u k η η') (h' : chamber.SameComponent he u k η' η'') :
    chamber.SameComponent he u k η η'' :=
  Relation.TransGen.trans h h'

/-- Lying in the same chamber is symmetric: a polygonal path is run backwards. -/
theorem chamber.SameComponent.symm {he : IsLocalFrameOn I E ∞ e univ}
    {u : (x : M) → TangentSpace I x} {k : ℕ}
    {η η' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (h : chamber.SameComponent he u k η η') : chamber.SameComponent he u k η' η := by
  have hrev : ∀ a b : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • a + s • b ∈ restrictedPerturbations he u k) →
      ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • b + s • a ∈ restrictedPerturbations he u k := by
    intro a b hab s hs
    have h1 := hab (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h2 : (1 - (1 - s)) • a + (1 - s) • b = (1 - s) • b + s • a := by
      rw [sub_sub_cancel, add_comm]
    rwa [h2] at h1
  have h' : Relation.TransGen (fun η₁ η₂ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ =>
      ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • η₁ + s • η₂ ∈ restrictedPerturbations he u k) η η' := h
  clear h
  induction h' with
  | single h1 => exact Relation.TransGen.single (hrev _ _ h1)
  | tail _ h1 ih => exact Relation.TransGen.head (hrev _ _ h1) ih

/-- The first of two perturbations in one chamber is a restricted perturbation. -/
theorem chamber.SameComponent.left_mem {he : IsLocalFrameOn I E ∞ e univ}
    {u : (x : M) → TangentSpace I x} {k : ℕ}
    {η η' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (h : chamber.SameComponent he u k η η') :
    η ∈ restrictedPerturbations he u k := by
  obtain ⟨b, hab, -⟩ := Relation.TransGen.head'_iff.mp h
  have h0 := hab 0 ⟨le_refl 0, zero_le_one⟩
  rwa [sub_zero, one_smul, zero_smul, add_zero] at h0

/-- The second of two perturbations in one chamber is a restricted perturbation. -/
theorem chamber.SameComponent.right_mem {he : IsLocalFrameOn I E ∞ e univ}
    {u : (x : M) → TangentSpace I x} {k : ℕ}
    {η η' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (h : chamber.SameComponent he u k η η') :
    η' ∈ restrictedPerturbations he u k :=
  h.symm.left_mem

/-- A perturbation lies in the chamber of itself exactly when it is a restricted perturbation:
with symmetry and transitivity, lying in the same chamber is an equivalence relation on the
restricted perturbation space, and its classes are the chambers. -/
theorem sameComponent_self_iff (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (k : ℕ) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    chamber.SameComponent he u k η η ↔ η ∈ restrictedPerturbations he u k := by
  refine ⟨fun h => h.left_mem, fun h => chamber.SameComponent.of_segment fun s _ => ?_⟩
  rwa [← add_smul, sub_add_cancel, one_smul]

/-- A perturbation on the wall, or which is not a closed form of the Sobolev class, lies in the
chamber of no perturbation. -/
theorem not_sameComponent_of_notMem (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (k : ℕ)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (hη : η ∉ restrictedPerturbations he u k)
    (η' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) : ¬ chamber.SameComponent he u k η η' :=
  fun h => hη h.left_mem

/-- The description of the source by half-spaces.  Suppose that the wall is an affine hyperplane
of the space of closed two-forms of the Sobolev class: there are a linear form `ℓ` and a real
number `a` such that such a form is a restricted perturbation exactly when `ℓ η ≠ a`; this is
the situation of a closed manifold with first Betti number one.  Then two closed two-forms lie
in the same chamber exactly when `ℓ η - a` and `ℓ η' - a` are non-zero of the same sign: the
relation is lying in the same one of the two open half-spaces bounded by the wall. -/
theorem sameComponent_iff_of_wall_eq_hyperplane (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (k : ℕ)
    (ℓ : ((x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] ℝ) (a : ℝ)
    (hwall : ∀ η ∈ closedTwoForms he k, η ∈ restrictedPerturbations he u k ↔ ℓ η ≠ a)
    {η η' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : η ∈ closedTwoForms he k) (hη' : η' ∈ closedTwoForms he k) :
    chamber.SameComponent he u k η η' ↔ 0 < (ℓ η - a) * (ℓ η' - a) := by
  have hval : ∀ (b c : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (s : ℝ),
      ℓ ((1 - s) • b + s • c) - a = (1 - s) * (ℓ b - a) + s * (ℓ c - a) := by
    intro b c s
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hmem : ∀ b c : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ, b ∈ closedTwoForms he k →
      c ∈ closedTwoForms he k → ∀ s : ℝ, (1 - s) • b + s • c ∈ closedTwoForms he k :=
    fun b c hb hc s =>
      add_mem_closedTwoForms (smul_mem_closedTwoForms _ hb) (smul_mem_closedTwoForms _ hc)
  -- one segment in the restricted perturbation space: its ends lie on the same side
  have hstep : ∀ b c : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • b + s • c ∈ restrictedPerturbations he u k) →
      0 < (ℓ b - a) * (ℓ c - a) := by
    intro b c h
    have hb0 := h 0 ⟨le_refl 0, zero_le_one⟩
    rw [sub_zero, one_smul, zero_smul, add_zero] at hb0
    have hc0 := h 1 ⟨zero_le_one, le_refl 1⟩
    rw [sub_self, zero_smul, one_smul, zero_add] at hc0
    have hb : b ∈ closedTwoForms he k := hb0.1
    have hc : c ∈ closedTwoForms he k := hc0.1
    have hp : ℓ b - a ≠ 0 := sub_ne_zero.mpr ((hwall b hb).mp hb0)
    have hq : ℓ c - a ≠ 0 := sub_ne_zero.mpr ((hwall c hc).mp hc0)
    by_contra hneg
    have hlt : (ℓ b - a) * (ℓ c - a) < 0 :=
      lt_of_le_of_ne (not_lt.mp hneg) (mul_ne_zero hp hq)
    have hd : ℓ b - a - (ℓ c - a) ≠ 0 := by
      intro h0
      have h1 : ℓ b - a = ℓ c - a := sub_eq_zero.mp h0
      rw [h1] at hlt
      exact absurd hlt (not_lt.mpr (mul_self_nonneg _))
    have hs : (ℓ b - a) / (ℓ b - a - (ℓ c - a)) ∈ Icc (0 : ℝ) 1 := by
      rcases mul_neg_iff.mp hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h3 : 0 < ℓ b - a - (ℓ c - a) := by linarith
        exact ⟨div_nonneg h1.le h3.le, (div_le_one h3).mpr (by linarith)⟩
      · have h3 : ℓ b - a - (ℓ c - a) < 0 := by linarith
        exact ⟨div_nonneg_of_nonpos h1.le h3.le, (div_le_one_of_neg h3).mpr (by linarith)⟩
    have h4 := (hwall _ (hmem b c hb hc _)).mp (h _ hs)
    apply h4
    have h5 := hval b c ((ℓ b - a) / (ℓ b - a - (ℓ c - a)))
    have h6 : (1 - (ℓ b - a) / (ℓ b - a - (ℓ c - a))) * (ℓ b - a) +
        (ℓ b - a) / (ℓ b - a - (ℓ c - a)) * (ℓ c - a) = 0 := by
      field_simp
      ring
    rw [h6] at h5
    exact sub_eq_zero.mp h5
  constructor
  · intro h
    have h' : Relation.TransGen (fun η₁ η₂ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ =>
        ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • η₁ + s • η₂ ∈ restrictedPerturbations he u k) η η' := h
    clear h hη'
    induction h' with
    | single h1 => exact hstep _ _ h1
    | @tail b c _ h1 ih =>
      have h2 := hstep b c h1
      have hq : ℓ b - a ≠ 0 := fun h0 => by rw [h0, zero_mul] at h2; exact lt_irrefl 0 h2
      have h3 : 0 < (ℓ η - a) * (ℓ c - a) * (ℓ b - a) ^ 2 := by
        have h4 := mul_pos ih h2
        have h5 : (ℓ η - a) * (ℓ c - a) * (ℓ b - a) ^ 2 =
            (ℓ η - a) * (ℓ b - a) * ((ℓ b - a) * (ℓ c - a)) := by ring
        rwa [h5]
      exact pos_of_mul_pos_left h3 (sq_nonneg _)
  · intro h
    refine chamber.SameComponent.of_segment fun s hs =>
      (hwall _ (hmem η η' hη hη' s)).mpr fun h0 => ?_
    have h1 := hval η η' s
    rw [h0, sub_self] at h1
    rcases mul_pos_iff.mp h with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · rcases eq_or_lt_of_le hs.1 with h2 | h2
      · rw [← h2] at h1
        linarith
      · nlinarith [hs.2, mul_nonneg (sub_nonneg.mpr hs.2) hp.le, mul_pos h2 hq]
    · rcases eq_or_lt_of_le hs.1 with h2 | h2
      · rw [← h2] at h1
        linarith
      · nlinarith [hs.2, mul_nonneg (sub_nonneg.mpr hs.2) (neg_pos.mpr hp).le,
          mul_pos h2 (neg_pos.mpr hq)]

/-- Exactly two chambers.  When the wall is an affine hyperplane, as on a closed manifold with
first Betti number one, of any three restricted perturbations two lie in the same chamber: there
are at most two chambers, the two open half-spaces. -/
theorem sameComponent_or_of_wall_eq_hyperplane (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (k : ℕ)
    (ℓ : ((x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] ℝ) (a : ℝ)
    (hwall : ∀ η ∈ closedTwoForms he k, η ∈ restrictedPerturbations he u k ↔ ℓ η ≠ a)
    {η η' η'' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : η ∈ restrictedPerturbations he u k) (hη' : η' ∈ restrictedPerturbations he u k)
    (hη'' : η'' ∈ restrictedPerturbations he u k) :
    chamber.SameComponent he u k η η' ∨ chamber.SameComponent he u k η η'' ∨
      chamber.SameComponent he u k η' η'' := by
  rw [sameComponent_iff_of_wall_eq_hyperplane he u k ℓ a hwall hη.1 hη'.1,
    sameComponent_iff_of_wall_eq_hyperplane he u k ℓ a hwall hη.1 hη''.1,
    sameComponent_iff_of_wall_eq_hyperplane he u k ℓ a hwall hη'.1 hη''.1]
  have hp : ℓ η - a ≠ 0 := sub_ne_zero.mpr ((hwall η hη.1).mp hη)
  have hq : ℓ η' - a ≠ 0 := sub_ne_zero.mpr ((hwall η' hη'.1).mp hη')
  have hr : ℓ η'' - a ≠ 0 := sub_ne_zero.mpr ((hwall η'' hη''.1).mp hη'')
  by_contra hcon
  rw [not_or, not_or] at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  have h1' : (ℓ η - a) * (ℓ η' - a) < 0 := lt_of_le_of_ne (not_lt.mp h1) (mul_ne_zero hp hq)
  have h2' : (ℓ η - a) * (ℓ η'' - a) < 0 := lt_of_le_of_ne (not_lt.mp h2) (mul_ne_zero hp hr)
  have h4 : 0 < (ℓ η' - a) * (ℓ η'' - a) * (ℓ η - a) ^ 2 := by
    have h5 := mul_pos_of_neg_of_neg h1' h2'
    have h6 : (ℓ η' - a) * (ℓ η'' - a) * (ℓ η - a) ^ 2 =
        (ℓ η - a) * (ℓ η' - a) * ((ℓ η - a) * (ℓ η'' - a)) := by ring
    rwa [h6]
  exact h3 (pos_of_mul_pos_left h4 (sq_nonneg _))

/-- The positive chamber of the source.  Let the wall be the affine hyperplane `ℓ η = a`, let
`η₀` and `η₀'` lie on the wall and let `μ` be a closed two-form with `ℓ μ ≠ 0`, which orients
the second cohomology.  Then `η₀' + t μ` lies in the chamber of `η₀ + μ` exactly when `t > 0`:
the chamber of `η₀ + μ` does not depend on the point `η₀` of the wall, and replacing `μ` by a
positive multiple does not change it, while a negative multiple gives the other chamber. -/
theorem sameComponent_add_smul_iff_of_wall_eq_hyperplane (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (k : ℕ)
    (ℓ : ((x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] ℝ) (a : ℝ)
    (hwall : ∀ η ∈ closedTwoForms he k, η ∈ restrictedPerturbations he u k ↔ ℓ η ≠ a)
    {η₀ η₀' μ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη₀ : η₀ ∈ closedTwoForms he k) (hη₀' : η₀' ∈ closedTwoForms he k)
    (hμ : μ ∈ closedTwoForms he k) (h₀ : ℓ η₀ = a) (h₀' : ℓ η₀' = a) (hℓ : ℓ μ ≠ 0) (t : ℝ) :
    chamber.SameComponent he u k (η₀ + μ) (η₀' + t • μ) ↔ 0 < t := by
  rw [sameComponent_iff_of_wall_eq_hyperplane he u k ℓ a hwall (add_mem_closedTwoForms hη₀ hμ)
    (add_mem_closedTwoForms hη₀' (smul_mem_closedTwoForms t hμ)), map_add, map_add, map_smul,
    h₀, h₀', smul_eq_mul, add_sub_cancel_left, add_sub_cancel_left]
  have h1 : ℓ μ * (t * ℓ μ) = t * ℓ μ ^ 2 := by ring
  rw [h1]
  have h2 : 0 < ℓ μ ^ 2 := by positivity
  exact ⟨fun h => pos_of_mul_pos_left h h2.le, fun h => mul_pos h h2⟩

/-- Both chambers consist of restricted perturbations: no point of the wall, and no form which is
not closed of the Sobolev class, lies in the positive or in the negative chamber. -/
theorem chamber_subset (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (k : ℕ)
    (μ η₀ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (s : ℤˣ) :
    chamber he u k μ η₀ s ⊆ restrictedPerturbations he u k :=
  fun _ h => h.2.2.2.1

/-- The positive chamber is a chamber: given one of its points `η`, a perturbation `η'` belongs
to it exactly when `η` and `η'` lie in the same chamber.  So it is one class of the relation
`SeibergWitten.chamber.SameComponent`, a component of the restricted perturbation space. -/
theorem mem_chamber_one_iff_sameComponent {he : IsLocalFrameOn I E ∞ e univ}
    {u : (x : M) → TangentSpace I x} {k : ℕ}
    {μ η₀ η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : η ∈ chamber he u k μ η₀ 1)
    (η' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    η' ∈ chamber he u k μ η₀ 1 ↔ chamber.SameComponent he u k η η' := by
  obtain ⟨h₀, h₀', hμ, -, h⟩ := hη
  have h1 : chamber.SameComponent he u k (η₀ + μ) η := h.2 rfl
  exact ⟨fun h' => h1.symm.trans (h'.2.2.2.2.2 rfl),
    fun h' => ⟨h₀, h₀', hμ, h'.right_mem, fun _ => rfl, fun _ => h1.trans h'⟩⟩

/-- Each chamber is a union of components: of two perturbations in the same chamber, one lies
in the chamber of sign `s` exactly when the other does. -/
theorem chamber.SameComponent.mem_chamber_iff {he : IsLocalFrameOn I E ∞ e univ}
    {u : (x : M) → TangentSpace I x} {k : ℕ}
    {μ η₀ η η' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (h : chamber.SameComponent he u k η η') (s : ℤˣ) :
    η ∈ chamber he u k μ η₀ s ↔ η' ∈ chamber he u k μ η₀ s := by
  constructor
  · rintro ⟨h₀, h₀', hμ, -, h1⟩
    exact ⟨h₀, h₀', hμ, h.right_mem, fun h2 => h1.1 (h2.trans h.symm), fun h2 => (h1.2 h2).trans h⟩
  · rintro ⟨h₀, h₀', hμ, -, h1⟩
    exact ⟨h₀, h₀', hμ, h.left_mem, fun h2 => h1.1 (h2.trans h), fun h2 => (h1.2 h2).trans h.symm⟩

/-- The positive chamber contains `η₀ + μ`, when `η₀` is a point of the wall and `η₀ + μ` is a
restricted perturbation. -/
theorem add_mem_chamber_one {he : IsLocalFrameOn I E ∞ e univ}
    {u : (x : M) → TangentSpace I x} {k : ℕ}
    {μ η₀ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (h₀ : η₀ ∈ closedTwoForms he k) (h₀' : η₀ ∉ restrictedPerturbations he u k)
    (h : η₀ + μ ∈ restrictedPerturbations he u k) : η₀ + μ ∈ chamber he u k μ η₀ 1 :=
  ⟨h₀, h₀', h, h, fun _ => rfl, fun _ => (sameComponent_self_iff he u k _).2 h⟩

/-- **The decomposition of the source.**  For a point `η₀` of the wall and a form `μ` with
`η₀ + μ` off the wall, the negative chamber is the complement of the positive chamber in the
restricted perturbation space: the closed two-forms are the disjoint union of the negative
chamber, the wall and the positive chamber. -/
theorem chamber_neg_one_eq_diff {he : IsLocalFrameOn I E ∞ e univ}
    {u : (x : M) → TangentSpace I x} {k : ℕ}
    {μ η₀ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (h₀ : η₀ ∈ closedTwoForms he k) (h₀' : η₀ ∉ restrictedPerturbations he u k)
    (h : η₀ + μ ∈ restrictedPerturbations he u k) :
    chamber he u k μ η₀ (-1) = restrictedPerturbations he u k \ chamber he u k μ η₀ 1 := by
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  ext η
  constructor
  · rintro ⟨-, -, -, hη, h1⟩
    exact ⟨hη, fun h2 => hne (h1.1 (h2.2.2.2.2.2 rfl))⟩
  · rintro ⟨hη, h1⟩
    exact ⟨h₀, h₀', h, hη, fun h2 => (h1 ⟨h₀, h₀', h, hη, fun _ => rfl, fun _ => h2⟩).elim,
      fun h2 => (hne h2).elim⟩

/-- **The decomposition `Z²_k = P^-_k ∪ W_k ∪ P^+_k` of the source.**  For a point `η₀` of the
wall and a form `μ` with `η₀ + μ` off the wall, the closed two-forms of the Sobolev class are
the union of the negative chamber, the wall and the positive chamber, and these three sets are
pairwise disjoint. -/
theorem closedTwoForms_eq_chamber_union {he : IsLocalFrameOn I E ∞ e univ}
    {u : (x : M) → TangentSpace I x} {k : ℕ}
    {μ η₀ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (h₀ : η₀ ∈ closedTwoForms he k) (h₀' : η₀ ∉ restrictedPerturbations he u k)
    (h : η₀ + μ ∈ restrictedPerturbations he u k) :
    closedTwoForms he k = chamber he u k μ η₀ (-1) ∪
        (closedTwoForms he k \ restrictedPerturbations he u k) ∪ chamber he u k μ η₀ 1 ∧
      Disjoint (chamber he u k μ η₀ (-1)) (chamber he u k μ η₀ 1) ∧
      Disjoint (chamber he u k μ η₀ (-1))
        (closedTwoForms he k \ restrictedPerturbations he u k) ∧
      Disjoint (chamber he u k μ η₀ 1) (closedTwoForms he k \ restrictedPerturbations he u k) := by
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext η
    constructor
    · intro hη
      by_cases hP : η ∈ restrictedPerturbations he u k
      · by_cases hs : chamber.SameComponent he u k (η₀ + μ) η
        · exact Or.inr ⟨h₀, h₀', h, hP, fun _ => rfl, fun _ => hs⟩
        · exact Or.inl (Or.inl ⟨h₀, h₀', h, hP, fun h2 => (hs h2).elim, fun h2 => (hne h2).elim⟩)
      · exact Or.inl (Or.inr ⟨hη, hP⟩)
    · rintro ((hη | hη) | hη)
      · exact hη.2.2.2.1.1
      · exact hη.1
      · exact hη.2.2.2.1.1
  · exact Set.disjoint_left.mpr fun η h1 h2 => hne (h1.2.2.2.2.1 (h2.2.2.2.2.2 rfl))
  · exact Set.disjoint_left.mpr fun η h1 h2 => h2.2 h1.2.2.2.1
  · exact Set.disjoint_left.mpr fun η h1 h2 => h2.2 h1.2.2.2.1

/-- The base point must lie on the wall: for a restricted perturbation `η₀` both chambers based
at `η₀` are empty, whatever the form `μ`. -/
theorem chamber_eq_empty_of_mem (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (k : ℕ)
    (μ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    {η₀ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (h₀ : η₀ ∈ restrictedPerturbations he u k) (s : ℤˣ) : chamber he u k μ η₀ s = ∅ := by
  ext η
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨-, h₀', -⟩
  exact h₀' h₀

/-- The zero form induces no orientation of the second cohomology: both its chambers are empty,
since `η₀ + 0` lies on the wall with `η₀`. -/
theorem chamber_zero (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (k : ℕ)
    (η₀ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (s : ℤˣ) :
    chamber he u k 0 η₀ s = ∅ := by
  ext η
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨-, h₀', h, -⟩
  rw [add_zero] at h
  exact h₀' h

/-- **The chamber of small perturbations.**  For a point `η₀` of the wall, the positive chamber
for the form `-η₀` is the component which contains `η₀ + (-η₀) = 0`: a perturbation belongs to
it exactly when it lies in the same chamber as the zero perturbation. -/
theorem mem_chamber_neg_iff (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (k : ℕ)
    {η₀ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (h₀ : η₀ ∈ closedTwoForms he k) (h₀' : η₀ ∉ restrictedPerturbations he u k)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    η ∈ chamber he u k (-η₀) η₀ 1 ↔ chamber.SameComponent he u k 0 η := by
  have h0 : η₀ + -η₀ = 0 := add_neg_cancel η₀
  constructor
  · rintro ⟨-, -, -, -, h⟩
    have h1 := h.2 rfl
    rwa [h0] at h1
  · intro h
    refine ⟨h₀, h₀', ?_, h.right_mem, fun _ => rfl, fun _ => ?_⟩
    · rw [h0]
      exact h.left_mem
    · rw [h0]
      exact h

/-- **The chambers of the source as open half-spaces.**  Let the wall be the affine hyperplane
`ℓ η = a` of the space of closed two-forms of the Sobolev class, as on a closed manifold with
first Betti number one, let `η₀` be a point of the wall and let `μ` be a closed two-form.  Then
the chamber of sign `s` is the set of the closed two-forms `η` for which `s ℓ μ (ℓ η - a)` is
positive: the positive chamber is the side of the wall into which `μ` points and the negative
chamber is the other side, the source's `P^± = η₀ + {η | ± (η, μ) > 0}`. -/
theorem mem_chamber_iff_of_wall_eq_hyperplane (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (k : ℕ)
    (ℓ : ((x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] ℝ) (a : ℝ)
    (hwall : ∀ η ∈ closedTwoForms he k, η ∈ restrictedPerturbations he u k ↔ ℓ η ≠ a)
    {η₀ μ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη₀ : η₀ ∈ closedTwoForms he k) (h₀ : ℓ η₀ = a) (hμ : μ ∈ closedTwoForms he k)
    (s : ℤˣ) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    η ∈ chamber he u k μ η₀ s ↔
      η ∈ closedTwoForms he k ∧ 0 < ((s : ℤ) : ℝ) * (ℓ μ * (ℓ η - a)) := by
  have hη₀μ := add_mem_closedTwoForms hη₀ hμ
  have hwall₀ : η₀ ∉ restrictedPerturbations he u k := fun hmem => (hwall η₀ hη₀).1 hmem h₀
  have hμiff : η₀ + μ ∈ restrictedPerturbations he u k ↔ ℓ μ ≠ 0 := by
    rw [hwall _ hη₀μ, map_add, h₀]
    exact ⟨fun h h0 => h (by rw [h0, add_zero]), fun h h0 => h (by linarith)⟩
  have hsame : ∀ hη : η ∈ closedTwoForms he k,
      chamber.SameComponent he u k (η₀ + μ) η ↔ 0 < ℓ μ * (ℓ η - a) := by
    intro hη
    rw [sameComponent_iff_of_wall_eq_hyperplane he u k ℓ a hwall hη₀μ hη, map_add, h₀,
      add_sub_cancel_left]
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp only [Units.val_one, Int.cast_one, one_mul]
    constructor
    · rintro ⟨-, -, -, hη, h⟩
      exact ⟨hη.1, (hsame hη.1).1 (h.2 rfl)⟩
    · rintro ⟨hη, h⟩
      have hμ0 : ℓ μ ≠ 0 := fun h0 => by rw [h0, zero_mul] at h; exact lt_irrefl 0 h
      have hη0 : ℓ η ≠ a := fun h0 => by rw [h0, sub_self, mul_zero] at h; exact lt_irrefl 0 h
      exact ⟨hη₀, hwall₀, hμiff.2 hμ0, (hwall η hη).2 hη0, fun _ => rfl, fun _ => (hsame hη).2 h⟩
  · have hne : (-1 : ℤˣ) ≠ 1 := by decide
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
      Left.neg_pos_iff]
    constructor
    · rintro ⟨-, -, h1, hη, h⟩
      have hμ0 := hμiff.1 h1
      have hη0 : ℓ η - a ≠ 0 := sub_ne_zero.mpr ((hwall η hη.1).1 hη)
      have hnot : ¬ 0 < ℓ μ * (ℓ η - a) := fun h2 => hne (h.1 ((hsame hη.1).2 h2))
      exact ⟨hη.1, lt_of_le_of_ne (not_lt.mp hnot) (mul_ne_zero hμ0 hη0)⟩
    · rintro ⟨hη, h⟩
      have hμ0 : ℓ μ ≠ 0 := fun h0 => by rw [h0, zero_mul] at h; exact lt_irrefl 0 h
      have hη0 : ℓ η ≠ a := fun h0 => by rw [h0, sub_self, mul_zero] at h; exact lt_irrefl 0 h
      exact ⟨hη₀, hwall₀, hμiff.2 hμ0, (hwall η hη).2 hη0,
        fun h2 => (lt_asymm h ((hsame hη).1 h2)).elim, fun h2 => (hne h2).elim⟩

/-- **The chambers depend only on the orientation.**  When the wall is an affine hyperplane
`ℓ η = a`, as on a closed manifold with first Betti number one, the positive chamber, and the
negative one, is the same for any two points `η₀`, `η₀'` of the wall and any two closed forms
`μ`, `μ'` such that `ℓ μ'` is a positive multiple of `ℓ μ`: the choices of the point of the wall
and of the form inducing the orientation are harmless, as in the source. -/
theorem chamber_eq_of_wall_eq_hyperplane (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (k : ℕ)
    (ℓ : ((x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] ℝ) (a : ℝ)
    (hwall : ∀ η ∈ closedTwoForms he k, η ∈ restrictedPerturbations he u k ↔ ℓ η ≠ a)
    {η₀ η₀' μ μ' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη₀ : η₀ ∈ closedTwoForms he k) (h₀ : ℓ η₀ = a)
    (hη₀' : η₀' ∈ closedTwoForms he k) (h₀' : ℓ η₀' = a)
    (hμ : μ ∈ closedTwoForms he k) (hμ' : μ' ∈ closedTwoForms he k)
    {t : ℝ} (ht : 0 < t) (h : ℓ μ' = t * ℓ μ) (s : ℤˣ) :
    chamber he u k μ' η₀' s = chamber he u k μ η₀ s := by
  ext η
  rw [mem_chamber_iff_of_wall_eq_hyperplane he u k ℓ a hwall hη₀' h₀' hμ',
    mem_chamber_iff_of_wall_eq_hyperplane he u k ℓ a hwall hη₀ h₀ hμ, h]
  have h1 : ((s : ℤ) : ℝ) * (t * ℓ μ * (ℓ η - a)) = t * (((s : ℤ) : ℝ) * (ℓ μ * (ℓ η - a))) := by
    ring
  rw [h1]
  exact and_congr_right fun _ => ⟨fun h => pos_of_mul_pos_right h ht.le, fun h => mul_pos ht h⟩

/-- **The opposite orientation exchanges the chambers.**  When the wall is an affine hyperplane
`ℓ η = a` with a point `η₀`, as on a closed manifold with first Betti number one, the chamber of
sign `s` for the form `-μ` is the chamber of sign `-s` for `μ`: the negative chamber is the
positive chamber for the opposite orientation. -/
theorem chamber_neg_of_wall_eq_hyperplane
    (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (k : ℕ)
    (ℓ : ((x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] ℝ) (a : ℝ)
    (hwall : ∀ η ∈ closedTwoForms he k, η ∈ restrictedPerturbations he u k ↔ ℓ η ≠ a)
    {η₀ μ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη₀ : η₀ ∈ closedTwoForms he k) (h₀ : ℓ η₀ = a) (hμ : μ ∈ closedTwoForms he k)
    (s : ℤˣ) : chamber he u k (-μ) η₀ s = chamber he u k μ η₀ (-s) := by
  have hμ' : -μ ∈ closedTwoForms he k := by
    have h := smul_mem_closedTwoForms (-1 : ℝ) hμ
    have h1 : (-1 : ℝ) • μ = -μ := neg_one_smul ℝ μ
    rwa [h1] at h
  ext η
  rw [mem_chamber_iff_of_wall_eq_hyperplane he u k ℓ a hwall hη₀ h₀ hμ',
    mem_chamber_iff_of_wall_eq_hyperplane he u k ℓ a hwall hη₀ h₀ hμ, map_neg, Units.val_neg,
    Int.cast_neg]
  have h1 : ((s : ℤ) : ℝ) * (-ℓ μ * (ℓ η - a)) = -((s : ℤ) : ℝ) * (ℓ μ * (ℓ η - a)) := by ring
  rw [h1]

/-- **The chambers are open.**  When the wall is an affine hyperplane `ℓ η = a` with a point
`η₀`, as on a closed manifold with first Betti number one, each chamber is open along every
line of closed two-forms: for a perturbation `η` of the chamber of sign `s` and a closed
two-form `ζ` of the Sobolev class, the perturbations `η + t ζ` with `|t|` small stay in that
chamber.  (The source's `P^±` are open subsets of the space of closed forms.) -/
theorem exists_pos_forall_add_smul_mem_chamber_of_wall_eq_hyperplane
    (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (k : ℕ)
    (ℓ : ((x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] ℝ) (a : ℝ)
    (hwall : ∀ η ∈ closedTwoForms he k, η ∈ restrictedPerturbations he u k ↔ ℓ η ≠ a)
    {η₀ μ η ζ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη₀ : η₀ ∈ closedTwoForms he k) (h₀ : ℓ η₀ = a) (hμ : μ ∈ closedTwoForms he k)
    {s : ℤˣ} (hη : η ∈ chamber he u k μ η₀ s) (hζ : ζ ∈ closedTwoForms he k) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε → η + t • ζ ∈ chamber he u k μ η₀ s := by
  obtain ⟨hηc, hpos⟩ :=
    (mem_chamber_iff_of_wall_eq_hyperplane he u k ℓ a hwall hη₀ h₀ hμ s η).1 hη
  set d : ℝ := ((s : ℤ) : ℝ) * (ℓ μ * (ℓ η - a)) with hd
  set c : ℝ := ((s : ℤ) : ℝ) * (ℓ μ * ℓ ζ) with hc
  have hc1 : 0 < |c| + 1 := by positivity
  refine ⟨d / (|c| + 1), div_pos hpos hc1, fun t ht => ?_⟩
  rw [mem_chamber_iff_of_wall_eq_hyperplane he u k ℓ a hwall hη₀ h₀ hμ]
  refine ⟨add_mem_closedTwoForms hηc (smul_mem_closedTwoForms t hζ), ?_⟩
  have h1 : ((s : ℤ) : ℝ) * (ℓ μ * (ℓ (η + t • ζ) - a)) = d + t * c := by
    rw [map_add, map_smul, smul_eq_mul, hd, hc]
    ring
  rw [h1]
  have h2 : |t| * (|c| + 1) < d := (lt_div_iff₀ hc1).1 ht
  have h3 : -(|t| * |c|) ≤ t * c := by
    rw [← abs_mul]
    exact neg_abs_le (t * c)
  nlinarith [abs_nonneg t, abs_nonneg c]

/-- **Crossing the wall.**  When the wall is an affine hyperplane `ℓ η = a`, as on a closed
manifold with first Betti number one, for points `η₀`, `η₀'` of the wall and a closed two-form
`μ`, the perturbation `η₀' + t μ` lies in the chamber of sign `s` exactly when `s t > 0` and
`ℓ μ ≠ 0`: the line `t ↦ η₀' + t μ` meets the wall at `t = 0` only and passes there from the
negative chamber into the positive chamber. -/
theorem add_smul_mem_chamber_iff_of_wall_eq_hyperplane (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (k : ℕ)
    (ℓ : ((x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] ℝ) (a : ℝ)
    (hwall : ∀ η ∈ closedTwoForms he k, η ∈ restrictedPerturbations he u k ↔ ℓ η ≠ a)
    {η₀ η₀' μ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη₀ : η₀ ∈ closedTwoForms he k) (h₀ : ℓ η₀ = a)
    (hη₀' : η₀' ∈ closedTwoForms he k) (h₀' : ℓ η₀' = a) (hμ : μ ∈ closedTwoForms he k)
    (s : ℤˣ) (t : ℝ) :
    η₀' + t • μ ∈ chamber he u k μ η₀ s ↔ 0 < ((s : ℤ) : ℝ) * t ∧ ℓ μ ≠ 0 := by
  rw [mem_chamber_iff_of_wall_eq_hyperplane he u k ℓ a hwall hη₀ h₀ hμ, map_add, map_smul, h₀',
    smul_eq_mul, add_sub_cancel_left]
  have h1 : ((s : ℤ) : ℝ) * (ℓ μ * (t * ℓ μ)) = ((s : ℤ) : ℝ) * t * ℓ μ ^ 2 := by ring
  rw [h1]
  constructor
  · rintro ⟨-, h⟩
    have hμ0 : ℓ μ ≠ 0 := fun h0 => by
      rw [h0] at h
      simp at h
    exact ⟨pos_of_mul_pos_left h (sq_nonneg _), hμ0⟩
  · rintro ⟨h, hμ0⟩
    have h2 : 0 < ℓ μ ^ 2 := by positivity
    exact ⟨add_mem_closedTwoForms hη₀' (smul_mem_closedTwoForms t hμ), mul_pos h h2⟩

/-- For the spin-c structure of a field of the frame the base gauge field is flat, so the zero
perturbation lies on the wall: it lies in the chamber of no perturbation, not even in its
own. -/
theorem not_sameComponent_zero_frame (he : IsLocalFrameOn I E ∞ e univ) (j : Fin 3) (k : ℕ)
    (η' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) : ¬ chamber.SameComponent he (e j) k 0 η' :=
  not_sameComponent_of_notMem he (e j) k (zero_notMem_restrictedPerturbations_frame he j k) η'

end Form

section Class

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] {e : Fin 3 → (x : M) → TangentSpace I x}

/-- Value: on a compact three-manifold without boundary, if the direction of `u` in the frame is
constant, the classes dual to the form of `c₁(det S) / 2` are exactly the classes on which all
integral periods of closed one-forms vanish, that is, the classes which are zero modulo
torsion. -/
theorem isPeriodDual_halfChernForm_of_direction_eq [CompactSpace M] [BoundarylessManifold I M]
    (hE : Module.finrank ℝ E = 3) (o : Manifold.Orientation I M)
    (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (v : Fin 3 → ℝ)
    (hv : ∀ y, direction he u y = v)
    (c : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) :
    Manifold.IsPeriodDual I o (halfChernForm he u) 1 c ↔
      ∀ (η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ)
        (α : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ),
        Manifold.HasPeriods I η α → α c = 0 := by
  rw [halfChernForm_eq_zero_of_direction_eq he u v hv]
  have hz : ∀ η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ,
      Manifold.integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) η
        (0 : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)) = 0 := by
    intro η
    have h1 := wedgeOne_smul_right (I := I) (ContinuousLinearMap.mul ℝ ℝ) η (0 : ℝ)
      (0 : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    rw [zero_smul, zero_smul] at h1
    rw [h1]
    exact Manifold.integral_zero I o 3
  constructor
  · intro h η α hηα
    have h2 := h.integral_eq hηα
    rw [hz η, one_mul] at h2
    exact_mod_cast h2.symm
  · intro h
    refine isPeriodDual_of_forall_hasPeriods hE.symm fun η α hηα => ?_
    rw [hz η, one_mul, h η α hηα, Int.cast_zero]

end Class

section Manifold3

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

variable [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold (𝓡∂ 3) M]

/-- The type of smooth Riemannian metrics on the three-manifold `M`. -/
abbrev Sanity.Metric (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] : Type u :=
  Bundle.ContMDiffRiemannianMetric (𝓡∂ 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡∂ 3) x)

/-- The type of vector fields on the three-manifold `M`, given pointwise. -/
abbrev Sanity.Field (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] :
    Type u :=
  (x : M) → TangentSpace (𝓡∂ 3) x

/-- The type of differential forms of degree `k` on the three-manifold `M`, given pointwise. -/
abbrev Sanity.Form (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    (k : ℕ) : Type u :=
  (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin k]→L[ℝ] ℝ

omit [T2Space M] [SigmaCompactSpace M] in
/-- The choices with which `SeibergWitten.IsLimitInvariant` and `SeibergWitten.IsChamberCount`
write the equations of the spin-c structure `S` on the oriented three-manifold `M`: the global
frame `e` is orthonormal for the Riemannian metric `g` and positively oriented at every point,
and `u` is a smooth nowhere vanishing vector field of class `S`. -/
def IsFrameDatum (o : Manifold.Orientation (𝓡∂ 3) M) (S : SmoothEulerStructure (𝓡∂ 3) M)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡∂ 3) x))
    {e : Fin 3 → (x : M) → TangentSpace (𝓡∂ 3) x}
    (he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : M) → TangentSpace (𝓡∂ 3) x) : Prop :=
  (∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0) ∧
    (∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) ∧
    ContMDiff (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡∂ 3) M)) ∧
    ∃ hu : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) u, SmoothEulerStructure.mk u hu = S

omit [SigmaCompactSpace M] in
/-- The limit invariant has at most one value. -/
theorem IsLimitInvariant.unique {g : Sanity.Metric M} {o : Manifold.Orientation (𝓡∂ 3) M}
    {φ : C^∞⟮𝓡∂ 3, M; 𝓡 1, Circle⟯} {S : SmoothEulerStructure (𝓡∂ 3) M} {n n' : ℤ}
    (h : IsLimitInvariant g o φ S n) (h' : IsLimitInvariant g o φ S n') : n = n' := by
  obtain ⟨e, he, u, hu, hg, ho, hsm, hS, hex⟩ := h.2.2.2.2
  obtain ⟨r₀, hr₀⟩ := h'.2.2.2.1 e he u hu hg ho hsm hS
  obtain ⟨r, hr, hr'⟩ := hex r₀
  obtain ⟨ε, hε, hall⟩ := hr₀ r hr
  obtain ⟨η', hch, hnear, hsu, hcount⟩ := hr' ε hε
  exact hall η' hch hnear hsu n hcount

omit [SigmaCompactSpace M] in
/-- The limit invariant is a Seiberg-Witten count of the spin-c structure: the count of
monopoles for a positively oriented frame, a vector field of the class and a perturbation which
is suitable in every Sobolev class. -/
theorem IsLimitInvariant.exists_isCount {g : Sanity.Metric M}
    {o : Manifold.Orientation (𝓡∂ 3) M} {φ : C^∞⟮𝓡∂ 3, M; 𝓡 1, Circle⟯}
    {S : SmoothEulerStructure (𝓡∂ 3) M} {n : ℤ} (h : IsLimitInvariant g o φ S n) :
    ∃ η : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℝ, IsCount o S η n := by
  obtain ⟨e, he, u, hu, hg, ho, hsm, hS, hex⟩ := h.2.2.2.2
  obtain ⟨r, hr, hr'⟩ := hex 0
  obtain ⟨η', hch, -, hsu, hcount⟩ := hr' 1 one_pos
  exact ⟨η', g, e, he, u, hu, hg, ho, hsm, hS, hsu, hcount⟩

omit [SigmaCompactSpace M] in
/-- Where the count of monopoles does not depend on the data (`SeibergWitten.CountsAgree`), every
count of the spin-c structure is the only possible limit invariant, for every metric and every
map `φ`. -/
theorem IsLimitInvariant.eq_of_isCount {g : Sanity.Metric M}
    {o : Manifold.Orientation (𝓡∂ 3) M} {φ : C^∞⟮𝓡∂ 3, M; 𝓡 1, Circle⟯}
    {S : SmoothEulerStructure (𝓡∂ 3) M} {n m : ℤ}
    {η : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℝ} (hA : CountsAgree o)
    (h : IsLimitInvariant g o φ S n) (hm : IsCount o S η m) : n = m := by
  obtain ⟨η', hη'⟩ := h.exists_isCount
  exact hA.eq_of_isCount hη' hm

omit [SigmaCompactSpace M] in
/-- A limit invariant exists only on a compact manifold. -/
theorem IsLimitInvariant.compactSpace {g : Sanity.Metric M}
    {o : Manifold.Orientation (𝓡∂ 3) M} {φ : C^∞⟮𝓡∂ 3, M; 𝓡 1, Circle⟯}
    {S : SmoothEulerStructure (𝓡∂ 3) M} {n : ℤ} (h : IsLimitInvariant g o φ S n) :
    CompactSpace M :=
  h.1

omit [SigmaCompactSpace M] in
/-- Outside first Betti number one: a simply connected manifold, such as the three-sphere, has
no limit invariant. -/
theorem not_isLimitInvariant_of_simplyConnectedSpace [SimplyConnectedSpace M]
    (g : Sanity.Metric M) (o : Manifold.Orientation (𝓡∂ 3) M) (φ : C^∞⟮𝓡∂ 3, M; 𝓡 1, Circle⟯)
    (S : SmoothEulerStructure (𝓡∂ 3) M) (n : ℤ) : ¬ IsLimitInvariant g o φ S n := by
  rintro ⟨-, hb, -⟩
  have := Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace (X := M)
    (A₀ := ModuleCat.of ℤ (ULift.{u} ℤ)) ULift.moduleEquiv
  rw [AlgebraicTopology.bettiNumber_eq_zero_of_subsingleton] at hb
  exact zero_ne_one hb

omit [SigmaCompactSpace M] in
/-- The form must be harmonic: where the limit invariant exists, for some frame orthonormal for
the metric the perturbation `r ⋆η` of `η = φ^* (dθ / 2π)` is a closed two-form of every Sobolev
class for arbitrarily large `r`.  For a map `φ` whose form is not coclosed there is no value. -/
theorem IsLimitInvariant.exists_mem_closedTwoForms {g : Sanity.Metric M}
    {o : Manifold.Orientation (𝓡∂ 3) M} {φ : C^∞⟮𝓡∂ 3, M; 𝓡 1, Circle⟯}
    {S : SmoothEulerStructure (𝓡∂ 3) M} {n : ℤ} (h : IsLimitInvariant g o φ S n) (r₀ : ℝ) :
    ∃ (e : Fin 3 → Sanity.Field M)
      (he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (r : ℝ),
      (∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0) ∧ r₀ ≤ r ∧
        ∀ k, IsLimitInvariant.perturbation g o r (Manifold.angularForm (𝓡∂ 3)
          fun x => (φ x : ℂ)) ∈ closedTwoForms he k := by
  obtain ⟨e, he, u, hu, hg, ho, hsm, hS, hex⟩ := h.2.2.2.2
  obtain ⟨r, hr, hr'⟩ := hex r₀
  obtain ⟨η', hch, -, -, -⟩ := hr' 1 one_pos
  exact ⟨e, he, r, hg, hr, fun k => (hch k).left_mem.1⟩

omit [SigmaCompactSpace M] in
/-- On the empty manifold no integer is the limit invariant.  There the empty configuration
solves the equations for every perturbation and is reducible, so every perturbation lies on the
wall and none is suitable, while a limit invariant is the count of a suitable perturbation. -/
theorem not_isLimitInvariant_of_isEmpty [IsEmpty M] (g : Sanity.Metric M)
    (o : Manifold.Orientation (𝓡∂ 3) M) (φ : C^∞⟮𝓡∂ 3, M; 𝓡 1, Circle⟯)
    (S : SmoothEulerStructure (𝓡∂ 3) M) (n : ℤ) : ¬ IsLimitInvariant g o φ S n := by
  rintro ⟨-, -, -, -, e, he, u, hu, -, -, -, -, hex⟩
  obtain ⟨r, -, hr'⟩ := hex 0
  obtain ⟨η', -, -, hsu, -⟩ := hr' 1 one_pos
  exact (hsu 0).1.2 ⟨0, Filter.Eventually.of_forall fun x => isEmptyElim x⟩

omit [SigmaCompactSpace M] in
/-- The limit of the source.  If `n` is the limit invariant, then for every positively oriented
orthonormal frame and every vector field of the class (`SeibergWitten.IsFrameDatum`) the count of
monopoles for the perturbation `r ⋆η` itself (`SeibergWitten.IsLimitInvariant.perturbation`)
is `n` for all sufficiently large `r` for which this perturbation is suitable: the signed count
for the perturbations `r ⋆η` takes the value `n` for all large `r`. -/
theorem IsLimitInvariant.count_eq {g : Sanity.Metric M} {o : Manifold.Orientation (𝓡∂ 3) M}
    {φ : C^∞⟮𝓡∂ 3, M; 𝓡 1, Circle⟯} {S : SmoothEulerStructure (𝓡∂ 3) M} {n : ℤ}
    (h : IsLimitInvariant g o φ S n) {e : Fin 3 → Sanity.Field M}
    {he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : Sanity.Field M} (hd : IsFrameDatum o S g he u) :
    ∃ r₀ : ℝ, ∀ r ≥ r₀,
      (∀ k, IsSuitable he u k (IsLimitInvariant.perturbation g o r
        (Manifold.angularForm (𝓡∂ 3) fun x => (φ x : ℂ)))) →
      ∀ n', IsMonopoleCount he u (IsLimitInvariant.perturbation g o r
        (Manifold.angularForm (𝓡∂ 3) fun x => (φ x : ℂ))) n' → n' = n := by
  obtain ⟨hg, ho, hsm, hu, hS⟩ := hd
  obtain ⟨r₀, hr₀⟩ := h.2.2.2.1 e he u hu hg ho hsm hS
  refine ⟨r₀, fun r hr hsu n' hn' => ?_⟩
  obtain ⟨ε, hε, hall⟩ := hr₀ r hr
  refine hall _ (fun k => (sameComponent_self_iff he u k _).2 (hsu k).1)
    (Filter.Eventually.of_forall fun x i j => ?_) hsu n' hn'
  rw [IsLimitInvariant.mapPerturbation, sub_self, abs_zero]
  exact hε

omit [SigmaCompactSpace M] in
/-- The count in a chamber has at most one value. -/
theorem IsChamberCount.unique {o : Manifold.Orientation (𝓡∂ 3) M}
    {S : SmoothEulerStructure (𝓡∂ 3) M}
    {μ η₀ : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℝ} {s : ℤˣ} {n n' : ℤ}
    (h : IsChamberCount o S μ η₀ s n) (h' : IsChamberCount o S μ η₀ s n') : n = n' := by
  obtain ⟨g, e, he, u, hu, η, hg, ho, hsm, hS, hch, hsu, hcount⟩ := h.2.2
  exact h'.2.1 g e he u hu hg ho hsm hS η hch hsu n hcount

omit [SigmaCompactSpace M] in
/-- The count in a chamber is a Seiberg-Witten count of the spin-c structure: the count of
monopoles for a positively oriented frame, a vector field of the class and a perturbation which
is suitable in every Sobolev class. -/
theorem IsChamberCount.exists_isCount {o : Manifold.Orientation (𝓡∂ 3) M}
    {S : SmoothEulerStructure (𝓡∂ 3) M}
    {μ η₀ : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℝ} {s : ℤˣ} {n : ℤ}
    (h : IsChamberCount o S μ η₀ s n) :
    ∃ η : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℝ, IsCount o S η n := by
  obtain ⟨g, e, he, u, hu, η, hg, ho, hsm, hS, hch, hsu, hcount⟩ := h.2.2
  exact ⟨η, g, e, he, u, hu, hg, ho, hsm, hS, hsu, hcount⟩

omit [SigmaCompactSpace M] in
/-- Where the count of monopoles does not depend on the data (`SeibergWitten.CountsAgree`), as on
closed manifolds with first Betti number at least two, every count of the spin-c structure, so
its Seiberg-Witten invariant, is the only possible count in a chamber, whatever the orientation
and the sign: there `sw^+ (σ)` and `sw^- (σ)` agree. -/
theorem IsChamberCount.eq_of_isCount {o : Manifold.Orientation (𝓡∂ 3) M}
    {S : SmoothEulerStructure (𝓡∂ 3) M}
    {μ η₀ η : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℝ} {s : ℤˣ} {n m : ℤ}
    (hA : CountsAgree o) (h : IsChamberCount o S μ η₀ s n) (hm : IsCount o S η m) : n = m := by
  obtain ⟨η', hη'⟩ := h.exists_isCount
  exact hA.eq_of_isCount hη' hm

omit [SigmaCompactSpace M] in
/-- A count in a chamber exists only on a compact manifold. -/
theorem IsChamberCount.compactSpace {o : Manifold.Orientation (𝓡∂ 3) M}
    {S : SmoothEulerStructure (𝓡∂ 3) M}
    {μ η₀ : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℝ} {s : ℤˣ} {n : ℤ}
    (h : IsChamberCount o S μ η₀ s n) : CompactSpace M :=
  h.1

omit [SigmaCompactSpace M] in
/-- The count of the source.  If `n` is the count in the positive chamber for `μ` and `η₀`,
then for every metric with a positively oriented orthonormal frame and every vector field of the
class (`SeibergWitten.IsFrameDatum`) for which `η₀` is a point of the wall in every Sobolev
class and `η₀ + μ` itself is a suitable perturbation, the count of monopoles for `η₀ + μ` is
`n`. -/
theorem IsChamberCount.count_eq {o : Manifold.Orientation (𝓡∂ 3) M}
    {S : SmoothEulerStructure (𝓡∂ 3) M}
    {μ η₀ : Sanity.Form M 2} {n : ℤ} (h : IsChamberCount o S μ η₀ 1 n)
    {g : Sanity.Metric M} {e : Fin 3 → Sanity.Field M}
    {he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : Sanity.Field M} (hd : IsFrameDatum o S g he u)
    (hwall : ∀ k, η₀ ∈ closedTwoForms he k ∧ η₀ ∉ restrictedPerturbations he u k)
    (hsu : ∀ k, IsSuitable he u k (η₀ + μ)) (n' : ℤ)
    (hn' : IsMonopoleCount he u (η₀ + μ) n') : n' = n := by
  obtain ⟨hg, ho, hsm, hu, hS⟩ := hd
  exact h.2.1 g e he u hu hg ho hsm hS (η₀ + μ)
    (fun k => add_mem_chamber_one (hwall k).1 (hwall k).2 (hsu k).1) hsu n' hn'

omit [SigmaCompactSpace M] in
/-- The chamber of small perturbations.  If `n` is the count in the positive chamber for the
form `-η₀` and the point `η₀`, the chamber which contains `η₀ + (-η₀) = 0`, then for every
metric with a positively oriented orthonormal frame and every vector field of the class
(`SeibergWitten.IsFrameDatum`) for which `η₀` is a point of the wall in every Sobolev class and
the zero perturbation is suitable, the count of monopoles of the unperturbed equations is
`n`. -/
theorem IsChamberCount.count_zero_eq {o : Manifold.Orientation (𝓡∂ 3) M}
    {S : SmoothEulerStructure (𝓡∂ 3) M}
    {η₀ : Sanity.Form M 2} {n : ℤ} (h : IsChamberCount o S (-η₀) η₀ 1 n)
    {g : Sanity.Metric M} {e : Fin 3 → Sanity.Field M}
    {he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : Sanity.Field M} (hd : IsFrameDatum o S g he u)
    (hwall : ∀ k, η₀ ∈ closedTwoForms he k ∧ η₀ ∉ restrictedPerturbations he u k)
    (hsu : ∀ k, IsSuitable he u k 0) (n' : ℤ) (hn' : IsMonopoleCount he u 0 n') : n' = n := by
  have h0 : η₀ + -η₀ = 0 := add_neg_cancel η₀
  refine h.count_eq hd hwall (fun k => ?_) n' ?_
  · rw [h0]
    exact hsu k
  · rw [h0]
    exact hn'

omit [SigmaCompactSpace M] in
/-- A count in a chamber exists only if the data are those of the source: for some positively
oriented frame and some vector field of the class, in every Sobolev class, `η₀` is a point of
the wall, a closed two-form which is not a restricted perturbation, and `η₀ + μ` lies off the
wall. -/
theorem IsChamberCount.exists_mem_wall
    {o : Manifold.Orientation (𝓡∂ 3) M} {S : SmoothEulerStructure (𝓡∂ 3) M}
    {μ η₀ : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℝ} {s : ℤˣ} {n : ℤ}
    (h : IsChamberCount o S μ η₀ s n) :
    ∃ (e : Fin 3 → (x : M) → TangentSpace (𝓡∂ 3) x)
      (he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      (u : (x : M) → TangentSpace (𝓡∂ 3) x)
      (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) u),
      (∀ x, ((he.toBasisAt (mem_univ x)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) ∧
      SmoothEulerStructure.mk u hu = S ∧ ∀ k, η₀ ∈ closedTwoForms he k ∧
        η₀ ∉ restrictedPerturbations he u k ∧ η₀ + μ ∈ restrictedPerturbations he u k := by
  obtain ⟨g, e, he, u, hu, η, hg, ho, hsm, hS, hch, hsu, hcount⟩ := h.2.2
  exact ⟨e, he, u, hu, ho, hS, fun k => ⟨(hch k).1, (hch k).2.1, (hch k).2.2.1⟩⟩

omit [SigmaCompactSpace M] in
/-- The count depends only on the chamber, not on the form, the point of the wall and the sign
which define it.  If `μ'`, `η₀'` and the sign `s'` define the same chamber as `μ`, `η₀` and the
sign `s` for every positively oriented frame and every vector field of the class, in every
Sobolev class, then the count for `μ`, `η₀`, `s` is the count for `μ'`, `η₀'`, `s'`. -/
theorem IsChamberCount.of_chamber_eq {o : Manifold.Orientation (𝓡∂ 3) M}
    {S : SmoothEulerStructure (𝓡∂ 3) M}
    {μ η₀ μ' η₀' : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℝ} {s s' : ℤˣ} {n : ℤ}
    (h : IsChamberCount o S μ η₀ s n)
    (h₁ : ∀ (e : Fin 3 → (x : M) → TangentSpace (𝓡∂ 3) x)
      (he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      (u : (x : M) → TangentSpace (𝓡∂ 3) x)
      (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) u),
      (∀ x, ((he.toBasisAt (mem_univ x)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) →
      SmoothEulerStructure.mk u hu = S →
      ∀ k, chamber he u k μ' η₀' s' = chamber he u k μ η₀ s) :
    IsChamberCount o S μ' η₀' s' n := by
  refine ⟨h.1, fun g e he u hu hg ho hsm hS η hch hsu n' hn' =>
    h.2.1 g e he u hu hg ho hsm hS η (fun k => h₁ e he u hu ho hS k ▸ hch k) hsu n' hn', ?_⟩
  obtain ⟨g, e, he, u, hu, η, hg, ho, hsm, hS, hch, hsu, hcount⟩ := h.2.2
  exact ⟨g, e, he, u, hu, η, hg, ho, hsm, hS,
    fun k => (h₁ e he u hu ho hS k).symm ▸ hch k, hsu, hcount⟩

omit [SigmaCompactSpace M] in
/-- **`sw^±` depends only on the orientation.**  Suppose that for every positively oriented
frame and every vector field of the class, in every Sobolev class, the wall is an affine
hyperplane `ℓ η = a` of the closed two-forms which passes through `η₀` and `η₀'`, as on a
closed manifold with first Betti number one, and that `μ`, `μ'` are closed two-forms of the
Sobolev class with `ℓ μ'` a positive multiple of `ℓ μ`: the two forms induce the same
orientation of the second cohomology.  Then the count in the chamber of sign `s` for `μ` and
`η₀` is the count for `μ'` and `η₀'`: the invariants `sw^± (σ)` depend neither on the point of
the wall nor on the form which induces the orientation. -/
theorem IsChamberCount.of_wall_eq_hyperplane {o : Manifold.Orientation (𝓡∂ 3) M}
    {S : SmoothEulerStructure (𝓡∂ 3) M}
    {μ η₀ μ' η₀' : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℝ} {s : ℤˣ} {n : ℤ}
    (h : IsChamberCount o S μ η₀ s n)
    (hwall : ∀ (e : Fin 3 → (x : M) → TangentSpace (𝓡∂ 3) x)
      (he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      (u : (x : M) → TangentSpace (𝓡∂ 3) x)
      (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) u),
      (∀ x, ((he.toBasisAt (mem_univ x)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) →
      SmoothEulerStructure.mk u hu = S →
      ∀ k, ∃ (ℓ : ((x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] ℝ) (a t : ℝ),
        0 < t ∧
        (∀ η ∈ closedTwoForms he k, η ∈ restrictedPerturbations he u k ↔ ℓ η ≠ a) ∧
          η₀ ∈ closedTwoForms he k ∧ ℓ η₀ = a ∧ η₀' ∈ closedTwoForms he k ∧ ℓ η₀' = a ∧
          μ ∈ closedTwoForms he k ∧ μ' ∈ closedTwoForms he k ∧ ℓ μ' = t * ℓ μ) :
    IsChamberCount o S μ' η₀' s n :=
  h.of_chamber_eq fun e he u hu ho hS k => by
    obtain ⟨ℓ, a, t, ht, hw, hη₀, h₀, hη₀', h₀', hμ, hμ', hμt⟩ := hwall e he u hu ho hS k
    exact chamber_eq_of_wall_eq_hyperplane he u k ℓ a hw hη₀ h₀ hη₀' h₀' hμ hμ' ht hμt s

omit [SigmaCompactSpace M] in
/-- **`sw^-` is `sw^+` for the opposite orientation.**  Suppose that for every positively
oriented frame and every vector field of the class, in every Sobolev class, the wall is an
affine hyperplane `ℓ η = a` of the closed two-forms which passes through `η₀`, as on a closed
manifold with first Betti number one, and `μ` is a closed two-form of the Sobolev class.  Then
the count in the chamber of sign `-s` for the form `μ` is the count in the chamber of sign `s`
for the opposite form `-μ`: the invariant `sw^- (σ)` of an orientation of the second cohomology
is the invariant `sw^+ (σ)` of the opposite orientation. -/
theorem IsChamberCount.neg_of_wall_eq_hyperplane {o : Manifold.Orientation (𝓡∂ 3) M}
    {S : SmoothEulerStructure (𝓡∂ 3) M}
    {μ η₀ : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℝ} {s : ℤˣ} {n : ℤ}
    (h : IsChamberCount o S μ η₀ (-s) n)
    (hwall : ∀ (e : Fin 3 → (x : M) → TangentSpace (𝓡∂ 3) x)
      (he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      (u : (x : M) → TangentSpace (𝓡∂ 3) x)
      (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) u),
      (∀ x, ((he.toBasisAt (mem_univ x)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) →
      SmoothEulerStructure.mk u hu = S →
      ∀ k, ∃ (ℓ : ((x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] ℝ) (a : ℝ),
        (∀ η ∈ closedTwoForms he k, η ∈ restrictedPerturbations he u k ↔ ℓ η ≠ a) ∧
          η₀ ∈ closedTwoForms he k ∧ ℓ η₀ = a ∧ μ ∈ closedTwoForms he k) :
    IsChamberCount o S (-μ) η₀ s n :=
  h.of_chamber_eq fun e he u hu ho hS k => by
    obtain ⟨ℓ, a, hw, hη₀, h₀, hμ⟩ := hwall e he u hu ho hS k
    exact chamber_neg_of_wall_eq_hyperplane he u k ℓ a hw hη₀ h₀ hμ s

omit [SigmaCompactSpace M] in
/-- The limit invariant is the count in the chamber of the large perturbations.  Suppose that for
the metric `g`, every positively oriented orthonormal frame and every vector field of the class
(`SeibergWitten.IsFrameDatum`) the perturbations `r ⋆η`, `η = φ^* (dθ / 2π)`, lie in the positive
chamber for `μ` and `η₀` once `r` is large, that `b₁ = 1` and the class of `φ` is not zero, and
that for some such frame and field there are arbitrarily large `r` with suitable perturbations of
the chamber arbitrarily near `r ⋆η` which have a count.  Then the count in the positive chamber is
the limit invariant. -/
theorem IsChamberCount.isLimitInvariant {o : Manifold.Orientation (𝓡∂ 3) M}
    {g : Sanity.Metric M} {φ : C^∞⟮𝓡∂ 3, M; 𝓡 1, Circle⟯}
    {S : SmoothEulerStructure (𝓡∂ 3) M}
    {μ η₀ : Sanity.Form M 2} {n : ℤ} (h : IsChamberCount o S μ η₀ 1 n)
    (hb : AlgebraicTopology.bettiNumber 1 M = 1)
    (hφ : ∃ α : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ,
      AlgebraicTopology.IsWindingHom (fun x => (φ x : ℂ)) α ∧ α ≠ 0)
    (hlarge : ∀ (e : Fin 3 → Sanity.Field M)
      (he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (u : Sanity.Field M),
      IsFrameDatum o S g he u → ∃ r₀ : ℝ, ∀ r ≥ r₀, ∀ k,
        IsLimitInvariant.perturbation g o r (Manifold.angularForm (𝓡∂ 3) fun x => (φ x : ℂ)) ∈
          chamber he u k μ η₀ 1)
    (hex : ∃ (e : Fin 3 → Sanity.Field M)
      (he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (u : Sanity.Field M),
      IsFrameDatum o S g he u ∧ ∀ r₀ : ℝ, ∃ r ≥ r₀, ∀ ε > 0, ∃ (η : Sanity.Form M 2) (n' : ℤ),
        (∀ k, η ∈ chamber he u k μ η₀ 1) ∧
        IsLimitInvariant.IsNear g o (fun x => (φ x : ℂ)) e r ε η ∧
        (∀ k, IsSuitable he u k η) ∧ IsMonopoleCount he u η n') :
    IsLimitInvariant g o φ S n := by
  refine ⟨h.1, hb, hφ, ?_, ?_⟩
  · intro e he u hu hg ho hsm hS
    obtain ⟨r₀, hr₀⟩ := hlarge e he u ⟨hg, ho, hsm, hu, hS⟩
    exact ⟨r₀, fun r hr => ⟨1, one_pos, fun η' hch _ hsu n' hn' => h.2.1 g e he u hu hg ho hsm hS
      η' (fun k => ((hch k).mem_chamber_iff 1).1 (hr₀ r hr k)) hsu n' hn'⟩⟩
  · obtain ⟨e, he, u, hd, hex⟩ := hex
    obtain ⟨r₀, hr₀⟩ := hlarge e he u hd
    obtain ⟨hg, ho, hsm, hu, hS⟩ := hd
    refine ⟨e, he, u, hu, hg, ho, hsm, hS, fun r₁ => ?_⟩
    obtain ⟨r, hr, hr'⟩ := hex (max r₀ r₁)
    refine ⟨r, (le_max_right _ _).trans hr, fun ε hε => ?_⟩
    obtain ⟨η, n', hch, hnear, hsu, hcount⟩ := hr' ε hε
    obtain rfl := h.2.1 g e he u hu hg ho hsm hS η hch hsu n' hcount
    exact ⟨η, fun k => (mem_chamber_one_iff_sameComponent
      (hr₀ r ((le_max_left _ _).trans hr) k) η).1 (hch k), hnear, hsu, hcount⟩

omit [SigmaCompactSpace M] in
/-- On the empty manifold no integer is the count in a chamber: no perturbation is suitable
there, while the count is the count of a suitable perturbation. -/
theorem not_isChamberCount_of_isEmpty [IsEmpty M] (o : Manifold.Orientation (𝓡∂ 3) M)
    (S : SmoothEulerStructure (𝓡∂ 3) M)
    (μ η₀ : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℝ) (s : ℤˣ) (n : ℤ) :
    ¬ IsChamberCount o S μ η₀ s n := by
  rintro ⟨-, -, -, e, he, u, hu, η, -, -, -, -, -, hsu, -⟩
  exact (hsu 0).1.2 ⟨0, Filter.Eventually.of_forall fun x => isEmptyElim x⟩

end Manifold3

section SphereField

/-- Value: on flat space with the coordinate frame, the two-form `n^* (area form) / 2π` of the
unit vector field `(cos φ sin θ, sin φ sin θ, cos θ)` of spherical coordinates, with `θ = x 0`
and `φ = x 1`, is `sin θ dθ ∧ dφ / 2π`, the area form of the unit sphere in spherical
coordinates divided by `2π`: on the vectors `v, w` at `y` it is
`sin (y 0) * (v 0 * w 1 - v 1 * w 0) / 2π`.  The area form `sin θ dθ ∧ dφ` has integral `4π`
over the sphere, so this form has integral `2`, the Euler characteristic of the sphere. -/
theorem detChernForm_sphereField (y v w : Fin 3 → ℝ) :
    detChernForm isLocalFrameOn_stdFrame sphereField y ![v, w] =
      (2 * Real.pi)⁻¹ * (Real.sin (y 0) * (v 0 * w 1 - v 1 * w 0)) := by
  have h01 : (0 : Fin 3) + 1 = 1 := rfl
  have h02 : (0 : Fin 3) + 2 = 2 := rfl
  have h11 : (1 : Fin 3) + 1 = 2 := rfl
  have h12 : (1 : Fin 3) + 2 = 0 := rfl
  have h21 : (2 : Fin 3) + 1 = 0 := rfl
  have h22 : (2 : Fin 3) + 2 = 1 := rfl
  refine (smul_sum_smul_wedgeOneAt_apply (E := Fin 3 → ℝ) (2 * Real.pi)⁻¹
    (direction isLocalFrameOn_stdFrame sphereField y)
    (fun i => mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ)
      (fun z => direction isLocalFrameOn_stdFrame sphereField z (i + 1)) y)
    (fun i => mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ)
      (fun z => direction isLocalFrameOn_stdFrame sphereField z (i + 2)) y) v w).trans ?_
  rw [Fin.sum_univ_three, h01, h02, h11, h12, h21, h22, mfderiv_direction_sphereField_zero,
    mfderiv_direction_sphereField_one, mfderiv_direction_sphereField_two, direction_sphereField]
  congr 1
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  linear_combination (v 0 * w 1 - v 1 * w 0) * Real.sin (y 0)
      * (Real.sin (y 0) ^ 2 + Real.cos (y 0) ^ 2) * Real.sin_sq_add_cos_sq (y 1)
    + (v 0 * w 1 - v 1 * w 0) * Real.sin (y 0) * Real.sin_sq_add_cos_sq (y 0)

/-- Value: for the field of spherical coordinates the two-form of `c₁(det S) / 2` is
`sin θ dθ ∧ dφ / 4π`, the area form of the unit sphere in spherical coordinates divided by
`4π`, the form of integral one: on the vectors `v, w` at `y` it is
`sin (y 0) * (v 0 * w 1 - v 1 * w 0) / 4π`. -/
theorem halfChernForm_sphereField (y v w : Fin 3 → ℝ) :
    halfChernForm isLocalFrameOn_stdFrame sphereField y ![v, w] =
      (4 * Real.pi)⁻¹ * (Real.sin (y 0) * (v 0 * w 1 - v 1 * w 0)) := by
  have h4 : (4 * Real.pi)⁻¹ = (2 : ℝ)⁻¹ * (2 * Real.pi)⁻¹ := by
    rw [← mul_inv, ← mul_assoc]
    norm_num
  rw [halfChernForm_eq_smul, ContinuousAlternatingMap.smul_apply, detChernForm_sphereField,
    smul_eq_mul, h4, mul_assoc]

end SphereField

section Torus

open Manifold.FlatTorus

/-- On the flat three-torus, for the spin-c structure of a coordinate field, the straight segment
between two forms with constant components `c`, `c'` in the coordinate frame consists of
restricted perturbations exactly when the segment from `c` to `c'` does not pass through zero:
the wall meets the constant forms in the zero form only. -/
theorem segment_frameTwoForm_const_torus_iff
    (k : ℕ) (j : Fin 3) (c c' : Fin 3 → ℝ) :
    (∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • frameTwoForm isLocalFrameOn_torusFrame (fun _ => c) +
        s • frameTwoForm isLocalFrameOn_torusFrame (fun _ => c') ∈
          restrictedPerturbations isLocalFrameOn_torusFrame (torusFrame j) k) ↔
      ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • c + s • c' ≠ 0 := by
  have key : ∀ s : ℝ,
      (1 - s) • frameTwoForm isLocalFrameOn_torusFrame (fun _ => c) + s •
        frameTwoForm isLocalFrameOn_torusFrame (fun _ => c') =
        frameTwoForm isLocalFrameOn_torusFrame (fun _ => (1 - s) • c + s • c') := by
    intro s
    rw [frameTwoForm_add, frameTwoForm_smul, frameTwoForm_smul]
  simp only [key, frameTwoForm_const_mem_restrictedPerturbations_torus_iff]

/-- **One chamber on the flat three-torus.**  The first Betti number of the torus is three and
the wall has codimension three, so its complement is connected.  For the spin-c structure of a
coordinate field, two forms with constant components `c`, `c'` in the coordinate frame lie in
the same chamber exactly when both are non-zero: the wall meets the constant forms in the zero
form only, and two non-zero constant forms are joined by a polygonal path of at most two
segments which avoids zero. -/
theorem sameComponent_frameTwoForm_const_torus_iff
    (k : ℕ) (j : Fin 3) (c c' : Fin 3 → ℝ) :
    chamber.SameComponent isLocalFrameOn_torusFrame (torusFrame j) k
      (frameTwoForm isLocalFrameOn_torusFrame fun _ => c)
        (frameTwoForm isLocalFrameOn_torusFrame fun _ => c') ↔
      c ≠ 0 ∧ c' ≠ 0 := by
  constructor
  · intro h
    exact ⟨(frameTwoForm_const_mem_restrictedPerturbations_torus_iff isLocalFrameOn_torusFrame k j
      c).1 h.left_mem,
      (frameTwoForm_const_mem_restrictedPerturbations_torus_iff isLocalFrameOn_torusFrame k j c').1
        h.right_mem⟩
  · rintro ⟨hc, hc'⟩
    by_cases hcom : ∃ i, c i ≠ 0 ∧ c' i ≠ 0
    · -- both forms have a non-zero component `i`: go through the form of another coordinate
      obtain ⟨i, hi, hi'⟩ := hcom
      have hij : i + 1 ≠ i := by
        fin_cases i <;> decide
      refine chamber.SameComponent.trans (η' :=
        frameTwoForm isLocalFrameOn_torusFrame fun _ => Pi.single (i + 1) (1 : ℝ))
        (chamber.SameComponent.of_segment ?_) (chamber.SameComponent.of_segment ?_)
      · rw [segment_frameTwoForm_const_torus_iff]
        intro s hs h0
        have h1 := congrFun h0 i
        have h2 := congrFun h0 (i + 1)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          Pi.single_eq_of_ne hij.symm, Pi.single_eq_same, mul_zero, add_zero, mul_one] at h1 h2
        have h3 : 1 - s = 0 := (mul_eq_zero.mp h1).resolve_right hi
        rw [h3, zero_mul, zero_add] at h2
        rw [h2] at h3
        norm_num at h3
      · rw [segment_frameTwoForm_const_torus_iff]
        intro s hs h0
        have h1 := congrFun h0 i
        have h2 := congrFun h0 (i + 1)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          Pi.single_eq_of_ne hij.symm, Pi.single_eq_same, mul_zero, zero_add, mul_one] at h1 h2
        have h3 : s = 0 := (mul_eq_zero.mp h1).resolve_right hi'
        rw [h3, zero_mul, add_zero, sub_zero] at h2
        exact one_ne_zero h2
    · -- no common non-zero component: the straight segment avoids zero
      refine chamber.SameComponent.of_segment ?_
      rw [segment_frameTwoForm_const_torus_iff]
      intro s hs h0
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
      have hi' : c' i = 0 := by
        by_contra h
        exact hcom ⟨i, hi, h⟩
      have h1 := congrFun h0 i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hi', mul_zero,
        add_zero] at h1
      have h3 : 1 - s = 0 := (mul_eq_zero.mp h1).resolve_right hi
      have h4 : s = 1 := by linarith
      rw [h4, sub_self, zero_smul, one_smul, zero_add] at h0
      exact hc' h0

/-- On the flat three-torus a non-zero constant form and its negative lie in one chamber,
although the straight segment joining them passes through the zero form, which lies on the
wall: the path goes round the wall, which has codimension three. -/
theorem sameComponent_frameTwoForm_const_neg_torus
    (k : ℕ) (j : Fin 3) (c : Fin 3 → ℝ) (hc : c ≠ 0) :
    chamber.SameComponent isLocalFrameOn_torusFrame (torusFrame j) k
      (frameTwoForm isLocalFrameOn_torusFrame fun _ => c)
      (frameTwoForm isLocalFrameOn_torusFrame fun _ => -c) :=
  (sameComponent_frameTwoForm_const_torus_iff k j c (-c)).2 ⟨hc, neg_ne_zero.mpr hc⟩

/-- On the flat three-torus the straight segment from a constant form to its negative is not a
path in the restricted perturbation space: its middle is the zero form, on the wall. -/
theorem not_segment_frameTwoForm_const_neg_torus
    (k : ℕ) (j : Fin 3) (c : Fin 3 → ℝ) :
    ¬ ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • frameTwoForm isLocalFrameOn_torusFrame (fun _ => c) +
      s • frameTwoForm isLocalFrameOn_torusFrame (fun _ => -c) ∈
        restrictedPerturbations isLocalFrameOn_torusFrame (torusFrame j) k := by
  rw [segment_frameTwoForm_const_torus_iff]
  intro h
  refine h (1 / 2) ⟨by norm_num, by norm_num⟩ ?_
  rw [smul_neg, ← sub_eq_add_neg]
  norm_num

/-- On the flat three-torus no constant form lies in the chamber of the zero form, which is on
the wall. -/
theorem not_sameComponent_frameTwoForm_const_zero_torus
    (k : ℕ) (j : Fin 3) (c : Fin 3 → ℝ) :
    ¬ chamber.SameComponent isLocalFrameOn_torusFrame (torusFrame j) k
      (frameTwoForm isLocalFrameOn_torusFrame fun _ => c)
      (frameTwoForm isLocalFrameOn_torusFrame fun _ => (0 : Fin 3 → ℝ)) := by
  rw [sameComponent_frameTwoForm_const_torus_iff]
  exact fun h => h.2 rfl

open MeasureTheory in
/-- **One chamber on the flat three-torus, any spin-c structure.**  Let `u` be a vector field on
the flat three-torus such that the curvature form `F = F_{A₀} / i` of the base gauge field of
its spin-c structure, with the components `F (e (i + 1), e (i + 2))` in the coordinate frame, is
a closed two-form of class `L²`.  Then any two restricted perturbations lie in the same chamber.
The wall consists of the closed two-forms with the periods of `-F`
(`SeibergWitten.mem_restrictedPerturbations_torus_iff_of_closed`): an affine subspace of
codimension three, the first Betti number of the torus, whose complement is connected, as in
the source for first Betti number greater than one.  The periods are affine along segments of
closed forms, every vector of periods is that of a form with constant components, and two
points of `ℝ³` off a given point are joined by two segments avoiding it. -/
theorem sameComponent_torus_iff_of_closed
    (u : (x : FlatTorus 3) → TangentSpace (𝓡 3) x) (k : ℕ)
    (hF : frameTwoForm isLocalFrameOn_torusFrame (fun x i => curvature isLocalFrameOn_torusFrame u
      x 0 0 (i + 1) (i + 2)) ∈
      closedTwoForms isLocalFrameOn_torusFrame 0)
    (η η' : (x : FlatTorus 3) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ) :
    chamber.SameComponent isLocalFrameOn_torusFrame u k η η' ↔
      η ∈ restrictedPerturbations isLocalFrameOn_torusFrame u k ∧ η' ∈
        restrictedPerturbations isLocalFrameOn_torusFrame u k := by
  refine ⟨fun h => ⟨h.left_mem, h.right_mem⟩, ?_⟩
  -- the periods of a form, and the periods `p` of the forms of the wall
  set P : ((x : FlatTorus 3) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ) → Fin 3 → ℝ :=
    fun α i => ∫ q, α q ![torusFrame (i + 1) q, torusFrame (i + 2) q] ∂haar 3 with hP
  set p : Fin 3 → ℝ := fun i => -∫ q,
      curvature isLocalFrameOn_torusFrame u q 0 0 (i + 1) (i + 2) ∂haar 3 with hp
  have hFint : ∀ i,
      Integrable (fun q => curvature isLocalFrameOn_torusFrame u q 0 0 (i + 1) (i + 2)) (haar 3) :=
        by
    intro i
    have h := (hF.1 (i + 1) (i + 2)).memLp
    simp only [frameTwoForm_apply_succ] at h
    rw [frameVolume_torusFrame_eq_haar] at h
    exact h.integrable (by norm_num)
  -- a closed form is a restricted perturbation exactly when its periods are not `p`
  have hwall : ∀ α ∈ closedTwoForms isLocalFrameOn_torusFrame k, α ∈
      restrictedPerturbations isLocalFrameOn_torusFrame u k ↔ P α ≠ p := by
    intro α hα
    have hint : ∀ i, Integrable
        (fun q => α q ![torusFrame (i + 1) q, torusFrame (i + 2) q]) (haar 3) := by
      intro i
      have h := (hα.1 (i + 1) (i + 2)).memLp
      rw [frameVolume_torusFrame_eq_haar] at h
      exact h.integrable (by norm_num)
    rw [mem_restrictedPerturbations_torus_iff_of_closed isLocalFrameOn_torusFrame u k hF,
      Function.ne_iff]
    simp only [hα, true_and]
    refine exists_congr fun i => ?_
    rw [integral_add (hint i) (hFint i)]
    simp only [hP, hp]
    constructor
    · intro h h'
      apply h
      rw [h']
      ring
    · intro h h'
      apply h
      linarith
  have hclosed : ∀ α β : (x : FlatTorus 3) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ,
      α ∈ closedTwoForms isLocalFrameOn_torusFrame k → β ∈
        closedTwoForms isLocalFrameOn_torusFrame k → ∀ s : ℝ,
      (1 - s) • α + s • β ∈ closedTwoForms isLocalFrameOn_torusFrame k := fun α β hα hβ s =>
    add_mem_closedTwoForms (smul_mem_closedTwoForms _ hα) (smul_mem_closedTwoForms _ hβ)
  -- a segment of closed forms whose periods avoid `p` lies in one chamber
  have hseg : ∀ α β : (x : FlatTorus 3) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ,
      α ∈ closedTwoForms isLocalFrameOn_torusFrame k → β ∈
        closedTwoForms isLocalFrameOn_torusFrame k →
      (∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • P α + s • P β ≠ p) →
        chamber.SameComponent isLocalFrameOn_torusFrame u k α β := by
    intro α β hα hβ h
    refine chamber.SameComponent.of_segment fun s hs => ?_
    have hPs : P ((1 - s) • α + s • β) = (1 - s) • P α + s • P β :=
      funext fun i => integral_add_smul_torusFrame hα hβ s i
    rw [hwall _ (hclosed α β hα hβ s), hPs]
    exact h s hs
  rintro ⟨hη, hη'⟩
  have hcl := hη.1
  have hcl' := hη'.1
  obtain ⟨m, hm1, hm2⟩ := exists_forall_segment_ne p (P η) (P η')
    ((hwall η hcl).1 hη) ((hwall η' hcl').1 hη')
  have hmc := frameTwoForm_const_mem_closedTwoForms_torus isLocalFrameOn_torusFrame k m
  have hmP : P (frameTwoForm isLocalFrameOn_torusFrame fun _ => m) = m := by
    funext i
    simp only [hP, frameTwoForm_apply_succ, integral_const, probReal_univ, one_smul]
  refine (hseg η _ hcl hmc ?_).trans (hseg _ η' hmc hcl' ?_)
  · rw [hmP]
    exact hm1
  · rw [hmP]
    exact hm2

/-- **One chamber on the flat three-torus, all forms.**  For the spin-c structure of a coordinate
field of the flat three-torus any two restricted perturbations lie in the same chamber.  The
wall consists of the closed two-forms with vanishing periods
(`SeibergWitten.mem_restrictedPerturbations_torus_iff`), so it has codimension three, the first
Betti number of the torus, and the restricted perturbation space is connected, as in the source
for first Betti number greater than one. -/
theorem sameComponent_torusFrame_iff
    (k : ℕ) (j : Fin 3) (η η' : (x : FlatTorus 3) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ) :
    chamber.SameComponent isLocalFrameOn_torusFrame (torusFrame j) k η η' ↔
      η ∈ restrictedPerturbations isLocalFrameOn_torusFrame (torusFrame j) k ∧
        η' ∈ restrictedPerturbations isLocalFrameOn_torusFrame (torusFrame j) k :=
  sameComponent_torus_iff_of_closed (torusFrame j) k
    (frameTwoForm_curvature_torusFrame_mem_closedTwoForms isLocalFrameOn_torusFrame j) η η'

/-- **One chamber for the pillowcase field.**  On the flat three-torus, for the spin-c structure
of the pillowcase field, whose class `c(σ)` is not zero, any two restricted perturbations lie
in the same chamber: the wall is an affine subspace of codimension three of the closed forms
(`SeibergWitten.mem_restrictedPerturbations_pillowField_iff`). -/
theorem sameComponent_pillowField_iff
    (k : ℕ) (η η' : (x : FlatTorus 3) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ) :
    chamber.SameComponent isLocalFrameOn_torusFrame pillowField k η η' ↔
      η ∈ restrictedPerturbations isLocalFrameOn_torusFrame pillowField k ∧
        η' ∈ restrictedPerturbations isLocalFrameOn_torusFrame pillowField k :=
  sameComponent_torus_iff_of_closed pillowField k
    (frameTwoForm_curvature_pillowField_mem_closedTwoForms isLocalFrameOn_torusFrame) η η'

/-- **The chamber of small perturbations.**  For the spin-c structure of the pillowcase field on
the flat three-torus the wall does not pass through zero: the zero perturbation lies in a
chamber, unlike for a field of the frame (`SeibergWitten.not_sameComponent_zero_frame`), and this
chamber, the chamber of small perturbations, is the whole restricted perturbation space. -/
theorem sameComponent_zero_pillowField_iff
    (k : ℕ) (η : (x : FlatTorus 3) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ) :
    chamber.SameComponent isLocalFrameOn_torusFrame pillowField k 0 η ↔ η ∈
      restrictedPerturbations isLocalFrameOn_torusFrame pillowField k := by
  rw [sameComponent_pillowField_iff]
  exact and_iff_right (zero_mem_restrictedPerturbations_pillowField isLocalFrameOn_torusFrame k)

/-- **No negative chamber on the flat three-torus.**  The first Betti number of the torus is
three and the wall has codimension three.  For the spin-c structure of a coordinate field, a
point `η₀` of the wall and a form `μ` such that `η₀ + μ` is a restricted perturbation, the
positive chamber is the whole restricted perturbation space: the wall does not separate. -/
theorem chamber_one_torusFrame_eq
    (k : ℕ) (j : Fin 3) {μ η₀ : (x : FlatTorus 3) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ}
    (h₀ : η₀ ∈
      closedTwoForms isLocalFrameOn_torusFrame k)
        (h₀' : η₀ ∉ restrictedPerturbations isLocalFrameOn_torusFrame (torusFrame j) k)
    (h : η₀ + μ ∈ restrictedPerturbations isLocalFrameOn_torusFrame (torusFrame j) k) :
    chamber isLocalFrameOn_torusFrame (torusFrame j) k μ η₀ 1 =
      restrictedPerturbations isLocalFrameOn_torusFrame (torusFrame j) k := by
  refine Subset.antisymm (chamber_subset isLocalFrameOn_torusFrame _ k μ η₀ 1) fun η hη =>
    ⟨h₀, h₀', h, hη, fun _ => rfl, fun _ => ?_⟩
  exact (sameComponent_torusFrame_iff k j _ _).2 ⟨h, hη⟩

/-- On the flat three-torus, for the spin-c structure of a coordinate field, the negative
chamber is empty, whatever the form and the base point: every restricted perturbation lies in
the component of `η₀ + μ`. -/
theorem chamber_neg_one_torusFrame_eq
    (k : ℕ) (j : Fin 3) (μ η₀ : (x : FlatTorus 3) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ) :
    chamber isLocalFrameOn_torusFrame (torusFrame j) k μ η₀ (-1) = ∅ := by
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  ext η
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨-, -, h, hη, h1⟩
  exact hne (h1.1 ((sameComponent_torusFrame_iff k j _ _).2 ⟨h, hη⟩))

/-- Named perturbations of the flat three-torus, for the spin-c structure of a coordinate field:
the zero form is a point of the wall, and for the form with constant components `m ≠ 0` in the
coordinate frame, the form with constant components `c` lies in the positive chamber exactly
when `c ≠ 0`.  So a constant form and its negative are both positive, although the segment
joining them passes through the wall; on the half-turn manifold they never are
(`SeibergWitten.frameTwoForm_const_mem_chamber_halfTurn_iff`). -/
theorem frameTwoForm_const_mem_chamber_torus_iff
    (k : ℕ) (j : Fin 3) {m : Fin 3 → ℝ} (hm : m ≠ 0) (c : Fin 3 → ℝ) :
    frameTwoForm isLocalFrameOn_torusFrame (fun _ => c) ∈
      chamber isLocalFrameOn_torusFrame (torusFrame j) k (frameTwoForm isLocalFrameOn_torusFrame
        fun _ => m) 0 1 ↔ c ≠ 0 := by
  have hwall : (0 : (x : FlatTorus 3) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ) ∉
      restrictedPerturbations isLocalFrameOn_torusFrame (torusFrame j) k := by
    rw [← frameTwoForm_zero isLocalFrameOn_torusFrame,
      frameTwoForm_const_mem_restrictedPerturbations_torus_iff]
    exact fun h => h rfl
  constructor
  · rintro ⟨-, -, -, h, -⟩
    exact (frameTwoForm_const_mem_restrictedPerturbations_torus_iff isLocalFrameOn_torusFrame k j
      c).1 h
  · intro hc
    have h1 :=
      (frameTwoForm_const_mem_restrictedPerturbations_torus_iff isLocalFrameOn_torusFrame k j m).2
        hm
    have h2 :=
      (frameTwoForm_const_mem_restrictedPerturbations_torus_iff isLocalFrameOn_torusFrame k j c).2
        hc
    refine ⟨zero_mem_closedTwoForms isLocalFrameOn_torusFrame k, hwall, ?_, h2, fun _ => rfl,
      fun _ => ?_⟩
    · rwa [zero_add]
    · rw [zero_add, sameComponent_frameTwoForm_const_torus_iff]
      exact ⟨hm, hc⟩

/-- **The chamber of small perturbations as a positive chamber.**  For the spin-c structure of
the pillowcase field on the flat three-torus the wall does not pass through zero.  For every
point `η₀` of the wall, the positive chamber for the form `-η₀` is the chamber which contains
the zero perturbation `η₀ + (-η₀)`, the chamber of small perturbations; the first Betti number
being three, it is the whole restricted perturbation space. -/
theorem chamber_one_neg_pillowField_eq
    (k : ℕ) {η₀ : (x : FlatTorus 3) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ}
    (h₀ : η₀ ∈
      closedTwoForms isLocalFrameOn_torusFrame k)
        (h₀' : η₀ ∉ restrictedPerturbations isLocalFrameOn_torusFrame pillowField k) :
    chamber isLocalFrameOn_torusFrame pillowField k (-η₀) η₀ 1 =
      restrictedPerturbations isLocalFrameOn_torusFrame pillowField k := by
  refine Subset.antisymm (chamber_subset isLocalFrameOn_torusFrame _ k _ η₀ 1) fun η hη => ?_
  exact (mem_chamber_neg_iff isLocalFrameOn_torusFrame pillowField k h₀ h₀' η).2
    ((sameComponent_zero_pillowField_iff k η).2 hη)

/-- **A form of `c₁(det S) / 2` whose class is not zero.**  On the flat three-torus, for the
pillowcase field `cos X • e 0 + cos Y • e 1 + (sin X sin Y) • e 2`, the period over the
coordinate two-torus of the first two coordinates of the two-form `n^* (area form) / 4π` of
`c₁(det S) / 2`, the integral over the torus of its value on the coordinate fields `e 0, e 1`,
is positive: the form is closed but not exact, and its class is not zero. -/
theorem integral_halfChernForm_pillowField_torus_pos :
    0 < ∫ q, halfChernForm isLocalFrameOn_torusFrame pillowField q ![torusFrame 0 q,
      torusFrame 1 q] ∂haar 3 :=
  integral_halfChernForm_pillowField_pos isLocalFrameOn_torusFrame

/-- **The wall is the class `2π c₁(det S)`.**  Let `u` be a vector field on the flat three-torus
whose direction is differentiable and whose base gauge field has a closed curvature form of
class `L²`.  A two-form `η` is a restricted perturbation if and only if it is a closed two-form
of class `L²_k` and one of the three periods of `η - 4π ω` is not zero, where `ω` is the form
`n^* (area form) / 4π` of `c₁(det S) / 2`: the class of `η` is not `2π c₁(det S)`, which is
`2π c(σ)` in the source, and the form of `SeibergWitten.IsHalfChernClass.halfChernForm`
represents half of `c(σ)`. -/
theorem mem_restrictedPerturbations_torus_iff_halfChernForm
    (u : (x : FlatTorus 3) → TangentSpace (𝓡 3) x) (k : ℕ)
    (hd : ∀ q, MDifferentiableAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) (direction isLocalFrameOn_torusFrame u) q)
    (hF : frameTwoForm isLocalFrameOn_torusFrame (fun x i => curvature isLocalFrameOn_torusFrame u
      x 0 0 (i + 1) (i + 2)) ∈
      closedTwoForms isLocalFrameOn_torusFrame 0) (η : (x : FlatTorus 3) →
        TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ) :
    η ∈ restrictedPerturbations isLocalFrameOn_torusFrame u k ↔
      η ∈ closedTwoForms isLocalFrameOn_torusFrame k ∧
        ∃ i, ∫ q, (η q ![torusFrame (i + 1) q, torusFrame (i + 2) q]
          - 4 * Real.pi * halfChernForm isLocalFrameOn_torusFrame u q ![torusFrame (i + 1) q,
            torusFrame (i + 2) q])
            ∂haar 3 ≠ 0 :=
  mem_restrictedPerturbations_torusFrame_iff_halfChernForm isLocalFrameOn_torusFrame u k hd hF η

/-- For the pillowcase field on the flat three-torus, whose class is not zero: a two-form `η` is
a restricted perturbation if and only if it is a closed two-form of class `L²_k` and one of the
periods of `η - 4π ω` is not zero, `ω` being the form of `c₁(det S) / 2`. -/
theorem mem_restrictedPerturbations_pillowField_iff_halfChernForm
    (k : ℕ) (η : (x : FlatTorus 3) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ) :
    η ∈ restrictedPerturbations isLocalFrameOn_torusFrame pillowField k ↔
      η ∈ closedTwoForms isLocalFrameOn_torusFrame k ∧
        ∃ i, ∫ q, (η q ![torusFrame (i + 1) q, torusFrame (i + 2) q]
          - 4 * Real.pi *
            halfChernForm isLocalFrameOn_torusFrame pillowField q ![torusFrame (i + 1) q,
              torusFrame (i + 2) q])
            ∂haar 3 ≠ 0 :=
  mem_restrictedPerturbations_torusFrame_iff_halfChernForm isLocalFrameOn_torusFrame pillowField k
    (mdifferentiableAt_direction_pillowField isLocalFrameOn_torusFrame)
    (frameTwoForm_curvature_pillowField_mem_closedTwoForms isLocalFrameOn_torusFrame) η

/-- **The wall between the chambers is the class `2π c₁(det S)`.**  On the flat three-torus, for
the spin-c structure of the pillowcase field, whose class is not zero: a two-form `η` lies in a
chamber, the chamber of itself, if and only if it is a closed two-form of class `L²_k` and one
of the periods of `η - 4π ω` is not zero, where `ω` is the form `n^* (area form) / 4π` of
`c₁(det S) / 2`.  So the wall, the complement of the chambers in the closed forms, is the class
`4π [ω] = 2π c₁(det S)`, which is `2π c(σ)` in the source. -/
theorem sameComponent_self_pillowField_iff_halfChernForm
    (k : ℕ) (η : (x : FlatTorus 3) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ) :
    chamber.SameComponent isLocalFrameOn_torusFrame pillowField k η η ↔
      η ∈ closedTwoForms isLocalFrameOn_torusFrame k ∧
        ∃ i, ∫ q, (η q ![torusFrame (i + 1) q, torusFrame (i + 2) q]
          - 4 * Real.pi *
            halfChernForm isLocalFrameOn_torusFrame pillowField q ![torusFrame (i + 1) q,
              torusFrame (i + 2) q])
            ∂haar 3 ≠ 0 :=
  (sameComponent_self_iff isLocalFrameOn_torusFrame pillowField k η).trans
    (mem_restrictedPerturbations_pillowField_iff_halfChernForm k η)

/-- **A class `c₁(det S) / 2` which is not zero: twice a coordinate circle.**  On the flat
three-torus with its standard orientation, for the pillowcase field
`cos X • e 0 + cos Y • e 1 + (sin X sin Y) • e 2`, whose direction maps the two-torus of the
first two coordinates onto the unit sphere with degree two: a homology class `c` is Poincaré
dual to the class of the form `n^* (area form) / 4π` of `c₁(det S) / 2` if and only if every
integral class of `H¹` takes the same value on `c` and on twice the third coordinate circle
`t ↦ (0, 0, t)`, `0 ≤ t ≤ 1` (`Manifold.FlatTorus.coordSimplex 2 0`).  So the class is twice
that circle modulo torsion. -/
theorem isPeriodDual_halfChernForm_pillowField_torus_iff
    (c : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 3))) :
    Manifold.IsPeriodDual (𝓡 3) (FlatTorus.orientation 3)
      (halfChernForm isLocalFrameOn_torusFrame pillowField) 1 c ↔
      ∀ (η : (x : FlatTorus 3) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
        (α : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 3))) →+ ℤ),
        Manifold.HasPeriods (𝓡 3) η α →
          α c = α ((2 : ℤ) • AlgebraicTopology.cycleClass ℤ
            (AlgebraicTopology.singularChainComplexB ℤ (FlatTorus 3)) 1
            (AlgebraicTopology.singularChainComplexB.ofSimplex ℤ 1 (coordSimplex 2 0))) :=
  isPeriodDual_halfChernForm_pillowField_iff_two_zsmul isLocalFrameOn_torusFrame c

/-- The third coordinate circle of the flat three-torus is not a torsion class: the closed
one-form `dq₂`, the angular form of the character `exp (2 π i q₂)`, has integral periods, and
its period on the circle is one.  So twice the circle, the class `c₁(det S) / 2` of the
pillowcase field, is not zero modulo torsion. -/
theorem exists_hasPeriods_torus_coordSimplex :
    ∃ α : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 3))) →+ ℤ,
      Manifold.HasPeriods (𝓡 3)
          (Manifold.angularForm (𝓡 3) (torusPhase (Pi.single 2 1 : Fin 3 → ℤ))) α ∧
        α (AlgebraicTopology.cycleClass ℤ
          (AlgebraicTopology.singularChainComplexB ℤ (FlatTorus 3)) 1
          (AlgebraicTopology.singularChainComplexB.ofSimplex ℤ 1 (coordSimplex 2 0))) = 1 :=
  exists_hasPeriods_angularForm_torusPhase_single 2

/-- Something that fails: for the pillowcase field on the flat three-torus the zero homology
class is not Poincaré dual to the class of the form of `c₁(det S) / 2`, unlike for a coordinate
field. -/
theorem not_isPeriodDual_halfChernForm_pillowField_torus_zero :
    ¬ Manifold.IsPeriodDual (𝓡 3) (FlatTorus.orientation 3)
      (halfChernForm isLocalFrameOn_torusFrame pillowField) 1
      0 :=
  not_isPeriodDual_halfChernForm_pillowField_zero isLocalFrameOn_torusFrame

end Torus

section SphereFieldChamber

/-- Flat space with the coordinate frame and the field of spherical coordinates: the restricted
perturbations are all the closed two-forms of the Sobolev class.  The curvature of the base gauge
field is minus the area form of the unit sphere pulled back by the field, which is not square
integrable, so no gauge field of class `L²_1` cancels a square integrable perturbation and the
wall is empty.  Flat space is not a closed manifold, the setting of the source: the statement
describes the definition on a space of infinite volume. -/
theorem restrictedPerturbations_sphereField (k : ℕ) :
    restrictedPerturbations isLocalFrameOn_stdFrame sphereField k =
      closedTwoForms isLocalFrameOn_stdFrame k := by
  refine Subset.antisymm (fun η h => h.1) fun η h => ⟨h, ?_⟩
  rintro ⟨a, ha⟩
  refine not_exists_curvature_add_sphereField (h.1 0 1).memLp ⟨a, ?_⟩
  filter_upwards [ha] with x hx
  exact hx 2

/-- On flat space with the field of spherical coordinates, where there is no wall, two
perturbations lie in the same chamber exactly when both are closed two-forms of the Sobolev
class: the closed two-forms make up a single chamber. -/
theorem sameComponent_sphereField_iff (k : ℕ)
    (η η' : (x : Fin 3 → ℝ) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x [⋀^Fin 2]→L[ℝ] ℝ) :
    chamber.SameComponent isLocalFrameOn_stdFrame sphereField k η η' ↔
      η ∈ closedTwoForms isLocalFrameOn_stdFrame k ∧
        η' ∈ closedTwoForms isLocalFrameOn_stdFrame k := by
  constructor
  · intro h
    have h0 := h.left_mem
    have h1 := h.right_mem
    rw [restrictedPerturbations_sphereField] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨h, h'⟩
    refine chamber.SameComponent.of_segment fun s _ => ?_
    rw [restrictedPerturbations_sphereField]
    exact add_mem_closedTwoForms (smul_mem_closedTwoForms _ h) (smul_mem_closedTwoForms _ h')

/-- On flat space the zero perturbation lies in a chamber for the field of spherical
coordinates, while for a coordinate field it lies on the wall
(`SeibergWitten.not_sameComponent_zero_frame`). -/
theorem sameComponent_zero_sphereField (k : ℕ) :
    chamber.SameComponent isLocalFrameOn_stdFrame sphereField k 0 0 :=
  (sameComponent_sphereField_iff k 0 0).2
    ⟨zero_mem_closedTwoForms _ k, zero_mem_closedTwoForms _ k⟩

end SphereFieldChamber

section ClosedTorus

open Manifold.FlatTorus

/-- The third coordinate circle is not zero modulo torsion: on the flat three-torus charted
over the half-space there is a closed one-form with integral periods whose period on the third
coordinate circle is one. -/
theorem exists_hasPeriods_halfSpaceCircle_eq_one :
    ∃ (η : (x : OverHalfSpace 3 (FlatTorus 3)) → TangentSpace (𝓡∂ 3) x [⋀^Fin 1]→L[ℝ] ℝ)
      (α : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (OverHalfSpace 3 (FlatTorus 3)))) →+ ℤ),
      Manifold.HasPeriods (𝓡∂ 3) η α ∧
        α (AlgebraicTopology.cycleClass ℤ
          (AlgebraicTopology.singularChainComplexB ℤ (OverHalfSpace 3 (FlatTorus 3))) 1
          (AlgebraicTopology.singularChainComplexB.ofSimplex ℤ 1 halfSpaceCircle)) = 1 :=
  exists_hasPeriods_halfSpaceCircle

/-- Something that fails: on the flat three-torus charted over the half-space, for the
coordinate frame and the pillowcase field, the zero homology class is not Poincaré dual to the
class of the form `n^* (area form) / 4π` of `c₁(det S) / 2`, unlike for a coordinate field. -/
theorem not_isPeriodDual_halfSpacePillowField_zero :
    ¬ Manifold.IsPeriodDual (𝓡∂ 3) (OverHalfSpace.orientation 3 (FlatTorus.orientation 3))
      (halfChernForm (isLocalFrameOn_halfSpaceFrame 3) halfSpacePillowField) 1 0 :=
  not_isPeriodDual_halfChernForm_halfSpacePillowField_zero

end ClosedTorus

section Opposite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- Sign: the two-form `n^* (area form) / 2π` of the opposite vector field is the opposite
form.  The form is cubic in the direction `n`: one factor `n` and two factors `dn`. -/
theorem detChernForm_neg (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) :
    detChernForm he (fun x => -u x) = -detChernForm he u := by
  funext x
  have hd : ∀ (j : Fin 3) (v : E),
      (show E →L[ℝ] ℝ from mfderiv I 𝓘(ℝ) (fun z => direction he (fun x => -u x) z j) x) v =
        -(show E →L[ℝ] ℝ from mfderiv I 𝓘(ℝ) (fun z => direction he u z j) x) v := by
    intro j v
    have h1 : (fun z => direction he (fun x => -u x) z j) = -fun z => direction he u z j := by
      funext z
      rw [direction_neg]
      rfl
    rw [h1, mfderiv_neg]
    rfl
  ext m
  have hm : m = ![m 0, m 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hm]
  refine (smul_sum_smul_wedgeOneAt_apply (E := E) (2 * Real.pi)⁻¹
    (direction he (fun x => -u x) x)
    (fun i => mfderiv I 𝓘(ℝ) (fun z => direction he (fun x => -u x) z (i + 1)) x)
    (fun i => mfderiv I 𝓘(ℝ) (fun z => direction he (fun x => -u x) z (i + 2)) x)
    (m 0) (m 1)).trans ?_
  refine Eq.trans ?_ (congrArg Neg.neg (smul_sum_smul_wedgeOneAt_apply (E := E) (2 * Real.pi)⁻¹
    (direction he u x)
    (fun i => mfderiv I 𝓘(ℝ) (fun z => direction he u z (i + 1)) x)
    (fun i => mfderiv I 𝓘(ℝ) (fun z => direction he u z (i + 2)) x) (m 0) (m 1))).symm
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h0 := hd (i + 1) (m 0)
  have h1 := hd (i + 1) (m 1)
  have h2 := hd (i + 2) (m 0)
  have h3 := hd (i + 2) (m 1)
  simp only at h0 h1 h2 h3
  rw [h0, h1, h2, h3, direction_neg, Pi.neg_apply]
  ring

/-- Sign: the two-form `n^* (area form) / 4π` of the opposite vector field is the opposite
form. -/
theorem halfChernForm_neg (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) :
    halfChernForm he (fun x => -u x) = -halfChernForm he u := by
  funext x
  rw [halfChernForm_eq_smul, detChernForm_neg]
  exact smul_neg _ _

end Opposite

section Link

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold (𝓡∂ 3) M]

/-- Link between the chamber invariant of a homology class (`SeibergWitten.IsChamberInvariant`)
and the limit invariant of a cohomology class (`SeibergWitten.IsLimitInvariant`).  Each is a
count of monopoles of the spin-c structure for a suitable perturbation; so where the count does
not depend on the data (`SeibergWitten.CountsAgree`) the two have the same value, whatever the
class `t`, the metric and the map `φ`. -/
theorem IsLimitInvariant.eq_of_isChamberInvariant {o : Manifold.Orientation (𝓡∂ 3) M}
    {g : Sanity.Metric M} {φ : C^∞⟮𝓡∂ 3, M; 𝓡 1, Circle⟯}
    {t : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}
    {S : SmoothEulerStructure (𝓡∂ 3) M} {n m : ℤ}
    (hA : CountsAgree o) (h : IsLimitInvariant g o φ S n) (h' : IsChamberInvariant o S t m) :
    n = m :=
  h'.exists_isCount.elim fun _ hη => h.eq_of_isCount hA hη

/-- Link between the chamber invariant of a homology class (`SeibergWitten.IsChamberInvariant`)
and the count in a chamber (`SeibergWitten.IsChamberCount`): where the count does not depend
on the data (`SeibergWitten.CountsAgree`) the two have the same value, whatever the class `t`,
the form `μ`, the point `η₀` and the sign. -/
theorem IsChamberCount.eq_of_isChamberInvariant {o : Manifold.Orientation (𝓡∂ 3) M}
    {t : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}
    {S : SmoothEulerStructure (𝓡∂ 3) M}
    {μ η₀ : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 2]→L[ℝ] ℝ} {s : ℤˣ} {n m : ℤ}
    (hA : CountsAgree o) (h : IsChamberCount o S μ η₀ s n) (h' : IsChamberInvariant o S t m) :
    n = m :=
  h'.exists_isCount.elim fun _ hη => h.eq_of_isCount hA hη

end Link

section HalfTurn

open MeasureTheory

/-- The twisted frame of the half-turn manifold is orthonormal for its flat metric, so the
volume and the Sobolev classes of the frame are those of the flat metric. -/
theorem metric_inner_frame_halfTurn (Q : HalfTurn) (i j : Fin 3) :
    HalfTurn.metric.inner Q (HalfTurn.frame i Q) (HalfTurn.frame j Q) = if i = j then 1 else 0 :=
  HalfTurn.inner_frame i j Q

/-- On the half-turn manifold the forms with constant components in the twisted frame are closed
two-forms of every Sobolev class: the fields of the frame are divergence free. -/
theorem frameTwoForm_const_mem_closedTwoForms_halfTurn
    (k : ℕ) (c₀ : Fin 3 → ℝ) :
    frameTwoForm HalfTurn.isLocalFrameOn_frame (fun _ => c₀) ∈
      closedTwoForms HalfTurn.isLocalFrameOn_frame k := by
  rw [frameTwoForm_mem_closedTwoForms_iff_of_contMDiff HalfTurn.isLocalFrameOn_frame k
    (c := fun _ => c₀) (fun i => contMDiff_const)]
  intro Q
  simp [frameDeriv_fun_const, HalfTurn.frameDivergence_frame]

/-- The period of the form with constant components `c₀` in the twisted frame of the half-turn
manifold is `c₀ 0` times the volume of the manifold, which is positive. -/
theorem integral_frameTwoForm_const_halfTurn
    (c₀ : Fin 3 → ℝ) :
    0 < (frameVolume HalfTurn.frame).real univ ∧
      ∫ Q, frameTwoForm HalfTurn.isLocalFrameOn_frame (fun _ => c₀) Q
          ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q]
          ∂frameVolume HalfTurn.frame =
        (frameVolume HalfTurn.frame).real univ * c₀ 0 := by
  have hpos := isOpenPosMeasure_frameVolume HalfTurn.isLocalFrameOn_frame
  have h1 : ∀ Q : HalfTurn, frameTwoForm HalfTurn.isLocalFrameOn_frame (fun _ => c₀) Q
      ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] = c₀ 0 :=
    fun Q => frameTwoForm_apply_succ HalfTurn.isLocalFrameOn_frame (fun _ => c₀) Q 0
  refine ⟨?_, ?_⟩
  · have hne : frameVolume HalfTurn.frame univ ≠ 0 :=
      (isOpen_univ.measure_pos _ ⟨HalfTurn.mk 0, mem_univ _⟩).ne'
    exact ENNReal.toReal_pos hne (measure_ne_top _ _)
  · simp only [h1, integral_const, smul_eq_mul]

/-- **Off the hyperplane of the half-turn manifold.**  The half-turn manifold is a closed flat
three-manifold with first Betti number one.  For its twisted frame `e` and the spin-c structure
of the field `e 0`, a closed two-form whose period, the integral of `η (e 1, e 2)` over the
manifold, is not zero is a restricted perturbation: the wall lies in the hyperplane of the
closed forms with period zero. -/
theorem mem_restrictedPerturbations_halfTurn_of_integral_ne_zero
    (k : ℕ) {η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : η ∈ closedTwoForms HalfTurn.isLocalFrameOn_frame k)
    (h : ∫ Q, η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q]
      ∂frameVolume HalfTurn.frame ≠ 0) :
    η ∈ restrictedPerturbations HalfTurn.isLocalFrameOn_frame (HalfTurn.frame 0) k := by
  by_contra hne
  exact h (integral_halfTurn_eq_zero_of_notMem_restrictedPerturbations
      HalfTurn.isLocalFrameOn_frame k
    hη hne)

/-- **Each open half-space of the half-turn manifold lies in one chamber.**  On the half-turn
manifold, for its twisted frame `e` and the spin-c structure of the field `e 0`, two closed
two-forms whose periods, the integrals of `η (e 1, e 2)`, are non-zero of the same sign lie in
the same chamber: the period is affine along the segment joining them and does not vanish on
it. -/
theorem sameComponent_halfTurn_of_integral_mul_pos
    (k : ℕ) {η η' : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : η ∈ closedTwoForms HalfTurn.isLocalFrameOn_frame k)
    (hη' : η' ∈ closedTwoForms HalfTurn.isLocalFrameOn_frame k)
    (h : 0 < (∫ Q, η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q]
        ∂frameVolume HalfTurn.frame) *
      ∫ Q, η' Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q]
        ∂frameVolume HalfTurn.frame) :
    chamber.SameComponent HalfTurn.isLocalFrameOn_frame (HalfTurn.frame 0) k η η' := by
  refine chamber.SameComponent.of_segment fun s hs => ?_
  refine mem_restrictedPerturbations_halfTurn_of_integral_ne_zero k
    (add_mem_closedTwoForms (smul_mem_closedTwoForms _ hη)
      (smul_mem_closedTwoForms _ hη')) ?_
  rw [integral_add_smul_halfTurn hη hη' s]
  rcases mul_pos_iff.mp h with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · rcases eq_or_lt_of_le hs.1 with h2 | h2
    · rw [← h2]
      simpa using hp.ne'
    · have := mul_nonneg (sub_nonneg.mpr hs.2) hp.le
      have := mul_pos h2 hq
      linarith
  · rcases eq_or_lt_of_le hs.1 with h2 | h2
    · rw [← h2]
      simpa using hp.ne
    · have := mul_nonneg (sub_nonneg.mpr hs.2) (neg_pos.mpr hp).le
      have := mul_pos h2 (neg_pos.mpr hq)
      intro h0
      linarith

/-- **The wall of the half-turn manifold is a hyperplane.**  On the half-turn manifold, a closed
flat three-manifold with first Betti number one, for its twisted frame `e` and the spin-c
structure of the field `e 0`, a two-form is a restricted perturbation exactly when it is a
closed two-form of the Sobolev class whose period, the integral of `η (e 1, e 2)` over the
manifold, is not zero.  The wall is the hyperplane of the closed forms of period zero, as in
the source for first Betti number one; on the three-torus it has codimension three
(`SeibergWitten.mem_restrictedPerturbations_torus_iff`).  The closed forms of period zero are
exactly the exterior derivatives of the one-forms of class `L²_1`, so the closed forms modulo
these make up a line: the second Betti number of the half-turn manifold, equal to the first,
is one. -/
theorem mem_restrictedPerturbations_halfTurn_iff
    (k : ℕ) (η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) :
    η ∈ restrictedPerturbations HalfTurn.isLocalFrameOn_frame (HalfTurn.frame 0) k ↔
      η ∈ closedTwoForms HalfTurn.isLocalFrameOn_frame k ∧
        ∫ Q, η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame ≠ 0 := by
  constructor
  · intro h
    exact ⟨h.1, fun h0 =>
      notMem_restrictedPerturbations_halfTurn_of_integral_eq_zero HalfTurn.isLocalFrameOn_frame k
        h.1 h0 h⟩
  · rintro ⟨hη, h⟩
    exact mem_restrictedPerturbations_halfTurn_of_integral_ne_zero k hη h

/-- **Two chambers on the half-turn manifold.**  On the half-turn manifold, for its twisted frame
`e` and the spin-c structure of the field `e 0`, two perturbations lie in the same chamber
exactly when both are closed two-forms of the Sobolev class and their periods, the integrals of
`η (e 1, e 2)`, are non-zero of the same sign.  The chambers are the two open half-spaces
bounded by the hyperplane of period zero, the description of the source for first Betti number
one; the period is a linear form on the closed forms, extended to all forms to apply
`SeibergWitten.sameComponent_iff_of_wall_eq_hyperplane`. -/
theorem sameComponent_halfTurn_iff
    (k : ℕ) (η η' : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) :
    chamber.SameComponent HalfTurn.isLocalFrameOn_frame (HalfTurn.frame 0) k η η' ↔
      η ∈ closedTwoForms HalfTurn.isLocalFrameOn_frame k ∧ η' ∈
        closedTwoForms HalfTurn.isLocalFrameOn_frame k ∧
        0 < (∫ Q, η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame) *
          ∫ Q, η' Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame := by
  -- the period, a linear form on the closed forms, extended to all forms
  let S : Submodule ℝ ((Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) :=
    { carrier := closedTwoForms HalfTurn.isLocalFrameOn_frame k
      add_mem' := fun h h' => add_mem_closedTwoForms h h'
      zero_mem' := zero_mem_closedTwoForms HalfTurn.isLocalFrameOn_frame k
      smul_mem' := fun t _ h => smul_mem_closedTwoForms t h }
  let p : S →ₗ[ℝ] ℝ :=
    { toFun := fun α => ∫ Q, α.1 Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q]
        ∂frameVolume HalfTurn.frame
      map_add' := fun α β =>
        integral_add (integrable_apply_halfTurn α.2 1 2) (integrable_apply_halfTurn β.2 1 2)
      map_smul' := fun t α => integral_const_mul t _ }
  obtain ⟨ℓ, hℓ⟩ := LinearMap.exists_extend p
  have hℓ' : ∀ α (hα : α ∈ closedTwoForms HalfTurn.isLocalFrameOn_frame k), ℓ α =
      ∫ Q, α Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame :=
    fun α hα => LinearMap.congr_fun hℓ ⟨α, hα⟩
  have hwall : ∀ α ∈ closedTwoForms HalfTurn.isLocalFrameOn_frame k,
      α ∈ restrictedPerturbations HalfTurn.isLocalFrameOn_frame (HalfTurn.frame 0) k ↔ ℓ α ≠ 0 := by
    intro α hα
    rw [mem_restrictedPerturbations_halfTurn_iff, hℓ' α hα]
    exact and_iff_right hα
  constructor
  · intro h
    have hc := h.left_mem.1
    have hc' := h.right_mem.1
    have h1 :=
      (sameComponent_iff_of_wall_eq_hyperplane HalfTurn.isLocalFrameOn_frame (HalfTurn.frame 0) k ℓ
        0 hwall
      hc hc').1 h
    rw [sub_zero, sub_zero, hℓ' η hc, hℓ' η' hc'] at h1
    exact ⟨hc, hc', h1⟩
  · rintro ⟨hc, hc', h⟩
    exact sameComponent_halfTurn_of_integral_mul_pos k hc hc' h

/-- On the half-turn manifold the form with constant components `c` in the twisted frame is a
restricted perturbation exactly when `c 0`, its value on the fields `e 1, e 2`, is not zero: the
wall meets the constant forms in a plane, whereas on the three-torus it meets them in the zero
form only. -/
theorem frameTwoForm_const_mem_restrictedPerturbations_halfTurn_iff
    (k : ℕ) (c : Fin 3 → ℝ) :
    frameTwoForm HalfTurn.isLocalFrameOn_frame (fun _ => c) ∈
      restrictedPerturbations HalfTurn.isLocalFrameOn_frame (HalfTurn.frame 0) k ↔
      c 0 ≠ 0 := by
  obtain ⟨hv, hc⟩ := integral_frameTwoForm_const_halfTurn c
  rw [mem_restrictedPerturbations_halfTurn_iff, hc]
  constructor
  · rintro ⟨-, h⟩ h0
    exact h (by rw [h0, mul_zero])
  · intro h
    exact ⟨frameTwoForm_const_mem_closedTwoForms_halfTurn k c, mul_ne_zero hv.ne' h⟩

/-- Named perturbations of the half-turn manifold: the forms with constant components `c`, `c'`
in the twisted frame lie in the same chamber exactly when their first components `c 0` and
`c' 0`, their values on the fields `e 1, e 2`, are non-zero of the same sign.  For instance the
form `θ 1 ∧ θ 2` of the dual coframe and its double lie in one chamber. -/
theorem sameComponent_frameTwoForm_const_halfTurn_iff
    (k : ℕ) (c c' : Fin 3 → ℝ) :
    chamber.SameComponent HalfTurn.isLocalFrameOn_frame (HalfTurn.frame 0) k
      (frameTwoForm HalfTurn.isLocalFrameOn_frame fun _ => c)
        (frameTwoForm HalfTurn.isLocalFrameOn_frame fun _ => c') ↔ 0 < c 0 * c' 0 := by
  obtain ⟨hv, hc⟩ := integral_frameTwoForm_const_halfTurn c
  obtain ⟨-, hc'⟩ := integral_frameTwoForm_const_halfTurn c'
  rw [sameComponent_halfTurn_iff, hc, hc']
  have h1 : (frameVolume HalfTurn.frame).real univ * c 0 *
      ((frameVolume HalfTurn.frame).real univ * c' 0) =
      (frameVolume HalfTurn.frame).real univ ^ 2 * (c 0 * c' 0) := by ring
  rw [h1]
  have h2 : 0 < (frameVolume HalfTurn.frame).real univ ^ 2 := by positivity
  constructor
  · rintro ⟨-, -, h⟩
    exact pos_of_mul_pos_right h h2.le
  · intro h
    exact ⟨frameTwoForm_const_mem_closedTwoForms_halfTurn k c,
      frameTwoForm_const_mem_closedTwoForms_halfTurn k c', mul_pos h2 h⟩

/-- On the half-turn manifold a form with constant components and its negative never lie in
the same chamber: the segment joining them crosses the wall, and no path goes round a
hyperplane.  On the three-torus they lie in one chamber
(`SeibergWitten.sameComponent_frameTwoForm_const_neg_torus`). -/
theorem not_sameComponent_frameTwoForm_const_neg_halfTurn
    (k : ℕ) (c : Fin 3 → ℝ) :
    ¬ chamber.SameComponent HalfTurn.isLocalFrameOn_frame (HalfTurn.frame 0) k
      (frameTwoForm HalfTurn.isLocalFrameOn_frame fun _ => c)
        (frameTwoForm HalfTurn.isLocalFrameOn_frame fun _ => -c) := by
  rw [sameComponent_frameTwoForm_const_halfTurn_iff, Pi.neg_apply, mul_neg, not_lt,
    neg_nonpos]
  exact mul_self_nonneg (c 0)

/-- **Exactly two chambers on the half-turn manifold.**  Every restricted perturbation lies in
the chamber of the form `θ 1 ∧ θ 2` of the coframe dual to the twisted frame or in the chamber
of `-θ 1 ∧ θ 2`, and not in both: the first when its period is positive, the second when it is
negative. -/
theorem sameComponent_halfTurn_xor
    (k : ℕ) {η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : η ∈ restrictedPerturbations HalfTurn.isLocalFrameOn_frame (HalfTurn.frame 0) k) :
    Xor (chamber.SameComponent HalfTurn.isLocalFrameOn_frame (HalfTurn.frame 0) k η
        (frameTwoForm HalfTurn.isLocalFrameOn_frame fun _ => Pi.single 0 1))
      (chamber.SameComponent HalfTurn.isLocalFrameOn_frame (HalfTurn.frame 0) k η
        (frameTwoForm HalfTurn.isLocalFrameOn_frame fun _ => Pi.single 0 (-1))) := by
  obtain ⟨hcl, hne⟩ := (mem_restrictedPerturbations_halfTurn_iff k η).1 hη
  obtain ⟨hv, h1⟩ := integral_frameTwoForm_const_halfTurn (Pi.single 0 1)
  obtain ⟨-, h2⟩ := integral_frameTwoForm_const_halfTurn (Pi.single 0 (-1))
  rw [sameComponent_halfTurn_iff, sameComponent_halfTurn_iff, h1, h2, Pi.single_eq_same,
    Pi.single_eq_same, mul_one, mul_neg, mul_one]
  have hc1 := frameTwoForm_const_mem_closedTwoForms_halfTurn k (Pi.single 0 1)
  have hc2 := frameTwoForm_const_mem_closedTwoForms_halfTurn k (Pi.single 0 (-1))
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · refine Or.inr ⟨⟨hcl, hc2, by nlinarith⟩, ?_⟩
    rintro ⟨-, -, h⟩
    nlinarith
  · refine Or.inl ⟨⟨hcl, hc1, by nlinarith⟩, ?_⟩
    rintro ⟨-, -, h⟩
    nlinarith

/-- **The positive chamber on the half-turn manifold.**  Let `η₀` and `η₀'` be closed two-forms
of period zero, points of the wall, and let `μ` be a closed two-form whose period is not zero:
it orients the second cohomology.  Then `η₀' + t μ` lies in the chamber of `η₀ + μ` exactly
when `t > 0`.  So the positive chamber of the source, the chamber of `η₀ + μ`, does not depend
on the point `η₀` of the wall nor on the positive multiple of `μ`, and `η₀ - μ` lies in the
other chamber. -/
theorem sameComponent_add_smul_halfTurn_iff
    (k : ℕ) {η₀ η₀' μ : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ}
    (hη₀ : η₀ ∈ closedTwoForms HalfTurn.isLocalFrameOn_frame k) (hη₀' : η₀' ∈
      closedTwoForms HalfTurn.isLocalFrameOn_frame k)
    (hμ : μ ∈ closedTwoForms HalfTurn.isLocalFrameOn_frame k)
    (h₀ : ∫ Q, η₀ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame = 0)
    (h₀' : ∫ Q, η₀' Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame = 0)
    (hμ' : ∫ Q, μ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame ≠ 0)
    (t : ℝ) :
    chamber.SameComponent HalfTurn.isLocalFrameOn_frame (HalfTurn.frame 0) k (η₀ + μ) (η₀' + t • μ)
      ↔ 0 < t := by
  have hμt := smul_mem_closedTwoForms t hμ
  have e1 : ∫ Q, (η₀ + μ) Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q]
      ∂frameVolume HalfTurn.frame =
      ∫ Q, μ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame := by
    have h := integral_add (integrable_apply_halfTurn hη₀ 1 2) (integrable_apply_halfTurn hμ 1 2)
    rw [h₀, zero_add] at h
    exact h
  have e2 : ∫ Q, (η₀' + t • μ) Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q]
      ∂frameVolume HalfTurn.frame =
      t * ∫ Q, μ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame := by
    have h := integral_add (integrable_apply_halfTurn hη₀' 1 2)
      (integrable_apply_halfTurn hμt 1 2)
    rw [h₀', zero_add] at h
    exact h.trans (integral_const_mul t _)
  rw [sameComponent_halfTurn_iff, e1, e2]
  have h2 : 0 < (∫ Q, μ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q]
      ∂frameVolume HalfTurn.frame) ^ 2 := by positivity
  constructor
  · rintro ⟨-, -, h⟩
    nlinarith
  · intro h
    exact ⟨add_mem_closedTwoForms hη₀ hμ, add_mem_closedTwoForms hη₀' hμt, by nlinarith⟩

/-- **The two chambers of the half-turn manifold.**  On the half-turn manifold, a closed flat
three-manifold with first Betti number one, for its twisted frame `e` and the spin-c structure
of the field `e 0`, let `η₀` be a closed two-form of period zero, a point of the wall, and `μ`
a closed two-form.  A perturbation lies in the chamber of sign `s` exactly when it is a closed
two-form of the Sobolev class and `s` times the product of its period, the integral of
`η (e 1, e 2)`, with the period of `μ` is positive: the positive chamber is the open half-space
into which `μ` points, the negative chamber is the other one, and both are empty when the
period of `μ` is zero. -/
theorem mem_chamber_halfTurn_iff
    (k : ℕ) {η₀ μ : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ}
    (hη₀ : η₀ ∈ closedTwoForms HalfTurn.isLocalFrameOn_frame k) (hμ : μ ∈
      closedTwoForms HalfTurn.isLocalFrameOn_frame k)
    (h₀ : ∫ Q, η₀ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame = 0)
    (s : ℤˣ) (η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) :
    η ∈ chamber HalfTurn.isLocalFrameOn_frame (HalfTurn.frame 0) k μ η₀ s ↔
      η ∈ closedTwoForms HalfTurn.isLocalFrameOn_frame k ∧ 0 < ((s : ℤ) : ℝ) *
        ((∫ Q, μ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame) *
          ∫ Q, η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame) := by
  -- the period, a linear form on the closed forms, extended to all forms
  let S : Submodule ℝ ((Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) :=
    { carrier := closedTwoForms HalfTurn.isLocalFrameOn_frame k
      add_mem' := fun h h' => add_mem_closedTwoForms h h'
      zero_mem' := zero_mem_closedTwoForms HalfTurn.isLocalFrameOn_frame k
      smul_mem' := fun t _ h => smul_mem_closedTwoForms t h }
  let p : S →ₗ[ℝ] ℝ :=
    { toFun := fun α => ∫ Q, α.1 Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q]
        ∂frameVolume HalfTurn.frame
      map_add' := fun α β =>
        integral_add (integrable_apply_halfTurn α.2 1 2) (integrable_apply_halfTurn β.2 1 2)
      map_smul' := fun t α => integral_const_mul t _ }
  obtain ⟨ℓ, hℓ⟩ := LinearMap.exists_extend p
  have hℓ' : ∀ α (hα : α ∈ closedTwoForms HalfTurn.isLocalFrameOn_frame k), ℓ α =
      ∫ Q, α Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame :=
    fun α hα => LinearMap.congr_fun hℓ ⟨α, hα⟩
  have hwall : ∀ α ∈ closedTwoForms HalfTurn.isLocalFrameOn_frame k,
      α ∈ restrictedPerturbations HalfTurn.isLocalFrameOn_frame (HalfTurn.frame 0) k ↔ ℓ α ≠ 0 := by
    intro α hα
    rw [mem_restrictedPerturbations_halfTurn_iff, hℓ' α hα]
    exact and_iff_right hα
  rw [mem_chamber_iff_of_wall_eq_hyperplane HalfTurn.isLocalFrameOn_frame (HalfTurn.frame 0) k ℓ 0
      hwall hη₀
    ((hℓ' η₀ hη₀).trans h₀) hμ, hℓ' μ hμ, sub_zero]
  exact and_congr_right fun hη => by rw [hℓ' η hη]

/-- **The choices are harmless on the half-turn manifold.**  The chamber of sign `s` is the same
for any two points `η₀`, `η₀'` of the wall, closed two-forms of period zero, and any two closed
two-forms `μ`, `μ'` whose periods are non-zero of the same sign: it depends only on the
orientation of the second cohomology, as in the source. -/
theorem chamber_halfTurn_eq
    (k : ℕ) {η₀ η₀' μ μ' : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ}
    (hη₀ : η₀ ∈ closedTwoForms HalfTurn.isLocalFrameOn_frame k) (hη₀' : η₀' ∈
      closedTwoForms HalfTurn.isLocalFrameOn_frame k)
    (hμ : μ ∈ closedTwoForms HalfTurn.isLocalFrameOn_frame k) (hμ' : μ' ∈
      closedTwoForms HalfTurn.isLocalFrameOn_frame k)
    (h₀ : ∫ Q, η₀ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame = 0)
    (h₀' : ∫ Q, η₀' Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame = 0)
    (h : 0 < (∫ Q, μ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame) *
      ∫ Q, μ' Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame)
    (s : ℤˣ) :
    chamber HalfTurn.isLocalFrameOn_frame (HalfTurn.frame 0) k μ' η₀' s =
      chamber HalfTurn.isLocalFrameOn_frame (HalfTurn.frame 0) k μ η₀ s := by
  ext η
  rw [mem_chamber_halfTurn_iff k hη₀' hμ' h₀', mem_chamber_halfTurn_iff k hη₀ hμ h₀]
  refine and_congr_right fun _ => ?_
  generalize (∫ Q, μ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q]
    ∂frameVolume HalfTurn.frame) = a at h ⊢
  generalize (∫ Q, μ' Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q]
    ∂frameVolume HalfTurn.frame) = a' at h ⊢
  generalize (∫ Q, η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q]
    ∂frameVolume HalfTurn.frame) = b
  generalize ((s : ℤ) : ℝ) = t
  have key : ∀ x y : ℝ, 0 < x * y → 0 < t * (x * b) → 0 < t * (y * b) := by
    intro x y hxy hx
    have h1 : 0 < x * y * (t * (x * b)) := mul_pos hxy hx
    have h2 : x * y * (t * (x * b)) = x ^ 2 * (t * (y * b)) := by ring
    rw [h2] at h1
    exact pos_of_mul_pos_right h1 (sq_nonneg x)
  exact ⟨key a' a (by rwa [mul_comm]), key a a' h⟩

/-- **The opposite orientation exchanges the chambers of the half-turn manifold.**  For a point
`η₀` of the wall and a closed two-form `μ`, the chamber of sign `s` for `-μ` is the chamber of
sign `-s` for `μ`: the negative chamber is the positive chamber for the opposite orientation,
and there are exactly two chambers. -/
theorem chamber_neg_halfTurn
    (k : ℕ) {η₀ μ : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ}
    (hη₀ : η₀ ∈ closedTwoForms HalfTurn.isLocalFrameOn_frame k) (hμ : μ ∈
      closedTwoForms HalfTurn.isLocalFrameOn_frame k)
    (h₀ : ∫ Q, η₀ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame = 0)
    (s : ℤˣ) :
    chamber HalfTurn.isLocalFrameOn_frame (HalfTurn.frame 0) k (-μ) η₀ s =
      chamber HalfTurn.isLocalFrameOn_frame (HalfTurn.frame 0) k μ η₀ (-s) := by
  have hμn : -μ ∈ closedTwoForms HalfTurn.isLocalFrameOn_frame k := by
    have h := smul_mem_closedTwoForms (-1 : ℝ) hμ
    have h1 : (-1 : ℝ) • μ = -μ := neg_one_smul ℝ μ
    rwa [h1] at h
  have e1 : ∫ Q, (-μ) Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame =
      -∫ Q, μ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame :=
    integral_neg _
  ext η
  rw [mem_chamber_halfTurn_iff k hη₀ hμn h₀, mem_chamber_halfTurn_iff k hη₀ hμ h₀,
    e1, Units.val_neg, Int.cast_neg]
  refine and_congr_right fun _ => ?_
  rw [neg_mul, mul_neg, neg_mul]

/-- Named perturbations of the half-turn manifold.  The form with constant components `w` in
the twisted frame is a point of the wall when `w 0 = 0`.  For the orientation given by the form
with constant components `m`, the form with constant components `c` lies in the chamber of sign
`s` exactly when `s (m 0) (c 0) > 0`.  For instance, for the orientation of the form
`θ 1 ∧ θ 2` of the dual coframe, this form and its double are positive and its negative is
negative. -/
theorem frameTwoForm_const_mem_chamber_halfTurn_iff
    (k : ℕ) (m c : Fin 3 → ℝ) {w : Fin 3 → ℝ} (hw : w 0 = 0) (s : ℤˣ) :
    frameTwoForm HalfTurn.isLocalFrameOn_frame (fun _ => c) ∈
      chamber HalfTurn.isLocalFrameOn_frame (HalfTurn.frame 0) k
        (frameTwoForm HalfTurn.isLocalFrameOn_frame fun _ => m)
          (frameTwoForm HalfTurn.isLocalFrameOn_frame fun _ => w) s ↔
      0 < ((s : ℤ) : ℝ) * (m 0 * c 0) := by
  obtain ⟨hv, hm⟩ := integral_frameTwoForm_const_halfTurn m
  obtain ⟨-, hc⟩ := integral_frameTwoForm_const_halfTurn c
  obtain ⟨-, hw'⟩ := integral_frameTwoForm_const_halfTurn w
  rw [hw, mul_zero] at hw'
  rw [mem_chamber_halfTurn_iff k
    (frameTwoForm_const_mem_closedTwoForms_halfTurn k w)
    (frameTwoForm_const_mem_closedTwoForms_halfTurn k m) hw', hm, hc]
  have h1 : ((s : ℤ) : ℝ) * ((frameVolume HalfTurn.frame).real univ * m 0 *
      ((frameVolume HalfTurn.frame).real univ * c 0)) =
      (frameVolume HalfTurn.frame).real univ ^ 2 * (((s : ℤ) : ℝ) * (m 0 * c 0)) := by ring
  rw [h1]
  have h2 : 0 < (frameVolume HalfTurn.frame).real univ ^ 2 := by positivity
  exact ⟨fun h => pos_of_mul_pos_right h.2 h2.le,
    fun h => ⟨frameTwoForm_const_mem_closedTwoForms_halfTurn k c, mul_pos h2 h⟩⟩

/-- **The form `η₀ + μ` of the source.**  On the half-turn manifold, for a closed two-form `η₀`
of period zero, a point of the wall, and a closed two-form `μ`, the form `η₀ + μ` lies in the
chamber of sign `s` exactly when `s = 1` and the period of `μ` is not zero: for a form `μ`
whose class is not zero, `η₀ + μ` does not lie on the wall, as the source notes; it lies in the
positive chamber and never in the negative one. -/
theorem add_mem_chamber_halfTurn_iff
    (k : ℕ) {η₀ μ : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ}
    (hη₀ : η₀ ∈ closedTwoForms HalfTurn.isLocalFrameOn_frame k) (hμ : μ ∈
      closedTwoForms HalfTurn.isLocalFrameOn_frame k)
    (h₀ : ∫ Q, η₀ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame = 0)
    (s : ℤˣ) :
    η₀ + μ ∈ chamber HalfTurn.isLocalFrameOn_frame (HalfTurn.frame 0) k μ η₀ s ↔ s = 1 ∧
      ∫ Q, μ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame ≠ 0 := by
  have e1 : ∫ Q, (η₀ + μ) Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q]
      ∂frameVolume HalfTurn.frame =
      ∫ Q, μ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame := by
    have h := integral_add (integrable_apply_halfTurn hη₀ 1 2) (integrable_apply_halfTurn hμ 1 2)
    rw [h₀, zero_add] at h
    exact h
  rw [mem_chamber_halfTurn_iff k hη₀ hμ h₀, e1]
  generalize (∫ Q, μ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q]
    ∂frameVolume HalfTurn.frame) = p
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp only [Units.val_one, Int.cast_one, one_mul, true_and]
    exact ⟨fun h => mul_self_pos.mp h.2,
      fun h => ⟨add_mem_closedTwoForms hη₀ hμ, mul_self_pos.mpr h⟩⟩
  · have hne : (-1 : ℤˣ) ≠ 1 := by decide
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
    constructor
    · rintro ⟨-, h⟩
      nlinarith [mul_self_nonneg p]
    · rintro ⟨h, -⟩
      exact (hne h).elim

/-- **Crossing the wall of the half-turn manifold.**  For closed two-forms `η₀`, `η₀'` of period
zero, points of the wall, and a closed two-form `μ`, the perturbation `η₀' + t μ` lies in the
chamber of sign `s` exactly when `s t > 0` and the period of `μ` is not zero: the line
`t ↦ η₀' + t μ` meets the wall at `t = 0` only, and passes there from the negative chamber into
the positive chamber. -/
theorem add_smul_mem_chamber_halfTurn_iff
    (k : ℕ) {η₀ η₀' μ : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ}
    (hη₀ : η₀ ∈ closedTwoForms HalfTurn.isLocalFrameOn_frame k) (hη₀' : η₀' ∈
      closedTwoForms HalfTurn.isLocalFrameOn_frame k)
    (hμ : μ ∈ closedTwoForms HalfTurn.isLocalFrameOn_frame k)
    (h₀ : ∫ Q, η₀ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame = 0)
    (h₀' : ∫ Q, η₀' Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame = 0)
    (s : ℤˣ) (t : ℝ) :
    η₀' + t • μ ∈ chamber HalfTurn.isLocalFrameOn_frame (HalfTurn.frame 0) k μ η₀ s ↔
      0 < ((s : ℤ) : ℝ) * t ∧
      ∫ Q, μ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame ≠ 0 := by
  have hμt := smul_mem_closedTwoForms t hμ
  have e2 : ∫ Q, (η₀' + t • μ) Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q]
      ∂frameVolume HalfTurn.frame =
      t * ∫ Q, μ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame := by
    have h := integral_add (integrable_apply_halfTurn hη₀' 1 2)
      (integrable_apply_halfTurn hμt 1 2)
    rw [h₀', zero_add] at h
    exact h.trans (integral_const_mul t _)
  rw [mem_chamber_halfTurn_iff k hη₀ hμ h₀, e2]
  generalize (∫ Q, μ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q]
    ∂frameVolume HalfTurn.frame) = p
  have h1 : ((s : ℤ) : ℝ) * (p * (t * p)) = ((s : ℤ) : ℝ) * t * p ^ 2 := by ring
  rw [h1]
  constructor
  · rintro ⟨-, h⟩
    have hp : p ≠ 0 := fun h0 => by
      rw [h0] at h
      simp at h
    exact ⟨pos_of_mul_pos_left h (sq_nonneg _), hp⟩
  · rintro ⟨h, hp⟩
    have h2 : 0 < p ^ 2 := by positivity
    exact ⟨add_mem_closedTwoForms hη₀' hμt, mul_pos h h2⟩

/-- **The wall of the half-turn manifold.**  For a closed two-form `η₀` of period zero and a
closed two-form `μ` whose period is not zero, a closed two-form of the Sobolev class lies in
neither chamber exactly when its period vanishes: the wall, the complement of the two chambers
in the closed forms, is the hyperplane of the closed forms of period zero, an affine subspace
of codimension one as in the source. -/
theorem forall_notMem_chamber_halfTurn_iff
    (k : ℕ) {η₀ μ η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ}
    (hη₀ : η₀ ∈ closedTwoForms HalfTurn.isLocalFrameOn_frame k) (hμ : μ ∈
      closedTwoForms HalfTurn.isLocalFrameOn_frame k)
    (h₀ : ∫ Q, η₀ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame = 0)
    (hμ' : ∫ Q, μ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame ≠ 0)
    (hη : η ∈ closedTwoForms HalfTurn.isLocalFrameOn_frame k) :
    (∀ s : ℤˣ, η ∉ chamber HalfTurn.isLocalFrameOn_frame (HalfTurn.frame 0) k μ η₀ s) ↔
      ∫ Q, η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame = 0 := by
  simp only [mem_chamber_halfTurn_iff k hη₀ hμ h₀]
  generalize (∫ Q, μ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q]
    ∂frameVolume HalfTurn.frame) = p at hμ'
  generalize (∫ Q, η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q]
    ∂frameVolume HalfTurn.frame) = q
  constructor
  · intro h
    by_contra hq
    have h1 := h 1
    have h2 := h (-1)
    simp only [Units.val_one, Int.cast_one, one_mul, Units.val_neg, Int.cast_neg, neg_mul,
      not_and, not_lt] at h1 h2
    have h3 := h1 hη
    have h4 := h2 hη
    exact mul_ne_zero hμ' hq (le_antisymm h3 (by linarith))
  · rintro rfl s ⟨-, h⟩
    simp at h

/-- **The chambers are invariant under the translations of the wall.**  On the half-turn
manifold, for a closed two-form `η₀` of period zero and a closed two-form `μ`, adding a closed
two-form `ζ` of period zero to a perturbation does not change its chamber: the wall is
`η₀ + ζ` for these `ζ`, as in the source's description `W = η₀ + im d`, and the chambers are
unions of its translates. -/
theorem add_mem_chamber_halfTurn_iff_of_integral_eq_zero
    (k : ℕ) {η₀ μ ζ : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ}
    (hη₀ : η₀ ∈ closedTwoForms HalfTurn.isLocalFrameOn_frame k) (hμ : μ ∈
      closedTwoForms HalfTurn.isLocalFrameOn_frame k)
    (h₀ : ∫ Q, η₀ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame = 0)
    (hζ : ζ ∈ closedTwoForms HalfTurn.isLocalFrameOn_frame k)
    (hζ' : ∫ Q, ζ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame = 0)
    (s : ℤˣ) (η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) :
    η + ζ ∈ chamber HalfTurn.isLocalFrameOn_frame (HalfTurn.frame 0) k μ η₀ s ↔
      η ∈ chamber HalfTurn.isLocalFrameOn_frame (HalfTurn.frame 0) k μ η₀ s := by
  have hcl : η + ζ ∈ closedTwoForms HalfTurn.isLocalFrameOn_frame k ↔ η ∈
      closedTwoForms HalfTurn.isLocalFrameOn_frame k := by
    refine ⟨fun h => ?_, fun h => add_mem_closedTwoForms h hζ⟩
    have h1 := add_mem_closedTwoForms h (smul_mem_closedTwoForms (-1 : ℝ) hζ)
    have h3 : (-1 : ℝ) • ζ = -ζ := neg_one_smul ℝ ζ
    have h2 : η + ζ + (-1 : ℝ) • ζ = η := by
      rw [h3, add_neg_cancel_right]
    rwa [h2] at h1
  rw [mem_chamber_halfTurn_iff k hη₀ hμ h₀, mem_chamber_halfTurn_iff k hη₀ hμ h₀,
    hcl]
  refine and_congr_right fun hη => ?_
  have e : ∫ Q, (η + ζ) Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q]
      ∂frameVolume HalfTurn.frame =
      ∫ Q, η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame := by
    have h := integral_add (integrable_apply_halfTurn hη 1 2) (integrable_apply_halfTurn hζ 1 2)
    rw [hζ', add_zero] at h
    exact h
  rw [e]

/-- **The chambers of the half-turn manifold are open.**  For a closed two-form `η₀` of period
zero, a point of the wall, and a closed two-form `μ`, each chamber is open along every line of
closed two-forms: for a perturbation `η` of the chamber of sign `s` and a closed two-form `ζ`
of the Sobolev class, the perturbations `η + t ζ` with `|t|` small stay in that chamber. -/
theorem exists_pos_forall_add_smul_mem_chamber_halfTurn
    (k : ℕ) {η₀ μ η ζ : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ}
    (hη₀ : η₀ ∈ closedTwoForms HalfTurn.isLocalFrameOn_frame k) (hμ : μ ∈
      closedTwoForms HalfTurn.isLocalFrameOn_frame k)
    (h₀ : ∫ Q, η₀ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame = 0)
    {s : ℤˣ} (hη : η ∈ chamber HalfTurn.isLocalFrameOn_frame (HalfTurn.frame 0) k μ η₀ s)
    (hζ : ζ ∈ closedTwoForms HalfTurn.isLocalFrameOn_frame k) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε → η + t • ζ ∈
      chamber HalfTurn.isLocalFrameOn_frame (HalfTurn.frame 0) k μ η₀ s := by
  let S : Submodule ℝ ((Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) :=
    { carrier := closedTwoForms HalfTurn.isLocalFrameOn_frame k
      add_mem' := fun h h' => add_mem_closedTwoForms h h'
      zero_mem' := zero_mem_closedTwoForms HalfTurn.isLocalFrameOn_frame k
      smul_mem' := fun t _ h => smul_mem_closedTwoForms t h }
  let p : S →ₗ[ℝ] ℝ :=
    { toFun := fun α => ∫ Q, α.1 Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q]
        ∂frameVolume HalfTurn.frame
      map_add' := fun α β =>
        integral_add (integrable_apply_halfTurn α.2 1 2) (integrable_apply_halfTurn β.2 1 2)
      map_smul' := fun t α => integral_const_mul t _ }
  obtain ⟨ℓ, hℓ⟩ := LinearMap.exists_extend p
  have hℓ' : ∀ α (hα : α ∈ closedTwoForms HalfTurn.isLocalFrameOn_frame k), ℓ α =
      ∫ Q, α Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame :=
    fun α hα => LinearMap.congr_fun hℓ ⟨α, hα⟩
  have hwall : ∀ α ∈ closedTwoForms HalfTurn.isLocalFrameOn_frame k,
      α ∈ restrictedPerturbations HalfTurn.isLocalFrameOn_frame (HalfTurn.frame 0) k ↔ ℓ α ≠ 0 := by
    intro α hα
    rw [mem_restrictedPerturbations_halfTurn_iff, hℓ' α hα]
    exact and_iff_right hα
  exact exists_pos_forall_add_smul_mem_chamber_of_wall_eq_hyperplane HalfTurn.isLocalFrameOn_frame
      (HalfTurn.frame 0) k
    ℓ 0 hwall hη₀ ((hℓ' η₀ hη₀).trans h₀) hμ hη hζ

end HalfTurn

section Independence

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- **The choices of the frame and of the vector field are harmless.**  On an oriented
three-manifold, connected or not, let `e` and `e'` be global frames, positively oriented at
every point, and `u` and `v` smooth nowhere vanishing vector fields of the same Euler
structure.  If the closed two-form `n^* (area form) / 4π` of `u`, for the direction `n` of `u`
in the frame `e`, is Poincaré dual to the homology class `c`, then so is the two-form of `v`
for the frame `e'`: the integrals of the two forms against every closed one-form with integral
periods agree.  For two fields and one frame the forms differ, in every component, by an exact
form off a point, near which the one-form is exact; for one field and two frames they differ by
an exact form. -/
theorem isPeriodDual_halfChernForm_of_mk_eq
    {o : Manifold.Orientation (𝓡∂ 3) M} {e e' : Fin 3 → (x : M) → TangentSpace (𝓡∂ 3) x}
    (he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (he' : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
    (ho' : ∀ x, ((he'.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {u v : (x : M) → TangentSpace (𝓡∂ 3) x}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) u)
    (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) v)
    (hsu : ContMDiff (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡∂ 3) M)))
    (hsv : ContMDiff (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ 3) M)))
    (huv : SmoothEulerStructure.mk u hu = SmoothEulerStructure.mk v hv)
    {c : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}
    (hc : Manifold.IsPeriodDual (𝓡∂ 3) o (halfChernForm he u) 1 c) :
    Manifold.IsPeriodDual (𝓡∂ 3) o (halfChernForm he' v) 1 c := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  exact isPeriodDual_halfChernForm_of_homologous o he ho he' ho' hsu hu.2.1 hsv hv.2.1
    (Quotient.exact huv) hc

end Independence

/-! ### The large perturbations of the limit invariant -/

section LimitPerturbation

open MeasureTheory

/-- **The perturbation `r ⋆η₁` in a frame.**  For a Riemannian metric `g` with a global frame
`e` which is orthonormal and positively oriented, as the metrics and frames of
`SeibergWitten.IsLimitInvariant` are, the perturbation `r ⋆η₁` takes the value `r η₁ (e i)` on
the pair `(e (i + 1), e (i + 2))`, indices modulo three: it is `r` times the sum of the
`η₁ (e i) • θ^(i+1) ∧ θ^(i+2)` for the dual coframe `θ`.  So `r ⋆θ⁰ = r θ¹ ∧ θ²`: neither a
sign nor a factor comes with the Hodge star, and the perturbation is linear in `r`. -/
theorem IsLimitInvariant.perturbation_apply_frame
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace I x))
    (o : Manifold.Orientation I M) {e : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hg : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (r : ℝ) (η₁ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) (x : M) (i : Fin 3) :
    IsLimitInvariant.perturbation g o r η₁ x ![e (i + 1) x, e (i + 2) x] =
      r * η₁ x ![e i x] := by
  change r * Manifold.hodgeStar g o 2 η₁ x ![e (i + 1) x, e (i + 2) x] = _
  rw [Manifold.hodgeStar_one_form_apply_frame g o finrank_euclideanSpace_fin he hg ho η₁ x i]

/-- **The perturbation `r ⋆dx₀` of the half-turn manifold.**  On the half-turn manifold with its
flat metric, its standard orientation and its twisted frame `e`, which is orthonormal and
positively oriented, let `dx₀` be the one-form dual to the field `e 0`, the direction of the
screw motion (`Manifold.HalfTurn.axisForm`).  The perturbation `r ⋆dx₀` is the form
`r θ¹ ∧ θ²` of the dual coframe, the form with the constant components `(r, 0, 0)`. -/
theorem IsLimitInvariant.perturbation_axisForm_halfTurn (r : ℝ) :
    IsLimitInvariant.perturbation HalfTurn.metric HalfTurn.orientation r HalfTurn.axisForm =
      frameTwoForm HalfTurn.isLocalFrameOn_frame fun _ => ![r, 0, 0] := by
  have h : (fun _ : HalfTurn => ![r, 0, 0]) = fun _ => r • ![(1 : ℝ), 0, 0] := by
    funext _
    simp
  rw [h, frameTwoForm_smul, ← HalfTurn.hodgeStar_axisForm HalfTurn.isLocalFrameOn_frame]
  rfl

/-- **The chamber of the large perturbations on the half-turn manifold.**  On the half-turn
manifold, a closed flat three-manifold with first Betti number one, with its flat metric, its
standard orientation and the spin-c structure of the field `e 0` of the twisted frame, the wall
is the hyperplane where the period, the integral of `η (e 1, e 2)`, vanishes.  For every
one-form `η₁` and every real `r`, a perturbation `η'` lies in the chamber of `r ⋆η₁` exactly
when both are closed two-forms of the Sobolev class and the period of `η'` has the sign of
`r` times the integral of `η₁ (e 0)`.  So the large perturbations `r ⋆η₁`, `r > 0`, of a form
`η₁` whose integral against `e 0` is positive lie on the positive side of the wall, and with
`-r` in place of `r`, or with the opposite orientation in the Hodge star, on the negative
side. -/
theorem IsLimitInvariant.sameComponent_perturbation_halfTurn_iff
    (k : ℕ) (r : ℝ) (η₁ : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 1]→L[ℝ] ℝ)
    (η' : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) :
    chamber.SameComponent HalfTurn.isLocalFrameOn_frame (HalfTurn.frame 0) k
        (IsLimitInvariant.perturbation HalfTurn.metric HalfTurn.orientation r η₁) η' ↔
      IsLimitInvariant.perturbation HalfTurn.metric HalfTurn.orientation r η₁ ∈
          closedTwoForms HalfTurn.isLocalFrameOn_frame k ∧ η' ∈
            closedTwoForms HalfTurn.isLocalFrameOn_frame k ∧
        0 < (r * ∫ Q, η₁ Q ![HalfTurn.frame 0 Q] ∂frameVolume HalfTurn.frame) *
          ∫ Q, η' Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame := by
  have h : ∀ Q : HalfTurn,
      IsLimitInvariant.perturbation HalfTurn.metric HalfTurn.orientation r η₁ Q
        ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] = r * η₁ Q ![HalfTurn.frame 0 Q] :=
    fun Q => IsLimitInvariant.perturbation_apply_frame HalfTurn.metric HalfTurn.orientation
      HalfTurn.isLocalFrameOn_frame (fun Q i j => HalfTurn.inner_frame i j Q)
      HalfTurn.orientation_frame r η₁ Q 0
  rw [sameComponent_halfTurn_iff]
  simp only [h, integral_const_mul]

/-- **The large perturbations `r ⋆dx₀` of the half-turn manifold lie in the positive chamber.**
On the half-turn manifold with its flat metric, its standard orientation and the spin-c
structure of the field `e 0` of the twisted frame, let `dx₀` be the one-form dual to `e 0`.
A perturbation `η'` lies in the chamber of `r ⋆dx₀` exactly when it is a closed two-form of the
Sobolev class whose period, the integral of `η' (e 1, e 2)`, has the sign of `r`.  So for every
`r > 0` the perturbation `r ⋆dx₀` lies in the chamber of the forms of positive period, the
chamber of `⋆dx₀ = θ¹ ∧ θ²`, and for `r < 0` in the other chamber; for `r = 0` it lies on the
wall. -/
theorem IsLimitInvariant.sameComponent_perturbation_axisForm_halfTurn_iff
    (k : ℕ) (r : ℝ) (η' : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) :
    chamber.SameComponent HalfTurn.isLocalFrameOn_frame (HalfTurn.frame 0) k
        (IsLimitInvariant.perturbation HalfTurn.metric HalfTurn.orientation r
          HalfTurn.axisForm) η' ↔
      η' ∈ closedTwoForms HalfTurn.isLocalFrameOn_frame k ∧
        0 < r * ∫ Q, η' Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q]
          ∂frameVolume HalfTurn.frame := by
  obtain ⟨hv, hc⟩ := integral_frameTwoForm_const_halfTurn ![r, 0, 0]
  rw [IsLimitInvariant.perturbation_axisForm_halfTurn, sameComponent_halfTurn_iff, hc]
  have h1 : (![r, 0, 0] : Fin 3 → ℝ) 0 = r := rfl
  rw [h1, mul_assoc]
  constructor
  · rintro ⟨-, hη', h⟩
    exact ⟨hη', pos_of_mul_pos_right h hv.le⟩
  · rintro ⟨hη', h⟩
    exact ⟨frameTwoForm_const_mem_closedTwoForms_halfTurn k _, hη', mul_pos hv h⟩

/-- On the half-turn manifold the perturbation `r ⋆dx₀` lies in the chamber of the form
`θ¹ ∧ θ²`, whose period is positive, exactly when `r > 0`: the large perturbations of the limit
invariant for the class of `dx₀` lie in this chamber, and those for the class of `-dx₀` in the
other. -/
theorem IsLimitInvariant.sameComponent_perturbation_axisForm_halfTurn_const_iff
    (k : ℕ) (r : ℝ) :
    chamber.SameComponent HalfTurn.isLocalFrameOn_frame (HalfTurn.frame 0) k
        (IsLimitInvariant.perturbation HalfTurn.metric HalfTurn.orientation r
          HalfTurn.axisForm) (frameTwoForm HalfTurn.isLocalFrameOn_frame fun _ => ![1, 0, 0]) ↔
            0 < r := by
  obtain ⟨hv, hc⟩ := integral_frameTwoForm_const_halfTurn ![1, 0, 0]
  rw [IsLimitInvariant.sameComponent_perturbation_axisForm_halfTurn_iff, hc]
  have h1 : (![1, 0, 0] : Fin 3 → ℝ) 0 = 1 := rfl
  rw [h1, mul_one]
  constructor
  · rintro ⟨-, h⟩
    exact pos_of_mul_pos_left h hv.le
  · intro h
    exact ⟨frameTwoForm_const_mem_closedTwoForms_halfTurn k _, mul_pos h hv⟩

/-- **The large perturbations and the chambers of the half-turn manifold.**  On the half-turn
manifold with its flat metric, its standard orientation and the spin-c structure of the field
`e 0` of the twisted frame, take the chambers for the orientation given by the form with
constant components `m`, based at the form with constant components `w`, `w 0 = 0`, a point of
the wall.  The perturbation `r ⋆dx₀` lies in the chamber of sign `s` exactly when
`s (m 0) r > 0`.  So for the orientation of `⋆dx₀ = θ¹ ∧ θ²` the large perturbations `r ⋆dx₀`,
`r > 0`, of the limit invariant lie in the positive chamber, and those for the class of `-dx₀`
in the negative chamber. -/
theorem IsLimitInvariant.perturbation_axisForm_mem_chamber_halfTurn_iff
    (k : ℕ) (m : Fin 3 → ℝ) {w : Fin 3 → ℝ} (hw : w 0 = 0) (s : ℤˣ) (r : ℝ) :
    IsLimitInvariant.perturbation HalfTurn.metric HalfTurn.orientation r HalfTurn.axisForm ∈
        chamber HalfTurn.isLocalFrameOn_frame (HalfTurn.frame 0) k
          (frameTwoForm HalfTurn.isLocalFrameOn_frame fun _ => m)
          (frameTwoForm HalfTurn.isLocalFrameOn_frame fun _ => w) s ↔
      0 < ((s : ℤ) : ℝ) * (m 0 * r) := by
  rw [IsLimitInvariant.perturbation_axisForm_halfTurn,
    frameTwoForm_const_mem_chamber_halfTurn_iff k m _ hw s]
  rfl

/-- **The perturbation of a circle-valued map.**  On the half-turn manifold the map induced by
`exp (4 π i x)` winds once along the axis loop and its angular form is `2 dx₀`
(`Manifold.HalfTurn.angularForm_axisPhase_apply_frame`): its perturbation `r ⋆η` is
`2 r θ¹ ∧ θ²`. -/
theorem IsLimitInvariant.mapPerturbation_axisPhase_halfTurn (r : ℝ) :
    IsLimitInvariant.mapPerturbation HalfTurn.metric HalfTurn.orientation r HalfTurn.axisPhase =
      frameTwoForm HalfTurn.isLocalFrameOn_frame fun _ => ![2 * r, 0, 0] := by
  have h : (fun _ : HalfTurn => ![2 * r, 0, 0]) = fun _ => r • ![(2 : ℝ), 0, 0] := by
    funext _
    simp [mul_comm]
  rw [h, frameTwoForm_smul]
  show r • Manifold.hodgeStar HalfTurn.metric HalfTurn.orientation 2
    (Manifold.angularForm (𝓡 3) HalfTurn.axisPhase) = _
  rw [HalfTurn.hodgeStar_eq_frameTwoForm HalfTurn.isLocalFrameOn_frame]
  congr 2
  funext Q i
  rw [show (![HalfTurn.frame i Q] : Fin 1 → TangentSpace (𝓡 3) Q) =
      fun _ => HalfTurn.frame i Q by funext j; fin_cases j; rfl,
    HalfTurn.angularForm_axisPhase_apply_frame]
  fin_cases i <;> rfl

/-- Example.  **The data of the source on a manifold with first Betti number one.**  The half-turn
manifold is closed with `b₁ = 1`; the map induced by `exp (4 π i x)` is a smooth map to the unit
circle whose class takes the value `1` on the axis loop, so is not zero; its perturbations
`r ⋆η`, for `r > 0`, lie in the positive chamber of the orientation given by `θ¹ ∧ θ²`, based at
the point `0` of the wall, and not in the negative one. -/
theorem exists_mapPerturbation_mem_chamber_halfTurn :
    CompactSpace HalfTurn ∧ AlgebraicTopology.bettiNumber 1 HalfTurn = 1 ∧
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ HalfTurn.axisPhase ∧
    (∀ Q, ‖HalfTurn.axisPhase Q‖ = 1) ∧
    (∃ α : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of HalfTurn)) →+ ℤ,
      AlgebraicTopology.IsWindingHom HalfTurn.axisPhase α ∧ α HalfTurn.axisClass = 1 ∧ α ≠ 0) ∧
    ∀ (k : ℕ) (r : ℝ), 0 < r → ∀ s : ℤˣ,
      IsLimitInvariant.mapPerturbation HalfTurn.metric HalfTurn.orientation r
          HalfTurn.axisPhase ∈
        chamber HalfTurn.isLocalFrameOn_frame (HalfTurn.frame 0) k
          (frameTwoForm HalfTurn.isLocalFrameOn_frame fun _ => ![1, 0, 0])
          (frameTwoForm HalfTurn.isLocalFrameOn_frame fun _ => 0) s ↔ s = 1 := by
  obtain ⟨α, hα⟩ := HalfTurn.exists_windingHom_axisPhase
  have h1 := HalfTurn.windingHom_axisPhase_axisClass hα
  refine ⟨inferInstance, HalfTurn.bettiNumber_one, HalfTurn.contMDiff_axisPhase,
    HalfTurn.norm_axisPhase, ⟨α, hα, h1, fun h => ?_⟩, fun k r hr s => ?_⟩
  · rw [h] at h1
    exact zero_ne_one h1
  rw [IsLimitInvariant.mapPerturbation_axisPhase_halfTurn,
    frameTwoForm_const_mem_chamber_halfTurn_iff k _ _ (w := 0) rfl s]
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [hr, hr.le]

/-- **The sign of the perturbation.**  As in the source's description of the large-`r` limit, let
the field `u` of the spin-c structure point along the dual vector of `η₁` at `x`, so that the
spinor `1` spans the line on which Clifford multiplication by `η₁ / |η₁|` is `-i`, the line `E`.
For `η₁ (e k) = t n k`, with `n` the direction of `u`, the spinor `s` on this line, where
`s² = 4 r t`, balances the perturbation `r ⋆η₁` exactly: the curvature equation at `x` reads
`F_A = 0`.  With `-r` in place of `r` no spinor of this line does, for `r t > 0`. -/
theorem IsLimitInvariant.seibergWittenAt_perturbation_real_spinor
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace I x))
    (o : Manifold.Orientation I M) {e : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hg : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (u : (x : M) → TangentSpace I x) (η₁ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ)
    (x : M) (r t s : ℝ) (hη : ∀ k, η₁ x ![e k x] = t * direction he u x k)
    (hs : s ^ 2 = 4 * r * t) (a : Fin 3 → ℝ) (dψ : Fin 3 → Quaternion ℝ)
    (da : Fin 3 → Fin 3 → ℝ) (k : Fin 3) :
    (seibergWittenAt he u (IsLimitInvariant.perturbation g o r η₁) x
        ((s • 1, a), fun i => (dψ i, da i))).2 k = -curvature he u x a da (k + 1) (k + 2) := by
  have h1 : ∀ v : Fin 3 → ℝ, (quadratic (direction he u x) (s • 1) v).im =
      s ^ 2 / 2 * (v 0 * direction he u x 0 + v 1 * direction he u x 1
        + v 2 * direction he u x 2) := by
    intro v
    rw [quadratic_im]
    simp [imI_imQ, imJ_imQ, imK_imQ]
    ring
  simp only [seibergWittenAt]
  rw [IsLimitInvariant.perturbation_apply_frame g o he hg ho r η₁ x k, hη]
  rw [h1]
  fin_cases k <;> simp <;> rw [hs] <;> ring

end LimitPerturbation

/-! ### The half-turn manifold as an instance of the definition of the chambers -/

section HalfTurnExample

open MeasureTheory

/-- **An example with first Betti number one, with no hypothesis.**  The half-turn manifold is a
compact Hausdorff three-manifold without boundary with first Betti number one; its twisted frame
is a smooth global frame, orthonormal for the flat metric and positively oriented, and the
spin-c structure is that of the field `e 0`, which vanishes nowhere.  For the orientation of a
form `μ = θ¹ ∧ θ²` and the point `0` of the wall, `μ` lies in the positive chamber only and `-μ`
in the negative chamber only. -/
theorem exists_chambers_halfTurn (k : ℕ) :
    CompactSpace HalfTurn ∧ T2Space HalfTurn ∧ BoundarylessManifold (𝓡 3) HalfTurn ∧
      AlgebraicTopology.bettiNumber 1 HalfTurn = 1 ∧
    ∃ (e : Fin 3 → (Q : HalfTurn) → TangentSpace (𝓡 3) Q)
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      (μ : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ),
      (∀ Q i j, HalfTurn.metric.inner Q (e i Q) (e j Q) = if i = j then 1 else 0) ∧
      (∀ Q, ((he.toBasisAt (mem_univ Q)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation =
          HalfTurn.orientation.toFun Q) ∧
      (∀ Q, e 0 Q ≠ 0) ∧
      (0 : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) ∈
        closedTwoForms he k \ restrictedPerturbations he (e 0) k ∧
      μ ∈ chamber he (e 0) k μ 0 1 \ chamber he (e 0) k μ 0 (-1) ∧
      -μ ∈ chamber he (e 0) k μ 0 (-1) \ chamber he (e 0) k μ 0 1 := by
  have he := HalfTurn.isLocalFrameOn_frame
  have hz : frameTwoForm he (fun _ => (0 : Fin 3 → ℝ)) = 0 := frameTwoForm_zero he
  have hneg : -frameTwoForm he (fun _ => ![(1 : ℝ), 0, 0]) =
      frameTwoForm he (fun _ => (-1 : ℝ) • ![(1 : ℝ), 0, 0]) := by
    rw [frameTwoForm_smul]
    exact (neg_one_smul ℝ _).symm
  refine ⟨inferInstance, inferInstance, inferInstance, HalfTurn.bettiNumber_one, HalfTurn.frame,
    he, frameTwoForm he (fun _ => ![(1 : ℝ), 0, 0]), fun Q i j => HalfTurn.inner_frame i j Q,
    HalfTurn.orientation_frame, fun Q h => ?_, ⟨zero_mem_closedTwoForms he k,
      zero_notMem_restrictedPerturbations_frame he 0 k⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · have h1 := HalfTurn.inner_frame 0 0 Q
    rw [h, if_pos rfl] at h1
    exact zero_ne_one ((inner_zero_left (𝕜 := ℝ) (0 : EuclideanSpace ℝ (Fin 3))).symm.trans h1)
  all_goals
    rw [← hz]
    try simp only [hneg]
    rw [frameTwoForm_const_mem_chamber_halfTurn_iff k _ _ (w := 0) rfl]
    simp

/-- **The chambers as the source writes them, by the `L²` product.**  On the half-turn manifold
with its flat metric let `μ` be the form with constant components `m = (m₀, 0, 0)` in the
twisted frame, a multiple of the harmonic form `θ¹ ∧ θ²`, and let `η₀` be a point of the wall.
The chamber of sign `s` consists of the closed two-forms `η` for which the integral of the
pointwise product of `η - η₀` with `μ` has the sign of `s`. -/
theorem mem_chamber_halfTurn_iff_inner (k : ℕ)
    {η₀ : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ} (m₀ : ℝ)
    (hη₀ : η₀ ∈ closedTwoForms HalfTurn.isLocalFrameOn_frame k)
    (h₀ : η₀ ∉ restrictedPerturbations HalfTurn.isLocalFrameOn_frame (HalfTurn.frame 0) k)
    (s : ℤˣ) (η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) :
    η ∈ chamber HalfTurn.isLocalFrameOn_frame (HalfTurn.frame 0) k
        (frameTwoForm HalfTurn.isLocalFrameOn_frame fun _ => ![m₀, 0, 0]) η₀ s ↔
      η ∈ closedTwoForms HalfTurn.isLocalFrameOn_frame k ∧
        0 < ((s : ℤ) : ℝ) * ∫ Q, ∑ i : Fin 3,
          (η - η₀) Q ![HalfTurn.frame (i + 1) Q, HalfTurn.frame (i + 2) Q] *
            frameTwoForm HalfTurn.isLocalFrameOn_frame (fun _ => ![m₀, 0, 0]) Q
              ![HalfTurn.frame (i + 1) Q, HalfTurn.frame (i + 2) Q]
          ∂frameVolume HalfTurn.frame := by
  have hper : ∫ Q, η₀ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q]
      ∂frameVolume HalfTurn.frame = 0 := by
    by_contra h
    exact h₀ ((mem_restrictedPerturbations_halfTurn_iff k η₀).2 ⟨hη₀, h⟩)
  obtain ⟨hv, hm⟩ := integral_frameTwoForm_const_halfTurn ![m₀, 0, 0]
  rw [mem_chamber_halfTurn_iff k hη₀ (frameTwoForm_const_mem_closedTwoForms_halfTurn k _) hper,
    hm]
  refine and_congr_right fun hη => ?_
  have h1 : ∀ Q : HalfTurn, (∑ i : Fin 3,
      (η - η₀) Q ![HalfTurn.frame (i + 1) Q, HalfTurn.frame (i + 2) Q] *
        frameTwoForm HalfTurn.isLocalFrameOn_frame (fun _ => ![m₀, 0, 0]) Q
          ![HalfTurn.frame (i + 1) Q, HalfTurn.frame (i + 2) Q]) =
      m₀ * (η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] -
        η₀ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q]) := by
    intro Q
    simp only [frameTwoForm_apply_succ, Fin.sum_univ_three]
    simp
    ring
  simp only [h1, integral_const_mul]
  rw [integral_sub (integrable_apply_halfTurn hη 1 2) (integrable_apply_halfTurn hη₀ 1 2), hper,
    sub_zero]
  have h2 : (![m₀, 0, 0] : Fin 3 → ℝ) 0 = m₀ := rfl
  rw [h2]
  generalize (frameVolume HalfTurn.frame).real univ = v at hv
  generalize ((s : ℤ) : ℝ) = t
  generalize (∫ Q, η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q]
    ∂frameVolume HalfTurn.frame) = p
  have h3 : t * (v * m₀ * p) = v * (t * (m₀ * p)) := by ring
  rw [h3]
  exact ⟨fun h => pos_of_mul_pos_right h hv.le, fun h => mul_pos hv h⟩

/-- **First Betti number one, a class `c(σ)` which is not torsion.**  For the spin-c structure of
the pillowcase field of the half-turn manifold the wall is the affine hyperplane of the closed
forms whose period is the integral `a > 0` of the Jacobian of the direction of the field, and
it does not pass through zero.  The chamber of sign `s` for a point `η₀` of the wall and a
closed form `μ` of period not zero is the open half-space `0 < s (per μ) (per η - a)`. -/
theorem mem_chamber_halfTurnPillow_iff (k : ℕ)
    (μ η₀ : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) (s : ℤˣ)
    (η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) :
    0 < (∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame) ∧
    (η ∈ chamber HalfTurn.isLocalFrameOn_frame halfTurnPillowField k μ η₀ s ↔
      η₀ ∈ closedTwoForms HalfTurn.isLocalFrameOn_frame k ∧
        ∫ Q, η₀ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame =
          ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame ∧
        μ ∈ closedTwoForms HalfTurn.isLocalFrameOn_frame k ∧
        ∫ Q, μ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame ≠ 0 ∧
        η ∈ closedTwoForms HalfTurn.isLocalFrameOn_frame k ∧
        0 < ((s : ℤ) : ℝ) *
          (∫ Q, μ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame) *
          ((∫ Q, η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame) -
            ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame)) :=
  ⟨integral_halfTurnPillowJacobian_pos,
    mem_chamber_halfTurnPillowField_iff HalfTurn.isLocalFrameOn_frame k μ η₀ s η⟩

end HalfTurnExample

section TorusChamberCount

open Manifold Manifold.FlatTorus

/-- On the flat three-torus with its standard orientation the chambers do not depend on the
positively oriented frame nor on the vector field in its class: for a frame `e` and a field `u`
homologous to a smooth field `v` without zeros they are those of the coordinate frame and `v`. -/
theorem chamber_flatTorus_eq_of_homologous
    {e : Fin 3 → (x : FlatTorus 3) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = (FlatTorus.orientation 3).toFun x)
    {u v : (x : FlatTorus 3) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) (FlatTorus 3)))) (hu0 : ∀ x, u x ≠ 0)
    (hv : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) (FlatTorus 3)))) (hv0 : ∀ x, v x ≠ 0)
    (h : SmoothEulerStructure.Homologous (𝓡 3) u v) (k : ℕ)
    (μ η₀ : (x : FlatTorus 3) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ) (s : ℤˣ) :
    chamber he u k μ η₀ s = chamber isLocalFrameOn_torusFrame v k μ η₀ s := by
  simp only [chamber, chamber.SameComponent, closedTwoForms_eq_of_frames_of_compactSpace he
    isLocalFrameOn_torusFrame k,
    restrictedPerturbations_flatTorus_eq_of_homologous he ho hu hu0 hv hv0 h k]

/-- On the flat three-torus, for the coordinate frame and the third coordinate field, the form
`(1 / 4) • θ⁰ ∧ θ¹` is a suitable perturbation of count `1` in the positive chamber for itself
and the zero point of the wall. -/
theorem mem_chamber_and_isSuitable_flatTorus :
    (∀ k, frameTwoForm isLocalFrameOn_torusFrame (fun _ : FlatTorus 3 => ![0, 0, 1 / 4]) ∈
        chamber isLocalFrameOn_torusFrame (torusFrame (2 : Fin 3)) k
          (frameTwoForm isLocalFrameOn_torusFrame fun _ => ![0, 0, 1 / 4]) 0 1 ∧
      IsSuitable isLocalFrameOn_torusFrame (torusFrame (2 : Fin 3)) k
        (frameTwoForm isLocalFrameOn_torusFrame fun _ => ![0, 0, 1 / 4])) ∧
    IsMonopoleCount isLocalFrameOn_torusFrame (torusFrame (2 : Fin 3))
      (frameTwoForm isLocalFrameOn_torusFrame fun _ => ![0, 0, 1 / 4]) 1 := by
  have key := fun k => isSuitable_and_isMonopoleCount_iff_frameTwoForm_torusFrame
    (isLocalFrameOn_torusFrame (d := 3)) k
  refine ⟨fun k => ⟨?_, (key k).1⟩, isMonopoleCount_frameTwoForm_torusFrame_one _⟩
  have h0 := add_mem_chamber_one (zero_mem_closedTwoForms isLocalFrameOn_torusFrame k)
    (zero_notMem_restrictedPerturbations_frame isLocalFrameOn_torusFrame 2 k)
    (μ := frameTwoForm isLocalFrameOn_torusFrame fun _ => ![0, 0, 1 / 4])
    (by rw [zero_add]; exact (key k).1.1)
  rwa [zero_add] at h0

/-- Fails.  **No second chamber for first Betti number three.**  On the flat three-torus with its
standard orientation, for the Euler structure of the third coordinate field, the form
`(1 / 4) • θ⁰ ∧ θ¹` is a suitable perturbation of count `1` in the positive chamber, while the
negative chamber is empty for every metric; so no integer is the count in a negative chamber. -/
theorem not_isChamberCount_neg_one_flatTorus :
    (∀ k, frameTwoForm isLocalFrameOn_torusFrame (fun _ : FlatTorus 3 => ![0, 0, 1 / 4]) ∈
        chamber isLocalFrameOn_torusFrame (torusFrame (2 : Fin 3)) k
          (frameTwoForm isLocalFrameOn_torusFrame fun _ => ![0, 0, 1 / 4]) 0 1 ∧
      IsSuitable isLocalFrameOn_torusFrame (torusFrame (2 : Fin 3)) k
        (frameTwoForm isLocalFrameOn_torusFrame fun _ => ![0, 0, 1 / 4])) ∧
    IsMonopoleCount isLocalFrameOn_torusFrame (torusFrame (2 : Fin 3))
      (frameTwoForm isLocalFrameOn_torusFrame fun _ => ![0, 0, 1 / 4]) 1 ∧
    (∀ {e : Fin 3 → (x : FlatTorus 3) → TangentSpace (𝓡 3) x}
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ),
      (∀ x, ((he.toBasisAt (mem_univ x)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation =
          (FlatTorus.orientation 3).toFun x) →
      ∀ {u : (x : FlatTorus 3) → TangentSpace (𝓡 3) x}
        (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u),
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) (FlatTorus 3))) →
      SmoothEulerStructure.mk u hu = (SmoothEulerStructure.mk (torusFrame (2 : Fin 3))
        (SmoothEulerStructure.isRelativeVectorField_torusFrame 2)) →
      ∀ k μ η₀, chamber he u k μ η₀ (-1) = ∅) ∧
    ∀ μ η₀ (n : ℤ), ¬ IsChamberCount (FlatTorus.orientation 3)
      (SmoothEulerStructure.mk (torusFrame (2 : Fin 3))
        (SmoothEulerStructure.isRelativeVectorField_torusFrame 2))
      μ η₀ (-1) n := by
  refine ⟨mem_chamber_and_isSuitable_flatTorus.1, mem_chamber_and_isSuitable_flatTorus.2,
    fun he ho u hu hsm hS k μ η₀ => ?_, ?_⟩
  · rw [chamber_flatTorus_eq_of_homologous he ho hsm hu.2.1 (contMDiff_torusFrame 2)
      (torusFrame_ne_zero 2) ((SmoothEulerStructure.mk_eq_mk_iff hu _).mp hS) k,
      chamber_neg_one_torusFrame_eq]
  · rintro μ η₀ n ⟨-, -, g, e, he, u, hu, η, -, ho, hsm, hS, hch, -, -⟩
    have h0 := hch 0
    rw [chamber_flatTorus_eq_of_homologous he ho hsm hu.2.1 (contMDiff_torusFrame 2)
      (torusFrame_ne_zero 2) ((SmoothEulerStructure.mk_eq_mk_iff hu _).mp hS) 0,
      chamber_neg_one_torusFrame_eq] at h0
    exact h0

/-- Fails.  **The wall is that of the spin-c structure.**  On the flat three-torus with its
standard orientation the third coordinate field has a suitable perturbation of count `1` in the
positive chamber at the zero form; the Euler structure of the pillowcase field, whose class is
not zero, has the zero form off its wall for every metric, so no count at that base point. -/
theorem not_isChamberCount_pillowField_zero
    (hp : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) pillowField) :
    (∀ k, frameTwoForm isLocalFrameOn_torusFrame (fun _ : FlatTorus 3 => ![0, 0, 1 / 4]) ∈
        chamber isLocalFrameOn_torusFrame (torusFrame (2 : Fin 3)) k
          (frameTwoForm isLocalFrameOn_torusFrame fun _ => ![0, 0, 1 / 4]) 0 1 ∧
      IsSuitable isLocalFrameOn_torusFrame (torusFrame (2 : Fin 3)) k
        (frameTwoForm isLocalFrameOn_torusFrame fun _ => ![0, 0, 1 / 4])) ∧
    IsMonopoleCount isLocalFrameOn_torusFrame (torusFrame (2 : Fin 3))
      (frameTwoForm isLocalFrameOn_torusFrame fun _ => ![0, 0, 1 / 4]) 1 ∧
    (∀ {e : Fin 3 → (x : FlatTorus 3) → TangentSpace (𝓡 3) x}
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ),
      (∀ x, ((he.toBasisAt (mem_univ x)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation =
          (FlatTorus.orientation 3).toFun x) →
      ∀ {u : (x : FlatTorus 3) → TangentSpace (𝓡 3) x}
        (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u),
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) (FlatTorus 3))) →
      SmoothEulerStructure.mk u hu = SmoothEulerStructure.mk pillowField hp →
      ∀ k, 0 ∈ restrictedPerturbations he u k) ∧
    ∀ μ (s : ℤˣ) (n : ℤ),
      ¬ IsChamberCount (FlatTorus.orientation 3) (SmoothEulerStructure.mk pillowField hp)
        μ 0 s n := by
  refine ⟨mem_chamber_and_isSuitable_flatTorus.1, mem_chamber_and_isSuitable_flatTorus.2,
    fun he ho u hu hsm hS k => ?_, ?_⟩
  · rw [restrictedPerturbations_flatTorus_eq_of_homologous he ho hsm hu.2.1 contMDiff_pillowField
      hp.2.1 ((SmoothEulerStructure.mk_eq_mk_iff hu _).mp hS) k]
    exact zero_mem_restrictedPerturbations_pillowField _ k
  · rintro μ s n ⟨-, -, g, e, he, u, hu, η, -, ho, hsm, hS, hch, -, -⟩
    refine (hch 0).2.1 ?_
    rw [restrictedPerturbations_flatTorus_eq_of_homologous he ho hsm hu.2.1 contMDiff_pillowField
      hp.2.1 ((SmoothEulerStructure.mk_eq_mk_iff hu _).mp hS) 0]
    exact zero_mem_restrictedPerturbations_pillowField _ 0

/-- Fails.  **The base point is a point of the wall.**  On the flat three-torus with its standard
orientation, for the Euler structure of the third coordinate field, `(1 / 4) • θ⁰ ∧ θ¹` is a
suitable perturbation of count `1` in the positive chamber at the zero form; it lies off the
wall for every metric, so with it as base point no integer is a count. -/
theorem not_isChamberCount_flatTorus_off_wall :
    (∀ k, frameTwoForm isLocalFrameOn_torusFrame (fun _ : FlatTorus 3 => ![0, 0, 1 / 4]) ∈
        chamber isLocalFrameOn_torusFrame (torusFrame (2 : Fin 3)) k
          (frameTwoForm isLocalFrameOn_torusFrame fun _ => ![0, 0, 1 / 4]) 0 1 ∧
      IsSuitable isLocalFrameOn_torusFrame (torusFrame (2 : Fin 3)) k
        (frameTwoForm isLocalFrameOn_torusFrame fun _ => ![0, 0, 1 / 4])) ∧
    IsMonopoleCount isLocalFrameOn_torusFrame (torusFrame (2 : Fin 3))
      (frameTwoForm isLocalFrameOn_torusFrame fun _ => ![0, 0, 1 / 4]) 1 ∧
    (∀ {e : Fin 3 → (x : FlatTorus 3) → TangentSpace (𝓡 3) x}
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ),
      (∀ x, ((he.toBasisAt (mem_univ x)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation =
          (FlatTorus.orientation 3).toFun x) →
      ∀ {u : (x : FlatTorus 3) → TangentSpace (𝓡 3) x}
        (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u),
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) (FlatTorus 3))) →
      SmoothEulerStructure.mk u hu = (SmoothEulerStructure.mk (torusFrame (2 : Fin 3))
        (SmoothEulerStructure.isRelativeVectorField_torusFrame 2)) →
      ∀ k, frameTwoForm isLocalFrameOn_torusFrame (fun _ : FlatTorus 3 => ![0, 0, 1 / 4]) ∈
        restrictedPerturbations he u k) ∧
    ∀ μ (s : ℤˣ) (n : ℤ), ¬ IsChamberCount (FlatTorus.orientation 3)
      (SmoothEulerStructure.mk (torusFrame (2 : Fin 3))
        (SmoothEulerStructure.isRelativeVectorField_torusFrame 2))
      μ (frameTwoForm isLocalFrameOn_torusFrame fun _ => ![0, 0, 1 / 4]) s n := by
  have hmem : ∀ k, frameTwoForm isLocalFrameOn_torusFrame (fun _ : FlatTorus 3 => ![0, 0, 1 / 4])
      ∈ restrictedPerturbations isLocalFrameOn_torusFrame (torusFrame (2 : Fin 3)) k := fun k =>
    ((mem_chamber_and_isSuitable_flatTorus.1 k).2).1
  refine ⟨mem_chamber_and_isSuitable_flatTorus.1, mem_chamber_and_isSuitable_flatTorus.2,
    fun he ho u hu hsm hS k => ?_, ?_⟩
  · rw [restrictedPerturbations_flatTorus_eq_of_homologous he ho hsm hu.2.1
      (contMDiff_torusFrame 2) (torusFrame_ne_zero 2)
      ((SmoothEulerStructure.mk_eq_mk_iff hu _).mp hS) k]
    exact hmem k
  · rintro μ s n ⟨-, -, g, e, he, u, hu, η, -, ho, hsm, hS, hch, -, -⟩
    refine (hch 0).2.1 ?_
    rw [restrictedPerturbations_flatTorus_eq_of_homologous he ho hsm hu.2.1
      (contMDiff_torusFrame 2) (torusFrame_ne_zero 2)
      ((SmoothEulerStructure.mk_eq_mk_iff hu _).mp hS) 0]
    exact hmem 0

/-- Value.  **The positive count of the three-torus is `1`, given the invariance of the count.**
On the flat three-torus with its standard orientation, for the Euler structure of the third
coordinate field, the zero form is a point of the wall and `(1 / 4) • θ⁰ ∧ θ¹` a suitable
perturbation with count `1`; if the count does not depend on the frame, the field and the
perturbation (`SeibergWitten.CountsAgree`, Bohn's Theorem (III, 3.2)), the count in the chamber
of this form is `1` and nothing else. -/
theorem isChamberCount_flatTorus_iff_of_countsAgree
    (h : CountsAgree (FlatTorus.orientation 3)) (n : ℤ) :
    IsChamberCount (FlatTorus.orientation 3)
      (SmoothEulerStructure.mk (torusFrame (2 : Fin 3))
        (SmoothEulerStructure.isRelativeVectorField_torusFrame 2))
      (frameTwoForm isLocalFrameOn_torusFrame fun _ => ![0, 0, 1 / 4]) 0 1 n ↔ n = 1 := by
  have hI := isCount_flatTorus (isLocalFrameOn_torusFrame (d := 3))
  have key := fun k => isSuitable_and_isMonopoleCount_iff_frameTwoForm_torusFrame
    (isLocalFrameOn_torusFrame (d := 3)) k
  constructor
  · rintro ⟨-, -, g, e, he, u, hu, η, hg, ho, hsm, hS, -, hsu, hc⟩
    exact h.eq_of_isCount ⟨g, e, he, u, hu, hg, ho, hsm, hS, hsu, hc⟩ hI
  rintro rfl
  refine ⟨inferInstance, fun g e he u hu hg ho hsm hS η _ hsu n' hn' => ?_,
    FlatTorus.metric 3, torusFrame, isLocalFrameOn_torusFrame, torusFrame 2,
    SmoothEulerStructure.isRelativeVectorField_torusFrame 2,
    frameTwoForm isLocalFrameOn_torusFrame fun _ => ![0, 0, 1 / 4], ?_,
    orientation_torusFrame 3, contMDiff_torusFrame 2, rfl, fun k => ?_, fun k => (key k).1,
    isMonopoleCount_frameTwoForm_torusFrame_one _⟩
  · exact h.eq_of_isCount ⟨g, e, he, u, hu, hg, ho, hsm, hS, hsu, hn'⟩ hI
  · intro x i j
    show inner ℝ (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace.single j (1 : ℝ)) = _
    rw [EuclideanSpace.inner_single_left]
    simp
  · exact (mem_chamber_and_isSuitable_flatTorus.1 k).1

end TorusChamberCount

/-! ### The first Betti number must be one -/

/-- Fails.  The flat three-torus, charted over the half-space, has maps to the circle of non-zero
class but first Betti number greater than one, so no integer is a limit invariant on it, for any
metric, map and spin-c structure. -/
theorem not_isLimitInvariant_flatTorus [MeasurableSpace (OverHalfSpace 3 (FlatTorus 3))]
    [BorelSpace (OverHalfSpace 3 (FlatTorus 3))] [T2Space (OverHalfSpace 3 (FlatTorus 3))]
    (g : Sanity.Metric (OverHalfSpace 3 (FlatTorus 3)))
    (o : Manifold.Orientation (𝓡∂ 3) (OverHalfSpace 3 (FlatTorus 3)))
    (φ : C^∞⟮𝓡∂ 3, OverHalfSpace 3 (FlatTorus 3); 𝓡 1, Circle⟯)
    (S : SmoothEulerStructure (𝓡∂ 3) (OverHalfSpace 3 (FlatTorus 3))) (n : ℤ) :
    ¬ IsLimitInvariant g o φ S n := by
  rintro ⟨-, hb, -⟩
  have h2 := two_le_bettiNumber_flatTorus
  rw [AlgebraicTopology.bettiNumber_eq_of_homotopyEquiv 1
    (OverHalfSpace.diffeomorph 3 (FlatTorus 3) ∞).toHomeomorph.toHomotopyEquiv, hb] at h2
  exact absurd h2 (not_le.2 Cardinal.one_lt_two)

/-! ### The class of the map to the circle must not vanish -/

section ConstantMap

/-- No value where the class is zero: for a constant map to the circle, whose form
`φ^* (dθ / 2π)` is zero and has zero class, no integer is the limit invariant, on any connected
manifold. -/
theorem not_isLimitInvariant_const {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [MeasurableSpace M]
    [BorelSpace M] [BoundarylessManifold (𝓡∂ 3) M] [PathConnectedSpace M]
    (g : Sanity.Metric M) (o : Manifold.Orientation (𝓡∂ 3) M) (c : Circle)
    (S : SmoothEulerStructure (𝓡∂ 3) M) (n : ℤ) :
    ¬ IsLimitInvariant g o (ContMDiffMap.const c) S n := by
  rintro ⟨-, -, ⟨α, hα, hne⟩, -⟩
  obtain ⟨x⟩ : Nonempty M := inferInstance
  have hloop : ∀ (a b : M) (hab : a = b) (γ : Path a a) (δ : Path b b), (∀ t, γ t = δ t) →
      Hurewicz.loopClass (AlgebraicTopology.coeffEquiv.{0} ℤ) a
          (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) =
        Hurewicz.loopClass (AlgebraicTopology.coeffEquiv.{0} ℤ) b
          (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ))) := by
    rintro a b rfl γ δ h
    rw [show γ = δ from Path.ext (funext h)]
  refine hne (AddMonoidHom.ext fun y => ?_)
  obtain ⟨p, rfl⟩ := Hurewicz.loopClass_surjective (X := M)
    (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) (AlgebraicTopology.coeffEquiv.{0} ℤ) x y
  induction p using Additive.rec with | ofMul p =>
  induction p using Path.Homotopic.Quotient.ind with | mk γ =>
  let σ : C(stdSimplex ℝ (Fin 2), M) :=
    ⟨fun z => γ (stdSimplexHomeomorphUnitInterval z),
      γ.continuous.comp stdSimplexHomeomorphUnitInterval.continuous⟩
  have h0 : σ (stdSimplex.vertex 0) = x := γ.source
  have h1 : σ (stdSimplex.vertex 1) = σ (stdSimplex.vertex 0) := γ.target.trans γ.source.symm
  have hy := AlgebraicTopology.cycleClass_ofSimplex_one ℤ σ h1
  rw [hloop _ x h0 (AlgebraicTopology.simplexLoop σ h1) γ fun t => by
    show γ (stdSimplexHomeomorphUnitInterval (stdSimplexHomeomorphUnitInterval.symm t)) = γ t
    rw [Homeomorph.apply_symm_apply]] at hy
  have h2 := hα.2.2 σ (ContinuousMap.const _ (Complex.arg (c : ℂ) / (2 * Real.pi))) h1.symm
    fun z => by
      have h3 : (2 * Real.pi * ((Complex.arg (c : ℂ) / (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
          (Complex.arg (c : ℂ) : ℂ) * Complex.I := by
        have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        push_cast
        field_simp
      have h4 := Complex.norm_mul_exp_arg_mul_I (c : ℂ)
      rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h4
      show (c : ℂ) = _
      rw [ContinuousMap.const_apply, h3, h4]
  rw [hy, ContinuousMap.const_apply, ContinuousMap.const_apply, sub_self] at h2
  exact_mod_cast h2

end ConstantMap

/-! ### A limit invariant of a manifold -/

section HalfTurnLimit

/-- The smooth map of the half-turn manifold to the circle along its axis. -/
noncomputable def halfTurnAxisMap : C^∞⟮𝓡 3, HalfTurn; 𝓡 1, Circle⟯ :=
  haveI := finrank_real_complex_fact'
  ⟨fun Q => ⟨HalfTurn.axisPhase Q, mem_sphere_zero_iff_norm.2 (HalfTurn.norm_axisPhase Q)⟩,
    HalfTurn.contMDiff_axisPhase.codRestrict_sphere _⟩

/-- **Example: a limit invariant.**  On the half-turn manifold, whose first Betti number is one,
with its flat metric and the map to the circle along the axis, the limit invariant of the spin-c
structure of the opposite of the pillowcase field is `0`, and no other integer: the degree of this
field on the torus fibres is negative, and then the perturbations near `r ⋆η` have no monopole
for any `r ≥ 0`, while `r ⋆η` lies off the wall. -/
theorem isLimitInvariant_halfTurn_neg_pillowField_iff
    (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) fun Q => -halfTurnPillowField Q)
    (n : ℤ) :
    IsLimitInvariant HalfTurn.metric HalfTurn.orientation halfTurnAxisMap
      (SmoothEulerStructure.mk _ hv) n ↔ n = 0 := by
  have hf := HalfTurn.isLocalFrameOn_frame
  set v : (Q : HalfTurn) → TangentSpace (𝓡 3) Q := fun Q => -halfTurnPillowField Q with hvdef
  have hv0 : ∀ Q, v Q ≠ 0 := fun Q => neg_ne_zero.2 (halfTurnPillowField_ne_zero Q)
  have hvs : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun Q => (⟨Q, v Q⟩ : TangentBundle (𝓡 3) HalfTurn)) :=
    contMDiff_halfTurnPillowField.neg_section
  set A := ∫ Q, areaComponent HalfTurn.frame (direction hf v) 1 2 Q ∂frameVolume HalfTurn.frame
    with hA
  have hAneg : A < 0 := by
    rw [hA, integral_areaComponent_neg_halfTurnPillowField]
    exact neg_neg_of_pos integral_halfTurnPillowJacobian_pos
  have hω : ∀ r : ℝ, (IsLimitInvariant.mapPerturbation HalfTurn.metric HalfTurn.orientation r
      fun Q => (halfTurnAxisMap Q : ℂ)) = frameTwoForm hf fun _ => ![2 * r, 0, 0] :=
    IsLimitInvariant.mapPerturbation_axisPhase_halfTurn
  have hno : ∀ (e : Fin 3 → (Q : HalfTurn) → TangentSpace (𝓡 3) Q)
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      (u : (Q : HalfTurn) → TangentSpace (𝓡 3) Q)
      (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u),
      (∀ Q i j, HalfTurn.metric.inner Q (e i Q) (e j Q) = if i = j then 1 else 0) →
      (∀ Q, ((he.toBasisAt (mem_univ Q)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation = HalfTurn.orientation.toFun Q) →
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun Q => (⟨Q, u Q⟩ : TangentBundle (𝓡 3) HalfTurn)) →
      SmoothEulerStructure.mk u hu = SmoothEulerStructure.mk v hv →
      ∀ r : ℝ, 0 ≤ r → ∀ η' : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ,
        IsLimitInvariant.IsNear HalfTurn.metric HalfTurn.orientation
          (fun Q => (halfTurnAxisMap Q : ℂ)) e r (-A / 19) η' →
        ∀ c : Configuration he, ¬ IsMonopole he u η' c := by
    intro e he u hu hg ho hsm hS r hr η' hnear
    have hu0 : ∀ Q, u Q ≠ 0 := hu.2.1
    have hAu := integral_areaComponent_halfTurn_eq_of_homologous hf hsm hu0 hvs hv0
      (Quotient.exact hS)
    refine not_isMonopole_halfTurn_of_axis_perturbation he hg ho hsm hu0 (R := 2 * r)
      (ε := -A / 19) ?_ ?_ ?_
    · rw [hAu]
      nlinarith
    · rw [hAu, ← hA, abs_of_neg hAneg]
      linarith
    · filter_upwards [hnear] with Q hQ i
      rw [← hω r]
      exact (hQ (i + 1) (i + 2)).le
  have hε : 0 < -A / 19 := by linarith
  constructor
  · intro h
    obtain ⟨e, he, u, hu, hg, ho, hsm, hS, hex⟩ := h.2.2.2.2
    obtain ⟨r, hr, hr'⟩ := hex 0
    obtain ⟨η', -, hnear, -, hcount⟩ := hr' _ hε
    exact (isMonopoleCount_iff_of_forall_not_isMonopole hsm hu.2.1
      (hno e he u hu hg ho hsm hS r hr η' hnear) n).1 hcount
  · rintro rfl
    obtain ⟨α, hα⟩ := HalfTurn.exists_windingHom_axisPhase
    have h1 := HalfTurn.windingHom_axisPhase_axisClass hα
    refine ⟨inferInstance, HalfTurn.bettiNumber_one, ⟨α, hα, fun h => ?_⟩, ?_, ?_⟩
    · rw [h] at h1
      exact zero_ne_one h1
    · intro e he u hu hg ho hsm hS
      exact ⟨0, fun r hr => ⟨_, hε, fun η' _ hnear _ n' hn' =>
        (isMonopoleCount_iff_of_forall_not_isMonopole hsm hu.2.1
          (hno e he u hu hg ho hsm hS r hr η' hnear) n').1 hn'⟩⟩
    · refine ⟨HalfTurn.frame, hf, v, hv, fun Q i j => HalfTurn.inner_frame i j Q,
        HalfTurn.orientation_frame, hvs, rfl, fun r₀ => ⟨max r₀ 0, le_max_left _ _,
          fun ε' hε' => ?_⟩⟩
      set r := max r₀ 0 with hr
      have hmem : ∀ k, (IsLimitInvariant.mapPerturbation HalfTurn.metric HalfTurn.orientation r
          fun Q => (halfTurnAxisMap Q : ℂ)) ∈ restrictedPerturbations hf v k := by
        intro k
        rw [hω, mem_restrictedPerturbations_halfTurn_iff_integral_ne hf hvs hv0,
          (integral_frameTwoForm_const_halfTurn ![2 * r, 0, 0]).2, ← hA]
        refine ⟨frameTwoForm_const_mem_closedTwoForms_halfTurn k _, ne_of_gt (hAneg.trans_le ?_)⟩
        exact mul_nonneg MeasureTheory.measureReal_nonneg
          (mul_nonneg zero_le_two (le_max_right r₀ 0))
      have hno' := hno HalfTurn.frame hf v hv (fun Q i j => HalfTurn.inner_frame i j Q)
        HalfTurn.orientation_frame hvs rfl r (le_max_right r₀ 0) _
        (Filter.Eventually.of_forall fun Q i j => by rw [sub_self, abs_zero]; exact hε)
      exact ⟨_, fun k => (sameComponent_self_iff hf v k _).2 (hmem k),
        Filter.Eventually.of_forall fun Q i j => by rw [sub_self, abs_zero]; exact hε',
        fun k => (isSuitable_iff_of_forall_not_isMonopole hvs hv0 hno').2 (hmem k),
        (isMonopoleCount_iff_of_forall_not_isMonopole hvs hv0 hno' 0).2 rfl⟩

/-- **A manifold with a limit invariant.**  The half-turn manifold, with first Betti number one,
has for its flat metric, its orientation and the map along the axis a spin-c structure whose
limit invariant is `0`, and no other integer. -/
theorem exists_isLimitInvariant_halfTurn :
    ∃ (φ : C^∞⟮𝓡 3, HalfTurn; 𝓡 1, Circle⟯) (S : SmoothEulerStructure (𝓡 3) HalfTurn),
      (fun Q => (φ Q : ℂ)) = HalfTurn.axisPhase ∧
      IsLimitInvariant HalfTurn.metric HalfTurn.orientation φ S 0 ∧
      ∀ n, IsLimitInvariant HalfTurn.metric HalfTurn.orientation φ S n → n = 0 := by
  have hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) fun Q => -halfTurnPillowField Q :=
    ⟨contMDiff_halfTurnPillowField.neg_section.continuous,
      fun Q => neg_ne_zero.2 (halfTurnPillowField_ne_zero Q), fun Q hQ => by
        rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hQ
        exact absurd hQ (notMem_empty Q)⟩
  exact ⟨halfTurnAxisMap, _, rfl, (isLimitInvariant_halfTurn_neg_pillowField_iff hv 0).2 rfl,
    fun n => (isLimitInvariant_halfTurn_neg_pillowField_iff hv n).1⟩

end HalfTurnLimit

end SeibergWitten
