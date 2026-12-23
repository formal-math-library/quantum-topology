/-
Marked complex structures on a closed surface as Fuchsian representations, and periods of
harmonic one-forms with values in a flat bundle.
-/
import Canon.QuantumRep.SUn.Moduli
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Marked complex structures and twisted periods

By uniformisation, a point of the Teichmüller space of a closed surface of genus `g ≥ 2` is an
orientation-preserving isomorphism of the surface group onto a discrete subgroup of
`PSL(2, ℝ)`, up to conjugation.  Such an isomorphism is carried here by a lift to `SL(2, ℝ)`,
read on the central extension of the surface group, whose centre the lift sends to `1`.

The orientation is read off the relation `∏ [aᵢ, bᵢ] = 1`: the translates of a point along the
prefixes of the relator are the corners of a closed geodesic polygon, whose area, counted with
the sign of the winding, is `4π(g - 1)` for a marking that preserves the orientation and its
negative for one that reverses it.  The hyperbolic area form `dx ∧ dy / y²` is the differential
of `dx / y`, so this area is the sum over the sides of the integrals of `dx / y`.

A holomorphic one-form on the marked Riemann surface with values in a flat bundle is an
automorphic function on the upper half-plane; the periods of the harmonic one-form that it
determines form a cocycle of the surface group.

## Main definitions

* `QuantumRep.SUn.IsTeichmullerPoint`: orientation-preserving marked Fuchsian representations.
* `QuantumRep.SUn.SameMarkedStructure`: two of them give one point of Teichmüller space.
* `QuantumRep.SUn.IsAdjointDifferential`, `QuantumRep.SUn.harmonicPeriod`: twisted holomorphic
  forms and the periods of the harmonic forms that they determine.
-/

open FlatConnection UpperHalfPlane
open scoped ContDiff MatrixGroups ComplexConjugate

noncomputable section

namespace QuantumRep.SUn

variable {g n : ℕ} {d : ZMod n}

/-- The value of a representation in `SL(2, ℝ)` at a generator of the surface group. -/
def markedGenerator (h : SurfaceGroupExtension g →* SL(2, ℝ)) (x : Fin g × Fin 2) : SL(2, ℝ) :=
  h (PresentedGroup.of (some x))

/-- The automorphy factor `cz + d` of a real matrix. -/
def automorphyFactor (a : SL(2, ℝ)) (z : ℂ) : ℂ :=
  (a.1 1 0 : ℂ) * z + (a.1 1 1 : ℂ)

/-- The integral of `dx / y` along the geodesic segment from `z` to `w` in the upper
half-plane. -/
def geodesicAreaIntegral (z w : ℍ) : ℝ :=
  2 * Real.arctan ((w.re - z.re) / (z.im + w.im))

/-- The corner number `j` of the polygon of the relator: the translate of `p` by the prefix of
length `j` of the word `∏ [aᵢ, bᵢ]`. -/
def relatorVertex (h : SurfaceGroupExtension g →* SL(2, ℝ)) (p : ℍ) (j : ℕ) : ℍ :=
  h (PresentedGroup.mk (surfaceExtensionRels g)
    (FreeGroup.map some (FreeGroup.mk ((surfaceWord g).take j)))) • p

/-- The area, counted with the sign of the winding, of the geodesic polygon whose successive
corners are the translates of `p` by the prefixes of the relator: the sum over the sides of the
integrals of `dx / y`, as `d(dx / y) = dx ∧ dy / y²` is the hyperbolic area form. -/
def relatorArea (h : SurfaceGroupExtension g →* SL(2, ℝ)) (p : ℍ) : ℝ :=
  ∑ j ∈ Finset.range (surfaceWord g).length,
    geodesicAreaIntegral (relatorVertex h p j) (relatorVertex h p (j + 1))

/-- A point of the Teichmüller space of the closed oriented surface of genus `g`, given by an
orientation-preserving isomorphism `φ` of the surface group `π` onto a discrete subgroup of
`PSL(2, ℝ)`, through a lift `h` of `φ` to `SL(2, ℝ)` on the central extension of `π`: `h` sends
the central generator to `1`; an element goes to a central matrix `±1` only when it is a power of
the central generator, so that `φ` is injective; the image is discrete; and the polygon of the
relator has positive area, so that `φ` preserves the orientation.

For `g ≥ 2` the sign of the area says what the source asks: `φ` comes from a homeomorphism of a
marked surface of genus `g` onto the quotient of the half-plane by the image of `φ`, and this
homeomorphism preserves the orientation.  The agreement is proved in
`Canon/Lemmas/QuantumRep/InducedMarking`: in short by `LaszloTransport.isTeichmullerPoint_iff`, and
for any given marked surface by `LaszloTransport.isTeichmullerPoint_iff_exists_homeomorph`.  The
area is then `4π(g - 1)` (`FurtherTheory.Faithful.relatorArea_eq`); it is `-4π(g - 1)` if `φ`
reverses the orientation.

Goldman reads the orientation off the surface: some homeomorphism onto `ℍ / φ(π)` that keeps the
orientations has to induce `φ`. For `g ≥ 2` and a marked surface whose marking preserves the
orientation (`QuantumRep.SUn.MarkingPreservesOrientation`) such a homeomorphism exists if and only
if the area is positive: `RefinedNotions.isTeichmullerPoint_iff_exists_homeomorph`.

See more: goldman-symplectic-nature p.12
See more: andersen-asymptotic-faithfulness p.5
Convention: one representative, in `Hom(π, G)/G` for `G = PSL(2, ℝ)`, read through a lift to `SL(2, ℝ)`; `aᵢ` meets `bᵢ` with sign `+1`, so that `∏ [aᵢ, bᵢ]` runs anticlockwise round the polygon, and orientation is the sign of its area; `g ≥ 2` is left to the place of use. -/
def IsTeichmullerPoint (h : SurfaceGroupExtension g →* SL(2, ℝ)) : Prop :=
  h (SurfaceGroupExtension.centre g) = 1 ∧
    (Subgroup.center SL(2, ℝ)).comap h = Subgroup.zpowers (SurfaceGroupExtension.centre g) ∧
    DiscreteTopology h.range ∧ 0 < relatorArea h UpperHalfPlane.I

/-- The homomorphism to `G = PSL(2, ℝ)` underneath a homomorphism to `SL(2, ℝ)`. -/
def projectiveHom (h : SurfaceGroupExtension g →* SL(2, ℝ)) :
    SurfaceGroupExtension g →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ :=
  (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))).comp h

/-- Two marked hyperbolic surfaces, given by points `h` and `h'` in the sense of
`QuantumRep.SUn.IsTeichmullerPoint`, are equivalent, that is, they give one point of Teichmüller
space: the isomorphisms of the surface group onto discrete subgroups of `G = PSL(2, ℝ)` under
`h` and `h'` are conjugate by an element of `G`, so that they are one element of `Hom(π, G)/G`.

See more: goldman-symplectic-nature p.12
Convention: the marked surfaces are read through uniformisation, as there, so a conformal isomorphism commuting with the markings up to homotopy is conjugation by an element of `PSL(2, ℝ)`. -/
def SameMarkedStructure (h h' : SurfaceGroupExtension g →* SL(2, ℝ)) : Prop :=
  IsTeichmullerPoint h ∧ IsTeichmullerPoint h' ∧
    ∃ a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ,
      ∀ x, projectiveHom h' x = a * projectiveHom h x * a⁻¹

/-- A smooth path in the space of marked Fuchsian representations: at every time a point of
Teichmüller space, with smooth matrix entries at every generator. -/
def IsSmoothMarkingCurve (c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)) : Prop :=
  (∀ t, IsTeichmullerPoint (c t)) ∧
    ∀ (x : Fin g × Fin 2) (i j : Fin 2), ContDiff ℝ ∞ fun t => (markedGenerator (c t) x).1 i j

/-- The velocity at time `t` of a path of marked Fuchsian representations: the derivatives of
the matrices of the generators. -/
def markingVelocity (c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)) (t : ℝ) :
    Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  fun x => Matrix.of fun i j => deriv (fun τ => (markedGenerator (c τ) x).1 i j) t

/-- A holomorphic one-form on the surface marked by `h` with values in the complexified adjoint
bundle of the flat connection of `ρ`: a holomorphic trace-free matrix function `f` on the upper
half-plane with `f(hz) h'(z) = ρ f(z) ρ⁻¹` for every generator. -/
def IsAdjointDifferential (h : SurfaceGroupExtension g →* SL(2, ℝ)) (ρ : IrreducibleRep g n d)
    (f : ℂ → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ i j, DifferentiableOn ℂ (fun z => f z i j) {z | 0 < z.im}) ∧
    (∀ z : ℍ, Matrix.trace (f z) = 0) ∧
    ∀ (x : Fin g × Fin 2) (z : ℍ),
      (automorphyFactor (markedGenerator h x) z ^ 2)⁻¹ • f ((markedGenerator h x • z : ℍ) : ℂ) =
        ρ.holonomy (FreeGroup.of x) * f z * star (ρ.holonomy (FreeGroup.of x))

/-- The value at a vector `v` at `z` of the one-form `f dz - (f dz)*`, which for holomorphic `f`
is the harmonic one-form with values in the skew-Hermitian matrices with `(1, 0)` part `f dz`. -/
def harmonicForm (f : ℂ → Matrix (Fin n) (Fin n) ℂ) (z v : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  v • f z - star (v • f z)

/-- The integral of `QuantumRep.SUn.harmonicForm f` along the straight segment from `z` to
`w`. -/
def segmentPeriod (f : ℂ → Matrix (Fin n) (Fin n) ℂ) (z w : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => ∫ t in (0 : ℝ)..1, harmonicForm f (z + t * (w - z)) (w - z) i j

/-- The class in `H¹(Σ, d_A) ≅ H¹(π, ad ρ)` of the harmonic one-form with values in the adjoint
bundle of `ρ` that has `(1, 0)` part `f dz` on the marked Riemann surface `ℍ / h(π)` of a point
`h` of Teichmüller space, as the group cocycle of its periods: at the element `y` of the surface
group, the integral of `f dz - (f dz)*` over the upper half-plane along a path from `i` to its
translate `y • i`, for which the straight segment is taken.

See more: andersen-asymptotic-faithfulness p.5
Convention: a flat connection is read through its holonomy `ρ`, a complex structure through its uniformisation `h`, a class of `H¹(Σ, d_A)` through de Rham to group cohomology, integrating from `i`; the harmonic forms with skew-Hermitian values are the `f dz - (f dz)*`, `f` holomorphic. -/
def harmonicPeriod (h : SurfaceGroupExtension g →* SL(2, ℝ)) (_hh : IsTeichmullerPoint h)
    {ρ : IrreducibleRep g n d} {f : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (_hf : IsAdjointDifferential h ρ f) (y : SurfaceGroupExtension g) :
    Matrix (Fin n) (Fin n) ℂ :=
  segmentPeriod f Complex.I ((h y • UpperHalfPlane.I : ℍ) : ℂ)

/-- A multiple of a holomorphic one-form with values in the adjoint bundle is one. -/
theorem IsAdjointDifferential.const_smul {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    {ρ : IrreducibleRep g n d} {f : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hf : IsAdjointDifferential h ρ f) (a : ℂ) : IsAdjointDifferential h ρ fun z => a • f z := by
  refine ⟨fun i j => ?_, fun z => by simp [Matrix.trace_smul, hf.2.1 z], fun x z => ?_⟩
  · simpa using (hf.1 i j).const_mul a
  · simp only [Matrix.mul_smul, Matrix.smul_mul]
    rw [smul_comm, hf.2.2 x z]

end QuantumRep.SUn
