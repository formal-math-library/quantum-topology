import Canon.Other.Proofs.CharacterVariety.LiouvilleMeasure
import Canon.Other.Proofs.Manifold.HeegaardSplitting
import Canon.Other.Proofs.Manifold.OrientedHomeomorph
import Canon.Other.Proofs.Manifold.StandardOrientation
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The SU(2) intersection number of a Heegaard splitting

A Heegaard splitting of genus `g` with a marking gives two homomorphisms of the surface group onto
free groups. The representations of the two handlebodies in `SU(2)` then sit inside those of the
surface, and after a compactly supported isotopy their irreducible classes meet in finitely many
points, which Casson counts with signs.

Everything is written on tuples of matrices, before dividing by conjugation. An isotopy of the
space of classes is given by an equivariant one of the tuples, and the orientation of a space of
classes is the one which, followed by that of the conjugation orbit, is the orientation of the
tuples.

## Main definitions

* `Canon.HeegaardMarking`: a Heegaard splitting with free generators of the two handlebodies and
  standard generators of the surface, oriented as the boundary of the first handlebody;
* `Canon.CassonHeegaard.surfaceRepresentations`, `Canon.CassonHeegaard.handlebodyImage`;
* `Canon.CassonHeegaard.IsEquivariantIsotopy`;
* `Canon.CassonHeegaard.HasLocalSign`, `Canon.CassonHeegaard.HasIntersectionNumber`.
-/

noncomputable section

open Matrix Set Topology Module
open scoped Manifold ContDiff

namespace Canon

/-- A marking of a Heegaard splitting of genus `g` of an oriented 3-manifold into the handlebodies
`U` and `V`: a base point on their common boundary surface `U ∩ V`, standard generators `aᵢ, bᵢ`
of the group of the surface, and free generators of the groups of `U` and of `V`, in which the
maps induced by the inclusions of the surface are written. The first two generators are simple
loops crossing once, positively for the orientation of the surface as the boundary of `U`, outward
normal first.

-/
structure HeegaardMarking {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    (o : ManifoldOrientation (𝓡 3) M) (g : ℕ) (U V : Set M) where
  /-- `U` and `V` are the handlebodies of a splitting of genus `g`. -/
  splitting : IsHeegaardSplitting g U V
  /-- The base point. -/
  base : ↥(U ∩ V)
  /-- The generators `aᵢ`. -/
  a : Fin g → FundamentalGroup ↥(U ∩ V) base
  /-- The generators `bᵢ`. -/
  b : Fin g → FundamentalGroup ↥(U ∩ V) base
  /-- They are standard generators of the surface group. -/
  generators : CharacterVariety.IsStandardSurfaceGenerators a b
  /-- The first two cross positively at the base point. -/
  crossing : ∀ i : Fin g, (i : ℕ) = 0 →
    ∃ (φ : EuclideanSpace ℝ (Fin 3) → M) (p q : Path base base),
      IsOpenEmbedding φ ∧
      IsTopologicallyOrientationPreserving (standardOrientation 3) o φ ∧
      φ ⁻¹' U = {v | v 2 ≤ 0} ∧ φ ⁻¹' V = {v | 0 ≤ v 2} ∧ φ 0 = base ∧
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = a i ∧
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) = b i ∧
      InjOn p {t | t ≠ 1} ∧ InjOn q {t | t ≠ 1} ∧ range p ∩ range q = {base} ∧
      ∀ᶠ t : unitInterval in 𝓝[≠] 0,
        (∃ s > 0, (p t : M) = φ (EuclideanSpace.single 0 s)) ∧
        (∃ s < 0, (p (unitInterval.symm t) : M) = φ (EuclideanSpace.single 0 s)) ∧
        (∃ s > 0, (q t : M) = φ (EuclideanSpace.single 1 s)) ∧
        (∃ s < 0, (q (unitInterval.symm t) : M) = φ (EuclideanSpace.single 1 s))
  /-- Free generators of the group of the first handlebody. -/
  freeLeft : FreeGroup (Fin g) ≃* FundamentalGroup ↥U (Set.inclusion Set.inter_subset_left base)
  /-- Free generators of the group of the second handlebody. -/
  freeRight : FreeGroup (Fin g) ≃* FundamentalGroup ↥V (Set.inclusion Set.inter_subset_right base)

namespace HeegaardMarking

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : ManifoldOrientation (𝓡 3) M} {g : ℕ} {U V : Set M}

/-- The map of fundamental groups induced by the inclusion of the surface in the first handlebody,
as the words in its free generators of the surface generators, in the order `aᵢ`, `bᵢ`.
-/
def leftWord (m : HeegaardMarking o g U V) (j : Fin g × Fin 2) : FreeGroup (Fin g) :=
  m.freeLeft.symm (FundamentalGroup.map
    ⟨Set.inclusion Set.inter_subset_left, continuous_inclusion Set.inter_subset_left⟩ m.base
    (![m.a j.1, m.b j.1] j.2))

/-- The map of fundamental groups induced by the inclusion of the surface in the second handlebody,
as the words in its free generators of the surface generators, in the order `aᵢ`, `bᵢ`.
-/
def rightWord (m : HeegaardMarking o g U V) (j : Fin g × Fin 2) : FreeGroup (Fin g) :=
  m.freeRight.symm (FundamentalGroup.map
    ⟨Set.inclusion Set.inter_subset_right, continuous_inclusion Set.inter_subset_right⟩ m.base
    (![m.a j.1, m.b j.1] j.2))

end HeegaardMarking

namespace CassonHeegaard

variable {g : ℕ} {ι κ : Type*}

/-- The space `SU(2)^ι` of tuples of special unitary matrices of size two, indexed by `ι`. -/
abbrev SUTwoTuple (ι : Type*) := ι → specialUnitaryGroup (Fin 2) ℂ

/-- The tuple leaves no line of `ℂ²` invariant. -/
def IsIrreducibleTuple (u : SUTwoTuple ι) : Prop :=
  CharacterVariety.IsIrreducible (CharacterVariety.suTwoToSLTwo.comp (FreeGroup.lift u))

/-- Conjugation of each member of a tuple by `k`. -/
def conjugate (k : specialUnitaryGroup (Fin 2) ℂ) (u : SUTwoTuple ι) : SUTwoTuple ι :=
  fun i => k * u i * k⁻¹

/-- The value on a tuple of the product of the commutators. -/
def relatorValue (x : SUTwoTuple (Fin g × Fin 2)) : specialUnitaryGroup (Fin 2) ℂ :=
  FreeGroup.lift x (SurfaceWord.orientableWord g)

/-- The space of irreducible representations in `SU(2)` of the group of a closed surface of genus
`g`, the irreducible part of `Hom (π₁, SU(2))`, as the tuples of values `(aᵢ, bᵢ)` satisfying the
relation. It is not the space of their classes, which is its quotient by conjugation.

-/
def surfaceRepresentations (g : ℕ) : Set (Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) :=
  {x | relatorValue x = 1 ∧ IsIrreducibleTuple x}

/-- The tuple that the words `w` give on `u`: restriction of a representation of a handlebody to
its surface. -/
def restriction (w : Fin g × Fin 2 → FreeGroup (Fin g)) (u : SUTwoTuple (Fin g)) :
    SUTwoTuple (Fin g × Fin 2) :=
  fun j => FreeGroup.lift u (w j)

/-- The image among the representations of the surface of the irreducible representations of a
handlebody, by restriction along the words `w`.
-/
def handlebodyImage (w : Fin g × Fin 2 → FreeGroup (Fin g)) :
    Set (Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) :=
  restriction w '' {u | IsIrreducibleTuple u}

/-- The matrix entries of a tuple. -/
def entries (x : SUTwoTuple ι) : ι → Fin 2 → Fin 2 → ℂ :=
  fun i r c => (x i : Matrix (Fin 2) (Fin 2) ℂ) r c

/-- A smooth isotopy of the irreducible representations of the surface group, supported in a
compact set and commuting with conjugation: it is one of the space of their classes, lifted.

-/
structure IsEquivariantIsotopy
    (Φ : ℝ → (Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) →
      Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) : Prop where
  /-- The family and its inverse are smooth. -/
  smooth : ∃ F G : ℝ → (Fin g × Fin 2 → Fin 2 → Fin 2 → ℂ) → Fin g × Fin 2 → Fin 2 → Fin 2 → ℂ,
    ContDiff ℝ ∞ (Function.uncurry F) ∧ ContDiff ℝ ∞ (Function.uncurry G) ∧
    ∀ t, ∀ x ∈ surfaceRepresentations g,
      F t (entries x) = entries (Φ t x) ∧ G t (entries (Φ t x)) = entries x
  /-- Each member permutes the irreducible representations. -/
  bijOn : ∀ t, BijOn (Φ t) (surfaceRepresentations g) (surfaceRepresentations g)
  /-- It starts at the identity. -/
  zero : ∀ x ∈ surfaceRepresentations g, Φ 0 x = x
  /-- Nothing moves outside a compact set. -/
  compactSupport : ∃ C ⊆ surfaceRepresentations g, IsCompact C ∧
    ∀ t, ∀ x ∈ surfaceRepresentations g, x ∉ C → Φ t x = x
  /-- It commutes with conjugation. -/
  map_conjugate : ∀ t, ∀ x ∈ surfaceRepresentations g, ∀ k,
    Φ t (conjugate k x) = conjugate k (Φ t x)

/-- The matrices of the quaternion units `i`, `j`, `k`. -/
def suTwoUnit : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![Complex.I, 0; 0, -Complex.I], !![0, 1; -1, 0], !![0, Complex.I; Complex.I, 0]]

/-- The one-parameter group `t ↦ cos t + sin t e` of the `l`th quaternion unit `e`. -/
def oneParameter (l : Fin 3) (t : ℝ) : specialUnitaryGroup (Fin 2) ℂ :=
  ⟨(Real.cos t : ℂ) • 1 + (Real.sin t : ℂ) • suTwoUnit l, by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    have h : (Real.cos t : ℂ) * Real.cos t + Real.sin t * Real.sin t = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq,
        Real.cos_sq_add_sin_sq, Complex.ofReal_one]
    constructor
    · ext r c
      fin_cases l <;> fin_cases r <;> fin_cases c <;>
        simp [suTwoUnit, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, -Complex.ofReal_cos,
          -Complex.ofReal_sin] <;>
        first
        | linear_combination h
        | linear_combination h - (Real.sin t : ℂ) * Real.sin t * Complex.I_mul_I
        | ring
    · fin_cases l <;>
        simp [suTwoUnit, Matrix.det_fin_two, -Complex.ofReal_cos, -Complex.ofReal_sin] <;>
        first
        | linear_combination h
        | linear_combination h - (Real.sin t : ℂ) * Real.sin t * Complex.I_mul_I
        | ring⟩

/-- The velocity at time `0` of a curve of tuples, translated to the identity on the left, in the
coordinates of the quaternion units. -/
def velocity (c : ℝ → SUTwoTuple ι) (j : ι × Fin 3) : ℝ :=
  let X : Matrix (Fin 2) (Fin 2) ℂ := star (c 0 j.1 : Matrix (Fin 2) (Fin 2) ℂ) *
    Matrix.of fun r s => deriv (fun t => (c t j.1 : Matrix (Fin 2) (Fin 2) ℂ) r s) 0
  ![(X 0 0).im, (X 0 1).re, (X 0 1).im] j.2

/-- The differential at `u` of a map of tuples, in left-translated quaternion coordinates. -/
def differentialMatrix [DecidableEq κ] (f : SUTwoTuple κ → SUTwoTuple ι) (u : SUTwoTuple κ) :
    Matrix (ι × Fin 3) (κ × Fin 3) ℝ :=
  Matrix.of fun r c =>
    velocity (fun t => f (Function.update u c.1 (u c.1 * oneParameter c.2 t))) r

/-- The velocities of conjugation by the one-parameter groups of the quaternion units. -/
def orbitMatrix (u : SUTwoTuple ι) : Matrix (ι × Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r l => velocity (fun t => conjugate (oneParameter l t) u) r

/-- The differential at `x` of the product of the commutators. -/
def relatorDifferential (x : SUTwoTuple (Fin g × Fin 2)) :
    Matrix (Fin 3) ((Fin g × Fin 2) × Fin 3) ℝ :=
  Matrix.of fun l c => differentialMatrix (fun y (_ : Unit) => relatorValue y) x ((), l) c

/-- The columns `D A` without the last block, then `E B` without the last block, then `J`, then
`N`, in blocks of three numbered by `a₁, b₁, a₂, b₂, …`. -/
def intersectionFrame (D E : Matrix ((Fin g × Fin 2) × Fin 3) (Fin g × Fin 3) ℝ)
    (A B : Matrix (Fin g × Fin 3) (Fin g × Fin 3) ℝ)
    (J N : Matrix ((Fin g × Fin 2) × Fin 3) (Fin 3) ℝ) :
    Matrix ((Fin g × Fin 2) × Fin 3) ((Fin g × Fin 2) × Fin 3) ℝ :=
  Matrix.of fun r c =>
    let m := 2 * (c.1.1 : ℕ) + c.1.2
    if h : m + 1 < g then (D * A) r (⟨m, by omega⟩, c.2)
    else if h' : m + 2 < 2 * g then (E * B) r (⟨m + 1 - g, by omega⟩, c.2)
    else if m + 2 = 2 * g then J r c.2 else N r c.2

/-- The sign `s` of two transverse frames: `D A`, completed from `Ju`, and `E B`, completed from
`Jv`, for framings `A`, `B` of positive determinant, with `J` and with `N` of positive image under
`R`, form a frame whose determinant has the sign `s`. -/
def IsFrameSign (D E : Matrix ((Fin g × Fin 2) × Fin 3) (Fin g × Fin 3) ℝ)
    (Ju Jv : Matrix (Fin g × Fin 3) (Fin 3) ℝ) (J : Matrix ((Fin g × Fin 2) × Fin 3) (Fin 3) ℝ)
    (R : Matrix (Fin 3) ((Fin g × Fin 2) × Fin 3) ℝ) (s : ℤ) : Prop :=
  ∃ (A B : Matrix (Fin g × Fin 3) (Fin g × Fin 3) ℝ)
    (N : Matrix ((Fin g × Fin 2) × Fin 3) (Fin 3) ℝ),
    0 < A.det ∧ 0 < B.det ∧ 0 < (R * N).det ∧
    (∀ r l, ∀ i : Fin g, (i : ℕ) + 1 = g → A r (i, l) = Ju r l) ∧
    (∀ r l, ∀ i : Fin g, (i : ℕ) + 1 = g → B r (i, l) = Jv r l) ∧
    let d := (intersectionFrame D E A B J N).det
    (0 < d ∧ s = 1) ∨ (d < 0 ∧ s = -1)

/-- The map `f` is differentiable at `u`, and to first order there it takes values in the
representations of the surface and commutes with conjugation: its entries extend near `u` to a
function of tuples of matrices that is differentiable there, its value satisfies the relation, the
relation kills its differential, and that carries the conjugation orbit of `u` to that of `f u`. -/
def IsTangentAt (f : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2))
    (u : SUTwoTuple (Fin g)) : Prop :=
  (∃ F : (Fin g → Fin 2 → Fin 2 → ℂ) → Fin g × Fin 2 → Fin 2 → Fin 2 → ℂ,
    DifferentiableAt ℝ F (entries u) ∧ ∀ᶠ x in 𝓝 u, F (entries x) = entries (f x)) ∧
  relatorValue (f u) = 1 ∧ relatorDifferential (f u) * differentialMatrix f u = 0 ∧
    differentialMatrix f u * orbitMatrix u = orbitMatrix (f u)

/-- The sign `s` of the meeting in the space of classes of the images of `f` and `h` at `f u` and
`h v = f u`. The tangent spaces of the two spaces of classes are framed so that the frame followed
by the conjugation orbit is positive, that of the surface so that its frame followed by the orbit
and by vectors with positive image under the relation is positive; `s` compares the two frames,
that of `f` first, with the frame of the surface followed by the orbit and those vectors, in this
order. A sign exists only where they meet transversally and both maps are differentiable and, to
first order, equivariant maps into the representations of the surface.

-/
def HasLocalSign (f h : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2))
    (u v : SUTwoTuple (Fin g)) (s : ℤ) : Prop :=
  f u = h v ∧ (IsTangentAt f u ∧ IsTangentAt h v) ∧
    IsFrameSign (differentialMatrix f u) (differentialMatrix h v) (orbitMatrix u)
      (orbitMatrix v) (orbitMatrix (h v)) (relatorDifferential (h v)) s

/-- The sum of the exponents of the `k`th generator in a word. -/
def exponentSum (k : Fin g) (w : FreeGroup (Fin g)) : ℤ :=
  Multiplicative.toAdd (FreeGroup.lift (fun i => Multiplicative.ofAdd (if i = k then 1 else 0)) w)

/-- The matrix from first homology of the surface to that of the first handlebody followed by
that of the second, in the bases of the generators. -/
def homologyMatrix (wU wV : Fin g × Fin 2 → FreeGroup (Fin g)) :
    Matrix (Fin g × Fin 2) (Fin g × Fin 2) ℤ :=
  Matrix.of fun r c =>
    let m := 2 * (r.1 : ℕ) + r.2
    if h : m < g then exponentSum ⟨m, h⟩ (wU c)
    else exponentSum ⟨m - g, by omega⟩ (wV c)

/-- The algebraic intersection number `n` in the space of classes of irreducible surface
representations of the first handlebody's classes, moved by the time-one map of the equivariant
isotopy `Φ`, with the second's. The words `wU`, `wV` are those in which a marking writes the
inclusions of the surface, and both restrictions must land in the irreducible representations of
the surface. The two meet transversally in finitely many pairs of classes and `n` is the sum of
their signs, times the sign by which the bases of first homology of the two handlebodies, put
together, differ from that of the surface. There is no such number unless those bases give one of
the rational homology of the surface.

-/
def HasIntersectionNumber (wU wV : Fin g × Fin 2 → FreeGroup (Fin g))
    (Φ : ℝ → (Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) →
      Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) (n : ℤ) : Prop :=
  (homologyMatrix wU wV).det ≠ 0 ∧ IsEquivariantIsotopy Φ ∧
  (handlebodyImage wU ⊆ surfaceRepresentations g ∧
    handlebodyImage wV ⊆ surfaceRepresentations g) ∧
  ∃ (R : Finset (SUTwoTuple (Fin g) × SUTwoTuple (Fin g)))
    (s : SUTwoTuple (Fin g) × SUTwoTuple (Fin g) → ℤ),
    (∀ p ∈ R, IsIrreducibleTuple p.1 ∧ IsIrreducibleTuple p.2 ∧
      HasLocalSign (Φ 1 ∘ restriction wU) (restriction wV) p.1 p.2 (s p)) ∧
    (∀ u v, IsIrreducibleTuple u → IsIrreducibleTuple v →
      Φ 1 (restriction wU u) = restriction wV v →
        ∃! p, p ∈ R ∧ ∃ k, conjugate k p.1 = u ∧ conjugate k p.2 = v) ∧
    n = (homologyMatrix wU wV).det.sign * ∑ p ∈ R, s p

end CassonHeegaard

end Canon

end
