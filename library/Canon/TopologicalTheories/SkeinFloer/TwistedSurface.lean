/-
The twisted character variety of a once stabilised surface near the representation variety.
-/
import Canon.Lemmas.Surface.SurfaceRelator
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The twisted character variety near the representation variety of the surface

For a surface `Σ` of genus `g`, the twisted character variety of `Σ # T²` consists of the tuples
`(A₁, B₁, …, A_{g+1}, B_{g+1})` in `SL₂(ℂ)` with product of commutators `-1`, up to conjugation.
Near the tuples with `∏_{i ≤ g} [Aᵢ, Bᵢ] = 1` each class has a representative in which the last
pair is an explicit function of that product, so that an open subset of `SL₂(ℂ)^{2g}` is a chart
of it.  The complex symplectic form is the cup product of cocycles followed by the trace form,
evaluated on the relator.

## Main definitions

* `FarTopology.SkeinFloer.twistedRepresentations n`: tuples with product of commutators `-1`.
* `FarTopology.SkeinFloer.twistedNeighbourhood g`: the open subset of `SL₂(ℂ)^{2g}`.
* `FarTopology.SkeinFloer.twistedCharacterForm n`: the symplectic form on twisted representations.
* `FarTopology.SkeinFloer.twistedSurfaceForm σ`: its pull back by a family of representatives.
-/

open Matrix

noncomputable section

namespace FarTopology.SkeinFloer

/-- Tuples of matrices indexed by the standard generators of the surface of genus `g`, as a
complex normed space. -/
abbrev SurfaceTuple (g : ℕ) : Type := Fin g ⊕ Fin g → Fin 2 → Fin 2 → ℂ

variable {g : ℕ}

/-- The matrix at a generator. -/
def matrixAt (x : SurfaceTuple g) (s : Fin g ⊕ Fin g) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of (x s)

/-- The letters `A, B, A⁻¹, B⁻¹` of the commutator of a pair of matrices of determinant one,
inverses being written as adjugates. -/
def commutatorLetters (A B : Matrix (Fin 2) (Fin 2) ℂ) : List (Matrix (Fin 2) (Fin 2) ℂ) :=
  [A, B, A.adjugate, B.adjugate]

/-- The letters of `∏ [Aᵢ, Bᵢ]`. -/
def surfaceLetters (x : SurfaceTuple g) : List (Matrix (Fin 2) (Fin 2) ℂ) :=
  (List.ofFn fun i => commutatorLetters (matrixAt x (Sum.inl i)) (matrixAt x (Sum.inr i))).flatten

/-- The product of the commutators `[Aᵢ, Bᵢ]` of a tuple. -/
def commutatorProduct (x : SurfaceTuple g) : Matrix (Fin 2) (Fin 2) ℂ :=
  (surfaceLetters x).prod

/-- The matrix `!![i, 0; 0, -i]`. -/
def pairFst : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]

/-- The matrix `!![0, 1; -1, 0]`. -/
def pairSnd : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

/-- The commutator `-C⁻¹` which the last pair must have. -/
def torusTarget (C : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -C.adjugate

/-- The slope `r` for which `B = (r + J) / √(1 + r²)`, `J = !![0, 1; -1, 0]`, has the trace of
`D B`, `D = -C⁻¹`. -/
def sliceSlope (C : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  (torusTarget C 1 0 - torusTarget C 0 1) / (2 - (torusTarget C).trace)

/-- The normalising factor `1 / √(1 + r²)`. -/
def sliceFactor (C : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  (1 + sliceSlope C ^ 2) ^ (-(1 / 2) : ℂ)

/-- The second matrix of the last pair. -/
def sliceSnd (C : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  sliceFactor C • (sliceSlope C • 1 + pairSnd)

/-- A matrix carrying the traceless part of `B` to that of `D B` by conjugation. -/
def sliceIntertwiner (C : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (torusTarget C * sliceSnd C - (sliceFactor C * sliceSlope C) • 1) * -(pairFst * pairSnd) +
    -(pairFst * pairSnd) * (sliceFactor C • pairSnd)

/-- The first matrix of the last pair: the intertwiner scaled to determinant one. -/
def sliceFst (C : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (sliceIntertwiner C).det ^ (-(1 / 2) : ℂ) • sliceIntertwiner C

/-- The open set of products `C` on which the last pair is holomorphic with commutator `-C⁻¹`. -/
def sliceDomain : Set (Matrix (Fin 2) (Fin 2) ℂ) :=
  {C | 2 - (torusTarget C).trace ≠ 0 ∧ 0 < (1 + sliceSlope C ^ 2).re ∧
    0 < (sliceIntertwiner C).det.re}

/-- The representative of the class of a tuple: the tuple with its last pair. -/
def stabilise (x : SurfaceTuple g) : SurfaceTuple (g + 1) :=
  Sum.elim (Fin.snoc (fun i => x (Sum.inl i)) (Matrix.of.symm (sliceFst (commutatorProduct x))))
    (Fin.snoc (fun i => x (Sum.inr i)) (Matrix.of.symm (sliceSnd (commutatorProduct x))))

/-- The product of the first `i` letters of the relator, as an array of numbers. -/
def relatorPrefix (i : ℕ) (y : SurfaceTuple g) : Fin 2 → Fin 2 → ℂ :=
  ((surfaceLetters y).take i).prod

/-- The value at the product of the first `i` letters of the cocycle of a tangent vector: the
right logarithmic derivative of that product. -/
def relatorCocycle (i : ℕ) (y : SurfaceTuple g) :
    SurfaceTuple g →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.mulRight ℂ (Matrix.of (relatorPrefix i y)).adjugate ∘ₗ
    (Matrix.ofLinearEquiv ℂ).toLinearMap ∘ₗ (fderiv ℂ (relatorPrefix i) y).toLinearMap

/-- The bilinear form `(v, w) ↦ tr (uⱼ v * uⱼ₊₁ w)` of two successive prefixes. -/
def prefixPairing (j : ℕ) (y : SurfaceTuple g) : LinearMap.BilinForm ℂ (SurfaceTuple g) :=
  ((LinearMap.mul ℂ (Matrix (Fin 2) (Fin 2) ℂ)).compr₂
    (Matrix.traceLinearMap (Fin 2) ℂ ℂ)).compl₁₂ (relatorCocycle j y) (relatorCocycle (j + 1) y)

/-- The complex symplectic form of the twisted character variety of the surface of genus `n`, on
the tuples `(A₁, B₁, …, A_n, B_n)` in `SL₂(ℂ)^{2n}` with `∏ [Aᵢ, Bᵢ] = -1`: the cup product of the
cocycles `dρ ρ⁻¹` of two tangent vectors, followed by the trace form and evaluated on the
fundamental class of the surface.  This is
`FarTopology.SkeinFloer.twistedCharacterForm_eq_cupProduct` for the cohomology of the fundamental
group, `FarTopology.SkeinFloer.twistedCharacterForm_eq_singularCupProduct` for singular cohomology.
The form is written along the relator: with `uⱼ` the value at the product of the first `j` letters
it is half the sum over `j` of `tr (uⱼ v * uⱼ₊₁ w) - tr (uⱼ w * uⱼ₊₁ v)`.  On the classes up to
conjugation, in trace coordinates, it is a complex symplectic form:
`FurtherTheory.LagrangianFloer.isSymplecticAt_twistedTraces`.

See more: abouzaid-manolescu-sheaf-theoretic-model p.13
See more: abouzaid-manolescu-sheaf-theoretic-model p.14
Convention: the form is given on the tuples, before the quotient by conjugation, along whose orbits it vanishes; the cup product is evaluated on the fundamental class by the antisymmetrised formula along the relator; only values at tangent vectors of the twisted representations matter. -/
def twistedCharacterForm (n : ℕ) (y : SurfaceTuple n) : LinearMap.BilinForm ℂ (SurfaceTuple n) :=
  (1 / 2 : ℂ) • ∑ j ∈ Finset.range (4 * n), (prefixPairing j y - (prefixPairing j y).flip)

/-- The twisted representations of the surface of genus `n` with one puncture: the tuples
`(A₁, B₁, …, A_n, B_n)` in `SL₂(ℂ)^{2n}` whose product of commutators is `-1`. The tangent vectors
at a tuple are the 1-cocycles of the group of the closed surface with values in the traceless
matrices, with its adjoint action: `FarTopology.SkeinFloer.mem_twistedTangent_iff`. The tangent
vectors `X A - A X`, `X B - B X` along the conjugations are the coboundaries:
`FarTopology.SkeinFloer.mem_coboundaries₁_iff`.

See more: abouzaid-manolescu-sheaf-theoretic-model p.14
Convention: a representation is given by the images of the standard generators, matrices of determinant one whose inverses are written as adjugates, before the quotient by conjugation; every genus is allowed. -/
def twistedRepresentations (n : ℕ) : Set (SurfaceTuple n) :=
  {y | (∀ s, (matrixAt y s).det = 1) ∧ commutatorProduct y = -1}

/-- A chart of the twisted character variety of `Σ # T²` around the representations of `π₁(Σ)`:
the tuples `(Aᵢ, Bᵢ)` in `SL₂(ℂ)^{2g}` whose product of commutators `C` is near `1`, standing for
the class of `(A₁, B₁, …, A_g, B_g, A, B)`, where `(A, B)` is a fixed holomorphic function of `C`
with `[A, B] = -C⁻¹` which takes at `C = 1` the pair `!![i, 0; 0, -i]`, `!![0, 1; -1, 0]`.  These
classes are an open part of the twisted character variety, and the two framed Lagrangians are the
tuples in it that come from the handlebodies: `FurtherNotions.exists_chart`.

See more: abouzaid-manolescu-sheaf-theoretic-model p.14
See more: abouzaid-manolescu-sheaf-theoretic-model p.17
Convention: the ambient manifold is replaced by this open set, a chart of it around the image of `R(Σ)`, which contains both Lagrangians; the last pair is fixed by an explicit slice with principal square roots. -/
def twistedNeighbourhood (g : ℕ) : Set (SurfaceTuple g) :=
  {x | (∀ s, (matrixAt x s).det = 1) ∧ commutatorProduct x ∈ sliceDomain}

/-- The complex symplectic form of the twisted character variety, read through a family `σ` of
twisted representations with parameters in `E`: at `x` it is the form at the class of `σ x` on the
images of two parameter vectors.  It is the cup product of the cocycles of the two tangent vectors,
followed by the trace, on the loop around the point: `FurtherNotions.twistedSurfaceForm_eq_of_traceCup`.
For `σ = stabilise` it is the form in the chart `twistedNeighbourhood g`.  The classes form a
complex manifold with a symplectic form of which all these forms are the pull backs
(`FurtherTheory.LagrangianFloer.exists_isTwistedCharacterVariety`), and only one
(`FurtherTheory.LagrangianFloer.exists_diffeomorph_of_isTwistedCharacterVariety`).

See more: abouzaid-manolescu-sheaf-theoretic-model p.14
See more: abouzaid-manolescu-sheaf-theoretic-model p.17
Convention: `X_tw` is read through parametrisations by representatives, `X_tw(Σ#)` through its chart `twistedNeighbourhood g`: the pull back of `twistedCharacterForm`, blind to conjugation. Only values where `σ` is holomorphic and twisted, on tangent vectors, matter; elsewhere it is unspecified. -/
def twistedSurfaceForm {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (σ : E → SurfaceTuple n) (x : E) : LinearMap.BilinForm ℂ E :=
  (twistedCharacterForm n (σ x)).compl₁₂ (fderiv ℂ σ x).toLinearMap (fderiv ℂ σ x).toLinearMap

/-- The form is alternating. -/
theorem twistedSurfaceForm_isAlt {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (σ : E → SurfaceTuple n) (x : E) : (twistedSurfaceForm σ x).IsAlt := by
  intro v
  simp [twistedSurfaceForm, twistedCharacterForm, LinearMap.sum_apply]

end FarTopology.SkeinFloer

end
