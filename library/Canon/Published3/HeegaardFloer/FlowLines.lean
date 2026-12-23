/-
Rigid holomorphic disks and broken flow lines.
-/
import Canon.HeegaardFloer.Holomorphic.LinkComplex

/-!
# Rigid disks and broken flow lines

The differential of Heegaard Floer homology counts the unparametrised holomorphic disks of Maslov
index one, sorted by their multiplicity at the basepoint.  The moduli spaces of higher dimension
are compactified by broken flow lines, sequences of disks each of which starts at the intersection
point at which the one before it ends.

## Main definitions

* `Published3.rigidDisks q a b z J x y n`: the disks counted with multiplicity `n` at `z`.
* `Published3.IsFlowLineChain I J Tα Tβ x y l`: the disks `l` are a possibly broken flow line.
-/

open scoped Manifold ContDiff
open HeegaardFloer Metric

namespace Published3

section RigidDisks

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- The *rigid disks* from `x` to `y` with multiplicity `n` at the basepoint `z`, for the curves
`a`, `b` on the surface `S` and the path `J` of almost complex structures on its symmetric product:
the `J`-holomorphic disks up to translation, that is the points of `M_J(φ) / ℝ`, of all classes
`φ ∈ π₂(x, y)` with Maslov index `μ(φ) = 1` and `n_z(φ) = n`.  Their number is the coefficient of
`[y, i - n]` in the differential of `[x, i]`.

See more: ozsvath-szabo-holomorphic-disks p.34 ; ozsvath-szabo-holomorphic-disks p.20
Convention: `q : S^d → X` is any model of the quotient map onto the symmetric product, `SymmetricProductSpace.mk` in the source; index and multiplicity of a class are those of some representative. -/
def rigidDisks (q : (Fin d → S) → X) (a b : Fin d → Set S) (z : S)
    (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (x y : X) (n : ℤ) : Set (Set C(closedBall (0 : ℂ) 1, X)) :=
  {O | ∃ φ : WhitneyClass (torus.model q a) (torus.model q b) x y,
    HasClassMaslovIndex q a b φ 1 ∧ HasClassMultiplicity q a b z φ n ∧
      O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus.model q a) (torus.model q b) x y φ}

end RigidDisks

section FlowLines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X]

/-- The disks in the list are a *possibly broken flow line* from `x` to `y` for the path `J` of
almost complex structures and the subsets `Tα`, `Tβ`: non-constant `J`-holomorphic disks, the first
from `x` to some intersection point, each following one from the point at which the one before it
ends, and the last one ending at `y`.  Two disks `u ∈ M(x, y)`, `v ∈ M(y, w)` are a broken flow
line from `x` to `w`.

See more: ozsvath-szabo-holomorphic-disks p.34 ; ozsvath-szabo-holomorphic-disks p.35
Convention: any number of disks, of any index (broken once, with indices one, on p.34, multiple breaks on p.35); one disk is an unbroken flow line, and no disk one that stays at `x`; the disks are parametrised. -/
inductive IsFlowLineChain (J : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p)
    (Tα Tβ : Set X) : X → X → List C(closedBall (0 : ℂ) 1, X) → Prop
  /-- The flow line that stays at an intersection point. -/
  | nil {x : X} (hx : x ∈ Tα ∩ Tβ) : IsFlowLineChain J Tα Tβ x x []
  /-- A flow line from `x` to `y` followed by a possibly broken one from `y` to `w`. -/
  | cons {x y w : X} {u : C(closedBall (0 : ℂ) 1, X)} {l : List C(closedBall (0 : ℂ) 1, X)}
    (φ : WhitneyClass Tα Tβ x y) (hu : u ∈ moduliSpace I J Tα Tβ x y φ)
    (hne : ∃ p p', u p ≠ u p') (hl : IsFlowLineChain J Tα Tβ y w l) :
    IsFlowLineChain J Tα Tβ x w (u :: l)

end FlowLines

end Published3
