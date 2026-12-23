import Canon.Jacobi.ConfigurationSeries
import Canon.Published3.ConfigurationSpace.GlobalAngularForm
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# The integrals over the face of total collapse

The compactified space of the configurations in a three-manifold `M` has a face where all the points
come together at a point `z` of `M`.  Its fibre over `z` is the compactified space of the
configurations of points of the tangent space at `z`, modulo translations and dilations.  For a
trivalent graph and a metric connection with curvature `F`, the integral over this fibre of the
product over the edges of the global angular forms is a four-form on the base.  By invariance it is
a multiple of the Pontryagin form, and the factor belongs to the graph alone.

## Main definitions

* `Published3.collapseIntegral D F w`: the four-form of the graph `D`, evaluated on `w`.
* `Published3.IsAnomalyCoefficient D r`: the four-form of `D` is `r` times the Pontryagin form.
* `Published3.IsAnomalySeries A`: the series `A` of the connected graphs with these factors.
-/

noncomputable section

namespace Published3

open Jacobi MeasureTheory

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {m : ℕ}

/-- The form `λ̃` of Axelrod and Singer on the edge with tail `h`, at the configuration `x` of
vectors of a fibre: minus the global angular form for the curvature `F`, pulled back by the vector
from the head of the edge to its tail.  Near the diagonal they write the two ends as
`(exp u, exp (-u))`, and this is the direction of `u`.  A tangent vector is a pair of a vector of
the base and of the velocities of the vertices. -/
def edgeAngularForm (D : Diagram (Fin m) Empty) (F : W [⋀^Fin 2]→L[ℝ] EuclideanSpace ℝ (Fin 3))
    (x : Fin m → EuclideanSpace ℝ (Fin 3)) (h : Fin m × Fin 3) :
    (W × (Fin m → EuclideanSpace ℝ (Fin 3))) [⋀^Fin 2]→L[ℝ] ℝ :=
  (-globalAngularForm F (x h.1 - x (D.slotPair h).1)).compContinuousLinearMap
    ((ContinuousLinearMap.id ℝ W).prodMap
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => EuclideanSpace ℝ (Fin 3)) h.1 -
        ContinuousLinearMap.proj (D.slotPair h).1))

/-- The value of the product over the edges of the pulled-back forms on the tangent vectors `f`,
which are listed by the half-edges, edge by edge and each tail before its head. -/
def edgeProductValue (D : Diagram (Fin m) Empty) (F : W [⋀^Fin 2]→L[ℝ] EuclideanSpace ℝ (Fin 3))
    (x : Fin m → EuclideanSpace ℝ (Fin 3))
    (f : Fin m × Fin 3 → W × (Fin m → EuclideanSpace ℝ (Fin 3))) : ℝ :=
  ((2 : ℝ) ^ D.tailSlots.card)⁻¹ * ∑ σ : Equiv.Perm (Fin m × Fin 3),
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ h ∈ D.tailSlots,
      edgeAngularForm D F x h ![f (σ h), f (σ (D.slotPair h))]

/-- The configuration whose first vertex is at the origin and whose other vertices have the
coordinates `u`. -/
def anchoredConfiguration (u : EuclideanSpace ℝ (Fin m × Fin 3)) :
    Fin (m + 1) → EuclideanSpace ℝ (Fin 3) :=
  Fin.cons 0 fun v => WithLp.toLp 2 fun i => u (v, i)

/-- The frame at the configuration `x`, with the first vertex at the origin and `∑ ‖x v‖² = 1`, that
takes the four vectors `w` of the base together with the basis vectors of the other vertices: the
first three vectors of `w` stand for the translations, in the places of the first vertex, and the
last one for the dilation, so that it is added to each basis vector times the derivative of the
norm. -/
def collapseFrame (w : Fin 4 → W) (x : Fin (m + 1) → EuclideanSpace ℝ (Fin 3))
    (a : Fin (m + 1) × Fin 3) : W × (Fin (m + 1) → EuclideanSpace ℝ (Fin 3)) :=
  if a.1 = 0 then (w a.2.castSucc, 0)
  else (x a.1 a.2 • w 3, Pi.single a.1 (EuclideanSpace.single a.2 1))

/-- The **integral of a trivalent graph over the face of total collapse**, for a metric connection
with curvature `F` on an oriented Euclidean bundle of rank three: the four-form on the base that is
the integral, over the configurations of distinct points of a fibre modulo translations and
dilations, of the product over the edges of the forms `λ̃` of their directions, evaluated on the
four vectors `w`.

See more: axelrod-singer-chern-simons-perturbation p.30
Convention: trivalent graphs only; `0` for an edge from a vertex to itself, left out in the source; classes are represented on the unit sphere, first vertex at `0`; oriented by half-edges, edge by edge, `w` for translations and dilation; `0` if not absolutely convergent. -/
def collapseIntegral (D : Diagram (Fin (m + 1)) Empty)
    (F : W [⋀^Fin 2]→L[ℝ] EuclideanSpace ℝ (Fin 3)) (w : Fin 4 → W) : ℝ :=
  ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m × Fin 3)) 1 in
      {u | Function.Injective (anchoredConfiguration u.1)},
    edgeProductValue D F (anchoredConfiguration u.1) (collapseFrame w (anchoredConfiguration u.1))
      ∂Measure.toSphere volume

/-- The **anomaly coefficient** of a trivalent graph: the number `r` such that for every curvature
`F` the integral over the face of total collapse is `r` times the first Pontryagin form
`⟨F ∧ F⟩ / 4π²`.

See more: kuperberg-thurston-perturbative-3-manifold p.29, axelrod-singer-chern-simons-perturbation p.31
Convention: graph by graph, as in Axelrod and Singer; the Pontryagin form takes the place of their `⟨F ∧ F⟩ / 8π`, as in Kuperberg and Thurston's `I(E) = r p₁(E)`; the base is four-dimensional, the forms are compared on its standard basis; an edge from a vertex to itself, left out in the sources, gives `0`. -/
def IsAnomalyCoefficient (D : Diagram (Fin (m + 1)) Empty) (r : ℝ) : Prop :=
  ∀ F : EuclideanSpace ℝ (Fin 4) [⋀^Fin 2]→L[ℝ] EuclideanSpace ℝ (Fin 3),
    let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
    collapseIntegral D F e = r * ((inner ℝ (F ![e 0, e 1]) (F ![e 2, e 3]) -
      inner ℝ (F ![e 0, e 2]) (F ![e 1, e 3]) + inner ℝ (F ![e 0, e 3]) (F ![e 1, e 2])) /
        (2 * Real.pi ^ 2))

/-- The series `A` of trivalent graphs is the **anomaly series** `Σ_Γ r_Γ / |Aut Γ| [Γ]`, the sum
over the isomorphism classes of the connected trivalent graphs without loops, with their anomaly
coefficients `r_Γ`.  Its term of degree `n` is the universal vector `r_n` in the formula
`I_n(E) = r_n p₁(E)` for the graphs with `2 n` vertices.

See more: kuperberg-thurston-perturbative-3-manifold p.29
Convention: the sum is over the graphs with named vertices and half-edges, divided by the number of namings; only connected graphs count, as the integrals of the others vanish. -/
def IsAnomalySeries (A : Space.Completed ℝ) : Prop :=
  GradedCompletion.component (Space.degreePart ℝ) 0 A = 0 ∧
    ∀ d : ℕ, ∃ r : Diagram (Fin (2 * d + 1 + 1)) Empty → ℝ,
      (∀ D : Diagram (Fin (2 * d + 1 + 1)) Empty, D.Connected → D.HasNoLoop →
        IsAnomalyCoefficient D (r D)) ∧
      GradedCompletion.component (Space.degreePart ℝ) (d + 1) A =
        (Diagram.namingCount (d + 1) : ℝ)⁻¹ •
          ∑ᶠ D ∈ {D : Diagram (Fin (2 * d + 1 + 1)) Empty | D.Connected ∧ D.HasNoLoop},
            r D • Space.of ℝ (2 * d + 1 + 1) D

end Published3

end
