/-
Regular pseudo-holomorphic polygons, one by one and in families.
-/
import Canon.FloerAnalysis.Triangle
import Canon.HeegaardFloer.Holomorphic.StripOperator
import Canon.Published2.WhitneyPolygon.Holomorphic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Regular holomorphic polygons

A holomorphic polygon `u` with its sides on submanifolds `T_0, …, T_m` satisfies the equation
`∂u/∂x + J ∂u/∂y = 0` in the disk.  It is regular, or cut out transversally, when the linearisation
`D_u` of this equation is onto, from the vector fields along `u` of class `L^p_1` that are tangent
to the submanifolds on the sides.  Where the almost complex structures and the
vertices depend on a parameter it is regular in the family when `D_u` and the derivative in the
parameter together are onto.  So a rectangle may be regular only when its conformal structure is
allowed to vary.

## Main definitions

* `Published2.HolomorphicPolygon.linearization J u ξ`: the vector field `D_u ξ`.
* `Published2.HolomorphicPolygon.deformations P T u`: the vector fields along `u` on which `D_u` is
  defined.
* `Published2.HolomorphicPolygon.deformationSpace p P T e u`,
  `Published2.HolomorphicPolygon.formSpace p P e u`: the Banach spaces `L^p_1(u)` and
  `L^p(Λ^{0,1} u)`.
* `Published2.HolomorphicPolygon.IsLinearisedOperator J D`: the operator `D` between them is `D_u`.
* `Published2.HolomorphicPolygon.IsRegular J P T x y u`: the polygon `u` is holomorphic and regular.
* `Published2.HolomorphicPolygon.IsRegularInFamily J P T x y l u`: it is so in a family, for the
  parameter `l`.
* `Published2.HolomorphicPolygon.IsTransverse J P T`,
  `Published2.HolomorphicPolygon.IsTransverseFamily J P T S`: all holomorphic polygons are regular.
-/

open scoped Manifold ContDiff Topology ENNReal

open FloerAnalysis HeegaardFloer MeasureTheory Metric

noncomputable section

namespace Published2.HolomorphicPolygon

variable {d m N : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The *linearisation* `D_u` at the map `u` of the equation `∂u/∂x + J ∂u/∂y = 0`, applied to the
vector field `ξ` along `u`:
`D_u ξ = ∂ξ/∂x + J ∂ξ/∂y + (∇_ξ J) ∂u/∂y`,
where at the point `z` the derivatives are taken in the chart of `X` at `u z`.

See more: ozsvath-szabo-holomorphic-disks p.21
Convention: `J = J_z` may depend on the point of the domain; where `u` solves the equation the value does not depend on the chart. -/
def linearization
    (J : ℂ → ∀ p : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) p)
    (u : ℂ → X) (ξ : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (u z)) (z : ℂ) :
    TangentSpace 𝓘(ℝ, Fin d → ℂ) (u z) :=
  let φ := extChartAt 𝓘(ℝ, Fin d → ℂ) (u z)
  let ν : ℂ → Fin d → ℂ := fun w => mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) φ (u w) (ξ w)
  fderiv ℝ ν z 1 + (show Fin d → ℂ from J z (u z) (fderiv ℝ ν z Complex.I)) +
    fderiv ℝ (fun e => familyInChart 𝓘(ℝ, Fin d → ℂ) J (u z) (z, e)) (φ (u z)) (ξ z)
      (fderiv ℝ (φ ∘ u) z Complex.I)

/-- The vector field `ξ` along the map `u` of the disk decays exponentially at the point `v` of the
circle, with its first derivatives, in the coordinates of a strip there: in the chart of `X` at
`u v`, for some `δ > 0`, it is at most a multiple of `|z - v| ^ δ` and its derivative at most one of
`|z - v| ^ (δ - 1)`. -/
def HasVertexDecay (u : ℂ → X) (ξ : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (u z)) (v : ℂ) : Prop :=
  let ν : ℂ → Fin d → ℂ := fun z =>
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) (u v)) (u z) (ξ z)
  ∃ δ > (0 : ℝ), ∃ C : ℝ, ∀ᶠ z in 𝓝[ball 0 1] v,
    ‖ν z‖ ≤ C * ‖z - v‖ ^ δ ∧ ‖fderiv ℝ ν z‖ ≤ C * ‖z - v‖ ^ (δ - 1)

/-- The factor by which lengths grow from the Euclidean metric of the disk to one with strip-like
ends at the vertices `P`: near a vertex `v` it is that of the coordinate `log (z - v)`, up to
bounded factors. -/
def endScale (P : PolygonVertices m) (z : ℂ) : ℝ :=
  ∑ j : Fin (m + 1), ‖z - Complex.exp (P.angle j.castSucc * Complex.I)‖⁻¹

/-- The area of the open disk for a metric with strip-like ends at the vertices `P`. -/
def endMeasure (P : PolygonVertices m) : Measure ℂ :=
  (volume.restrict (ball 0 1)).withDensity fun z => ENNReal.ofReal (endScale P z ^ 2)

/-- The vector field `ξ` along `u`, seen in Euclidean space through the immersion `e` of `X`. -/
def euclideanField (e : X → EuclideanSpace ℝ (Fin N)) (u : ℂ → X)
    (ξ : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (u z)) (z : ℂ) : EuclideanSpace ℝ (Fin N) :=
  mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e (u z) (ξ z)

/-- The element `x` of `L^p × L^p` is the vector field `ξ` along `u` with its first derivatives, for
the metric with strip-like ends, seen in Euclidean space through `e`. -/
def IsSobolevClass {p : ℝ≥0∞} {P : PolygonVertices m} (e : X → EuclideanSpace ℝ (Fin N)) (u : ℂ → X)
    (x : Lp (EuclideanSpace ℝ (Fin N)) p (endMeasure P) ×
      Lp (ℂ →L[ℝ] EuclideanSpace ℝ (Fin N)) p (endMeasure P))
    (ξ : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (u z)) : Prop :=
  x.1 =ᵐ[endMeasure P] euclideanField e u ξ ∧
    x.2 =ᵐ[endMeasure P] fun z => (endScale P z)⁻¹ • fderiv ℝ (euclideanField e u ξ) z

/-- The element `f` of `L^p` is the right-hand side `η` of the equation `∂u/∂x + J ∂u/∂y = 0`, a
`(0,1)`-form along `u` with its value on `∂/∂x`, for the metric with strip-like ends. -/
def IsFormClass {p : ℝ≥0∞} {P : PolygonVertices m} (e : X → EuclideanSpace ℝ (Fin N)) (u : ℂ → X)
    (f : Lp (EuclideanSpace ℝ (Fin N)) p (endMeasure P))
    (η : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (u z)) : Prop :=
  f =ᵐ[endMeasure P] fun z => (endScale P z)⁻¹ • euclideanField e u η z

/-- The space `L^p(Λ^{0,1} u)` of the `(0,1)`-forms of class `L^p` along `u`. -/
def formSpace (p : ℝ≥0∞) (P : PolygonVertices m) (e : X → EuclideanSpace ℝ (Fin N)) (u : ℂ → X) :
    Submodule ℝ (Lp (EuclideanSpace ℝ (Fin N)) p (endMeasure P)) where
  carrier := {f | ∃ η : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (u z), IsFormClass e u f η}
  zero_mem' := ⟨fun _ => 0, by
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin N)) p (endMeasure P)] with z hz
    rw [hz]
    exact (smul_zero _).symm.trans (congrArg _ (map_zero _).symm)⟩
  add_mem' := by
    rintro f g ⟨η, hη⟩ ⟨θ, hθ⟩
    refine ⟨fun z => η z + θ z, ?_⟩
    filter_upwards [Lp.coeFn_add f g, hη, hθ] with z h h₁ h₂
    rw [h, Pi.add_apply, h₁, h₂]
    exact (smul_add _ _ _).symm.trans (congrArg _ (map_add _ _ _).symm)
  smul_mem' := by
    rintro c f ⟨η, hη⟩
    refine ⟨fun z => c • η z, ?_⟩
    filter_upwards [Lp.coeFn_smul c f, hη] with z h h₁
    rw [h, Pi.smul_apply, h₁]
    exact (smul_comm _ _ _).trans (congrArg _ (map_smul _ _ _).symm)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- The vector field `ξ` along the polygon `u` with the vertices `P` is smooth up to the sides, and
on the side of index `j` it is tangent to `T_j`. -/
def IsTangentToSides (P : PolygonVertices m) (T : Fin (m + 1) → Set X) (u : ℂ → X)
    (ξ : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (u z)) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun z => (⟨u z, ξ z⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X))
      (closedBall 0 1 \ Set.range fun j => Complex.exp (P.angle j * Complex.I)) ∧
    ∀ j, ∀ t ∈ Set.Ioo (P.angle j.succ) (P.angle j.castSucc),
      ξ (Complex.exp (t * Complex.I)) ∈ tangentVectors (T j) (u (Complex.exp (t * Complex.I)))

/-- The *infinitesimal deformations* of the polygon `u` with the vertices `P` and the sides on
`T_0, …, T_m`: the vector fields along `u` that are smooth up to the sides, tangent to `T_j` on the
side of index `j`, and decay exponentially with their first derivatives at the vertices, in the
coordinates of a strip.  They are tangent to the space of the maps with these sides and corners, and
the domain of the linearisation `D_u`.

See more: ozsvath-szabo-holomorphic-disks p.21 ; ozsvath-szabo-holomorphic-disks p.73
Original citation: McDuff, Salamon, J-holomorphic Curves and Symplectic Topology.
See more: standard notion (Auroux, A beginner's introduction to Fukaya categories, arXiv:1301.7056, Section
1.2)
Convention: smooth fields with this decay stand for the sections of a Sobolev class; at the vertex `v` the field is read in the chart of `X` at `u v`. -/
def deformations (P : PolygonVertices m) (T : Fin (m + 1) → Set X) (u : ℂ → X) :
    Set (∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (u z)) :=
  {ξ | IsTangentToSides P T u ξ ∧
    ∀ j : Fin (m + 1), HasVertexDecay u ξ (Complex.exp (P.angle j.castSucc * Complex.I))}

/-- The space `L^p_1(u)` of the vector fields of class `L^p_1` along `u` that are tangent to `T_j`
on the side of index `j`: the closure of the smooth infinitesimal deformations in the norm of
`L^p_1`.

See more: ozsvath-szabo-holomorphic-disks p.21 -/
def deformationSpace (p : ℝ≥0∞) [Fact (1 ≤ p)] (P : PolygonVertices m) (T : Fin (m + 1) → Set X)
    (e : X → EuclideanSpace ℝ (Fin N)) (u : ℂ → X) :
    Submodule ℝ (Lp (EuclideanSpace ℝ (Fin N)) p (endMeasure P) ×
      Lp (ℂ →L[ℝ] EuclideanSpace ℝ (Fin N)) p (endMeasure P)) :=
  (Submodule.span ℝ {x | ∃ ξ : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (u z),
    ξ ∈ deformations P T u ∧ IsSobolevClass e u x ξ}).topologicalClosure

/-- The bounded operator `D` is the *linearised operator* `D_u : L^p_1(u) → L^p(Λ^{0,1} u)`: on the
smooth infinitesimal deformations it is given by the formula for `D_u`.

See more: ozsvath-szabo-holomorphic-disks p.21 -/
def IsLinearisedOperator {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (J : ℂ → ∀ p : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) p)
    {P : PolygonVertices m} {T : Fin (m + 1) → Set X} {e : X → EuclideanSpace ℝ (Fin N)} {u : ℂ → X}
    (D : deformationSpace (d := d) p P T e u →L[ℝ] formSpace (d := d) p P e u) : Prop :=
  ∀ x, ∀ ξ ∈ deformations P T u, IsSobolevClass e u x.1 ξ →
    IsFormClass e u (D x).1 (linearization J u ξ)

/-- The map `u` is a *regular* holomorphic polygon, or one that is *cut out transversally*, for the
family `J` of almost complex structures, the vertices `P` and the subsets `T_0, …, T_m`: it is a
holomorphic polygon that connects the points `x_1, …, x_m` and `y`, and for every `p > 2` its
linearised operator `D_u : L^p_1(u) → L^p(Λ^{0,1} u)` is surjective.

For triangles between the tori of a multi-diagram it is enough to solve `D_u ξ = η` for smooth `η`
with compact support (`Published2.Links.HolomorphicPolygon.isRegular_iff_isSmoothlyRegular`).

See more: ozsvath-szabo-holomorphic-disks p.21 ; ozsvath-szabo-holomorphic-disks p.22 ; ozsvath-szabo-holomorphic-disks p.65
Convention: the norms are those of a metric on the disk with strip-like ends at the vertices, without exponential weights, and of an immersion of `X` in a Euclidean space, the choice of which does not matter. -/
def IsRegular
    (J : ℂ → ∀ p : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) p)
    (P : PolygonVertices m) (T : Fin (m + 1) → Set X) (x : Fin m → X) (y : X)
    (u : C(closedBall (0 : ℂ) 1, X)) : Prop :=
  IsHolomorphicPolygon 𝓘(ℝ, Fin d → ℂ) J P T x y u ∧
    ∃ (N : ℕ) (e : X → EuclideanSpace ℝ (Fin N)),
      ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e ∧
      (∀ q, Function.Injective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e q)) ∧
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 2 < p → p ≠ ⊤ →
        ∃ D : deformationSpace (d := d) p P T e (diskExtension u) →L[ℝ]
            formSpace (d := d) p P e (diskExtension u),
          IsLinearisedOperator J D ∧ Function.Surjective D

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- Let the almost complex structures `J_l` and the vertices `P_l` depend on a parameter `l`.  The
map `u` is a *regular* polygon *of the family*, at the parameter `l`, when it is a holomorphic
polygon for `J_l` and `P_l` and the equation linearised in the parameter and in the map is solvable
for every `η`: there are a direction `a` of the parameter and a vector field `ξ` along `u` with
`D_u ξ + (∂J/∂a) ∂u/∂y = η`.
Here `ξ` is smooth up to the sides and tangent to `T_j` on the side of index `j`, and it makes up
for the motion of the vertices, so that the polygon keeps its corners: if in the direction `a` the
vertex of index `j` turns around the circle with the angular velocity `w_j`, then `ξ + w_j ∂u/∂θ`
decays there, where `θ` is the angle.

For a path of structures and fixed vertices these are the regular points of the parametrised moduli
space; for four sides and vertices that move they are the regular rectangles of variable modulus.

See more: ozsvath-szabo-holomorphic-disks p.75 ; ozsvath-szabo-holomorphic-disks p.73
Convention: the parameter ranges over a normed space; `η` is smooth with compact support in the open disk; `J` and the vertices are to have derivatives in the direction `a`. -/
def IsRegularInFamily
    (J : Λ → ℂ → ∀ p : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) p)
    (P : Λ → PolygonVertices m) (T : Fin (m + 1) → Set X) (x : Fin m → X) (y : X) (l : Λ)
    (u : C(closedBall (0 : ℂ) 1, X)) : Prop :=
  IsHolomorphicPolygon 𝓘(ℝ, Fin d → ℂ) (J l) (P l) T x y u ∧
    ∀ η : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (diskExtension u z),
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ).tangent ∞
        (fun z => (⟨diskExtension u z, η z⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) (ball 0 1) →
      (∃ r < 1, ∀ z, r < ‖z‖ → η z = 0) →
      ∃ (a : Λ) (w : Fin (m + 1) → ℝ),
        (∀ j : Fin (m + 1), HasDerivAt (fun τ : ℝ => (P (l + τ • a)).angle j.castSucc) (w j) 0) ∧
        ∃ ξ, IsTangentToSides (P l) T (diskExtension u) ξ ∧
          (∀ j : Fin (m + 1), HasVertexDecay (diskExtension u) (fun z => ξ z +
              w j • mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z (Complex.I * z))
            (Complex.exp ((P l).angle j.castSucc * Complex.I))) ∧
          ∀ z ∈ ball (0 : ℂ) 1,
            HasDerivAt (fun τ : ℝ => (show Fin d → ℂ from J (l + τ • a) z (diskExtension u z)
                (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z Complex.I)))
              (show Fin d → ℂ from η z - linearization (J l) (diskExtension u) ξ z) 0

/-- The moduli spaces of holomorphic polygons with the vertices `P` and the sides on `T_0, …, T_m`
are *cut out transversally* for the family `J`: every such polygon is regular, whatever the points
that it connects.

See more: ozsvath-szabo-holomorphic-disks p.22 ; ozsvath-szabo-holomorphic-disks p.65
Convention: asked in all homotopy classes, whatever their index. -/
def IsTransverse
    (J : ℂ → ∀ p : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) p)
    (P : PolygonVertices m) (T : Fin (m + 1) → Set X) : Prop :=
  ∀ x y u, IsHolomorphicPolygon 𝓘(ℝ, Fin d → ℂ) J P T x y u → IsRegular J P T x y u

/-- The parametrised moduli spaces of the pairs of a parameter `l` in the set `S` and a holomorphic
polygon for `J_l` and `P_l` are *cut out transversally*: every such polygon is regular in the
family.

See more: ozsvath-szabo-holomorphic-disks p.75
Convention: asked in all homotopy classes, whatever their index; for a path of structures `S` is the interval. -/
def IsTransverseFamily
    (J : Λ → ℂ → ∀ p : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) p)
    (P : Λ → PolygonVertices m) (T : Fin (m + 1) → Set X) (S : Set Λ) : Prop :=
  ∀ l ∈ S, ∀ x y u, IsHolomorphicPolygon 𝓘(ℝ, Fin d → ℂ) (J l) (P l) T x y u →
    IsRegularInFamily J P T x y l u

end Published2.HolomorphicPolygon

end
