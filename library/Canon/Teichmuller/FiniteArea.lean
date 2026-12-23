/-
The Teichmüller space of complete hyperbolic metrics of finite area.
-/
import Canon.Teichmuller.Uniformization
import Canon.Topology.Isotopy
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Homotopy.Basic

/-!
# Hyperbolic metrics of finite area up to isotopy

A complete hyperbolic metric on a surface `S` is carried by a projection `p : ℍ → S` that presents
`S` as the quotient of the hyperbolic plane by a Fuchsian group, `p` being a local isometry; two
projections carry the same metric exactly when they differ by an isometry of `ℍ`.  The metric has
finite area when a set of finite hyperbolic area is mapped onto `S`.  The classes of these
metrics up to isotopy form the Teichmüller space of a surface with punctures, with the topology
of the lengths of closed curves.

## Main definitions

* `Teichmuller.hyperbolicArea`: the area element `dx dy / y²` of the upper half-plane.
* `Teichmuller.IsFiniteAreaUniformization p`: `p` carries a complete hyperbolic metric of finite
  area.
* `Teichmuller.FiniteAreaSpace S`: the Teichmüller space of these metrics.
* `Teichmuller.FiniteAreaSpace.lengthFunction c`: the length function of a closed curve.
* `Teichmuller.FiniteAreaSpace.map h`: the action of a homeomorphism of `S`.
-/

open UpperHalfPlane Topology MeasureTheory
open scoped MatrixGroups ContinuousMap NNReal

noncomputable section

namespace Teichmuller

/-- The hyperbolic area on the upper half-plane: the Lebesgue measure `dx dy` of `ℂ` weighted by
`1 / y²`, `y` the imaginary part.  It is Mathlib's invariant measure `volume` on `ℍ`, written out. -/
abbrev hyperbolicArea : Measure ℍ :=
  ((volume : Measure ℂ).comap UpperHalfPlane.coe).withDensity fun z =>
    ↑((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2)

variable {S : Type*} [TopologicalSpace S]

/-- The map `p : ℍ → S` is the universal covering, by a local isometry, of a complete hyperbolic
metric of finite area on `S`.  By `Teichmuller.isFiniteAreaUniformization_iff_exists_metric` a local
diffeomorphism `p` is such a map exactly when the surface `S` has a complete Riemannian metric of
constant curvature `-1` and finite area that `p` pulls back to `(dx² + dy²) / y²`; by
`Teichmuller.exists_isFiniteAreaUniformization_forall_iff` every such metric has such a `p`, unique
up to an isometry of `ℍ`.  The definition is in terms of the covering alone: `p` presents `S` as the
quotient of the hyperbolic plane by a discrete group acting freely, and a set of finite hyperbolic
area covers `S`.

See more: penner-cell-decomposition-compactification p.3
Convention: a complete hyperbolic metric is given through its universal covering `ℍ → S`, unique up to an isometry of `ℍ`; its area is finite when some subset of `ℍ` of finite hyperbolic area maps onto `S`. -/
def IsFiniteAreaUniformization (p : ℍ → S) : Prop :=
  (∃ Δ : Subgroup SL(2, ℝ), IsUniformization Δ p) ∧
    ∃ D : Set ℍ, p '' D = Set.univ ∧ hyperbolicArea D < ⊤

/-- Composing with a homeomorphism of the surface keeps a uniformisation of finite area. -/
theorem IsFiniteAreaUniformization.homeomorph_comp {p : ℍ → S} (hp : IsFiniteAreaUniformization p)
    (h : S ≃ₜ S) : IsFiniteAreaUniformization (h ∘ p) := by
  obtain ⟨⟨Δ, hd, hq, hl, hf⟩, D, hD, hv⟩ := hp
  refine ⟨⟨Δ, hd, h.isQuotientMap.comp hq, h.isLocalHomeomorph.comp hl, fun z w => ?_⟩, D, ?_, hv⟩
  · simp only [Function.comp_apply, h.injective.eq_iff]
    exact hf z w
  · rw [Set.image_comp, hD, Set.image_univ, h.surjective.range_eq]

/-- Two projections carry isotopic metrics: a homeomorphism of the surface isotopic to the
identity is an isometry from one metric to the other, that is, it lifts to an isometry of the
hyperbolic plane. -/
def IsotopicMetrics (p q : {p : ℍ → S // IsFiniteAreaUniformization p}) : Prop :=
  ∃ (h : S ≃ₜ S) (g : ℍ ≃ᵢ ℍ), h.IsotopicB (Homeomorph.refl S) ∧ h ∘ p.1 = q.1 ∘ g

namespace FiniteAreaSpace

/-- The lengths, for the metric of `p`, of closed paths in the free homotopy class of the closed
curve `c` that are straightened between their lifted end points: a closed curve homotopic to `c`
has a lift `l` to the hyperbolic plane, and the number is the distance from `l 0` to `l 1`. -/
def straightenedLengths (p : ℍ → S) (c : C(Circle, S)) : Set ℝ :=
  {r | ∃ (c' : C(Circle, S)) (l : C(ℝ, ℍ)), c'.Homotopic c ∧
    (∀ s : ℝ, p (l s) = c' (Circle.exp (2 * Real.pi * s))) ∧ r = dist (l 0) (l 1)}

variable (S) in
/-- The classes of metrics as a topological space: the topology is the coarsest in which, for
every closed curve `c`, the infimum of the lengths of the curves freely homotopic to `c` varies
continuously, so two points are near when all these lengths are near. -/
def space : TopCat :=
  @TopCat.of (Quot (IsotopicMetrics (S := S)))
    (.induced (fun x (c : C(Circle, S)) =>
      sInf {r | ∃ p hp, Quot.mk _ ⟨p, hp⟩ = x ∧ r ∈ straightenedLengths p c}) inferInstance)

end FiniteAreaSpace

variable (S) in
/-- **The Teichmüller space** of the surface `S`: the space of the complete hyperbolic metrics of
finite area on `S`, two of them identified when a homeomorphism of `S` isotopic to the identity
carries one to the other, with the topology of the lengths of closed curves.

See more: penner-cell-decomposition-compactification p.3
Convention: a metric is the class of its covering projections `ℍ → S` up to isometries of `ℍ`; isotopies are topological; equivalently the classes of marked surfaces, the marking being the identity of `S`; the topology is that of the lengths of closed curves; it is empty unless `S` carries such a metric. -/
def FiniteAreaSpace : Type _ :=
  FiniteAreaSpace.space S

namespace FiniteAreaSpace

/-- The point of the Teichmüller space of a projection carrying a metric of finite area. -/
def mk (p : ℍ → S) (hp : IsFiniteAreaUniformization p) : FiniteAreaSpace S :=
  Quot.mk _ ⟨p, hp⟩

/-- The length function of a closed curve `c` on the Teichmüller space: the infimum of the
hyperbolic lengths of the closed curves freely homotopic to `c`.  It is the length of the closed
geodesic in the class, and `0` for a curve that shrinks to a point or to a puncture.  For a curve
that lifts to a path from a point to its image under the matrix `M` it is `2 arcosh (|tr M| / 2)`,
or `0` if `|tr M| < 2`: `Teichmuller.FiniteAreaSpace.lengthFunction_mk`.

See more: standard textbooks
Convention: the infimum over all representatives of the point of the Teichmüller space, which all give the same lengths; each curve is straightened between the ends of a lift, which does not change the infimum. -/
def lengthFunction (c : C(Circle, S)) (x : FiniteAreaSpace S) : ℝ :=
  sInf {r | ∃ p hp, mk p hp = x ∧ r ∈ straightenedLengths p c}

/-- The topology of the Teichmüller space, that of `FiniteAreaSpace.space`: points are near when
the lengths of every closed curve are near. -/
instance instTopologicalSpace : TopologicalSpace (FiniteAreaSpace S) :=
  .induced (fun x (c : C(Circle, S)) => lengthFunction c x) inferInstance

/-- The action of a homeomorphism `h` of the surface on its Teichmüller space: the metric is
pushed forward by `h`, so that `h` is an isometry onto the new metric; in terms of markings the
marking is composed with the inverse of `h`.

See more: standard textbooks
Convention: defined for every homeomorphism, orientation preserving or not; isotopic homeomorphisms act in the same way. -/
def map (h : S ≃ₜ S) : FiniteAreaSpace S → FiniteAreaSpace S :=
  Quot.map (fun p => ⟨h ∘ p.1, p.2.homeomorph_comp h⟩) fun p q ⟨k, g, hk, hg⟩ => by
    refine ⟨(h.symm.trans k).trans h, g, ?_, funext fun z => ?_⟩
    · obtain ⟨F⟩ := hk
      refine ⟨⟨⟨⟨fun tx => h (F (tx.1, h.symm tx.2)), by fun_prop⟩, fun x => ?_, fun x => ?_⟩,
        fun t => ?_⟩⟩
      · exact congrArg h (F.apply_zero (h.symm x))
      · exact (congrArg h (F.apply_one (h.symm x))).trans (h.apply_symm_apply x)
      · exact h.isHomeomorph.comp ((F.prop' t).comp h.symm.isHomeomorph)
    · simpa using congrArg h (congrFun hg z)

end FiniteAreaSpace

end Teichmuller
