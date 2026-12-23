/-
Tests for the induced length distance.
-/
import Canon.Published3.Geometry.InducedLength
import Canon.Hyperbolic.Completion
import Canon.Lemmas.Hyperbolic.DevelopedLength
import Canon.Lemmas.Topology.Variation.LocalIsometry
import Canon.Lemmas.Topology.Variation.UnitInterval
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Tests for the induced length distance

* It is a pseudometric with values in `[0, ∞]`, and at least the distance in `Y`.
* The identity of a normed space gives the distance of the space back.
* The covering of the circle by the line gives the distance of the line, although points of the line
  far from each other can have the same image.
* Points that no path joins are at the distance `∞`.
* The distance of a hyperbolic structure on a manifold is the one that the developing map induces.
-/

namespace Published3.InducedLengthSanity

open Set unitInterval Topology
open scoped ENNReal

universe u v w

variable {E : Type u} {Y : Type v} [TopologicalSpace E]

section Distance

variable [PseudoEMetricSpace Y] (f : E → Y)

/-- The distance in terms of continuous maps of the unit interval. -/
theorem inducedLengthEDist_eq (p q : E) :
    inducedLengthEDist f p q =
      ⨅ (a : C(I, E)) (_ : a 0 = p) (_ : a 1 = q), eVariationOn (fun t => f (a t)) univ :=
  (iInf_eVariationOn_lift_eq_iInf_path f p q).symm

/-- The distance of a point to itself vanishes. -/
theorem inducedLengthEDist_self (p : E) : inducedLengthEDist f p p = 0 := by
  rw [inducedLengthEDist_eq]
  exact iInf_eVariationOn_lift_self Function.surjective_id f p

/-- The distance is symmetric. -/
theorem inducedLengthEDist_comm (p q : E) :
    inducedLengthEDist f p q = inducedLengthEDist f q p := by
  rw [inducedLengthEDist_eq, inducedLengthEDist_eq]
  exact iInf_eVariationOn_lift_comm id f p q

/-- The triangle inequality. -/
theorem inducedLengthEDist_triangle (hf : Continuous f) (p q r : E) :
    inducedLengthEDist f p r ≤ inducedLengthEDist f p q + inducedLengthEDist f q r := by
  simp only [inducedLengthEDist_eq]
  exact iInf_eVariationOn_path_triangle hf p q r

/-- The distance of two points is at least the distance of their images. -/
theorem edist_le_inducedLengthEDist (p q : E) : edist (f p) (f q) ≤ inducedLengthEDist f p q :=
  le_iInf fun c => by
    have h := eVariationOn.edist_le (f ∘ c) (mem_univ (0 : I)) (mem_univ (1 : I))
    rwa [Function.comp_apply, Function.comp_apply, c.source, c.target] at h

/-- Points that no path joins are at infinite distance. -/
theorem inducedLengthEDist_of_not_joined {p q : E} (h : ¬ Joined p q) :
    inducedLengthEDist f p q = ⊤ :=
  haveI : IsEmpty (Path p q) := ⟨fun c => h ⟨c⟩⟩
  iInf_of_empty _

end Distance

/-! ### Examples -/

/-- The segment between two points of a normed space, as a path. -/
def segmentPath {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V] (p q : V) : Path p q where
  toFun t := AffineMap.lineMap (k := ℝ) p q (t : ℝ)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The length of a segment is at most the distance of its ends. -/
theorem eVariationOn_segmentPath_le {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p q : V) : eVariationOn (segmentPath p q) univ ≤ edist p q := by
  rw [edist_dist]
  refine eVariationOn_univ_le_of_edist_le dist_nonneg fun s t hst => ?_
  rw [edist_dist]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  change dist (AffineMap.lineMap (k := ℝ) p q (t : ℝ)) (AffineMap.lineMap (k := ℝ) p q (s : ℝ)) = _
  rw [dist_lineMap_lineMap, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 hst)),
    mul_comm]

/-- **The identity of a normed space** induces the distance of the space. -/
theorem inducedLengthEDist_id {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V] (p q : V) :
    inducedLengthEDist (id : V → V) p q = edist p q :=
  le_antisymm (iInf_le_of_le (segmentPath p q) (eVariationOn_segmentPath_le p q))
    (edist_le_inducedLengthEDist id p q)

/-- **The covering of the circle** of length `1` by the line induces the distance of the line. -/
theorem inducedLengthEDist_addCircle (p q : ℝ) :
    inducedLengthEDist ((↑) : ℝ → AddCircle (1 : ℝ)) p q = edist p q := by
  refine le_antisymm (iInf_le_of_le (segmentPath p q) (le_trans ?_
    (eVariationOn_segmentPath_le p q))) (le_iInf fun c => ?_)
  · refine eVariationOn_univ_le_of_eventually_edist_le fun t => ⟨univ, Filter.univ_mem, ?_⟩
    intro x _ y _
    rw [Function.comp_apply, Function.comp_apply, edist_dist, edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [dist_eq_norm, ← AddCircle.coe_sub, Real.dist_eq, ← Real.norm_eq_abs]
    exact QuotientAddGroup.norm_mk_le_norm
  · have h := eVariationOn.edist_le c (mem_univ (0 : I)) (mem_univ (1 : I))
    rw [c.source, c.target] at h
    refine h.trans (eVariationOn_univ_le_of_eventually_edist_le fun t =>
      ⟨c ⁻¹' Metric.ball (c t) 4⁻¹,
        c.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (by norm_num)), ?_⟩)
    intro x hx y hy
    have hxy : |c x - c y| ≤ |(1 : ℝ)| / 2 := by
      have h1 := Metric.mem_ball.1 hx
      have h2 := Metric.mem_ball.1 hy
      rw [← Real.dist_eq, abs_one]
      linarith [dist_triangle_right (c x) (c y) (c t)]
    rw [Function.comp_apply, Function.comp_apply, edist_dist, edist_dist,
      dist_eq_norm (c x : AddCircle (1 : ℝ)), ← AddCircle.coe_sub,
      (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 hxy, Real.dist_eq]

/-! ### Hyperbolic manifolds -/

/-- The distance of a hyperbolic structure with the developing map `dev : E → ℍ³` is the least
distance of points over the given ones, for the length distance that `dev` induces on the universal
cover `E`. -/
theorem hyperbolicEDist_eq {X : Type w} [TopologicalSpace X] {Γ : Type*} [Group Γ] [MulAction Γ E]
    {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E} (P : Hyperbolic.DevelopingPair e) (x y : X) :
    P.hyperbolicEDist x y =
      ⨅ (p : E) (_ : e.symm (Quotient.mk _ p) = x) (q : E) (_ : e.symm (Quotient.mk _ q) = y),
        inducedLengthEDist P.dev p q :=
  le_antisymm
    (le_iInf fun _ => le_iInf fun hp => le_iInf fun _ => le_iInf fun hq => le_iInf fun c =>
      iInf_le_of_le (c : C(I, E)) (iInf_le_of_le ((congrArg (e.symm ⟦·⟧) c.source).trans hp)
        (iInf_le_of_le ((congrArg (e.symm ⟦·⟧) c.target).trans hq) le_rfl)))
    (le_iInf fun a => le_iInf fun h0 => le_iInf fun h1 => iInf_le_of_le (a 0) (iInf_le_of_le h0
      (iInf_le_of_le (a 1) (iInf_le_of_le h1 (iInf_le_of_le ⟨a, rfl, rfl⟩ le_rfl)))))

end Published3.InducedLengthSanity
