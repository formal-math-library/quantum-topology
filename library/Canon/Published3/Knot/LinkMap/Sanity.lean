/-
Tests for a link as one map of a disjoint union of circles.
-/
import Mathlib.Topology.Instances.AddCircle.Defs
import Canon.Published3.Knot.LinkMap
import Canon.Knot.Standard

/-!
# Tests for the map of a link

* The map has the stated values, and its image is the link.  It is a topological embedding.
* The smooth embeddings of the disjoint union of `n` circles are exactly the maps of links.
* The map of the standard unknot sends the quarter turn `π / 2` to `(0, 1, 0)`.
-/

noncomputable section

namespace Published3.LinkMapSanity

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- Value: the point `t` of the `i`-th circle goes to `L i t`. -/
theorem linkMap_coe (L : Knot.Link I M n) (i : Fin n) (t : ℝ) : linkMap L (i, t) = L i t :=
  rfl

/-- Value: the image of the map is the image of the link. -/
theorem range_linkMap (L : Knot.Link I M n) : Set.range (linkMap L) = L.carrier := by
  ext x
  simp only [Set.mem_range, Knot.Link.carrier, Set.mem_iUnion, Prod.exists]
  refine exists_congr fun i => ⟨fun ⟨θ, h⟩ => ?_, fun ⟨t, h⟩ => ⟨t, h⟩⟩
  induction θ using QuotientAddGroup.induction_on with | _ t => exact ⟨t, h⟩

/-- Property: the map is an embedding. -/
theorem isClosedEmbedding_linkMap (L : Knot.Link I M n) :
    Topology.IsClosedEmbedding (linkMap L) := by
  have := Fact.mk Real.two_pi_pos
  have := L.t2Space
  refine (linkMap L).continuous.isClosedEmbedding ?_
  rintro ⟨i, θ⟩ ⟨j, φ⟩ h
  induction θ using QuotientAddGroup.induction_on with | _ s => ?_
  induction φ using QuotientAddGroup.induction_on with | _ t => ?_
  obtain ⟨rfl, m, hm⟩ := L.injective (show L i s = L j t from h)
  refine Prod.ext rfl ((QuotientAddGroup.eq_iff_sub_mem).2
    (AddSubgroup.mem_zmultiples_iff.2 ⟨m, ?_⟩))
  rw [zsmul_eq_mul, hm]

/-- Property: the maps of the links with `n` components in a Hausdorff manifold are exactly the
injective maps of the disjoint union of `n` circles that are smooth, with nowhere vanishing
differential, on every circle. -/
theorem existsUnique_link_iff [IsManifold I ∞ M] [T2Space M]
    (f : Fin n × AddCircle (2 * Real.pi) → M) :
    (∃! L : Knot.Link I M n, linkMap L = f) ↔ Function.Injective f ∧ ∀ i,
      ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => f (i, t)) ∧
        ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => f (i, t)) t ≠ 0 := by
  constructor
  · rintro ⟨L, rfl, -⟩
    exact ⟨(isClosedEmbedding_linkMap L).injective, fun i =>
      ⟨L.contMDiff i, L.mfderiv_ne_zero i⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨{ toFun := fun i t => f (i, t)
              contMDiff' := fun i => (h2 i).1
              periodic' := fun i t => congrArg (fun θ => f (i, θ)) (AddCircle.coe_add_period _ t)
              mfderiv_ne_zero' := fun i => (h2 i).2
              injective' := fun i j s t h => ?_ }, ?_, ?_⟩
    · obtain ⟨hi, ht⟩ := Prod.ext_iff.1 (h1 h)
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_iff_sub_mem).1 ht)
      exact ⟨hi, m, by rw [← hm, zsmul_eq_mul]⟩
    · funext ⟨i, θ⟩
      induction θ using QuotientAddGroup.induction_on with | _ t => rfl
    · rintro L rfl
      exact Knot.Link.ext fun i t => rfl

/-- Value: the map of the standard unknot sends the quarter turn to `(0, 1, 0)`. -/
theorem linkMap_unknot :
    linkMap Knot.unknot (0, ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))) = !₂[0, 1, 0] := by
  change Knot.unknotCurve (Real.pi / 2) = _
  simp [Knot.unknotCurve]

end Published3.LinkMapSanity

end
