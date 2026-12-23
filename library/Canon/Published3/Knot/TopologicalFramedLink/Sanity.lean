/-
Tests for `Canon.Published3.Knot.TopologicalFramedLink`: topological framed links.
-/
import Canon.Published3.Knot.TopologicalFramedLink
import Canon.Lemmas.Links3.Knot.TopologicalFramedLink

/-!
# Tests for topological framed links

* A topological framed link is an open embedding of a disjoint union of open solid tori.
* The tubular neighbourhoods of smooth links in the sense of `Knot.Tube` are examples, and the open
  solid tori of `FiniteTypeFoundations.IsOpenSolidTori` are the same notion.
* Parallel circles in space are the components of a framed link.
-/

namespace Published3.TopologicalFramedLink.Sanity

open Topology Set Metric
open scoped Manifold

section General

variable {M : Type*} [TopologicalSpace M] {n : ℕ} {ν : Fin n → Circle × ℂ → M}

/-- Comparison. A framed link is an open embedding of the disjoint union of `n` open solid tori. -/
theorem isTopologicalFramedLink_iff :
    IsTopologicalFramedLink ν ↔ IsOpenEmbedding fun p : Fin n × (Circle × ℂ) => ν p.1 p.2 := by
  constructor
  · intro h
    refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact continuous_prod_of_discrete_left.2 fun i => (h.isOpenEmbedding i).continuous
    · rintro ⟨i, p⟩ ⟨j, q⟩ hpq
      obtain rfl : i = j := by
        by_contra hij
        exact (h.disjoint_range i j hij).le_bot ⟨⟨p, rfl⟩, ⟨q, hpq.symm⟩⟩
      exact congrArg (Prod.mk i) ((h.isOpenEmbedding i).injective hpq)
    · intro U hU
      have : (fun p : Fin n × (Circle × ℂ) => ν p.1 p.2) '' U =
          ⋃ i, ν i '' (Prod.mk i ⁻¹' U) := by
        ext x
        simp only [mem_image, mem_iUnion, mem_preimage, Prod.exists]
      rw [this]
      exact isOpen_iUnion fun i => (h.isOpenEmbedding i).isOpenMap _
        (hU.preimage (Continuous.prodMk_right i))
  · intro h
    refine ⟨fun i => h.comp (.of_continuous_injective_isOpenMap (Continuous.prodMk_right i)
      (Prod.mk_right_injective i) fun U hU => ?_), fun i j hij => ?_⟩
    · rw [← singleton_prod]
      exact (isOpen_discrete {i}).prod hU
    · rw [Set.disjoint_left]
      rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
      exact hij (congrArg Prod.fst (h.injective (a₁ := (j, q)) (a₂ := (i, p)) hq)).symm

/-- Property. The components of a framed link are embedded circles. -/
theorem isEmbedding_core (h : IsTopologicalFramedLink ν) (i : Fin n) :
    IsEmbedding fun z : Circle => ν i (z, 0) :=
  (h.isOpenEmbedding i).isEmbedding.comp (isEmbedding_prodMkLeft 0)

/-- Comparison. The open solid tori of `FiniteTypeFoundations.IsOpenSolidTori`, which are given over
the open unit disc, are the same as framed links. -/
theorem isTopologicalFramedLink_iff_isOpenSolidTori :
    IsTopologicalFramedLink ν ↔
      FiniteTypeFoundations.IsOpenSolidTori fun i (q : ℝ × ℂ) => ν i (discTorus q) := by
  have hq := isOpenQuotientMap_discTorus
  constructor
  · refine fun h => ⟨fun i => ⟨continuousOn_iff_continuous_domRestrict.2
      ((h.isOpenEmbedding i).continuous.comp hq.continuous),
      (h.isOpenEmbedding i).isOpenMap.comp hq.isOpenMap⟩, fun i j q hi q' hj => ?_⟩
    rw [← discTorus_eq_iff hi hj]
    constructor
    · intro h1
      obtain rfl : i = j := by
        by_contra hij
        exact (h.disjoint_range i j hij).le_bot ⟨⟨_, rfl⟩, ⟨_, h1.symm⟩⟩
      exact ⟨rfl, (h.isOpenEmbedding i).injective h1⟩
    · rintro ⟨rfl, h1⟩
      exact congrArg (ν i) h1
  · rintro ⟨h1, h2⟩
    have h3 (i j : Fin n) (p p' : Circle × ℂ) (h : ν i p = ν j p') : i = j ∧ p = p' := by
      obtain ⟨⟨q, hi⟩, rfl⟩ := hq.surjective p
      obtain ⟨⟨q', hj⟩, rfl⟩ := hq.surjective p'
      exact ((h2 i j q hi q' hj).1 h).imp_right (discTorus_eq_iff hi hj).2
    refine ⟨fun i => .of_continuous_injective_isOpenMap
      (hq.continuous_comp_iff.1 (continuousOn_iff_continuous_domRestrict.1 (h1 i).1))
      (fun p p' h => (h3 i i p p' h).2) (hq.isOpenMap_iff.2 (h1 i).2), fun i j hij => ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨p', h⟩
    exact hij (h3 j i p' p h).1.symm

end General

/-- Comparison. The tubular neighbourhood of a smooth link in a 3-manifold is a topological framed
link. -/
theorem exists_isTopologicalFramedLink_of_tube {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}
    (T : Knot.Tube L) :
    ∃ ν : Fin n → Circle × ℂ → M, IsTopologicalFramedLink ν ∧
      ∀ i t w, ν i (Circle.exp t, w) = T i (t, w) := by
  let e := (AddCircle.homeomorphCircle'.symm).prodCongr (Homeomorph.refl ℂ)
  refine ⟨fun i => T.circleMap i ∘ e, ⟨fun i =>
    (T.isOpenEmbedding_circleMap i).comp e.isOpenEmbedding, fun i j hij => ?_⟩, fun i t w => ?_⟩
  · rw [e.surjective.range_comp, e.surjective.range_comp, T.range_circleMap, T.range_circleMap,
      Set.disjoint_left]
    rintro _ ⟨⟨s, w⟩, rfl⟩ ⟨⟨t, w'⟩, h⟩
    exact hij (T.injective h).1.symm
  · rw [← AddCircle.homeomorphCircle'_apply_mk]
    exact congrArg (fun x => T.circleMap i (x, w)) (Homeomorph.symm_apply_apply _ _)

/-- Example. The solid tori around parallel circles in space are a framed link. -/
theorem isTopologicalFramedLink_stackedTorus (n : ℕ) :
    IsTopologicalFramedLink fun i : Fin n => stackedTorus i :=
  ⟨fun i => isOpenEmbedding_stackedTorus i,
    fun _ _ hij => disjoint_range_stackedTorus (Fin.val_ne_of_ne hij)⟩

/-- Non-example. Two parallel circles with solid tori that overlap are not a framed link. -/
theorem not_isTopologicalFramedLink_parallel :
    ¬ IsTopologicalFramedLink fun (i : Fin 2) (p : Circle × ℂ) =>
      stackedTorus 0 (p.1, p.2 + (i : ℕ)) :=
  fun h => (h.disjoint_range 0 1 (by decide)).le_bot
    ⟨⟨(1, 1), by simp⟩, ⟨(1, 0), rfl⟩⟩

/-- Non-example. A solid torus that is wrapped twice around another one is not a framed link. -/
theorem not_isTopologicalFramedLink_sq :
    ¬ IsTopologicalFramedLink fun (_ : Fin 1) (p : Circle × ℂ) => stackedTorus 0 (p.1 ^ 2, p.2) :=
  fun h => by
    have h1 := (h.isOpenEmbedding 0).injective (a₁ := (-1, 0)) (a₂ := (1, 0)) (by simp)
    have h2 := congrArg (fun p : Circle × ℂ => (p.1 : ℂ)) h1
    norm_num at h2

/-- Non-example. A circle in a space of dimension four has no open solid torus around it. -/
theorem not_isTopologicalFramedLink_prodMk :
    ¬ IsTopologicalFramedLink fun (_ : Fin 1) (p : Circle × ℂ) => (stackedTorus 0 p, (0 : ℝ)) :=
  fun h => by
    have h1 := (h.isOpenEmbedding 0).isOpen_range.preimage
      (Continuous.prodMk_right (Y := ℝ) (stackedTorus 0 (1, 0)))
    refine not_isOpen_singleton (0 : ℝ) ?_
    convert h1 using 1
    ext x
    constructor
    · rintro rfl
      exact ⟨(1, 0), rfl⟩
    · rintro ⟨p, hp⟩
      exact (congrArg Prod.snd hp).symm

end Published3.TopologicalFramedLink.Sanity
