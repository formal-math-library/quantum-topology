import Canon.Lemmas.Manifold.Intersection
import Canon.Published2.ImmersedSurface
import Canon.Published2.SingleDoublePoint
import Canon.TopologicalFour.Immersion.SelfIntersection
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Tests of immersions with a single double point

* Examples: an immersion of `ℝⁿ` in `ℝ²ⁿ` for each `n ≥ 1`, given by polynomials; curves with a
  tangential double point or with a cusp are not examples.
* Properties: the immersions with a single double point are those with only transverse double points
  that have exactly one of them; for a surface in a 4-manifold the self-intersection number is `1` or
  `-1`.
-/

namespace Published2.SingleDoublePoint.Sanity

open scoped ContDiff Manifold

section General

variable {E H A F G N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace A] [ChartedSpace H A] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [TopologicalSpace N]
  [ChartedSpace G N] {f : A → N} {p q : N}

/-- Property.  The double point is unique. -/
theorem eq_of_hasSingleDoublePoint (hp : HasSingleDoublePoint I J f p)
    (hq : HasSingleDoublePoint I J f q) : p = q := by
  obtain ⟨a, b, hab, h, -⟩ := hq.exists_pair
  have ha : f a = q := h.symm.subset (Set.mem_insert a {b})
  have hb : f b = q := h.symm.subset (Set.mem_insert_of_mem a rfl)
  by_contra hpq
  exact hab (hp.injOn_compl (fun h => hpq (h.symm.trans ha)) (fun h => hpq (h.symm.trans hb))
    (ha.trans hb.symm))

/-- Property.  A map has a single double point exactly when it is a smooth immersion with only
transverse double points that has one double point and no other. -/
theorem hasSingleDoublePoint_iff : HasSingleDoublePoint I J f q ↔
    ContMDiff I J ∞ f ∧ (∀ a, Function.Injective (mfderiv I J f a)) ∧
      ImmersedSurface.HasTransverseDoublePointsOn I J f Set.univ ∧
      ∀ p, (∃ a b, a ≠ b ∧ f a = p ∧ f b = p) ↔ p = q := by
  constructor
  · rintro ⟨h1, h2, ⟨a, b, hab, hq, hs⟩, h3⟩
    have ha : f a = q := hq.symm.subset (Set.mem_insert a {b})
    have hb : f b = q := hq.symm.subset (Set.mem_insert_of_mem a rfl)
    have key {x y : A} (hxy : x ≠ y) (h : f x = f y) : f x = q := by
      by_contra hx
      exact hxy (h3 hx (fun hy => hx (h.trans hy)) h)
    refine ⟨h1, h2, ⟨fun p => ?_, fun x _ y _ hxy h => ?_⟩, fun p => ⟨?_, ?_⟩⟩
    · rw [Set.univ_inter]
      obtain rfl | hp := eq_or_ne p q
      · rw [hq, Set.encard_pair hab]
      · refine (Set.encard_le_one_iff.2 fun x y hx hy => ?_).trans one_le_two
        by_contra hxy
        exact hp (hx.symm.trans (key hxy (hx.trans hy.symm)))
    · have hx : x ∈ ({a, b} : Set A) := hq.subset (key hxy h)
      have hy : y ∈ ({a, b} : Set A) := hq.subset (h.symm.trans (key hxy h))
      obtain rfl | rfl := hx <;> obtain rfl | rfl := hy
      · exact (hxy rfl).elim
      · exact hs
      · intro v
        obtain ⟨⟨u, w⟩, huw⟩ := hs v
        exact ⟨(w, u), (add_comm _ _).trans huw⟩
      · exact (hxy rfl).elim
    · rintro ⟨x, y, hxy, rfl, h⟩
      exact key hxy h.symm
    · rintro rfl
      exact ⟨a, b, hab, ha, hb⟩
  · rintro ⟨h1, h2, ⟨h3, h4⟩, h5⟩
    obtain ⟨a, b, hab, ha, hb⟩ := (h5 q).2 rfl
    refine ⟨h1, h2, ⟨a, b, hab, ?_, h4 a trivial b trivial hab (ha.trans hb.symm)⟩, ?_⟩
    · refine ((Set.toFinite {a, b}).eq_of_subset_of_encard_le ?_ ?_).symm
      · rintro x (rfl | rfl)
        exacts [ha, hb]
      · rw [Set.encard_pair hab, ← Set.univ_inter (f ⁻¹' {q})]
        exact h3 q
    · intro x hx y _ h
      by_contra hxy
      exact hx ((h5 (f x)).1 ⟨x, y, hxy, rfl, h.symm⟩)

end General

/-- Property.  The self-intersection number of a surface with a single double point is `1` or
`-1`. -/
theorem abs_selfIntersectionNumber {H A M : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H} [TopologicalSpace A] [ChartedSpace H A]
    [IsManifold I 1 A] [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) 1 M] {f : A → M} {q : M} (h : HasSingleDoublePoint I (𝓡∂ 4) f q)
    (oA : Manifold.Orientation I A) (oM : Manifold.Orientation (𝓡∂ 4) M) :
    |TopologicalFour.selfIntersectionNumber oA oM f| = 1 := by
  classical
  obtain ⟨a, b, hab, hq, hs⟩ := h.exists_pair
  have ha : f a = q := hq.symm.subset (Set.mem_insert a {b})
  have hb : f b = q := hq.symm.subset (Set.mem_insert_of_mem a rfl)
  have h1 : Manifold.intersectionSign oA oA oM f f a b ≠ 0 :=
    Manifold.intersectionSign_ne_zero_iff.2 ⟨ha.trans hb.symm,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).2 hs, hs⟩
  have h2 : Manifold.intersectionSign oA oA oM f f b a =
      Manifold.intersectionSign oA oA oM f f a b := by
    rw [Manifold.intersectionSign_swap]
    norm_num
  have h3 : TopologicalFour.selfIntersectionNumber oA oM f =
      Manifold.intersectionSign oA oA oM f f a b := by
    rw [TopologicalFour.selfIntersectionNumber, finsum_eq_sum_of_support_subset _
      (s := {⟨(a, b), hab⟩, ⟨(b, a), hab.symm⟩}), Finset.sum_pair, h2, ← two_mul,
      Int.mul_ediv_cancel_left _ two_ne_zero]
    · exact fun h => hab (congrArg (fun p => p.1.1) h)
    · rintro ⟨⟨x, y⟩, hxy⟩ hp
      have hf : f x = f y := (Manifold.intersectionSign_ne_zero_iff.1 hp).1
      have hx : f x = q := by
        by_contra hx
        exact hxy (h.injOn_compl hx (fun hy => hx (hf.trans hy)) hf)
      have hx' : x ∈ ({a, b} : Set A) := hq.subset hx
      have hy' : y ∈ ({a, b} : Set A) := hq.subset (hf.symm.trans hx)
      obtain rfl | rfl := hx' <;> obtain rfl | rfl := hy'
      · exact (hxy rfl).elim
      · simp
      · simp
      · exact (hxy rfl).elim
  rw [h3]
  obtain h4 | h4 | h4 := Manifold.intersectionSign_mem oA oA oM f f a b
  · simp [h4]
  · simp [h4]
  · exact (h1 h4).elim

section Examples

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Example.  For `F = ℝⁿ⁻¹` this is an immersion of `ℝⁿ` in `ℝ²ⁿ`, and for `F = 0` it is a plane
cubic with a node. -/
theorem hasSingleDoublePoint_nodal :
    HasSingleDoublePoint 𝓘(ℝ, ℝ × F) 𝓘(ℝ, (ℝ × ℝ) × (F × F))
      (fun p : ℝ × F => ((p.1 ^ 3 - p.1, p.1 ^ 2 - 1), (p.2, p.1 • p.2))) 0 := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × F => ((p.1 ^ 3 - p.1, p.1 ^ 2 - 1), (p.2, p.1 • p.2)) := by
    fun_prop
  have h2 (a w : ℝ × F) : fderiv ℝ (fun p : ℝ × F =>
      ((p.1 ^ 3 - p.1, p.1 ^ 2 - 1), (p.2, p.1 • p.2))) a w =
      ((3 * a.1 ^ 2 * w.1 - w.1, 2 * a.1 * w.1), (w.2, a.1 • w.2 + w.1 • a.2)) := by
    have d1 : HasFDerivAt (Prod.fst : ℝ × F → ℝ) (.fst ℝ ℝ F) a := hasFDerivAt_fst
    have d2 : HasFDerivAt (Prod.snd : ℝ × F → F) (.snd ℝ ℝ F) a := hasFDerivAt_snd
    have h := (((HasFDerivAt.pow d1 3).fun_sub d1).prodMk
      ((HasFDerivAt.pow d1 2).sub_const 1)).prodMk (d2.prodMk (d1.fun_smul d2))
    rw [h.fderiv]
    simp
  refine ⟨h1.contMDiff, fun a => ?_, ⟨(1, 0), (-1, 0), ?_, ?_, ?_⟩, ?_⟩
  · rw [mfderiv_eq_fderiv]
    refine (injective_iff_map_eq_zero (fderiv ℝ (fun p : ℝ × F =>
      ((p.1 ^ 3 - p.1, p.1 ^ 2 - 1), (p.2, p.1 • p.2))) a)).2 fun w hw => ?_
    rw [h2] at hw
    simp only [Prod.mk_eq_zero] at hw
    obtain ⟨⟨h3, h4⟩, h5, -⟩ := hw
    have h6 : w.1 = 0 := by linear_combination 3 / 2 * a.1 * h4 - h3
    exact Prod.ext h6 h5
  · exact fun h => by norm_num [Prod.ext_iff] at h
  · ext ⟨t, v⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff, Prod.mk_eq_zero,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨-, h⟩, rfl, -⟩
      exact (sq_eq_one_iff.1 (sub_eq_zero.1 h)).imp (⟨·, rfl⟩) (⟨·, rfl⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
  · rintro ⟨⟨x, y⟩, u, v⟩
    refine ⟨(((x + y) / 4, (2 : ℝ)⁻¹ • (u + v)), ((x - y) / 4, (2 : ℝ)⁻¹ • (u - v))), ?_⟩
    simp only [Manifold.sumDeriv, mfderiv_eq_fderiv]
    refine (congrArg₂ (· + ·) (h2 (1, 0) ((x + y) / 4, (2 : ℝ)⁻¹ • (u + v)))
      (h2 (-1, 0) ((x - y) / 4, (2 : ℝ)⁻¹ • (u - v)))).trans ?_
    simp only [Prod.mk_add_mk, Prod.mk.injEq]
    refine ⟨⟨by ring, by ring⟩, ?_, ?_⟩
    · module
    · module
  · rintro ⟨t, v⟩ hp ⟨s, w⟩ - h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨h3, h4⟩, rfl, h5⟩ := h
    by_cases hts : t = s
    · rw [hts]
    have hs : s = -t := (sq_eq_sq_iff_eq_or_eq_neg.1 (by linarith)).resolve_left (Ne.symm hts)
    subst hs
    have ht : t ≠ 0 := fun h => hts (by simp [h])
    have h6 : t ^ 2 - 1 = 0 := by
      have : t * (t ^ 2 - 1) = 0 := by linear_combination h3 / 2
      exact (mul_eq_zero.1 this).resolve_left ht
    have h7 : v = 0 := by
      have : (2 * t) • v = t • v - -t • v := by module
      rw [h5, sub_self] at this
      exact (smul_eq_zero.1 this).resolve_left (by simpa using ht)
    refine (hp ?_).elim
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk_eq_zero, h6, h7, smul_zero,
      and_self, and_true]
    linear_combination t * h6

/-- Not an example.  The two branches of this curve have the same tangent at the double point. -/
theorem not_hasSingleDoublePoint_tacnode :
    ¬ HasSingleDoublePoint 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => (t ^ 3 - t, (t ^ 2 - 1) ^ 2)) 0 := by
  rintro ⟨-, -, ⟨a, b, -, h, hs⟩, -⟩
  have h1 {t : ℝ} (ht : t ^ 2 - 1 = 0) (w : ℝ) :
      (fderiv ℝ (fun t : ℝ => (t ^ 3 - t, (t ^ 2 - 1) ^ 2)) t w).2 = 0 := by
    have h := ((hasDerivAt_pow 3 t).fun_sub (hasDerivAt_id' t)).prodMk
      (HasDerivAt.fun_pow ((hasDerivAt_pow 2 t).sub_const 1) 2)
    rw [HasFDerivAt.fderiv h]
    simp [ht]
  have h2 {t : ℝ} (ht : t ∈ ({a, b} : Set ℝ)) : t ^ 2 - 1 = 0 := by
    rw [← h] at ht
    exact pow_eq_zero_iff two_ne_zero |>.1 (congrArg Prod.snd ht)
  obtain ⟨⟨u, v⟩, huv⟩ := hs (0, 1)
  have h3 := congrArg Prod.snd huv
  simp only [Manifold.sumDeriv, mfderiv_eq_fderiv] at h3
  refine one_ne_zero (h3.symm.trans ((congrArg₂ (· + ·) (h1 (h2 (Set.mem_insert a {b})) u)
    (h1 (h2 (Set.mem_insert_of_mem a rfl)) v)).trans (add_zero 0)))

/-- Not an example.  This curve has a cusp at the parameter `0`. -/
theorem not_hasSingleDoublePoint_cusp :
    ¬ HasSingleDoublePoint 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => (t ^ 9 - t ^ 3, t ^ 6 - 1)) 0 := by
  rintro ⟨-, h, -, -⟩
  have h1 := ((hasDerivAt_pow 9 (0 : ℝ)).fun_sub (hasDerivAt_pow 3 (0 : ℝ))).prodMk
    ((hasDerivAt_pow 6 (0 : ℝ)).sub_const 1)
  have h2 : fderiv ℝ (fun t : ℝ => (t ^ 9 - t ^ 3, t ^ 6 - 1)) 0 (1 : ℝ) =
      fderiv ℝ (fun t : ℝ => (t ^ 9 - t ^ 3, t ^ 6 - 1)) 0 (0 : ℝ) := by
    rw [HasFDerivAt.fderiv h1]
    simp
  have h3 := h 0
  rw [mfderiv_eq_fderiv] at h3
  exact one_ne_zero (α := ℝ) (h3 h2)

end Examples

end Published2.SingleDoublePoint.Sanity
