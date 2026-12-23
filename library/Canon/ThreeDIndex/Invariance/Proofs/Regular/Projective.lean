/-
Regular triangulations and the cones over configurations.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Regular.Covering
import Canon.ThreeDIndex.Invariance.Proofs.Regular.Cover
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Cones over configurations

Vectors `v i` lie over the points `pt i` when two linear maps `τ`, `π` that determine a vector give
`τ (v i) > 0` and `π (v i) = τ (v i) • pt i`.  The cones over the simplices of a regular
triangulation then meet properly and cover the cone over the configuration.  Two configurations
under one family of vectors, which is to say configurations that correspond by a projective map,
have the same regular triangulations.
-/

noncomputable section

open Finset
open scoped Classical

namespace SpineCalculus.Regular

variable {ι E E' V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']
  [AddCommGroup V] [Module ℝ V]

/-- The vectors `v` lie over the points `pt` for the height `τ` and the projection `π`. -/
structure IsConeOver (τ : V →ₗ[ℝ] ℝ) (π : V →ₗ[ℝ] E) (P : Set ι) (pt : ι → E) (v : ι → V) :
    Prop where
  injective : Function.Injective (τ.prod π)
  pos : ∀ i ∈ P, 0 < τ (v i)
  proj : ∀ i ∈ P, π (v i) = τ (v i) • pt i
  injOn : Set.InjOn pt P

namespace IsConeOver

variable {τ : V →ₗ[ℝ] ℝ} {π : V →ₗ[ℝ] E} {τ' : V →ₗ[ℝ] ℝ} {π' : V →ₗ[ℝ] E'} {P : Set ι}
  {pt : ι → E} {pt' : ι → E'} {v : ι → V}

/-- A linear form is an affine function times the height on the vectors. -/
theorem exists_affine (hC : IsConeOver τ π P pt v) (φ : V →ₗ[ℝ] ℝ) :
    ∃ f : E →ᵃ[ℝ] ℝ, ∀ i ∈ P, τ (v i) * f (pt i) = φ (v i) := by
  obtain ⟨s, hs⟩ := (τ.prod π).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hC.injective)
  refine ⟨(φ ∘ₗ s ∘ₗ LinearMap.inr ℝ ℝ E).toAffineMap +
    AffineMap.const ℝ E (φ (s (1, 0))), fun i hi => ?_⟩
  have e : τ (v i) • ((0, pt i) + (1, 0) : ℝ × E) = τ.prod π (v i) := by
    simp [hC.proj i hi]
  calc τ (v i) * _ = φ (s (τ (v i) • ((0, pt i) + (1, 0) : ℝ × E))) := by
        simp only [map_smul, map_add, smul_eq_mul]
        rfl
    _ = φ (v i) := by
      rw [e]
      exact congrArg φ (LinearMap.congr_fun hs (v i))

/-- An affine function times the height is linear on the vectors. -/
theorem exists_linear (hC : IsConeOver τ π P pt v) (f : E →ᵃ[ℝ] ℝ) :
    ∃ φ : V →ₗ[ℝ] ℝ, ∀ i ∈ P, φ (v i) = τ (v i) * f (pt i) := by
  refine ⟨f.linear ∘ₗ π + f 0 • τ, fun i hi => ?_⟩
  rw [show f (pt i) = f.linear (pt i) + f 0 from congrFun f.decomp (pt i)]
  simp [hC.proj i hi]
  ring

/-- The points of a set of indices are independent exactly when their vectors are. -/
theorem affineIndependent_iff (hC : IsConeOver τ π P pt v) {G : Finset ι} (hG : (G : Set ι) ⊆ P) :
    AffineIndependent ℝ ((↑) : G.image pt → E) ↔
      ∀ c : ι → ℝ, ∑ i ∈ G, c i • v i = 0 → ∀ i ∈ G, c i = 0 := by
  rw [affineIndependent_iff_dependence]
  constructor
  · intro h c hc i hi
    let w : E → ℝ := fun q => ∑ j ∈ G with pt j = q, c j * τ (v j)
    have hw : IsDependence (G.image pt) w := by
      refine ⟨fun q hq => sum_eq_zero fun j hj => ?_, ?_, ?_⟩
      · exact absurd (mem_image.2 ⟨j, (mem_filter.1 hj).1, (mem_filter.1 hj).2⟩) hq
      · simp only [w]
        rw [sum_fiberwise_of_maps_to (fun j hj => mem_image_of_mem pt hj)]
        simpa using congrArg τ hc
      · have e : ∀ q ∈ G.image pt, w q • q = ∑ j ∈ G with pt j = q, c j • π (v j) := fun q _ => by
          rw [sum_smul]
          refine sum_congr rfl fun j hj => ?_
          rw [hC.proj j (hG (mem_filter.1 hj).1), (mem_filter.1 hj).2, smul_smul]
        rw [sum_congr rfl e, sum_fiberwise_of_maps_to (fun j hj => mem_image_of_mem pt hj)]
        simpa using congrArg π hc
    have e : w (pt i) = c i * τ (v i) := by
      simp only [w]
      refine sum_eq_single i (fun j hj hji => absurd (hC.injOn (hG (mem_filter.1 hj).1) (hG hi)
        (mem_filter.1 hj).2) hji) fun hn => absurd (by simp [hi]) hn
    rw [h w hw] at e
    exact (mul_eq_zero.1 e.symm).resolve_right (hC.pos i (hG hi)).ne'
  · intro h w hw
    funext q
    by_cases hq : q ∈ G.image pt
    swap
    · exact hw.1 q hq
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hq
    have hsum : ∑ j ∈ G, (w (pt j) / τ (v j)) • v j = 0 := by
      refine hC.injective ?_
      rw [map_sum, map_zero]
      have e : ∀ j ∈ G, τ.prod π ((w (pt j) / τ (v j)) • v j) = (w (pt j), w (pt j) • pt j) :=
        fun j hj => by
          simp [hC.proj j (hG hj), smul_smul, (hC.pos j (hG hj)).ne']
      rw [sum_congr rfl e]
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]
        exact (sum_image fun a ha b hb hab => hC.injOn (hG ha) (hG hb) hab).symm.trans hw.2.1
      · rw [Prod.snd_sum]
        exact (sum_image (f := fun q => w q • q)
          fun a ha b hb hab => hC.injOn (hG ha) (hG hb) hab).symm.trans hw.2.2
    have := h _ hsum i hi
    rw [div_eq_zero_iff] at this
    exact this.resolve_right (hC.pos i (hG hi)).ne'

variable (hC : IsConeOver τ π P pt v)
include hC

/-- A nonnegative combination of vectors over a simplex is a combination of the points. -/
theorem sum_weights {G : Finset ι} (hG : (G : Set ι) ⊆ P) {c : ι → ℝ}
    (hc : ∀ i ∈ G, 0 ≤ c i) (hT : 0 < τ (∑ i ∈ G, c i • v i)) :
    (τ (∑ i ∈ G, c i • v i))⁻¹ • π (∑ i ∈ G, c i • v i) ∈
      convexHull ℝ (G.image pt : Set E) := by
  set T := τ (∑ i ∈ G, c i • v i) with hTdef
  have e : T⁻¹ • π (∑ i ∈ G, c i • v i) = ∑ i ∈ G, (T⁻¹ * (c i * τ (v i))) • pt i := by
    rw [map_sum, smul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [map_smul, hC.proj i (hG hi), smul_smul, smul_smul, mul_assoc]
  rw [e]
  refine (convex_convexHull ℝ _).sum_mem (fun i hi => ?_) ?_ fun i hi =>
    subset_convexHull ℝ _ (mem_coe.2 (mem_image_of_mem pt hi))
  · exact mul_nonneg (inv_nonneg.2 hT.le) (mul_nonneg (hc i hi) (hC.pos i (hG hi)).le)
  · rw [← mul_sum, show ∑ i ∈ G, c i * τ (v i) = T by simp [hTdef], inv_mul_cancel₀ hT.ne']

/-- **Cones over simplices meet properly**: equal nonnegative combinations over two facets that
are simplices have equal coefficients. -/
theorem weight_eq {s : Finset ι} (hs : (s : Set ι) ⊆ P) {h : E → ℝ}
    (hh : IsSimplicial (s.image pt) h) {G G' : Finset ι} (hG : G ⊆ s) (hG' : G' ⊆ s)
    (hF : IsFacet (s.image pt) h (G.image pt)) (hF' : IsFacet (s.image pt) h (G'.image pt))
    {c c' : ι → ℝ} (hc : ∀ i ∈ G, 0 ≤ c i) (hc' : ∀ i ∈ G', 0 ≤ c' i)
    (he : ∑ i ∈ G, c i • v i = ∑ i ∈ G', c' i • v i) :
    ∀ i ∈ G, c i = if i ∈ G' then c' i else 0 := by
  have hGP : (G : Set ι) ⊆ P := (coe_subset.2 hG).trans hs
  have hG'P : (G' : Set ι) ⊆ P := (coe_subset.2 hG').trans hs
  have hzero : ∀ {G G' : Finset ι} {c c' : ι → ℝ}, (G : Set ι) ⊆ P → (G' : Set ι) ⊆ P →
      IsFacet (s.image pt) h (G.image pt) → IsFacet (s.image pt) h (G'.image pt) →
      (∀ i ∈ G, 0 ≤ c i) → (∀ i ∈ G', 0 ≤ c' i) →
      ∑ i ∈ G, c i • v i = ∑ i ∈ G', c' i • v i → ∀ i ∈ G, i ∉ G' → c i = 0 := by
    intro G G' c c' hGP hG'P hF hF' hc hc' he i hi hiG'
    by_contra hne
    have hterm : ∀ j ∈ G, 0 ≤ c j * τ (v j) := fun j hj =>
      mul_nonneg (hc j hj) (hC.pos j (hGP hj)).le
    have hT : 0 < τ (∑ j ∈ G, c j • v j) := by
      simp only [map_sum, map_smul, smul_eq_mul]
      exact sum_pos' hterm ⟨i, hi, mul_pos (lt_of_le_of_ne (hc i hi) (Ne.symm hne))
        (hC.pos i (hGP hi))⟩
    set T := τ (∑ j ∈ G, c j • v j) with hTdef
    -- weights on the points
    have key : ∀ {G : Finset ι} {c : ι → ℝ}, (G : Set ι) ⊆ P → (∀ j ∈ G, 0 ≤ c j) →
        τ (∑ j ∈ G, c j • v j) = T →
        ∃ u : E → ℝ, (∀ p ∈ G.image pt, 0 ≤ u p) ∧ ∑ p ∈ G.image pt, u p = 1 ∧
          ∑ p ∈ G.image pt, u p • p = T⁻¹ • π (∑ j ∈ G, c j • v j) ∧
          ∀ j ∈ G, u (pt j) = T⁻¹ * (c j * τ (v j)) := by
      intro G c hGP hc hTG
      have hinj : ∀ a ∈ G, ∀ b ∈ G, pt a = pt b → a = b := fun a ha b hb hab =>
        hC.injOn (hGP ha) (hGP hb) hab
      refine ⟨fun p => ∑ j ∈ G with pt j = p, T⁻¹ * (c j * τ (v j)),
        fun p _ => sum_nonneg fun j hj => mul_nonneg (inv_nonneg.2 hT.le)
          (mul_nonneg (hc j (mem_filter.1 hj).1) (hC.pos j (hGP (mem_filter.1 hj).1)).le),
        ?_, ?_, fun j hj => ?_⟩
      · rw [sum_fiberwise_of_maps_to (fun j hj => mem_image_of_mem pt hj), ← mul_sum,
          show ∑ j ∈ G, c j * τ (v j) = T by simp [← hTG], inv_mul_cancel₀ hT.ne']
      · have e : ∀ p ∈ G.image pt, (∑ j ∈ G with pt j = p, T⁻¹ * (c j * τ (v j))) • p =
            ∑ j ∈ G with pt j = p, T⁻¹ • c j • π (v j) := fun p _ => by
          rw [sum_smul]
          refine sum_congr rfl fun j hj => ?_
          rw [hC.proj j (hGP (mem_filter.1 hj).1), (mem_filter.1 hj).2, smul_smul, smul_smul,
            mul_assoc]
        rw [sum_congr rfl e, sum_fiberwise_of_maps_to (fun j hj => mem_image_of_mem pt hj)]
        simp [map_sum, smul_sum]
      · exact sum_eq_single j (fun k hk hkj => absurd (hinj k (mem_filter.1 hk).1 j hj
          (mem_filter.1 hk).2) hkj) fun hn => absurd (by simp [hj]) hn
    obtain ⟨u, hu, hu1, hux, huv⟩ := key hGP hc rfl
    obtain ⟨u', hu', hu1', hux', -⟩ := key hG'P hc' (by rw [hTdef, he])
    have := hF.weight_eq_zero hF' hu hu1 hux hu' hu1' (hux'.trans (by rw [he]))
      (mem_image_of_mem pt hi) fun hmem => hiG' ?_
    · rw [huv i hi] at this
      exact hne ((mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (inv_ne_zero
        hT.ne'))).resolve_right
        (hC.pos i (hGP hi)).ne')
    · obtain ⟨j, hj, hji⟩ := mem_image.1 hmem
      exact hC.injOn (hG'P hj) (hGP hi) hji ▸ hj
  -- the difference on the facet is a vanishing combination of independent vectors
  have h1 := hzero hGP hG'P hF hF' hc hc' he
  have h2 := hzero hG'P hGP hF' hF hc' hc he.symm
  intro i hi
  have hd : ∑ j ∈ G, (c j - if j ∈ G' then c' j else 0) • v j = 0 := by
    simp only [sub_smul, sum_sub_distrib, ite_smul, zero_smul, sum_ite_mem, he, sub_eq_zero]
    exact (sum_subset inter_subset_right fun j hj hjn => by
      rw [h2 j hj fun hjG => hjn (mem_inter.2 ⟨hjG, hj⟩), zero_smul]).symm
  exact sub_eq_zero.1 ((hC.affineIndependent_iff hGP).1 (hh _ hF) _ hd i hi)

/-- **Cones over simplices cover**: a nonnegative combination of the vectors is one over a
facet. -/
theorem exists_facet_combination {s : Finset ι} (hs : (s : Set ι) ⊆ P) (h : E → ℝ)
    {c : ι → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i) :
    ∃ G ⊆ s, IsFacet (s.image pt) h (G.image pt) ∧
      ∃ c' : ι → ℝ, (∀ i ∈ G, 0 ≤ c' i) ∧ ∑ i ∈ G, c' i • v i = ∑ i ∈ s, c i • v i := by
  have hpre : ∀ F, IsFacet (s.image pt) h F → (s.filter fun i => pt i ∈ F).image pt = F :=
    fun F hF => by
      ext p
      simp only [mem_image, mem_filter]
      exact ⟨by rintro ⟨i, ⟨-, hi⟩, rfl⟩; exact hi, fun hp => by
        obtain ⟨i, hi, rfl⟩ := mem_image.1 (hF.subset hp)
        exact ⟨i, ⟨hi, hp⟩, rfl⟩⟩
  by_cases hT : τ (∑ i ∈ s, c i • v i) = 0
  · obtain ⟨F, hF⟩ := exists_isFacet (s.image pt) h
    refine ⟨_, filter_subset _ _, (hpre F hF).symm ▸ hF, 0, fun i _ => le_rfl, ?_⟩
    simp only [map_sum, map_smul, smul_eq_mul] at hT
    have := (sum_eq_zero_iff_of_nonneg fun i hi =>
      mul_nonneg (hc i hi) (hC.pos i (hs hi)).le).1 hT
    simp only [Pi.zero_apply, zero_smul, sum_const_zero]
    exact (sum_eq_zero fun i hi => by
      rw [(mul_eq_zero.1 (this i hi)).resolve_right (hC.pos i (hs hi)).ne', zero_smul]).symm
  have hT : 0 < τ (∑ i ∈ s, c i • v i) := lt_of_le_of_ne (by
    simp only [map_sum, map_smul, smul_eq_mul]
    exact sum_nonneg fun i hi => mul_nonneg (hc i hi) (hC.pos i (hs hi)).le) (Ne.symm hT)
  set x := ∑ i ∈ s, c i • v i with hxdef
  set T := τ x with hTdef
  obtain ⟨F, hF, hxF⟩ := exists_isFacet_mem_convexHull h (hC.sum_weights hs hc hT)
  set G := s.filter fun i => pt i ∈ F with hGdef
  have hGP : (G : Set ι) ⊆ P := (coe_subset.2 (filter_subset _ _)).trans hs
  rw [← hpre F hF, Finset.mem_convexHull'] at hxF
  obtain ⟨u, hu, hu1, hux⟩ := hxF
  have hinj : ∀ a ∈ G, ∀ b ∈ G, pt a = pt b → a = b := fun a ha b hb hab =>
    hC.injOn (hGP ha) (hGP hb) hab
  rw [sum_image hinj] at hu1 hux
  refine ⟨G, filter_subset _ _, (hpre F hF).symm ▸ hF, fun i => T * u (pt i) / τ (v i),
    fun i hi => div_nonneg (mul_nonneg hT.le (hu _ (mem_image_of_mem pt hi)))
      (hC.pos i (hGP hi)).le, hC.injective ?_⟩
  rw [map_sum]
  have e : ∀ i ∈ G, τ.prod π ((T * u (pt i) / τ (v i)) • v i) =
      (T * u (pt i), T • u (pt i) • pt i) := fun i hi => by
    simp [hC.proj i (hGP hi), smul_smul, (hC.pos i (hGP hi)).ne']
  rw [sum_congr rfl e]
  refine Prod.ext ?_ ?_
  · simp [Prod.fst_sum, ← mul_sum, hu1, hTdef]
  · rw [Prod.snd_sum]
    simp only [← smul_sum]
    rw [hux, smul_smul, mul_inv_cancel₀ hT.ne', one_smul]
    rfl

omit hC

/-- Lower facets correspond under heights that agree on the vectors. -/
theorem isLowerFacet_transfer (hC : IsConeOver τ π P pt v) (hC' : IsConeOver τ' π' P pt' v)
    (hspan' : affineSpan ℝ (pt' '' P) = ⊤) {h : E → ℝ} {h' : E' → ℝ}
    (hh' : ∀ i ∈ P, τ' (v i) * h' (pt' i) = τ (v i) * h (pt i)) {G : Set ι} (hG : G ⊆ P)
    (hfac : Geometry.IsLowerFacet (pt '' P) h (pt '' G)) :
    Geometry.IsLowerFacet (pt' '' P) h' (pt' '' G) := by
  obtain ⟨f, hle, heq, hsp⟩ := hfac
  obtain ⟨φ, hφ⟩ := hC.exists_linear f
  obtain ⟨f', hf''⟩ := hC'.exists_affine φ
  have hf' : ∀ i ∈ P, τ' (v i) * f' (pt' i) = τ (v i) * f (pt i) := fun i hi =>
    (hf'' i hi).trans (hφ i hi)
  have hiff : ∀ i ∈ P, (f' (pt' i) = h' (pt' i) ↔ f (pt i) = h (pt i)) := fun i hi => by
    rw [← mul_right_inj' (hC'.pos i hi).ne', hf' i hi, hh' i hi,
      mul_right_inj' (hC.pos i hi).ne']
  refine ⟨f', ?_, ?_, ?_⟩
  · rintro _ ⟨i, hi, rfl⟩
    refine le_of_mul_le_mul_left ?_ (hC'.pos i hi)
    rw [hf' i hi, hh' i hi]
    exact mul_le_mul_of_nonneg_left (hle _ (Set.mem_image_of_mem pt hi)) (hC.pos i hi).le
  · ext q
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨Set.mem_image_of_mem _ (hG hi),
        (hiff i (hG hi)).2 (heq.subset (Set.mem_image_of_mem pt hi)).2⟩
    · rintro ⟨⟨i, hi, rfl⟩, hq⟩
      obtain ⟨j, hj, hji⟩ : pt i ∈ pt '' G :=
        heq.symm.subset ⟨Set.mem_image_of_mem _ hi, (hiff i hi).1 hq⟩
      exact ⟨j, hj, by rw [hC.injOn (hG hj) hi hji]⟩
  · rw [hspan']
    by_contra hne
    obtain ⟨p, hp⟩ : ∃ p, p ∉ affineSpan ℝ (pt' '' G) := by
      by_contra hall
      push Not at hall
      exact hne (eq_top_iff.2 fun p _ => hall p)
    obtain ⟨g', hg', hgp⟩ := exists_affine_eq_one hp
    obtain ⟨ψ, hψ⟩ := hC'.exists_linear g'
    obtain ⟨g, hg⟩ := hC.exists_affine ψ
    have hzero : ∀ i ∈ P, g (pt i) = 0 := fun i hi => by
      have := eqOn_affineSpan (f := g) (g := AffineMap.const ℝ E (0 : ℝ)) (s := pt '' G) ?_
        (hsp.symm ▸ subset_affineSpan ℝ _ (Set.mem_image_of_mem pt hi))
      · simpa using this
      · rintro _ ⟨j, hj, rfl⟩
        have := (hg j (hG hj)).trans (hψ j (hG hj))
        rw [hg' _ (Set.mem_image_of_mem pt' hj), mul_zero] at this
        simpa using (mul_eq_zero.1 this).resolve_left (hC.pos j (hG hj)).ne'
    have := eqOn_affineSpan (f := g') (g := AffineMap.const ℝ E' (0 : ℝ)) (s := pt' '' P) ?_
      (hspan'.symm ▸ AffineSubspace.mem_top ℝ E' p)
    · simp [hgp] at this
    · rintro _ ⟨i, hi, rfl⟩
      have := (hg i hi).trans (hψ i hi)
      rw [hzero i hi, mul_zero] at this
      simpa using (mul_eq_zero.1 this.symm).resolve_left (hC'.pos i hi).ne'

/-- **Projective invariance**: two configurations under one family of vectors have the same
regular triangulations. -/
theorem isRegularTriangulation_transfer (hC : IsConeOver τ π P pt v)
    (hC' : IsConeOver τ' π' P pt' v) (hspan : affineSpan ℝ (pt '' P) = ⊤)
    (hspan' : affineSpan ℝ (pt' '' P) = ⊤) {𝓕 : Set (Set ι)} (h𝓕 : ∀ G ∈ 𝓕, G ⊆ P)
    (hP : P.Finite) (hR : Geometry.IsRegularTriangulation (pt '' P) ((fun G => pt '' G) '' 𝓕)) :
    Geometry.IsRegularTriangulation (pt' '' P) ((fun G => pt' '' G) '' 𝓕) := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · rw [Set.image_empty, AffineSubspace.span_empty] at hspan'
    exact absurd hspan' (AffineSubspace.bot_ne_top ℝ E' E')
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨-, h, hs, hReq⟩ := hR
  let h' : E' → ℝ := fun q =>
    τ (v (Function.invFunOn pt' P q)) * h (pt (Function.invFunOn pt' P q)) /
      τ' (v (Function.invFunOn pt' P q))
  have hh' : ∀ i ∈ P, τ' (v i) * h' (pt' i) = τ (v i) * h (pt i) := fun i hi => by
    simp only [h', hC'.injOn.leftInvOn_invFunOn hi]
    exact mul_div_cancel₀ _ (hC'.pos i hi).ne'
  have fwd : ∀ F, Geometry.IsLowerFacet (pt' '' P) h' F →
      ∃ G ⊆ P, pt' '' G = F ∧ Geometry.IsLowerFacet (pt '' P) h (pt '' G) := fun F hF => by
    have hFP : F ⊆ pt' '' P := by
      obtain ⟨f, -, rfl, -⟩ := hF
      exact fun q hq => hq.1
    have e : pt' '' (P ∩ pt' ⁻¹' F) = F := by
      rw [Set.image_inter_preimage, Set.inter_eq_right.2 hFP]
    exact ⟨P ∩ pt' ⁻¹' F, Set.inter_subset_left, e, isLowerFacet_transfer hC' hC hspan
      (fun i hi => (hh' i hi).symm) Set.inter_subset_left (e.symm ▸ hF)⟩
  refine ⟨hP.image pt', h', fun F hF => ?_, ?_⟩
  · obtain ⟨G, hG, rfl, hfac⟩ := fwd F hF
    have hind := hs _ hfac
    set s := (hP.subset hG).toFinset with hsdef
    have hsG : (s : Set ι) = G := (hP.subset hG).coe_toFinset
    rw [← hsG, ← coe_image] at hind ⊢
    have hsP : (s : Set ι) ⊆ P := hsG ▸ hG
    exact (hC'.affineIndependent_iff hsP).2 ((hC.affineIndependent_iff hsP).1 hind)
  · ext F
    constructor
    · rintro ⟨G, hG, rfl⟩
      exact isLowerFacet_transfer hC hC' hspan' hh' (h𝓕 G hG)
        (hReq.subset ⟨G, hG, rfl⟩)
    · intro hF
      obtain ⟨G, hG, rfl, hfac⟩ := fwd F hF
      obtain ⟨G', hG', e⟩ := hReq.symm.subset hfac
      refine ⟨G', hG', ?_⟩
      show pt' '' G' = pt' '' G
      rw [hC.injOn.image_eq_image_iff (h𝓕 G' hG') hG |>.1 e]

end IsConeOver

end SpineCalculus.Regular

end
