/-
Cones over the boundary of a convex polyhedron, and finite complexes as triangulations.
-/
import Canon.Lemmas.Triangulation.SimplicialComplexLink
import Mathlib.Analysis.Convex.Join

/-!
# Coned complexes

A complex on the boundary of a convex set cut out by affine functionals, coned from an inner point,
triangulates the set. A finite geometric complex is a triangulation that is affine on its simplices.

## Main results

* `TuraevViro.Surfaces.exists_coned_complex`
* `TuraevViro.Surfaces.exists_positive_face`
* `TuraevViro.Surfaces.exists_triangulation_of_complex`
-/

open Set Geometry Geometry.SimplicialComplex AbstractSimplicialComplex

noncomputable section

namespace TuraevViro.Surfaces

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A point of a complex has positive weights on one of its simplices. -/
theorem exists_positive_face {K : SimplicialComplex ℝ E} {x : E} (hx : x ∈ K.space) :
    ∃ σ ∈ K.faces, ∃ w : E → ℝ, (∀ v ∈ σ, 0 < w v) ∧ ∑ v ∈ σ, w v = 1 ∧ ∑ v ∈ σ, w v • v = x := by
  classical
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
  obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.1 hxs
  refine ⟨s.filter fun v => w v ≠ 0, K.down_closed hs (Finset.filter_subset _ _)
    (Finset.nonempty_of_sum_ne_zero (f := w) (by
      rw [Finset.sum_filter_ne_zero, hw1]; exact one_ne_zero)), w, fun v hv => ?_, ?_, ?_⟩
  · exact (hw0 v (Finset.mem_filter.1 hv).1).lt_of_ne' (Finset.mem_filter.1 hv).2
  · rw [Finset.sum_filter_ne_zero, hw1]
  · rw [← hwx]
    exact Finset.sum_filter_of_ne fun v _ h hw => h (by rw [hw, zero_smul])

/-- A simplex with positive weights of a point lies in every simplex at the point. -/
theorem subset_of_mem_convexHull {K : SimplicialComplex ℝ E} {σ s : Finset E} (hσ : σ ∈ K.faces)
    (hs : s ∈ K.faces) {w : E → ℝ} (hw : ∀ v ∈ σ, 0 < w v) (hw1 : ∑ v ∈ σ, w v = 1)
    (hmem : ∑ v ∈ σ, w v • v ∈ convexHull ℝ (s : Set E)) : σ ⊆ s := by
  classical
  have hx : ∑ v ∈ σ, w v • v ∈ convexHull ℝ (σ : Set E) :=
    Finset.mem_convexHull'.2 ⟨w, fun v hv => (hw v hv).le, hw1, rfl⟩
  have h := K.inter_subset_convexHull hσ hs ⟨hx, hmem⟩
  rw [← Finset.coe_inter] at h
  obtain ⟨u, -, hu1, hux⟩ := Finset.mem_convexHull'.1 h
  let u' : E → ℝ := fun v => if v ∈ σ ∩ s then u v else 0
  have hu1' : ∑ v ∈ σ, u' v = 1 := by
    rw [← hu1]
    simp only [u']
    rw [Finset.sum_ite_mem, ← Finset.inter_assoc, Finset.inter_self]
  have hux' : ∑ v ∈ σ, u' v • v = ∑ v ∈ σ, w v • v := by
    rw [← hux]
    simp only [u', ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, ← Finset.inter_assoc, Finset.inter_self]
  intro v hv
  have key := eq_zero_of_indep (K.indep hσ) (d := fun v => w v - u' v)
    (by simp only [Finset.sum_sub_distrib, hw1, hu1', sub_self])
    (by simp only [sub_smul, Finset.sum_sub_distrib, hux', sub_self]) v hv
  by_contra hvs
  simp only [u', Finset.mem_inter, hvs, and_false, if_false, sub_zero] at key
  exact (hw v hv).ne' key
where
  eq_zero_of_indep {σ : Finset E} (h : AffineIndependent ℝ ((↑) : σ → E)) {d : E → ℝ}
      (h0 : ∑ v ∈ σ, d v = 0) (h1 : ∑ v ∈ σ, d v • v = 0) : ∀ v ∈ σ, d v = 0 := by
    intro v hv
    exact affineIndependent_iff.1 h Finset.univ (fun i => d i)
      (by rw [Finset.sum_coe_sort σ fun i => d i, h0])
      (by rw [Finset.sum_coe_sort σ fun i => d i • i, h1]) ⟨v, hv⟩ (Finset.mem_univ _)

variable {κ : Type*} [Finite κ] [Nonempty κ]

/-- **A cone over a boundary.** A complex on the boundary of a set cut out by affine functionals,
coned from a point where they are positive and no common increase is possible, is a complex on
the set. -/
theorem exists_coned_complex (f : κ → E →ᵃ[ℝ] ℝ) {M : E} (hM : ∀ k, 0 < f k M)
    (hsep : ∀ z, (∀ k, f k M ≤ f k z) → z = M) (C : SimplicialComplex ℝ E) (hfin : C.faces.Finite)
    (hC : C.space = {z | (∀ k, 0 ≤ f k z) ∧ ∃ k, f k z = 0}) :
    ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧ C.faces ⊆ K.faces ∧
      K.space = {z | ∀ k, 0 ≤ f k z} ∧ ∀ s ∈ K.faces, s ∈ C.faces ∨ M ∈ s := by
  classical
  have hline : ∀ (k : κ) (x : E) (θ : ℝ),
      f k (AffineMap.lineMap M x θ) = (1 - θ) * f k M + θ * f k x := fun k x θ => by
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
    rfl
  have hCmem : ∀ x ∈ C.space, (∀ k, 0 ≤ f k x) ∧ ∃ k, f k x = 0 := fun x hx => by rw [hC] at hx; exact hx
  -- a ray meets the base once
  have hray : ∀ x ∈ C.space, ∀ y ∈ C.space, ∀ θ : ℝ, 0 < θ →
      AffineMap.lineMap M x θ = y → θ = 1 := by
    intro x hx y hy θ hθ he
    obtain ⟨hx0, kx, hkx⟩ := hCmem x hx
    obtain ⟨hy0, ky, hky⟩ := hCmem y hy
    have e1 := hy0 kx
    rw [← he, hline, hkx] at e1
    rw [← he, hline] at hky
    nlinarith [hM kx, hM ky, hx0 ky]
  have hMC : M ∉ C.space := fun h => by
    obtain ⟨-, k, hk⟩ := hCmem M h
    exact (hM k).ne' hk
  -- the combinations with the cone point
  have hcomb : ∀ g ∈ C.faces, ∀ z ∈ convexHull ℝ ((insert M g : Finset E) : Set E),
      z = M ∨ ∃ x ∈ convexHull ℝ (g : Set E), ∃ t ∈ Ioc (0 : ℝ) 1, z = AffineMap.lineMap M x t := by
    intro g hg z hz
    rw [Finset.coe_insert, convexHull_insert (Finset.coe_nonempty.2 (C.nonempty_of_mem_faces hg))]
      at hz
    obtain ⟨_, rfl, x, hx, hzs⟩ := mem_convexJoin.1 hz
    rw [segment_eq_image_lineMap] at hzs
    obtain ⟨t, ht, rfl⟩ := hzs
    rcases ht.1.eq_or_lt with h | h
    · exact Or.inl (by rw [← h, AffineMap.lineMap_apply_zero])
    · exact Or.inr ⟨x, hx, t, ⟨h, ht.2⟩, rfl⟩
  have hindep : ∀ g ∈ C.faces,
      AffineIndependent ℝ ((↑) : ↥(insert M g) → E) := by
    intro g hg
    rw [affineIndependent_iff]
    intro s d h0 h1
    let d' : E → ℝ := fun v => if h : v ∈ insert M g then (if ⟨v, h⟩ ∈ s then d ⟨v, h⟩ else 0) else 0
    have hd : ∀ i : ↥(insert M g), d' i = if i ∈ s then d i else 0 := fun i => by
      show (if h : (i : E) ∈ insert M g then _ else _) = _
      rw [dif_pos i.2]
    have e0 : ∑ v ∈ insert M g, d' v = 0 := by
      rw [← Finset.sum_coe_sort]
      simp only [hd, Finset.sum_ite_mem, Finset.univ_inter, h0]
    have e1 : ∑ v ∈ insert M g, d' v • v = 0 := by
      rw [← Finset.sum_coe_sort]
      simp only [hd, ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter, h1]
    have hMg : M ∉ g := fun h => hMC (C.subset_space hg h)
    rw [Finset.sum_insert hMg] at e0 e1
    suffices hM0 : d' M = 0 by
      intro i hi
      have : d' i = 0 := by
        rcases Finset.mem_insert.1 i.2 with h | h
        · rw [h, hM0]
        · exact subset_of_mem_convexHull.eq_zero_of_indep (C.indep hg)
            (by rw [hM0, zero_add] at e0; exact e0)
            (by rw [hM0, zero_smul, zero_add] at e1; exact e1) _ h
      rwa [hd, if_pos hi] at this
    by_contra hne
    -- the point would lie in the plane of the simplex
    set c := fun v => -d' v / d' M
    have hc1 : ∑ v ∈ g, c v = 1 := by
      have : ∑ v ∈ g, c v = -(∑ v ∈ g, d' v) / d' M := by
        simp only [c, ← Finset.sum_neg_distrib, Finset.sum_div]
      rw [this, show ∑ v ∈ g, d' v = -d' M by linarith]
      field_simp
    have hcM : ∑ v ∈ g, c v • v = M := by
      have e : ∑ v ∈ g, d' v • v = -(d' M • M) := eq_neg_of_add_eq_zero_right e1
      have : ∑ v ∈ g, c v • v = (-(d' M)⁻¹) • ∑ v ∈ g, d' v • v := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [smul_smul]
        exact congrArg (· • v) (by simp only [c]; ring)
      rw [this, e, smul_neg, neg_smul, neg_neg, inv_smul_smul₀ hne]
    have hcard : (0 : ℝ) < g.card := by exact_mod_cast (C.nonempty_of_mem_faces hg).card_pos
    set x := ∑ v ∈ g, (g.card : ℝ)⁻¹ • v
    have hxg : x ∈ convexHull ℝ (g : Set E) := Finset.mem_convexHull'.2
      ⟨fun _ => (g.card : ℝ)⁻¹, fun _ _ => (inv_pos.2 hcard).le, by
        rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne'], rfl⟩
    obtain ⟨ε, hε, hεs⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ v ∈ g, ε * |(g.card : ℝ)⁻¹ - c v| ≤ (g.card : ℝ)⁻¹ := by
      have hS : (0 : ℝ) < 1 + ∑ v ∈ g, |(g.card : ℝ)⁻¹ - c v| := by
        have := Finset.sum_nonneg (s := g) (f := fun v => |(g.card : ℝ)⁻¹ - c v|)
          fun _ _ => abs_nonneg _
        linarith
      refine ⟨(g.card : ℝ)⁻¹ / (1 + ∑ v ∈ g, |(g.card : ℝ)⁻¹ - c v|),
        div_pos (inv_pos.2 hcard) hS, fun v hv => ?_⟩
      rw [div_mul_eq_mul_div, div_le_iff₀ hS]
      refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hcard).le
      have := Finset.single_le_sum (f := fun v => |(g.card : ℝ)⁻¹ - c v|)
        (fun _ _ => abs_nonneg _) hv
      linarith
    have hyg : AffineMap.lineMap M x (1 + ε) ∈ convexHull ℝ (g : Set E) := by
      refine Finset.mem_convexHull'.2
        ⟨fun v => (g.card : ℝ)⁻¹ + ε * ((g.card : ℝ)⁻¹ - c v), fun v hv => ?_, ?_, ?_⟩
      · have := hεs v hv
        nlinarith [neg_abs_le ((g.card : ℝ)⁻¹ - c v)]
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
          nsmul_eq_mul, mul_inv_cancel₀ hcard.ne', hc1]
        ring
      · simp only [add_smul, mul_smul, sub_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
          Finset.sum_sub_distrib, hcM]
        rw [show ∑ v ∈ g, (g.card : ℝ)⁻¹ • v = x from rfl, AffineMap.lineMap_apply_module]
        module
    have := hray x (C.convexHull_subset_space hg hxg) _ (C.convexHull_subset_space hg hyg) (1 + ε)
      (by linarith) rfl
    linarith
  let F : Set (Finset E) := C.faces ∪ insert {M} ((insert M) '' C.faces)
  have hsub : ∀ s ∈ F, ∀ t ⊆ s, t.Nonempty → t ∈ F := by
    rintro s (hs | rfl | ⟨g, hg, rfl⟩) t hts ht
    · exact Or.inl (C.down_closed hs hts ht)
    · exact Or.inr (Or.inl ((Finset.subset_singleton_iff.1 hts).resolve_left ht.ne_empty))
    · by_cases hMt : M ∈ t
      · by_cases he : (t.erase M).Nonempty
        · refine Or.inr (Or.inr ⟨t.erase M, C.down_closed hg (fun v hv => ?_) he,
            Finset.insert_erase hMt⟩)
          exact (Finset.mem_insert.1 (hts (Finset.mem_of_mem_erase hv))).resolve_left
            (Finset.ne_of_mem_erase hv)
        · refine Or.inr (Or.inl (Finset.eq_singleton_iff_unique_mem.2 ⟨hMt, fun v hv => ?_⟩))
          by_contra hne
          exact he ⟨v, Finset.mem_erase.2 ⟨hne, hv⟩⟩
      · exact Or.inl (C.down_closed hg (fun v hv =>
          (Finset.mem_insert.1 (hts hv)).resolve_left fun e => hMt (e ▸ hv)) ht)
  -- every point is on one segment from the cone point to the base
  have hdecomp : ∀ s ∈ F, ∀ z ∈ convexHull ℝ (s : Set E), (z = M ∧ M ∈ s) ∨
      ∃ g ∈ C.faces, g ⊆ s ∧ ∃ x ∈ convexHull ℝ (g : Set E), ∃ t ∈ Ioc (0 : ℝ) 1,
        z = AffineMap.lineMap M x t ∧ (t = 1 ∨ M ∈ s) := by
    rintro s (hs | rfl | ⟨g, hg, rfl⟩) z hz
    · exact Or.inr ⟨s, hs, subset_rfl, z, hz, 1, ⟨one_pos, le_rfl⟩,
        (AffineMap.lineMap_apply_one _ _).symm, Or.inl rfl⟩
    · exact Or.inl ⟨by simpa using hz, Finset.mem_singleton_self M⟩
    · rcases hcomb g hg z hz with rfl | ⟨x, hx, t, ht, rfl⟩
      · exact Or.inl ⟨rfl, Finset.mem_insert_self _ _⟩
      · exact Or.inr ⟨g, hg, Finset.subset_insert _ _, x, hx, t, ht, rfl,
          Or.inr (Finset.mem_insert_self _ _)⟩
  have hneM : ∀ x ∈ C.space, ∀ t : ℝ, 0 < t → AffineMap.lineMap M x t ≠ M := fun x hx t ht he => by
    rw [AffineMap.lineMap_eq_left_iff] at he
    exact he.elim (fun e => hMC (e ▸ hx)) ht.ne'
  let K : SimplicialComplex ℝ E :=
    { faces := F
      isRelLowerSet_faces := fun s hs => ⟨by
        rcases hs with hs | rfl | ⟨g, hg, rfl⟩
        exacts [C.nonempty_of_mem_faces hs, Finset.singleton_nonempty M,
          Finset.insert_nonempty M g], fun t ht hne => hsub s hs t ht hne⟩
      indep := fun {s} hs => by
        rcases hs with hs | rfl | ⟨g, hg, rfl⟩
        · exact C.indep hs
        · have : Subsingleton ↥({M} : Finset E) :=
            ⟨fun a b => Subtype.ext ((Finset.mem_singleton.1 a.2).trans
              (Finset.mem_singleton.1 b.2).symm)⟩
          exact affineIndependent_of_subsingleton ℝ _
        · exact hindep g hg
      inter_subset_convexHull := fun {s s'} hs hs' z ⟨hz, hz'⟩ => by
        rcases hdecomp s hs z hz with ⟨rfl, hM1⟩ | ⟨g, hg, hgs, x, hx, t, ht, e, h1⟩ <;>
          rcases hdecomp s' hs' z hz' with ⟨e', hM2⟩ | ⟨g', hg', hgs', x', hx', t', ht', e', h2⟩
        · exact subset_convexHull ℝ _ ⟨hM1, hM2⟩
        · exact (hneM x' (C.convexHull_subset_space hg' hx') t' ht'.1 e'.symm).elim
        · exact (hneM x (C.convexHull_subset_space hg hx) t ht.1 (e.symm.trans e')).elim
        · have hx₀ := C.convexHull_subset_space hg hx
          have hx₀' := C.convexHull_subset_space hg' hx'
          have ex : AffineMap.lineMap M x (t / t') = x' := by
            have e'' := e.symm.trans e'
            simp only [AffineMap.lineMap_apply_module'] at e'' ⊢
            rw [div_eq_inv_mul, mul_smul, add_right_cancel e'', inv_smul_smul₀ ht'.1.ne',
              sub_add_cancel]
          have et : t = t' := by
            have := hray x hx₀ x' hx₀' (t / t') (div_pos ht.1 ht'.1) ex
            rwa [div_eq_one_iff_eq ht'.1.ne'] at this
          have exx : x = x' := by
            rwa [et, div_self ht'.1.ne', AffineMap.lineMap_apply_one] at ex
          have hxi := convexHull_mono (inter_subset_inter (Finset.coe_subset.2 hgs)
            (Finset.coe_subset.2 hgs')) (C.inter_subset_convexHull hg hg' ⟨hx, exx ▸ hx'⟩)
          rcases h1 with h1 | h1
          · rwa [e, h1, AffineMap.lineMap_apply_one]
          rcases h2 with h2 | h2
          · rwa [e, et, h2, AffineMap.lineMap_apply_one]
          rw [e]
          have hMi : M ∈ (s : Set E) ∩ (s' : Set E) := ⟨h1, h2⟩
          refine (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ hMi) hxi ?_
          rw [segment_eq_image_lineMap]
          exact ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩ }
  refine ⟨K, hfin.union (Set.Finite.insert _ (hfin.image _)), fun s hs => Or.inl hs, ?_, ?_⟩
  · have hconv : Convex ℝ {z | ∀ k, 0 ≤ f k z} := fun z hz z' hz' a b ha hb hab k => by
      rw [Convex.combo_affine_apply hab]
      exact add_nonneg (mul_nonneg ha (hz k)) (mul_nonneg hb (hz' k))
    ext z
    constructor
    · intro hzK
      obtain ⟨s, hs, hz⟩ := mem_space_iff.1 hzK
      rcases hdecomp s hs z hz with ⟨rfl, -⟩ | ⟨g, hg, -, x, hx, t, ht, rfl, -⟩
      · exact fun k => (hM k).le
      · exact hconv.lineMap_mem (fun k => (hM k).le)
          (hCmem x (C.convexHull_subset_space hg hx)).1 ⟨ht.1.le, ht.2⟩
    · intro hz
      by_cases hzM : z = M
      · exact mem_space_iff.2 ⟨{M}, Or.inr (Or.inl rfl), subset_convexHull ℝ _ (by simp [hzM])⟩
      obtain ⟨k₀, hk₀⟩ := Finite.exists_max fun k => 1 - f k z / f k M
      set θ := 1 - f k₀ z / f k₀ M
      have hθ1 : θ ≤ 1 := sub_le_self _ (div_nonneg (hz k₀) (hM k₀).le)
      have hθ : 0 < θ := by
        by_contra h
        refine hzM (hsep z fun k => ?_)
        have := (hk₀ k).trans (not_lt.1 h)
        rwa [sub_nonpos, le_div_iff₀ (hM k), one_mul] at this
      set x := AffineMap.lineMap M z θ⁻¹
      have hfx : ∀ k, f k x = f k M * (1 - θ⁻¹ * (1 - f k z / f k M)) := fun k => by
        rw [hline]
        have := (hM k).ne'
        field_simp
        ring
      have hxC : x ∈ C.space := by
        rw [hC]
        refine ⟨fun k => ?_, k₀, ?_⟩
        · rw [hfx k]
          refine mul_nonneg (hM k).le (sub_nonneg.2 ?_)
          rw [inv_mul_le_iff₀ hθ, mul_one]
          exact hk₀ k
        · rw [hfx k₀, show 1 - f k₀ z / f k₀ M = θ from rfl, inv_mul_cancel₀ hθ.ne', sub_self,
            mul_zero]
      obtain ⟨g, hg, hxg⟩ := mem_space_iff.1 hxC
      refine mem_space_iff.2 ⟨insert M g, Or.inr (Or.inr ⟨g, hg, rfl⟩), ?_⟩
      rw [Finset.coe_insert, convexHull_insert (Finset.coe_nonempty.2 (C.nonempty_of_mem_faces hg))]
      refine mem_convexJoin.2 ⟨M, rfl, x, hxg, ?_⟩
      rw [segment_eq_image_lineMap]
      refine ⟨θ, ⟨hθ.le, hθ1⟩, ?_⟩
      simp only [x, AffineMap.lineMap_apply_module', add_sub_cancel_right, smul_smul,
        mul_inv_cancel₀ hθ.ne', one_smul, sub_add_cancel]
  · rintro s (hs | rfl | ⟨g, hg, rfl⟩)
    exacts [Or.inl hs, Or.inr (Finset.mem_singleton_self M), Or.inr (Finset.mem_insert_self M g)]

omit [Finite κ] [Nonempty κ] in
/-- **A finite complex is a triangulation that is affine on every simplex.** -/
theorem exists_triangulation_of_complex [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] [T2Space E] (C : SimplicialComplex ℝ E) (hC : C.faces.Finite) {Ω : Set E}
    (hΩ : C.space = Ω) :
    ∃ (T : TriangulationB Ω) (p : Fin T.numVertices → E), Function.Injective p ∧
      (∀ y, (T.toHomeomorph y : E) = ∑ v, (y : Fin T.numVertices → ℝ) v • p v) ∧
      (∀ s ∈ T.faces, ∃ t ∈ C.faces, t.card = s.card ∧ (t : Set E) = p '' s) ∧
      ∀ t ∈ C.faces, ∃ s ∈ T.faces, p '' s = (t : Set E) := by
  classical
  subst hΩ
  let V : Finset E := hC.toFinset.biUnion (id : Finset E → Finset E)
  let p : Fin V.card → E := fun i => V.equivFin.symm i
  have hp : Function.Injective p := Subtype.val_injective.comp V.equivFin.symm.injective
  let F : Set (Finset (Fin V.card)) := {s | s.image p ∈ C.faces}
  have hlift : ∀ t ∈ C.faces, ∃ s ∈ F, s.image p = t := fun t ht => by
    have e : (Finset.univ.filter fun i => p i ∈ t).image p = t := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi, he⟩ => he ▸ hi, fun hx => ?_⟩
      have hxV : x ∈ V :=
        Finset.mem_biUnion.2 ⟨t, hC.mem_toFinset.2 ht, hx⟩
      have ev : p (V.equivFin ⟨x, hxV⟩) = x := by simp [p]
      exact ⟨_, ev.symm ▸ hx, ev⟩
    exact ⟨_, show _ ∈ C.faces from e.symm ▸ ht, e⟩
  let K : AbstractSimplicialComplex (Fin V.card) :=
    { faces := F
      isRelLowerSet_faces := fun s hs => ⟨Finset.image_nonempty.1 (C.nonempty_of_mem_faces hs),
        fun t hts ht => C.down_closed hs (Finset.image_subset_image hts) (ht.image p)⟩
      singleton_mem := fun i => by
        obtain ⟨t, ht, hit⟩ := Finset.mem_biUnion.1 (V.equivFin.symm i).2
        show ({i} : Finset _).image p ∈ C.faces
        rw [Finset.image_singleton]
        exact C.down_closed (hC.mem_toFinset.1 ht) (Finset.singleton_subset_iff.2 hit)
          (Finset.singleton_nonempty _) }
  have hcoe : ∀ s : Finset (Fin V.card), p '' (s : Set _) = ((s.image p : Finset E) : Set E) :=
    fun s => Finset.coe_image.symm
  have hind : ∀ u ∈ F, AffineIndependent ℝ fun i : u => p i := fun u hu =>
    (C.indep hu).comp_embedding
      ⟨fun i : u => (⟨p i, Finset.mem_image_of_mem p i.2⟩ : ↥(u.image p)),
        fun a b hab => Subtype.ext (hp (congrArg (fun z : ↥(u.image p) => (z : E)) hab :))⟩
  have himg : Fintype.linearCombination ℝ p '' K.stdRealization = C.space := by
    rw [stdRealization, image_iUnion₂]
    simp only [TriangulationB.linearCombination_image_closedFace, hcoe]
    ext z
    rw [mem_iUnion₂, mem_space_iff]
    constructor
    · rintro ⟨s, hs, hz⟩
      exact ⟨_, hs, hz⟩
    · rintro ⟨t, ht, hz⟩
      obtain ⟨s, hs, rfl⟩ := hlift t ht
      exact ⟨s, hs, hz⟩
  have hinj : InjOn (Fintype.linearCombination ℝ p) K.stdRealization := by
    intro x hx y hy hxy
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
    obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 hy
    have hz1 : Fintype.linearCombination ℝ p x ∈ convexHull ℝ ((s.image p : Finset E) : Set E) := by
      rw [← hcoe, ← TriangulationB.linearCombination_image_closedFace]
      exact mem_image_of_mem _ hxs
    have hz2 : Fintype.linearCombination ℝ p x ∈ convexHull ℝ ((t.image p : Finset E) : Set E) := by
      rw [hxy, ← hcoe, ← TriangulationB.linearCombination_image_closedFace]
      exact mem_image_of_mem _ hyt
    have hz := C.inter_subset_convexHull (s := s.image p) (t := t.image p) hs ht ⟨hz1, hz2⟩
    rw [← Finset.coe_inter, ← Finset.image_inter _ _ hp, ← hcoe,
      ← TriangulationB.linearCombination_image_closedFace] at hz
    obtain ⟨w, hw, hwz⟩ := hz
    have hxw : x = w := TriangulationB.injOn_linearCombination_closedFace _ s (hind s hs) hxs
      (closedFace_mono Finset.inter_subset_left hw) hwz.symm
    have hyw : y = w := TriangulationB.injOn_linearCombination_closedFace _ t (hind t ht) hyt
      (closedFace_mono Finset.inter_subset_right hw) (hxy ▸ hwz.symm)
    rw [hxw, hyw]
  have hcont : Continuous (Fintype.linearCombination ℝ p) := by
    rw [show (Fintype.linearCombination ℝ p : (Fin V.card → ℝ) → E) = fun x => ∑ i, x i • p i from
      funext fun x => Fintype.linearCombination_apply ℝ p x]
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  have : CompactSpace K.stdRealization := isCompact_iff_compactSpace.1
    ((Set.toFinite K.faces).isCompact_biUnion fun s _ => isCompact_closedFace s)
  have hemb := (hcont.comp continuous_subtype_val).isClosedEmbedding
    fun x y h => Subtype.ext (hinj x.2 y.2 h)
  have hrange : range (Fintype.linearCombination ℝ p ∘ Subtype.val :
      K.stdRealization → E) = C.space := by
    rw [range_comp, Subtype.range_coe, himg]
  refine ⟨TriangulationB.ofHomeomorph K (hemb.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hrange)), p, hp, fun y => Fintype.linearCombination_apply ℝ p y.1,
    fun s hs => ⟨_, hs, Finset.card_image_of_injective _ hp, Finset.coe_image⟩, fun t ht => ?_⟩
  obtain ⟨s, hs, he⟩ := hlift t ht
  exact ⟨s, hs, by rw [hcoe, he]⟩

end TuraevViro.Surfaces
