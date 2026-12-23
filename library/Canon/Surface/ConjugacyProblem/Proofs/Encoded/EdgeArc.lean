/-
Arcs that run in the edges of a finite complex.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.PL.Arrangement
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Arcs in the edges of a finite complex

Finitely many segments in the space of a finite complex lie in the edges of a subdivision.  An
arc in the edges of a finite complex is piecewise affine: cut it at the vertices, each piece is a
straight segment.  So two such arcs correspond by a piecewise affine map, end to end.

## Main results

* `NormalSurfaces.Conjugacy.exists_subdivision_edges`: segments become edges.
* `NormalSurfaces.Conjugacy.exists_bijOn_arc`: the piecewise affine map between two arcs.
-/

open Set Topology Geometry Canon

namespace NormalSurfaces.Conjugacy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The union of the closed edges of a complex. -/
def edgeUnion (K : SimplicialComplex ℝ E) : Set E :=
  ⋃ e ∈ {e ∈ K.faces | e.card ≤ 2}, convexHull ℝ (e : Set E)

/-- Given segments of the space of a finite complex lie in the edges of a subdivision. -/
theorem exists_subdivision_edges [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E}
    (hK : K.faces.Finite) (S : Finset (E × E)) (hS : ∀ p ∈ S, segment ℝ p.1 p.2 ⊆ K.space) :
    ∃ K' : SimplicialComplex ℝ E, K'.faces.Finite ∧ IsSubdivision K' K ∧
      ∀ p ∈ S, segment ℝ p.1 p.2 ⊆ edgeUnion K' := by
  classical
  obtain ⟨K', hK', hsub, -, hcl⟩ := exists_subdivision hK ∅
    (S.image fun p => ({p.1, p.2} : Finset E)).finite_toSet
  refine ⟨K', hK', hsub, fun p hp x hx => ?_⟩
  obtain ⟨f, hf, hxf⟩ := exists_face_mem_openFace K' (x := x) (hsub.space_eq ▸ hS p hp hx)
  have hseg : ⋃ t ∈ ({{p.1, p.2}} : Set (Finset E)), convexHull ℝ (t : Set E) =
      segment ℝ p.1 p.2 := by
    simp [convexHull_pair]
  have hfs : convexHull ℝ (f : Set E) ⊆ segment ℝ p.1 p.2 := hseg ▸ hcl {{p.1, p.2}}
    (singleton_subset_iff.2 (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hp))) f hf
    (Or.inr ⟨x, hxf, hseg.symm ▸ hx⟩)
  refine mem_biUnion ⟨hf, ?_⟩ (openFace_subset_convexHull f hxf)
  by_contra! h
  have hcol : Collinear ℝ (f : Set E) := by
    refine (collinear_iff_exists_forall_eq_smul_vadd _).2 ⟨p.1, p.2 - p.1, fun y hy => ?_⟩
    have hys := hfs (subset_convexHull ℝ _ hy)
    rw [segment_eq_image'] at hys
    obtain ⟨θ, -, rfl⟩ := hys
    exact ⟨θ, by rw [vadd_eq_add, add_comm]⟩
  have hrank := (K'.indep hf).finrank_vectorSpan (n := f.card - 1)
    (by rw [Fintype.card_coe]; omega)
  rw [Subtype.range_coe_subtype] at hrank
  have := hcol.finrank_le_one
  rw [show {x | x ∈ f} = (f : Set E) from rfl] at hrank
  omega

/-- A straight piece of an arc is the image of its parameters under an affine map. -/
theorem exists_affine_piece {p q : E} {a b : ℝ} (hab : a < b) {γ : ℝ → E}
    (hc : ContinuousOn γ (Icc a b)) (hi : InjOn γ (Icc a b))
    (hsub : γ '' Icc a b ⊆ segment ℝ p q) :
    ∃ P : ℝ →ᴬ[ℝ] E, BijOn P (Icc a b) (γ '' Icc a b) ∧ P a = γ a ∧ P b = γ b := by
  have hpq : q - p ≠ 0 := fun h => by
    rw [sub_eq_zero.1 h, segment_same] at hsub
    exact hab.ne (hi (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le)
      ((hsub (mem_image_of_mem γ (left_mem_Icc.2 hab.le))).trans
        (hsub (mem_image_of_mem γ (right_mem_Icc.2 hab.le))).symm))
  obtain ⟨f, hf⟩ := SeparatingDual.exists_eq_one (R := ℝ) hpq
  let τ : ℝ → ℝ := fun t => f (γ t - p)
  have hγτ : ∀ t ∈ Icc a b, γ t = AffineMap.lineMap p q (τ t) := fun t ht => by
    obtain ⟨θ, -, hθ⟩ := segment_eq_image' ℝ p q ▸ hsub (mem_image_of_mem γ ht)
    rw [AffineMap.lineMap_apply_module', add_comm]
    simp [τ, ← hθ, hf]
  have hτc : ContinuousOn τ (Icc a b) := f.continuous.comp_continuousOn (hc.sub continuousOn_const)
  have hτi : InjOn τ (Icc a b) := fun s hs t ht h => hi hs ht (by rw [hγτ s hs, hγτ t ht, h])
  have himg : τ '' Icc a b = uIcc (τ a) (τ b) := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      rcases hτc.strictMonoOn_of_injOn_Icc' hab.le hτi with h | h
      · exact Icc_subset_uIcc ⟨h.monotoneOn (left_mem_Icc.2 hab.le) ht ht.1,
          h.monotoneOn ht (right_mem_Icc.2 hab.le) ht.2⟩
      · exact Icc_subset_uIcc' ⟨h.antitoneOn ht (right_mem_Icc.2 hab.le) ht.2,
          h.antitoneOn (left_mem_Icc.2 hab.le) ht ht.1⟩
    · refine (intermediate_value_uIcc (by rwa [uIcc_of_le hab.le])).trans ?_
      rw [uIcc_of_le hab.le]
  have hne : γ a ≠ γ b := fun h => hab.ne (hi (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) h)
  let P : ℝ →ᴬ[ℝ] E := ContinuousAffineMap.const ℝ ℝ (γ a) +
    ((ContinuousLinearMap.toSpanSingleton ℝ ((b - a)⁻¹ • (γ b - γ a))).toContinuousAffineMap.comp
      (ContinuousAffineMap.id ℝ ℝ - ContinuousAffineMap.const ℝ ℝ a))
  have hP : ∀ t, P t = γ a + ((t - a) / (b - a)) • (γ b - γ a) := fun t => by
    simp [P, smul_smul, div_eq_mul_inv, sub_mul, sub_smul]
  refine ⟨P, ⟨?_, ?_, ?_⟩, by simp [hP], by simp [hP, div_self (sub_ne_zero.2 hab.ne')]⟩
  all_goals
    have hseg : γ '' Icc a b = segment ℝ (γ a) (γ b) := by
      rw [hγτ a (left_mem_Icc.2 hab.le), hγτ b (right_mem_Icc.2 hab.le),
        ← image_segment, segment_eq_uIcc, ← himg, image_image]
      exact image_congr hγτ
  · intro t ht
    rw [hseg, segment_eq_image', hP]
    exact ⟨_, ⟨div_nonneg (by linarith [ht.1]) (by linarith), (div_le_one (by linarith)).2
      (by linarith [ht.2])⟩, rfl⟩
  · intro s _ t _ h
    rw [hP, hP] at h
    have := smul_left_injective ℝ (sub_ne_zero.2 hne.symm) (add_left_cancel h)
    field_simp [(sub_ne_zero.2 hab.ne')] at this
    linarith
  · rw [SurjOn, hseg, segment_eq_image']
    rintro _ ⟨θ, hθ, rfl⟩
    refine ⟨a + θ * (b - a), ⟨by nlinarith [hθ.1], by nlinarith [hθ.2]⟩, ?_⟩
    rw [hP, add_sub_cancel_left, mul_div_assoc, div_self (sub_ne_zero.2 hab.ne'), mul_one]

/-- An arc in the edges of a finite complex has a piecewise affine parametrisation. -/
theorem exists_bijOn_Icc {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) {a b : ℝ} {γ : ℝ → E}
    (hab : a < b) (hc : ContinuousOn γ (Icc a b)) (hi : InjOn γ (Icc a b))
    (hsub : γ '' Icc a b ⊆ edgeUnion K) :
    ∃ P, IsPiecewiseAffineBijOn P (Icc a b) (γ '' Icc a b) ∧ P a = γ a ∧ P b = γ b := by
  classical
  set V := hK.toFinset.biUnion id
  induction hn : (V.filter fun v => v ∈ γ '' Ioo a b).card using Nat.strong_induction_on
    generalizing a b with
  | _ n ih =>
    by_cases hV : ∃ c ∈ Ioo a b, γ c ∈ V
    · obtain ⟨c, hc', hcV⟩ := hV
      have hl : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hc'.2.le
      have hr : Icc c b ⊆ Icc a b := Icc_subset_Icc_left hc'.1.le
      have hlt : ∀ s, s ⊆ Ioo a b → c ∉ s →
          (V.filter fun v => v ∈ γ '' s).card < n := fun s hs hcs => by
        refine hn ▸ Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun v hv => ?_) |>.2
          ⟨γ c, Finset.mem_filter.2 ⟨hcV, mem_image_of_mem γ hc'⟩, fun h => ?_⟩)
        · obtain ⟨hvV, t, ht, rfl⟩ := Finset.mem_filter.1 hv
          exact Finset.mem_filter.2 ⟨hvV, t, hs ht, rfl⟩
        · obtain ⟨-, t, ht, htc⟩ := Finset.mem_filter.1 h
          exact hcs (hi (Ioo_subset_Icc_self (hs ht)) (Ioo_subset_Icc_self hc') htc ▸ ht)
      obtain ⟨P₁, hP₁, hP₁a, hP₁c⟩ := ih _ (hlt _ (Ioo_subset_Ioo_right hc'.2.le)
        fun h => h.2.ne rfl) hc'.1 (hc.mono hl) (hi.mono hl) ((image_mono hl).trans hsub) rfl
      obtain ⟨P₂, hP₂, hP₂c, hP₂b⟩ := ih _ (hlt _ (Ioo_subset_Ioo_left hc'.1.le)
        fun h => h.1.ne rfl) hc'.2 (hc.mono hr) (hi.mono hr) ((image_mono hr).trans hsub) rfl
      have hinter : Icc a c ∩ Icc c b = {c} := by
        rw [Icc_inter_Icc_eq_singleton hc'.1.le hc'.2.le]
      obtain ⟨P, hP, hl', hr'⟩ := hP₁.exists_union isClosed_Icc isClosed_Icc hP₂
        (by rw [hinter]; intro x hx; rw [mem_singleton_iff.1 hx, hP₁c, hP₂c])
        (by rw [hinter, image_singleton, hP₁c, ← hi.image_inter hl hr, hinter, image_singleton])
      rw [← image_union, Icc_union_Icc_eq_Icc hc'.1.le hc'.2.le] at hP
      exact ⟨P, hP, (hl' (left_mem_Icc.2 hc'.1.le)).trans hP₁a,
        (hr' (right_mem_Icc.2 hc'.2.le)).trans hP₂b⟩
    push Not at hV
    -- every inner point lies in an open edge, the same one
    have hedge : ∀ t ∈ Ioo a b, ∃ e ∈ K.faces, e.card = 2 ∧ γ t ∈ openFace e := fun t ht => by
      obtain ⟨f, hf, htf⟩ := mem_iUnion₂.1 (hsub (mem_image_of_mem γ (Ioo_subset_Icc_self ht)))
      obtain ⟨e, hef, he, hte⟩ := exists_mem_openFace htf
      have heK := K.down_closed hf.1 hef he
      refine ⟨e, heK, ?_, hte⟩
      have := Finset.card_le_card hef
      have := hf.2
      have := he.card_pos
      by_contra hne
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 (show e.card = 1 by omega)
      rw [openFace_singleton, mem_singleton_iff] at hte
      exact hV t ht (hte ▸ Finset.mem_biUnion.2
        ⟨{v}, hK.mem_toFinset.2 heK, Finset.mem_singleton_self v⟩)
    obtain ⟨m, hm⟩ : (Ioo a b).Nonempty := nonempty_Ioo.2 hab
    obtain ⟨e, he, he2, hme⟩ := hedge m hm
    have hall : γ '' Ioo a b ⊆ convexHull ℝ (e : Set E) := by
      let R := ⋃ f ∈ {f ∈ K.faces | f.card = 2 ∧ f ≠ e}, convexHull ℝ (f : Set E)
      have hR : IsClosed R := (hK.subset fun f hf => hf.1).isClosed_biUnion fun f _ =>
        f.finite_toSet.isClosed_convexHull ℝ
      by_contra hnot
      obtain ⟨_, ⟨t, ht, rfl⟩, hte⟩ := not_subset.1 hnot
      have hcov : γ '' Ioo a b ⊆ convexHull ℝ (e : Set E) ∪ R := by
        rintro _ ⟨s, hs, rfl⟩
        obtain ⟨f, hf, hf2, hsf⟩ := hedge s hs
        by_cases hfe : f = e
        exacts [Or.inl (hfe ▸ openFace_subset_convexHull f hsf),
          Or.inr (mem_biUnion ⟨hf, hf2, hfe⟩ (openFace_subset_convexHull f hsf))]
      obtain ⟨_, ⟨s, hs, rfl⟩, hse, hsR⟩ := isPreconnected_closed_iff.1
        (isPreconnected_Ioo.image γ (hc.mono Ioo_subset_Icc_self)) _ R
        (e.finite_toSet.isClosed_convexHull ℝ) hR hcov
        ⟨γ m, mem_image_of_mem γ hm, openFace_subset_convexHull e hme⟩
        ⟨γ t, mem_image_of_mem γ ht, (hcov (mem_image_of_mem γ ht)).resolve_left hte⟩
      obtain ⟨f, hf, hf2, hsf⟩ := hedge s hs
      obtain ⟨g, hg, hsg⟩ := mem_iUnion₂.1 hsR
      have h₁ := Finset.eq_of_subset_of_card_le (face_subset_of_mem hf he hsf hse)
        (by rw [hf2, he2])
      have h₂ := Finset.eq_of_subset_of_card_le (face_subset_of_mem hf hg.1 hsf hsg)
        (by rw [hf2, hg.2.1])
      exact hg.2.2 (h₂ ▸ h₁)
    obtain ⟨p, q, -, rfl⟩ := Finset.card_eq_two.1 he2
    rw [Finset.coe_pair, convexHull_pair] at hall
    have hseg : γ '' Icc a b ⊆ segment ℝ p q := by
      have hcl : IsClosed (segment ℝ p q) := by
        rw [← convexHull_pair]
        exact (finite_singleton q).insert p |>.isClosed_convexHull ℝ
      rw [← closure_Ioo hab.ne]
      exact (ContinuousOn.image_closure (by rwa [closure_Ioo hab.ne])).trans
        (closure_minimal hall hcl)
    obtain ⟨P, hP, hPa, hPb⟩ := exists_affine_piece hab hc hi hseg
    exact ⟨P, IsPiecewiseAffineBijOn.of_affine P hP, hPa, hPb⟩

/-- Two arcs in edges of finite complexes correspond by a piecewise affine map, end to end. -/
theorem exists_bijOn_arc [FiniteDimensional ℝ E] {K K' : SimplicialComplex ℝ E}
    (hK : K.faces.Finite) (hK' : K'.faces.Finite) {γ γ' : C(unitInterval, E)}
    (hγ : Function.Injective γ) (hγ' : Function.Injective γ') (hsub : range γ ⊆ edgeUnion K)
    (hsub' : range γ' ⊆ edgeUnion K') :
    ∃ f, IsPiecewiseAffineBijOn f (range γ) (range γ') ∧ f (γ 0) = γ' 0 ∧ f (γ 1) = γ' 1 := by
  have key : ∀ {L : SimplicialComplex ℝ E}, L.faces.Finite → ∀ δ : C(unitInterval, E),
      Function.Injective δ → range δ ⊆ edgeUnion L → ∃ P : ℝ → E,
        IsPiecewiseAffineBijOn P (Icc 0 1) (range δ) ∧ P 0 = δ 0 ∧ P 1 = δ 1 := by
    intro L hL δ hδ hδL
    let δ₀ : ℝ → E := IccExtend zero_le_one δ
    have himg : δ₀ '' Icc 0 1 = range δ := by
      ext x
      constructor
      · rintro ⟨t, -, rfl⟩
        exact mem_range_self _
      · rintro ⟨t, rfl⟩
        exact ⟨t, t.2, IccExtend_val zero_le_one δ t⟩
    have hval : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1), δ₀ t = δ ⟨t, ht⟩ := fun t ht =>
      IccExtend_of_mem zero_le_one δ ht
    obtain ⟨P, hP, h0, h1⟩ := exists_bijOn_Icc hL zero_lt_one
      (δ.continuous.Icc_extend').continuousOn (fun s hs t ht h => by
        change δ₀ s = δ₀ t at h
        rw [hval s hs, hval t ht] at h
        exact congrArg Subtype.val (hδ h)) (himg.trans_subset hδL)
    exact ⟨P, himg ▸ hP, h0.trans (hval 0 (left_mem_Icc.2 zero_le_one)),
      h1.trans (hval 1 (right_mem_Icc.2 zero_le_one))⟩
  obtain ⟨P, hP, hP0, hP1⟩ := key hK γ hγ hsub
  obtain ⟨Q, hQ, hQ0, hQ1⟩ := key hK' γ' hγ' hsub'
  obtain ⟨P', hP', hinv⟩ := Ends.exists_symm (ι := Unit) (C := fun _ => Icc (0 : ℝ) 1)
    (fun _ => convex_Icc 0 1) (fun _ => isCompact_Icc) (iUnion_const _).symm hP
  refine ⟨Q ∘ P', hQ.comp hP', ?_, ?_⟩
  · rw [Function.comp_apply, ← hP0, hinv.1 (left_mem_Icc.2 zero_le_one), hQ0]
  · rw [Function.comp_apply, ← hP1, hinv.1 (right_mem_Icc.2 zero_le_one), hQ1]

end NormalSurfaces.Conjugacy
