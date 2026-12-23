/-
Regular triangulations as triangulated cones, and chains of flips between them.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Regular.Projective
import Canon.ThreeDIndex.Invariance.Proofs.Regular.Flips
import Canon.Lemmas.SpineCalculus.Filling.Flip

/-!
# Triangulated cones of regular triangulations

Over vectors lying over a configuration, simplicial heights give a triangulation of the cone, and
in a plane configuration in convex position two of these are joined by diagonal flips through
others.  These are the data of the layers between the two triangulations of a 2-cell.
-/

noncomputable section

open Finset Finsupp
open scoped Classical

namespace SpineCalculus.Regular.IsConeOver

variable {ι E V : Type*} [DecidableEq ι] [AddCommGroup E] [Module ℝ E] [AddCommGroup V]
  [Module ℝ V] {τ : V →ₗ[ℝ] ℝ} {π : V →ₗ[ℝ] E} {P : Set ι} {pt : ι → E} {v : ι → V}
  {s : Finset ι} {h h' : E → ℝ}

/-- The indices over a set of points. -/
def indices (s : Finset ι) (pt : ι → E) (F : Finset E) : Finset ι :=
  s.filter fun i => pt i ∈ F

/-- The index sets over the simplices of a height. -/
def coneSimplices (s : Finset ι) (pt : ι → E) (h : E → ℝ) : Finset (Finset ι) :=
  (simplices (s.image pt) h).image (indices s pt)

omit [DecidableEq ι] [AddCommGroup E] [Module ℝ E] in
/-- The indices over a set of the configuration map onto it. -/
theorem image_indices {F : Finset E} (hF : F ⊆ s.image pt) : (indices s pt F).image pt = F := by
  ext p
  simp only [indices, mem_image, mem_filter]
  exact ⟨by rintro ⟨i, ⟨-, hi⟩, rfl⟩; exact hi, fun hp => by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 (hF hp)
    exact ⟨i, ⟨hi, hp⟩, rfl⟩⟩

variable (hC : IsConeOver τ π P pt v) (hs : (s : Set ι) ⊆ P)
include hC hs

omit [DecidableEq ι] in
/-- A point of the span of some points has its vector in the span of theirs. -/
theorem mem_span_of_mem_affineSpan {G : Finset ι} (hG : G ⊆ s) {a : ι} (ha : a ∈ s)
    (hmem : pt a ∈ affineSpan ℝ (G.image pt : Set E)) :
    v a ∈ Submodule.span ℝ (v '' G) := by
  obtain ⟨u, -, h1, h2⟩ := exists_weights_of_mem_affineSpan hmem
  have hinj : ∀ i ∈ G, ∀ j ∈ G, pt i = pt j → i = j := fun i hi j hj e =>
    hC.injOn (hs (hG hi)) (hs (hG hj)) e
  rw [sum_image hinj] at h1 h2
  have e : v a = ∑ i ∈ G, (τ (v a) * u (pt i) / τ (v i)) • v i := by
    refine hC.injective ?_
    rw [map_sum]
    have e : ∀ i ∈ G, τ.prod π ((τ (v a) * u (pt i) / τ (v i)) • v i) =
        (τ (v a) * u (pt i), τ (v a) • u (pt i) • pt i) := fun i hi => by
      simp [hC.proj i (hs (hG hi)), smul_smul, (hC.pos i (hs (hG hi))).ne']
    rw [sum_congr rfl e]
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum, ← Finset.mul_sum, h1]
    · rw [Prod.snd_sum]
      simp only [← Finset.smul_sum]
      rw [h2]
      exact hC.proj a (hs ha)
  rw [e]
  exact Submodule.sum_mem _ fun i hi =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, mem_coe.2 hi, rfl⟩)

/-- **Simplicial heights triangulate the cone.** -/
theorem isConeTriangulation (hh : IsSimplicial (s.image pt) h) :
    Filling.IsConeTriangulation v s (coneSimplices s pt h) := by
  have hmem : ∀ G ∈ coneSimplices s pt h, G ⊆ s ∧ IsFacet (s.image pt) h (G.image pt) := by
    intro G hG
    obtain ⟨F, hF, rfl⟩ := mem_image.1 hG
    rw [hh.mem_simplices] at hF
    exact ⟨filter_subset _ _, (image_indices hF.subset).symm ▸ hF⟩
  have hmem' : ∀ G ⊆ s, IsFacet (s.image pt) h (G.image pt) → G ∈ coneSimplices s pt h := by
    intro G hG hF
    refine mem_image.2 ⟨G.image pt, hh.mem_simplices.2 hF, ?_⟩
    ext i
    simp only [indices, mem_filter, mem_image]
    exact ⟨fun ⟨hi, j, hj, e⟩ => hC.injOn (hs (hG hj)) (hs hi) e ▸ hj,
      fun hi => ⟨hG hi, i, hi, rfl⟩⟩
  have hlc : ∀ {G : Finset ι} {c : ι →₀ ℝ}, c.support ⊆ G →
      linearCombination ℝ v c = ∑ i ∈ G, c i • v i := fun {G} {c} hc => by
    rw [linearCombination_apply,
      Finsupp.sum_of_support_subset c hc (fun i r => r • v i) fun a _ => zero_smul ℝ (v a)]
  refine ⟨fun G hG => (hmem G hG).1, fun G hG => ?_, fun G hG => ?_, fun z hz => ?_,
    fun G hG G' hG' c c' hc hc' he => ?_⟩
  · obtain ⟨hGs, hF⟩ := hmem G hG
    refine linearIndepOn_iff.2 fun l hl hl0 => ?_
    have hsub : l.support ⊆ G := coe_subset.1 ((Finsupp.mem_supported ℝ l).1 hl)
    rw [hlc hsub] at hl0
    have h0 := (hC.affineIndependent_iff ((coe_subset.2 hGs).trans hs)).1 (hh _ hF) l hl0
    ext i
    by_cases hi : i ∈ G
    · exact h0 i hi
    · exact Finsupp.notMem_support_iff.1 fun h' => hi (hsub h')
  · obtain ⟨hGs, hF⟩ := hmem G hG
    refine le_antisymm (Submodule.span_mono (Set.image_mono (coe_subset.2 hGs)))
      (Submodule.span_le.2 ?_)
    rintro _ ⟨a, ha, rfl⟩
    exact hC.mem_span_of_mem_affineSpan hs hGs (mem_coe.1 ha)
      (hF.span ▸ subset_affineSpan ℝ _ (mem_coe.2 (mem_image_of_mem pt (mem_coe.1 ha))))
  · obtain ⟨c, hc, rfl⟩ := hz
    obtain ⟨G, hGs, hF, c', hc', he⟩ :=
      hC.exists_facet_combination hs h (c := c) fun i _ => hc.nonneg i
    refine ⟨G, hmem' G hGs hF, Finsupp.onFinset G (fun i => if i ∈ G then c' i else 0)
      (fun i hi => by simp only [ne_eq, ite_eq_right_iff, not_forall] at hi; exact hi.1),
      ⟨fun i => ?_, Finsupp.support_onFinset_subset⟩, ?_⟩
    · simp only [Finsupp.onFinset_apply]
      split
      exacts [hc' i (by assumption), le_rfl]
    · rw [hlc Finsupp.support_onFinset_subset, hlc hc.support_subset, ← he]
      exact sum_congr rfl fun i hi => by simp [hi]
  · obtain ⟨hGs, hF⟩ := hmem G hG
    obtain ⟨hG's, hF'⟩ := hmem G' hG'
    rw [hlc hc.support_subset, hlc hc'.support_subset] at he
    have h1 := hC.weight_eq hs hh hGs hG's hF hF' (fun i _ => hc.nonneg i)
      (fun i _ => hc'.nonneg i) he
    have h2 := hC.weight_eq hs hh hG's hGs hF' hF (fun i _ => hc'.nonneg i)
      (fun i _ => hc.nonneg i) he.symm
    ext i
    by_cases hi : i ∈ G
    · rw [h1 i hi]
      split
      · rfl
      · exact (hc'.eq_zero (by assumption)).symm
    · rw [hc.eq_zero hi]
      by_cases hi' : i ∈ G'
      · rw [h2 i hi', if_neg hi]
      · exact (hc'.eq_zero hi').symm

/-- A diagonal flip of the points is a flip of the cone. -/
theorem isFlip_of_diagonalFlip {R R' : Finset (Finset E)}
    (hR : ∀ F ∈ R, F ⊆ s.image pt) (hR' : ∀ F ∈ R', F ⊆ s.image pt) (hf : IsDiagonalFlip R R') :
    ∃ q, Filling.IsFlip v (R.image (indices s pt)) (R'.image (indices s pt)) q := by
  obtain ⟨a, b, c, d, w, S, hnd, hw, ha, hb, hc, hd, rfl, rfl, hdisj, -⟩ := hf
  have habc := hR {a, b, c} (by simp)
  have hacd := hR {a, c, d} (by simp)
  simp only [insert_subset_iff, singleton_subset_iff, mem_image] at habc hacd
  obtain ⟨⟨ia, hia, rfl⟩, ⟨ib, hib, rfl⟩, ⟨ic, hic, rfl⟩⟩ := habc
  obtain ⟨-, -, ⟨id', hid, rfl⟩⟩ := hacd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd, -⟩ := hnd
  have hidx : ∀ {x y z : ι}, x ∈ s → y ∈ s → z ∈ s →
      indices s pt {pt x, pt y, pt z} = {x, y, z} := fun {x y z} hx hy hz => by
    ext i
    simp only [indices, mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hi, e | e | e⟩
      · exact Or.inl (hC.injOn (hs hi) (hs hx) e)
      · exact Or.inr (Or.inl (hC.injOn (hs hi) (hs hy) e))
      · exact Or.inr (Or.inr (hC.injOn (hs hi) (hs hz) e))
    · rintro (rfl | rfl | rfl) <;> simp [*]
  have eold : Filling.oldPair ![ia, ib, ic, id'] =
      ({{pt ia, pt ib, pt ic}, {pt ia, pt ic, pt id'}} : Finset (Finset E)).image
        (indices s pt) := by
    rw [image_insert, image_singleton, hidx hia hib hic, hidx hia hic hid]
    rfl
  have enew : Filling.newPair ![ia, ib, ic, id'] =
      ({{pt ib, pt ic, pt id'}, {pt ia, pt ib, pt id'}} : Finset (Finset E)).image
        (indices s pt) := by
    rw [image_insert, image_singleton, hidx hib hic hid, hidx hia hib hid, pair_comm]
    rfl
  refine ⟨![ia, ib, ic, id'], ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · rw [eold, image_union]
    exact subset_union_right
  · rw [eold, enew, image_union, image_union]
    congr 1
    refine (union_sdiff_cancel_right (disjoint_left.2 fun G hG hG' => ?_)).symm
    obtain ⟨F, hF, rfl⟩ := mem_image.1 hG
    obtain ⟨F', hF', e⟩ := mem_image.1 hG'
    have := congrArg (fun G => G.image pt) e
    simp only [image_indices (hR F (mem_union_left _ hF)),
      image_indices (hR F' (mem_union_right _ hF'))] at this
    exact disjoint_left.1 hdisj hF (this ▸ hF')
  · set ca := w (pt ia) / τ (v ia)
    set cb := w (pt ib) / τ (v ib)
    set cc := w (pt ic) / τ (v ic)
    set cd := w (pt id') / τ (v id')
    have pa : 0 < ca := div_pos ha (hC.pos _ (hs hia))
    have pb : cb < 0 := div_neg_of_neg_of_pos hb (hC.pos _ (hs hib))
    have pc : 0 < cc := div_pos hc (hC.pos _ (hs hic))
    have pd : cd < 0 := div_neg_of_neg_of_pos hd (hC.pos _ (hs hid))
    have hz : ca • v ia + cb • v ib + cc • v ic + cd • v id' = 0 := by
      refine hC.injective ?_
      have e : ∀ {i : ι}, i ∈ s →
          τ.prod π ((w (pt i) / τ (v i)) • v i) = (w (pt i), w (pt i) • pt i) := fun {i} hi => by
        simp [hC.proj i (hs hi), smul_smul, (hC.pos i (hs hi)).ne']
      simp only [map_add, map_zero, ca, cb, cc, cd, e hia, e hib, e hic, e hid, Prod.mk_add_mk]
      have h1 := hw.2.1
      have h2 := hw.2.2
      rw [sum_insert (by simp [hab, hac, had]), sum_insert (by simp [hbc, hbd]),
        sum_insert (by simp [hcd]), sum_singleton] at h1 h2
      exact Prod.ext (by rw [← add_assoc, ← add_assoc] at h1; exact h1)
        (by rw [← add_assoc, ← add_assoc] at h2; exact h2)
    refine ⟨-ca / cd, cb / cd, -cc / cd, div_pos_of_neg_of_neg (neg_neg_iff_pos.2 pa) pd,
      div_pos_of_neg_of_neg pb pd, div_pos_of_neg_of_neg (neg_neg_iff_pos.2 pc) pd, ?_⟩
    have : cd • v id' = -(ca • v ia + cb • v ib + cc • v ic) := eq_neg_of_add_eq_zero_right hz
    show v id' = (-ca / cd) • v ia - (cb / cd) • v ib + (-cc / cd) • v ic
    rw [← inv_smul_smul₀ pd.ne (v id'), this]
    simp only [smul_neg, smul_add, smul_smul, div_eq_inv_mul, mul_neg, neg_smul]
    abel

/-- **Two regular triangulations of a polygon are joined by flips of triangulated cones.** -/
theorem exists_flip_chain (hA : IsConvexPosition (s.image pt))
    (hn : ∀ G, IsBasisIn (s.image pt) G → G.card = 3) (hh : IsSimplicial (s.image pt) h)
    (hh' : IsSimplicial (s.image pt) h') :
    Relation.ReflTransGen
      (fun T T' => Filling.IsConeTriangulation v s T ∧ Filling.IsConeTriangulation v s T' ∧
        ∃ q, Filling.IsFlip v T T' q)
      (coneSimplices s pt h) (coneSimplices s pt h') := by
  suffices key : ∀ R R', Relation.ReflTransGen (IsRegularStep (s.image pt)) R R' →
      Relation.ReflTransGen
        (fun T T' => Filling.IsConeTriangulation v s T ∧ Filling.IsConeTriangulation v s T' ∧
          ∃ q, Filling.IsFlip v T T' q) (R.image (indices s pt)) (R'.image (indices s pt)) from
    key _ _ (reflTransGen_isRegularStep hh hh')
  intro R R' hchain
  induction hchain with
  | refl => exact Relation.ReflTransGen.refl
  | @tail R₁ R₂ _ hstep ih =>
    rcases hstep.eq_or_diagonalFlip hA hn with rfl | hflip
    · exact ih
    obtain ⟨-, ⟨h₁, hh₁, rfl⟩, h₂, hh₂, rfl⟩ := hstep
    exact ih.tail ⟨hC.isConeTriangulation hs hh₁, hC.isConeTriangulation hs hh₂,
      hC.isFlip_of_diagonalFlip hs (fun F hF => (hh₁.mem_simplices.1 hF).subset)
        (fun F hF => (hh₂.mem_simplices.1 hF).subset) hflip⟩

end SpineCalculus.Regular.IsConeOver

end
