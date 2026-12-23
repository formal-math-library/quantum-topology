/-
Barycentric weights exact over a base.
-/
import Canon.Lemmas.SpineCalculus.Carried.CellwiseIsotopy
import Canon.QuantumHyperbolic.StateSum.Proofs.LinkedWeights
import Canon.QuantumHyperbolic.StateSum.Proofs.StellarWeights

/-!
# Weights exact over a base

Weights are exact over base weights for carriers of their vertices when the carrier of a point in
the base is the union of the carriers of the vertices of its own carrier: every closed simplex of
the base is then a union of closed simplices. Two exact weights with the same simplices and
carriers differ by a homeomorphism which keeps every closed simplex of the base, and so by an
isotopy which keeps all of them.

## Main definitions

* `SpineCalculus.IsExactOver`: exactness over a base.

## Main results

* `SpineCalculus.exists_isotopy_of_isExactOver`: exact weights with the same simplices are
  isotopic keeping the closed simplices of the base.
-/

noncomputable section

open Set Manifold3
open scoped unitInterval

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {U V : Type*}

/-- A vertex of the base is in the carrier of a point exactly when it is in the carrier of one of
the vertices at which the point has positive weight. -/
def IsExactOver (W : Weights M U) (B : Weights M V) (car : U → Finset V) : Prop :=
  ∀ p v, v ∈ B.carrier p ↔ ∃ x ∈ W.carrier p, v ∈ car x

/-- Points with the same weights have the same carriers. -/
theorem carrier_eq_of_weight {W W' : Weights M U} {p q : M}
    (h : ∀ v, W.weight v p = W'.weight v q) : W.carrier p = W'.carrier q :=
  Finset.ext fun v => by rw [W.mem_carrier, W'.mem_carrier, h v]

/-- The weights of a point are supported in its carrier. -/
theorem indicator_carrier (W : Weights M U) (p : M) (v : U) :
    (↑(W.carrier p) : Set U).indicator (fun u => W.weight u p) v = W.weight v p := by
  by_cases hv : v ∈ W.carrier p
  · exact indicator_of_mem (Finset.mem_coe.2 hv) _
  · rw [indicator_of_notMem (mt Finset.mem_coe.1 hv), Weights.weight_eq_zero hv]

/-- A simplex is the carrier of a point. -/
theorem exists_carrier_eq (W : Weights M U) {s : Finset U} (hs : s ∈ W.faces) :
    ∃ p, W.carrier p = s := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast (W.nonempty s hs).card_pos
  obtain ⟨p, hp⟩ := W.exists_point s hs (fun _ => (s.card : ℝ)⁻¹) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne'])
  refine ⟨p, Finset.ext fun v => ?_⟩
  by_cases hv : v ∈ s <;> simp [W.mem_carrier, hp v, hv, hc]

/-- A space with finitely many simplices is compact. -/
theorem compactSpace_of_finite (W : Weights M U) (hW : W.faces.Finite) : CompactSpace M :=
  ⟨(eq_univ_of_forall fun p => mem_iUnion₂.2
    ⟨W.carrier p, W.carrier_mem p, fun _ h => h⟩ : ⋃ s ∈ W.faces, W.closedFace s = univ) ▸
      hW.isCompact_biUnion W.isCompact_face⟩

/-- On a compact space the weights are an embedding. -/
theorem isEmbedding_weight [CompactSpace M] (W : Weights M U) :
    Topology.IsEmbedding fun p v => W.weight v p :=
  ((continuous_pi fun v => W.continuous_weight v).isClosedEmbedding
    fun p q h => W.eq_of_weight p q fun v => congrFun h v).isEmbedding

/-- Weights with the same simplices on a compact Hausdorff space differ by a homeomorphism. -/
theorem exists_homeomorph_of_faces_eq [CompactSpace M] [T2Space M] (W W' : Weights M U)
    (h : W.faces = W'.faces) :
    ∃ e : M ≃ₜ M, ∀ v p, W'.weight v (e p) = W.weight v p := by
  have key : ∀ (W W' : Weights M U), W.faces = W'.faces →
      ∀ p, ∃ q, ∀ v, W'.weight v q = W.weight v p := fun W W' h p => by
    obtain ⟨q, hq⟩ := W'.exists_point (W.carrier p) (h ▸ W.carrier_mem p) (fun u => W.weight u p)
      (fun u _ => W.weight_nonneg u p) (W.sum_carrier p)
    exact ⟨q, fun v => (hq v).trans (indicator_carrier W p v)⟩
  choose f hf using key W W' h
  choose g hg using key W' W h.symm
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f :=
    { toFun := f
      invFun := g
      left_inv := fun p => W.eq_of_weight _ _ fun v => (hg _ v).trans (hf p v)
      right_inv := fun q => W'.eq_of_weight _ _ fun v => (hf _ v).trans (hg q v) })
    ((isEmbedding_weight W').continuous_iff.2 ?_), fun v p => hf p v⟩
  exact continuous_pi fun v => (W.continuous_weight v).congr fun p => (hf p v).symm

/-- A closed simplex is an embedded standard simplex, with the weights at its vertices as
coordinates. -/
theorem exists_cellMap [CompactSpace M] (B : Weights M V) {s : Finset V} (hs : s ∈ B.faces) :
    ∃ (g : stdSimplex ℝ (Fin (s.card - 1 + 1)) → M) (u : Fin (s.card - 1 + 1) → V),
      Continuous g ∧ Function.Injective g ∧ range g = B.closedFace s ∧ (∀ a, u a ∈ s) ∧
      (∀ v ∈ s, ∃ a, u a = v) ∧
      ∀ x a, B.weight (u a) (g x) = (x : Fin (s.card - 1 + 1) → ℝ) a := by
  classical
  have hcard : Fintype.card s = s.card - 1 + 1 := by
    have := (B.nonempty s hs).card_pos
    rw [Fintype.card_coe]
    omega
  let e : s ≃ Fin (s.card - 1 + 1) := Fintype.equivFinOfCardEq hcard
  let w : (Fin (s.card - 1 + 1) → ℝ) → V → ℝ := fun x v =>
    if hv : v ∈ s then x (e ⟨v, hv⟩) else 0
  have hsum : ∀ x : Fin (s.card - 1 + 1) → ℝ, ∑ v ∈ s, w x v = ∑ a, x a := fun x => by
    rw [← Finset.sum_coe_sort]
    exact Fintype.sum_equiv e _ _ fun v => by simp [w]
  have hpt : ∀ x : stdSimplex ℝ (Fin (s.card - 1 + 1)), ∃ p, ∀ v, B.weight v p = w x.1 v := by
    intro x
    obtain ⟨p, hp⟩ := B.exists_point s hs (w x.1)
      (fun v hv => by simpa [w, hv] using x.2.1 (e ⟨v, hv⟩)) ((hsum _).trans x.2.2)
    refine ⟨p, fun v => (hp v).trans ?_⟩
    by_cases hv : v ∈ s <;> simp [w, hv]
  choose g hg using hpt
  have hu : ∀ x a, B.weight (e.symm a : V) (g x) = x.1 a := fun x a => by
    simp [hg, w]
  refine ⟨g, fun a => e.symm a, (isEmbedding_weight B).continuous_iff.2 ?_, fun x y h => ?_, ?_,
    fun a => (e.symm a).2, fun v hv => ⟨e ⟨v, hv⟩, by simp⟩, hu⟩
  · refine continuous_pi fun v => ?_
    by_cases hv : v ∈ s
    · exact ((continuous_apply (e ⟨v, hv⟩)).comp continuous_subtype_val).congr fun x =>
        ((hg x v).trans (dif_pos hv)).symm
    · exact (continuous_const (y := (0 : ℝ))).congr fun x => ((hg x v).trans (dif_neg hv)).symm
  · exact Subtype.ext (funext fun a => by rw [← hu x a, ← hu y a, h])
  · ext p
    constructor
    · rintro ⟨x, rfl⟩ v hv
      by_contra hvs
      exact (B.mem_carrier.1 hv).ne' ((hg x v).trans (dif_neg hvs))
    · intro hp
      refine ⟨⟨fun a => B.weight (e.symm a : V) p, fun a => B.weight_nonneg _ _, ?_⟩, ?_⟩
      · rw [← Fintype.sum_equiv e (fun v : s => B.weight v p) _ fun v => by simp,
          Finset.sum_coe_sort s fun v => B.weight v p]
        exact Weights.sum_eq_one hp
      · refine B.eq_of_weight _ _ fun v => ?_
        rw [hg]
        by_cases hv : v ∈ s
        · simp [w, hv]
        · simp [w, hv, Weights.weight_eq_zero fun h => hv (hp h)]

/-- A homeomorphism that keeps the carriers in finite weights is isotopic to the identity
keeping every closed simplex. -/
theorem exists_isotopy_of_carrier_eq [T2Space M] (B : Weights M V) (hB : B.faces.Finite)
    (h : M ≃ₜ M) (hh : ∀ p, B.carrier (h p) = B.carrier p) :
    ∃ H : I → M ≃ₜ M, Continuous (fun q : I × M => H q.1 q.2) ∧ H 0 = Homeomorph.refl M ∧
      H 1 = h ∧ ∀ t s, s ∈ B.faces → H t '' B.closedFace s = B.closedFace s := by
  classical
  have := compactSpace_of_finite B hB
  have := hB.to_subtype
  choose g u hgc hgi hgr hus hsu hgw using fun s : B.faces => exists_cellMap B s.2
  refine (exists_isotopy_of_forall_cell (fun s : B.faces => s.1.card - 1) g hgc hgi
    (eq_univ_of_forall fun p => mem_iUnion.2 ⟨⟨_, B.carrier_mem p⟩,
      (hgr ⟨_, B.carrier_mem p⟩).symm.subset fun v hv => hv⟩) ?_ ?_ h fun s => ?_).elim
    fun H ⟨hc, h0, h1, hH⟩ => ⟨H, hc, h0, h1, fun t s hs => by
      simpa only [hgr] using hH t ⟨s, hs⟩⟩
  · rintro ⟨s, hs⟩ x ⟨a, ha⟩
    set y := g ⟨s, hs⟩ x
    have hys : B.carrier y ⊆ s := (hgr ⟨s, hs⟩).subset (mem_range_self x)
    have hua : u ⟨s, hs⟩ a ∉ B.carrier y := fun hm => by
      have := B.mem_carrier.1 hm
      rw [hgw, ha] at this
      exact lt_irrefl _ this
    refine ⟨⟨_, B.carrier_mem y⟩, ?_, (hgr _).symm.subset fun v hv => hv, ?_⟩
    · have hlt : (B.carrier y).card < s.card := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.2 ⟨hys, fun he => hua (he.symm ▸ hus _ a)⟩)
      have := (B.carrier_nonempty y).card_pos
      show (B.carrier y).card - 1 < s.card - 1
      omega
    · rw [hgr, hgr]
      exact fun p hp => Finset.Subset.trans hp hys
  · rintro ⟨s, hs⟩ ⟨r, hr⟩ hne hle
    rw [hgr, hgr]
    rintro p ⟨hps, hpr⟩
    obtain ⟨x, rfl⟩ := (hgr ⟨s, hs⟩).symm.subset hps
    refine ⟨x, ?_, rfl⟩
    obtain ⟨v, hvs, hvr⟩ : ∃ v ∈ s, v ∉ r := by
      by_contra! hsub
      have hle' : r.card - 1 ≤ s.card - 1 := hle
      refine hne (Subtype.ext (Finset.eq_of_subset_of_card_le hsub ?_).symm)
      have := (B.nonempty s hs).card_pos
      omega
    obtain ⟨a, rfl⟩ := hsu ⟨s, hs⟩ v hvs
    exact ⟨a, (hgw _ x a).symm.trans (Weights.weight_eq_zero fun h' => hvr (hpr h'))⟩
  · rw [hgr, h.image_eq_preimage_symm]
    ext p
    rw [mem_preimage, Weights.mem_closedFace, Weights.mem_closedFace,
      ← hh (h.symm p), h.apply_symm_apply]

/-- **Exact weights with the same simplices are isotopic keeping the base.** -/
theorem exists_isotopy_of_isExactOver [T2Space M] {W W' : Weights M U} {B : Weights M V}
    {car : U → Finset V} (hB : B.faces.Finite) (hW : IsExactOver W B car)
    (hW' : IsExactOver W' B car) (hf : W.faces = W'.faces) :
    ∃ H : I → M ≃ₜ M, Continuous (fun q : I × M => H q.1 q.2) ∧ H 0 = Homeomorph.refl M ∧
      (∀ x p, W'.weight x (H 1 p) = W.weight x p) ∧
      ∀ t s, s ∈ B.faces → H t '' B.closedFace s = B.closedFace s := by
  have := compactSpace_of_finite B hB
  obtain ⟨e, he⟩ := exists_homeomorph_of_faces_eq W W' hf
  obtain ⟨H, hc, h0, h1, hH⟩ := exists_isotopy_of_carrier_eq B hB e fun p => Finset.ext fun v => by
    rw [hW' (e p) v, hW p v, carrier_eq_of_weight fun x => he x p]
  exact ⟨H, hc, h0, fun x p => h1 ▸ he x p, hH⟩

/-- Starring an edge at a vertex carried by the union of the carriers of its ends keeps
exactness. -/
theorem isExactOver_stellar_iff [DecidableEq U] [DecidableEq V] {W : Weights M U}
    {B : Weights M V} {car : U → Finset V} {a w c : U} (haw : a ≠ w) (hca : c ≠ a) (hcw : c ≠ w)
    (he : {a, w} ∈ W.faces) (hc : {c} ∉ W.faces) (hcar : car c = car a ∪ car w) :
    IsExactOver (W.stellar haw hca hcw he hc) B car ↔ IsExactOver W B car := by
  have key : ∀ p v, (∃ x ∈ W.stellarCarrier a w c p, v ∈ car x) ↔
      ∃ x ∈ W.carrier p, v ∈ car x := by
    intro p v
    constructor
    · rintro ⟨x, hx, hv⟩
      rcases eq_or_ne x c with rfl | hxc
      · have hpos := Weights.mem_stellarCarrier.1 hx
        rw [Weights.stellarWeight_self hca hcw hc] at hpos
        obtain ⟨ha, hw⟩ := (Weights.stellarMass_cases a w p).resolve_left fun h => by
          rw [h, mul_zero] at hpos
          exact lt_irrefl _ hpos
        rw [hcar, Finset.mem_union] at hv
        exact hv.elim (fun h => ⟨a, ha, h⟩) fun h => ⟨w, hw, h⟩
      · exact ⟨x, W.mem_carrier.2 ((Weights.mem_stellarCarrier.1 hx).trans_le
          (Weights.stellarWeight_le hxc)), hv⟩
    · rintro ⟨x, hx, hv⟩
      by_cases hxn : x ∈ W.stellarCarrier a w c p
      · exact ⟨x, hxn, hv⟩
      have hm : 0 < W.stellarMass a w p := by
        refine lt_of_le_of_ne (W.stellarMass_nonneg a w p) fun h => hxn ?_
        rwa [Weights.stellarCarrier_eq h.symm]
      refine ⟨c, Weights.mem_stellarCarrier.2
        (by rw [Weights.stellarWeight_self hca hcw hc]; linarith), ?_⟩
      have hxaw : x = a ∨ x = w := by
        by_contra! hxaw
        refine hxn (Weights.mem_stellarCarrier.2 ?_)
        have hxc : x ≠ c := fun h => Weights.notMem_face hc (W.carrier_mem p) (h ▸ hx)
        rw [Weights.stellarWeight, Weights.stellarShift_of_ne hxc hxaw.1 hxaw.2, mul_zero,
          add_zero]
        exact W.mem_carrier.1 hx
      rw [hcar, Finset.mem_union]
      exact hxaw.elim (fun h => .inl (h ▸ hv)) fun h => .inr (h ▸ hv)
  exact forall₂_congr fun p v => iff_congr Iff.rfl (key p v)

/-- Renaming the vertices keeps exactness. -/
theorem IsExactOver.relabel {U' : Type*} [DecidableEq U'] {W : Weights M U} {B : Weights M V}
    {car : U → Finset V} {car' : U' → Finset V} (h : IsExactOver W B car) (f : U → U')
    (g : U' → U) (hgf : ∀ s ∈ W.faces, ∀ v ∈ s, g (f v) = v)
    (hcar : ∀ x, {x} ∈ W.faces → car' (f x) = car x) :
    IsExactOver (W.relabel f g hgf) B car' := by
  intro p v
  rw [h p v]
  refine ⟨fun ⟨x, hx, hv⟩ => ⟨f x, Finset.mem_image_of_mem f hx, ?_⟩, ?_⟩
  · rwa [hcar x (W.mono _ (W.carrier_mem p) _ (Finset.singleton_subset_iff.2 hx)
      (Finset.singleton_nonempty x))]
  · rintro ⟨_, hy, hv⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨x, hx, by rwa [hcar x (W.mono _ (W.carrier_mem p) _
      (Finset.singleton_subset_iff.2 hx) (Finset.singleton_nonempty x))] at hv⟩

end SpineCalculus

end
