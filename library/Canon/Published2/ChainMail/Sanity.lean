import Canon.Lemmas.Knot.PushoffLinkingNumber
import Canon.Lemmas.Links2.ChainMail.Bipyramid
import Canon.Lemmas.Links2.ChainMail.Height
import Canon.Lemmas.Links2.ChainMail.Linking
import Canon.Published2.ChainMail

/-!
# Tests for chain-mail links

* The height of a barycentre is one for vertices and edges and zero for larger simplices
  (`height_barycentre`).
* The disc bounded by the meridian of a triangle meets the attaching curves in exactly three points
  (`ncard_disc_inter_attachingCurves`).
* A chain-mail link has a component for each interior edge and each interior triangle. Those of the
  triangles have framing zero, are pairwise unlinked, and are unlinked with those of the edges of
  other triangles (`exists_equiv_of_isChainMail`).
* Two tetrahedra with a common triangle: the unknot with framing zero is a chain-mail link, and with
  no other framing (`isChainMail_bipyramid_iff`).
-/

namespace ChainMailSanity

open AbstractSimplicialComplex Published2.BarycentricSubdivision Published2.ChainMail
  Published2.Pseudomanifold Set
open scoped Manifold

noncomputable section

variable {V : Type*} [Fintype V] {K : AbstractSimplicialComplex V} {e f : Finset V}

/-- The height of the barycentre of a face is one for vertices and edges and zero for larger
faces. -/
theorem height_barycentre [DecidableEq V] {s : Finset V} (hs : s ∈ K.faces) (x : K.stdRealization)
    (hx : ∀ v, x.1 v = if v ∈ s then (s.card : ℝ)⁻¹ else 0) :
    height K x = if s.card ≤ 2 then 1 else 0 := by
  have hsupp : (Finsupp.single s (1 : ℝ)).support = {s} :=
    Finsupp.support_single s one_ne_zero
  have h : IsCoordinates K.toPreAbstractSimplicialComplex (Finsupp.equivFunOnFinite.symm x.1)
      (Finsupp.single s 1) := by
    refine isCoordinates_of_apply_eq ?_ (fun t => ?_) ?_ fun v => ?_
    · rw [hsupp]
      exact ⟨Finset.singleton_nonempty s, by simpa using hs, by simp⟩
    · rw [Finsupp.single_apply]
      split_ifs <;> norm_num
    · simp
    · rw [hsupp, hx, Finset.sum_filter, Finset.sum_singleton]
      simp
  rw [height_of_isCoordinates h]
  simp [Finsupp.single_apply, Finset.sum_ite_eq]

/-- The meridian of a triangle consists of its points whose least coordinate is `2 / 15`. -/
theorem mem_meridian_iff (hf : f.card = 3) (x : K.stdRealization) :
    x ∈ meridian K f ↔ x.1 ∈ closedFace f ∧ ⨅ v : f, x.1 v = 2 / 15 := by
  refine and_congr_right fun hx => ?_
  rw [height_of_mem_closedFace hf hx]
  constructor <;> intro h <;> linarith

/-- The attaching curve of an edge meets a triangle only if this contains the edge, and then in one
point. -/
theorem mem_attachingCurve_iff [DecidableEq V] (he : e.card = 2) (hf : f.card = 3)
    (hfK : f ∈ K.faces) (x : K.stdRealization) (hx : x.1 ∈ closedFace f) :
    x ∈ attachingCurve K e ↔
      e ⊆ f ∧ ∀ v ∈ f, x.1 v = if v ∈ e then 5 / 12 else 1 / 6 := by
  have hef : e ≠ f := by rintro rfl; omega
  constructor
  · rintro ⟨hsub, hheight⟩
    obtain ⟨c, h⟩ := exists_isCoordinates x
    have hs : ∀ s, c s ≠ 0 → e ⊆ s ∧ s ⊆ f := fun s hs =>
      ⟨by_contra fun h' => hs ((h.coordinate_eq s).symm.trans (hsub s h')),
        subset_of_mem_closedFace h hx hs⟩
    have h0 : ∀ s, s ≠ e ∧ s ≠ f → c s = 0 := fun s hne => by
      by_contra h'
      obtain ⟨h1, h2⟩ := hs s h'
      have h3 := Finset.card_lt_card (h1.ssubset_of_ne hne.1.symm)
      have h4 := Finset.card_lt_card (h2.ssubset_of_ne hne.2)
      omega
    have hcf : c f = 1 / 2 := by
      have := height_eq_one_sub_weight h hf hx
      linarith
    have hce : c e = 1 / 2 := by
      have h1 := h.sum_eq_one
      rw [Finset.sum_eq_add e f hef (fun s _ => h0 s) (fun h => Finsupp.notMem_support_iff.1 h)
        (fun h => Finsupp.notMem_support_iff.1 h)] at h1
      linarith
    refine ⟨(hs f (by rw [hcf]; norm_num)).1, fun v hv => ?_⟩
    have h1 := h.apply_eq v
    rw [Finsupp.equivFunOnFinite_symm_apply_apply, Finset.sum_filter, Finset.sum_eq_add e f hef
      (fun s _ hs => by simp [h0 s hs]) (fun h => by simp [Finsupp.notMem_support_iff.1 h])
        (fun h => by simp [Finsupp.notMem_support_iff.1 h]), hce, hcf, he, hf, if_pos hv] at h1
    rw [h1]
    split_ifs <;> norm_num
  · rintro ⟨hsub, hval⟩
    set c : Finset V →₀ ℝ := Finsupp.single e (1 / 2) + Finsupp.single f (1 / 2) with hc
    have hce : c e = 1 / 2 := by simp [hc, hef]
    have hcf : c f = 1 / 2 := by simp [hc, hef.symm]
    have h0 : ∀ s, s ≠ e ∧ s ≠ f → c s = 0 := fun s hs => by
      simp [hc, hs.1.symm, hs.2.symm]
    have hsupp : c.support = {e, f} := by
      ext s
      rw [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro h
        by_contra h'
        exact h (h0 s (not_or.1 h'))
      · rintro (rfl | rfl)
        · rw [hce]; norm_num
        · rw [hcf]; norm_num
    have h : IsCoordinates K.toPreAbstractSimplicialComplex (Finsupp.equivFunOnFinite.symm x.1)
        c := by
      refine isCoordinates_of_apply_eq ?_ (fun s => ?_) ?_ fun v => ?_
      · rw [hsupp]
        refine ⟨⟨e, by simp⟩, ?_, ?_⟩
        · intro s hs
          rcases Finset.mem_insert.1 hs with rfl | hs
          · exact (K.isRelLowerSet_faces hfK).2 hsub (Finset.card_pos.1 (by omega))
          · exact Finset.mem_singleton.1 hs ▸ hfK
        · rw [Finset.coe_pair]
          exact IsChain.pair hsub
      · by_cases hse : s = e
        · rw [hse, hce]; norm_num
        · by_cases hsf : s = f
          · rw [hsf, hcf]; norm_num
          · exact (h0 s ⟨hse, hsf⟩).ge
      · rw [hsupp, Finset.sum_pair hef, hce, hcf]; norm_num
      · rw [hsupp, Finset.sum_filter, Finset.sum_pair hef, hce, hcf, he, hf]
        by_cases hv : v ∈ f
        · rw [hval v hv, if_pos hv]
          split_ifs <;> norm_num
        · rw [hx.2 v hv, if_neg hv, if_neg fun h => hv (hsub h), add_zero]
    refine ⟨fun s hs => ?_, ?_⟩
    · rw [h.coordinate_eq, h0 s ⟨?_, ?_⟩]
      · rintro rfl; exact hs subset_rfl
      · rintro rfl; exact hs hsub
    · rw [height_eq_one_sub_weight h hf hx, hcf]; norm_num

/-- The disc in a triangle that is bounded by its meridian meets the attaching curves in exactly
three points. -/
theorem ncard_disc_inter_attachingCurves [DecidableEq V] (hf : f.card = 3) (hfK : f ∈ K.faces) :
    {x : K.stdRealization | x.1 ∈ closedFace f ∧ height K x ≤ 3 / 5 ∧
      ∃ e ∈ K.faces, e.card = 2 ∧ x ∈ attachingCurve K e}.ncard = 3 := by
  have hp : ∀ e ∈ f.powersetCard 2, ∃ x : K.stdRealization, x.1 ∈ closedFace f ∧
      ∀ v ∈ f, x.1 v = if v ∈ e then 5 / 12 else 1 / 6 := by
    intro e he
    obtain ⟨hef, he2⟩ := Finset.mem_powersetCard.1 he
    have hmem : (fun v => if v ∈ e then 5 / 12 else if v ∈ f then (1 / 6 : ℝ) else 0) ∈
        closedFace f := by
      refine ⟨⟨fun v => ?_, ?_⟩, fun v hv => ?_⟩
      · dsimp only
        split_ifs <;> norm_num
      · rw [← Finset.sum_subset (Finset.subset_univ f) fun v _ hv => by
          rw [if_neg fun h => hv (hef h), if_neg hv], ← Finset.sum_sdiff hef,
          Finset.sum_congr rfl fun v hv => if_pos hv, Finset.sum_const, he2,
          Finset.sum_congr rfl fun v hv => (if_neg (Finset.mem_sdiff.1 hv).2).trans
            (if_pos (Finset.mem_sdiff.1 hv).1), Finset.sum_const,
          Finset.card_sdiff_of_subset hef, hf, he2]
        norm_num
      · dsimp only
        rw [if_neg fun h => hv (hef h), if_neg hv]
    refine ⟨⟨_, mem_iUnion₂.2 ⟨f, hfK, hmem⟩⟩, hmem, fun v hv => ?_⟩
    simp [hv]
  choose p hpf hpv using hp
  rw [← Set.ncard_congr (s := (f.powersetCard 2 : Set (Finset V))) p, Set.ncard_coe_finset,
    Finset.card_powersetCard, hf]
  · rfl
  · intro e he
    obtain ⟨hef, he2⟩ := Finset.mem_powersetCard.1 he
    have h := (mem_attachingCurve_iff he2 hf hfK _ (hpf e he)).2 ⟨hef, hpv e he⟩
    exact ⟨hpf e he, by rw [h.2]; norm_num, e,
      (K.isRelLowerSet_faces hfK).2 hef (Finset.card_pos.1 (by omega)), he2, h⟩
  · intro e e' he he' h
    have hsub : ∀ e e' (he : e ∈ f.powersetCard 2) (he' : e' ∈ f.powersetCard 2),
        p e he = p e' he' → e ⊆ e' := fun e e' he he' h v hv => by
      have hvf := (Finset.mem_powersetCard.1 he).1 hv
      have h1 := hpv e he v hvf
      rw [h, hpv e' he' v hvf, if_pos hv] at h1
      by_contra hv'
      rw [if_neg hv'] at h1
      norm_num at h1
    exact (hsub e e' he he' h).antisymm (hsub e' e he' he h.symm)
  · rintro x ⟨hx, -, e, -, he2, hxe⟩
    obtain ⟨hef, hval⟩ := (mem_attachingCurve_iff he2 hf hfK x hx).1 hxe
    have he := Finset.mem_powersetCard.2 ⟨hef, he2⟩
    refine ⟨e, he, Subtype.ext (funext fun v => ?_)⟩
    by_cases hv : v ∈ f
    · rw [hpv e he v hv, hval v hv]
    · rw [(hpf e he).2 v hv, hx.2 v hv]

/-- The disc in a triangle below its meridian. -/
private theorem simplyConnectedSpace_disc (hf : f.card = 3) (hfK : f ∈ K.faces) :
    SimplyConnectedSpace
      {x : K.stdRealization | x.1 ∈ closedFace f ∧ height K x ≤ 3 / 5} := by
  have hmem : ∀ x ∈ closedFace f, x ∈ K.stdRealization := fun x hx => mem_iUnion₂.2 ⟨f, hfK, hx⟩
  have hconv : Convex ℝ {x : V → ℝ | x ∈ closedFace f ∧ ∀ v ∈ f, 2 / 15 ≤ x v} := by
    rintro x ⟨⟨hx1, hx2⟩, hx3⟩ y ⟨⟨hy1, hy2⟩, hy3⟩ a b ha hb hab
    refine ⟨⟨convex_stdSimplex ℝ V hx1 hy1 ha hb hab, fun v hv => ?_⟩, fun v hv => ?_⟩
    · simp [hx2 v hv, hy2 v hv]
    · have h1 := mul_le_mul_of_nonneg_left (hx3 v hv) ha
      have h2 := mul_le_mul_of_nonneg_left (hy3 v hv) hb
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
  have hne : {x : V → ℝ | x ∈ closedFace f ∧ ∀ v ∈ f, 2 / 15 ≤ x v}.Nonempty := by
    classical
    refine ⟨fun v => if v ∈ f then 1 / 3 else 0, ⟨⟨fun v => ?_, ?_⟩, fun v hv => if_neg hv⟩,
      fun v hv => ?_⟩
    · dsimp only
      split_ifs <;> norm_num
    · simp [hf]
    · simp only [if_pos hv]
      norm_num
  have := hconv.contractibleSpace hne
  let e : {x : K.stdRealization | x.1 ∈ closedFace f ∧ height K x ≤ 3 / 5} ≃ₜ
      {x : V → ℝ | x ∈ closedFace f ∧ ∀ v ∈ f, 2 / 15 ≤ x v} :=
    { toFun := fun x => ⟨x.1.1, x.2.1, fun v hv => by
        have := (height_le_iff_of_mem_closedFace hf x.2.1).1 x.2.2 v hv
        linarith⟩
      invFun := fun x => ⟨⟨x.1, hmem _ x.2.1⟩, x.2.1,
        (height_le_iff_of_mem_closedFace hf x.2.1).2 fun v hv => by
          linarith [x.2.2 v hv]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have := e.contractibleSpace
  infer_instance

/-- A chain-mail link has one component for each interior edge and one for each interior triangle.
The components of the triangles have framing zero and are pairwise unlinked, and they are unlinked
with the components of the edges of other triangles. -/
theorem exists_equiv_of_isChainMail {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (H : IsChainMail K L) :
    ∃ σ : {e ∈ interiorSimplices K.toPreAbstractSimplicialComplex 3 | e.card = 2} ⊕
        {f ∈ interiorSimplices K.toPreAbstractSimplicialComplex 3 | f.card = 3} ≃ Fin n, ∀ f,
      L.framing (σ (Sum.inr f)) = 0 ∧
      (∀ g, L.toLink.linkingNumber (σ (Sum.inr g)) (σ (Sum.inr f)) = 0) ∧
      ∀ e, ¬ e.1 ⊆ f.1 → L.toLink.linkingNumber (σ (Sum.inl e)) (σ (Sum.inr f)) = 0 := by
  classical
  obtain ⟨c, h, σ, T, hh, H⟩ := H
  refine ⟨σ, fun f => ?_⟩
  have hf : f.1 ∈ K.faces := f.2.1.1
  obtain ⟨y₀, hy₀, -⟩ := (H (Sum.inr f)).2.1 ▸ mem_range_self (f := L.toLink (σ (Sum.inr f))) 0
  let D : Set K.stdRealization := {x | x.1 ∈ closedFace f.1 ∧ height K x ≤ 3 / 5}
  have hD : SimplyConnectedSpace D := simplyConnectedSpace_disc f.2.2 hf
  have hc : ∀ x ∈ D, height K x ≤ c := fun x hx =>
    (hx.2.trans hy₀.2.ge).trans ((H (Sum.inr f)).1 y₀ hy₀).le
  let g : D → EuclideanSpace ℝ (Fin 3) := fun x => h ⟨x, hc x x.2⟩
  have hg : Topology.IsEmbedding g := hh.comp (Topology.IsEmbedding.inclusion hc)
  have hk : range (L.toLink (σ (Sum.inr f))) ⊆ range g := by
    rw [(H (Sum.inr f)).2.1]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx.1, hx.2.le⟩, rfl⟩
  have hdisj : ∀ (j : Fin n) (C : Set K.stdRealization), range (L.toLink j) = h '' {x | x.1 ∈ C} →
      Disjoint C D → L.toLink.linkingNumber j (σ (Sum.inr f)) = 0 := by
    intro j C hjC hCD
    refine Knot.Link.linkingNumber_eq_zero_of_isEmbedding hg _ hk ?_
    rw [hjC, disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ ⟨x, hx⟩
    have := hh.injective hx
    subst this
    exact disjoint_left.1 hCD hy x.2
  refine ⟨?_, fun g => ?_, fun e he => hdisj _ _ (H (Sum.inl e)).2.1 (disjoint_left.2
    fun x hx hx' => he ((mem_attachingCurve_iff e.2.2 f.2.2 hf x hx'.1).1 hx).1)⟩
  · rw [← (H (Sum.inr f)).2.2.2, Knot.Link.linkingNumber_symm]
    refine Knot.Link.linkingNumber_eq_zero_of_isEmbedding hg _ ?_ ?_
    · rintro _ ⟨t, rfl⟩
      rw [Knot.Tube.corePair_zero]
      exact hk (mem_range_self t)
    · rw [disjoint_left]
      rintro _ ⟨t, rfl⟩ ⟨x, hx⟩
      obtain ⟨y, ⟨z, hz, hyz⟩, hy⟩ := (H (Sum.inr f)).2.2.1 t 1 (by simp)
      have hxy : h ⟨x, hc x x.2⟩ = h y := by
        rw [hy, show h ⟨x, hc x x.2⟩ = _ from hx]
        simp [Knot.Tube.corePair]
      have hxy' := hh.injective hxy
      subst hxy'
      have hr : h ⟨x, hc x x.2⟩ ∈ range (L.toLink (σ (Sum.inr f))) := by
        rw [(H (Sum.inr f)).2.1]
        exact ⟨_, ⟨x.2.1, hyz.trans hz.2⟩, rfl⟩
      obtain ⟨s, hs⟩ := hr
      rw [← T.core, hy] at hs
      simpa using T.disc_eq_of_apply_eq hs
  · by_cases hgf : g = f
    · simp [hgf, Knot.Link.linkingNumber]
    · refine hdisj _ _ (H (Sum.inr g)).2.1 (disjoint_left.2 fun x hx hx' => hgf (Subtype.ext ?_))
      have hpos := (height_le_iff_of_mem_closedFace f.2.2 hx'.1).1 hx'.2
      refine (Finset.eq_of_subset_of_card_le (fun v hv => ?_) (g.2.2.trans f.2.2.symm).le).symm
      by_contra hvg
      have := hpos v hv
      rw [hx.1.2 v hvg] at this
      norm_num at this

/-- The least coordinate in a face. -/
private theorem iInf_eq_iff (hf : f.Nonempty) {x : V → ℝ} {a : ℝ} :
    ⨅ v : f, x v = a ↔ (∀ v ∈ f, a ≤ x v) ∧ ∃ v ∈ f, x v = a := by
  have := hf.to_subtype
  constructor
  · rintro rfl
    obtain ⟨v, hv⟩ := exists_eq_ciInf_of_finite (f := fun v : f => x v)
    exact ⟨fun v hv => ciInf_le (f := fun v : f => x v) (finite_range _).bddBelow ⟨v, hv⟩,
      v, v.2, hv⟩
  · rintro ⟨h, v, hv, rfl⟩
    exact le_antisymm (ciInf_le (f := fun v : f => x v) (finite_range _).bddBelow ⟨v, hv⟩)
      (le_ciInf fun v => h v v.2)

/-- The surface of the handlebody of the bipyramid, near the common triangle, is a cylinder. -/
private theorem exists_height_eq (φ : ℂ ≃ₜ ℂ) {z : ℂ} (hz : z ∈ frontier planeTriangle) {w : ℝ}
    (h0 : 0 ≤ w) (h1 : w ≤ 1 / 10) : ∃ x : bipyramid.stdRealization, height bipyramid x = 3 / 5 ∧
      (w = 0 → x.1 ∈ closedFace {0, 1, 2}) ∧
      toSpace φ x = !₂[(φ z).re, (φ z).im, 10 * w] := by
  obtain ⟨⟨h2, h3, h4⟩, h5⟩ := mem_frontier_planeTriangle_iff.1 hz
  let y : Fin 5 → ℝ := ![z.re + 1 / 3 - w / 3, z.im + 1 / 3 - w / 3,
    1 / 3 - z.re - z.im - w / 3, 0, w]
  have hmem : ∀ v ∈ ({0, 1, 2} : Finset (Fin 5)), 2 / 15 - w / 3 ≤ y v := by
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    refine ⟨?_, ?_, ?_⟩ <;> simp [y] <;> linarith
  have hy : y ∈ closedFace (insert 4 {0, 1, 2}) := by
    refine ⟨⟨fun v => ?_, ?_⟩, fun v hv => ?_⟩
    · fin_cases v
      · exact (by linarith : 0 ≤ 2 / 15 - w / 3).trans (hmem 0 (by decide))
      · exact (by linarith : 0 ≤ 2 / 15 - w / 3).trans (hmem 1 (by decide))
      · exact (by linarith : 0 ≤ 2 / 15 - w / 3).trans (hmem 2 (by decide))
      · exact le_rfl
      · exact h0
    · rw [Fin.sum_univ_five]
      simp [y]
      ring
    · obtain rfl : v = 3 := by revert v; decide
      rfl
  refine ⟨⟨y, mem_iUnion₂.2 ⟨_, ⟨by decide, by decide⟩, hy⟩⟩, ?_, ?_, ?_⟩
  · rw [height_of_mem_closedFace_insert rfl (by decide) hy fun v hv =>
      (by linarith : w ≤ 2 / 15 - w / 3).trans (hmem v hv), (iInf_eq_iff (by decide)).2 ⟨hmem, ?_⟩]
    · simp [y]
      ring
    · rcases h5 with h5 | h5 | h5
      · exact ⟨0, by decide, by simp [y]; linarith⟩
      · exact ⟨1, by decide, by simp [y]; linarith⟩
      · exact ⟨2, by decide, by simp [y]; linarith⟩
  · rintro rfl
    refine ⟨hy.1, fun v hv => ?_⟩
    obtain rfl | rfl : v = 3 ∨ v = 4 := by revert v; decide
    exacts [rfl, rfl]
  · have : (⟨y 0 + (y 3 + y 4) / 3 - 1 / 3, y 1 + (y 3 + y 4) / 3 - 1 / 3⟩ : ℂ) = z :=
      Complex.ext (by simp [y]) (by simp [y])
    simp only [toSpace, this]
    simp [y]

/-- The meridian of the common triangle goes to the unit circle. -/
private theorem exists_toSpace_eq {φ : ℂ ≃ₜ ℂ}
    (hφ : φ '' frontier planeTriangle = Metric.sphere 0 1) {x : bipyramid.stdRealization}
    (hx : x ∈ meridian bipyramid {0, 1, 2}) :
    ∃ t : ℝ, toSpace φ x = !₂[Real.cos t, Real.sin t, 0] := by
  obtain ⟨hx, hx'⟩ := (mem_meridian_iff rfl x).1 hx
  obtain ⟨h1, v, hv, h2⟩ := (iInf_eq_iff (by decide)).1 hx'
  have h3 : x.1 3 = 0 := hx.2 3 (by decide)
  have h4 : x.1 4 = 0 := hx.2 4 (by decide)
  have h5 := hx.1.2
  rw [Fin.sum_univ_five, h3, h4] at h5
  set z : ℂ := ⟨x.1 0 + (x.1 3 + x.1 4) / 3 - 1 / 3, x.1 1 + (x.1 3 + x.1 4) / 3 - 1 / 3⟩ with hz
  have hzf : z ∈ frontier planeTriangle := by
    have := h1 0 (by decide)
    have := h1 1 (by decide)
    have := h1 2 (by decide)
    rw [mem_frontier_planeTriangle_iff, hz, h3, h4]
    refine ⟨⟨by simp; linarith, by simp; linarith, by simp; linarith⟩, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    exacts [.inl (by simp; linarith), .inr (.inl (by simp; linarith)),
      .inr (.inr (by simp; linarith))]
  have h6 := Complex.norm_mul_exp_arg_mul_I (φ z)
  rw [mem_sphere_zero_iff_norm.1 (hφ ▸ mem_image_of_mem φ hzf), Complex.ofReal_one, one_mul] at h6
  refine ⟨Complex.arg (φ z), ?_⟩
  rw [← Complex.exp_ofReal_mul_I_re, ← Complex.exp_ofReal_mul_I_im, h6]
  show !₂[(φ z).re, (φ z).im, 10 * (x.1 4 - x.1 3)] = _
  rw [h3, h4, sub_zero, mul_zero]

/-- Two tetrahedra with a common triangle triangulate a ball, with one 1-handle and no 2-handle. The
unknot with framing zero is a chain-mail link of this triangulation, and with no other framing. -/
theorem isChainMail_bipyramid_iff (z : ℤ) :
    IsChainMail bipyramid ⟨Knot.unknot, fun _ => z⟩ ↔ z = 0 := by
  have hf : ({0, 1, 2} : Finset (Fin 5)) ∈
      interiorSimplices bipyramid.toPreAbstractSimplicialComplex 3 :=
    (mem_interiorSimplices_bipyramid_iff (.inr rfl)).2 rfl
  constructor
  · intro H
    obtain ⟨σ, H⟩ := exists_equiv_of_isChainMail H
    exact (H ⟨_, hf, rfl⟩).1
  · rintro rfl
    obtain ⟨φ, hφ⟩ := exists_homeomorph_planeTriangle
    have h0 : IsEmpty {e ∈ interiorSimplices bipyramid.toPreAbstractSimplicialComplex 3 |
        e.card = 2} := ⟨fun e => by
      have h := (mem_interiorSimplices_bipyramid_iff (.inl e.2.2)).1 e.2.1 ▸ e.2.2
      exact absurd h (by decide)⟩
    let h1 : Unique {f ∈ interiorSimplices bipyramid.toPreAbstractSimplicialComplex 3 |
        f.card = 3} := ⟨⟨⟨_, hf, rfl⟩⟩, fun f =>
      Subtype.ext ((mem_interiorSimplices_bipyramid_iff (.inr f.2.2)).1 f.2.1)⟩
    -- the points of the cylinder over the unit circle
    have hcyl : ∀ t w : ℝ, 0 ≤ w → w ≤ 1 → ∃ x : bipyramid.stdRealization,
        height bipyramid x = 3 / 5 ∧ (w = 0 → x.1 ∈ closedFace {0, 1, 2}) ∧
        toSpace φ x = !₂[Real.cos t, Real.sin t, w] := by
      intro t w h0 h1
      obtain ⟨z, hz, hzt⟩ : Complex.exp (t * Complex.I) ∈ φ '' frontier planeTriangle := by
        rw [hφ, mem_sphere_zero_iff_norm, Complex.norm_exp_ofReal_mul_I]
      obtain ⟨x, hx, hx0, hxw⟩ := exists_height_eq φ hz (w := w / 10) (by linarith) (by linarith)
      refine ⟨x, hx, fun h => hx0 (by rw [h, zero_div]), ?_⟩
      rw [hxw, hzt, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        mul_div_cancel₀ _ (by norm_num)]
    refine ⟨1, fun x => toSpace φ x, (Equiv.emptySum _ _).trans (Equiv.ofUnique _ _), verticalTube,
      (isEmbedding_toSpace φ).comp Topology.IsEmbedding.subtypeVal, ?_⟩
    rintro (e | f)
    · exact isEmptyElim e
    obtain rfl := Subsingleton.elim ⟨_, hf, rfl⟩ f
    refine ⟨fun x hx => hx.2.trans_lt (by norm_num), Subset.antisymm ?_ ?_, ?_, ?_⟩
    · rintro _ ⟨t, rfl⟩
      obtain ⟨x, hx, hx0, hxt⟩ := hcyl t 0 le_rfl zero_le_one
      exact ⟨⟨x, hx.trans_le (by norm_num)⟩, ⟨hx0 rfl, hx⟩, hxt⟩
    · rintro _ ⟨⟨x, _⟩, hx, rfl⟩
      obtain ⟨t, ht⟩ := exists_toSpace_eq hφ hx
      exact ⟨t, ht.symm⟩
    · rintro t r ⟨hr0, hr1⟩
      obtain ⟨x, hx, -, hxt⟩ := hcyl t r hr0 hr1
      obtain ⟨y, hy, hy0, -⟩ := hcyl t 0 le_rfl zero_le_one
      exact ⟨⟨x, hx.trans_le (by norm_num)⟩, ⟨y, ⟨hy0 rfl, hy⟩, hx.trans hy.symm⟩,
        hxt.trans (verticalTube_apply t r).symm⟩
    · refine Knot.Link.linkingNumber_eq_zero_of_linkingIntegral_eq_zero _ ?_
      refine Knot.linkingIntegral_eq_zero_of_apply_two_lt (a := 1 / 2)
        ((Knot.Link.contDiff _ _).of_le ENat.LEInfty.out)
        ((Knot.Link.contDiff _ _).of_le ENat.LEInfty.out)
        (Knot.Link.periodic _ _) (Knot.Link.periodic _ _) (fun s => ?_) fun t => ?_
      · rw [Knot.Tube.corePair_zero]
        show (0 : ℝ) < 1 / 2
        norm_num
      · rw [Knot.Tube.corePair_one]
        have h := verticalTube_apply t 1
        rw [Complex.ofReal_one] at h
        exact lt_of_lt_of_eq one_half_lt_one
          (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h).symm

end

end ChainMailSanity
