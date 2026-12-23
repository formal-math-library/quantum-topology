/-
The common subdivision of two triangulations of a tame pair, in barycentric weights.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.LinkedWeights
import Canon.QuantumHyperbolic.StateSum.Proofs.Pair.Final

/-!
# The pair Hauptvermutung in weights

A finite triangulation of a space has its barycentric coordinates, indexed by the vertices, as
weights, and edges covering a set, two at each vertex in it, are link edges of these weights.  For
two triangulations of a tame pair there are weights linear over those of the first which an isotopy
keeping the link makes linear over those of the second.

## Main results

* `SpineCalculus.exists_vertexWeights`
* `SpineCalculus.exists_isLinkEdges_vertexWeights`
* `SpineCalculus.exists_isotopic_common_weights`
-/

noncomputable section

open Set Function Geometry Manifold3
open scoped Manifold ContDiff

namespace SpineCalculus

open Canon QuantumHyperbolic

/-- Euclidean 3-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The points that are faces by themselves are finitely many in a finite complex. -/
theorem finite_vertices {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) : {v : E | {v} ∈ K.faces}.Finite :=
  hK.preimage Finset.singleton_injective.injOn

/-- **Weights of a triangulation**, indexed by its vertices. -/
theorem exists_vertexWeights {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M] [Nonempty M]
    {K : SimplicialComplex ℝ E} {f : E → M}
    (hK : K.faces.Finite) (hbij : BijOn f K.space univ) (hcont : ContinuousOn f K.space) :
    ∃ B : Weights M {v : E // {v} ∈ K.faces},
      (∀ s, s ∈ B.faces ↔ s.map (Embedding.subtype _) ∈ K.faces) ∧
      ∀ v, ∀ x ∈ K.space, B.weight v (f x) = bary K v x := by
  classical
  obtain ⟨W, hWf, hWw⟩ := Manifold3.exists_weights hbij
    (fun s hs => hcont.mono (K.convexHull_subset_space hs))
    fun C _ => hK.subset fun s hs => hs.1
  obtain ⟨v₀, hv₀⟩ := W.carrier_nonempty (Classical.arbitrary M)
  have hdown : ∀ s ∈ K.faces, ∀ v ∈ s, ({v} : Finset E) ∈ K.faces := fun s hs v hv =>
    K.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  let c : E → {v : E // {v} ∈ K.faces} := fun v => if h : {v} ∈ K.faces then ⟨v, h⟩ else
    ⟨v₀, hdown _ (hWf ▸ W.carrier_mem _) v₀ hv₀⟩
  have hgc : ∀ s ∈ W.faces, ∀ v ∈ s, ((c v : {v : E // {v} ∈ K.faces}) : E) = v :=
    fun s hs v hv => by simp [c, hdown s (hWf ▸ hs) v hv]
  have hcv : ∀ v : {v : E // {v} ∈ K.faces}, c v = v := fun v => by simp [c, v.2]
  refine ⟨W.relabel c Subtype.val hgc, fun s => ?_, fun v x hx => ?_⟩
  · constructor
    · rintro ⟨t, ht, rfl⟩
      rw [show (t.image c).map (Embedding.subtype _) = t by
        rw [Finset.map_eq_image, Finset.image_image]
        exact (Finset.image_congr fun v hv => hgc t ht v hv).trans Finset.image_id]
      exact hWf ▸ ht
    · refine fun hs => ⟨_, (Set.ext_iff.1 hWf _).2 hs, ?_⟩
      rw [Finset.map_eq_image, Finset.image_image]
      exact (Finset.image_congr fun v _ => hcv v).trans Finset.image_id
  · show (if c v = v then W.weight v (f x) else 0) = _
    rw [if_pos (hcv v), hWw _ x hx]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  {K : SimplicialComplex ℝ E} {f : E → M}

/-- The carrier of the image of a point consists of the vertices of its open face. -/
theorem map_carrier_eq_of_mem_openFace {B : Weights M {v : E // {v} ∈ K.faces}}
    (hB : ∀ v, ∀ x ∈ K.space, B.weight v (f x) = bary K v x) {c : Finset E} (hc : c ∈ K.faces)
    {x : E} (hx : x ∈ openFace c) : (B.carrier (f x)).map (Embedding.subtype _) = c := by
  have hxK : x ∈ K.space := openFace_subset_space hc hx
  ext v
  simp only [Finset.mem_map, Embedding.coe_subtype]
  refine ⟨?_, fun hv => ⟨⟨v, K.down_closed hc (Finset.singleton_subset_iff.2 hv)
    (Finset.singleton_nonempty v)⟩, ?_, rfl⟩⟩
  · rintro ⟨⟨w, hw'⟩, hw, rfl⟩
    rw [B.mem_carrier, hB _ x hxK] at hw
    exact (bary_pos_iff hc hx _).1 hw
  · rw [B.mem_carrier, hB _ x hxK]
    exact (bary_pos_iff hc hx v).2 hv

open scoped Classical in
/-- Edges of a triangulation covering a set, two at each vertex in it, are link edges of its
weights. -/
theorem exists_isLinkEdges_vertexWeights {L : Set M} (hbij : BijOn f K.space univ)
    {B : Weights M {v : E // {v} ∈ K.faces}}
    (hBf : ∀ s, s ∈ B.faces ↔ s.map (Embedding.subtype _) ∈ K.faces)
    (hB : ∀ v, ∀ x ∈ K.space, B.weight v (f x) = bary K v x) {P : Finset (Finset E)}
    (hP : ∀ e ∈ P, e ∈ K.faces ∧ e.card = 2)
    (hP2 : ∀ v, {v} ∈ K.faces → f v ∈ L → (P.filter (v ∈ ·)).card = 2)
    (hPL : f '' (⋃ e ∈ P, convexHull ℝ (e : Set E)) = L) :
    ∃ H : Finset (Finset {v : E // {v} ∈ K.faces}), IsLinkEdges B H L := by
  set H := P.image fun e => e.subtype fun v => ({v} : Finset E) ∈ K.faces
  have hback : ∀ e ∈ P, (e.subtype fun v => ({v} : Finset E) ∈ K.faces).map
      (Embedding.subtype _) = e := fun e he => Finset.subtype_map_of_mem fun v hv =>
    K.down_closed (hP e he).1 (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  have hface : ∀ e ∈ P, B.closedFace (e.subtype fun v => ({v} : Finset E) ∈ K.faces) =
      f '' convexHull ℝ (e : Set E) := by
    intro e he
    refine Subset.antisymm (fun q hq => ?_) ?_
    · obtain ⟨x, hx, rfl⟩ := hbij.surjOn (mem_univ q)
      obtain ⟨c, hc, hxc⟩ := exists_face_mem_openFace K hx
      have hce : c ⊆ e := by
        rw [← map_carrier_eq_of_mem_openFace hB hc hxc, ← hback e he]
        exact Finset.map_subset_map.2 hq
      exact mem_image_of_mem f (convexHull_mono (Finset.coe_subset.2 hce)
        (openFace_subset_convexHull c hxc))
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨c, hc, hxc⟩ := exists_face_mem_openFace K (K.convexHull_subset_space (hP e he).1 hx)
      refine (Finset.map_subset_map
        (f := Embedding.subtype fun v => ({v} : Finset E) ∈ K.faces)).1 ?_
      rw [map_carrier_eq_of_mem_openFace hB hc hxc, hback e he]
      exact face_subset_of_mem hc (hP e he).1 hxc hx
  refine ⟨H, ?_, ?_, fun v => ?_, ?_⟩
  · simp only [H, Finset.forall_mem_image]
    exact fun e he => (hBf _).2 ((hback e he).symm ▸ (hP e he).1)
  · simp only [H, Finset.forall_mem_image]
    exact fun e he => by rw [← Finset.card_map (Embedding.subtype _), hback e he]; exact (hP e he).2
  · rw [Finset.filter_image, Finset.card_image_of_injOn fun e he e' he' h => by
      rw [← hback e (Finset.mem_filter.1 he).1, h, hback e' (Finset.mem_filter.1 he').1],
      Finset.filter_congr (q := ((v : E) ∈ ·)) fun e _ => Finset.mem_subtype]
    by_cases hv : f v ∈ L
    · exact .inr (hP2 v v.2 hv)
    · refine .inl (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun e he hve => hv ?_))
      exact hPL ▸ mem_image_of_mem f (mem_iUnion₂.2 ⟨e, he, subset_convexHull ℝ _ hve⟩)
  · rw [Finset.set_biUnion_finset_image, ← hPL, image_iUnion₂]
    exact iUnion₂_congr hface

/-- Weights of a triangulation are linear in those of a triangulation which a map affine on faces
sends into its faces. -/
theorem weight_eq_sum_of_affineOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : SimplicialComplex ℝ F} {j : F → M} {τ : F → E}
    {W : Weights M {x : F // {x} ∈ T.faces}}
    (hW : ∀ v, ∀ x ∈ T.space, W.weight v (j x) = bary T v x)
    {B : Weights M {v : E // {v} ∈ K.faces}}
    (hB : ∀ v, ∀ x ∈ K.space, B.weight v (f x) = bary K v x)
    {Φ : M → M} (hΦ : ∀ z ∈ T.space, Φ (j z) = f (τ z))
    (haff : ∀ c ∈ T.faces, ∃ a : F →ᴬ[ℝ] E, EqOn τ a (convexHull ℝ (c : Set F)))
    (hface : ∀ c ∈ T.faces, ∃ r ∈ K.faces, τ '' convexHull ℝ (c : Set F) ⊆ convexHull ℝ (r : Set E))
    {z : F} (hz : z ∈ T.space) (v : {v : E // {v} ∈ K.faces}) :
    B.weight v (Φ (j z)) = ∑ x ∈ W.carrier (j z), W.weight x (j z) * bary K v (τ x) := by
  obtain ⟨c, hc, hzc⟩ := exists_face_mem_openFace T hz
  obtain ⟨r, hr, hcr⟩ := hface c hc
  obtain ⟨a, ha⟩ := haff c hc
  obtain ⟨α, hα⟩ := exists_affineMap_eq_bary hr (v : E)
  have hzh := openFace_subset_convexHull c hzc
  have hsum : ∑ x ∈ W.carrier (j z), W.weight x (j z) * bary K v (τ x) =
      ∑ x ∈ c, bary T x z * bary K v (τ x) := by
    rw [← map_carrier_eq_of_mem_openFace hW hc hzc, Finset.sum_map]
    exact Finset.sum_congr rfl fun x _ => by rw [hW x z hz]; rfl
  rw [hsum, hΦ z hz, hB v _ (K.convexHull_subset_space hr (hcr (mem_image_of_mem τ hzh))),
    hα (hcr (mem_image_of_mem τ hzh)), ha hzh]
  obtain ⟨-, -, h1, h2⟩ := bary_spec hc hzh
  have hlin := SimplicialComplex.affineMap_apply_sum_smul (α.comp (a : F →ᵃ[ℝ] E)) c _ h1
  simp only [AffineMap.comp_apply, ContinuousAffineMap.coe_toAffineMap] at hlin
  conv_lhs => rw [← h2, hlin]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← ha (subset_convexHull ℝ _ hx),
    hα (hcr (mem_image_of_mem τ (subset_convexHull ℝ (c : Set F) hx)))]

open scoped Classical in
/-- **The pair Hauptvermutung in weights.**  For two triangulations of a tame pair there are weights
linear over the weights of the first which, read through an isotopy keeping the link, are linear
over the weights of the second. -/
theorem exists_isotopic_common_weights [FiniteDimensional ℝ E] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [T2Space M] [CompactSpace M] [Nonempty M]
    [ChartedSpace E3 M] {L : Set M} (hL : QuantumHyperbolic.IsTameLink L)
    (hK : K.faces.Finite) (hf : BijOn f K.space univ)
    (hfc : ContinuousOn f K.space) {P : Finset (Finset E)}
    (hP : ∀ e ∈ P, e ∈ K.faces ∧ e.card = 2)
    (hP2 : ∀ v, {v} ∈ K.faces → f v ∈ L → (P.filter (v ∈ ·)).card = 2)
    (hPL : f '' (⋃ e ∈ P, convexHull ℝ (e : Set E)) = L)
    {K' : SimplicialComplex ℝ E'} {g : E' → M} (hK' : K'.faces.Finite)
    (hg : BijOn g K'.space univ) (hgc : ContinuousOn g K'.space) {P' : Finset (Finset E')}
    (hP' : ∀ e ∈ P', e ∈ K'.faces ∧ e.card = 2)
    (hP2' : ∀ v, {v} ∈ K'.faces → g v ∈ L → (P'.filter (v ∈ ·)).card = 2)
    (hPL' : g '' (⋃ e ∈ P', convexHull ℝ (e : Set E')) = L) :
    ∃ (h : M ≃ₜ M) (T : SimplicialComplex ℝ E) (W : Weights M {x : E // {x} ∈ T.faces})
      (B : Weights M {v : E // {v} ∈ K.faces}) (B' : Weights M {v : E' // {v} ∈ K'.faces})
      (pos : {x : E // {x} ∈ T.faces} → {v : E // {v} ∈ K.faces} → ℝ)
      (pos' : {x : E // {x} ∈ T.faces} → {v : E' // {v} ∈ K'.faces} → ℝ),
      IsIsotopicToIdRel ∅ h ∧ h '' L = L ∧ T.faces.Finite ∧
      (∀ v, ∀ z ∈ K.space, B.weight v (f z) = bary K v z) ∧
      (∀ v, ∀ z ∈ K'.space, B'.weight v (g z) = bary K' v z) ∧
      (∀ x, {x} ∈ W.faces) ∧ (∀ v, {v} ∈ B.faces) ∧ (∀ v, {v} ∈ B'.faces) ∧
      (∃ H, IsLinkEdges B H L) ∧ (∃ H, IsLinkEdges B' H L) ∧
      (∀ p v, B.weight v p = ∑ x ∈ W.carrier p, W.weight x p * pos x v) ∧
      ∀ q v, B'.weight v q = ∑ x ∈ (W.comap h.symm).carrier q,
        (W.comap h.symm).weight x q * pos' x v := by
  obtain ⟨h, T, T', τ, hh, hhL, hT, -, hsub, hsub', himg, haff, -, hgτ⟩ :=
    exists_isotopic_common_subdivision hL hK hf hfc hP hP2 hPL hK' hg hgc hP' hP2' hPL'
  obtain ⟨B, hBf, hB⟩ := exists_vertexWeights hK hf hfc
  obtain ⟨B', hBf', hB'⟩ := exists_vertexWeights hK' hg hgc
  obtain ⟨W, hWf, hW⟩ := exists_vertexWeights hT (hsub.space_eq.symm ▸ hf)
    (hsub.space_eq.symm ▸ hfc)
  refine ⟨h, T, W, B, B', fun x v => bary K v x, fun x v => bary K' v (τ x), hh, hhL, hT, hB, hB',
    fun x => (hWf _).2 (by simpa using x.2), fun v => (hBf _).2 (by simpa using v.2),
    fun v => (hBf' _).2 (by simpa using v.2), exists_isLinkEdges_vertexWeights hf hBf hB hP hP2 hPL,
    exists_isLinkEdges_vertexWeights hg hBf' hB' hP' hP2' hPL', fun p v => ?_, fun q v => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hf.surjOn (mem_univ p)
    exact weight_eq_sum_of_affineOn (τ := id) (Φ := id) hW hB (fun _ _ => rfl)
      (fun c _ => ⟨ContinuousAffineMap.id ℝ E, fun _ _ => rfl⟩)
      (fun c hc => (hsub.exists_face c hc).imp fun r hr =>
        ⟨hr.1, (image_id _).trans_subset (convexHull_min hr.2 (convex_convexHull ℝ _))⟩)
      (hsub.space_eq.symm ▸ hz) v
  · obtain ⟨z, hz, hzq⟩ := hf.surjOn (mem_univ (h.symm q))
    have hq : h (f z) = q := by rw [hzq, h.apply_symm_apply]
    show B'.weight v q = ∑ x ∈ W.carrier (h.symm q), W.weight x (h.symm q) * _
    rw [← hzq, ← hq]
    refine weight_eq_sum_of_affineOn (Φ := h) hW hB' (fun y hy => (hgτ (hsub.space_eq ▸ hy)).symm)
      haff (fun c hc => ?_) (hsub.space_eq.symm ▸ hz) v
    obtain ⟨r, hr, hcr⟩ := hsub'.exists_face _ (himg.symm ▸ mem_image_of_mem _ hc)
    obtain ⟨a, ha⟩ := haff c hc
    refine ⟨r, hr, ?_⟩
    rw [ha.image_eq, show a '' convexHull ℝ (c : Set E) = convexHull ℝ (a '' (c : Set E)) from
      (a : E →ᵃ[ℝ] E').image_convexHull _,
      ← image_congr (fun y hy => ha (subset_convexHull ℝ (c : Set E) hy) : ∀ y ∈ (c : Set E),
        τ y = a y), ← Finset.coe_image]
    exact convexHull_min hcr (convex_convexHull ℝ _)

end SpineCalculus

end
