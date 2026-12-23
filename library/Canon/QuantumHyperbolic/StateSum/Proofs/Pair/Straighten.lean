/-
A link of edges of a triangulated 3-manifold straightened in a smooth structure.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.Pair.LinkSubdivision
import Canon.QuantumHyperbolic.StateSum.Proofs.Pair.RegularComplex
import Canon.QuantumHyperbolic.StateSum.Proofs.Pair.Rounding

/-!
# A smooth structure in which a link of edges is straight after an isotopy

A triangulated closed 3-manifold with a link made of edges has a smooth structure and an isotopy
after which the link is straight and the triangulation is of class `C¹`.

Route: the smooth structure of vertex maps has about each point a chart regular on a subdivision;
the link is straight on the open edges, and at each vertex on it the corner is rounded off by an
isotopy with small support, those at different vertices being disjoint.

## Main results

* `SpineCalculus.exists_straight_isC1Triangulation`
-/

noncomputable section

open Set Function Filter Topology Geometry Manifold3 Manifold3.Weights
open scoped Manifold ContDiff

namespace SpineCalculus

open Canon QuantumHyperbolic

variable {M : Type*} [TopologicalSpace M] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → M}

/-- A homeomorphism fixing the complement of a set keeps the set. -/
theorem apply_mem_of_forall_notMem {S : Set M} {Ψ : M ≃ₜ M} (h : ∀ p ∉ S, Ψ p = p) {p : M}
    (hp : p ∈ S) : Ψ p ∈ S :=
  by_contra fun hc => hc ((Ψ.injective (h _ hc)).symm ▸ hp)

/-- Homeomorphisms isotopic to the identity, each moving only the points of one of finitely many
sets which lie in disjoint open sets, have a common extension isotopic to the identity; it keeps a
property of maps kept by each of them alone. -/
theorem exists_isotopic_composite {ι : Type*} (T : Finset ι) (Ψ : ι → M ≃ₜ M) (S O : ι → Set M)
    (hSO : ∀ i ∈ T, S i ⊆ O i) (hd : (T : Set ι).Pairwise (Disjoint on O))
    (hfix : ∀ i ∈ T, ∀ p ∉ S i, Ψ i p = p) (hiso : ∀ i ∈ T, IsIsotopicToIdRel ∅ (Ψ i))
    (P : (M ≃ₜ M) → Prop) (hP₀ : P (Homeomorph.refl M))
    (hP : ∀ i ∈ T, ∀ h : M ≃ₜ M, P h → (∀ q ∈ O i, h q = q) →
      (∀ q, h q ∈ S i → q ∈ S i) → P (h.trans (Ψ i))) :
    ∃ h : M ≃ₜ M, IsIsotopicToIdRel ∅ h ∧ P h ∧ (∀ i ∈ T, ∀ p ∈ S i, h p = Ψ i p) ∧
      ∀ p, (∀ i ∈ T, p ∉ S i) → h p = p := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨Homeomorph.refl M, isIsotopicToIdRel_refl _, hP₀, by simp, fun p _ => rfl⟩
  | insert i T hi ih =>
    have hsub : ∀ j ∈ T, j ∈ insert i T := fun j hj => Finset.mem_insert_of_mem hj
    obtain ⟨h, hh, hPh, hS, hout⟩ := ih (fun j hj => hSO j (hsub j hj))
      (hd.mono (Finset.coe_subset.2 (Finset.subset_insert i T))) (fun j hj => hfix j (hsub j hj))
      (fun j hj => hiso j (hsub j hj)) fun j hj => hP j (hsub j hj)
    have hne : ∀ j ∈ T, Disjoint (O j) (O i) := fun j hj =>
      hd (Finset.mem_coe.2 (hsub j hj)) (Finset.mem_coe.2 (Finset.mem_insert_self i T))
        fun e => hi (e ▸ hj)
    have hOi : ∀ q ∈ O i, h q = q := fun q hq => hout q fun j hj hqj =>
      disjoint_left.1 (hne j hj) (hSO j (hsub j hj) hqj) hq
    have hback : ∀ q, h q ∈ S i → q ∈ S i := fun q hq => by
      have := hOi _ (hSO i (Finset.mem_insert_self i T) hq)
      rwa [← h.injective this]
    refine ⟨h.trans (Ψ i), hh.trans (hiso i (Finset.mem_insert_self i T)),
      hP i (Finset.mem_insert_self i T) h hPh hOi hback, fun j hj p hp => ?_, fun p hp => ?_⟩
    · show Ψ i (h p) = _
      rcases Finset.mem_insert.1 hj with rfl | hjT
      · rw [hOi p (hSO j hj hp)]
      · rw [hS j hjT p hp]
        refine hfix i (Finset.mem_insert_self i T) _ fun hm => ?_
        exact disjoint_left.1 (hne j hjT)
          (hSO j hj (apply_mem_of_forall_notMem (hfix j hj) hp))
          (hSO i (Finset.mem_insert_self i T) hm)
    · show Ψ i (h p) = p
      rw [hout p fun j hj => hp j (hsub j hj)]
      exact hfix i (Finset.mem_insert_self i T) p (hp i (Finset.mem_insert_self i T))

/-- **A link of edges is straightened.** A triangulated closed 3-manifold with a link made of
edges has a smooth structure and a homeomorphism isotopic to the identity after which the link is
straight and the triangulation is of class `C¹`. -/
theorem exists_straight_isC1Triangulation [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [FiniteDimensional ℝ E]
    {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) (hbij : BijOn f K.space univ)
    (hcont : ContinuousOn f K.space) {H : Set (Finset E)} (hH : H ⊆ K.faces)
    (hcard : ∀ e ∈ H, e.card = 2) (h2 : ∀ e ∈ H, ∀ v ∈ e, {e' ∈ H | v ∈ e'}.ncard = 2) :
    ∃ (cs : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (h : M ≃ₜ M),
      (letI := cs; IsManifold (𝓡 3) ∞ M) ∧ Canon.IsIsotopicToIdRel ∅ h ∧
      (letI := cs; IsStraightLink (h '' (f '' ⋃ e ∈ H, convexHull ℝ (e : Set E)))) ∧
      (letI := cs; Canon.IsC1Triangulation (IsManifold.maximalAtlas (𝓡 3) ∞ M) K (h ∘ f)) := by
  classical
  have hcont' : ∀ s ∈ K.faces, ContinuousOn f (convexHull ℝ (s : Set E)) := fun s hs =>
    hcont.mono (K.convexHull_subset_space hs)
  have hfin : ∀ C : Set M, IsCompact C →
      {s ∈ K.faces | (f '' convexHull ℝ (s : Set E) ∩ C).Nonempty}.Finite := fun C _ =>
    hK.subset fun s hs => hs.1
  obtain ⟨R, W, P, -, hR, hWf, hWw, -⟩ := exists_vertexMaps hbij hcont' hfin fun p =>
    exists_halfSpace_chart_of_mem_manifoldInterior
      (manifoldInterior_eq_univ_of_chartedSpace (n := 3) (M := M) ▸ mem_univ p)
  obtain ⟨cs, hcs, hchart⟩ := P.exists_smoothStructure fun _ => 1
  refine ⟨cs, ?_⟩
  let := cs
  have := hcs
  set L := f '' ⋃ e ∈ H, convexHull ℝ (e : Set E)
  have hRfin : R.faces.Finite := (hK.biUnion fun s hs => hR.2.2 s hs).subset fun σ hσ => by
    obtain ⟨s, hs, h⟩ := hR.2.1 σ hσ
    exact mem_iUnion₂.2 ⟨s, hs, hσ, h⟩
  have hbijR : BijOn f R.space univ := hR.1.symm ▸ hbij
  have hatlas : ∀ p, ∃ χ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, p ∈ χ.source ∧
      W.IsRegularAt χ p := fun p => by
    obtain ⟨χ, hχ, hp, hreg, -⟩ := hchart.2 p
    exact ⟨χ, IsManifold.subset_maximalAtlas hχ, hp, hreg⟩
  have hRc1 : IsC1Complex (IsManifold.maximalAtlas (𝓡 3) ∞ M) R f :=
    isC1Complex_of_isRegularAt P hRfin hbijR (hR.1.symm ▸ hcont) hWf hWw hatlas
  obtain ⟨hvert, hedge⟩ := exists_linkNeighbours hK hbij hR hWf hWw hH hcard h2
  set U : Set E := {u | ∃ p ∈ L, W.carrier p = {u}}
  have hUfin : U.Finite := by
    refine (hRfin.preimage (fun u _ v _ h => Finset.singleton_injective h)).subset ?_
    rintro u ⟨p, -, hp⟩
    show ({u} : Finset E) ∈ R.faces
    exact hWf ▸ hp ▸ W.carrier_mem p
  set O : E → Set M := fun u => {q | 3 / 4 < W.weight u q}
  have hO : ∀ u, IsOpen (O u) := fun u => isOpen_lt continuous_const (W.continuous_weight u)
  have hOd : ∀ u v, u ≠ v → Disjoint (O u) (O v) := fun u v huv =>
    disjoint_left.2 fun q (h1 : 3 / 4 < W.weight u q) (h2 : 3 / 4 < W.weight v q) => by
      linarith [weight_add_le_one (W := W) huv q]
  -- the roundings at the vertices of the link
  have hdata : ∀ u ∈ U, ∃ (w₁ w₂ : E) (d : E → EuclideanSpace ℝ (Fin 3))
      (ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (S : Set M) (Ψ : M ≃ₜ M),
      W.closedFace ({u, w₁} : Finset E) ∪ W.closedFace ({u, w₂} : Finset E) ⊆ L ∧
      (∀ q ∈ W.openStar {u}, q ∈ L →
        q ∈ W.closedFace ({u, w₁} : Finset E) ∪ W.closedFace ({u, w₂} : Finset E)) ∧
      IsCompact S ∧ (∀ p, W.carrier p = {u} → S ∈ 𝓝 p) ∧ S ⊆ O u ∩ W.openStar {u} ∧
      (∀ p ∉ S, Ψ p = p) ∧ IsIsotopicToIdRel Sᶜ Ψ ∧
      (∀ p ∈ S, p ∈ W.closedFace ({u, w₁} : Finset E) ∪ W.closedFace ({u, w₂} : Finset E) →
        IsStraightAt (Ψ '' (W.closedFace ({u, w₁} : Finset E) ∪
          W.closedFace ({u, w₂} : Finset E))) (Ψ p)) ∧
      ∀ (R' : SimplicialComplex ℝ E) (g : E → M),
        IsC1Complex (IsManifold.maximalAtlas (𝓡 3) ∞ M) R' g →
        (∀ s ∈ R'.faces, ∀ x ∈ convexHull ℝ (s : Set E), g x ∈ S →
          ∃ a : E →ᴬ[ℝ] EuclideanSpace ℝ (Fin 3),
            (∀ᶠ y in 𝓝[convexHull ℝ (s : Set E)] x, W.linearMapAt d u (g y) = a y) ∧
            ((∀ y ∈ convexHull ℝ (s : Set E), 0 ≤ ℓ (a y)) ∨
              ∀ y ∈ convexHull ℝ (s : Set E), ℓ (a y) ≤ 0)) →
        IsC1Complex (IsManifold.maximalAtlas (𝓡 3) ∞ M) R' (Ψ ∘ g) := by
    rintro u ⟨p₀, hpL, hu⟩
    obtain ⟨w₁, w₂, hw₁, hw₂, hw, hf₁, hf₂, hXL, hloc⟩ := hvert u p₀ hu hpL
    obtain ⟨φ, hφ, hp, hreg⟩ := hatlas p₀
    obtain ⟨d, hdu, hd, hlin⟩ := exists_linearisation P hu hp hreg
    have hone : W.weight u p₀ = 1 := by simpa [hu] using W.sum_carrier p₀
    obtain ⟨ℓ, S, Ψ, hS, hS₀, hSO, hΨ, hiso, hstr, hc1⟩ := exists_rounding (E := E) P hφ hu hp
      hreg hdu (hd w₁ hw₁ hf₁) (hd w₂ hw₂ hf₂) hlin hw₁ hw₂ hw hf₁ hf₂
      ((hO u).mem_nhds (show 3 / 4 < W.weight u p₀ by rw [hone]; norm_num))
    refine ⟨w₁, w₂, d, ℓ, S, Ψ, hXL, hloc, hS, fun p hpu => ?_, hSO, hΨ, hiso, hstr, hc1⟩
    have : p = p₀ := W.eq_of_weight p p₀ fun v => by
      rcases eq_or_ne v u with rfl | hv
      · rw [hone]
        simpa [hpu] using W.sum_carrier p
      · rw [weight_eq_zero (by simp [hpu, hv]), weight_eq_zero (by simp [hu, hv])]
    exact this ▸ hS₀
  choose! w₁ w₂ d ℓ S Ψ hXL hloc hSc hSnhds hSO hΨ hiso hstr hc1 using hdata
  -- a subdivision on whose faces the forms of the roundings have weak signs
  choose! a ha using fun (u : E) (t : Finset E) (h : t ∈ R.faces ∧ u ∈ t) =>
    exists_affine_eq_linearMapAt hWf hWw (d u) h.1 h.2
  obtain ⟨R', hR'fin, hR'sub, hsign, hcover⟩ := Canon.exists_subdivision hRfin
    ((hUfin.prod hRfin).toFinset.image fun z : E × Finset E =>
      (ℓ z.1).toContinuousAffineMap.comp (a z.1 z.2)) hK
  have hR'c1 : IsC1Complex (IsManifold.maximalAtlas (𝓡 3) ∞ M) R' f :=
    hRc1.of_isSubdivision hR'fin hR'sub
  obtain ⟨h, hh, hhc1, hhS, hhid⟩ := exists_isotopic_composite hUfin.toFinset Ψ S O
    (fun u hu => (hSO u (hUfin.mem_toFinset.1 hu)).trans inter_subset_left)
    (fun u _ v _ huv => hOd u v huv) (fun u hu => hΨ u (hUfin.mem_toFinset.1 hu))
    (fun u hu => (hiso u (hUfin.mem_toFinset.1 hu)).mono (empty_subset _))
    (fun h => IsC1Complex (IsManifold.maximalAtlas (𝓡 3) ∞ M) R' (h ∘ f))
    (by simpa using hR'c1) (by
      intro u hu g hg hgO hgback
      have huU := hUfin.mem_toFinset.1 hu
      refine hc1 u huU R' (g ∘ f) hg fun s hs x hx hxS => ?_
      have hxS' : f x ∈ S u := hgback _ hxS
      obtain ⟨hxO, hxu⟩ := hSO u huU hxS'
      obtain ⟨t, ht, hst⟩ := hR'sub.exists_face s hs
      have hst' : convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) :=
        convexHull_min hst (convex_convexHull ℝ _)
      have hut : u ∈ t := by
        by_contra hut
        have hpos := mem_openStar_singleton.1 hxu
        rw [hWw u x (R.convexHull_subset_space ht (hst' hx)),
          (bary_spec ht (hst' hx)).2.1 u hut] at hpos
        exact lt_irrefl _ hpos
      refine ⟨a u t, ?_, ?_⟩
      · have hev : ∀ᶠ y in 𝓝[convexHull ℝ (s : Set E)] x, f y ∈ O u :=
          ((hR'c1.continuousOn.mono (R'.convexHull_subset_space hs)) x hx).eventually
            ((hO u).mem_nhds hxO)
        filter_upwards [hev, self_mem_nhdsWithin] with y hy hys
        rw [Function.comp_apply, hgO _ hy, ha u t ⟨ht, hut⟩ y (hst' hys)]
      · exact weakSign_of_sign_openFace (R'.nonempty_of_mem_faces hs)
          ((ℓ u).toContinuousAffineMap.comp (a u t)) (hsign s hs _ (Finset.mem_image.2
            ⟨(u, t), (hUfin.prod hRfin).mem_toFinset.2 ⟨huU, ht⟩, rfl⟩)))
  refine ⟨h, hcs, hh, isStraightLink_iff_forall_isStraightAt.2 ?_, ?_⟩
  · rintro _ ⟨p, hpL, rfl⟩
    by_cases hpS : ∃ u ∈ U, p ∈ S u
    · obtain ⟨u, huU, hp⟩ := hpS
      obtain ⟨hpO, hpu⟩ := hSO u huU hp
      rw [hhS u (hUfin.mem_toFinset.2 huU) p hp]
      refine (hstr u huU p hp (hloc u huU p hpu hpL)).congr ?_
      set N := O u ∩ W.openStar {u}
      have hΨN : ∀ r, r ∈ N ↔ Ψ u r ∈ N := fun r => by
        by_cases hr : r ∈ S u
        · exact iff_of_true (hSO u huU hr)
            (hSO u huU (apply_mem_of_forall_notMem (hΨ u huU) hr))
        · rw [hΨ u huU r hr]
      filter_upwards [((hO u).inter (isOpen_openStar _)).mem_nhds ((hΨN p).1 ⟨hpO, hpu⟩)]
        with q hq
      obtain ⟨r, rfl⟩ := (Ψ u).surjective q
      obtain ⟨hrO, hru⟩ := (hΨN r).2 hq
      have hr : h r = Ψ u r := by
        by_cases hr : r ∈ S u
        · exact hhS u (hUfin.mem_toFinset.2 huU) r hr
        · rw [hΨ u huU r hr]
          refine hhid r fun v hv hrv => ?_
          rcases eq_or_ne v u with rfl | hne
          · exact hr hrv
          · exact disjoint_left.1 (hOd v u hne) (hSO v (hUfin.mem_toFinset.1 hv) hrv).1 hrO
      rw [(Ψ u).injective.mem_set_image, ← hr, h.injective.mem_set_image]
      exact ⟨fun h' => hXL u huU h', hloc u huU r hru⟩
    · push Not at hpS
      have hid : ∀ᶠ q in 𝓝 p, h q = q := by
        have hclosed : IsClosed (⋃ u ∈ U, S u) :=
          hUfin.isClosed_biUnion fun u hu => (hSc u hu).isClosed
        filter_upwards [hclosed.isOpen_compl.mem_nhds fun hm => by
          obtain ⟨u, hu, hp⟩ := mem_iUnion₂.1 hm
          exact hpS u hu hp] with q hq
        exact hhid q fun u hu hqu => hq (mem_iUnion₂.2 ⟨u, hUfin.mem_toFinset.1 hu, hqu⟩)
      rw [hid.self_of_nhds]
      obtain ⟨u, w, hwu, hf, hcar, hXe, hloce⟩ := hedge p hpL fun v hv =>
        hpS v ⟨p, hpL, hv⟩ (mem_of_mem_nhds (hSnhds v ⟨p, hpL, hv⟩ p hv))
      obtain ⟨χ, hχ, hpχ, hreg⟩ := hatlas p
      have hpe : p ∈ W.closedFace ({u, w} : Finset E) := hcar.le
      have hwpos : 0 < W.weight w p := W.mem_carrier.1 (hcar ▸ by simp)
      have hupos : 0 < W.weight u p := W.mem_carrier.1 (hcar ▸ by simp)
      refine (isStraightAt_edge_of_regular P hχ hwu hf hXe hpe
        ⟨hwpos, by linarith [weight_add_eq_one_of_mem_edge hwu hpe]⟩ ?_ hpχ hreg).congr ?_
      · filter_upwards [(isOpen_openStar _).mem_nhds
          (show p ∈ W.openStar ({u, w} : Finset E) from hcar.ge)] with q hq hqL
        exact hloce q hq hqL
      · filter_upwards [hid] with q hq
        exact ⟨fun hqL => ⟨q, hqL, hq⟩, fun ⟨r, hr, hrq⟩ => h.injective (hrq.trans hq.symm) ▸ hr⟩
  · refine ⟨h.bijective.bijOn_univ.comp hbij,
      fun s hs => h.continuous.comp_continuousOn (hcont' s hs),
      fun C _ => hK.subset fun s hs => hs.1, fun s hs =>
        ⟨{σ ∈ R'.faces | convexHull ℝ (σ : Set E) ⊆ convexHull ℝ (s : Set E)},
          hR'fin.subset fun σ hσ => hσ.1, fun x hx => ?_,
          fun σ hσ => ⟨(subset_convexHull ℝ _).trans hσ.2, fun φ hφ z hz hzφ =>
            hhc1.strict φ hφ σ hσ.1 z hz hzφ⟩⟩⟩
    obtain ⟨σ, hσ, hxσ⟩ := exists_face_mem_openFace R' (show x ∈ R'.space by
      rw [hR'sub.space_eq, hR.1]
      exact K.convexHull_subset_space hs hx)
    have hσs := hcover {s} (singleton_subset_iff.2 hs) σ hσ (.inr ⟨x, hxσ, by simpa using hx⟩)
    exact mem_iUnion₂.2 ⟨σ, ⟨hσ, by simpa using hσs⟩, openFace_subset_convexHull σ hxσ⟩

end SpineCalculus

end
