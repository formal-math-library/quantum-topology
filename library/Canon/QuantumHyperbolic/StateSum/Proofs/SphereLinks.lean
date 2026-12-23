/-
The tetrahedra of weights with vertex maps on a closed oriented 3-manifold.
-/
import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.Atlas
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.EulerCount
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.VertexStar
import Canon.Lemmas.Manifold.HomeomorphPullback
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.TopManifold.OrientationTransport
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.TopManifold.ROrientation

/-!
# The links in weights on a closed oriented 3-manifold

Finitely many weights on a compact space triangulate it by a finite complex on vertices numbered
in their order.  So on a closed oriented 3-manifold with vertex maps each triangle is on two
tetrahedra, the tetrahedra at a vertex and at an edge are joined through triangles, the link of a
vertex has the count of a sphere, and the tetrahedra have signs that cancel across the triangles.

## Main results

* `Manifold3.Weights.exists_triangulation`
* `QuantumHyperbolic.exists_tetrahedronLinks`
* `QuantumHyperbolic.exists_sphereLinks`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Manifold3

/-- Finitely many simplices of weights on a compact space make a finite triangulation, with the
vertices numbered in their order. -/
theorem Weights.exists_triangulation {M : Type*} [TopologicalSpace M] [CompactSpace M]
    {V : Type*} [LinearOrder V] (W : Weights M V) (hfin : W.faces.Finite) :
    ∃ (K : Canon.Triangulation M) (e : Fin K.numVertices ↪o V),
      ∀ s, s ∈ W.faces ↔ ∃ u ∈ K.complex.faces, u.map e.toEmbedding = s := by
  classical
  set V₀ := hfin.toFinset.biUnion id
  have hV₀ : ∀ s ∈ W.faces, s ⊆ V₀ := fun s hs v hv =>
    Finset.mem_biUnion.2 ⟨s, hfin.mem_toFinset.2 hs, hv⟩
  set e : Fin V₀.card ↪o V := V₀.orderEmbOfFin rfl
  have he : (Finset.univ : Finset (Fin V₀.card)).map e.toEmbedding = V₀ :=
    Finset.map_orderEmbOfFin_univ V₀ rfl
  have hsurj : ∀ s ∈ W.faces, ∃ u : Finset (Fin V₀.card), u.map e.toEmbedding = s := fun s hs => by
    obtain ⟨u, -, hu⟩ := Finset.subset_map_iff.1 (he.symm ▸ hV₀ s hs :
      s ⊆ (Finset.univ : Finset (Fin V₀.card)).map e.toEmbedding)
    exact ⟨u, hu.symm⟩
  let K : AbstractSimplicialComplex (Fin V₀.card) :=
    { faces := {u | u.map e.toEmbedding ∈ W.faces}
      isRelLowerSet_faces := fun {u} hu => ⟨Finset.map_nonempty.1 (W.nonempty _ hu), fun t ht hne =>
        W.mono _ hu _ (Finset.map_subset_map.2 ht) (Finset.map_nonempty.2 hne)⟩
      singleton_mem := fun i => by
        obtain ⟨s, hs, his⟩ := Finset.mem_biUnion.1 (V₀.orderEmbOfFin_mem rfl i)
        refine W.mono s (hfin.mem_toFinset.1 hs) _ ?_ (Finset.map_nonempty.2 ⟨i, by simp⟩)
        simpa using his }
  have hmem : ∀ p, (fun i => W.weight (e i) p) ∈ Canon.geometricRealization K := fun p => by
    obtain ⟨u, hu⟩ := hsurj _ (W.carrier_mem p)
    refine mem_iUnion₂.2 ⟨u, show u.map e.toEmbedding ∈ W.faces from hu.symm ▸ W.carrier_mem p,
      ⟨fun i => W.weight_nonneg _ p, ?_⟩, fun i hi => Weights.weight_eq_zero fun h => hi ?_⟩
    · exact ((Finset.sum_map Finset.univ e.toEmbedding fun v => W.weight v p).symm.trans
        (congrArg (Finset.sum · fun v => W.weight v p) he)).trans
          (Weights.sum_eq_one (hV₀ _ (W.carrier_mem p)))
    · rw [← hu] at h
      simpa using h
  let φ : M → Canon.geometricRealization K := fun p => ⟨fun i => W.weight (e i) p, hmem p⟩
  have hφc : Continuous φ :=
    (continuous_pi fun i => W.continuous_weight (e i)).subtype_mk hmem
  have hinj : Function.Injective φ := fun p q h => W.eq_of_weight p q fun v => by
    by_cases hv : v ∈ V₀
    · rw [← he] at hv
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hv
      exact congrFun (congrArg Subtype.val h) i
    · rw [Weights.weight_eq_zero fun h => hv (hV₀ _ (W.carrier_mem p) h),
        Weights.weight_eq_zero fun h => hv (hV₀ _ (W.carrier_mem q) h)]
  have hsur : Function.Surjective φ := fun ⟨x, hx⟩ => by
    obtain ⟨u, hu, hxs⟩ := mem_iUnion₂.1 hx
    obtain ⟨⟨hx0, hx1⟩, hxu⟩ := hxs
    obtain ⟨p, hp⟩ := W.exists_point (u.map e.toEmbedding) hu (Function.extend e x 0)
      (fun v hv => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hv
        simpa [e.injective.extend_apply] using hx0 i)
      (by
        rw [Finset.sum_map, ← hx1]
        refine (Finset.sum_congr rfl fun i _ => e.injective.extend_apply x 0 i).trans ?_
        exact Finset.sum_subset (Finset.subset_univ u) fun i _ hi => hxu i hi)
    refine ⟨p, Subtype.ext (funext fun i => ?_)⟩
    rw [show (φ p).1 i = W.weight (e i) p from rfl, hp (e i)]
    by_cases hi : i ∈ u
    · rw [indicator_of_mem (by simpa using hi), e.injective.extend_apply]
    · rw [indicator_of_notMem (by simpa using hi)]
      exact (hxu i hi).symm
  refine ⟨⟨V₀.card, K, (hφc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hinj, hsur⟩)).symm⟩,
    e, fun s => ⟨fun hs => ?_, ?_⟩⟩
  · obtain ⟨u, rfl⟩ := hsurj s hs
    exact ⟨u, hs, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact hu

/-- A space in `Type` homeomorphic to a compact 3-manifold with vertex maps and a `ℤ`-orientation
is an orientable manifold. -/
theorem VertexMaps.isOrientableManifold {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {V : Type*} [DecidableEq V]
    {W : Weights M V} (P : VertexMaps W) (μ : TopManifold.ROrientation ℤ 3 M) {X : Type}
    [TopologicalSpace X] (h : X ≃ₜ M) : Canon.IsOrientableManifold 3 X := by
  obtain ⟨cs, hcs, -⟩ := P.exists_smoothStructure fun _ => 1
  let := cs
  have := hcs
  let := h.chartedSpacePullback (H := EuclideanSpace ℝ (Fin 3))
  have := h.isManifold_pullback (𝓡 3) ∞
  have : IsManifold (𝓡 3) 1 X := IsManifold.of_le (n := ∞) (by simp)
  have := h.symm.compactSpace
  have := h.symm.t2Space
  have : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) X
  have h3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hμ : Nonempty (TopManifold.ROrientation ℤ
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) X) := by
    rw [h3]
    exact TopManifold.ROrientation.nonempty_of_homeomorph h.symm μ
  exact Bridge.isOrientableManifold_of_isOrientableB
    (Manifold.isOrientableB_iff_nonempty_rOrientation.2 hμ)

end Manifold3

namespace QuantumHyperbolic

open Manifold3 Canon

/-- Signs mod 2 with odd sum across a triangle give signs that cancel. -/
private theorem sign_add_eq_zero {x y : ZMod 2} {m n : ℕ}
    (h : x + m + (y + n) = 1) :
    (if x = 0 then (1 : ℤ) else -1) * (-1) ^ m + (if y = 0 then (1 : ℤ) else -1) * (-1) ^ n
      = 0 := by
  have hpow : ∀ k : ℕ, (-1 : ℤ) ^ k = if (k : ZMod 2) = 0 then 1 else -1 := fun k => by
    simp only [neg_one_pow_eq_ite, ZMod.natCast_eq_zero_iff_even]
  rw [hpow, hpow]
  generalize (m : ZMod 2) = a at h ⊢
  generalize (n : ZMod 2) = b at h ⊢
  revert x y a b
  decide

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] {W : Weights M ℕ}

section Links

variable {T : Finset (Finset ℕ)} (hT : ∀ t, t ∈ T ↔ t ∈ W.faces ∧ t.card = 4)
include hT

/-- The tetrahedra of finite weights are those of a numbered triangulation. -/
private theorem exists_triangulation_tets (hfin : W.faces.Finite) :
    ∃ (K : Triangulation M) (e : Fin K.numVertices ↪o ℕ),
      (∀ s, s ∈ W.faces ↔ ∃ u ∈ K.complex.faces, u.map e.toEmbedding = s) ∧
      T = K.tetraComplex.tets.map (Finset.mapEmbedding e.toEmbedding).toEmbedding ∧
      (∀ t ∈ T, ∃ u ∈ K.tetraComplex.tets, u.map e.toEmbedding = t) ∧
      ∀ u ∈ K.tetraComplex.tets, u.map e.toEmbedding ∈ T := by
  classical
  obtain ⟨K, e, hfaces⟩ := W.exists_triangulation hfin
  set ψ := Finset.mapEmbedding e.toEmbedding
  have hψ : ∀ u, ψ u = u.map e.toEmbedding := fun u => rfl
  have hTm : T = K.tetraComplex.tets.map ψ.toEmbedding := by
    ext t
    simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, hψ, hT, hfaces, K.mem_tets]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, hc⟩
      exact ⟨u, ⟨hu, by simpa using hc⟩, rfl⟩
    · rintro ⟨u, ⟨hu, hc⟩, rfl⟩
      exact ⟨⟨u, hu, rfl⟩, by simpa using hc⟩
  have hmemT : ∀ t ∈ T, ∃ u ∈ K.tetraComplex.tets, u.map e.toEmbedding = t := fun t ht => by
    rw [hTm, Finset.mem_map] at ht
    exact ht
  have hmapT : ∀ u ∈ K.tetraComplex.tets, u.map e.toEmbedding ∈ T := fun u hu => by
    rw [hTm]
    exact Finset.mem_map.2 ⟨u, hu, rfl⟩
  exact ⟨K, e, hfaces, hTm, hmemT, hmapT⟩

/-- The tetrahedra of finite weights on a closed 3-manifold are two at each triangle, joined
through triangles round each vertex and each edge, and contain every simplex. -/
theorem exists_tetrahedronLinks [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (hfin : W.faces.Finite) :
    (∀ t ∈ T, ∀ a ∈ t, (T.filter fun s => t.erase a ⊆ s).card = 2) ∧
      (∀ a, ∀ t ∈ T, ∀ t' ∈ T, a ∈ t → a ∈ t' →
        Relation.ReflTransGen (fun s s' => s ∈ T ∧ s' ∈ T ∧ a ∈ s ∩ s' ∧ 3 ≤ (s ∩ s').card) t t') ∧
      (∀ e : Finset ℕ, e.card = 2 → ∀ t ∈ T, ∀ t' ∈ T, e ⊆ t → e ⊆ t' →
        Relation.ReflTransGen (fun s s' => s ∈ T ∧ s' ∈ T ∧ e ⊆ s ∩ s' ∧ 3 ≤ (s ∩ s').card) t t') ∧
      ∀ s ∈ W.faces, ∃ t ∈ T, s ⊆ t := by
  classical
  obtain ⟨K, e, hfaces, hTm, hmemT, hmapT⟩ := exists_triangulation_tets hT hfin
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have hM : IsTopologicalManifoldWithBoundary 3 M :=
    isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      manifoldInterior_eq_univ_of_chartedSpace
  have hb : manifoldBoundary 3 M = ∅ :=
    manifoldBoundary_eq_empty_iff.2 manifoldInterior_eq_univ_of_chartedSpace
  have hX := K.isPLManifoldSet_geometricComplex hM
  have hdim : ∀ {k s}, s ∈ K.simplicesOfDim k ↔ s ∈ K.complex.faces ∧ s.card = k + 1 :=
    fun {k s} => by simp [Triangulation.simplicesOfDim]
  have hface : ∀ {u F}, u ∈ K.tetraComplex.tets → F ⊆ u → F.card = 3 →
      F ∈ K.complex.faces := fun hu hF hF3 =>
    Triangulation.mem_faces_of_subset_tet hu hF (Finset.card_pos.1 (by omega))
  refine ⟨?_, ?_, ?_, fun s hs => ?_⟩
  · intro t ht a ha
    obtain ⟨u, hu, rfl⟩ := hmemT t ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 ha
    have hc : (u.erase i).card = 3 := by
      rw [Finset.card_erase_of_mem hi, (K.mem_tets.1 hu).2]
    rw [← K.card_tetsAt_eq_two hM hb (hface hu (Finset.erase_subset _ _) hc) hc, hTm,
      Finset.filter_map, Finset.card_map, TetraComplex.tetsAt]
    congr 1
    refine Finset.filter_congr fun v _ => ?_
    show (u.map e.toEmbedding).erase (e.toEmbedding i) ⊆ v.map e.toEmbedding ↔ _
    rw [← Finset.map_erase, Finset.map_subset_map]
  · intro a t ht t' ht' ha ha'
    obtain ⟨u, hu, rfl⟩ := hmemT t ht
    obtain ⟨u', hu', rfl⟩ := hmemT t' ht'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 ha
    refine Relation.ReflTransGen.lift (fun v => v.map e.toEmbedding) (fun v w h => ?_) u u'
      (K.reflTransGen_starAdj_vertex hM hu hu' hi (by simpa using ha'))
    obtain ⟨hv, hw, hiv, hiw, hc⟩ := h
    refine ⟨hmapT v hv, hmapT w hw, ?_, by rw [← Finset.map_inter, Finset.card_map, hc]⟩
    rw [Finset.singleton_subset_iff] at hiv hiw
    simp [hiv, hiw]
  · intro E hE t ht t' ht' hEt hEt'
    obtain ⟨u, hu, rfl⟩ := hmemT t ht
    obtain ⟨u', hu', rfl⟩ := hmemT t' ht'
    obtain ⟨E₀, hE₀u, rfl⟩ := Finset.subset_map_iff.1 hEt
    rw [Finset.card_map] at hE
    rw [Finset.map_subset_map] at hEt'
    let step := fun s s' => s ∈ T ∧ s' ∈ T ∧ E₀.map e.toEmbedding ⊆ s ∩ s' ∧ 3 ≤ (s ∩ s').card
    let d : Finset (Fin K.numVertices) → ZMod 2 := fun v =>
      if Relation.ReflTransGen step (u.map e.toEmbedding) (v.map e.toEmbedding) then 1 else 0
    have hedge : E₀ ∈ K.tetraComplex.edges :=
      (TetraComplex.mem_edges _).2 ⟨u, hu, hE₀u, hE⟩
    have hd := (K.isPseudoManifold_tetraComplex hM).star_connected E₀ hedge d
      (fun F hF s hs r hr => ?_) u (Finset.mem_filter.2 ⟨hu, hE₀u⟩) u'
      (Finset.mem_filter.2 ⟨hu', hEt'⟩)
    · simp only [d, if_pos Relation.ReflTransGen.refl] at hd
      split_ifs at hd with h
      · exact h
      · exact absurd hd one_ne_zero
    · obtain ⟨hF, hEF⟩ := Finset.mem_filter.1 hF
      obtain ⟨hs, hFs⟩ := Finset.mem_filter.1 hs
      obtain ⟨hr, hFr⟩ := Finset.mem_filter.1 hr
      have hF3 := TetraComplex.card_of_mem_triangles hF
      have hstep : ∀ {v w}, v ∈ K.tetraComplex.tets → w ∈ K.tetraComplex.tets → F ⊆ v → F ⊆ w →
          step (v.map e.toEmbedding) (w.map e.toEmbedding) := fun hv hw hFv hFw => by
        refine ⟨hmapT _ hv, hmapT _ hw, ?_, ?_⟩
        · rw [← Finset.map_inter, Finset.map_subset_map]
          exact hEF.trans (Finset.subset_inter hFv hFw)
        · rw [← Finset.map_inter, Finset.card_map, ← hF3]
          exact Finset.card_le_card (Finset.subset_inter hFv hFw)
      exact if_congr ⟨fun h => h.tail (hstep hs hr hFs hFr), fun h => h.tail (hstep hr hs hFr hFs)⟩
        rfl rfl
  · obtain ⟨u, hu, rfl⟩ := (hfaces s).1 hs
    obtain ⟨v, hv, huv⟩ := Triangulation.exists_tet_superset hX hu
    exact ⟨_, hmapT v hv, Finset.map_subset_map.2 huv⟩

end Links

variable [T2Space M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  (P : VertexMaps W) {T : Finset (Finset ℕ)} (hT : ∀ t, t ∈ T ↔ t ∈ W.faces ∧ t.card = 4)
include P hT

omit [ConnectedSpace M] in
/-- The tetrahedra of weights on a closed oriented 3-manifold are two at each triangle, joined
through triangles round each vertex and each edge, with links of the count of a sphere and signs
that cancel across the triangles. -/
theorem exists_sphereLinks (μ : TopManifold.ROrientation ℤ 3 M) (hfin : W.faces.Finite) :
    (∀ t ∈ T, ∀ a ∈ t, (T.filter fun s => t.erase a ⊆ s).card = 2) ∧
      (∀ a, ∀ t ∈ T, ∀ t' ∈ T, a ∈ t → a ∈ t' →
        Relation.ReflTransGen (fun s s' => s ∈ T ∧ s' ∈ T ∧ a ∈ s ∩ s' ∧ 3 ≤ (s ∩ s').card) t t') ∧
      (∀ e : Finset ℕ, e.card = 2 → ∀ t ∈ T, ∀ t' ∈ T, e ⊆ t → e ⊆ t' →
        Relation.ReflTransGen (fun s s' => s ∈ T ∧ s' ∈ T ∧ e ⊆ s ∩ s' ∧ 3 ≤ (s ∩ s').card) t t') ∧
      (∀ a, (∃ t ∈ T, a ∈ t) → (T.filter (a ∈ ·)).card + 4 =
        2 * ((T.biUnion id).filter fun b => b ≠ a ∧ ∃ t ∈ T, a ∈ t ∧ b ∈ t).card) ∧
      ∃ ε : Finset ℕ → ℤ, (∀ t ∈ T, ε t = 1 ∨ ε t = -1) ∧
        ∀ t ∈ T, ∀ t' ∈ T, ∀ a ∈ t, ∀ a' ∈ t', t ≠ t' → t.erase a = t'.erase a' →
          ε t * (-1) ^ (t.filter (· < a)).card +
            ε t' * (-1) ^ (t'.filter (· < a')).card = 0 := by
  classical
  obtain ⟨h1, h2, h3, -⟩ := exists_tetrahedronLinks hT hfin
  obtain ⟨K, e, hfaces, hTm, hmemT, hmapT⟩ := exists_triangulation_tets hT hfin
  have hor := P.isOrientableManifold μ K.homeo
  have hM := hor.1.of_homeomorph K.homeo
  have hb : manifoldBoundary 3 M = ∅ :=
    manifoldBoundary_eq_empty_iff.2 manifoldInterior_eq_univ_of_chartedSpace
  have hX := K.isPLManifoldSet_geometricComplex hM
  have hdim : ∀ {k s}, s ∈ K.simplicesOfDim k ↔ s ∈ K.complex.faces ∧ s.card = k + 1 :=
    fun {k s} => by simp [Triangulation.simplicesOfDim]
  have hface : ∀ {u F}, u ∈ K.tetraComplex.tets → F ⊆ u → F.card = 3 →
      F ∈ K.complex.faces := fun hu hF hF3 =>
    Triangulation.mem_faces_of_subset_tet hu hF (Finset.card_pos.1 (by omega))
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · rintro a ⟨t, ht, hat⟩
    obtain ⟨u, hu, rfl⟩ := hmemT t ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hat
    set S : ℕ → Finset (Finset (Fin K.numVertices)) := fun k =>
      (K.simplicesOfDim k).filter (i ∈ ·)
    have hTv : (T.filter fun s => e.toEmbedding i ∈ s).card = (S 3).card := by
      rw [hTm, Finset.filter_map, Finset.card_map]
      congr 1
      ext v
      simp [S, K.mem_tets, hdim]
    have hFT : (S 2).card * 2 = (S 3).card * 3 := by
      refine Finset.card_mul_eq_card_mul (fun F v => F ⊆ v) (fun F hF => ?_) fun v hv => ?_
      · obtain ⟨hF, hiF⟩ := Finset.mem_filter.1 hF
        obtain ⟨hFf, hFc⟩ := hdim.1 hF
        rw [← K.card_tetsAt_eq_two hM hb hFf hFc, TetraComplex.tetsAt]
        congr 1
        ext v
        simp only [Finset.bipartiteAbove, Finset.mem_filter, S, K.mem_tets, hdim]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 hiF⟩, h.2⟩⟩
      · obtain ⟨hv, hiv⟩ := Finset.mem_filter.1 hv
        obtain ⟨hvf, hvc⟩ := hdim.1 hv
        have hset : Finset.bipartiteBelow (fun F v => F ⊆ v) (S 2) v =
            (v.erase i).image v.erase := by
          ext F
          simp only [Finset.bipartiteBelow, Finset.mem_filter, S, hdim, Finset.mem_image,
            Finset.mem_erase]
          constructor
          · rintro ⟨⟨⟨-, hFc⟩, hiF⟩, hFv⟩
            obtain ⟨j, hj⟩ := Finset.card_eq_one.1 (show (v \ F).card = 1 by
              rw [Finset.card_sdiff_of_subset hFv]; omega)
            have hj' := Finset.mem_sdiff.1 (hj ▸ Finset.mem_singleton_self j : j ∈ v \ F)
            refine ⟨j, ⟨fun h => hj'.2 (h ▸ hiF), hj'.1⟩, ?_⟩
            rw [Finset.erase_eq, ← hj, _root_.sdiff_sdiff_right_self, Finset.inf_eq_inter,
              Finset.inter_eq_right.2 hFv]
          · rintro ⟨j, ⟨hji, hjv⟩, rfl⟩
            have hc : (v.erase j).card = 3 := by rw [Finset.card_erase_of_mem hjv, hvc]
            exact ⟨⟨⟨hface (K.mem_tets.2 ⟨hvf, hvc⟩) (Finset.erase_subset _ _) hc, hc⟩,
              Finset.mem_erase.2 ⟨hji.symm, hiv⟩⟩, Finset.erase_subset _ _⟩
        rw [hset, Finset.card_image_of_injOn (v.erase_injOn.mono fun j hj =>
          Finset.mem_of_mem_erase hj), Finset.card_erase_of_mem hiv, hvc]
    have hN : ((T.biUnion id).filter fun b =>
        b ≠ e.toEmbedding i ∧ ∃ t ∈ T, e.toEmbedding i ∈ t ∧ b ∈ t).card = (S 1).card := by
      let J := Finset.univ.filter fun j => j ≠ i ∧ {i, j} ∈ K.complex.faces
      have hJ : ((T.biUnion id).filter fun b =>
          b ≠ e.toEmbedding i ∧ ∃ t ∈ T, e.toEmbedding i ∈ t ∧ b ∈ t) = J.map e.toEmbedding := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_biUnion, id, Finset.mem_map, J, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨-, hb, t, ht, hit, hbt⟩
          obtain ⟨v, hv, rfl⟩ := hmemT t ht
          obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hbt
          exact ⟨j, ⟨fun h => hb (h ▸ rfl), Triangulation.mem_faces_of_subset_tet hv
            (Finset.insert_subset (by simpa using hit) (Finset.singleton_subset_iff.2 hj))
            (Finset.insert_nonempty _ _)⟩, rfl⟩
        · rintro ⟨j, ⟨hji, hij⟩, rfl⟩
          obtain ⟨v, hv, hsub⟩ := Triangulation.exists_tet_superset hX hij
          have hiv : i ∈ v := hsub (by simp)
          have hjv : j ∈ v := hsub (by simp)
          exact ⟨⟨_, hmapT v hv, Finset.mem_map_of_mem _ hjv⟩, fun h => hji (e.injective h),
            _, hmapT v hv, Finset.mem_map_of_mem _ hiv, Finset.mem_map_of_mem _ hjv⟩
      rw [hJ, Finset.card_map]
      refine Finset.card_bij (fun j _ => {i, j}) (fun j hj => ?_) (fun j hj k hk h => ?_)
        fun s hs => ?_
      · obtain ⟨hji, hij⟩ := (Finset.mem_filter.1 hj).2
        exact Finset.mem_filter.2 ⟨hdim.2 ⟨hij, Finset.card_pair hji.symm⟩, by simp⟩
      · have : j ∈ ({i, k} : Finset _) := h ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        exact this.resolve_left (Finset.mem_filter.1 hj).2.1
      · obtain ⟨hs, his⟩ := Finset.mem_filter.1 hs
        obtain ⟨hsf, hsc⟩ := hdim.1 hs
        obtain ⟨j, hj⟩ := Finset.card_eq_one.1 (show (s.erase i).card = 1 by
          rw [Finset.card_erase_of_mem his, hsc])
        have hsj : s = {i, j} := by rw [← hj, Finset.insert_erase his]
        have hji : j ≠ i := (Finset.mem_erase.1 (hj ▸ Finset.mem_singleton_self j)).1
        exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hji, hsj ▸ hsf⟩, hsj.symm⟩
    have hχ := K.card_faces_at_vertex hM hb i
    rw [hTv, hN]
    simp only [S] at hFT ⊢
    omega
  · obtain ⟨ε, hε⟩ := K.exists_isOrientation_of_injective hor K.homeo.symm.continuous
      K.homeo.symm.injective
    let ε' : Finset ℕ → ℤ := fun t =>
      if ε (t.preimage e e.injective.injOn) = 0 then 1 else -1
    have hpre : ∀ v : Finset (Fin K.numVertices),
        (v.map e.toEmbedding).preimage e e.injective.injOn = v :=
      fun v => Finset.preimage_map e.toEmbedding v
    refine ⟨ε', fun t _ => ite_eq_or_eq _ _ _, fun t ht t' ht' a ha a' ha' hne heq => ?_⟩
    obtain ⟨u, hu, rfl⟩ := hmemT t ht
    obtain ⟨u', hu', rfl⟩ := hmemT t' ht'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 ha
    obtain ⟨i', hi', rfl⟩ := Finset.mem_map.1 ha'
    rw [← Finset.map_erase, ← Finset.map_erase, Finset.map_inj] at heq
    have hsign : ∀ (v : Finset (Fin K.numVertices)) (j), j ∈ v →
        TetraComplex.faceSign v (v.erase j) =
          (((v.map e.toEmbedding).filter (· < e.toEmbedding j)).card : ZMod 2) := fun v j hj => by
      rw [TetraComplex.faceSign, Finset.sdiff_erase hj, Finset.sdiff_self]
      simp only [insert_empty_eq, Finset.sum_singleton, Finset.sum_boole]
      rw [Finset.filter_map, Finset.card_map]
      congr 2
      ext w
      simp only [Finset.mem_filter, Finset.mem_erase, Function.comp_apply]
      exact ⟨fun h => ⟨h.1.2, e.lt_iff_lt.2 h.2⟩,
        fun h => ⟨⟨(e.lt_iff_lt.1 h.2).ne, h.1⟩, e.lt_iff_lt.1 h.2⟩⟩
    have hc : (u.erase i).card = 3 := by
      rw [Finset.card_erase_of_mem hi, (K.mem_tets.1 hu).2]
    have h := hε _ ((Triangulation.mem_triangles_iff hX).2
      ⟨hface hu (Finset.erase_subset _ _) hc, hc⟩)
      u (Finset.mem_filter.2 ⟨hu, Finset.erase_subset _ _⟩)
      u' (Finset.mem_filter.2 ⟨hu', heq ▸ Finset.erase_subset _ _⟩) fun h => hne (h ▸ rfl)
    rw [hsign u i hi, heq, hsign u' i' hi'] at h
    simp only [ε', hpre]
    exact sign_add_eq_zero h

end QuantumHyperbolic
