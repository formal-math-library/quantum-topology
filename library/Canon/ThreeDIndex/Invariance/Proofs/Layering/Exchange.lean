/-
Exchanging disjoint flips of a triangulated polygon.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Layering.Triangles
import Canon.ThreeDIndex.Invariance.Proofs.Subordination
import Mathlib.Analysis.Convex.Topology

/-!
# Exchanging flips

A triangle of one triangulation of a polygon is covered by the triangles of another one that are
not other triangles of the first.  So two flips on quadrilaterals with at most two common vertices
may be made in either order: the triangulation between them is a triangulation.

## Main results

* `SpineCalculus.isPolygonTriangulation_of_isLayered`: the faces of a pillow are triangulated.
* `SpineCalculus.exists_mem_convexHull_sdiff`: what covers a triangle in another triangulation.
* `SpineCalculus.isPolygonTriangulation_exchange`: flips apart from each other commute.
-/

noncomputable section

open Set Hyperbolic TuraevViro TuraevViro.GluedTetrahedra
open scoped Manifold Classical Topology

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {T : GluedTetrahedra M} {S : CompleteStructure ↥((𝓡∂ 3).interior M)}
  {v : T.Lift S → Fin 4 → OnePoint ℂ} {F : Set (OnePoint ℂ)}
  {X Y : Set (T.Lift S × Fin 4)}

/-- The two faces of a layered pillow are triangulated. -/
theorem isPolygonTriangulation_of_isLayered {l : List (T.Lift S)} (h : IsLayered v F X l Y) :
    IsPolygonTriangulation v F X ∧ IsPolygonTriangulation v F Y := by
  induction h with
  | nil hX hY _ => exact ⟨hX, hY⟩
  | cons hX _ _ _ _ _ _ ih => exact ⟨hX, ih.2⟩

/-- A triangulation has finitely many triangles. -/
theorem finite_of_isPolygonTriangulation (h : IsPolygonTriangulation v F X) : X.Finite := by
  refine Finite.of_finite_image ((finite_of_ncard_pos (s := F) ?_).powerset.subset ?_) h.2.1
  · exact lt_of_lt_of_le (by norm_num) h.1
  · rintro _ ⟨s, hs, rfl⟩
    exact (h.2.2.1 s hs).1

/-- A triangle lies in the hull of the polygon. -/
theorem convexHull_subset_of_isPolygonTriangulation (h : IsPolygonTriangulation v F X)
    {s : T.Lift S × Fin 4} (hs : s ∈ X) :
    convexHull ℝ (kleinPoint '' sideVertices v s) ⊆ convexHull ℝ (kleinPoint '' F) :=
  convexHull_mono (image_mono (h.2.2.1 s hs).1)

/-- Every point of the polygon is in a triangle. -/
theorem exists_triangle_of_isPolygonTriangulation (h : IsPolygonTriangulation v F X)
    {u : Fin 3 → ℝ} (hu : u ∈ convexHull ℝ (kleinPoint '' F)) :
    ∃ s ∈ X, u ∈ convexHull ℝ (kleinPoint '' sideVertices v s) := by
  rw [← h.2.2.2.1] at hu
  simpa only [mem_iUnion, exists_prop] using hu

/-- **A triangle of one triangulation is covered** by the triangles of another that are not
other triangles of the first. -/
theorem exists_mem_convexHull_sdiff (hX : IsPolygonTriangulation v F X)
    (hY : IsPolygonTriangulation v F Y) {z : T.Lift S × Fin 4} (hz : z ∈ X) {u : Fin 3 → ℝ}
    (hu : u ∈ convexHull ℝ (kleinPoint '' sideVertices v z)) :
    ∃ y ∈ Y, (y ∈ X → y = z) ∧ u ∈ convexHull ℝ (kleinPoint '' sideVertices v y) := by
  set W : Set (Fin 3 → ℝ) := ⋃ y ∈ {y ∈ Y | y ∈ X → y = z},
    convexHull ℝ (kleinPoint '' sideVertices v y)
  have hW : IsClosed W := (finite_of_isPolygonTriangulation hY).sep _ |>.isClosed_biUnion fun y _ =>
    (((toFinite {a : Fin 4 | a ≠ y.2}).image _).image _).isClosed_convexHull ℝ
  suffices huW : u ∈ W by
    simp only [W, mem_iUnion, exists_prop, mem_ofPred_eq] at huW
    obtain ⟨y, ⟨hy, hyX⟩, h⟩ := huW
    exact ⟨y, hy, hyX, h⟩
  obtain ⟨p, q, r, hpq, hpr, hqr, hG⟩ := ncard_eq_three.1 (hX.2.2.1 z hz).2
  set w : Fin 3 → ℝ :=
    (1 / 3 : ℝ) • kleinPoint p + (1 / 3 : ℝ) • kleinPoint q + (1 / 3 : ℝ) • kleinPoint r with hwdef
  have hC : Convex ℝ (convexHull ℝ (kleinPoint '' sideVertices v z)) := convex_convexHull ℝ _
  have hmem : ∀ x ∈ sideVertices v z, kleinPoint x ∈
      convexHull ℝ (kleinPoint '' sideVertices v z) :=
    fun x hx => subset_convexHull ℝ _ (mem_image_of_mem _ hx)
  have hw : w ∈ convexHull ℝ (kleinPoint '' sideVertices v z) := by
    have := hC.sum_mem (t := Finset.univ (α := Fin 3)) (w := fun _ => (1 / 3 : ℝ))
      (z := ![kleinPoint p, kleinPoint q, kleinPoint r]) (fun _ _ => by norm_num) (by simp)
      fun i _ => by fin_cases i <;> simp <;> exact hmem _ (by simp [hG])
    simpa [Fin.sum_univ_three, hwdef] using this
  -- the points of the open segment towards the centroid are in no other triangle of `X`
  have hseg : ∀ t ∈ Ioc (0 : ℝ) 1, (1 - t) • u + t • w ∈ W := by
    rintro t ⟨ht0, ht1⟩
    have hut := hC hu hw (sub_nonneg.2 ht1) ht0.le (sub_add_cancel 1 t)
    obtain ⟨y, hy, huy⟩ := exists_triangle_of_isPolygonTriangulation hY
      (convexHull_subset_of_isPolygonTriangulation hX hz hut)
    refine mem_biUnion (x := y) ⟨hy, fun hyX => by_contra fun hyz => ?_⟩ huy
    obtain ⟨o, hoz, hoy⟩ : ∃ o ∈ sideVertices v z, o ∉ sideVertices v y := by
      by_contra! hall
      refine hyz (hX.2.1 hyX hz (eq_of_subset_of_ncard_le hall ?_
        ((toFinite {c : Fin 4 | c ≠ y.2}).image _)).symm)
      rw [(hX.2.2.1 y hyX).2, (hX.2.2.1 z hz).2]
    let G : Finset (OnePoint ℂ) := {p, q, r}
    have hGz : ∀ {x}, x ∈ G ↔ x ∈ sideVertices v z := by intro x; simp [G, hG]
    obtain ⟨f, hf1, hf0⟩ := exists_triangle_coord (G := G) Finset.card_le_three (hGz.2 hoz)
    have hzero : ∀ x ∈ convexHull ℝ (kleinPoint '' (sideVertices v z ∩ sideVertices v y)),
        f x = 0 := fun x hx => convexHull_min (t := f ⁻¹' {0})
      (by rintro _ ⟨a, ha, rfl⟩; exact hf0 a (hGz.2 ha.1) fun e => hoy (e ▸ ha.2))
      ((convex_singleton (0 : ℝ)).affine_preimage f) hx
    have hnn : 0 ≤ f u := convexHull_min (t := f ⁻¹' Ici 0)
      (by
        rintro _ ⟨a, ha, rfl⟩
        by_cases e : a = o
        · exact (e ▸ hf1).ge.trans' zero_le_one
        · exact (hf0 a (hGz.2 ha) e).ge)
      ((convex_Ici (0 : ℝ)).affine_preimage f) hu
    have hone : 0 < f w := by
      have : f w = (1 / 3) * f (kleinPoint p) + (1 / 3) * f (kleinPoint q) +
          (1 / 3) * f (kleinPoint r) := by
        have e : ∀ x, f x = f.linear x + f 0 := fun x => congrFun f.decomp x
        rw [e w, e (kleinPoint p), e (kleinPoint q), e (kleinPoint r)]
        simp only [hwdef, map_add, map_smul, smul_eq_mul]
        ring
      rw [this]
      have hval : ∀ a ∈ G, f (kleinPoint a) = if a = o then 1 else 0 := fun a ha => by
        split_ifs with e
        exacts [e ▸ hf1, hf0 a ha e]
      rw [hval p (by simp [G]), hval q (by simp [G]), hval r (by simp [G])]
      rcases (by simpa [G] using hGz.2 hoz : o = p ∨ o = q ∨ o = r) with rfl | rfl | rfl <;>
        simp [hpq, hpr, hqr, hpq.symm, hpr.symm, hqr.symm]
    have h0 := hzero _ (hX.2.2.2.2 z hz y hyX ⟨hut, huy⟩)
    rw [Convex.combo_affine_apply (sub_add_cancel 1 t), smul_eq_mul, smul_eq_mul] at h0
    have := mul_nonneg (sub_nonneg.2 ht1) hnn
    have := mul_pos ht0 hone
    linarith
  have hlim : Filter.Tendsto (fun t : ℝ => (1 - t) • u + t • w) (𝓝[>] 0) (𝓝 u) := by
    have : Continuous fun t : ℝ => (1 - t) • u + t • w := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact hW.mem_of_tendsto hlim (Filter.eventually_of_mem (Ioc_mem_nhdsGT one_pos) hseg)

/-- **Flips apart from each other commute.** If `X` turns into `X₁ = (X \ a) ∪ A` and this into
`(X₁ \ b) ∪ B`, the triangles `a`, `A` lying in a set `C` and `b`, `B` in a set `D` with at most
two common points, then the flip of `b` can come first. -/
theorem isPolygonTriangulation_exchange {a b A B : Set (T.Lift S × Fin 4)}
    {C D : Set (OnePoint ℂ)} (hX : IsPolygonTriangulation v F X)
    (hX₁ : IsPolygonTriangulation v F ((X \ a) ∪ A))
    (hX₂ : IsPolygonTriangulation v F (((X \ a) ∪ A) \ b ∪ B))
    (ha : a ⊆ X) (hb : b ⊆ X \ a) (hC : ∀ z ∈ a ∪ A, sideVertices v z ⊆ C)
    (hD : ∀ z ∈ b ∪ B, sideVertices v z ⊆ D) (hfin : C.Finite) (hCD : (C ∩ D).ncard ≤ 2) :
    IsPolygonTriangulation v F ((X \ b) ∪ B) := by
  obtain ⟨h3, hinj, hcard, hcover, hmeet⟩ := id hX
  -- no triangle lies both in `C` and in `D`
  have hno : ∀ {z w : T.Lift S × Fin 4}, sideVertices v z ⊆ C → sideVertices v w ⊆ D →
      (sideVertices v z).ncard = 3 → sideVertices v z ≠ sideVertices v w := fun hz hw h e =>
    absurd (ncard_le_ncard (subset_inter hz (e ▸ hw)) (hfin.inter_of_left _)) (by omega)
  have hAb : ∀ {z}, z ∈ A → z ∉ b := fun {z} hzA hzb => hno (hC z (.inr hzA)) (hD z (.inl hzb))
    (hX₁.2.2.1 z (.inr hzA)).2 rfl
  have hB : ∀ {w}, w ∈ B → w ∈ ((X \ a) ∪ A) \ b ∪ B := fun h => .inr h
  have hrest : ∀ {z}, z ∈ X → z ∉ a → z ∉ b → z ∈ ((X \ a) ∪ A) \ b ∪ B := fun h1 h2 h3 =>
    .inl ⟨.inl ⟨h1, h2⟩, h3⟩
  -- a removed triangle meets an added one in a common face
  have hmixed : ∀ z ∈ a, ∀ w ∈ B, convexHull ℝ (kleinPoint '' sideVertices v z) ∩
      convexHull ℝ (kleinPoint '' sideVertices v w) ⊆
        convexHull ℝ (kleinPoint '' (sideVertices v z ∩ sideVertices v w)) := by
    rintro z hz w hw u ⟨huz, huw⟩
    obtain ⟨t, ht, ht', hut⟩ := exists_mem_convexHull_sdiff hX₂ hX₁ (hB hw) huw
    obtain ⟨y, hy, hy', huy⟩ := exists_mem_convexHull_sdiff hX hX₁ (ha hz) huz
    by_cases hwt : t = w
    · subst hwt
      rcases ht with ht | ht
      · exact hmeet z (ha hz) t ht.1 ⟨huz, huw⟩
      · exact absurd rfl (hno (hC t (.inr ht)) (hD t (.inr hw)) (hX₁.2.2.1 t (.inr ht)).2)
    have htb : t ∈ b := by_contra fun htb => hwt (ht' (.inl ⟨ht, htb⟩))
    have hyA : y ∈ A := hy.resolve_left fun h => h.2 (hy' h.1 ▸ hz)
    have h1 := hmeet z (ha hz) t (hb htb).1 ⟨huz, hut⟩
    have h2 := hX₂.2.2.2.2 y (.inl ⟨.inr hyA, hAb hyA⟩) w (hB hw) ⟨huy, huw⟩
    have h12 := convexHull_kleinPoint_inter_subset (C := C ∩ D) (hfin.inter_of_left _)
      (by omega) (inter_subset_inter (hC z (.inl hz)) (hD t (.inl htb)))
      (inter_subset_inter (hC y (.inr hyA)) (hD w (.inr hw))) (And.intro h1 h2)
    refine convexHull_mono (image_mono ?_) h12
    exact fun x hx => ⟨hx.1.1, hx.2.2⟩
  have hpair : ∀ z ∈ X, z ∉ b → ∀ w ∈ B, convexHull ℝ (kleinPoint '' sideVertices v z) ∩
      convexHull ℝ (kleinPoint '' sideVertices v w) ⊆
        convexHull ℝ (kleinPoint '' (sideVertices v z ∩ sideVertices v w)) ∧
      (sideVertices v z = sideVertices v w → z = w) := fun z hzX hzb w hw => by
    by_cases hza : z ∈ a
    · exact ⟨hmixed z hza w hw, fun e =>
        absurd e (hno (hC z (.inl hza)) (hD w (.inr hw)) (hcard z hzX).2)⟩
    · exact ⟨hX₂.2.2.2.2 z (hrest hzX hza hzb) w (hB hw),
        fun e => hX₂.2.1 (hrest hzX hza hzb) (hB hw) e⟩
  refine ⟨h3, ?_, ?_, ?_, ?_⟩
  · rintro z (⟨hz, hzb⟩ | hz) w (⟨hw, hwb⟩ | hw) e
    exacts [hinj hz hw e, (hpair z hz hzb w hw).2 e, ((hpair w hw hwb z hz).2 e.symm).symm,
      hX₂.2.1 (hB hz) (hB hw) e]
  · rintro z (⟨hz, -⟩ | hz)
    exacts [hcard z hz, hX₂.2.2.1 z (hB hz)]
  · refine subset_antisymm (iUnion₂_subset ?_) fun u hu => ?_
    · rintro z (⟨hz, -⟩ | hz)
      exacts [convexHull_subset_of_isPolygonTriangulation hX hz,
        convexHull_subset_of_isPolygonTriangulation hX₂ (hB hz)]
    obtain ⟨z, hz, huz⟩ := exists_triangle_of_isPolygonTriangulation hX hu
    by_cases hzb : z ∈ b
    swap
    · exact mem_biUnion (x := z) (.inl ⟨hz, hzb⟩) huz
    -- the triangles of `b` are covered by those of `B`
    obtain ⟨y, hy, hy', huy⟩ := exists_mem_convexHull_sdiff hX₁ hX₂ (.inl (hb hzb)) huz
    refine mem_biUnion (x := y) (.inr (hy.resolve_left fun h => ?_)) huy
    exact h.2 (hy' h.1 ▸ hzb)
  · rintro z (⟨hz, hzb⟩ | hz) w (⟨hw, hwb⟩ | hw)
    · exact hmeet z hz w hw
    · exact (hpair z hz hzb w hw).1
    · rw [inter_comm, inter_comm (sideVertices v z)]
      exact (hpair w hw hwb z hz).1
    · exact hX₂.2.2.2.2 z (hB hz) w (hB hw)

end SpineCalculus

end
