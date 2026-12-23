import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.BoundaryBackPiece
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.Reduction

/-!
# Simple diagrams are isotopic to diagrams in normal position

A simple stated diagram with positive order is carried, by a motion of the surface fixed near the
boundary and a change of heights away from the ends, to one in normal position with the same ends:
a back piece left on a boundary edge would be a trivial arc.

## Main results

* `Canon.Skein.Tangle.isTrivialArc_of_halfDisc`
* `Canon.IdealTriangulation.IsEmptyBackPiece.exists_isTrivialArc`
* `Canon.SurfaceGluing.exists_family_isNormal`
* `Canon.SurfaceGluing.exists_isIsotopic_isNormal`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {T : Tangle F}

/-- An arc whose image under a diffeomorphism is trivial is trivial. -/
lemma Tangle.IsTrivialArc.of_map {F' : Type*} [TopologicalSpace F']
    [ChartedSpace (EuclideanHalfSpace 2) F'] [IsManifold (𝓡∂ 2) ∞ F']
    {ψ : F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F'} {i : Fin T.numArcs}
    (h : (T.map ψ).IsTrivialArc i) : T.IsTrivialArc i := by
  obtain ⟨H, hH, h0, h1, he, hav⟩ := h
  refine ⟨ψ.symm ∘ H, ψ.symm.continuous.comp_continuousOn hH, fun t ht => ?_, fun t ht => ?_,
    fun s hs => ⟨?_, ?_⟩, fun q hq => ⟨fun j u e => (hav q hq).1 j u ?_,
      fun j hj u hu e => (hav q hq).2 j hj u hu ?_⟩⟩
  · exact (congrArg ψ.symm (h0 t ht)).trans (ψ.symm_apply_apply _)
  · exact ((ψ.symm.isLocalDiffeomorph (H (1, t))).isBoundaryPoint_iff (by simp)).1 (h1 t ht)
  · exact (congrArg ψ.symm (he s hs).1).trans (ψ.symm_apply_apply _)
  · exact (congrArg ψ.symm (he s hs).2).trans (ψ.symm_apply_apply _)
  · exact (ψ.apply_symm_apply (H q)).symm.trans (congrArg ψ e)
  · exact (ψ.apply_symm_apply (H q)).symm.trans (congrArg ψ e)

/-- **An arc that cuts off an empty half disc is trivial.** In the half disc it moves to the
boundary by a straight homotopy. -/
theorem Tangle.isTrivialArc_of_halfDisc {S : MarkedSurface} {α : Tangle S.punctured}
    (hd : α.IsEmbeddedDiagram) {i : Fin α.numArcs} {g : Metric.closedBall (0 : ℂ) 1 → S.carrier}
    (hg : Topology.IsEmbedding g)
    (hup : (fun t => ((α.arc i t).proj.1 : S.carrier)) '' Icc 0 1 =
      g '' {w | ‖(w : ℂ)‖ = 1 ∧ 0 ≤ (w : ℂ).im})
    (hlow : g '' {w | ‖(w : ℂ)‖ = 1 ∧ (w : ℂ).im ≤ 0} ⊆ S.boundary)
    (hm : ∀ x ∈ range g, x ∉ S.marked)
    (hover : ∀ k ∈ α.image, (k.1 : S.carrier) ∈ range g →
      k ∈ (fun t => (α.arc i t).proj) '' Icc 0 1) : α.IsTrivialArc i := by
  set γ : ℝ → S.carrier := fun t => ((α.arc i t).proj.1 : S.carrier)
  have hγ : ContinuousOn γ (Icc 0 1) := IdealTriangulation.continuousOn_strandShadow (α := α)
      (.inr i)
  have hbd : ∀ w : Metric.closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ = 1 → (w : ℂ).im ≤ 0 →
      g w ∈ S.boundary := fun w h h' => hlow ⟨w, ⟨h, h'⟩, rfl⟩
  have hpre : ∀ t : Icc (0 : ℝ) 1, ∃ w, g w = γ t ∧ ‖(w : ℂ)‖ = 1 ∧ 0 ≤ (w : ℂ).im :=
    fun t => by
      obtain ⟨w, hw, e⟩ := hup.subset (mem_image_of_mem _ t.2)
      exact ⟨w, e, hw⟩
  choose φ hφg hφ1 hφim using hpre
  have hφ : Continuous φ := hg.isInducing.continuous_iff.2 (by
    rw [show g ∘ φ = (Icc (0 : ℝ) 1).domRestrict γ from funext hφg]
    exact hγ.domRestrict)
  -- the corners of the half disc are the ends of the arc
  have hcorner : ∀ r : ℝ, r = 1 ∨ r = -1 → ∃ t : Icc (0 : ℝ) 1,
      ((t : ℝ) = 0 ∨ (t : ℝ) = 1) ∧ (φ t : ℂ) = r := by
    intro r hr
    have hr1 : ‖(r : ℂ)‖ = 1 := by rcases hr with rfl | rfl <;> simp
    set w : Metric.closedBall (0 : ℂ) 1 := ⟨r, mem_closedBall_zero_iff.2 hr1.le⟩
    obtain ⟨t, ht, e⟩ := hup.superset ⟨w, ⟨hr1, by simp [w]⟩, rfl⟩
    refine ⟨⟨t, ht⟩, ?_, congrArg Subtype.val (hg.injective ((hφg _).trans e) : φ _ = w)⟩
    have hwb : γ t ∈ S.boundary := e.symm ▸ hbd w hr1 (by simp [w])
    by_contra hne
    have ht' : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨ht.1.lt_of_ne fun h => hne (.inl h.symm), ht.2.lt_of_ne fun h => hne (.inr h)⟩
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (α.isTangleBand.arc_interior i t ht')
      ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 hwb)
  have him : ∀ t : Icc (0 : ℝ) 1, (t : ℝ) = 0 ∨ (t : ℝ) = 1 → (φ t : ℂ).im = 0 := by
    obtain ⟨t₁, ht₁, e₁⟩ := hcorner 1 (.inl rfl)
    obtain ⟨t₂, ht₂, e₂⟩ := hcorner (-1) (.inr rfl)
    have hne : (t₁ : ℝ) ≠ t₂ := fun h => by
      rw [Subtype.ext h, e₂] at e₁
      norm_num at e₁
    intro t ht
    obtain h | h : t = t₁ ∨ t = t₂ := by
      rcases ht with h | h <;> rcases ht₁ with h₁ | h₁ <;> rcases ht₂ with h₂ | h₂ <;>
        first
          | exact .inl (Subtype.ext (h.trans h₁.symm))
          | exact .inr (Subtype.ext (h.trans h₂.symm))
          | exact absurd (h₁.trans h₂.symm) hne
    · simp [h, e₁]
    · simp [h, e₂]
  set pr : ℝ → Icc (0 : ℝ) 1 := projIcc 0 1 zero_le_one
  have hpr : ∀ t (ht : t ∈ Icc (0 : ℝ) 1), pr t = ⟨t, ht⟩ := fun t ht => projIcc_of_mem _ ht
  let v : ℝ × ℝ → ℂ := fun q =>
    ⟨(φ (pr q.2) : ℂ).re, (1 - 2 * (pr q.1 : ℝ)) * (φ (pr q.2) : ℂ).im⟩
  have hv : ∀ q, v q ∈ Metric.closedBall (0 : ℂ) 1 := fun q => by
    have h1 : (φ (pr q.2) : ℂ).re ^ 2 + (φ (pr q.2) : ℂ).im ^ 2 = 1 := by
      have := Complex.sq_norm (φ (pr q.2) : ℂ)
      rw [hφ1, Complex.normSq_apply] at this
      linarith
    have h2 : (1 - 2 * (pr q.1 : ℝ)) ^ 2 ≤ 1 := by nlinarith [(pr q.1).2.1, (pr q.1).2.2]
    have h3 : ‖v q‖ ^ 2 ≤ 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      show (φ (pr q.2) : ℂ).re * (φ (pr q.2) : ℂ).re +
        (1 - 2 * (pr q.1 : ℝ)) * (φ (pr q.2) : ℂ).im *
          ((1 - 2 * (pr q.1 : ℝ)) * (φ (pr q.2) : ℂ).im) ≤ 1
      nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (φ (pr q.2) : ℂ).im)]
    simpa using (abs_le_one_iff_mul_self_le_one.2 (by nlinarith [h3]) : |‖v q‖| ≤ 1)
  have hvc : Continuous v := by
    have : v = fun q => ((φ (pr q.2) : ℂ).re : ℂ) +
        (((1 - 2 * (pr q.1 : ℝ)) * (φ (pr q.2) : ℂ).im : ℝ) : ℂ) * Complex.I :=
      funext fun q => (Complex.re_add_im (v q)).symm
    rw [this]
    have hpc : Continuous pr := continuous_projIcc
    fun_prop
  set K : ℝ × ℝ → S.punctured := fun q => ⟨g ⟨v q, hv q⟩, hm _ ⟨_, rfl⟩⟩
  have hend : ∀ {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (q : ℝ × ℝ), v q = φ ⟨t, ht⟩ →
      K q = (α.arc i t).proj.1 := fun {t} ht q e =>
    Subtype.ext ((congrArg g (Subtype.ext e)).trans (hφg ⟨t, ht⟩))
  have hfix : ∀ {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1), t = 0 ∨ t = 1 → ∀ s, v (s, t) = φ ⟨t, ht⟩ := by
    refine fun {t} ht h s => Complex.ext ?_ ?_ <;>
      simp only [v, hpr t ht, him ⟨t, ht⟩ h, mul_zero]
  refine ⟨K, ?_, fun t ht => hend ht (0, t) ?_, fun t ht => ?_, fun s hs =>
    ⟨hend (by simp) (s, 0) ?_, hend (by simp) (s, 1) ?_⟩, fun q _ => ⟨fun j u e => ?_,
      fun j hj u hu e => ?_⟩⟩
  · exact ((hg.continuous.comp (hvc.subtype_mk hv)).subtype_mk _).continuousOn
  · simp [v, hpr t ht, hpr 0 (by simp)]
  · refine (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 (hbd ⟨v (1, t), hv _⟩ ?_ ?_)
    · show ‖v (1, t)‖ = 1
      rw [show v (1, t) = starRingEnd ℂ (φ (pr t)) by
        refine Complex.ext ?_ ?_ <;> norm_num [v, hpr 1 (by simp)]]
      simp [hφ1]
    · norm_num [v, hpr 1 (by simp), hφim]
  · exact hfix _ (.inl rfl) s
  · exact hfix _ (.inr rfl) s
  · obtain ⟨r, hr, hr'⟩ := hover ((α.loop j u).proj)
      ⟨α.loop j u, .inl (mem_iUnion.2 ⟨j, u, rfl⟩), rfl⟩
      (congrArg Subtype.val e ▸ mem_range_self _)
    exact hd.2.2.2.1 j i u r hr (congrArg Prod.fst hr').symm
  · obtain ⟨r, hr, hr'⟩ := hover ((α.arc j u).proj)
      ⟨α.arc j u, .inr (mem_iUnion.2 ⟨j, u, hu, rfl⟩), rfl⟩
      (congrArg Subtype.val e ▸ mem_range_self _)
    exact hj (hd.2.2.2.2 j i u hu r hr (congrArg Prod.fst hr').symm).1

end Canon.Skein

namespace Canon.IdealTriangulation

open Skein

variable {S : MarkedSurface} {T : IdealTriangulation S} {p : Fin T.numFaces × Fin 3}
  {z : ℝ → EuclideanPlane} {a b : ℝ}

/-- **An empty back piece at a boundary edge is a trivial arc.** -/
theorem IsEmptyBackPiece.exists_isTrivialArc {α : Tangle S.punctured}
    {c : Fin α.numLoops ⊕ Fin α.numArcs} (hz : T.IsEmptyBackPiece α c a b p z)
    (hd : α.IsEmbeddedDiagram) (hloop : ∀ l, ¬α.IsTrivialLoop l)
    (hb : T.gluing.IsBoundarySide p) : ∃ i, α.IsTrivialArc i := by
  obtain ⟨i, g, hg, hup, hlow, hm, hover⟩ := hz.exists_halfDisc hd hloop hb
  exact ⟨i, Tangle.isTrivialArc_of_halfDisc hd hg hup
    (hlow.trans fun x hx => (T.gluing_isBoundaryEdge_iff _).1 hb hx) hm hover⟩

end Canon.IdealTriangulation

namespace Canon.SurfaceGluing

open Skein IdealTriangulation

variable {S : MarkedSurface} {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}

/-- **A simple diagram moves to normal position.** -/
theorem exists_family_isNormal (htri : ∀ k, (G.piece k).IsIdealTriangle)
    (hG : G.IsCompatible T Tp π) {α : Tangle S.punctured} (hα : α.IsSimple) :
    ∃ Φ : ℝ → S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured,
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun q : ℝ × S.punctured => Φ q.1 q.2) ∧
      (∀ x, Φ 0 x = x) ∧
      (∀ x : S.punctured, (x : S.carrier) ∈ S.boundary → ∀ᶠ y in 𝓝 x, ∀ s, Φ s y = y) ∧
      T.IsTransverseTangle (α.map (Φ 1)) ∧
      ∃ H : (α.map (Φ 1)).Heights,
        (∀ q : α.End, H.arcHeight q.1 (endTime q.2) = (α.endPoint q).height) ∧
        ∃ β, G.IsNormal Tp (H.tangle (hα.1.map (Φ 1)).isVertical) β := by
  obtain ⟨Φ, hΦ, hΦ0, hΦb, hΦt, hcase | ⟨i, p, z, hb, hz⟩⟩ :=
    exists_isNormal_or_returning htri hG hα.1 hα.2.1
  · exact ⟨Φ, hΦ, hΦ0, hΦb, hΦt, hcase⟩
  · obtain ⟨j, hj⟩ := hz.exists_isTrivialArc (hα.1.map (Φ 1))
      (fun l hl => hα.2.1 l hl.of_map) ((T.gluing_isBoundaryEdge_iff _).2 hb)
    exact absurd hj.of_map (hα.2.2 j)

/-- **A positively ordered simple stated diagram is isotopic to one in normal position**, with its
ends, their order and their signs kept. -/
theorem exists_isIsotopic_isNormal (htri : ∀ k, (G.piece k).IsIdealTriangle)
    (hG : G.IsCompatible T Tp π) (α : StatedTangle S.punctured) (hs : α.IsSimple)
    (hp : α.IsPositivelyOrdered) :
    ∃ (α' : StatedTangle S.punctured) (β : ∀ k, Tangle (G.piece k).punctured),
      α.IsIsotopic α' ∧ α'.IsPositivelyOrdered ∧ G.IsNormal Tp α'.toTangle β ∧
      ∃ e : α'.End ≃ α.End, ∀ q, α'.state q = α.state (e q) ∧
        (α'.endPoint q).proj = (α.endPoint (e q)).proj := by
  obtain ⟨Φ, hΦ, hΦ0, hΦb, -, H, hH, β, hβ⟩ := exists_family_isNormal htri hG hs
  have hv := (hs.1.map (Φ 1)).isVertical
  let α' : StatedTangle S.punctured := ⟨H.tangle hv, (α.map (Φ 1)).state⟩
  have hend : ∀ q : α.End, (α'.endPoint q).proj = (α.endPoint q).proj := fun q => by
    refine (congrArg (·.proj)
      (H.pointAt_tangle hv ((Tangle.map α.toTangle (Φ 1)).endParam q))).trans ?_
    rw [proj_vertPoint]
    refine Prod.ext ?_ (hH q)
    show Φ 1 (α.endPoint q).proj.1 = (α.endPoint q).proj.1
    exact (hΦb _ ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1
      (α.isTangleBand.end_boundary q.1 q.2))).self_of_nhds 1
  refine ⟨α', β, .trans _ _ _ (StatedTangle.isIsotopic_map_family hΦ hΦ0 α)
    (Tangle.Heights.isIsotopic (α.map (Φ 1)) H hv), fun q q' h => ?_, hβ,
    Equiv.refl _, fun q => ⟨rfl, hend q⟩⟩
  show (α'.endPoint q).proj.2 < (α'.endPoint q').proj.2
  rw [hend q, hend q']
  rw [hend q, hend q'] at h
  exact hp q q' h

end Canon.SurfaceGluing

end
