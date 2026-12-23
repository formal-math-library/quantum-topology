import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.AdmissibleStep
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.Basic
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.ShadowIsotopy
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LocalRelations.Column

/-!
# Normal position depends on the shadow only

Strands with the shadows of admissible strands are admissible as soon as they are upright and
have different heights at the crossings. An embedded diagram with the shadow of a diagram in
normal position is in normal position with any inverse image in the pieces.

## Main results

* `Canon.Skein.IsTransverseAt.of_shadow_eq`
* `Canon.SurfaceGluing.IsPreimage.isEmbeddedDiagram`
* `Canon.SurfaceGluing.IsNormal.of_shadow_eq`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

namespace Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- Transversality to a line of a band depends only on the shadows of the strands. -/
lemma IsTransverseAt.of_shadow_eq {n m : ℕ} {b : LevelBand F} {r : ℝ} {γ δ : Strands F n m}
    (hγ : IsTangle γ) (hδ : IsTangle δ) (h : ∀ c s, (δ c s).proj.1 = (γ c s).proj.1)
    (ht : IsTransverseAt b r γ) : IsTransverseAt b r δ := fun c s hs hx => by
  have hx' : (γ c s).proj.1 ∈ b.strip r r := h c s ▸ hx
  have hd : ∀ {ε : Strands F n m}, IsTangle ε → (ε c s).proj.1 ∈ b.strip r r →
      (coordVelocity b (ε c) s).1 = deriv (fun u => b.level (ε c u).proj.1) s := fun {ε} hε hm => by
    have hr := b.strip_subset_range r r hm
    exact (hasFDerivAt_fst.comp_hasDerivAt s ((b.contDiffAt_coords_comp
      (hε.contMDiffAt (hε.mem_innerTimes hs (b.isInteriorPoint hr))) hr).fst.differentiableAt
        (by simp)).hasDerivAt).deriv.symm
  rw [hd hδ hx, funext fun u => congrArg b.level (h c u), ← hd hγ hx']
  exact ht c s hs hx'

namespace Tangle

/-- A continuous path in the shadow of an embedded diagram of arcs stays in that of one arc. -/
lemma IsEmbeddedDiagram.exists_arc_of_path [T2Space F] {T : Tangle F} (hT : T.IsEmbeddedDiagram)
    (hloop : T.numLoops = 0) {s : Set ℝ} (hs : IsPreconnected s) (hne : s.Nonempty) {g : ℝ → F}
    (hg : ContinuousOn g s) (hsub : ∀ u ∈ s, g u ∈ Prod.fst '' T.image) :
    ∃ j, ∀ u ∈ s, g u ∈ (fun t => (T.arc j t).proj.1) '' Icc 0 1 := by
  set A : Fin T.numArcs → Set F := fun j => (fun t => (T.arc j t).proj.1) '' Icc 0 1
  have hA : ∀ j, IsClosed (A j) := fun j => (isCompact_Icc.image_of_continuousOn
    (continuous_fst.comp_continuousOn ((FiberBundle.continuous_proj
      (EuclideanSpace ℝ (Fin 2) × ℝ) (TangentSpace thickeningModel : F × ℝ → Type _)
      ).comp_continuousOn (T.isTangleBand.smooth j).continuousOn))).isClosed
  have hmem : ∀ u ∈ s, ∃ j, g u ∈ A j := fun u hu => by
    obtain ⟨_, ⟨w, hw, rfl⟩, e⟩ := hsub u hu
    rcases hw with hw | hw
    · obtain ⟨i, -⟩ := mem_iUnion.1 hw
      exact (Fin.cast hloop i).elim0
    · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hw
      exact ⟨j, t, ht, e⟩
  obtain ⟨u₀, hu₀⟩ := hne
  obtain ⟨j, hj⟩ := hmem u₀ hu₀
  refine ⟨j, fun u hu => ?_⟩
  have hU : IsClosed (⋃ i ∈ ({j}ᶜ : Set (Fin T.numArcs)), A i) :=
    (toFinite _).isClosed_biUnion fun i _ => hA i
  by_contra h
  obtain ⟨x, -, hx, hx'⟩ := isPreconnected_closed_iff.1 (hs.image g hg) _ _ (hA j) hU
    (fun y hy => by
      obtain ⟨v, hv, rfl⟩ := hy
      obtain ⟨i, hi⟩ := hmem v hv
      by_cases e : i = j
      · exact .inl (e ▸ hi)
      · exact .inr (mem_iUnion₂.2 ⟨i, e, hi⟩))
    ⟨g u₀, ⟨u₀, hu₀, rfl⟩, hj⟩ ⟨g u, ⟨u, hu, rfl⟩, by
      obtain ⟨i, hi⟩ := hmem u hu
      exact mem_iUnion₂.2 ⟨i, fun e => h (e ▸ hi), hi⟩⟩
  obtain ⟨i, hij, hxi⟩ := mem_iUnion₂.1 hx'
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨c, hc, hce⟩ := hxi
  exact hij (hT.2.2.2.2 i j c hc a ha hce).1

end Tangle

end Skein

/-- A continuous function of period one takes one value at two times that are not a whole number
apart. -/
lemma exists_eq_of_periodic {τ : ℝ → ℝ} (hτ : Continuous τ) (hp : τ.Periodic 1) :
    ∃ s t, τ s = τ t ∧ ∀ k : ℤ, t ≠ s + k := by
  by_cases h : τ (1 / 2) = τ 0
  · refine ⟨0, 1 / 2, h.symm, fun k hk => ?_⟩
    have h1 : ((2 * k : ℤ) : ℝ) = (1 : ℤ) := by push_cast; linarith
    have := Int.cast_inj.1 h1
    omega
  set v := (τ 0 + τ (1 / 2)) / 2 with hv
  have hmem : v ∈ uIcc (τ 0) (τ (1 / 2)) := by
    rcases le_total (τ 0) (τ (1 / 2)) with h' | h'
    · rw [uIcc_of_le h']; constructor <;> linarith
    · rw [uIcc_of_ge h']; constructor <;> linarith
  have hv₀ : v ≠ τ 0 := fun e => h (by linarith)
  have hv₁ : v ≠ τ (1 / 2) := fun e => h (by linarith)
  obtain ⟨s, hs, es⟩ := intermediate_value_uIcc hτ.continuousOn hmem
  obtain ⟨t, ht, et⟩ := intermediate_value_uIcc (a := (1 : ℝ)) (b := 1 / 2) hτ.continuousOn
    (show v ∈ uIcc (τ 1) (τ (1 / 2)) by rw [show τ 1 = τ 0 by simpa using hp 0]; exact hmem)
  rw [uIcc_of_le (by norm_num)] at hs
  rw [uIcc_of_ge (by norm_num)] at ht
  have hs' : 0 < s ∧ s < 1 / 2 := ⟨hs.1.lt_of_ne fun e => hv₀ (by rw [← es, ← e]),
    hs.2.lt_of_ne fun e => hv₁ (by rw [← es, e])⟩
  have ht' : 1 / 2 < t ∧ t < 1 := ⟨ht.1.lt_of_ne fun e => hv₁ (by rw [← et, ← e]),
    ht.2.lt_of_ne fun e => hv₀ (by rw [← et, e]; simpa using hp 0)⟩
  refine ⟨s, t, es.trans et.symm, fun k hk => ?_⟩
  have h0 : ((0 : ℤ) : ℝ) < k := by push_cast; linarith
  have h1 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
  have := Int.cast_lt.1 h0
  have := Int.cast_lt.1 h1
  omega

namespace SurfaceGluing

open Skein

variable {S : MarkedSurface} {G : SurfaceGluing S} {α α₁ : Tangle S.punctured}
  {β β₁ : ∀ k, Tangle (G.piece k).punctured}

/-- The shadow of an inverse image is the inverse image of the shadow. -/
lemma IsPreimage.shadow_eq (h : G.IsPreimage α β) (k : Fin G.numPieces) :
    Prod.fst '' (β k).image = G.proj k ⁻¹' (Prod.fst '' α.image) := by
  ext x
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, (h k).subset hz, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, e⟩
    obtain ⟨q, hq, hqw⟩ := exists_framedProj_eq_over w k x e.symm
    exact ⟨_, ⟨q, (h k).symm.subset (show G.framedProj k q ∈ α.support from hqw ▸ hw), rfl⟩,
      congrArg Prod.fst hq⟩

/-- The inverse images of an embedded diagram are embedded diagrams. -/
lemma IsPreimage.isEmbeddedDiagram (h : G.IsPreimage α β) (hα : α.IsEmbeddedDiagram)
    (k : Fin G.numPieces) : (β k).IsEmbeddedDiagram := by
  have hup : ∀ z ∈ (β k).support, ∃ c > (0 : ℝ), z.vector = (0, c) := fun z hz => by
    obtain ⟨c, hc, hv⟩ : ∃ c > (0 : ℝ), (G.framedProj k z).vector = (0, c) := by
      have hw := (h k).subset hz
      rcases hw with hw | hw
      · obtain ⟨l, t, e⟩ := mem_iUnion.1 hw
        exact e ▸ hα.1 l t
      · obtain ⟨i, t, ht, e⟩ := mem_iUnion.1 hw
        exact e ▸ hα.2.1 i t ht
    refine ⟨c, hc, ?_⟩
    have hq : z = ⟨z.proj, ((0 : EuclideanSpace ℝ (Fin 2)), c)⟩ := by
      refine G.framedProj_injective_at rfl ?_
      rw [G.framedProj_vertical]
      exact Bundle.TotalSpace.ext rfl (heq_of_eq hv)
    rw [hq]
    rfl
  -- one point of the diagram lies over each point of the piece
  have hinj : ∀ z ∈ (β k).support, ∀ z' ∈ (β k).support, z.proj.1 = z'.proj.1 →
      z.proj = z'.proj := fun z hz z' hz' e => Prod.ext e <| by
    have := congrArg Prod.snd (hα.injOn_fst ⟨_, (h k).subset hz, rfl⟩
      ⟨_, (h k).subset hz', rfl⟩ (congrArg (G.proj k) e))
    exact this
  have hl : ∀ i t, (β k).loop i t ∈ (β k).support := fun i t =>
    .inl (mem_iUnion.2 ⟨i, mem_range_self t⟩)
  have ha : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (β k).arc i t ∈ (β k).support := fun i t ht =>
    .inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩)
  exact ⟨fun i t => hup _ (hl i t), fun i t ht => hup _ (ha i t ht),
    fun i j s t e => (β k).isTangleBand.loops.injective i j s t
      (hinj _ (hl i s) _ (hl j t) e),
    fun i j s t ht e => (β k).isTangleBand.disjoint i j s t ht
      (hinj _ (hl i s) _ (ha j t ht) e),
    fun i j s hs t ht e => (β k).isTangleBand.injective i j s hs t ht
      (hinj _ (ha i s hs) _ (ha j t ht) e)⟩

variable {Tp : ∀ k, IdealTriangulation (G.piece k)}

/-- Each arc of an inverse image of an embedded diagram with the shadow of a normal one has the
shadow ends of an arc of the normal one's. -/
lemma IsNormal.exists_arc_ends (h : G.IsNormal Tp α β)
    (hsh : Prod.fst '' α₁.image = Prod.fst '' α.image) (hα₁ : α₁.IsEmbeddedDiagram)
    (hβ₁ : G.IsPreimage α₁ β₁) (k : Fin G.numPieces) (p : (β₁ k).End) :
    ∃ q : (β k).End, ((β k).endPoint q).proj.1 = ((β₁ k).endPoint p).proj.1 ∧
      ((β k).endPoint (q.1, !q.2)).proj.1 = ((β₁ k).endPoint (p.1, !p.2)).proj.1 := by
  have hβ := h.isPreimage.isEmbeddedDiagram h.isEmbeddedDiagram k
  have hcont : Continuous fun z : FramedPoint (G.piece k).punctured => z.proj.1 :=
    continuous_fst.comp (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 2) × ℝ)
      (TangentSpace thickeningModel : (G.piece k).punctured × ℝ → Type _))
  obtain ⟨i, b⟩ := p
  obtain ⟨j, hj⟩ := hβ.exists_arc_of_path (h.numLoops_eq k) isPreconnected_Icc
    (nonempty_Icc.2 zero_le_one) (g := fun t => ((β₁ k).arc i t).proj.1)
    (hcont.comp_continuousOn ((β₁ k).isTangleBand.smooth i).continuousOn)
    fun t ht => by
      rw [h.isPreimage.shadow_eq, ← hsh, ← hβ₁.shadow_eq]
      exact ⟨_, ⟨_, .inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩), rfl⟩, rfl⟩
  have hend : ∀ b, ∃ c, ((β k).endPoint (j, c)).proj.1 = ((β₁ k).endPoint (i, b)).proj.1 :=
    fun b => by
      obtain ⟨t, ht, e⟩ := hj _ (endTime_mem b)
      have hb : (𝓡∂ 2).IsBoundaryPoint ((β k).arc j t).proj.1 :=
        (congrArg (𝓡∂ 2).IsBoundaryPoint e).mpr ((β₁ k).isTangleBand.end_boundary i b)
      obtain ⟨c, rfl⟩ := (β k).mem_endTimes_of_boundary j ht hb
      exact ⟨c, e⟩
  obtain ⟨c, hc⟩ := hend b
  obtain ⟨c', hc'⟩ := hend !b
  obtain rfl : c' = !c := Bool.eq_not_of_ne fun e => by
    have := ((hβ₁.isEmbeddedDiagram hα₁ k).2.2.2.2 i i _ (endTime_mem b) _ (endTime_mem !b)
      (hc.symm.trans (e ▸ hc'))).2
    cases b <;> simp [endTime] at this
  exact ⟨(j, c), hc, hc'⟩

/-- An embedded diagram with the shadow of one in normal position is in normal position with any
of its inverse images. -/
theorem IsNormal.of_shadow_eq (h : G.IsNormal Tp α β)
    (hsh : Prod.fst '' α₁.image = Prod.fst '' α.image) (hα₁ : α₁.IsEmbeddedDiagram)
    (hβ₁ : G.IsPreimage α₁ β₁) : G.IsNormal Tp α₁ β₁ := by
  have hβ : ∀ k, (β k).IsEmbeddedDiagram := fun k =>
    h.isPreimage.isEmbeddedDiagram h.isEmbeddedDiagram k
  have hsub : ∀ k, ∀ z ∈ (β₁ k).support, z.proj.1 ∈ Prod.fst '' (β k).image := fun k z hz => by
    rw [h.isPreimage.shadow_eq, ← hsh, ← hβ₁.shadow_eq]
    exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  have hcont : ∀ k, Continuous fun z : FramedPoint (G.piece k).punctured => z.proj.1 := fun k =>
    continuous_fst.comp (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 2) × ℝ)
      (TangentSpace thickeningModel : (G.piece k).punctured × ℝ → Type _))
  refine ⟨hβ₁, hα₁, fun k => ?_, fun k i => ?_⟩
  · -- a loop in the shadow of an arc would take one of its points twice
    by_contra hn
    let l : Fin (β₁ k).numLoops := ⟨0, Nat.pos_of_ne_zero hn⟩
    obtain ⟨j, hj⟩ := (hβ k).exists_arc_of_path (h.numLoops_eq k) isPreconnected_univ
      univ_nonempty (g := fun t => ((β₁ k).loop l t).proj.1)
      ((hcont k).comp ((β₁ k).isTangleBand.loops.smooth l).continuous).continuousOn
      fun t _ => hsub k _ (.inl (mem_iUnion.2 ⟨l, mem_range_self t⟩))
    choose τ hτ hτe using fun t => hj t trivial
    let a : Icc (0 : ℝ) 1 → (G.piece k).punctured := fun u => ((β k).arc j u).proj.1
    have ha : Topology.IsEmbedding a :=
      (Continuous.isClosedEmbedding ((hcont k).comp
        ((β k).isTangleBand.smooth j).continuousOn.domRestrict)
        fun u v e => Subtype.ext ((hβ k).2.2.2.2 j j u u.2 v v.2 e).2).isEmbedding
    have hper := (β₁ k).isTangleBand.loops.periodic l
    have hτinj : ∀ s t, τ s = τ t →
        ((β₁ k).loop l s).proj.1 = ((β₁ k).loop l t).proj.1 := fun s t e => by
      rw [← hτe s, ← hτe t, e]
    have hτ' : Continuous fun t => (⟨τ t, hτ t⟩ : Icc (0 : ℝ) 1) :=
      ha.continuous_iff.2 (((hcont k).comp
        ((β₁ k).isTangleBand.loops.smooth l).continuous).congr fun t => (hτe t).symm)
    obtain ⟨s, t, e, hst⟩ := exists_eq_of_periodic (τ := τ) (continuous_subtype_val.comp hτ')
      fun t => ((hβ k).2.2.2.2 j j _ (hτ _) _ (hτ _) (by simp only [hτe, hper t])).2
    obtain ⟨m, hm⟩ := ((hβ₁.isEmbeddedDiagram hα₁ k).2.2.1 l l s t (hτinj s t e)).2
    exact hst m hm
  · -- the two ends of an arc are the two ends of one old arc
    obtain ⟨⟨j, c⟩, hc, hc'⟩ := h.exists_arc_ends hsh hα₁ hβ₁ k (i, false)
    have hedge : ∀ {b d}, ((β k).endPoint (j, d)).proj.1 = ((β₁ k).endPoint (i, b)).proj.1 →
        (Tp k).endEdge (β₁ k) (i, b) = (Tp k).endEdge (β k) (j, d) := fun {b d} e =>
      (Tp k).endEdge_eq_iff.2 <| by
        show (((β₁ k).endPoint (i, b)).proj.1 : (G.piece k).carrier) ∈ _
        rw [← e]
        exact (Tp k).endOnEdge_endEdge (β k) (j, d)
    rw [hedge hc, hedge (b := true) hc']
    cases c <;> first | exact h.endEdge_ne k j | exact (h.endEdge_ne k j).symm

/-- Crossing numbers depend only on the shadow. -/
lemma crossingCount_congr (T : IdealTriangulation S)
    (hsh : Prod.fst '' α₁.image = Prod.fst '' α.image) :
    T.crossingCount α₁ = T.crossingCount α := by
  funext e
  rw [IdealTriangulation.crossingCount, IdealTriangulation.crossingCount,
    ← image_image (fun x : S.punctured => (x : S.carrier)) Prod.fst, hsh, image_image]

end SurfaceGluing

end Canon
