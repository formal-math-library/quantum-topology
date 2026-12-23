import Canon.Other.Proofs.Lemmas.Manifold.Graph.Meridians
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Comap
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Embedding
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Shrink
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Transfer
import Canon.Other.Proofs.Lemmas.Manifold.Relative.CoverGluing
import Canon.Other.Proofs.Lemmas.Manifold.RoundRegion
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Motion
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.ClosedDrawing
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.SlabPictures
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.PictureCores
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ShowsInCube
import Canon.Other.Proofs.Lemmas.Topology.TubeClassExtension
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Extending classes over a shown diagram

A graph shows a diagram in the cube of a chart with the cores and coupons of a graph in space,
and weights of the colours are the meridian values of a class on the slab off that graph. Then a
class on the complement of the shown graph and the cube that has these values on the meridians
near the rows extends over the complement of the shown graph, with these values on the meridians
in the cube.

## Main results

* `Canon.Skein.ShowsInCube.exists_thickening`
* `Canon.Skein.ShowsInCube.exists_finite_colour_mem`
* `Canon.Skein.ShowsInCube.exists_class_extension`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Pointwise Topology

namespace Canon

open Skein (closedBox)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The ends in a word of slices have colours of ends at the bottom or at a generator. -/
theorem SlicedTangle.IsPath.mem_ends_imp :
    ∀ {w : List (Slice κ Coupon)} {s t : List (TangleEnd κ)}, IsPath s w t →
      ∀ x ∈ w, ∀ e ∈ x.src ++ x.tgt, e ∈ s ∨ ∃ c ∈ w, e ∈ c.gen.src ++ c.gen.tgt
  | [], _, _, _ => fun _ hx => nomatch hx
  | y :: w, s, _, h => fun x hx e he => by
    have hy : ∀ e ∈ y.tgt, e ∈ s ∨ ∃ c ∈ y :: w, e ∈ c.gen.src ++ c.gen.tgt := fun e he => by
      rw [← h.1]
      obtain ⟨l, g, r⟩ := y
      simp only [Slice.tgt, Slice.src, List.mem_append] at he ⊢
      rcases he with he | he | he
      exacts [.inl (.inl he), .inr ⟨_, List.mem_cons_self .., .inr he⟩, .inl (.inr (.inr he))]
    rcases List.mem_cons.1 hx with rfl | hx
    · rcases List.mem_append.1 he with he | he
      exacts [.inl (h.1 ▸ he), hy e he]
    · rcases h.2.mem_ends_imp x hx e he with h' | ⟨c, hc, h'⟩
      exacts [hy e h', .inr ⟨c, List.mem_cons_of_mem _ hc, h'⟩]

namespace Skein

open RibbonExamples (Space)

/-- The open cube thickened to half width `1 + η`, less the closed cube, is simply connected. -/
private lemma isSimplyConnected_shell {η : ℝ} (hη : 0 < η) :
    IsSimplyConnected ({z : Space | ∀ k, |z k| < 1 + η} \ closedBox) := by
  have hbox : ∀ (z : Space) {r : ℝ}, 0 < r → (z ∈ r • closedBox ↔ ∀ k, |z k| ≤ r) :=
    fun z r hr => by
      rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne']
      refine forall_congr' fun k => ?_
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hr, inv_mul_le_iff₀ hr,
        mul_one]
  have hc : IsCompact (closedBox : Set Space) := RibbonTangle.isCompact_closedBox
  have hconv : Convex ℝ (closedBox : Set Space) := fun a ha b hb p q hp hq hpq k => by
    show |p * a k + q * b k| ≤ 1
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hq]
    nlinarith [mul_le_mul_of_nonneg_left (ha k) hp, mul_le_mul_of_nonneg_left (hb k) hq]
  have h0 : (closedBox : Set Space) ∈ 𝓝 0 := Filter.mem_of_superset
    (Metric.closedBall_mem_nhds _ one_pos)
    fun z hz k => (PiLp.norm_apply_le z k).trans (mem_closedBall_zero_iff.1 hz)
  have hb := NormedSpace.isVonNBounded_of_isBounded ℝ hc.isBounded
  have hcb : Bornology.IsVonNBounded ℝ (Metric.closedBall (0 : Space) 1) :=
    NormedSpace.isVonNBounded_of_isBounded ℝ Metric.isBounded_closedBall
  let e := gaugeRescaleHomeomorph closedBox (Metric.closedBall (0 : Space) 1) hconv h0 hb
    (convex_closedBall _ _) (Metric.closedBall_mem_nhds _ one_pos) hcb
  have he : ∀ z, ‖e z‖ = gauge closedBox z := fun z => by
    have h : gauge (Metric.closedBall (0 : Space) 1) (e z) = gauge closedBox z :=
      gauge_gaugeRescale _ (absorbent_nhds_zero (Metric.closedBall_mem_nhds _ one_pos)) hcb z
    rwa [gauge_closedBall zero_le_one, div_one] at h
  have hlt : ∀ z, gauge closedBox z < 1 + η ↔ ∀ k, |z k| < 1 + η := fun z => by
    constructor
    · intro h k
      obtain ⟨b, hb0, hb, hz⟩ := exists_lt_of_gauge_lt (absorbent_nhds_zero h0) h
      exact ((hbox z hb0).1 hz k).trans_lt hb
    · intro h
      obtain ⟨k, -, hk⟩ := Finset.univ.exists_max_image (fun k => |z k|) Finset.univ_nonempty
      refine (gauge_le_of_mem (a := max |z k| 1) (zero_le_one.trans (le_max_right _ _))
        ((hbox z (zero_lt_one.trans_le (le_max_right _ _))).2
          fun j => (hk j (Finset.mem_univ j)).trans (le_max_left _ _))).trans_lt
        (max_lt (h k) (by linarith))
  have hle : ∀ z, gauge closedBox z ≤ 1 ↔ z ∈ closedBox := fun z => by
    refine ⟨fun h k => le_of_forall_pos_le_add fun b hb => ?_, gauge_le_one_of_mem⟩
    obtain ⟨a, ha0, ha, hz⟩ :=
      exists_lt_of_gauge_lt (absorbent_nhds_zero h0) (h.trans_lt (lt_add_of_pos_right 1 hb))
    exact ((hbox z ha0).1 hz k).trans ha.le
  let R : RoundRegion :=
    { numHoles := 1, centre := 0, radius := 1 + η, holeCentre := fun _ => 0
      holeRadius := fun _ => 1, radius_pos := by linarith, holeRadius_pos := fun _ => one_pos
      inside := fun _ => by simp [hη]
      apart := fun i j h => absurd (Subsingleton.elim i j) h }
  have heq : {z : Space | ∀ k, |z k| < 1 + η} \ closedBox = e ⁻¹' R.inner := by
    ext z
    rw [mem_preimage, R.mem_inner]
    show ((∀ k, |z k| < 1 + η) ∧ z ∉ closedBox) ↔
      dist (e z) 0 < 1 + η ∧ ∀ _ : Fin 1, 1 < dist (e z) 0
    simp only [dist_zero_right, he, forall_const, hlt, ← hle, not_le]
  rw [heq, e.isSimplyConnected_preimage]
  simpa using R.isSimplyConnected_inner_diff finite_empty (empty_subset _)

namespace ShowsInCube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {s t : List (TangleEnd κ)} {φ : Space → M} {G : EmbeddedRibbonGraph κ Coupon I M}
  {d : SlicedTangle κ Coupon s t} {δ : ℝ} {x : Fin s.length → ℝ} {x' : Fin t.length → ℝ}
  {P : SpacePicture κ Coupon} (h : ShowsInCube φ G d δ x x' P)

include h

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Away from finitely many points the colours of the picture are those of ends of the diagram. -/
theorem exists_finite_colour_mem (hφ : Injective φ) :
    ∃ F : Set Space, F.Finite ∧ ∀ p ∈ P.ribbons, p.framed.proj ∈ F ∨
      ∃ e, (e ∈ s ++ t ∨ ∃ c ∈ d.slices, e ∈ c.gen.src ++ c.gen.tgt) ∧ e.1 = p.colour := by
  obtain ⟨F, hF, hc⟩ := RibbonLevel.exists_finite_colour_mem h.isDrawing.2.1
  refine ⟨F, hF, fun p hp => ?_⟩
  rcases mem_closedBox_or_of_mem_columnBox (h.ribbon_mem hφ hp) with hm | hm | hm
  · refine (hc p ⟨hp, hm⟩ (abs_le.1 (hm 1))).imp_right fun ⟨e, he, hec⟩ => ⟨e, ?_, hec⟩
    rcases List.mem_append.1 he with he | he
    · exact .inl (List.mem_append_left _ he)
    obtain ⟨y, hy, he⟩ := List.mem_flatMap.1 he
    exact (d.isPath.mem_ends_imp y hy e he).imp_left (List.mem_append_left _)
  · obtain ⟨j, -, -, -, hcol, -⟩ := h.below.straight p hp hm
    exact .inr ⟨_, .inl (List.mem_append_left _ (List.get_mem s j)), hcol.1.symm⟩
  · obtain ⟨j, -, -, -, hcol, -⟩ := h.above.straight p hp hm
    exact .inr ⟨_, .inl (List.mem_append_right _ (List.get_mem t j)), hcol.1.symm⟩

variable {o : ManifoldOrientation I M} (hφ : IsPositiveEmbedding o φ) (hδ : 0 < δ)

include hφ hδ

/-- Near the cube what the graph covers lies in the column. -/
theorem exists_thickening : ∃ η, 0 < η ∧ η < δ ∧
    ∀ z : Space, (∀ k, |z k| < 1 + η) → φ z ∈ G.image →
      z ∈ columnBox (-(1 + δ)) (1 + δ) := by
  set V : Set Space := {z | φ z ∈ G.image → z ∈ columnBox (-(1 + δ)) (1 + δ)}
  have hV : ∀ w ∈ closedBox, V ∈ 𝓝 w := fun w hw => by
    by_cases hm : φ w ∈ G.image
    · obtain ⟨h0, h1, h2⟩ := h.isDrawing.1 w (RibbonLevel.mem_points_restrict
        (h.mem_points hφ.1.injective (closedBox_subset_columnBox hδ.le hw) hm) hw)
      have hopen : IsOpen {z : Space | |z 0| < 1 ∧ |z 1| < 1 + δ ∧ |z 2| < 1} := by
        simp only [ofPred_and]
        exact (isOpen_lt (by fun_prop) continuous_const).inter
          ((isOpen_lt (by fun_prop) continuous_const).inter
            (isOpen_lt (by fun_prop) continuous_const))
      exact mem_of_superset (hopen.mem_nhds ⟨h0, h1.trans_lt (by linarith), h2⟩)
        fun z hz _ => ⟨hz.1.le, hz.2.2.le, abs_le.1 hz.2.1.le⟩
    · exact mem_of_superset ((G.isCompact_image.isClosed.isOpen_compl.preimage
        hφ.1.continuous).mem_nhds hm) fun z hz hz' => absurd hz' hz
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ w ∈ closedBox, (1 + r) • w ∈ V :=
    RibbonTangle.isCompact_closedBox.eventually_forall_of_forall_eventually fun w hw => by
      have ht : Tendsto (fun q : ℝ × Space => (1 + q.1) • q.2) (𝓝 (0, w)) (𝓝 w) := by
        have hc : Continuous fun q : ℝ × Space => (1 + q.1) • q.2 := by fun_prop
        simpa using hc.tendsto (0, w)
      exact ht (hV w hw)
  obtain ⟨η, hη, hη0, hη'⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hδ)).exists
  refine ⟨η, hη0, hη', fun z hz hm => ?_⟩
  have h1 : (0 : ℝ) < 1 + η := by linarith
  have hw : (1 + η)⁻¹ • z ∈ (closedBox : Set Space) := fun k => by
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos h1, inv_mul_le_iff₀ h1,
      mul_one]
    exact (hz k).le
  have := hη _ hw
  rw [smul_inv_smul₀ h1.ne'] at this
  exact this hm

variable (G₀ : RibbonTangle.Tangle κ Coupon)
  (hcores : P.cores = (RibbonPicture.ofGraph G₀).cores)
  (hcoupons : P.coupons = (RibbonPicture.ofGraph G₀).coupons)
  (hfree : ∀ i b e, G₀.endpoint (i, b) = Sum.inr e →
    (G₀.edge i ((b : ℕ) : ℝ)).proj ∉ {z | z 1 ∈ Ioo (-(1 + δ)) (1 + δ)})

include hcores hcoupons hfree

/-- **A class extends over a shown diagram.** A class on the complement of the graph and the cube
that gives meridians of strands of the colours of the rows the values `deg` extends to the
complement of the graph, when `deg` gives the meridian values of a class on the slab off a graph
in space with the cores and coupons of the picture.
A meridian then has the value of one off the cube, or the value `deg` and a colour of the
diagram. -/
theorem exists_class_extension {A : Type} [AddCommGroup A] (deg : κ → A)
    {θ : singularHomology 1 ↥(G₀.image ∪ {z | z 1 ∉ Ioo (-(1 + δ)) (1 + δ)})ᶜ →+ A}
    (hθ : ∀ (e : G₀.Strand) (D : Set ℝ)
      (μ : C(Circle, ↥(G₀.image ∪ {z | z 1 ∉ Ioo (-(1 + δ)) (1 + δ)})ᶜ)),
      D ⊆ G₀.domain e →
      IsMeridianLoop (standardOrientation 3) (G₀.image ∪ {z | z 1 ∉ Ioo (-(1 + δ)) (1 + δ)})
        (G₀.curve e) D μ → θ (loopHomologyClass μ) = deg (G₀.strandColour e))
    {B : Set M} (hB : IsTotallyDisconnected (Subtype.val ⁻¹' B : Set ↥G.imageᶜ))
    (c : RelativeCohomologyOne ↥(G.image ∪ φ '' closedBox)ᶜ A (Subtype.val ⁻¹' B))
    (hc : ∀ (e : G.Strand) (γ : C(Circle, ↥(G.image ∪ φ '' closedBox)ᶜ)),
      IsMeridianLoop o (G.image ∪ φ '' closedBox) (G.curve e)
        {u | u ∈ G.domain e ∧ G.curve e u ∉ φ '' closedBox} γ →
      (∃ a ∈ s ++ t, a.1 = G.strandColour e) →
        RelativeCohomologyOne.toHomologyHom c (loopHomologyClass γ) = deg (G.strandColour e)) :
    ∃ ωG : RelativeCohomologyOne ↥G.imageᶜ A (Subtype.val ⁻¹' B),
      RelativeCohomologyOne.map
        (ContinuousMap.inclusion (compl_subset_compl.2 subset_union_left)) (fun _ hp => hp) ωG = c ∧
      ∀ (e : G.Strand) (γ : C(Circle, ↥G.imageᶜ)),
        IsMeridianLoop o G.image (G.curve e) (G.domain e) γ →
        (∃ γ' : C(Circle, ↥(G.image ∪ φ '' closedBox)ᶜ),
          IsMeridianLoop o (G.image ∪ φ '' closedBox) (G.curve e)
            {u | u ∈ G.domain e ∧ G.curve e u ∉ φ '' closedBox} γ' ∧
          RelativeCohomologyOne.toHomologyHom c (loopHomologyClass γ') =
            RelativeCohomologyOne.toHomologyHom ωG (loopHomologyClass γ)) ∨
        (RelativeCohomologyOne.toHomologyHom ωG (loopHomologyClass γ) = deg (G.strandColour e) ∧
          ∃ a, (a ∈ s ++ t ∨ ∃ y ∈ d.slices, a ∈ y.gen.src ++ y.gen.tgt) ∧
            a.1 = G.strandColour e) := by
  have hinj := hφ.1.injective
  have himm : ∀ z, Injective (mfderiv (𝓡 3) I φ z) := fun z => (hφ.bijective_mfderiv z).1
  have hl : IsLocalDiffeomorph (𝓡 3) I ∞ φ := fun z =>
    isLocalDiffeomorphAt_of_bijective_mfderiv_of_interior_image
      BoundarylessManifold.isInteriorPoint
      ((hφ.2.1.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
        (hφ.bijective_mfderiv z).2 BoundarylessManifold.isInteriorPoint)
      univ_mem hφ.2.1.contMDiffOn (hφ.bijective_mfderiv z)
  have ho := hφ.isOrientationPreserving
  obtain ⟨η, hη, hηδ, hthick⟩ := h.exists_thickening hφ hδ
  have hpts : P.points = G₀.image := by
    rw [← RibbonPicture.points_ofGraph]
    simp only [RibbonPicture.points, ribbonSet_eq_of_cores_eq hcores, hcoupons]
  set N : Set Space := {z | ∀ k, |z k| < 1 + η}
  have hN : IsOpen N := by
    simp only [N, ofPred_forall]
    exact isOpen_iInter_of_finite fun k => isOpen_lt (by fun_prop) continuous_const
  have hNslab : ∀ z ∈ N, z 1 ∈ Ioo (-(1 + δ)) (1 + δ) := fun z hz =>
    abs_lt.1 ((hz 1).trans (by linarith))
  have hboxN : closedBox ⊆ N := fun z hz k => (hz k).trans_lt (by linarith)
  have hsub : ∀ z ∈ P.points, φ z ∈ G.image := fun z hz => by
    have h' : φ z ∈ (P.map φ : RibbonPicture κ Coupon I M).points := by
      rw [RibbonPicture.points_map]; exact mem_image_of_mem φ hz
    rw [← h.restrict_eq] at h'
    rw [← RibbonPicture.points_ofGraph]
    exact RibbonPicture.points_restrict_subset _ _ h'
  have hmem : ∀ z ∈ N, φ z ∈ G.image ↔ z ∈ G₀.image := fun z hz =>
    ⟨fun hm => hpts ▸ h.mem_points hinj (hthick z hz hm) hm, fun hm => hsub z (hpts.symm ▸ hm)⟩
  -- the graph in space carried into the manifold
  set G₁ := G₀.map hφ.2.1 hinj himm with hG₁def
  have hG₁ : RibbonPicture.ofGraph G₁ =
      ((RibbonPicture.ofGraph G₀).map φ : RibbonPicture κ Coupon I M) :=
    G₀.ofGraph_map hφ.2.1 hinj himm
  have hcov : ∀ {T T' : EmbeddedRibbonGraph κ Coupon I M} (e : T.Strand) (u : ℝ),
      (∃ q ∈ (RibbonPicture.ofGraph T').ribbons, q.framed.proj = T.curve e u ∧
        q.direction = (⟨T.curve e u, (1 : ℝ) • T.velocity e u⟩ : TangentBundle I M) ∧
        q.colour = T.strandColour e) →
      ∃ (e' : T'.Strand) (t' : ℝ), t' ∈ T'.domain e' ∧
        T'.curve e' t' = T.curve e u ∧ T'.strandColour e' = T.strandColour e ∧
        ∃ r : ℝ, 0 < r ∧ (T.velocity e u : E) = r • T'.velocity e' t' := by
    rintro T T' e u ⟨_, ⟨e', t', ht', r, hr, rfl⟩, h1, h2, h3⟩
    refine ⟨e', t', ht', h1, h3, r, hr, ?_⟩
    have := congrArg (fun v : TangentBundle I M => (v.2 : E)) h2
    simpa using this.symm
  have hto₀ : ∀ e u, u ∈ G.domain e → G.curve e u ∈ φ '' N →
      ∃ (e' : G₁.Strand) (t' : ℝ), t' ∈ G₁.domain e' ∧
        G₁.curve e' t' = G.curve e u ∧ G₁.strandColour e' = G.strandColour e ∧
        ∃ r : ℝ, 0 < r ∧ (G.velocity e u : E) = r • G₁.velocity e' t' := by
    rintro e u hu ⟨z, hz, hzu⟩
    refine hcov e u ?_
    have hqG : ((G.band e u, ⟨G.curve e u, (1 : ℝ) • G.velocity e u⟩, G.strandColour e) :
        RibbonPoint κ I M) ∈ (RibbonPicture.ofGraph G).ribbons := ⟨e, u, hu, 1, one_pos, rfl⟩
    have hm : φ z ∈ G.image := hzu.symm ▸ .inl (mem_iUnion.2 ⟨e, u, hu, rfl⟩)
    obtain ⟨p, hp, hpq⟩ := (congrArg RibbonPicture.ribbons h.restrict_eq).subset
      (show _ ∈ _ from ⟨hqG, ⟨z, hthick z hz hm, hzu⟩⟩)
    obtain ⟨p', hp', hpp⟩ := hcores.subset ⟨p, hp, rfl⟩
    have hp₀ : p' ∈ (RibbonPicture.ofGraph G₀).ribbons := hp'
    obtain ⟨hp1, hp2⟩ := Prod.mk.inj hpp
    refine ⟨(tangentMap (𝓡 3) I φ p'.framed, tangentMap (𝓡 3) I φ p'.direction, p'.colour),
      (congrArg RibbonPicture.ribbons hG₁).symm.subset ⟨p', hp₀, rfl⟩, ?_, ?_, ?_⟩
    · show φ p'.framed.proj = _
      rw [hp1]
      exact congrArg (fun q : RibbonPoint κ I M => q.framed.proj) hpq
    · show tangentMap (𝓡 3) I φ p'.2.1 = _
      rw [hp2]
      exact congrArg (fun q : RibbonPoint κ I M => q.direction) hpq
    · show p'.2.2 = _
      rw [hp2]
      exact congrArg (fun q : RibbonPoint κ I M => q.colour) hpq
  have hfrom₀ : ∀ e u, u ∈ G₁.domain e →
      ∃ (e' : G.Strand) (t' : ℝ), t' ∈ G.domain e' ∧
        G.curve e' t' = G₁.curve e u ∧ G.strandColour e' = G₁.strandColour e ∧
        ∃ r : ℝ, 0 < r ∧ (G₁.velocity e u : E) = r • G.velocity e' t' := by
    intro e u hu
    refine hcov e u ?_
    obtain ⟨p', hp', hq⟩ := (congrArg RibbonPicture.ribbons hG₁).subset
      (show ((G₁.band e u, ⟨G₁.curve e u, (1 : ℝ) • G₁.velocity e u⟩, G₁.strandColour e) :
        RibbonPoint κ I M) ∈ _ from ⟨e, u, hu, 1, one_pos, rfl⟩)
    obtain ⟨p, hp, hpp⟩ := hcores.symm.subset
      ⟨p', hp', rfl⟩
    obtain ⟨hp1, hp2⟩ := Prod.mk.inj hpp
    refine ⟨(tangentMap (𝓡 3) I φ p.framed, tangentMap (𝓡 3) I φ p.direction, p.colour),
      ((congrArg RibbonPicture.ribbons h.restrict_eq).symm.subset ⟨p, hp, rfl⟩).1, ?_, ?_, ?_⟩
    · show φ p.framed.proj = _
      rw [hp1]
      exact congrArg (fun q : RibbonPoint κ I M => q.framed.proj) hq
    · show tangentMap (𝓡 3) I φ p.2.1 = _
      rw [hp2]
      exact congrArg (fun q : RibbonPoint κ I M => q.direction) hq
    · show p.2.2 = _
      rw [hp2]
      exact congrArg (fun q : RibbonPoint κ I M => q.colour) hq
  -- the pieces
  have hΩ : IsOpen (φ '' N) := hφ.1.isOpenMap _ hN
  have hKcl : IsClosed (φ '' closedBox) :=
    (RibbonTangle.isCompact_closedBox.image hφ.1.continuous).isClosed
  have hGo : IsOpen G.imageᶜ := G.isCompact_image.isClosed.isOpen_compl
  let a : C(↥(G.image ∪ φ '' closedBox)ᶜ, ↥G.imageᶜ) :=
    ContinuousMap.inclusion (compl_subset_compl.2 subset_union_left)
  let b : C(↥(G.image ∪ (φ '' N)ᶜ)ᶜ, ↥G.imageᶜ) :=
    ContinuousMap.inclusion (compl_subset_compl.2 subset_union_left)
  have ha : IsOpenEmbedding a := IsOpenEmbedding.inclusion (compl_subset_compl.2 subset_union_left)
    ((G.isCompact_image.isClosed.union hKcl).isOpen_compl.preimage continuous_subtype_val)
  have hb : IsOpenEmbedding b := IsOpenEmbedding.inclusion (compl_subset_compl.2 subset_union_left)
    ((G.isCompact_image.isClosed.union hΩ.isClosed_compl).isOpen_compl.preimage
      continuous_subtype_val)
  have hab : range a ∪ range b = univ := eq_univ_of_forall fun p => by
    by_cases hp : p.1 ∈ φ '' closedBox
    · exact .inr ⟨⟨p.1, fun hp' => hp'.elim p.2 fun hn => hn (image_mono hboxN hp)⟩, rfl⟩
    · exact .inl ⟨⟨p.1, fun hp' => hp'.elim p.2 hp⟩, rfl⟩
  set Ω := N \ closedBox
  have hnot : ∀ z : ↥(G₀.image ∪ Ωᶜ)ᶜ, z.1 ∈ Ω := fun z => not_not.1 fun hn => z.2 (.inr hn)
  have himg : ∀ z : ↥(G₀.image ∪ Ωᶜ)ᶜ, φ z.1 ∉ G.image := fun z hm =>
    z.2 (.inl ((hmem _ (hnot z).1).1 hm))
  let i : C(↥(G₀.image ∪ Ωᶜ)ᶜ, ↥(G.image ∪ φ '' closedBox)ᶜ) :=
    ⟨fun z => ⟨φ z.1, fun hm => hm.elim (himg z) fun hm' =>
      (hnot z).2 (hinj.mem_set_image.1 hm')⟩,
      (hφ.1.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let k : C(↥(G₀.image ∪ Ωᶜ)ᶜ, ↥(G.image ∪ (φ '' N)ᶜ)ᶜ) :=
    ⟨fun z => ⟨φ z.1, fun hm => hm.elim (himg z) fun hm' =>
      hm' (mem_image_of_mem φ (hnot z).1)⟩,
      (hφ.1.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hk : IsEmbedding k := IsEmbedding.of_comp k.continuous continuous_subtype_val
    (hφ.1.isEmbedding.comp IsEmbedding.subtypeVal)
  have hseam : range a ∩ range b ⊆ range fun z => a (i z) := by
    rintro p ⟨⟨p₁, rfl⟩, p₂, hp⟩
    obtain ⟨z, hz, hzp⟩ : p₁.1 ∈ φ '' N := by
      have : p₂.1 = p₁.1 := congrArg Subtype.val hp
      rw [← this]
      exact not_not.1 fun hn => p₂.2 (.inr hn)
    have hz' : z ∈ (G₀.image ∪ Ωᶜ)ᶜ := fun hm => by
      rcases hm with hm | hm
      · exact p₁.2 (.inl (hzp ▸ (hmem z hz).2 hm))
      · exact hm ⟨hz, fun hb' => p₁.2 (.inr ⟨z, hb', hzp⟩)⟩
    exact ⟨⟨z, hz'⟩, Subtype.ext hzp⟩
  -- the class of the second piece
  have hback : ∀ q : ↥(G.image ∪ (φ '' N)ᶜ)ᶜ, q.1 ∈ range φ ∧ ∀ z, φ z = q.1 →
      z ∈ (G₀.image ∪ {z | z 1 ∉ Ioo (-(1 + δ)) (1 + δ)})ᶜ := fun q => by
    obtain ⟨w, hw, hwq⟩ := not_not.1 fun hn => q.2 (.inr hn)
    refine ⟨⟨w, hwq⟩, fun z hz hm => ?_⟩
    obtain rfl := hinj (hz.trans hwq.symm)
    rcases hm with hm | hm
    exacts [q.2 (.inl (hwq ▸ (hmem _ hw).2 hm)), hm (hNslab _ hw)]
  have hchart : ∀ q : ↥(G.image ∪ (φ '' N)ᶜ)ᶜ,
      φ (hφ.1.isEmbedding.toHomeomorph.symm ⟨q.1, (hback q).1⟩) = q.1 := fun q =>
    congrArg Subtype.val (hφ.1.isEmbedding.toHomeomorph.apply_symm_apply _)
  let f : C(↥(G.image ∪ (φ '' N)ᶜ)ᶜ, ↥(G₀.image ∪ {z | z 1 ∉ Ioo (-(1 + δ)) (1 + δ)})ᶜ) :=
    ⟨fun q => ⟨hφ.1.isEmbedding.toHomeomorph.symm ⟨q.1, (hback q).1⟩,
      (hback q).2 _ (hchart q)⟩,
      (hφ.1.isEmbedding.toHomeomorph.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩
  have hS₁ : {z : Space | z 1 ∉ Ioo (-(1 + δ)) (1 + δ)} ⊆ Ωᶜ :=
    fun z (hz : z 1 ∉ Ioo (-(1 + δ)) (1 + δ)) hm => hz (hNslab z hm.1)
  have hS₂ : {z : Space | z 1 ∉ Ioo (-(1 + δ)) (1 + δ)} ⊆ Nᶜ :=
    fun z (hz : z 1 ∉ Ioo (-(1 + δ)) (1 + δ)) hm => hz (hNslab z hm)
  have hagree : (RelativeCohomologyOne.toHomologyHom c).comp (singularHomologyMap 1 i) =
      (θ.comp (singularHomologyMap 1 f)).comp (singularHomologyMap 1 k) := by
    have hsd : IsSimplyConnected (Ω \ G₀.couponImage) := by
      have hd : Disjoint Ω G₀.couponImage := disjoint_left.2 fun z hz hz' => hz.2 <| by
        obtain ⟨c', p, hp, rfl⟩ := mem_iUnion.1 hz'
        have hcp : ((fun q : Icc (0 : ℝ × ℝ) 1 => G₀.coupon c' q), G₀.label c') ∈ P.coupons :=
          hcoupons.symm.subset ⟨c', rfl⟩
        obtain ⟨h0, h1, h2⟩ := h.coupon_mem hinj hcp ⟨p, hp⟩
        intro j
        fin_cases j
        exacts [h0.le, h1, h2.le]
      rw [sdiff_eq_left.2 hd]
      exact isSimplyConnected_shell hη
    refine G₀.hom_ext_meridians_of_isSimplyConnected
      (hN.sdiff RibbonTangle.isCompact_closedBox.isClosed) hsd
      (fun i b e he hm => hfree i b e he (hNslab _ hm.1)) fun e γ hγ => ?_
    simp only [AddMonoidHom.comp_apply, singularHomologyMap_loopHomologyClass]
    -- the value in space
    have hval : θ (loopHomologyClass ((f.comp k).comp γ)) = deg (G₀.strandColour e) := by
      refine hθ e _ _ (fun u hu => hu.1) (hγ.restrict (union_subset_union_right _ hS₁)
        (fun u hu => .inl (.inl (mem_iUnion.2
          ⟨e, u, hu.1, rfl⟩))) (f.comp k) fun z => hinj ((hchart (k z)).trans rfl))
    -- the value in the manifold
    have hK₁ : ∀ z, φ z ∈ G.image ∪ φ '' closedBox ∪ (φ '' N)ᶜ ↔ z ∈ G₀.image ∪ Ωᶜ := fun z => by
      by_cases hz : z ∈ N
      · simp [hmem z hz, hinj.mem_set_image, Ω, hz]
      · simp [hinj.mem_set_image, Ω, hz]
    let γ₁ : C(Circle, ↥(G.image ∪ φ '' closedBox ∪ (φ '' N)ᶜ)ᶜ) :=
      ⟨fun w => ⟨φ (γ w).1, fun hm => (γ w).2 ((hK₁ _).1 hm)⟩,
        (hφ.1.continuous.comp (continuous_subtype_val.comp γ.continuous)).subtype_mk _⟩
    have hm₁ : IsMeridianLoop o (G.image ∪ φ '' closedBox ∪ (φ '' N)ᶜ) (G₁.curve e)
        {u | u ∈ G₀.domain e ∧ G₀.curve e u ∈ Ω} γ₁ :=
      hγ.map_isLocalDiffeomorph hl hinj ho hK₁ strictMono_id continuous_id (fun u hu => hu)
        (fun u _ => (G₀.curve_map hφ.2.1 hinj himm e u).symm) fun w => rfl
    obtain ⟨e', hcol, he'⟩ := IsMeridianLoop.exists_strand_covering_along (G := G₁) (T := G)
      (fun u hu => hu.1) (fun u hu => hfrom₀ e u hu.1) hm₁
    obtain ⟨χ, h1, h2, h3, h4, ⟨σ, hσ, hσc, hσa⟩, h5⟩ :=
      he'.restrict subset_union_left (fun u hu => .inl (.inl (mem_iUnion.2 ⟨e', u, hu.1, rfl⟩)))
        (ContinuousMap.inclusion (compl_subset_compl.2 subset_union_left)) fun _ => rfl
    have hout : ∀ z, G.curve e' (σ z) ∉ φ '' closedBox := fun z => by
      obtain ⟨u, hu, hu'⟩ := (hσa z).1.2
      rw [← hu', show G₁.curve e u = φ (G₀.curve e u) from G₀.curve_map hφ.2.1 hinj himm e u]
      exact fun hm => hu.2.2 (hinj.mem_set_image.1 hm)
    have hγ' : IsMeridianLoop o (G.image ∪ φ '' closedBox) (G.curve e')
        {u | u ∈ G.domain e' ∧ G.curve e' u ∉ φ '' closedBox} (i.comp γ) :=
      ⟨χ, h1, h2, h3, h4, ⟨σ, hσ, hσc, fun z => ⟨⟨(hσa z).1.1, hout z⟩, (hσa z).2⟩⟩, h5⟩
    have hrow : ∃ a ∈ s ++ t, a.1 = G₀.strandColour e := by
      obtain ⟨_, -, -, -, -, ⟨τ, -, -, hτ⟩, -⟩ := hγ
      obtain ⟨⟨hu, huN, hub⟩, -⟩ := hτ 0
      obtain ⟨p, hp, hpp⟩ := hcores.symm.subset ⟨_,
        (show ((G₀.band e (τ 0), ⟨G₀.curve e (τ 0), (1 : ℝ) • G₀.velocity e (τ 0)⟩,
          G₀.strandColour e) : RibbonPoint κ (𝓡 3) Space) ∈ _ from
            ⟨e, _, hu, 1, one_pos, rfl⟩), rfl⟩
      obtain ⟨hp1, hp2⟩ := Prod.mk.inj hpp
      have hpc : p.colour = G₀.strandColour e := congrArg Prod.snd hp2
      rcases mem_closedBox_or_of_mem_columnBox (h.ribbon_mem hinj hp) with hm | hm | hm
      · exact absurd ((show p.framed.proj = G₀.curve e (τ 0) from hp1) ▸ hm) hub
      · obtain ⟨j, -, -, -, hj, -⟩ := h.below.straight p hp hm
        exact ⟨_, List.mem_append_left _ (List.get_mem s j), hj.1.symm.trans hpc⟩
      · obtain ⟨j, -, -, -, hj, -⟩ := h.above.straight p hp hm
        exact ⟨_, List.mem_append_right _ (List.get_mem t j), hj.1.symm.trans hpc⟩
    have hcol' : G.strandColour e' = G₀.strandColour e := hcol
    rw [← ContinuousMap.comp_assoc, hval, hc e' _ hγ' (hcol'.symm ▸ hrow), hcol']
  obtain ⟨ωG, hω, hωb⟩ := RelativeCohomologyOne.exists_of_open_cover a b ha hb hab i k
    (fun z => Subtype.ext rfl) hk hseam (fun _ hp => hp) hB c _ hagree
  refine ⟨ωG, hω, fun e γ hγ => ?_⟩
  obtain ⟨u, hu, hnear⟩ := hγ.exists_near
  by_cases hbox : G.curve e u ∈ φ '' closedBox
  swap
  · obtain ⟨γ', hγ', hhom, -⟩ := hnear _ hKcl hbox
    refine .inl ⟨γ', hγ', ?_⟩
    rw [← loopHomologyClass_eq_of_homotopic hhom, ← hω]
    refine (RelativeCohomologyOne.toHomologyHom_map _ _ _ _).trans ?_
    rw [singularHomologyMap_loopHomologyClass]
  refine .inr ?_
  obtain ⟨γ', hγ', hhom, -⟩ := hnear _ hΩ.isClosed_compl fun hn => hn (image_mono hboxN hbox)
  obtain ⟨e', hcol, he'⟩ := IsMeridianLoop.exists_strand_covering (G := G) (T := G₁)
    (fun v hv => hv.1) (fun v hv => hto₀ e v hv.1 (not_not.1 hv.2)) hγ'
  have hK₀ : ∀ z, φ z ∈ G.image ∪ (φ '' N)ᶜ ↔ z ∈ G₀.image ∪ Nᶜ := fun z => by
    by_cases hz : z ∈ N
    · simp [hmem z hz, hinj.mem_set_image, hz]
    · simp [hinj.mem_set_image, hz]
  obtain ⟨γ₀, hγ₀, hw⟩ := he'.exists_comap hl hinj ho hK₀
    (fun y hy => .inr fun hy' => hy (image_subset_range φ N hy'))
    (a₀ := G₀.curve e') fun v _ => (G₀.curve_map hφ.2.1 hinj himm e' v).symm
  have hcol₀ : G₀.strandColour e' = G.strandColour e := hcol
  have hfγ : f.comp γ' = (ContinuousMap.inclusion (compl_subset_compl.2
      (union_subset_union_right _ hS₂))).comp γ₀ :=
    ContinuousMap.ext fun w => Subtype.ext (hinj ((hchart (γ' w)).trans (hw w).symm))
  have hval : θ (loopHomologyClass (f.comp γ')) = deg (G₀.strandColour e') := by
    rw [hfγ]
    exact hθ e' _ _ (fun v hv => hv) (hγ₀.restrict (union_subset_union_right _ hS₂)
      (fun v hv => .inl (.inl (mem_iUnion.2 ⟨e', v, hv, rfl⟩)))
      (ContinuousMap.inclusion (compl_subset_compl.2 (union_subset_union_right _ hS₂)))
      fun _ => rfl)
  refine ⟨?_, ?_⟩
  · rw [← loopHomologyClass_eq_of_homotopic hhom]
    rw [← hcol₀, ← hval]
    have := DFunLike.congr_fun hωb (loopHomologyClass γ')
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, singularHomologyMap_loopHomologyClass,
      singularHomologyMap_loopHomologyClass] at this
    exact this
  -- the colour is one of the diagram
  obtain ⟨F, hF, hFc⟩ := h.exists_finite_colour_mem hinj
  obtain ⟨χ, -, hχ, -, -, ⟨σ, -, -, hσa⟩, -⟩ := hγ₀
  have hax : Injective fun z : ℝ => G₀.curve e' (σ z) := fun z z' e₀ => by
    have := hχ ((hσa z).2.trans (e₀.trans (hσa z').2.symm))
    simpa using congrArg (fun v : Space => v 2) this
  obtain ⟨z, hz⟩ : ∃ z, G₀.curve e' (σ z) ∉ F := by
    by_contra! hn
    exact infinite_univ ((hF.preimage hax.injOn).subset fun z _ => hn z)
  obtain ⟨p, hp, hpp⟩ := hcores.symm.subset ⟨_,
    (show ((G₀.band e' (σ z), ⟨G₀.curve e' (σ z), (1 : ℝ) • G₀.velocity e' (σ z)⟩,
      G₀.strandColour e') : RibbonPoint κ (𝓡 3) Space) ∈ _ from
        ⟨e', _, (hσa z).1, 1, one_pos, rfl⟩), rfl⟩
  obtain ⟨hp1, hp2⟩ := Prod.mk.inj hpp
  obtain ⟨a', ha', hac⟩ := (hFc p hp).resolve_left
    ((show p.framed.proj = G₀.curve e' (σ z) from hp1).symm ▸ hz)
  exact ⟨a', ha', hac.trans ((congrArg Prod.snd hp2 : p.colour = _).trans hcol₀)⟩

end ShowsInCube

end Skein

end Canon

end
