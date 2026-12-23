import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.Proper
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.Reheight
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.SplitSum
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Lift.Existence
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Uniqueness.TriangleEdges
import Canon.Other.Proofs.Lemmas.Skein.HeightExchange.RaisedHeights
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The leading term of a normal diagram with negative arcs

Let a diagram in normal position have the sign `-` at both ends of some of its arcs and `+` at
all other ends. If exchanging consecutive ends so that a negative one moves up changes classes by
units, the diagram is a unit multiple of the one with these arcs raised, which still is in normal
position. If the negative signs propagate along the raised arcs, its trace has as unit lead the
numbers of crossings with the edges, those of the negative arcs counted negatively.

## Main declarations

* `Canon.IdealTriangulation.signedCrossingCount`
* `Canon.Skein.Tangle.IsEmbeddedDiagram.exists_rank_isBelow`
* `Canon.SurfaceGluing.IsNormal.hasUnitLead_signed`
-/

noncomputable section

open Set Function
open scoped TensorProduct Manifold

namespace Canon

open Skein

open scoped ContDiff in
/-- The points under the chosen arcs of a tangle. -/
def Skein.Tangle.arcsShadow {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] (α : Tangle F)
    (chosen : Fin α.numArcs → Bool) : Set F :=
  {x : F | ∃ i, chosen i = true ∧ ∃ t ∈ Icc (0 : ℝ) 1, (α.arc i t).proj.1 = x}

section HeightOrder

open scoped ContDiff

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- Two arcs that share no height inside keep the order of heights which they have at one half. -/
lemma Skein.Tangle.height_le_of_forall_ne (β : Tangle F) {i j : Fin β.numArcs}
    (hne : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1,
      (β.arc i u).proj.2 ≠ (β.arc j v).proj.2)
    (hlt : (β.arc i (1 / 2)).proj.2 < (β.arc j (1 / 2)).proj.2) {u v : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    (β.arc i u).proj.2 ≤ (β.arc j v).proj.2 := by
  have hzc : ∀ l, ContinuousOn (fun w => (β.arc l w).proj.2) (Icc 0 1) := fun l =>
    (continuous_snd.comp (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 2) × ℝ)
      (TangentSpace thickeningModel : F × ℝ → Type _))).comp_continuousOn
      (β.isTangleBand.smooth l).continuousOn
  have hmid : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  let d : ℝ × ℝ → ℝ := fun x => (β.arc i x.1).proj.2 - (β.arc j x.2).proj.2
  have hd : ContinuousOn d (Icc 0 1 ×ˢ Icc 0 1) :=
    ((hzc i).comp continuous_fst.continuousOn fun x hx => hx.1).sub
      ((hzc j).comp continuous_snd.continuousOn fun x hx => hx.2)
  have hneg : ∀ x ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, d x ≤ 0 := fun x hx => by
    by_contra h
    obtain ⟨y, hy, hy0⟩ := (isPreconnected_Ioo.prod isPreconnected_Ioo).intermediate_value
      (mk_mem_prod hmid hmid) hx (hd.mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
      (show (0 : ℝ) ∈ Icc (d (1 / 2, 1 / 2)) (d x) from
        ⟨(sub_neg.2 hlt).le, (not_le.1 h).le⟩)
    exact hne y.1 hy.1 y.2 hy.2 (sub_eq_zero.1 hy0)
  have hcl : closure (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    rw [closure_prod_eq, closure_Ioo zero_ne_one]
  exact sub_nonpos.1 (le_on_closure hneg (hcl.symm ▸ hd) continuousOn_const
    (hcl.symm.subset (mk_mem_prod hu hv)) : d (u, v) ≤ 0)

/-- The arcs of an embedded diagram, two of which share no height inside, lie one above the
other. -/
lemma Skein.Tangle.IsEmbeddedDiagram.exists_rank_isBelow {β : Tangle F}
    (hβ : β.IsEmbeddedDiagram)
    (hne : ∀ i j, i ≠ j → ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1,
      (β.arc i u).proj.2 ≠ (β.arc j v).proj.2) :
    ∃ r : Fin β.numArcs → ℤ, Injective r ∧ ∀ i j, r i < r j → β.IsBelow i j := by
  let σ := Tuple.sort fun j => (β.arc j (1 / 2)).proj.2
  refine ⟨fun j => ((σ.symm j : ℕ) : ℤ),
    fun i j h => σ.symm.injective (Fin.ext (by simpa using h)), fun i j hr => ?_⟩
  have hij : i ≠ j := fun e => (e ▸ hr).false
  refine ⟨fun s hs t ht e => absurd (hβ.2.2.2.2 i j s hs t ht e).1 hij, fun c c' hc => ?_⟩
  have hlt : σ.symm i < σ.symm j := by
    simp only at hr
    exact_mod_cast hr
  have hle := Tuple.monotone_sort (fun j => (β.arc j (1 / 2)).proj.2) hlt.le
  simp only [comp_apply, σ, Equiv.apply_symm_apply] at hle
  have hmid : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  refine lt_of_le_of_ne (β.height_le_of_forall_ne (hne i j hij)
    (hle.lt_of_ne (hne i j hij _ hmid _ hmid)) (endTime_mem c) (endTime_mem c')) ?_
  rcases hc with hc | hc
  · exact β.isTangleBand.heights_ne _ _ (fun e => hij (congrArg Prod.fst e)) hc
  · exact (β.isTangleBand.heights_ne _ _ (fun e => hij (congrArg Prod.fst e).symm) hc).symm

end HeightOrder

variable {S : MarkedSurface}

/-- The numbers of crossings with the edges, those of the chosen arcs counted negatively. -/
def IdealTriangulation.signedCrossingCount (T : IdealTriangulation S) (α : Tangle S.punctured)
    (chosen : Fin α.numArcs → Bool) (e : Fin T.numEdges) : ℤ :=
  T.crossingCount α e - 2 * ((fun z : S.punctured × ℝ => (z.1 : S.carrier)) '' α.image ∩
    (T.edge e).inner ∩ Subtype.val '' α.arcsShadow chosen).ncard

namespace SurfaceGluing

open BasedQuantumTorus MulOpposite IdealTriangulation

variable {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}

/-- With some arcs raised a normal diagram still has inverse images, and is normal with them. -/
theorem IsNormal.exists_raised (hG : G.IsCompatible T Tp π) {α : Tangle S.punctured}
    {β : ∀ k, Tangle (G.piece k).punctured} (hn : G.IsNormal Tp α β)
    (raised : Fin α.numArcs → Bool) :
    ∃ β₁, G.IsNormal Tp (hn.isEmbeddedDiagram.raisedTangle raised) β₁ := by
  set hT := hn.isEmbeddedDiagram
  set α₁ := hT.raisedTangle raised
  obtain ⟨b, -, -, hiff⟩ := hG.exists_bands
  have hadm := (hiff α).2 ⟨β, hn.isPreimage⟩
  have hsh : ∀ c s, (α₁.strands c s).proj.1 = (α.strands c s).proj.1 := fun c s => by
    rcases c with i | i
    · exact (congrArg Prod.fst (hT.proj_loop_raisedTangle raised i s) :)
    · exact (congrArg Prod.fst (hT.proj_arc_raisedTangle raised i s) :)
  -- the height of a point of `α₁`
  have hht : ∀ c, ∀ s ∈ times c, (α₁.strands c s).proj.2 = (α.strands c s).proj.2 / 2 ∧
      (α₁.strands c s).proj.2 < 1 / 2 ∨ ∃ i, c = .inr i ∧ raised i = true := fun c s hs => by
    have hlt := (α.isTangle_strands.height_mem hs).2
    rcases c with i | i
    · refine .inl ⟨congrArg Prod.snd (hT.proj_loop_raisedTangle raised i s), ?_⟩
      show (α₁.loop i s).proj.2 < _
      rw [hT.proj_loop_raisedTangle raised i s]
      exact (div_lt_div_iff_of_pos_right two_pos).2 hlt
    · rcases Bool.eq_false_or_eq_true (raised i) with h | h
      · exact .inr ⟨i, rfl, h⟩
      · refine .inl
          ⟨(congrArg Prod.snd (hT.proj_arc_raisedTangle raised i s)).trans (by simp [h]; rfl), ?_⟩
        show (α₁.arc i s).proj.2 < _
        rw [hT.proj_arc_raisedTangle raised i s]
        simp only [h, Bool.false_eq_true, if_false]
        exact (div_lt_div_iff_of_pos_right (c := (2 : ℝ)) two_pos).2 hlt
  have hhigh : ∀ {i}, raised i = true → ∀ s ∈ Icc (0 : ℝ) 1, 1 / 2 < (α₁.arc i s).proj.2 :=
    fun h s hs => hT.half_lt_height_raisedTangle raised h hs
  have hadm₁ : IsAdmissible b (fun _ => 0) α₁.strands := fun e =>
    { transverse := (hadm e).transverse.of_shadow_eq α.isTangle_strands α₁.isTangle_strands hsh
      upright := fun c s hs _ => by
        rcases c with i | i
        · exact (hT.isEmbeddedDiagram_raisedTangle raised).1 i s
        · exact (hT.isEmbeddedDiagram_raisedTangle raised).2.1 i s hs
      heights := fun c c' s hs s' hs' hx hx' he => by
        rw [hsh] at hx hx'
        rcases hht c s hs with ⟨hc, hcl⟩ | ⟨i, rfl, hi⟩ <;>
          rcases hht c' s' hs' with ⟨hc', hcl'⟩ | ⟨j, rfl, hj⟩
        · exact (hadm e).heights c c' s hs s' hs' hx hx'
            ((div_left_inj' two_ne_zero).1 (hc.symm.trans (he.trans hc')))
        · exact absurd (he ▸ hcl) (hhigh hj s' hs').not_gt
        · exact absurd (he.symm ▸ hcl') (hhigh hi s hs).not_gt
        · have h₁ := hT.height_raisedTangle_mem raised hi (t := s) hs
          have h₂ := hT.height_raisedTangle_mem raised hj (t := s') hs'
          have he' : (α₁.arc i s).proj.2 = (α₁.arc j s').proj.2 := he
          rw [← he'] at h₂
          obtain rfl : i = j := Tangle.eq_of_mem_raisedInterval h₁ h₂
          obtain rfl := hT.injOn_height_raisedTangle raised hi hs hs' he'
          exact .refl _ _ }
  obtain ⟨β₁, hβ₁⟩ := (hiff α₁).1 hadm₁
  refine ⟨β₁, hn.of_shadow_eq ?_ (hT.isEmbeddedDiagram_raisedTangle raised) hβ₁⟩
  rw [← Tangle.range_shadow, ← Tangle.range_shadow]
  refine congrArg range (funext fun p => ?_)
  rcases p with ⟨i, t⟩ | ⟨i, t⟩
  · exact hsh (.inl i) t
  · exact hsh (.inr i) t

variable {R : Type*} [CommRing R] {ω : Rˣ}
  {g : ∀ k, StatedSkeinAlgebra (G.piece k).puncturedOrientation ω⁻¹ →ₐ[R]
    ((Tp k).gluing.ChekhovFockAlgebra ω)ᵐᵒᵖ}

/-- A normal diagram with the sign `-` on chosen arcs and `+` elsewhere has as unit lead of its
trace the numbers of crossings, those of the chosen arcs counted negatively, if exchanges that
move negative ends up give units and the negative signs propagate along the raised arcs. -/
theorem IsNormal.hasUnitLead_signed (hpiece : ∀ k, (G.piece k).IsIdealTriangle)
    (hG : G.IsCompatible T Tp π)
    (hcorner : ∀ k, (Tp k).HasCornerValues ω fun α =>
      unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ α)))
    (hhom : ∀ k (γ : StatedTangle (G.piece k).punctured), ∃ c : R,
      unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ γ)) =
        c • monomial ω (Tp k).gluing.skewAdjacency
          (signSum ((Tp k).endEdge γ.toTangle) γ.state))
    (hplus : ∀ k (γ : Tangle (G.piece k).punctured), γ.IsEmbeddedDiagram → γ.numLoops = 0 →
      (∀ i, (Tp k).endEdge γ (i, false) ≠ (Tp k).endEdge γ (i, true)) → ∃ c : R, IsUnit c ∧
        unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ ⟨γ, fun _ => 1⟩)) =
          c • monomial ω (Tp k).gluing.skewAdjacency (signSum ((Tp k).endEdge γ) fun _ => 1))
    {φ : StatedSkeinAlgebra S.puncturedOrientation ω⁻¹ →ₗ[R] T.gluing.ChekhovFockAlgebra ω}
    (hsum : ∀ (γ : StatedTangle S.punctured) (β : ∀ k, Tangle (G.piece k).punctured),
      G.IsPreimage γ.toTangle β →
        gluingMapPi ω T.gluing.skewAdjacency ω (fun k => (Tp k).gluing.skewAdjacency) π
            (φ (StatedSkeinAlgebra.mk S.puncturedOrientation ω⁻¹ γ)) =
          ∑ s ∈ G.compatibleStates γ β, PiTensorProduct.tprod R fun k =>
            unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹ ⟨β k, s k⟩)))
    {α : StatedTangle S.punctured} {β : ∀ k, Tangle (G.piece k).punctured}
    (hn : G.IsNormal Tp α.toTangle β) (raised : Fin α.numArcs → Bool)
    (hstate : ∀ p, α.state p = if raised p.1 then -1 else 1)
    (hex : ∀ u hu, ∀ p q, α.toTangle.endComponent p = α.toTangle.endComponent q → u p < u q →
      (∀ e, α.toTangle.endComponent e = α.toTangle.endComponent p → ¬(u p < u e ∧ u e < u q)) →
      (α.endPoint p).height < (α.endPoint q).height → raised p.1 = true → ∀ hu',
      ∃ c : R, IsUnit c ∧ StatedSkeinAlgebra.mk S.puncturedOrientation ω⁻¹
          ⟨hn.isEmbeddedDiagram.withEndHeights u hu, α.state⟩ =
        c • StatedSkeinAlgebra.mk S.puncturedOrientation ω⁻¹
          ⟨hn.isEmbeddedDiagram.withEndHeights (u ∘ Equiv.swap p q) hu', α.state⟩)
    (hturn : ∀ (β₁ : ∀ k, Tangle (G.piece k).punctured),
      G.IsNormal Tp (hn.isEmbeddedDiagram.raisedTangle raised) β₁ →
      ∀ (b : ∀ k, Fin (β₁ k).numArcs → Bool),
      (∀ k i, ∃ f n, (Tp k).side f (n + 1) = (Tp k).endEdge (β₁ k) (i, b k i) ∧
        (Tp k).side f n = (Tp k).endEdge (β₁ k) (i, !b k i)) →
      ∀ k p, G.proj k ((β₁ k).endPoint p).proj.1 ∈ α.toTangle.arcsShadow raised →
        G.IsForcedMinus ⟨hn.isEmbeddedDiagram.raisedTangle raised, α.state⟩ β₁ b k p) :
    HasUnitLead (φ (StatedSkeinAlgebra.mk S.puncturedOrientation ω⁻¹ α))
      (T.signedCrossingCount α.toTangle raised) := by
  classical
  set hT := hn.isEmbeddedDiagram
  set α₁ : StatedTangle S.punctured := ⟨hT.raisedTangle raised, α.state⟩
  obtain ⟨c₀, hc₀, hmk⟩ := α.rel_raisedTangle hT raised
    (r := fun a b => ∃ c : R, IsUnit c ∧ StatedSkeinAlgebra.mk S.puncturedOrientation ω⁻¹ a =
      c • StatedSkeinAlgebra.mk S.puncturedOrientation ω⁻¹ b)
    (fun h => ⟨1, isUnit_one, by rw [one_smul, StatedSkeinAlgebra.mk_eq_of_isIsotopic h]⟩)
    (fun ⟨a, ha, h₁⟩ ⟨b, hb, h₂⟩ => ⟨a * b, ha.mul hb, by rw [h₁, h₂, smul_smul]⟩) hex
  rw [hmk, map_smul]
  refine HasUnitLead.smul ?_ hc₀
  obtain ⟨β₁, hn₁⟩ := hn.exists_raised hG raised
  have hemb : ∀ k, (β₁ k).IsEmbeddedDiagram := fun k =>
    hn₁.isPreimage.isEmbeddedDiagram hn₁.isEmbeddedDiagram k
  choose b hb using fun k i => exists_side_succ_of_ne (hpiece k) (Tp k) ((Tp k).endEdge (β₁ k))
    (hn₁.endEdge_ne k i)
  set A := α.toTangle.arcsShadow raised with hA
  have hproj : ∀ i t, (α₁.arc i t).proj.1 = (α.arc i t).proj.1 := fun i t =>
    (congrArg Prod.fst (hT.proj_arc_raisedTangle raised i t) :)
  -- a point of a piece over a raised arc has the height that this arc has there
  have hover : ∀ k, ∀ z ∈ (β₁ k).support, G.proj k z.proj.1 ∈ A →
      ∃ i, raised i = true ∧ ∃ t ∈ Icc (0 : ℝ) 1, (α₁.arc i t).proj.1 = G.proj k z.proj.1 ∧
        (α₁.arc i t).proj.2 = z.proj.2 := fun k z hz ⟨i, hi, t, ht, e⟩ => by
    refine ⟨i, hi, t, ht, (hproj i t).trans e, ?_⟩
    exact congrArg Prod.snd (hn₁.isEmbeddedDiagram.injOn_fst
      ⟨_, .inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩), rfl⟩
      ⟨_, (hn₁.isPreimage k).subset hz, rfl⟩ ((hproj i t).trans e))
  have hlow : ∀ k, ∀ z ∈ (β₁ k).support, G.proj k z.proj.1 ∉ A → z.proj.2 < 1 / 2 := by
    intro k z hz hzA
    rcases (hn₁.isPreimage k).subset hz with hw | hw
    · obtain ⟨l, t, e⟩ := mem_iUnion.1 hw
      have h := congrArg (fun w : FramedPoint S.punctured => w.proj.2) e
      rw [show (G.framedProj k z).proj.2 = z.proj.2 from rfl] at h
      rw [← h]
      simp only [hT.proj_loop_raisedTangle raised l t]
      linarith [(α.isTangleBand.loop_height l t).2,
        show (α.loop l t).height = (α.loop l t).proj.2 from rfl]
    · obtain ⟨i, t, ht, e⟩ := mem_iUnion.1 hw
      have hi : raised i = false := eq_false_of_ne_true fun h => hzA ⟨i, h, t, ht,
        (hproj i t).symm.trans (congrArg (fun w : FramedPoint S.punctured => w.proj.1) e)⟩
      have h := congrArg (fun w : FramedPoint S.punctured => w.proj.2) e
      rw [show (G.framedProj k z).proj.2 = z.proj.2 from rfl] at h
      rw [← h]
      simp only [hT.proj_arc_raisedTangle raised i t, hi, Bool.false_eq_true, if_false]
      linarith [(α.isTangleBand.arc_height i t ht).2,
        show (α.arc i t).height = (α.arc i t).proj.2 from rfl]
  have hhigh : ∀ k, ∀ z ∈ (β₁ k).support, G.proj k z.proj.1 ∈ A → 1 / 2 < z.proj.2 := by
    intro k z hz hzA
    obtain ⟨i, hi, t, ht, -, e⟩ := hover k z hz hzA
    exact e ▸ hT.half_lt_height_raisedTangle raised hi ht
  -- an arc of a piece is all over the raised arcs or nowhere
  have hmem : ∀ k j, ∀ u ∈ Icc (0 : ℝ) 1, (β₁ k).arc j u ∈ (β₁ k).support := fun k j u hu =>
    .inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ hu⟩)
  have hzc : ∀ k j, ContinuousOn (fun u => ((β₁ k).arc j u).proj) (Icc 0 1) := fun k j =>
    (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 2) × ℝ)
      (TangentSpace thickeningModel : (G.piece k).punctured × ℝ → Type _)).comp_continuousOn
        ((β₁ k).isTangleBand.smooth j).continuousOn
  have hall : ∀ k j, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      G.proj k ((β₁ k).arc j u).proj.1 ∈ A → G.proj k ((β₁ k).arc j v).proj.1 ∈ A := by
    intro k j u hu v hv huA
    by_contra hvA
    have hne : ∀ w ∈ Icc (0 : ℝ) 1, ((β₁ k).arc j w).proj.2 ≠ 1 / 2 := fun w hw e => by
      by_cases hwA : G.proj k ((β₁ k).arc j w).proj.1 ∈ A
      · exact (hhigh k _ (hmem k j w hw) hwA).ne' e
      · exact (hlow k _ (hmem k j w hw) hwA).ne e
    obtain ⟨w, hw, e⟩ := intermediate_value_uIcc
      ((continuous_snd.comp_continuousOn (hzc k j)).mono (uIcc_subset_Icc hv hu))
      (mem_uIcc.2 (.inl ⟨(hlow k _ (hmem k j v hv) hvA).le, (hhigh k _ (hmem k j u hu) huA).le⟩) :
        (1 / 2 : ℝ) ∈ uIcc ((β₁ k).arc j v).proj.2 ((β₁ k).arc j u).proj.2)
    exact hne w (uIcc_subset_Icc hv hu hw) e
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hmid : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  let up : ∀ k, Fin (β₁ k).numArcs → Bool := fun k j =>
    decide (G.proj k ((β₁ k).arc j 0).proj.1 ∈ A)
  have hup : ∀ k j, up k j = true ↔
      ∀ u ∈ Icc (0 : ℝ) 1, G.proj k ((β₁ k).arc j u).proj.1 ∈ A := fun k j => by
    simp only [up, decide_eq_true_eq]
    exact ⟨fun h u hu => hall k j 0 h0 u hu h, fun h => h 0 h0⟩
  have hupEnd : ∀ k p, up k p.1 = true ↔ G.proj k ((β₁ k).endPoint p).proj.1 ∈ A :=
    fun k p => (hup k p.1).trans
      ⟨fun h => h _ (endTime_mem p.2), fun h u hu => hall k p.1 _ (endTime_mem p.2) u hu h⟩
  -- inside the pieces a height is taken only once over the raised arcs
  have honce : ∀ k i j, up k i = true → up k j = true → ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1,
      ((β₁ k).arc i u).proj.2 = ((β₁ k).arc j v).proj.2 → i = j ∧ u = v := by
    intro k i j hi hj u hu v hv e
    have hu' := Ioo_subset_Icc_self hu
    have hv' := Ioo_subset_Icc_self hv
    obtain ⟨a, ha, s, hs, es, es'⟩ := hover k _ (hmem k i u hu') ((hup k i).1 hi u hu')
    obtain ⟨a', ha', t, ht, et, et'⟩ := hover k _ (hmem k j v hv') ((hup k j).1 hj v hv')
    have h₁ := hT.height_raisedTangle_mem raised ha hs
    have h₂ := hT.height_raisedTangle_mem raised ha' ht
    have heq : (α₁.arc a s).proj.2 = (α₁.arc a' t).proj.2 := es'.trans (e.trans et'.symm)
    rw [← heq] at h₂
    obtain rfl : a = a' := Tangle.eq_of_mem_raisedInterval h₁ h₂
    obtain rfl := hT.injOn_height_raisedTangle raised ha hs ht heq
    exact (β₁ k).isTangleBand.injective i j u hu' v hv' (Prod.ext
      (eq_of_proj_eq_same (es.symm.trans et)
        (G.proj_mem_offCut_of_isInteriorPoint ((β₁ k).isTangleBand.arc_interior i u hu))) e)
  -- so the heights of two of them are in one order throughout
  have horder : ∀ k i j, up k i = true → up k j = true →
      ((β₁ k).arc i (1 / 2)).proj.2 < ((β₁ k).arc j (1 / 2)).proj.2 →
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
        ((β₁ k).arc i u).proj.2 ≤ ((β₁ k).arc j v).proj.2 :=
    fun k i j hi hj hlt u hu v hv => (β₁ k).height_le_of_forall_ne
      (fun a ha c hc e => (show i ≠ j from fun e => (e ▸ hlt).false)
        (honce k i j hi hj a ha c hc e).1) hlt hu hv
  let σ : ∀ k, Equiv.Perm (Fin (β₁ k).numArcs) := fun k =>
    Tuple.sort fun j => ((β₁ k).arc j (1 / 2)).proj.2
  refine isUnit_repr_and_le_of_splitStateSum T ω G Tp π g hG.2.1 hpiece hcorner hhom hplus β₁
    (hsum α₁ β₁ hn₁.isPreimage) hn₁.numLoops_eq hemb hn₁.endEdge_ne up b (fun k i _ => hb k i)
    (fun k j => (((σ k).symm j : ℕ) : ℤ))
    (fun k i j h => (σ k).symm.injective (Fin.ext (by simpa using h)))
    (fun k i j hj hr => ?_) (fun k p k' p' e => ?_) (fun k p q e => ?_)
    (fun k p hp => hturn β₁ hn₁ b hb k p ((hupEnd k p).1 hp)) _ fun k e => ?_
  · -- separation in a piece
    have hne : i ≠ j := fun e => by
      subst e
      exact (hr hj).false
    refine ⟨fun s hs t ht e => absurd ((hemb k).2.2.2.2 i j s hs t ht e).1 hne, fun c c' hc => ?_⟩
    have hhne : ((β₁ k).endPoint (i, c)).height ≠ ((β₁ k).endPoint (j, c')).height := by
      rcases hc with hc | hc
      · exact (β₁ k).isTangleBand.heights_ne _ _ (fun e => hne (congrArg Prod.fst e)) hc
      · exact ((β₁ k).isTangleBand.heights_ne _ _ (fun e => hne (congrArg Prod.fst e).symm) hc).symm
    refine lt_of_le_of_ne ?_ hhne
    have hjA := (hup k j).1 hj _ (endTime_mem c')
    rcases Bool.eq_false_or_eq_true (up k i) with hi | hi
    · have hlt : (σ k).symm i < (σ k).symm j := by exact_mod_cast hr hi
      have hle := Tuple.monotone_sort (fun j => ((β₁ k).arc j (1 / 2)).proj.2) hlt.le
      simp only [comp_apply, σ, Equiv.apply_symm_apply] at hle
      have hlt' : ((β₁ k).arc i (1 / 2)).proj.2 < ((β₁ k).arc j (1 / 2)).proj.2 :=
        hle.lt_of_ne fun e => hne (honce k i j hi hj _ hmid _ hmid e).1
      exact horder k i j hi hj hlt' _ (endTime_mem c) _ (endTime_mem c')
    · have hiA : G.proj k ((β₁ k).endPoint (i, c)).proj.1 ∉ A := fun h =>
        by simp [(hupEnd k (i, c)).2 h] at hi
      exact ((hlow k _ (hmem k i _ (endTime_mem c)) hiA).trans
        (hhigh k _ (hmem k j _ (endTime_mem c')) hjA)).le
  · rw [Bool.eq_iff_iff, hupEnd, hupEnd]
    exact iff_of_eq (congrArg (· ∈ A) (congrArg Prod.fst e :))
  · have hq : G.proj k ((β₁ k).endPoint p).proj.1 = (α.endPoint q).proj.1 :=
      (congrArg Prod.fst e).trans (hproj q.1 _)
    have hiff : raised q.1 = true ↔ up k p.1 = true := by
      rw [hupEnd, hq]
      refine ⟨fun h => ⟨q.1, h, _, endTime_mem q.2, rfl⟩, fun ⟨i, hi, t, ht, e⟩ => ?_⟩
      rwa [(hT.2.2.2.2 i q.1 t ht _ (endTime_mem q.2) e).1] at hi
    show α.state q = _
    rw [hstate q]
    exact if_congr hiff rfl rfl
  · have hbd : ∀ k e, ((Tp k).edge e).IsBoundary := fun k e =>
      (Tp k).isBoundary_of_isIdealTriangle (hpiece k) e
    have hsh : Prod.fst '' α₁.toTangle.image = Prod.fst '' α.toTangle.image := by
      rw [← Tangle.range_shadow, ← Tangle.range_shadow]
      refine congrArg range (funext fun x => ?_)
      rcases x with ⟨i, t⟩ | ⟨i, t⟩
      · exact (congrArg Prod.fst (hT.proj_loop_raisedTangle raised i t) :)
      · exact hproj i t
    have hcar : (fun z : S.punctured × ℝ => (z.1 : S.carrier)) '' α.toTangle.image =
        (fun z : S.punctured × ℝ => (z.1 : S.carrier)) '' α₁.toTangle.image := by
      rw [← image_image (fun x : S.punctured => (x : S.carrier)) Prod.fst,
        ← image_image (fun x : S.punctured => (x : S.carrier)) Prod.fst α₁.toTangle.image, hsh]
    rw [IdealTriangulation.signedCrossingCount, ← crossingCount_congr T hsh,
      hn₁.crossingCount_eq_card hbd hG k e, hcar,
      hn₁.ncard_crossings_inter hbd hG _ k e]
    simp only [Subtype.val_injective.mem_set_image, ← hA, ← hupEnd, Finset.card_filter,
      signSum, Finset.sum_filter, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : (Tp k).endEdge (β₁ k) p = e <;> by_cases h' : up k p.1 = true <;> simp [h, h']

end SurfaceGluing

end Canon
