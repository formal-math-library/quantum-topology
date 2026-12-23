import Canon.Other.Proofs.Lemmas.Manifold.TangentMapFamily
import Canon.Other.Proofs.Lemmas.Skein.Stated.SkeinMap
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Heights
import Canon.Other.Proofs.Lemmas.Skein.TangleSupport
import Canon.Other.Proofs.Manifold.Surface.MappingClassGroup
import Canon.Other.Proofs.Skein.Stated.Simple
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Isotopies of diagrams on the surface

A smooth family of diffeomorphisms of the surface from the identity moves a stated tangle by an
isotopy. Two embedded diagrams with the same shadow, the same signs and the same order of the
heights over each boundary edge are isotopic. So diagrams of stated tangles are moved by moving
their shadows on the surface.

## Main results

* `Canon.Skein.StatedTangle.isIsotopic_of_shadow_eq`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

namespace Tangle

/-- An embedded diagram has vertical framing. -/
lemma IsEmbeddedDiagram.isVertical {T : Tangle F} (h : T.IsEmbeddedDiagram) : T.IsVertical :=
  ⟨h.1, h.2.1⟩

/-- In an embedded diagram parameters over one point of the surface give one point. -/
lemma IsEmbeddedDiagram.proj_eq {T : Tangle F} (h : T.IsEmbeddedDiagram) {p q : T.Param}
    (e : (T.pointAt p).proj.1 = (T.pointAt q).proj.1) :
    (T.pointAt p).proj = (T.pointAt q).proj := by
  obtain ⟨-, -, h₁, h₂, h₃⟩ := h
  rcases p with ⟨i, s⟩ | ⟨i, s, hs⟩ <;> rcases q with ⟨j, t⟩ | ⟨j, t, ht⟩
  · obtain ⟨rfl, k, rfl⟩ := h₁ i j s t e
    show (T.loop i s).proj = (T.loop i (s + k)).proj
    rw [← mul_one (k : ℝ), ((T.isTangleBand.loops.periodic i).int_mul k) s]
  · exact absurd e (h₂ i j s t ht)
  · exact absurd e.symm (h₂ j i t s hs)
  · obtain ⟨rfl, rfl⟩ := h₃ i j s hs t ht e
    rfl

/-- The shadows of the points of a tangle. -/
lemma range_shadow (T : Tangle F) :
    range (fun p => (T.pointAt p).proj.1) = Prod.fst '' T.image := by
  rw [image, ← T.range_pointAt, ← range_comp, ← range_comp]
  rfl

end Tangle

namespace StatedTangle

/-- Embedded diagrams with the same shadow, the same signs and the same order of the heights over
each boundary edge are isotopic. -/
theorem isIsotopic_of_shadow_eq [T2Space F] [SigmaCompactSpace F] {α β : StatedTangle F}
    (hα : α.IsEmbeddedDiagram) (hβ : β.IsEmbeddedDiagram)
    (himg : Prod.fst '' α.image = Prod.fst '' β.image)
    (hstate : ∀ p q, (α.endPoint p).proj.1 = (β.endPoint q).proj.1 → β.state q = α.state p)
    (hord : ∀ p p' q q', (α.endPoint p).proj.1 = (β.endPoint q).proj.1 →
      (α.endPoint p').proj.1 = (β.endPoint q').proj.1 →
      SameBoundaryEdge (α.endPoint p).proj.1 (α.endPoint p').proj.1 →
      (α.endPoint p).height < (α.endPoint p').height →
      (β.endPoint q).height < (β.endPoint q').height) :
    α.IsIsotopic β := by
  classical
  rw [← Tangle.range_shadow, ← Tangle.range_shadow] at himg
  -- a height on the surface with the values of `β` under its ends
  let x : β.End → F := fun q => (β.endPoint q).proj.1
  have hx : Injective x := fun q q' e =>
    β.endPoint_injective (hβ.proj_eq (p := β.endParam q) (q := β.endParam q') e)
  let t : F → Set ℝ := fun y => {h | h ∈ Ioo (0 : ℝ) 1 ∧ ∀ q, x q = y → h = (β.endPoint q).height}
  have ht : ∀ y, Convex ℝ (t y) := fun y => by
    refine convex_iff_forall_pos.2 fun a ha b hb u v hu hv huv => ⟨?_, fun q hq => ?_⟩
    · exact convex_Ioo (0 : ℝ) 1 ha.1 hb.1 hu.le hv.le huv
    · rw [ha.2 q hq, hb.2 q hq, ← add_smul, huv, one_smul]
  obtain ⟨f, hf⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (𝓡∂ 2) (n := (⊤ : ℕ∞)) ht
    fun y => by
      by_cases h : ∃ q, x q = y
      · obtain ⟨q, rfl⟩ := h
        refine ⟨(β.endPoint q).height, ?_⟩
        have hfin : (x '' {q}ᶜ).Finite := toFinite _
        filter_upwards [hfin.isClosed.isOpen_compl.mem_nhds
          fun ⟨q', hq', e⟩ => hq' (hx e)] with z hz
        refine ⟨β.isTangleBand.arc_height _ _ (endTime_mem q.2), fun q' e => ?_⟩
        rcases eq_or_ne q' q with rfl | hne
        · rfl
        · exact absurd ⟨q', hne, e⟩ hz
      · refine ⟨1 / 2, ?_⟩
        filter_upwards [(finite_range x).isClosed.isOpen_compl.mem_nhds
          fun ⟨q, e⟩ => h ⟨q, e⟩] with z hz
        exact ⟨⟨by norm_num, by norm_num⟩, fun q e => absurd ⟨q, e⟩ hz⟩
  have hf' : ∀ q, f (x q) = (β.endPoint q).height := fun q => (hf _).2 q rfl
  have hfs : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ f := f.contMDiff
  -- over a boundary point of a shadow lies an end
  have hend : ∀ (T : Tangle F) (p : T.Param), (𝓡∂ 2).IsBoundaryPoint (T.pointAt p).proj.1 →
      ∃ e : T.End, (T.endPoint e).proj = (T.pointAt p).proj := fun T p hp =>
    (T.exists_endPoint_of_mem_support (T.range_pointAt ▸ mem_range_self p) hp).imp fun _ h => by
      rw [h]
  have hover : ∀ p : α.End, ∃ q, (α.endPoint p).proj.1 = x q := fun p => by
    obtain ⟨w, hw⟩ := himg.subset ⟨α.endParam p, rfl⟩
    have hwb : (𝓡∂ 2).IsBoundaryPoint (β.pointAt w).proj.1 :=
      (congrArg (𝓡∂ 2).IsBoundaryPoint hw).mpr (α.isTangleBand.end_boundary p.1 p.2)
    obtain ⟨q, hq⟩ := hend β.toTangle w hwb
    exact ⟨q, hw.symm.trans (congrArg Prod.fst hq).symm⟩
  let heights : ∀ (T : Tangle F), (∀ p q : T.Param, (T.pointAt p).proj ≠ (T.pointAt q).proj →
      (T.pointAt p).proj.1 = (T.pointAt q).proj.1 ∨
        SameBoundaryEdge (T.pointAt p).proj.1 (T.pointAt q).proj.1 →
      0 < ((T.pointAt p).height - (T.pointAt q).height) *
        (f (T.pointAt p).proj.1 - f (T.pointAt q).proj.1)) → T.Heights := fun T hT =>
    { loopHeight := fun i t => f (T.loop i t).proj.1
      loopLength := fun _ _ => 1
      arcHeight := fun i t => f (T.arc i t).proj.1
      arcLength := fun _ _ => 1
      contDiff_loopHeight := fun i => contMDiff_iff_contDiff.1
        (hfs.comp (contMDiff_shadow.comp (T.isTangleBand.loops.smooth i)))
      contDiff_loopLength := fun _ => contDiff_const
      contDiffOn_arcHeight := fun i => contMDiffOn_iff_contDiffOn.1
        (hfs.comp_contMDiffOn (contMDiff_shadow.comp_contMDiffOn (T.isTangleBand.smooth i)))
      contDiffOn_arcLength := fun _ => contDiffOn_const
      periodic_loopHeight := fun i t => by simp only [T.isTangleBand.loops.periodic i t]
      periodic_loopLength := fun _ _ => rfl
      loopHeight_mem := fun _ _ => (hf _).1
      arcHeight_mem := fun _ _ _ => (hf _).1
      loopLength_pos := fun _ _ => one_pos
      arcLength_pos := fun _ _ _ => one_pos
      mul_pos := fun p q hne h => by
        rcases p with ⟨i, s⟩ | ⟨i, s⟩ <;> rcases q with ⟨j, u⟩ | ⟨j, u⟩ <;> exact hT _ _ hne h }
  -- the order is kept
  have key : ∀ (T : Tangle F), T.IsEmbeddedDiagram →
      (∀ e e' : T.End, SameBoundaryEdge (T.endPoint e).proj.1 (T.endPoint e').proj.1 →
        (T.endPoint e).height < (T.endPoint e').height →
        f (T.endPoint e).proj.1 < f (T.endPoint e').proj.1) →
      ∀ p q : T.Param, (T.pointAt p).proj ≠ (T.pointAt q).proj →
        (T.pointAt p).proj.1 = (T.pointAt q).proj.1 ∨
          SameBoundaryEdge (T.pointAt p).proj.1 (T.pointAt q).proj.1 →
        0 < ((T.pointAt p).height - (T.pointAt q).height) *
          (f (T.pointAt p).proj.1 - f (T.pointAt q).proj.1) := by
    intro T hT hmono p q hne h
    rcases h with h | h
    · exact absurd (hT.proj_eq h) hne
    obtain ⟨e, he⟩ := hend T p
      (connectedComponentIn_nonempty_iff.1 ⟨_, h⟩ : _ ∈ (𝓡∂ 2).boundary F)
    obtain ⟨e', he'⟩ := hend T q
      (connectedComponentIn_subset _ _ h : (T.pointAt q).proj.1 ∈ (𝓡∂ 2).boundary F)
    simp only [FramedPoint.height] at hmono ⊢
    rw [← he, ← he'] at h hne ⊢
    rcases lt_trichotomy (T.endPoint e).proj.2 (T.endPoint e').proj.2 with h2 | h2 | h2
    · exact mul_pos_of_neg_of_neg (by linarith) (sub_neg.2 (hmono e e' h h2))
    · exact absurd h2 (T.isTangleBand.heights_ne e e' (fun e'' => hne (e'' ▸ rfl)) h)
    · have h' : SameBoundaryEdge (T.endPoint e').proj.1 (T.endPoint e).proj.1 := by
        have hm := connectedComponentIn_nonempty_iff.1 ⟨_, h⟩
        rw [SameBoundaryEdge, ← connectedComponentIn_eq h]
        exact mem_connectedComponentIn hm
      exact mul_pos (by linarith) (sub_pos.2 (hmono e' e h' h2))
  have hkα := key _ hα fun e e' h hlt => by
    obtain ⟨q, hq⟩ := hover e
    obtain ⟨q', hq'⟩ := hover e'
    rw [hq, hq', hf', hf']
    exact hord e e' q q' hq hq' h hlt
  have hkβ := key _ hβ fun e e' _ hlt => by
    show f (x e) < f (x e')
    rwa [hf', hf']
  let H := heights α.toTangle hkα
  let H' := heights β.toTangle hkβ
  refine (H.isIsotopic α hα.isVertical).trans _ _ _ (.trans _ _ _ ?_
    (H'.isIsotopic β hβ.isVertical).symm)
  have hrange : ∀ (T : Tangle F) (hT : T.IsEmbeddedDiagram) h,
      ((heights T h).tangle hT.isVertical).support =
        (fun y => vertPoint y (f y) 1) '' range (fun p => (T.pointAt p).proj.1) := by
    intro T hT h
    rw [← Tangle.range_pointAt, ← range_comp]
    refine congrArg range (funext fun p => ?_)
    refine (Tangle.Heights.pointAt_tangle (H := heights T h) hT.isVertical p).trans ?_
    rcases p with ⟨i, s⟩ | ⟨i, s⟩ <;> rfl
  refine isIsotopic_of_support_eq ?_ fun p q e => hstate p q ?_
  · exact (hrange _ hα hkα).trans ((congrArg _ himg).trans (hrange _ hβ hkβ).symm)
  · have hp := congrArg (fun z : F × ℝ => z.1) e
    simp only [Tangle.Heights.tangle, Tangle.endPoint, Tangle.Heights.arcStage] at hp
    exact hp

end StatedTangle

end Canon.Skein
