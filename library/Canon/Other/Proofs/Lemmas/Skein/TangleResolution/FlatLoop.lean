import Canon.Other.Proofs.Lemmas.Skein.StatedClosed.Equiv
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Heights
import Canon.Other.Proofs.Skein.CurveLift
import Canon.Other.Proofs.Skein.Stated.Simple

/-!
# A single loop without double points as a link at the middle height

A tangle that is one vertically framed loop without double points is isotopic, as a link of the
thickening, to a link over the same simple closed curve at the middle height.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- A loop of an embedded diagram runs along a simple closed curve of the surface. -/
lemma Tangle.IsEmbeddedDiagram.exists_curve {T : Tangle F} (h : T.IsEmbeddedDiagram)
    (i : Fin T.numLoops) :
    ∃ c : SimpleClosedCurve (𝓡∂ 2) F, ∀ t, c t = (T.loop i t).proj.1 := by
  have hx : ContMDiff 𝓘(ℝ) (𝓡∂ 2) ∞ fun t => (T.loop i t).proj.1 :=
    contMDiff_shadow.comp (T.isTangleBand.loops.smooth i)
  refine ⟨⟨fun t => (T.loop i t).proj.1, hx, fun t =>
      by simp only [T.isTangleBand.loops.periodic i t],
    fun s t e => (h.2.2.1 i i s t e).2, fun t h0 => ?_⟩, fun t => rfl⟩
  obtain ⟨c, hc, e⟩ := h.1 i t
  have hi := T.isTangleBand.loops.independent i t
  rw [show (T.loop i t).2 = ((0 : EuclideanSpace ℝ (Fin 2)), c) from e] at hi
  refine fst_ne_zero_of_linearIndependent hc.ne' hi ?_
  have hh : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ fun t => (T.loop i t).height :=
    contMDiff_height.comp (T.isTangleBand.loops.smooth i)
  exact (curveVelocity_prodMk_fst (hx.mdifferentiableAt (by simp))
    (hh.mdifferentiableAt (by simp))).trans h0

/-- The middle height and unit length along the loops of an embedded diagram without arcs. -/
def Tangle.IsEmbeddedDiagram.middleHeights {T : Tangle F} (hd : T.IsEmbeddedDiagram)
    (h0 : T.numArcs = 0) : T.Heights :=
  { loopHeight := fun _ _ => 1 / 2
    loopLength := fun _ _ => 1
    arcHeight := fun a => (Fin.cast h0 a).elim0
    arcLength := fun a => (Fin.cast h0 a).elim0
    contDiff_loopHeight := fun _ => contDiff_const
    contDiff_loopLength := fun _ => contDiff_const
    contDiffOn_arcHeight := fun a => (Fin.cast h0 a).elim0
    contDiffOn_arcLength := fun a => (Fin.cast h0 a).elim0
    periodic_loopHeight := fun _ _ => rfl
    periodic_loopLength := fun _ _ => rfl
    loopHeight_mem := fun _ _ => by norm_num
    arcHeight_mem := fun a => (Fin.cast h0 a).elim0
    loopLength_pos := fun _ _ => one_pos
    arcLength_pos := fun a => (Fin.cast h0 a).elim0
    mul_pos := fun p q hne hpq => by
      rcases p with ⟨a, s⟩ | ⟨a, -⟩
      swap; · exact (Fin.cast h0 a).elim0
      rcases q with ⟨b, t⟩ | ⟨b, -⟩
      swap; · exact (Fin.cast h0 b).elim0
      simp only [Tangle.pointAt, Sum.elim_inl] at hne hpq ⊢
      rcases hpq with e | e
      · obtain ⟨rfl, m, rfl⟩ := hd.2.2.1 a b s t e
        have hp := congrArg Bundle.TotalSpace.proj
          ((T.isTangleBand.loops.periodic a).int_mul m s)
        rw [mul_one] at hp
        exact absurd hp.symm hne
      · have hb : (T.loop b t).proj.1 ∈ connectedComponentIn ((𝓡∂ 2).boundary F)
          (T.loop a s).proj.1 := e
        exact absurd (connectedComponentIn_subset _ _ hb)
          (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
            (T.isTangleBand.loop_interior b t)) }

/-- A tangle that is one loop without double points has the link of a simple closed curve at the
middle height. -/
theorem exists_middleLink {γ : StatedTangle F} (h0 : γ.numArcs = 0) (h1 : γ.numLoops = 1)
    (hd : γ.toTangle.IsEmbeddedDiagram) (k : Fin γ.numLoops) :
    ∃ (c : SimpleClosedCurve (𝓡∂ 2) F)
      (L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ)) (F × openUnitInterval)) (i : Fin L.numComponents),
      (∀ t, c t = (γ.loop k t).proj.1) ∧ L.numComponents = 1 ∧
        γ.toTangle.loopsLink.IsIsotopic L ∧ ∀ t, L.curve i t = (c t, middleHeight) := by
  obtain ⟨c, hc⟩ := hd.exists_curve k
  have hv : γ.toTangle.IsVertical := ⟨hd.1, hd.2.1⟩
  let H : γ.toTangle.Heights := hd.middleHeights h0
  have hiso : γ.toTangle.loopsLink.IsIsotopic (H.tangle hv).loopsLink :=
    StatedTangle.IsotopyStep.isIsotopic_loopsLink (α := γ) (β := ⟨H.tangle hv, γ.state⟩)
      ⟨_, _, H.isotopicVia hv, fun a => (Fin.cast h0 a).elim0⟩
  refine ⟨c, _, k, hc, h1, hiso, fun t => ?_⟩
  have hp : ((H.tangle hv).loop k t).proj = ((γ.loop k t).proj.1, (1 / 2 : ℝ)) :=
    (congrArg Bundle.TotalSpace.proj (H.pointAt_tangle hv (.inl (k, t)))).trans (proj_vertPoint ..)
  show heightLift F ((H.tangle hv).loop k t).proj = _
  rw [hp, hc t]
  exact Prod.ext rfl (Subtype.ext (Torus.coe_toHeight (by norm_num)))

/-- Isotopic stated tangles have isotopic links of loops. -/
lemma StatedTangle.IsIsotopic.isIsotopic_loopsLink {α β : StatedTangle F} (h : α.IsIsotopic β) :
    α.toTangle.loopsLink.IsIsotopic β.toTangle.loopsLink := by
  induction h with
  | rel x y hxy => exact hxy.isIsotopic_loopsLink
  | refl x => exact .refl _
  | symm x y _ e => exact .symm _ _ e
  | trans x y z _ _ e e' => exact .trans _ _ _ e e'

end Canon.Skein

end
