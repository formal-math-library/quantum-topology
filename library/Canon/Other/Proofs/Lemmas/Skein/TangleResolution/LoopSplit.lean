import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Boxing
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Restrict
import Canon.Other.Proofs.Skein.Stated.TangleMonoid

/-!
# Splitting a loop off an embedded diagram

An embedded diagram is isotopic to one of its loops stacked on top of the diagram of all other
components, since nothing lies over or under the loop.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F]

/-- A loop of an embedded diagram is split off: up to isotopy it lies above all other components.
-/
theorem exists_loopSplit {α : StatedTangle F} (h : α.toTangle.IsEmbeddedDiagram)
    (i : Fin α.numLoops) :
    ∃ (γ β : StatedTangle F) (k : Fin γ.numLoops), γ.numArcs = 0 ∧ γ.numLoops = 1 ∧
      γ.toTangle.IsEmbeddedDiagram ∧ γ.loop k = α.loop i ∧ β.toTangle.IsEmbeddedDiagram ∧
      β.numLoops < α.numLoops ∧ β.statedEnds = α.statedEnds ∧ β.image ⊆ α.image ∧
      (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (α.arc j t).proj ∈ β.image) ∧ α.IsIsotopic (γ.stack β) := by
  classical
  set f : Fin (Fintype.card {j // j ≠ i}) → Fin α.numLoops :=
    fun k => ((Fintype.equivFin {j // j ≠ i}).symm k).1 with hf
  have hf' : Function.Injective f := Subtype.val_injective.comp (Equiv.injective _)
  let γ : StatedTangle F :=
    ⟨α.toTangle.restrict (fun _ : Fin 1 => i) (fun k : Fin 0 => k.elim0)
      (fun _ _ _ => Subsingleton.elim _ _) (fun k => k.elim0), fun p => p.1.elim0⟩
  let β : StatedTangle F :=
    ⟨α.toTangle.restrict f id hf' Function.injective_id, α.state⟩
  have hv : α.toTangle.IsVertical := ⟨h.1, h.2.1⟩
  have hkey : ∀ p q : α.toTangle.Param, (α.toTangle.pointAt p).proj.1 =
      (α.toTangle.pointAt q).proj.1 → (α.toTangle.pointAt p).proj = (α.toTangle.pointAt q).proj :=
          by
    rintro (⟨a, s⟩ | ⟨a, s, hs⟩) (⟨b, t⟩ | ⟨b, t, ht⟩) e
    · obtain ⟨rfl, k, rfl⟩ := h.2.2.1 a b s t e
      have hp := congrArg Bundle.TotalSpace.proj
        ((α.isTangleBand.loops.periodic a).int_mul k s)
      rw [mul_one] at hp
      exact hp.symm
    · exact absurd e (h.2.2.2.1 a b s t ht)
    · exact absurd e.symm (h.2.2.2.1 b a t s hs)
    · obtain ⟨rfl, rfl⟩ := h.2.2.2.2 a b s hs t ht e
      rfl
  set b : Fin α.numLoops → ℝ := fun j => if j = i then 1 / 2 else 0 with hb
  have hb01 : ∀ j, 0 ≤ b j ∧ b j ≤ 1 / 2 := fun j => by
    simp only [hb]; split_ifs <;> norm_num
  let H : α.toTangle.Heights :=
    { loopHeight := fun j t => 1 / 2 * (α.loop j t).height + b j
      loopLength := fun j t => 1 / 2 * (α.loop j t).vector.2
      arcHeight := fun j t => 1 / 2 * (α.arc j t).height + 0
      arcLength := fun j t => 1 / 2 * (α.arc j t).vector.2
      contDiff_loopHeight := fun j => (contDiff_const.mul (contMDiff_iff_contDiff.1
        (contMDiff_height.comp (α.isTangleBand.loops.smooth j)))).add contDiff_const
      contDiff_loopLength := fun j => contDiff_const.mul (contMDiff_iff_contDiff.1
        (contMDiff_vectorSnd.comp (α.isTangleBand.loops.smooth j)))
      contDiffOn_arcHeight := fun j => (contDiffOn_const.mul (contMDiffOn_iff_contDiffOn.1
        (contMDiff_height.comp_contMDiffOn (α.isTangleBand.smooth j)))).add contDiffOn_const
      contDiffOn_arcLength := fun j => contDiffOn_const.mul (contMDiffOn_iff_contDiffOn.1
        (contMDiff_vectorSnd.comp_contMDiffOn (α.isTangleBand.smooth j)))
      periodic_loopHeight := fun j t => by simp only [α.isTangleBand.loops.periodic j t]
      periodic_loopLength := fun j t => by simp only [α.isTangleBand.loops.periodic j t]
      loopHeight_mem := fun j t => by
        obtain ⟨h0, h1⟩ := α.isTangleBand.loop_height j t
        constructor <;> linarith [hb01 j]
      arcHeight_mem := fun j t ht => by
        obtain ⟨h0, h1⟩ := α.isTangleBand.arc_height j t ht
        constructor <;> linarith
      loopLength_pos := fun j t => by
        obtain ⟨c, hc, e⟩ := hv.loop j t
        rw [e]; positivity
      arcLength_pos := fun j t ht => by
        obtain ⟨c, hc, e⟩ := hv.arc j t ht
        rw [e]; positivity
      mul_pos := fun p q hne hpq => by
        have hbd := Tangle.isBoundaryPoint_of_sameBoundaryEdge
          (hpq.resolve_left fun e => hne (hkey p q e))
        have hh := Tangle.height_ne_of_sameBoundaryEdge hne
          (hpq.resolve_left fun e => hne (hkey p q e))
        rcases p with ⟨a, s⟩ | ⟨a, s⟩
        · exact absurd hbd.1 (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
            (α.isTangleBand.loop_interior a s))
        rcases q with ⟨c, t⟩ | ⟨c, t⟩
        · exact absurd hbd.2 (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
            (α.isTangleBand.loop_interior c t))
        have := mul_self_pos.2 (sub_ne_zero.2 hh)
        simp only [Tangle.pointAt, Sum.elim_inr] at this ⊢
        linarith [show ((α.arc a s).height - (α.arc c t).height) *
          (1 / 2 * (α.arc a s).height + 0 - (1 / 2 * (α.arc c t).height + 0)) =
            1 / 2 * (((α.arc a s).height - (α.arc c t).height) *
              ((α.arc a s).height - (α.arc c t).height)) by ring] }
  have hvert : ∀ {z : FramedPoint F} (c : ℝ), (∃ a > (0 : ℝ), z.vector = (0, a)) →
      vertPoint z.proj.1 (1 / 2 * z.height + c) (1 / 2 * z.vector.2) = heightMap (1 / 2) c z := by
    rintro z c ⟨a, -, e⟩
    exact framedPoint_ext rfl (Prod.ext (congrArg Prod.fst e).symm rfl)
  have hloop : ∀ (j : Fin α.numLoops) t, (H.tangle hv).loop j t = heightMap (1 / 2) (b j)
      (α.loop j t) := fun j t =>
    (H.pointAt_tangle hv (.inl (j, t))).trans (hvert _ (hv.loop j t))
  have harc : ∀ (j : Fin α.numArcs), ∀ t ∈ Icc (0 : ℝ) 1,
      (H.tangle hv).arc j t = heightMap (1 / 2) 0 (α.arc j t) := fun j t ht =>
    (H.pointAt_tangle hv (.inr (j, ⟨t, ht⟩))).trans (hvert _ (hv.arc j t ht))
  have hbi : b i = 1 / 2 := if_pos rfl
  have hbj : ∀ k, b (f k) = 0 := fun k => if_neg ((Fintype.equivFin {j // j ≠ i}).symm k).2
  have hsupp : (H.tangle hv).support = (γ.stack β).support := by
    rw [StatedTangle.support_stack]
    simp only [Tangle.support, γ, β, id_eq]
    ext z
    simp only [image_union, image_iUnion, ← range_comp, image_image, mem_union, mem_iUnion,
      mem_range, mem_image, Function.comp_apply]
    constructor
    · rintro (⟨(j : Fin α.numLoops), t, rfl⟩ | ⟨(j : Fin α.numArcs), t, ht, rfl⟩)
      · by_cases e : j = i
        · exact .inl (.inl ⟨0, t, ((hloop j t).trans (by rw [e, hbi])).symm⟩)
        · refine .inr (.inl ⟨Fintype.equivFin {j // j ≠ i} ⟨j, e⟩, t, ((hloop j t).trans ?_).symm⟩)
          simp [hf, hb, e]
      · exact .inr (.inr ⟨j, t, ht, (harc j t ht).symm⟩)
    · rintro ((⟨-, t, rfl⟩ | ⟨j, -⟩) | (⟨k, t, rfl⟩ | ⟨j, t, ht, rfl⟩))
      · exact .inl ⟨i, t, (hloop i t).trans (by rw [hbi])⟩
      · exact j.elim0
      · exact .inl ⟨f k, t, (hloop (f k) t).trans (by rw [hbj])⟩
      · exact .inr ⟨j, t, ht, harc j t ht⟩
  refine ⟨γ, β, 0, rfl, rfl,
    h.restrict (hf := fun _ _ _ => Subsingleton.elim _ _) (hg := fun k => k.elim0), rfl,
    h.restrict (hf := hf') (hg := Function.injective_id), ?_, rfl, image_mono ?_,
    fun j t ht => ⟨_, .inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ ht⟩), rfl⟩, ?_⟩
  · show Fintype.card {j // j ≠ i} < α.numLoops
    simpa using Fintype.card_subtype_lt (p := fun j : Fin α.numLoops => j ≠ i) (x := i) (by simp)
  · rintro z (hz | hz) <;> obtain ⟨j, hj⟩ := mem_iUnion.1 hz
    exacts [.inl (mem_iUnion.2 ⟨f j, hj⟩), .inr (mem_iUnion.2 ⟨j, hj⟩)]
  refine (Tangle.Heights.isIsotopic α H hv).trans _ _ _
    (StatedTangle.isIsotopic_of_support_eq hsupp fun p q e => ?_)
  obtain ⟨q, c⟩ := q
  induction q using Fin.addCases with
  | left q => exact q.elim0
  | right q =>
    have e' : ((H.tangle hv).endPoint (q, c)).proj = ((γ.stack β).endPoint (Fin.natAdd 0 q, c)).proj
        := by
      show ((H.tangle hv).arc q (endTime c)).proj = _
      rw [harc q _ (endTime_mem c)]
      exact congrArg Bundle.TotalSpace.proj (congrFun (Fin.append_right
        (fun i t => heightMap (1/2) (1/2) (γ.arc i t)) (fun i t => heightMap (1/2) 0 (β.arc i t)) q)
        (endTime c)).symm
    obtain rfl := (H.tangle hv).endPoint_injective (e.trans e'.symm)
    exact congrFun (Fin.append_right (fun i b => γ.state (i, b)) (fun i b => β.state (i, b)) q) c

end Canon.Skein

end
