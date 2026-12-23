import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.ClosedPart
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.Spanning
import Canon.Other.Proofs.Lemmas.Skein.StatedSmall.DiscDiagram
import Canon.Other.Proofs.Lemmas.Topology.Plane.CapDisc
import Canon.Other.Proofs.Skein.MarkedMulticurve
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.OreLocalization.NonZeroDivisors

/-!
# The reduced skein algebra of a disc

On a closed disc with all marked points on the boundary a multicurve has no loops, and when it has
arcs, an innermost one of them cuts off a half disc with nothing over it and is so parallel to the
boundary. As multicurves span, the reduced skein algebra is thus the ground ring.

## Main results

* `Canon.MarkedSurface.FlatMulticurve.hasBoundaryParallelArc_of_disc`
* `Canon.MarkedSurface.bijective_algebraMap_reducedSkeinAlgebra_of_disc`
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff nonZeroDivisors

namespace Canon.MarkedSurface

open Skein

variable {S : MarkedSurface}

/-- On a disc a multicurve with arcs has an arc parallel to the boundary: the innermost one. -/
theorem FlatMulticurve.hasBoundaryParallelArc_of_disc (e : S.carrier ≃ₜ closedBall (0 : ℂ) 1)
    (hM : S.BoundaryMarked) (C : S.FlatMulticurve) (h0 : C.link.numArcs ≠ 0) :
    S.HasBoundaryParallelArc C.link := by
  obtain ⟨hd, hl, hp⟩ := C.isFlat
  set T := C.link.toTangle
  obtain ⟨h, hbd, hstr⟩ := hd.exists_straightening e
  have hends : ∀ j b, ‖T.discEnd e (j, b)‖ = 1 := fun j b => Tangle.norm_discEnd e T (j, b)
  obtain ⟨i, c, -, hfree⟩ := exists_innermost_chord (M := ∅)
    (a := fun j b => T.discEnd e (j, b)) hends (by simp)
    (fun j => hd.discEnd_ne e (by simp))
    (fun j k hjk => by
      show Disjoint (segment ℝ _ _) (segment ℝ _ _)
      rw [← hstr j, ← hstr k]
      refine disjoint_left.2 ?_
      rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, e'⟩
      exact hjk (hd.2.2.2.2 j k s hs t ht
        (Subtype.ext (h.injective (Subtype.ext e'.symm)))).1)
    ⟨⟨0, Nat.pos_of_ne_zero h0⟩, false, by simp⟩
  set x := T.discEnd e (i, c)
  set y := T.discEnd e (i, !c)
  obtain ⟨P, hPc, hPi, hPcap, hPup, hPlow⟩ := exists_capDisc (hends i c) (hends i !c)
    (hd.discEnd_ne e (p := (i, c)) (q := (i, !c)) (by simp))
  have hPmem : ∀ z : closedBall (0 : ℂ) 1, P z ∈ closedBall (0 : ℂ) 1 := fun z =>
    mem_closedBall_zero_iff.2 (hPcap z z.2).1
  let f : closedBall (0 : ℂ) 1 → S.carrier := fun z => h.symm ⟨P z, hPmem z⟩
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hf : Topology.IsEmbedding f := (Continuous.isClosedEmbedding
    (h.symm.continuous.comp
      ((hPc.comp_continuous continuous_subtype_val fun z => z.2).subtype_mk hPmem))
    fun z w hzw => Subtype.ext (hPi z.2 w.2
      (congrArg Subtype.val (h.symm.injective hzw)))).isEmbedding
  have hseg : segment ℝ x y =
      (fun t => (h ((T.arc i t).proj.1 : S.carrier) : ℂ)) '' Icc 0 1 := by
    rw [hstr i]
    cases c
    exacts [rfl, segment_symm ℝ _ _]
  refine ⟨T, i, f, .refl _, hp, hf, ?_, ?_, fun z hz _ => hM hz,
    fun s hs t ht he => (hd.2.2.2.2 i i s hs t ht (Subtype.ext he)).2, hd.2.1 i, ?_⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨z, ⟨hz, him⟩, hPz⟩ :=
        hPup.superset (hseg.superset (mem_image_of_mem _ ht))
      exact ⟨⟨z, mem_closedBall_zero_iff.2 hz.le⟩, ⟨hz, him⟩,
        h.symm_apply_eq.2 (Subtype.ext hPz)⟩
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨t, ht, hte⟩ := hseg.subset (hPup.subset (mem_image_of_mem P hz))
      exact ⟨t, ht, (h.symm_apply_eq.2 (Subtype.ext hte.symm)).symm⟩
  · rintro _ ⟨z, ⟨hz, him⟩, rfl⟩
    exact (norm_eq_one_iff_mem_boundary h _).1
      (by simpa [f] using hPlow z hz him)
  · rintro k ⟨p, hpmem, rfl⟩ ⟨z, hz⟩
    rcases hpmem with hpmem | hpmem
    · obtain ⟨j, -⟩ := mem_iUnion.1 hpmem
      exact absurd j.isLt (by simp [hd.numLoops_eq_zero_of_disc e hM hl])
    obtain ⟨j, u, hu, rfl⟩ := mem_iUnion.1 hpmem
    rcases eq_or_ne j i with rfl | hji
    · exact ⟨u, hu, rfl⟩
    have hpos := hfree j hji (h ((T.arc j u).proj.1 : S.carrier) : ℂ)
      (hstr j ▸ mem_image_of_mem _ hu)
    rw [← congrArg Subtype.val (h.symm_apply_eq.1 hz)] at hpos
    exact absurd hpos (not_lt.2 (hPcap z z.2).2)

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- **The disc.** The reduced skein algebra of a closed disc with all marked points on the boundary
is the ground ring. -/
theorem bijective_algebraMap_reducedSkeinAlgebra_of_disc
    (hdisc : Nonempty (S.carrier ≃ₜ closedBall (0 : ℂ) 1)) (hM : S.BoundaryMarked) :
    Function.Bijective (algebraMap R (S.ReducedSkeinAlgebra R A)) := by
  obtain ⟨e⟩ := hdisc
  refine ⟨S.injective_algebraMap_reducedSkeinAlgebra R A, fun x => ?_⟩
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R (S.reducedRelation R A) x
  let M : Submodule R (S.MarkedSkeinAlgebra R A) := Submodule.comap
    (S.toReducedSkeinAlgebra R A).toLinearMap
    (Subalgebra.toSubmodule (⊥ : Subalgebra R (S.ReducedSkeinAlgebra R A)))
  suffices hle : ⊤ ≤ M by
    obtain ⟨r, hr⟩ := Algebra.mem_bot.1 (hle (Submodule.mem_top : a ∈ ⊤))
    exact ⟨r, hr⟩
  refine MarkedSkeinAlgebra.span_multicurves_eq_top S R A ▸ Submodule.span_le.2 ?_
  rintro _ ⟨C, rfl⟩
  show S.toReducedSkeinAlgebra R A (MarkedSkeinAlgebra.mk R A C.link C.isLink) ∈
    (⊥ : Subalgebra R (S.ReducedSkeinAlgebra R A))
  rcases eq_or_ne C.link.numArcs 0 with h0 | h0
  · have hl : C.link.numLoops = 0 := C.isFlat.1.numLoops_eq_zero_of_disc e hM C.isFlat.2.1
    have hiso : C.link.IsIsotopic (StatedTangle.empty S.punctured) := by
      refine StatedTangle.isIsotopic_of_support_eq ?_ fun p => (Fin.cast h0 p.1).elim0
      refine ((eq_empty_iff_forall_notMem.2 fun z hz => ?_).trans
        (eq_empty_iff_forall_notMem.2 fun z hz => ?_).symm)
      · rcases hz with hz | hz
        · exact (Fin.cast hl (mem_iUnion.1 hz).choose).elim0
        · exact (Fin.cast h0 (mem_iUnion.1 hz).choose).elim0
      · rcases hz with hz | hz <;> exact (mem_iUnion.1 hz).choose.elim0
    have hempty : S.IsLink (StatedTangle.empty S.punctured) := isLink_of_numArcs_eq_zero rfl
    have hone : MarkedSkeinAlgebra.mk R A (StatedTangle.empty S.punctured) hempty = 1 := by
      unfold MarkedSkeinAlgebra.mk linkVector
      rw [show (⟨TangleClass.mk (StatedTangle.empty S.punctured), _⟩ : S.linkClasses) = 1 from
        Subtype.ext rfl, MulOpposite.op_one, ← MonoidAlgebra.one_def, map_one]
      rfl
    rw [MarkedSkeinAlgebra.mk_eq_of_isIsotopic C.isLink hempty hiso, hone, map_one]
    exact one_mem _
  · rw [show S.toReducedSkeinAlgebra R A (MarkedSkeinAlgebra.mk R A C.link C.isLink) = 0 from
      (RingQuot.mkAlgHom_rel R (s := S.reducedRelation R A)
        ⟨C.link, C.isLink, C.hasBoundaryParallelArc_of_disc e hM h0, rfl, rfl⟩).trans
        (map_zero _)]
    exact zero_mem _

end Canon.MarkedSurface

end
