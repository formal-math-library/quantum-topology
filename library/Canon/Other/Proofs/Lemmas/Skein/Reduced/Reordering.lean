import Canon.Other.Proofs.Lemmas.Skein.HeightExchange.EndReorder
import Canon.Other.Proofs.Lemmas.Skein.HeightExchange.EndHeights

/-!
# Units from reordering the heights of ends

Over the shadow of an embedded diagram two ends may exchange their order in height at the cost of
a unit when their signs are equal, and when, in the order where the lower one comes first on the
edge, it has the sign `-` and the other `+`. So two height orders give classes differing by a unit
when all pairs in different orders are of these kinds.

## Main results

* `Canon.Skein.StatedTangle.exists_unit_mk_withEndHeights`
* `Canon.Skein.StatedTangle.exists_unit_mk_of_shadow_eq`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

namespace StatedTangle

variable {S : MarkedSurface} {R : Type*} [CommRing R] {u : Rˣ}
  (α : StatedTangle S.punctured)

/-- The two ends may exchange their order at the cost of a unit: their signs are equal, or the one
coming first on the edge has the sign `-` and the other `+`. -/
def MayExchange (p q : α.End) : Prop :=
  α.state p = α.state q ∨ HasMarkedCircle (α.endPoint p).proj.1 ∧
    ((S.BoundaryPrecedes (α.endPoint p).proj.1.1 (α.endPoint q).proj.1.1 ∧
        α.state p = -1 ∧ α.state q = 1) ∨
      (S.BoundaryPrecedes (α.endPoint q).proj.1.1 (α.endPoint p).proj.1.1 ∧
        α.state q = -1 ∧ α.state p = 1))

variable {α}

/-- Two choices of end heights over an embedded diagram give classes that differ by a unit, when
the pairs of ends in different orders may be exchanged. -/
theorem exists_unit_mk_withEndHeights (hT : α.toTangle.IsEmbeddedDiagram)
    {u₀ v : α.End → Ioo (0 : ℝ) 1}
    (hu₀ : Injective fun p => (α.toTangle.endComponent p, u₀ p))
    (hv : Injective fun p => (α.toTangle.endComponent p, v p))
    (h : ∀ p q, α.toTangle.endComponent p = α.toTangle.endComponent q → u₀ p < u₀ q → v q < v p →
      α.MayExchange p q) :
    ∃ c : Rˣ, StatedSkeinAlgebra.mk S.puncturedOrientation u ⟨hT.withEndHeights u₀ hu₀, α.state⟩ =
      (c : R) • StatedSkeinAlgebra.mk S.puncturedOrientation u
        ⟨hT.withEndHeights v hv, α.state⟩ := by
  have := S.secondCountableTopology_carrier
  have : LocallyCompactSpace S.punctured := S.punctured.isOpen.locallyCompactSpace
  refine α.rel_withEndHeights_of_forall_exchange hT (r := fun β γ => ∃ c : Rˣ,
    StatedSkeinAlgebra.mk S.puncturedOrientation u β =
      (c : R) • StatedSkeinAlgebra.mk S.puncturedOrientation u γ)
    (fun e => ⟨1, by rw [StatedSkeinAlgebra.mk_congr e, Units.val_one, one_smul]⟩)
    (fun ⟨c, e⟩ ⟨d, e'⟩ => ⟨c * d, by rw [e, e', smul_smul, Units.val_mul]⟩) hu₀ hv
    fun w hw p q hc hlt hgap hvqp hupq hw' => ?_
  have key : ∀ {x y : StatedSkeinAlgebra S.puncturedOrientation u},
      (∃ c : R, IsUnit c ∧ x = c • y) → ∃ c : Rˣ, x = (c : R) • y :=
    fun ⟨_, hc, e⟩ => ⟨hc.unit, e⟩
  rcases h p q hc hupq hvqp with hs | ⟨hm, ⟨hprec, hp, hq⟩ | ⟨hprec, hq, hp⟩⟩
  · exact key (α.exists_mk_withEndHeights_swap_of_eq hT hw hc hlt hgap hw' hs)
  · exact key (α.exists_mk_withEndHeights_swap_of_boundaryPrecedes hT hw hc hlt hgap hw' hm hprec
      hp hq)
  · have hlt' : (w ∘ Equiv.swap p q) q < (w ∘ Equiv.swap p q) p := by simpa using hlt
    obtain ⟨c, e⟩ := key (α.exists_mk_withEndHeights_swap_of_boundaryPrecedes (A := u) hT hw'
      hc.symm hlt' (α.gap_comp_swap hc hgap) (α.injective_comp_swap_swap hw)
      (hm.of_sameBoundaryEdge ((Tangle.sameBoundaryEdge_iff_endComponent_eq p q).2 hc)) hprec hq hp)
    refine ⟨c⁻¹, ?_⟩
    rw [e, smul_smul, Units.inv_mul, one_smul]
    congr 3
    funext r
    simp [Equiv.swap_comm q p]

/-- Two embedded diagrams over one shadow, with the same signs, have classes that differ by a
unit, when the pairs of ends in different orders may be exchanged. -/
theorem exists_unit_mk_of_shadow_eq (hT : α.toTangle.IsEmbeddedDiagram)
    {loop : Fin α.numLoops → ℝ → FramedPoint S.punctured}
    {arc : Fin α.numArcs → ℝ → FramedPoint S.punctured} (hb : IsTangleBand loop arc)
    (hl : ∀ i t, (loop i t).proj.1 = (α.loop i t).proj.1)
    (hlv : ∀ i t, ∃ c > (0 : ℝ), (loop i t).vector = (0, c))
    (ha : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (arc i t).proj.1 = (α.arc i t).proj.1)
    (hav : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∃ c > (0 : ℝ), (arc i t).vector = (0, c))
    (h : ∀ p q, α.toTangle.endComponent p = α.toTangle.endComponent q →
      (α.endPoint p).height < (α.endPoint q).height →
      (arc q.1 (endTime q.2)).height < (arc p.1 (endTime p.2)).height → α.MayExchange p q) :
    ∃ c : Rˣ, StatedSkeinAlgebra.mk S.puncturedOrientation u α =
      (c : R) • StatedSkeinAlgebra.mk S.puncturedOrientation u
        ⟨⟨α.numLoops, α.numArcs, loop, arc, hb⟩, α.state⟩ := by
  have := S.secondCountableTopology_carrier
  have : LocallyCompactSpace S.punctured := S.punctured.isOpen.locallyCompactSpace
  let v : α.End → Ioo (0 : ℝ) 1 := fun p =>
    ⟨(arc p.1 (endTime p.2)).height, hb.arc_height p.1 _ (endTime_mem p.2)⟩
  have hv : Injective fun p => (α.toTangle.endComponent p, v p) := fun p q e => by
    by_contra hne
    refine hb.heights_ne p q hne ?_ (congrArg Subtype.val (Prod.ext_iff.1 e).2)
    rw [ha _ _ (endTime_mem p.2), ha _ _ (endTime_mem q.2)]
    exact (Tangle.sameBoundaryEdge_iff_endComponent_eq p q).2 (Prod.ext_iff.1 e).1
  obtain ⟨c, e⟩ := exists_unit_mk_withEndHeights (u := u) hT
    (Tangle.injective_endComponent_height (T := α.toTangle)) hv fun p q hc h₁ h₂ => h p q hc h₁ h₂
  refine ⟨c, ?_⟩
  rw [StatedSkeinAlgebra.mk_congr (α.isIsotopic_withEndHeights hT
    Tangle.injective_endComponent_height fun p q _ => Iff.rfl), e,
    StatedSkeinAlgebra.mk_congr (((hT.isEmbeddedDiagram_withEndHeights hv)
      |>.isIsotopic_of_forall_shadow_eq hb hl hlv ha hav fun p q _ hlt => ?_).2 α.state)]
  have hp := congrArg Prod.snd (hT.proj_endPoint_withEndHeights hv p)
  have hq := congrArg Prod.snd (hT.proj_endPoint_withEndHeights hv q)
  change ((hT.withEndHeights v hv).endPoint p).height = _ at hp
  change ((hT.withEndHeights v hv).endPoint q).height = _ at hq
  rw [hp, hq] at hlt
  exact hlt

end StatedTangle

end Canon.Skein

end
