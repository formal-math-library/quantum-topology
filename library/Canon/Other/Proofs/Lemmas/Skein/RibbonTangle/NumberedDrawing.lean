import Canon.Other.Proofs.Lemmas.Knot.Tangle.LabelConnected
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedDiagram
import Canon.Other.Proofs.Lemmas.Knot.Tangle.TracedProjection
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.TracedDrawing

/-!
# A drawing of a framed link is a numbered diagram of it

When a link in general position, blackboard framed and isotopic to a framed link, runs along the
ribbons of a drawing without coupons in the colours of the components, and each colour is drawn
connected, the drawn diagram is a numbered diagram of the framed link: its crossings are the
double points, and as many components as colours leave the free circles for the others.

## Main results

* `Canon.Skein.RunsOnRibbons.isNumberedDiagram`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein

open SlicedTangle

variable {F : SpatialFramedLink} {L : Link} {e : Fin L.numComponents ≃ Fin F.numComponents}
  {P : SpacePicture (Fin F.numComponents) (NoCoupon (Fin F.numComponents))}
  {d : SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents)) [] []}

private theorem exists_end_colour {κ : Type*} {x : Slice κ (NoCoupon κ)} {k : ℕ}
    {γ : κ × (ℝ → EuclideanSpace ℝ (Fin 3))} (hγ : γ ∈ x.pieces k) :
    ∃ a ∈ x.src ++ x.tgt, a.1 = γ.1 := by
  obtain ⟨l, g, r⟩ := x
  simp only [Slice.pieces, List.mem_append, List.mem_mapIdx] at hγ
  rcases hγ with (⟨j, hj, rfl⟩ | hγ) | ⟨j, hj, rfl⟩
  · exact ⟨l[j], by simp [Slice.src], rfl⟩
  · cases g with
    | coupon box => exact nomatch box
    | cup a =>
      obtain rfl := List.mem_singleton.1 hγ
      exact ⟨a, by simp [Slice.tgt, Generator.tgt], rfl⟩
    | cap a =>
      obtain rfl := List.mem_singleton.1 hγ
      exact ⟨a, by simp [Slice.src, Generator.src], rfl⟩
    | crossing a b o =>
      simp only [Generator.pieces, List.mem_cons, List.not_mem_nil, or_false] at hγ
      rcases hγ with rfl | rfl
      · exact ⟨a, by simp [Slice.src, Generator.src], rfl⟩
      · exact ⟨b, by simp [Slice.src, Generator.src], rfl⟩
  · exact ⟨r[j], by simp [Slice.src], rfl⟩

/-- **A drawing of a framed link is a numbered diagram of it.** -/
theorem RunsOnRibbons.isNumberedDiagram (h : RunsOnRibbons L e P) (hL : L.IsGeneric)
    (hd : IsDrawing P d)
    (hconn : ∀ i, IsConnected {p | ∃ v, (i, p, v) ∈ d.drawnStrands})
    (hiso : (L.blackboard hL.immersed).IsIsotopicVia F e) : d.IsNumberedDiagram := by
  have hocc : ∀ i, ∃ x ∈ d.slices, ∃ a ∈ x.src ++ x.tgt, a.1 = i := fun i => by
    obtain ⟨p, v, γ, hγ, u, -, hq⟩ := (hconn i).nonempty
    rw [pieces_of_closed] at hγ
    obtain ⟨_, hl, hγ⟩ := List.mem_flatten.1 hγ
    obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.1 hl
    obtain ⟨a, ha, e'⟩ := exists_end_colour hγ
    exact ⟨_, List.getElem_mem hk, a, ha, e'.trans (congrArg Prod.fst hq).symm⟩
  obtain ⟨A, X, -, hA, hT, hpair, -, hcover, hlab⟩ :=
    h.exists_traced hL (by norm_num : (-1 : ℝ) < 1) d.isPath hd.2.1
  obtain rfl : A = [] := List.length_eq_zero_iff.1 hA
  obtain ⟨-, strand, hV, hpt⟩ := Traced.exists_isProjectionVia d hT hL.immersed
    (by
      refine List.pairwise_map.2 (hpair.imp fun {y y'} hlt he => ?_)
      exact hlt.ne (congrArg Prod.snd he))
    (fun i u hu => hcover i u hu (abs_le.1 (hd.1 _ (.inl
      (h.image ▸ mem_iUnion.2 ⟨i, u, rfl⟩))).2.1))
    (.inr ((isComponentLabelled_of_isConnected d hocc hconn).1.trans
      (Fin.equiv_iff_eq.1 ⟨e⟩).symm))
  refine ⟨L, hL, strand, e, hV, hiso, fun c => ?_, hocc⟩
  have hlen : d.crossingLabels.length = X.length := hlab.length_eq
  have hc : c.1 < d.crossingLabels.length := by rw [length_crossingLabels]; exact c.2
  rw [List.getElem?_eq_getElem hc]
  refine congrArg some ((List.forall₂_iff_get.1 hlab).2 c.1 hc (hlen ▸ hc)
    (strand (c, true)).1 (strand (c, true)).2 (strand (c, false)).1 (strand (c, false)).2 ?_ ?_)
  · rw [hpt, if_pos rfl, List.getD_eq_getElem]
    rfl
  · rw [hpt, if_neg Bool.false_ne_true, List.getD_eq_getElem]
    rfl

end Canon.Skein
