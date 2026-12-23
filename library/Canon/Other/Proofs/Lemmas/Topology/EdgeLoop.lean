import Canon.Other.Proofs.Lemmas.Topology.CutCover
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Edge loops through simply connected sets

When the cut open set and the set that is crossed are simply connected, an edge loop is
determined by the two points at which it enters and leaves. Such loops then multiply as their
end points say, and one that can be drawn inside the cut open set is trivial.
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval
open Path.Homotopic.Quotient (mk)

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- Two paths with the same ends inside a simply connected set are homotopic. -/
lemma _root_.IsSimplyConnected.path_homotopic {S : Set X} (hS : IsSimplyConnected S) {a b : X}
    {p q : Path a b} (hp : range p ⊆ S) (hq : range q ⊆ S) : p.Homotopic q := by
  have := hS.simplyConnectedSpace
  let lift : ∀ r : Path a b, range r ⊆ S →
      Path (⟨a, hp ⟨0, p.source⟩⟩ : S) ⟨b, hp ⟨1, p.target⟩⟩ := fun r hr =>
    { toFun := fun t => ⟨r t, hr ⟨t, rfl⟩⟩
      source' := Subtype.ext r.source
      target' := Subtype.ext r.target }
  obtain ⟨F⟩ := SimplyConnectedSpace.paths_homotopic (lift p hp) (lift q hq)
  exact ⟨{ toContinuousMap := ⟨fun z => (F z : X), continuous_subtype_val.comp F.continuous⟩
           map_zero_left := fun t => congrArg Subtype.val (F.map_zero_left t)
           map_one_left := fun t => congrArg Subtype.val (F.map_one_left t)
           prop' := fun u t ht => congrArg Subtype.val (F.prop' u t ht) }⟩

namespace IsEdgeLoop

variable {R N N' : Set X} {x₀ a b c : X} {γ γ' : FundamentalGroup X x₀}

lemma exists_of_simplyConnected (hR : IsPathConnected R) (hN : IsPathConnected N) (hx₀ : x₀ ∈ R)
    (ha : a ∈ N ∩ R) (hb : b ∈ N ∩ R) :
    ∃ γ : FundamentalGroup X x₀, IsEdgeLoop R N a b γ :=
  ⟨_, (hR.joinedIn x₀ hx₀ a ha.2).somePath, (hN.joinedIn a ha.1 b hb.1).somePath,
    (hR.joinedIn b hb.2 x₀ hx₀).somePath, range_subset_iff.2 (JoinedIn.somePath_mem _),
    range_subset_iff.2 (JoinedIn.somePath_mem _), range_subset_iff.2 (JoinedIn.somePath_mem _),
    rfl⟩

lemma unique (hR : IsSimplyConnected R) (hN : IsSimplyConnected N) (h : IsEdgeLoop R N a b γ)
    (h' : IsEdgeLoop R N a b γ') : γ = γ' := by
  obtain ⟨pa, p, pb, hpa, hp, hpb, rfl⟩ := h
  obtain ⟨qa, q, qb, hqa, hq, hqb, rfl⟩ := h'
  simp only [Path.Homotopic.Quotient.mk_trans]
  rw [Path.Homotopic.Quotient.eq.2 (hR.path_homotopic hpa hqa),
    Path.Homotopic.Quotient.eq.2 (hN.path_homotopic hp hq),
    Path.Homotopic.Quotient.eq.2 (hR.path_homotopic hpb hqb)]

lemma mono (h : IsEdgeLoop R N a b γ) (hNN' : N ⊆ N') : IsEdgeLoop R N' a b γ := by
  obtain ⟨pa, p, pb, hpa, hp, hpb, rfl⟩ := h
  exact ⟨pa, p, pb, hpa, hp.trans hNN', hpb, rfl⟩

/-- An edge loop that goes across inside the cut open set is trivial. -/
lemma eq_one (hR : IsSimplyConnected R) (h : IsEdgeLoop R N a b γ) (hN : IsSimplyConnected N)
    (hab : JoinedIn (N ∩ R) a b) : γ = 1 := by
  have hx₀ : x₀ ∈ R := let ⟨pa, _, _, hpa, _⟩ := h; hpa ⟨0, pa.source⟩
  obtain ⟨pa, p, pb, hpa, hp, hpb, rfl⟩ := h
  have hs : range hab.somePath ⊆ N ∩ R := range_subset_iff.2 hab.somePath_mem
  rw [FundamentalGroup.one_def, ← Path.Homotopic.Quotient.mk_refl]
  refine congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 ?_)
  refine ((Path.Homotopic.hcomp (Path.Homotopic.hcomp (Path.Homotopic.refl pa)
    (hN.path_homotopic hp (hs.trans inter_subset_left))) (Path.Homotopic.refl pb))).trans
    (hR.path_homotopic ?_ ?_)
  · rw [Path.trans_range, Path.trans_range]
    exact union_subset (union_subset hpa (hs.trans inter_subset_right)) hpb
  · simpa using hx₀

lemma refl (hR : IsPathConnected R) (hx₀ : x₀ ∈ R) (ha : a ∈ N ∩ R) :
    IsEdgeLoop R N a a (1 : FundamentalGroup X x₀) := by
  let s := (hR.joinedIn x₀ hx₀ a ha.2).somePath
  have hs : range s ⊆ R := range_subset_iff.2 (JoinedIn.somePath_mem _)
  refine ⟨s, Path.refl a, s.symm, hs, by simpa using ha.1, by rwa [Path.symm_range], ?_⟩
  simp only [FundamentalGroup.one_def, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.trans_symm]

lemma mul (hR : IsSimplyConnected R) (h : IsEdgeLoop R N a b γ) (h' : IsEdgeLoop R N b c γ') :
    IsEdgeLoop R N a c (γ' * γ) := by
  obtain ⟨pa, p, pb, hpa, hp, hpb, rfl⟩ := h
  obtain ⟨qa, q, qb, hqa, hq, hqb, rfl⟩ := h'
  refine ⟨pa, p.trans q, qb, hpa, ?_, hqb, ?_⟩
  · rw [Path.trans_range]; exact union_subset hp hq
  · have hback : mk pb = (mk qa).symm := by
      rw [← Path.Homotopic.Quotient.mk_symm]
      exact Path.Homotopic.Quotient.eq.2 (hR.path_homotopic hpb (by rwa [Path.symm_range]))
    rw [FundamentalGroup.mul_def]
    simp only [Path.Homotopic.Quotient.mk_trans, hback, Path.Homotopic.Quotient.trans_assoc]
    simp only [← Path.Homotopic.Quotient.trans_assoc]
    simp [Path.Homotopic.Quotient.trans_assoc]

end IsEdgeLoop

end Canon
