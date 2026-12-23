import Canon.Other.Proofs.Lemmas.Skein.FramedLink.CyclicPieces
import Mathlib.Topology.Connected.Basic

/-!
# Pieces that follow one another in a single cycle form a knot

When the successor permutes the pieces cyclically, their points form a connected set, so every
framed link through their framed points is a knot.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.IsPieceFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {ι : Type*} [Finite ι] [Nonempty ι] {succ : Equiv.Perm ι}
  {P : ι → ℝ × ℝ → TangentBundle I M}

/-- A framed link through the framed points of pieces that follow one another in a single cycle
has exactly one component. -/
theorem numComponents_eq_one (h : IsPieceFamily succ P) (hcyc : ∀ p q, succ.SameCycle p q) (s : ℝ)
    {L : FramedLink I M} (hL : L.support = ⋃ p, (fun τ => P p (s, τ)) '' Icc 0 1) :
    L.numComponents = 1 := by
  set C : ι → Set M := fun p => (fun τ => (P p (s, τ)).proj) '' Icc 0 1 with hC
  have hconn : IsPreconnected (⋃ p, C p) := by
    refine IsPreconnected.iUnion_of_reflTransGen (fun p => ?_) fun p q => ?_
    · refine isPreconnected_Icc.image _ ?_
      refine (FiberBundle.continuous_proj E (TangentSpace I)).comp_continuousOn
        ((h.smooth p).continuousOn.comp (Continuous.prodMk_right s).continuousOn fun τ hτ =>
          ⟨trivial, ?_, ?_⟩) <;> linarith [hτ.1, hτ.2]
    · obtain ⟨n, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq (hcyc p q)
      induction n with
      | zero => exact .refl
      | succ n ih =>
        refine ih.tail ⟨(P ((succ ^ (n + 1)) p) (s, 0)).proj, ⟨1, by simp, ?_⟩,
          ⟨0, by simp, rfl⟩⟩
        have := congrArg Bundle.TotalSpace.proj (h.next ((succ ^ n) p) s 0 (by norm_num))
        rw [add_zero] at this
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact this
  set D : Fin L.numComponents → Set M := fun i => range fun t => (L.band i t).proj with hD
  have hcover : ⋃ p, C p = ⋃ i, D i := by
    have := congrArg (Bundle.TotalSpace.proj '' ·) hL
    simp only [FramedLink.support, image_iUnion, image_image, ← range_comp] at this
    simpa [hC, hD, comp_def] using this.symm
  have hclosed : ∀ i, IsClosed (D i) := fun i => by
    have hc : Continuous fun t => (L.band i t).proj :=
      (L.isFramedLinkBand.contMDiff_proj i).continuous
    have hp : Periodic (fun t => (L.band i t).proj) 1 := fun t =>
      congrArg Bundle.TotalSpace.proj (L.isFramedLinkBand.periodic i t)
    exact (hp.compact_of_continuous one_ne_zero hc).isClosed
  have hdisj : ∀ i j, i ≠ j → Disjoint (D i) (D j) := fun i j hij =>
    Set.disjoint_left.2 fun x ⟨a, ha⟩ ⟨b, hb⟩ =>
      hij (L.isFramedLinkBand.injective i j a b (ha.trans hb.symm)).1
  obtain ⟨x, hx⟩ : (⋃ p, C p).Nonempty :=
    ⟨_, mem_iUnion.2 ⟨Classical.arbitrary ι, 0, by simp, rfl⟩⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover ▸ hx)
  have hone : ∀ j, j = i := by
    intro j
    by_contra hji
    obtain ⟨z, -, hz, hz'⟩ := isPreconnected_closed_iff.1 hconn (D i)
      (⋃ k ∈ {k | k ≠ i}, D k) (hclosed i)
      ((Set.toFinite _).isClosed_biUnion fun k _ => hclosed k)
      (fun y hy => by
        obtain ⟨k, hk⟩ := mem_iUnion.1 (hcover ▸ hy)
        by_cases hki : k = i
        · exact Or.inl (hki ▸ hk)
        · exact Or.inr (mem_biUnion hki hk))
      ⟨x, hx, hi⟩
      ⟨(L.band j 0).proj, hcover ▸ mem_iUnion.2 ⟨j, 0, rfl⟩, mem_biUnion hji ⟨0, rfl⟩⟩
    obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.1 hz'
    exact Set.disjoint_left.1 (hdisj i k (Ne.symm hk)) hz hzk
  refine le_antisymm ?_ i.pos
  by_contra hlt
  have := (hone ⟨0, i.pos⟩).trans (hone ⟨1, by omega⟩).symm
  simp at this

end Canon.IsPieceFamily
