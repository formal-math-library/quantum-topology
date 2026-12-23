import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.PictureParameter
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.Collar
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.Motion
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.Reparam

/-!
# Ribbon diagrams with one picture

Ribbon diagrams with one picture differ by numbering and increasing changes of parameter, so they
are isotopic: the changes of parameter are joined to the identity linearly.

## Main results

* `Canon.SkeinDiagram.isIsotopic_of_picture_eq`.
-/

noncomputable section

open CategoryTheory Set
open scoped Manifold ContDiff Topology
open Canon.Skein

namespace Canon.SkeinDiagram

universe u v w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type w} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S]
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y : SkeinObject V I S}

omit [FiniteDimensional ℝ E] in
/-- The initial end of an arc is off the closed strands of a diagram with the same picture. -/
lemma loop_ne_edge_start {T T' : SkeinDiagram X Y} (h : T.picture = T'.picture)
    (i : Fin T.graph.numEdges) (k : Fin T'.graph.numLoops) (s : ℝ) :
    (T'.graph.loop k s).proj ≠ (T.graph.edge i 0).proj := by
  intro e
  obtain ⟨η, hη⟩ := T'.collar
  obtain ⟨h1, h2⟩ := IsCollarWidth.loop_mem hη k s
  rw [e] at h1 h2
  rcases hx : T.graph.endpoint (i, 0) with ⟨c, q⟩ | b
  · obtain ⟨-, -, hat, -⟩ := T.graph.attached i 0 c q hx
    have hm : ((fun p : Icc (0 : ℝ × ℝ) 1 => T.graph.coupon c p), T.graph.label c) ∈
        T.picture.coupons := ⟨c, rfl⟩
    rw [h] at hm
    obtain ⟨c', hc'⟩ := hm
    refine T'.graph.loop_notMem_coupon k s c'
      ⟨_, (T.graph.label c).portPoint_mem q, ?_⟩
    rw [e, show (T.graph.edge i 0).proj = T.graph.coupon c _ by simpa using hat]
    exact congrFun (congrArg Prod.fst hc') ⟨_, (T.graph.label c).portPoint_mem q⟩
  · rcases T.free_end i 0 b hx with h0 | h0 <;> simp only [Fin.val_zero, Nat.cast_zero] at h0 <;>
      linarith [hη.1]

omit [FiniteDimensional ℝ E] in
/-- Diagrams with one picture are isotopic. -/
theorem isIsotopic_of_picture_eq [T2Space S] {T T' : SkeinDiagram X Y}
    (h : T.picture = T'.picture) : T.IsIsotopic T' := by
  obtain ⟨eL, eE, eC, φ, ψ, hcL, hcE, hcC, hφ, hψ, hl, he, hc⟩ :=
    EmbeddedRibbonGraph.exists_parameters_of_ofGraph_eq h (loop_ne_edge_start h)
      (loop_ne_edge_start h.symm)
  set c : ℝ → ℝ := Real.smoothTransition with hcdef
  have hc0 : ∀ s, 0 ≤ c s ∧ c s ≤ 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  set A : (ℝ → ℝ) → ℝ × ℝ → ℝ := fun f p => (1 - c p.1) * f p.2 + c p.1 * p.2 with hA
  have hmix : ∀ (s x : ℝ), 0 < x → 0 < (1 - c s) * x + c s := fun s x hx => by
    rcases (hc0 s).1.eq_or_lt with h0 | h0
    · rw [← h0]; linarith
    · nlinarith [hc0 s]
  have hcs : ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hsm : ∀ i, ContDiff ℝ ∞ (A (φ i)) := fun i =>
    ((contDiff_const.sub hcs).mul ((hφ i).1.comp contDiff_snd)).add (hcs.mul contDiff_snd)
  have hsm' : ∀ i, ContDiffOn ℝ ∞ (A (ψ i)) (univ ×ˢ Icc (0 : ℝ) 1) := fun i =>
    ((contDiff_const.sub hcs).contDiffOn.mul
      ((hψ i).1.comp contDiff_snd.contDiffOn fun _ hp => hp.2)).add
      (hcs.mul contDiff_snd).contDiffOn
  have hmem : ∀ i, ∀ p ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1, A (ψ i) p ∈ Icc (0 : ℝ) 1 := by
    intro i p hp
    obtain ⟨hs, h01, hpos⟩ := hψ i
    have hmono : MonotoneOn (ψ i) (Icc 0 1) := by
      refine (strictMonoOn_of_deriv_pos (convex_Icc 0 1) hs.continuousOn fun u hu => ?_).monotoneOn
      rw [interior_Icc] at hu
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 hu.2)]
      exact hpos u (Ioo_subset_Icc_self hu)
    have := hmono (left_mem_Icc.2 zero_le_one) hp.2 hp.2.1
    have := hmono hp.2 (right_mem_Icc.2 zero_le_one) hp.2.2
    exact convex_Icc (0 : ℝ) 1 ⟨by linarith [h01.1], by linarith [h01.2]⟩ hp.2
      (by linarith [hc0 p.1]) (hc0 p.1).1 (by ring)
  have hU : ∀ s, ∃ U : SkeinDiagram X Y, U.graph.HasPieces T.graph
      (fun i t => T'.graph.loop (eL i) (A (φ i) (s, t)))
      (fun i t => T'.graph.edge (eE i) (A (ψ i) (s, t)))
      fun k p => T'.graph.coupon (eC k) p := fun s => by
    obtain ⟨W, -, kL, kE, kC, hL, hE, hC, hWL, hWE, hWC⟩ := T'.exists_reparam
      (fun j t => A (φ (eL.symm j)) (s, t))
      (fun j => (hsm _).comp (contDiff_prodMk_right s))
      (fun j t => by simp only [A, (hφ (eL.symm j)).2.1 t]; ring)
      (fun j t => by
        have hd : HasDerivAt (fun u => A (φ (eL.symm j)) (s, u))
            ((1 - c s) * deriv (φ (eL.symm j)) t + c s) t :=
          ((((hφ (eL.symm j)).1.differentiable (by simp) t).hasDerivAt).const_mul (1 - c s)).add
            (by simpa using (hasDerivAt_id' t).const_mul (c s))
        rw [hd.deriv]
        exact hmix s _ ((hφ _).2.2 t))
      (fun j t => A (ψ (eE.symm j)) (s, t))
      (fun j => (hsm' _).comp (contDiff_prodMk_right s).contDiffOn fun t ht => ⟨mem_univ _, ht⟩)
      (fun j => by simp only [A, (hψ (eE.symm j)).2.1.1, (hψ (eE.symm j)).2.1.2]; constructor <;>
        ring)
      (fun j t ht => by
        have hd : HasDerivWithinAt (fun u => A (ψ (eE.symm j)) (s, u))
            ((1 - c s) * derivWithin (ψ (eE.symm j)) (Icc 0 1) t + c s) (Icc 0 1) t :=
          (((hψ (eE.symm j)).1.differentiableOn (by simp) t ht).hasDerivWithinAt.const_mul
            (1 - c s)).add (by simpa using ((hasDerivAt_id' t).const_mul (c s)).hasDerivWithinAt)
        rw [hd.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
        exact hmix s _ ((hψ _).2.2 t ht))
    refine ⟨W, eL.trans kL, eE.trans kE, eC.trans kC, fun i => (hL _).trans (hcL i),
      fun i => (hE _).trans (hcE i), fun k => (hC _).trans (hcC k), fun i t => ?_,
      fun i t ht => ?_, fun k p hp => hWC _ p hp⟩
    · simpa using hWL (eL i) t
    · simpa using hWE (eE i) t ht
  refine .rel _ _ ⟨fun i p => T'.graph.loop (eL i) (A (φ i) p),
    fun i p => T'.graph.edge (eE i) (A (ψ i) p), fun k p => T'.graph.coupon (eC k) p.2,
    fun i => (T'.graph.isFramedLinkBand.smooth _).comp (hsm i).contMDiff,
    fun i => (T'.graph.smooth_edge _).comp (hsm' i).contMDiffOn (hmem i),
    fun k => (T'.graph.smooth_coupon _).comp contDiff_snd.contMDiff, hU,
    fun i t => ?_, fun i t ht => ?_, hc,
    eL, eE, eC, hcL, hcE, hcC, fun i t => ?_, fun i t _ => ?_, fun _ _ _ => rfl⟩
  · simpa [A, c, Real.smoothTransition.zero] using hl i t
  · simpa [A, c, Real.smoothTransition.zero] using he i t ht
  · simp [A, c, Real.smoothTransition.one]
  · simp [A, c, Real.smoothTransition.one]

end Canon.SkeinDiagram

end
