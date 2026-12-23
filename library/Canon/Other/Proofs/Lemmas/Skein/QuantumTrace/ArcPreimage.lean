import Canon.Other.Proofs.Lemmas.Manifold.CutComplement
import Canon.Other.Proofs.Lemmas.Skein.Stated.EndTime
import Canon.Other.Proofs.Skein.QuantumTrace.StateSum
import Mathlib.Topology.Order.IntermediateValue

/-!
# The inverse image of one arc

Let a tangle be one arc without double points in the surface. The arcs of its inverse image in
the pieces run monotonically over intervals of its times whose interiors are disjoint, and there
are no loops.

## Main results

* `Canon.SurfaceGluing.IsPreimage.exists_arc_times`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

/-- A continuous function on an interval with equal values at the ends is not injective inside. -/
lemma not_injOn_Ioo_of_eq_ends {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (h : f 0 = f 1) :
    ¬InjOn f (Ioo 0 1) := fun hi => by
  obtain ⟨m, hm, hne⟩ : ∃ m ∈ Ioo (0 : ℝ) 1, f m ≠ f 0 := by
    by_contra! h0
    have := hi (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)
      (show (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)
      ((h0 _ (by norm_num)).trans (h0 _ (by norm_num)).symm)
    norm_num at this
  have hmem : (f 0 + f m) / 2 ∈ uIcc (f 0) (f m) := by
    rcases le_total (f 0) (f m) with h' | h'
    · rw [uIcc_of_le h']
      exact ⟨by linarith, by linarith⟩
    · rw [uIcc_of_ge h']
      exact ⟨by linarith, by linarith⟩
  have hc : (f 0 + f m) / 2 ≠ f 0 ∧ (f 0 + f m) / 2 ≠ f m := by
    constructor <;> intro e <;> apply hne <;> linarith
  obtain ⟨a, ha, ea⟩ := intermediate_value_uIcc (hf.mono (by
    rw [uIcc_of_le hm.1.le]; exact Icc_subset_Icc_right hm.2.le)) hmem
  obtain ⟨b, hb, eb⟩ := intermediate_value_uIcc (hf.mono (by
    rw [uIcc_of_le hm.2.le]; exact Icc_subset_Icc_left hm.1.le))
    (show (f 0 + f m) / 2 ∈ uIcc (f m) (f 1) by rwa [uIcc_comm, ← h])
  rw [uIcc_of_le hm.1.le] at ha
  rw [uIcc_of_le hm.2.le] at hb
  have ha' : a ∈ Ioo 0 m := ⟨ha.1.lt_of_ne fun e => hc.1 (by rw [← ea, ← e]),
    ha.2.lt_of_ne fun e => hc.2 (by rw [← ea, e])⟩
  have hb' : b ∈ Ioo m 1 := ⟨hb.1.lt_of_ne fun e => hc.2 (by rw [← eb, ← e]),
    hb.2.lt_of_ne fun e => hc.1 (by rw [← eb, e, h])⟩
  exact (ha'.2.trans hb'.1).ne
    (hi ⟨ha'.1, ha'.2.trans hm.2⟩ ⟨hm.1.trans hb'.1, hb'.2⟩ (ea.trans eb.symm))

namespace SurfaceGluing.IsPreimage

open Skein

variable {S : MarkedSurface} {G : SurfaceGluing S} {α : Tangle S.punctured}
  {β : ∀ k, Tangle (G.piece k).punctured}

/-- The inverse image of one arc without double points in the surface has no loops, and the
position on the arc is a continuous injective function along each of its arcs. Two points inside
these arcs with one position are one point. -/
theorem exists_arc_times (h : G.IsPreimage α β) {i₀ : Fin α.numArcs}
    (hall : ∀ w ∈ α.support, ∃ t ∈ Icc (0 : ℝ) 1, α.arc i₀ t = w)
    (hinj : InjOn (fun t => (α.arc i₀ t).proj.1) (Icc 0 1)) :
    (∀ k, (β k).numLoops = 0) ∧
      ∃ τ : ∀ k, Fin (β k).numArcs → ℝ → ℝ,
        (∀ k j, ContinuousOn (τ k j) (Icc 0 1) ∧ InjOn (τ k j) (Icc 0 1)) ∧
        (∀ k j, ∀ u ∈ Icc (0 : ℝ) 1, τ k j u ∈ Icc (0 : ℝ) 1 ∧
          G.framedProj k ((β k).arc j u) = α.arc i₀ (τ k j u)) ∧
        ∀ k j k' j', ∀ u ∈ Ioo (0 : ℝ) 1, ∀ u' ∈ Ioo (0 : ℝ) 1, τ k j u = τ k' j' u' →
          (⟨k, j⟩ : Σ k, Fin (β k).numArcs) = ⟨k', j'⟩ := by
  classical
  -- the time of a position
  set e : Icc (0 : ℝ) 1 → S.punctured := fun t => (α.arc i₀ t).proj.1
  have hec : Continuous e := continuousOn_iff_continuous_domRestrict.1
    (continuous_fst.comp_continuousOn ((FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 2) × ℝ)
      (TangentSpace thickeningModel (M := S.punctured × ℝ))).comp_continuousOn
        (α.isTangleBand.smooth i₀).continuousOn))
  have hei : Injective e := fun s t he => Subtype.ext (hinj s.2 t.2 he)
  have hemb : Topology.IsEmbedding e := (hec.isClosedEmbedding hei).isEmbedding
  -- points inside the pieces lie off the cut
  have hoff : ∀ k (x : (G.piece k).punctured), (𝓡∂ 2).IsInteriorPoint x → ∀ c,
      (G.proj k x : S.carrier) ∉ (G.cutArc c).inner := fun k x hx c hc =>
    ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 hx
      ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 ((G.fibre_cut _ ⟨c, hc⟩).2 ⟨k, x⟩ rfl))
  have heq : ∀ {k k' : Fin G.numPieces} {q : FramedPoint (G.piece k).punctured}
      {q' : FramedPoint (G.piece k').punctured}, (𝓡∂ 2).IsInteriorPoint q.proj.1 →
      ∀ t : ℝ, G.framedProj k q = α.arc i₀ t → G.framedProj k' q' = α.arc i₀ t →
        (⟨k, q.proj⟩ : Σ k, (G.piece k).punctured × ℝ) = ⟨k', q'.proj⟩ := by
    intro k k' q q' hq t e₁ e₂
    have hp : G.thickProj k q.proj = G.thickProj k' q'.proj :=
      congrArg (·.proj) (e₁.trans e₂.symm)
    obtain ⟨rfl, hx⟩ := Sigma.mk.inj (G.injective_off_cut ⟨k, q.proj.1⟩ ⟨k', q'.proj.1⟩
      (congrArg Prod.fst hp) (hoff k _ hq))
    exact congrArg (Sigma.mk k) (Prod.ext (eq_of_heq hx) (congrArg Prod.snd hp :))
  -- the position along a curve of the inverse image
  have hcurve : ∀ (k : Fin G.numPieces) (a : ℝ → FramedPoint (G.piece k).punctured),
      ContinuousOn a (Icc 0 1) → (∀ u ∈ Icc (0 : ℝ) 1, a u ∈ (β k).support) →
      ∃ τ : ℝ → ℝ, ContinuousOn τ (Icc 0 1) ∧ ∀ u ∈ Icc (0 : ℝ) 1, τ u ∈ Icc (0 : ℝ) 1 ∧
        G.framedProj k (a u) = α.arc i₀ (τ u) := by
    intro k a ha hsupp
    have ht : ∀ u : Icc (0 : ℝ) 1, ∃ t : Icc (0 : ℝ) 1,
        G.framedProj k (a u) = α.arc i₀ t := fun u => by
      obtain ⟨t, ht, e'⟩ := hall _ ((h k).subset (hsupp u u.2))
      exact ⟨⟨t, ht⟩, e'.symm⟩
    choose τ₀ hτ₀ using ht
    have hτc : Continuous τ₀ := by
      refine hemb.continuous_iff.2 ?_
      rw [show e ∘ τ₀ = fun u : Icc (0 : ℝ) 1 => G.proj k (a u).proj.1 from
        funext fun u => (congrArg (fun w => w.proj.1) (hτ₀ u)).symm]
      exact (G.proj_contMDiff k).continuous.comp (continuous_fst.comp
        ((FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 2) × ℝ)
          (TangentSpace thickeningModel (M := (G.piece k).punctured × ℝ))).comp
            (continuousOn_iff_continuous_domRestrict.1 ha)))
    refine ⟨fun u => τ₀ (projIcc 0 1 zero_le_one u),
      (continuous_subtype_val.comp (hτc.comp continuous_projIcc)).continuousOn,
      fun u hu => ⟨(τ₀ _).2, ?_⟩⟩
    have := hτ₀ (projIcc 0 1 zero_le_one u)
    rwa [show (projIcc 0 1 zero_le_one u : ℝ) = u by rw [projIcc_of_mem _ hu]] at this
  refine ⟨fun k => Nat.eq_zero_of_not_pos fun hl => ?_, ?_⟩
  · set a := (β k).loop ⟨0, hl⟩
    obtain ⟨τ, hτc, hτ⟩ := hcurve k a
      (((β k).isTangleBand.loops.smooth ⟨0, hl⟩).continuous.continuousOn)
      fun u _ => .inl (mem_iUnion.2 ⟨_, mem_range_self u⟩)
    have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    have hper : a 1 = a 0 := by simpa using (β k).isTangleBand.loops.periodic ⟨0, hl⟩ 0
    refine not_injOn_Ioo_of_eq_ends hτc (hinj (hτ _ h01.1).1 (hτ _ h01.2).1 ?_)
      fun u hu u' hu' he => ?_
    · show (α.arc i₀ (τ 0)).proj.1 = (α.arc i₀ (τ 1)).proj.1
      rw [← (hτ _ h01.1).2, ← (hτ _ h01.2).2, hper]
    · obtain ⟨-, n, hn⟩ := (β k).isTangleBand.loops.injective ⟨0, hl⟩ ⟨0, hl⟩ u u'
        (eq_of_heq (Sigma.mk.inj (heq ((β k).isTangleBand.loop_interior ⟨0, hl⟩ u) _
          (hτ u (Ioo_subset_Icc_self hu)).2
            (he ▸ (hτ u' (Ioo_subset_Icc_self hu')).2))).2)
      have hn0 : n = 0 := by
        have h₁ : (n : ℝ) < 1 ∧ -1 < (n : ℝ) :=
            ⟨by linarith [hu.1, hu'.2], by linarith [hu.2, hu'.1]⟩
        have : n < 1 ∧ -1 < n := ⟨by exact_mod_cast h₁.1, by exact_mod_cast h₁.2⟩
        omega
      rw [hn, hn0]; simp
  choose τ hτc hτ using fun k (j : Fin (β k).numArcs) =>
    hcurve k ((β k).arc j) ((β k).isTangleBand.smooth j).continuousOn
      fun u hu => .inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ hu⟩)
  have huniq : ∀ k j k' j', ∀ u ∈ Ioo (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1,
      τ k j u = τ k' j' u' → (⟨k, j, u⟩ : Σ k, Fin (β k).numArcs × ℝ) = ⟨k', j', u'⟩ := by
    intro k j k' j' u hu u' hu' he
    have h' := heq ((β k).isTangleBand.arc_interior j u hu) _ (hτ k j u (Ioo_subset_Icc_self hu)).2
      (he ▸ (hτ k' j' u' hu').2)
    obtain ⟨rfl, hx⟩ := Sigma.mk.inj h'
    obtain ⟨rfl, rfl⟩ :=
      (β k).isTangleBand.injective j j' u (Ioo_subset_Icc_self hu) u' hu' (eq_of_heq hx)
    rfl
  refine ⟨τ, fun k j => ⟨hτc k j, fun u hu u' hu' he => ?_⟩, hτ,
    fun k j k' j' u hu u' hu' he => ?_⟩
  · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hu with rfl | rfl | hu₁
    case inr.inr => exact (by simpa using huniq k j k j u hu₁ u' hu' he :)
    all_goals
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hu' with rfl | rfl | hu₁
      iterate 2
        first
        | rfl
        | exact absurd (fun v hv v' hv' e' => by
            simpa using huniq k j k j v hv v' (Ioo_subset_Icc_self hv') e')
            (not_injOn_Ioo_of_eq_ends (hτc k j) (by first | exact he | exact he.symm))
      exact (by simpa using huniq k j k j u' hu₁ _ hu he.symm : _ = _).symm
  · have h' := huniq k j k' j' u hu u' (Ioo_subset_Icc_self hu') he
    exact congrArg
      (fun x : Σ k, Fin (β k).numArcs × ℝ => (⟨x.1, x.2.1⟩ : Σ k, Fin (β k).numArcs)) h'

end SurfaceGluing.IsPreimage

end Canon
