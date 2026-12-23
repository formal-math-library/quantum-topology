import Canon.Other.Proofs.Lemmas.Skein.Reduced.Spanning
import Canon.Other.Proofs.Lemmas.Skein.StatedSmall.Monogon
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Order.IntermediateValue

/-!
# Spanning of Müller's basis of a disc with one or two marked points

The classes of simple diagrams on the monogon are one. On a disc with a further marked point the
two ends of a corner arc are separated on the circle by marked points, so no corner arc is trivial.

## Main results

* `Canon.Skein.IsCornerChart.not_isTrivialArc_cornerArc_of_disc`
* `Canon.Skein.ReducedStatedSkeinAlgebra.span_signedMullerBasis_disc`
-/

noncomputable section

open Set Function Metric
open scoped Manifold

namespace Canon.Skein

variable {S : MarkedSurface}

/-- On a disc with at least two marked points, all on the boundary, no corner arc is trivial. -/
theorem IsCornerChart.not_isTrivialArc_cornerArc_of_disc
    (e : S.carrier ≃ₜ closedBall (0 : ℂ) 1) (hM : S.BoundaryMarked) (hc : 2 ≤ S.marked.card)
    {p : S.carrier} {ψ : EuclideanHalfSpace 2 → S.carrier} (hψ : IsCornerChart S p ψ) (ε ε' : ℤˣ)
    (i : Fin (hψ.cornerArc ε ε').numArcs) :
    ¬(hψ.cornerArc ε ε').toTangle.IsTrivialArc i := by
  rintro ⟨H, hH, -, h1, he, -⟩
  obtain ⟨q, hq, hqp⟩ := Finset.exists_mem_ne hc p
  set w : ℂ := (e q : ℂ)
  have hw : ‖w‖ = 1 := (MarkedSurface.norm_eq_one_iff_mem_boundary e q).2 (hM hq)
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  -- the circle without the other marked point is an interval
  set f : S.carrier → ℝ := fun x => (-((e x : ℂ) / w)).arg
  have hunit : ∀ {x}, x ∈ S.boundary → ‖-((e x : ℂ) / w)‖ = 1 := fun {x} hx => by
    rw [norm_neg, norm_div, hw, (MarkedSurface.norm_eq_one_iff_mem_boundary e x).2 hx, div_one]
  have hcont : ∀ {x}, x ∈ S.boundary → x ≠ q → ContinuousAt f x := fun {x} hx hxq => by
    refine (Complex.continuousAt_arg (Complex.mem_slitPlane_iff_arg.2 ⟨fun h => hxq ?_, ?_⟩)).comp
      (by fun_prop : Continuous fun x => -((e x : ℂ) / w)).continuousAt
    · have h1 : -((e x : ℂ) / w) = -1 := by
        refine Complex.ext_norm_arg (by rw [hunit hx]; simp) ?_
        rw [h, Complex.arg_neg_one]
      exact e.injective (Subtype.ext ((div_eq_one_iff_eq hw0).1 (neg_inj.1 h1)))
    · exact norm_ne_zero_iff.1 (by rw [hunit hx]; norm_num)
  have hinj : ∀ {x y}, x ∈ S.boundary → y ∈ S.boundary → f x = f y → x = y :=
    fun {x y} hx hy h => e.injective <| Subtype.ext <| (div_left_inj' hw0).1 <| neg_inj.1 <|
      Complex.ext_norm_arg ((hunit hx).trans (hunit hy).symm) h
  set P : ℝ → S.carrier := fun v => ψ (edgePoint v)
  have hPb : ∀ v, P v ∈ S.boundary := hψ.chart.isBoundaryPoint_edgePoint
  have hPq : ∀ v, P v ≠ q := fun v h =>
    hqp (h.symm.trans (hψ.isolated _ (show P v ∈ S.marked by rw [h]; exact hq)))
  have hPc : Continuous P := hψ.chart.1.continuous.comp continuous_edgePoint
  have hg : StrictMonoOn (f ∘ P) (Icc (-(1 / 2)) (1 / 2)) ∨
      StrictAntiOn (f ∘ P) (Icc (-(1 / 2)) (1 / 2)) :=
    ContinuousOn.strictMonoOn_of_injOn_Icc' (by norm_num)
      (fun v _ => ((hcont (hPb v) (hPq v)).comp hPc.continuousAt).continuousWithinAt)
      fun v _ v' _ h => by
        have := congrArg Subtype.val (hψ.chart.1.injective (hinj (hPb v) (hPb v') h))
        rw [edgePoint_val, edgePoint_val] at this
        simpa using congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) this
  set k : ℝ → S.carrier := fun t => (H (1, t)).1
  have hkb : ∀ t ∈ Icc (0 : ℝ) 1, k t ∈ S.boundary := fun t ht =>
    ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.1 (h1 t ht)
  have hkm : ∀ t, k t ∉ S.marked := fun t => (H (1, t)).2
  have hend : ∀ b, k (endTime b) = P (cond b (1 / 2) (-(1 / 2))) := fun b => by
    have h := congrArg Prod.fst (hψ.val_endPoint_cornerArc ε ε' (i, b))
    have hpt : ∀ v : ℝ, halfPlanePoint !₂[0, v, 0] = edgePoint v := fun v => Subtype.ext <| by
      rw [edgePoint_val, val_halfPlanePoint (by simp)]
      simp
    rw [hpt] at h
    refine Eq.trans ?_ h
    cases b
    exacts [congrArg Subtype.val (he 1 (right_mem_Icc.2 zero_le_one)).1,
      congrArg Subtype.val (he 1 (right_mem_Icc.2 zero_le_one)).2]
  have hfk : ContinuousOn (f ∘ k) (Icc 0 1) := fun t ht =>
    (hcont (hkb t ht) fun h => hkm t (h ▸ hq)).comp_continuousWithinAt
      ((continuous_subtype_val.comp_continuousOn (hH.comp (by fun_prop)
        fun s hs => ⟨right_mem_Icc.2 zero_le_one, hs⟩)) t ht)
  have hmid : f (P 0) ∈ uIcc ((f ∘ k) 0) ((f ∘ k) 1) := by
    have e0 : k 0 = P (-(1 / 2)) := hend false
    have e1 : k 1 = P (1 / 2) := hend true
    rw [comp_apply, comp_apply, e0, e1, mem_uIcc]
    rcases hg with hg | hg
    · exact .inl ⟨hg.monotoneOn (by norm_num) (by norm_num) (by norm_num),
        hg.monotoneOn (by norm_num) (by norm_num) (by norm_num)⟩
    · exact .inr ⟨hg.antitoneOn (by norm_num) (by norm_num) (by norm_num),
        hg.antitoneOn (by norm_num) (by norm_num) (by norm_num)⟩
  obtain ⟨t, ht, het⟩ := intermediate_value_uIcc (uIcc_of_le (zero_le_one' ℝ) ▸ hfk) hmid
  rw [uIcc_of_le (zero_le_one' ℝ)] at ht
  refine hkm t ?_
  rw [hinj (hkb t ht) (hPb 0) het, show P 0 = p from (congrArg ψ edgePoint_zero).trans hψ.origin]
  exact hψ.mem

namespace ReducedStatedSkeinAlgebra

variable {R : Type*} [CommRing R] (u : Rˣ)

/-- Müller's basis of a disc with one or two marked points, all on the boundary, spans the reduced
stated skein algebra. -/
theorem span_signedMullerBasis_disc (e : S.carrier ≃ₜ closedBall (0 : ℂ) 1)
    (hM : S.BoundaryMarked) (hne : S.marked.Nonempty)
    (hb : ∀ x ∈ S.boundary, ∃ p ∈ S.marked, p ∈ connectedComponentIn S.boundary x) :
    Submodule.span R (signedMullerBasis S u) = ⊤ := by
  by_cases hc : 2 ≤ S.marked.card
  · exact span_signedMullerBasis_eq_top (fun hψ =>
      ⟨⟨_, hψ.isCornerArc (-1) 1⟩, hψ.not_isTrivialArc_cornerArc_of_disc e hM hc (-1) 1⟩) hb
  obtain ⟨q, hq⟩ := Finset.card_eq_one.1
    (show S.marked.card = 1 by have := Finset.card_pos.2 hne; omega)
  have hempty : (StatedTangle.empty S.punctured).IsMullerDiagram :=
    ⟨⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩,
      fun i => i.elim0, fun i => i.elim0⟩, fun p => p.1.elim0, fun i => i.elim0,
      fun _ => ⟨1, fun i => i.elim0⟩⟩
  have h1 : (1 : ReducedStatedSkeinAlgebra S u) ∈ Submodule.span R (signedMullerBasis S u) :=
    Submodule.subset_span ⟨_, hempty, by rw [mk, StatedSkeinAlgebra.mk_empty, map_one]⟩
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨y, rfl⟩ := quotientMap_surjective (S := S) (u := u) x
  refine (Submodule.span_le (p := (Submodule.span R (signedMullerBasis S u)).comap
    (quotientMap S u).toLinearMap)).2 ?_
      ((StatedSkeinAlgebra.span_simple_eq_top u hb).ge (Submodule.mem_top (x := y)))
  rintro _ ⟨β, hβ, -, rfl⟩
  show quotientMap S u (StatedSkeinAlgebra.mk S.puncturedOrientation u β) ∈
    Submodule.span R (signedMullerBasis S u)
  rwa [StatedSkeinAlgebra.mk_eq_one_of_monogon e u hM hq hβ, map_one]

end ReducedStatedSkeinAlgebra

end Canon.Skein

end
