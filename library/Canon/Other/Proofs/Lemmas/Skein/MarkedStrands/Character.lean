import Canon.Other.Proofs.Lemmas.Skein.MarkedStrands.Resolution
import Canon.Other.Proofs.Skein.Marked.MullerAlgebra
import Mathlib.Algebra.Field.ZMod

/-!
# Characters of the Muller algebra that see arcs

Modulo two and at `v = 1` any choice of two values at each marked point gives a character of the
Muller algebra: a loop goes to zero and an arc from `a` to `b` to `x a * y b + y a * x b`. It is
the state sum of the orientations of the link.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

variable {S : MarkedSurface} {K : Type*} [CommRing K] (z : Bool → S.carrier → K)

lemma Link.IsHomotopic.stateSum_eq {L L' : Link S} (h : L.IsHomotopic L') :
    CurveDiagram.stateSum z L.toCurveDiagram = CurveDiagram.stateSum z L'.toCurveDiagram := by
  induction h with
  | rel L L' hstep =>
    obtain ⟨Φ, e, hA, hc, -, -, h0, -, h1, -⟩ := hstep
    refine Eq.trans ?_ (CurveDiagram.stateSum_eq_of_image_eq z h1)
    rw [CurveDiagram.stateSum_eq_prod, CurveDiagram.stateSum_eq_prod]
    refine Fintype.prod_equiv (e 1) _ _ fun i => ?_
    rw [hA 1 i]
    by_cases hi : L.isArc i = true
    · rw [if_pos hi, if_pos hi]
      have e0 := Link.family_apply_endParam hA hc h0 hi false 1
      have e1 := Link.family_apply_endParam hA hc h0 hi true 1
      simp only [endParam, Bool.cond_false, Bool.cond_true] at e0 e1
      rw [e0, e1]
    · rw [if_neg hi, if_neg hi]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A diagram from which a loop can be removed has a loop. -/
lemma CurveDiagram.IsLoopRemoval.exists_loop {k : ℕ} {D D' : CurveDiagram S}
    (h : CurveDiagram.IsLoopRemoval k D D') : ∃ i, D.isArc i = false := by
  obtain ⟨f, hf, hC, hm, -, -, hD'⟩ := h
  set C := f '' {z | ‖(z : ℂ)‖ = 1}
  have hC1 : f ⟨1, by simp⟩ ∈ C := mem_image_of_mem f (by simp)
  obtain ⟨i, t, ht, hit⟩ := CurveDiagram.mem_image.1 (hC hC1)
  refine ⟨i, Bool.eq_false_iff.2 fun hi => ?_⟩
  have hCc : IsClosed C := by
    have : IsClosed {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    exact ((this.isCompact).image hf.continuous).isClosed
  have hconn : IsPreconnected (D.component i) := by
    have h := D.isTransverse.continuousOn i
    rw [CurveDiagram.component]
    simp only [hi, paramDomain, Bool.cond_true] at h ⊢
    exact isPreconnected_Icc.image _ h
  have hend : D.curve i (endParam false) ∈ D.component i :=
    ⟨_, by rw [hi]; exact endParam_mem_paramDomain false, rfl⟩
  have hmk := D.isTransverse.end_mem_marked hi false
  have hout : D.curve i (endParam false) ∈ D'.image :=
    hD'.ge ⟨mem_iUnion.2 ⟨i, hend⟩, fun hc => (hm _ hc).2 hmk⟩
  obtain ⟨x, -, hxC, hxD⟩ := isPreconnected_closed_iff.1 hconn C D'.image hCc
    CurveDiagram.isClosed_image
    (fun x hx => (em (x ∈ C)).imp id fun hn => hD'.ge ⟨mem_iUnion.2 ⟨i, hx⟩, hn⟩)
    ⟨_, ⟨t, ht, rfl⟩, hit ▸ hC1⟩ ⟨_, hend, hout⟩
  exact (hD'.le hxD).2 hxC

/-- The value of the state sum on one arc. -/
lemma Link.stateSum_arc {L : Link S} (h1 : L.numCurves = 1) (j : Fin L.numCurves)
    (hj : L.isArc j = true) : CurveDiagram.stateSum z L.toCurveDiagram =
      z true (L.curve j 0) * z false (L.curve j 1) +
        z false (L.curve j 0) * z true (L.curve j 1) := by
  rw [CurveDiagram.stateSum_eq_prod, Fintype.prod_eq_single j fun i hi =>
    absurd (Fin.ext (by omega)) hi, if_pos hj]

variable [CharP K 2]

lemma CurveDiagram.stateSum_eq_zero_of_loop {D : CurveDiagram S} {i : Fin D.numCurves}
    (h : D.isArc i = false) : CurveDiagram.stateSum z D = 0 := by
  rw [CurveDiagram.stateSum_eq_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h, CharTwo.two_eq_zero])

lemma CurveDiagram.HasMonogon.stateSum_eq_zero {D : CurveDiagram S} (h : D.HasMonogon) :
    CurveDiagram.stateSum z D = 0 := by
  obtain ⟨i, hi, he, -⟩ := h
  rw [CurveDiagram.stateSum_eq_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [if_pos hi, he, mul_comm (z false _), CharTwo.add_self_eq_zero]

variable [Algebra (ZMod 2) K]

lemma stateSum_mullerRelation {a b : FreeAlgebra (ZMod 2) (Link S)}
    (h : mullerRelation S (ZMod 2) 1 a b) :
    FreeAlgebra.lift (ZMod 2) (fun L : Link S => CurveDiagram.stateSum z L.toCurveDiagram) a =
      FreeAlgebra.lift (ZMod 2) (fun L : Link S => CurveDiagram.stateSum z L.toCurveDiagram) b := by
  rcases h with ⟨L, L', h, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨X, Y, L, h, rfl, rfl⟩ |
    ⟨L, L', h, rfl, rfl⟩ | ⟨L, LA, LB, ⟨φ, h, -⟩, rfl, rfl⟩ | ⟨L, L', h, rfl, rfl⟩ |
    ⟨L, h, rfl, rfl⟩ <;>
    simp only [map_mul, map_smul, map_add, map_one, map_zero, one_zpow, Units.val_one, one_smul,
      FreeAlgebra.lift_ι_apply]
  · exact h.stateSum_eq z
  · rw [CurveDiagram.stateSum_eq_prod]
    exact Finset.prod_eq_one fun i _ => i.elim0
  · exact (h.1.stateSum z).symm
  · exact CurveDiagram.stateSum_eq_of_image_eq z h.1
  · exact h.stateSum z
  · obtain ⟨i, hi⟩ := h.1.exists_loop
    rw [CurveDiagram.stateSum_eq_zero_of_loop z hi, show (-1 - 1 : ZMod 2) = 0 by decide, zero_smul]
  · exact h.stateSum_eq_zero z

/-- The character of the Muller algebra modulo two given by two values at each marked point. -/
def MullerAlgebra.stateSumHom : MullerAlgebra S (ZMod 2) 1 →ₐ[ZMod 2] K :=
  RingQuot.liftAlgHom (ZMod 2)
    ⟨FreeAlgebra.lift (ZMod 2) fun L : Link S => CurveDiagram.stateSum z L.toCurveDiagram,
      fun _ _ h => stateSum_mullerRelation z h⟩

@[simp] lemma MullerAlgebra.stateSumHom_mk (L : Link S) :
    MullerAlgebra.stateSumHom z (MullerAlgebra.mk (ZMod 2) 1 L) =
      CurveDiagram.stateSum z L.toCurveDiagram := by
  simp [MullerAlgebra.stateSumHom, MullerAlgebra.mk]

end Canon.MarkedSurface
