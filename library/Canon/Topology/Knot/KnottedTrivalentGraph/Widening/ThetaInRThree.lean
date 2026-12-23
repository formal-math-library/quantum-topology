import Canon.Topology.Knot.KnottedTrivalentGraph


open Set Real
open scoped Manifold ContDiff

noncomputable section

namespace KuperbergThetaInRThree

open Kuperberg

def arc (k : Fin 3) (t : ℝ) : ℂ :=
  ((2 * t - 1 : ℝ) : ℂ) + (((k - 1 : ℝ) * sin (π * t) : ℝ) : ℂ) * Complex.I

def edge3 (k : Fin 3) (t : ℝ) : ℂ × ℝ := (arc k t, 0)

theorem arc_re (k : Fin 3) (t : ℝ) : (arc k t).re = 2 * t - 1 := by
  rw [arc, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
    add_zero]

theorem arc_im (k : Fin 3) (t : ℝ) :
    (arc k t).im = ((k : ℝ) - 1) * sin (π * t) := by
  rw [arc, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]

theorem edge3_end (k : Fin 3) (b : Bool) :
    edge3 k (if b then 1 else 0) = if b then ((1 : ℂ), (0 : ℝ)) else ((-1 : ℂ), (0 : ℝ)) := by
  cases b <;> refine Prod.ext ?_ rfl <;> apply Complex.ext <;> norm_num [edge3, arc_re, arc_im]

theorem arc_hasDerivAt (k : Fin 3) (t : ℝ) :
    HasDerivAt (arc k)
      ((2 : ℝ) + (((k - 1 : ℝ) * (cos (π * t) * π) : ℝ) : ℂ) * Complex.I) t := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 2 * y - 1) 2 t := by
    simpa only [hasDerivAt_sub_const_iff, mul_one] using
      ((hasDerivAt_id' t).const_mul (2 : ℝ)).sub_const 1
  have h2 : HasDerivAt (fun y : ℝ ↦ ((k : ℝ) - 1) * sin (π * y))
      (((k : ℝ) - 1) * (cos (π * t) * π)) t := by
    have := (Real.hasDerivAt_sin (π * t)).comp t ((hasDerivAt_id' t).const_mul π)
    simpa only [Function.comp_apply, mul_one] using this.const_mul ((k : ℝ) - 1)
  exact h1.ofReal_comp.add (h2.ofReal_comp.mul_const Complex.I)

theorem arc_contDiff (k : Fin 3) : ContDiff ℝ ∞ (arc k) := by
  unfold arc
  have h1 : ContDiff ℝ ∞ (fun y : ℝ ↦ ((2 * y - 1 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (f := fun y : ℝ ↦ 2 * y - 1) (by fun_prop)
  have h2 : ContDiff ℝ ∞ (fun y : ℝ ↦ ((((k : ℝ) - 1) * sin (π * y) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (f := fun y : ℝ ↦ ((k : ℝ) - 1) * sin (π * y))
      (by fun_prop)
  exact h1.add (h2.mul contDiff_const)

def ends3 (b₀ : Bool) :
    Fin 3 ≃ {p : Fin 3 × Bool // edge3 p.1 (if p.2 then 1 else 0) =
      if b₀ then ((1 : ℂ), (0 : ℝ)) else ((-1 : ℂ), (0 : ℝ))} where
  toFun k := ⟨(k, b₀), edge3_end k b₀⟩
  invFun p := p.1.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨k, b⟩, hp⟩
    rw [edge3_end] at hp
    have : b = b₀ := by
      revert hp
      cases b <;> cases b₀ <;> simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq,
        and_true, imp_false, forall_const] <;> norm_num
    subst this
    rfl

theorem edge3_valence (b₀ : Bool) :
    Nat.card {p : Fin 3 × Bool // edge3 p.1 (if p.2 then 1 else 0) =
      if b₀ then ((1 : ℂ), (0 : ℝ)) else ((-1 : ℂ), (0 : ℝ))} = 3 := by
  rw [← Nat.card_congr (ends3 b₀), Nat.card_eq_fintype_card, Fintype.card_fin]

def a2Type (b : Bool) : Multiset SignType := Multiset.replicate 3 (if b then 1 else -1)

def theta : Web 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) (Neg.neg : SignType → SignType) a2Type ∅ where
  V := {((-1 : ℂ), (0 : ℝ)), ((1 : ℂ), (0 : ℝ))}
  finite_V := (finite_singleton _).insert _
  nE := 3
  nC := 0
  edge := edge3
  loop := Fin.elim0
  contMDiffOn_edge k :=
    (contMDiff_iff_contDiff.2 ((arc_contDiff k).prodMk contDiff_const)).contMDiffOn
  mfderivWithin_edge_ne_zero k t ht h := by
    have hd : HasDerivAt (edge3 k)
        (((2 : ℝ) + (((k - 1 : ℝ) * (cos (π * t) * π) : ℝ) : ℂ) * Complex.I), (0 : ℝ)) t :=
      (arc_hasDerivAt k t).prodMk (hasDerivAt_const t (0 : ℝ))
    rw [mfderivWithin_eq_fderivWithin,
      hd.hasDerivWithinAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)] at h
    have key : ∀ L : ℝ →L[ℝ] ℂ × ℝ, L = 0 → L 1 = 0 := fun L hL ↦ by rw [hL]; rfl
    have := congrArg (fun z : ℂ × ℝ ↦ z.1.re) (key _ h)
    simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul, Complex.add_re,
      Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, Prod.fst_zero,
      Complex.zero_re] at this
    norm_num at this
  contMDiff_loop j := j.elim0
  mfderiv_loop_ne_zero j := j.elim0
  periodic_loop j := j.elim0
  edge_end_mem k b := by
    rw [edge3_end]
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  cell_notMem := by
    rintro (k | j) s hs
    · have hs : s ∈ Ioo (0 : ℝ) 1 := hs
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty, union_empty]
      rintro (e | e) <;> have := congrArg (fun z : ℂ × ℝ ↦ z.1.re) e <;>
        simp only [Sum.elim_inl, edge3, arc_re] at this <;> norm_num at this <;>
        linarith [hs.1, hs.2]
    · exact j.elim0
  cell_inj := by
    rintro (k | j) (k' | j') s s' hs hs' h
    · have hs : s ∈ Ioo (0 : ℝ) 1 := hs
      have h : arc k s = arc k' s' := congrArg Prod.fst (show edge3 k s = edge3 k' s' from h)
      have hre := congrArg Complex.re h
      rw [arc_re, arc_re] at hre
      have hss : s = s' := by linarith
      subst hss
      have him := congrArg Complex.im h
      rw [arc_im, arc_im] at him
      have hsin : 0 < sin (π * s) :=
        Real.sin_pos_of_pos_of_lt_pi (by nlinarith [hs.1, pi_pos]) (by nlinarith [hs.2, pi_pos])
      have hk : (k : ℝ) = k' := by
        have := mul_right_cancel₀ hsin.ne' him
        linarith
      exact ⟨congrArg _ (Fin.ext (by exact_mod_cast hk)), rfl⟩
    · exact j'.elim0
    · exact j.elim0
    · exact j.elim0
  valence_ne_two v hv := by
    rcases hv with rfl | rfl
    · have := edge3_valence false
      simp only [Bool.false_eq_true, if_false] at this
      rw [this]
      decide
    · have := edge3_valence true
      simp only [if_true] at this
      rw [this]
      decide
  valence_ext _ _ hb := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hb
    exact hb.elim
  label c b := Sum.elim (fun _ ↦ if b then 1 else -1) (fun j ↦ j.elim0) c
  involutive := neg_neg
  label_not := by
    rintro (k | j) b
    · cases b <;> rfl
    · exact j.elim0
  extVertices_eq := by
    show ({((-1 : ℂ), (0 : ℝ)), ((1 : ℂ), (0 : ℝ))} : Set (ℂ × ℝ)) ∩
      𝓘(ℝ, ℂ × ℝ).boundary (ℂ × ℝ) = ∅
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty, inter_empty]
  gen v := decide (v.1 = ((1 : ℂ), (0 : ℝ)))
  gen_type := by
    rintro ⟨v, hv, -⟩
    rcases hv with rfl | rfl
    · refine ⟨(ends3 false).trans (Equiv.subtypeEquivRight fun p ↦ by
        simp only [Bool.false_eq_true, ↓reduceIte]), ?_⟩
      have : (((-1 : ℂ), (0 : ℝ)) = ((1 : ℂ), (0 : ℝ))) = False :=
        eq_false (by norm_num [Prod.ext_iff])
      simp only [a2Type, this, decide_false, Bool.false_eq_true, ↓reduceIte,
        Multiset.replicate_succ, Multiset.replicate_zero, Multiset.cons_zero, ↓dreduceIte,
        ends3, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.subtypeEquivRight_apply_coe,
        Sum.elim_inl, List.ofFn_succ, List.ofFn_zero]
      rfl
    · refine ⟨(ends3 true).trans (Equiv.subtypeEquivRight fun p ↦ by
        simp only [↓reduceIte]), ?_⟩
      simp only [a2Type, decide_true, ↓reduceIte, Multiset.replicate_succ,
        Multiset.replicate_zero, Multiset.cons_zero, ↓dreduceIte, ends3, Equiv.trans_apply,
        Equiv.coe_fn_mk, Equiv.subtypeEquivRight_apply_coe, Sum.elim_inl, List.ofFn_succ,
        List.ofFn_zero]
      rfl

theorem theta_nondegenerate :
    theta.V \ 𝓘(ℝ, ℂ × ℝ).boundary (ℂ × ℝ) = {((-1 : ℂ), (0 : ℝ)), ((1 : ℂ), (0 : ℝ))} ∧
      theta.nE = 3 ∧
      theta.toManifoldGraph.valence ((-1 : ℂ), (0 : ℝ)) = 3 ∧
      theta.toManifoldGraph.valence ((1 : ℂ), (0 : ℝ)) = 3 := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · show ({((-1 : ℂ), (0 : ℝ)), ((1 : ℂ), (0 : ℝ))} : Set (ℂ × ℝ)) \
      𝓘(ℝ, ℂ × ℝ).boundary (ℂ × ℝ) = _
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty, sdiff_empty]
  · have := edge3_valence false
    simp only [Bool.false_eq_true, if_false] at this
    exact this
  · have := edge3_valence true
    simp only [if_true] at this
    exact this

theorem finrank_model : Module.finrank ℝ (ℂ × ℝ) = 3 := by
  rw [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self]

theorem widening :
    theta.V \ 𝓘(ℝ, ℂ × ℝ).boundary (ℂ × ℝ) = {((-1 : ℂ), (0 : ℝ)), ((1 : ℂ), (0 : ℝ))} ∧
      theta.nE = 3 ∧ Module.finrank ℝ (ℂ × ℝ) ≠ 2 := by
  refine ⟨theta_nondegenerate.1, rfl, ?_⟩
  rw [finrank_model]
  decide

end KuperbergThetaInRThree
