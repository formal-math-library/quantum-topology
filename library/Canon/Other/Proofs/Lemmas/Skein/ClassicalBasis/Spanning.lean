import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Union
import Canon.Other.Proofs.Skein.Marked.ClassicalAlgebra
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Bangles span the classical skein algebra

A diagram without crossings is the product of its curves; a curve bounding a disc with at most
one marked point inside is a number, and the others, grouped by isotopy class, form an integer
lamination. So the span of the bangles contains every diagram without crossings. When crossings
can be resolved and crossingless diagrams moved into general position, it is the whole algebra.
-/

noncomputable section

open Set Metric Polynomial
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

namespace ClassicalSkeinAlgebra

/-- The class of the empty diagram is one. -/
lemma mk_empty_eq_one : mk (CurveDiagram.empty S) = 1 :=
  Ideal.Quotient.eq.2 (Ideal.subset_span (.inr (.inl rfl)))

/-- The class of a union is the product of the classes. -/
lemma mk_mul_mk_of_isUnion {A B D : CurveDiagram S} (h : CurveDiagram.IsUnion A B D) :
    mk A * mk B = mk D :=
  (map_mul (Ideal.Quotient.mk _) _ _).symm.trans
    (Ideal.Quotient.eq.2 (Ideal.subset_span (.inr (.inr (.inl ⟨A, B, D, h, rfl⟩)))))

/-- A diagram with a crossing is the sum of its resolutions. -/
lemma mk_eq_of_isResolution {φ : EuclideanSpace ℝ (Fin 2) → S.carrier} {D DA DB : CurveDiagram S}
    (h : CurveDiagram.IsResolution φ D DA DB) : mk D = mk DA + mk DB := by
  refine (Ideal.Quotient.eq.2 (Ideal.subset_span (.inr (.inr (.inr (.inl
    ⟨φ, D, DA, DB, h, ?_⟩)))))).trans (map_add (Ideal.Quotient.mk _) _ _)
  ring

/-- An unknot is `-2`. -/
lemma mk_eq_of_isLoopRemoval_zero {D D' : CurveDiagram S}
    (h : CurveDiagram.IsLoopRemoval 0 D D') : mk D = -2 * mk D' := by
  refine (Ideal.Quotient.eq.2 (Ideal.subset_span (.inr (.inr (.inr (.inr (.inl
    ⟨D, D', h, ?_⟩))))))).trans
      (by simp only [mk, map_mul, map_neg, map_ofNat] :
        Ideal.Quotient.mk _ (-2 * MvPolynomial.X D') = -2 * mk D')
  ring

/-- A loop around a puncture is `2`. -/
lemma mk_eq_of_isLoopRemoval_one {D D' : CurveDiagram S}
    (h : CurveDiagram.IsLoopRemoval 1 D D') : mk D = 2 * mk D' := by
  refine (Ideal.Quotient.eq.2 (Ideal.subset_span (.inr (.inr (.inr (.inr (.inr (.inl
    ⟨D, D', h, ?_⟩)))))))).trans
      (by simp only [mk, map_mul, map_ofNat] :
        Ideal.Quotient.mk _ (2 * MvPolynomial.X D') = 2 * mk D')
  rfl

/-- A monogon is zero. -/
lemma mk_eq_zero_of_hasMonogon {D : CurveDiagram S} (h : D.HasMonogon) : mk D = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2
    (Ideal.subset_span (.inr (.inr (.inr (.inr (.inr (.inr ⟨D, h, rfl⟩)))))))

end ClassicalSkeinAlgebra

namespace CurveDiagram

variable {G : CurveDiagram S}

@[simp]
lemma image_single (i : Fin G.numCurves) : (G.single i).image = G.component i :=
  iUnion_const (ι := Fin 1) (G.component i)

lemma IsCrossingless.select (hG : G.IsCrossingless) {n : ℕ} {e : Fin n → Fin G.numCurves}
    (he : Function.Injective e) : (G.select e he).IsCrossingless :=
  fun _ _ s hs t ht h => (hG _ _ s hs t ht h).imp_left fun h => he h

/-- A diagram is the union of its first curve and of the others. -/
lemma isUnion_single_select {n : ℕ} {e : Fin (n + 1) → Fin G.numCurves}
    (he : Function.Injective e) :
    IsUnion (G.single (e 0)) (G.select (e ∘ Fin.succ) (he.comp (Fin.succ_injective n)))
      (G.select e he) := by
  refine ⟨?_, fun x => disjoint_left.2 fun u ⟨_, s, hs, hx, hu⟩ ⟨b, t, ht, hy, hw⟩ => ?_⟩
  · ext x
    simp only [mem_union, image_single]
    constructor
    · intro h
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      cases j using Fin.cases with
      | zero => exact .inl hj
      | succ j => exact .inr (mem_iUnion.2 ⟨j, hj⟩)
    · rintro (h | h)
      · exact mem_iUnion.2 ⟨(0 : Fin (n + 1)), h⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.1 h
        exact mem_iUnion.2 ⟨j.succ, hj⟩
  · exact Fin.succ_ne_zero b (he (IsStrandDirection.unique (D := G) (i := e 0) (j := e b.succ)
      hu hw hs ht (hx.trans hy.symm)).1).symm

/-- The class of some curves of a diagram is the product of their classes. -/
lemma mk_select_eq_prod (G : CurveDiagram S) :
    ∀ {n : ℕ} (e : Fin n → Fin G.numCurves) (he : Function.Injective e),
      ClassicalSkeinAlgebra.mk (G.select e he) = ∏ i, ClassicalSkeinAlgebra.mk (G.single (e i))
  | 0, e, he => by
    rw [Fin.prod_univ_zero, ← ClassicalSkeinAlgebra.mk_empty_eq_one]
    refine ClassicalSkeinAlgebra.mk_eq_of_isIsotopic (IsIsotopic.of_image_eq ?_)
    exact (iUnion_eq_empty.2 fun i => Fin.elim0 i).trans
      (iUnion_eq_empty.2 fun i => Fin.elim0 i).symm
  | n + 1, e, he => by
    rw [Fin.prod_univ_succ,
      ← ClassicalSkeinAlgebra.mk_mul_mk_of_isUnion (isUnion_single_select he),
      mk_select_eq_prod G (e ∘ Fin.succ)]
    rfl

/-- The class of a diagram is the product of the classes of its curves. -/
lemma mk_eq_prod_single (G : CurveDiagram S) :
    ClassicalSkeinAlgebra.mk G = ∏ i, ClassicalSkeinAlgebra.mk (G.single i) :=
  mk_select_eq_prod G id Function.injective_id

/-- The circle without one point is preconnected. -/
lemma isPreconnected_sphere_diff_singleton {z₀ : closedBall (0 : ℂ) 1} (h₀ : ‖(z₀ : ℂ)‖ = 1) :
    IsPreconnected ({z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} \ {z₀}) := by
  let g : ℝ → closedBall (0 : ℂ) 1 := fun θ =>
    ⟨z₀ * Complex.exp (θ * Complex.I), by simp [h₀, Complex.norm_exp_ofReal_mul_I]⟩
  have hg : Continuous g := Continuous.subtype_mk (by fun_prop) _
  suffices h : {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} \ {z₀} = g '' Ioo 0 (2 * Real.pi) from
    h ▸ isPreconnected_Ioo.image _ hg.continuousOn
  have h0' : (z₀ : ℂ) ≠ 0 := fun h => by simp [h] at h₀
  ext z
  refine ⟨fun ⟨hz, hne⟩ => ?_, ?_⟩
  · set w : ℂ := (z : ℂ) / z₀
    have hw : ‖w‖ = 1 := by simp [w, h₀, show ‖(z : ℂ)‖ = 1 from hz]
    have hexp : Complex.exp ((Complex.arg (-w) + Real.pi : ℝ) * Complex.I) = w := by
      have h := Complex.norm_mul_exp_arg_mul_I (-w)
      rw [norm_neg, hw, Complex.ofReal_one, one_mul] at h
      push_cast
      rw [add_mul, Complex.exp_add, h, Complex.exp_pi_mul_I]
      ring
    refine ⟨Complex.arg (-w) + Real.pi, ⟨by linarith [Complex.neg_pi_lt_arg (-w)], ?_⟩,
      Subtype.ext (show (z₀ : ℂ) * _ = z by rw [hexp]; exact mul_div_cancel₀ _ h0')⟩
    refine lt_of_le_of_ne (by linarith [Complex.arg_le_pi (-w)]) fun h => hne ?_
    rw [h, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I] at hexp
    exact Subtype.ext (by rwa [eq_comm, div_eq_one_iff_eq h0'] at hexp)
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨by simp [g, h₀, Complex.norm_exp_ofReal_mul_I], fun h => ?_⟩
    have h1 : Complex.exp (θ * Complex.I) = 1 :=
      mul_left_cancel₀ h0' ((congrArg Subtype.val h).trans (mul_one _).symm)
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h1
    have hm' : θ = m * (2 * Real.pi) := by simpa using congrArg Complex.im hm
    have h2 : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; nlinarith [hθ.2, Real.pi_pos]
    have h3 : ((0 : ℤ) : ℝ) < m := by push_cast; nlinarith [hθ.1, Real.pi_pos]
    rw [Int.cast_lt] at h2 h3
    omega

/-- An arc without crossings whose ends differ is not a circle. -/
lemma IsCrossingless.ends_eq_of_component_eq_circle (hG : G.IsCrossingless) {i : Fin G.numCurves}
    (hi : G.isArc i = true) {f : closedBall (0 : ℂ) 1 → S.carrier} (hf : Topology.IsEmbedding f)
    (hcomp : f '' {z | ‖(z : ℂ)‖ = 1} = G.component i) :
    G.curve i 0 = G.curve i 1 := by
  by_contra hne
  have hd : paramDomain (G.isArc i) = Icc 0 1 := by rw [hi]; rfl
  have hinj : InjOn (G.curve i) (Icc 0 1) := fun s hs t ht e => by
    rw [← hd] at hs ht
    rcases mem_innerDomain_or_eq_endParam hs with hs' | ⟨-, a, rfl⟩ <;>
      rcases mem_innerDomain_or_eq_endParam ht with ht' | ⟨-, b, rfl⟩
    · obtain ⟨-, k, hk⟩ := hG i i s hs' t ht' e
      rw [hi] at hs' ht'
      have h1 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hs'.1, ht'.2]
      have h2 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [hs'.2, ht'.1]
      rw [Int.cast_lt] at h1 h2
      obtain rfl : k = 0 := by omega
      simpa using hk.symm
    · exact absurd (e ▸ G.isTransverse.end_mem_marked hi b) (G.isTransverse.notMem_marked hs')
    · exact absurd (e ▸ G.isTransverse.end_mem_marked hi a) (G.isTransverse.notMem_marked ht')
    · cases a <;> cases b
      · rfl
      · exact absurd e hne
      · exact absurd e.symm hne
      · rfl
  have hc : ContinuousOn (G.curve i) (Icc 0 1) := hd ▸ G.isTransverse.continuousOn i
  have hsub : ∀ a b, 0 ≤ a → b ≤ (1 : ℝ) → IsClosed (G.curve i '' Icc a b) := fun a b ha hb =>
    (isCompact_Icc.image_of_continuousOn (hc.mono (Icc_subset_Icc ha hb))).isClosed
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, G.curve i t ∈ G.component i := fun t ht =>
    mem_image_of_mem _ (hd ▸ ht)
  obtain ⟨z₀, hz₀, e₀⟩ := hcomp.ge (hmem (1 / 2) (by norm_num))
  have hP := (isPreconnected_sphere_diff_singleton hz₀).image _ hf.continuous.continuousOn
  rw [image_sdiff hf.injective, hcomp, image_singleton, e₀] at hP
  have hnot : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ 1 / 2 → G.curve i t ∈ G.component i \ {G.curve i (1 / 2)} :=
    fun t ht h => ⟨hmem t ht, fun e => h (hinj ht (by norm_num) e)⟩
  obtain ⟨_, hy, ⟨s, hs, rfl⟩, t, ht, e⟩ := isPreconnected_closed_iff.1 hP
    (G.curve i '' Icc 0 (1 / 2)) (G.curve i '' Icc (1 / 2) 1)
    (hsub 0 (1 / 2) le_rfl (by norm_num)) (hsub (1 / 2) 1 (by norm_num) le_rfl)
    (by
      rintro _ ⟨⟨u, hu, rfl⟩, -⟩
      rw [hd] at hu
      rcases le_total u (1 / 2) with h | h
      · exact .inl ⟨u, ⟨hu.1, h⟩, rfl⟩
      · exact .inr ⟨u, ⟨h, hu.2⟩, rfl⟩)
    ⟨_, hnot 0 (by norm_num) (by norm_num), mem_image_of_mem _ (by norm_num)⟩
    ⟨_, hnot 1 (by norm_num) (by norm_num), mem_image_of_mem _ (by norm_num)⟩
  have := hinj ⟨le_trans (by norm_num) ht.1, ht.2⟩ ⟨hs.1, hs.2.trans (by norm_num)⟩ e
  exact hy.2 (congrArg (G.curve i) (le_antisymm hs.2 (this ▸ ht.1)))

/-- A curve bounding a disc with few marked points inside is a number. -/
lemma IsCrossingless.exists_int_mk_single (hG : G.IsCrossingless) {i : Fin G.numCurves}
    (h : ∃ f : closedBall (0 : ℂ) 1 → S.carrier, Topology.IsEmbedding f ∧
      f '' {z | ‖(z : ℂ)‖ = 1} = G.component i ∧
      (f '' {z | ‖(z : ℂ)‖ < 1} ∩ S.marked).ncard ≤ bif G.isArc i then 0 else 1) :
    ∃ c : ℤ, ClassicalSkeinAlgebra.mk (G.single i) = c := by
  obtain ⟨f, hf, hcomp, hk⟩ := h
  have hopen : Disjoint (f '' {z | ‖(z : ℂ)‖ < 1}) (G.component i) := by
    rw [← hcomp, disjoint_image_iff hf.injective, disjoint_left]
    exact fun z h1 h2 => (ne_of_lt (show ‖(z : ℂ)‖ < 1 from h1)) h2
  cases hi : G.isArc i with
  | true =>
    refine ⟨0, ?_⟩
    rw [Int.cast_zero]
    refine ClassicalSkeinAlgebra.mk_eq_zero_of_hasMonogon
      ⟨(0 : Fin 1), hi, hG.ends_eq_of_component_eq_circle hi hf hcomp,
        fun j hj => absurd (Subsingleton.elim (α := Fin 1) j 0) hj, f, hf, hcomp, ?_⟩
    rw [hi, cond_true, Nat.le_zero, ncard_eq_zero (Set.toFinite _)] at hk
    rw [image_single, disjoint_union_right]
    exact ⟨hopen, disjoint_iff_inter_eq_empty.2 hk⟩
  | false =>
    have hbd : ∀ x ∈ f '' {z | ‖(z : ℂ)‖ = 1},
        (𝓡∂ 2).IsInteriorPoint x ∧ x ∉ S.marked := by
      rintro x hx
      obtain ⟨t, -, rfl⟩ := hcomp.le hx
      exact G.isTransverse.2.2.2.2.1 i t (by rw [hi]; trivial)
    have hrem : ∀ k, (f '' {z | ‖(z : ℂ)‖ < 1} ∩ S.marked).ncard = k →
        IsLoopRemoval k (G.single i) (CurveDiagram.empty S) := fun k hk =>
      ⟨f, hf, by rw [image_single, hcomp], hbd, by rwa [image_single], hk,
        by rw [image_single, hcomp, sdiff_self]; exact iUnion_eq_empty.2 fun i => Fin.elim0 i⟩
    rw [hi, cond_false] at hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with hk | hk
    · refine ⟨-2, ?_⟩
      rw [ClassicalSkeinAlgebra.mk_eq_of_isLoopRemoval_zero (hrem 0 hk),
        ClassicalSkeinAlgebra.mk_empty_eq_one]
      simp
    · refine ⟨2, ?_⟩
      rw [ClassicalSkeinAlgebra.mk_eq_of_isLoopRemoval_one (hrem 1 hk),
        ClassicalSkeinAlgebra.mk_empty_eq_one]
      simp

/-- The curves of an irreducible diagram, grouped by isotopy class, form an integer lamination
with the product of their classes as bangle. -/
lemma IsIrreducible.exists_bangle_eq (hG : G.IsIrreducible) :
    ∃ μ : IntegerLamination S, μ.bangle = ∏ i, ClassicalSkeinAlgebra.mk (G.single i) := by
  classical
  let cls : Fin G.numCurves → DiagramClass S := fun i => Quot.mk _ (G.single i)
  set C := Finset.univ.image cls
  have hC : ∀ c : C, ∃ i, cls i = c.1 := fun c => by
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 c.2
    exact ⟨i, hi⟩
  choose rep hrep using hC
  let e : Fin C.card → Fin G.numCurves := fun j => rep (C.equivFin.symm j)
  have hcls : ∀ j, cls (e j) = (C.equivFin.symm j).1 := fun j => hrep _
  have he : Function.Injective e := fun a b h =>
    C.equivFin.symm.injective (Subtype.ext ((hcls a).symm.trans ((congrArg cls h).trans (hcls b))))
  let μ : IntegerLamination S :=
    { toCurveDiagram := G.select e he
      isIrreducible := ⟨hG.1.select he, fun j => hG.2 (e j)⟩
      weight := fun j => (Finset.univ.filter fun i => cls i = cls (e j)).card
      weight_pos := fun j => Finset.card_pos.2 ⟨e j, by simp⟩
      not_isotopic := fun a b hab h => hab (C.equivFin.symm.injective
        (Subtype.ext ((hcls a).symm.trans ((Quot.eqvGen_sound (Relation.EqvGen.rel _ _ h)).trans
          (hcls b))))) }
  refine ⟨μ, ?_⟩
  rw [IntegerLamination.bangle, IntegerLamination.classicalProduct,
    ← Finset.prod_fiberwise_of_maps_to (g := cls) (t := C)
      (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i)), ← Finset.prod_coe_sort C]
  refine Fintype.prod_equiv C.equivFin.symm _ _ fun j => ?_
  rw [Bool.cond_self, map_pow, aeval_X, ← hcls]
  change _ ^ (Finset.univ.filter fun i => cls i = cls (e j)).card = _
  refine (Finset.prod_eq_pow_card (b := ClassicalSkeinAlgebra.mk (μ.single j))
    fun i hi => ?_).symm
  exact ClassicalSkeinAlgebra.mk_eq_of_isIsotopic
    ((Relation.EqvGen.is_equivalence _).eqvGen_iff.1
      (Quot.eqvGen_exact (Finset.mem_filter.1 hi).2))

/-- A diagram without crossings lies in the span of the bangles. -/
theorem IsCrossingless.mk_mem_span_range_bangle (hG : G.IsCrossingless) :
    ClassicalSkeinAlgebra.mk G ∈
      Submodule.span ℤ (range (IntegerLamination.bangle (S := S))) := by
  classical
  let trivialCurves : Finset (Fin G.numCurves) := Finset.univ.filter fun i =>
    ∃ f : closedBall (0 : ℂ) 1 → S.carrier, Topology.IsEmbedding f ∧
      f '' {z | ‖(z : ℂ)‖ = 1} = G.component i ∧
      (f '' {z | ‖(z : ℂ)‖ < 1} ∩ S.marked).ncard ≤ bif G.isArc i then 0 else 1
  have hc : ∀ i ∈ trivialCurves, ∃ c : ℤ, ClassicalSkeinAlgebra.mk (G.single i) = c := fun i hi =>
    hG.exists_int_mk_single (Finset.mem_filter.1 hi).2
  choose c hc using hc
  let H := G.select (trivialCurvesᶜ.orderEmbOfFin rfl) (RelEmbedding.injective _)
  obtain ⟨μ, hμ⟩ : ∃ μ : IntegerLamination S,
      μ.bangle = ∏ i, ClassicalSkeinAlgebra.mk (H.single i) :=
    IsIrreducible.exists_bangle_eq ⟨hG.select _, fun j hj =>
      Finset.mem_compl.1 (Finset.orderEmbOfFin_mem trivialCurvesᶜ rfl j)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)⟩
  have hprod : μ.bangle = ∏ i ∈ trivialCurvesᶜ, ClassicalSkeinAlgebra.mk (G.single i) := by
    rw [hμ]
    refine (Finset.prod_map Finset.univ (trivialCurvesᶜ.orderEmbOfFin rfl).toEmbedding
      fun i => ClassicalSkeinAlgebra.mk (G.single i)).symm.trans (Finset.prod_congr ?_ fun _ _ =>
          rfl)
    exact Finset.map_orderEmbOfFin_univ _ _
  rw [mk_eq_prod_single, ← Finset.prod_mul_prod_compl trivialCurves, ← hprod,
    ← Finset.prod_attach, Finset.prod_congr rfl fun i _ => hc i.1 i.2,
    ← Int.cast_prod, ← zsmul_eq_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨μ, rfl⟩)

end CurveDiagram

/-- Bangles span the algebra, provided that crossings can be resolved and that diagrams without
crossings can be moved into general position. -/
theorem IntegerLamination.span_range_bangle_of_resolution
    (hres : ∀ D : CurveDiagram S, ¬D.IsCrossingless → ∃ φ DA DB,
      CurveDiagram.IsResolution φ D DA DB ∧ DA.crossingPoints.ncard < D.crossingPoints.ncard ∧
        DB.crossingPoints.ncard < D.crossingPoints.ncard)
    (hgen : ∀ A B : CurveDiagram S, B.IsCrossingless →
      ∃ B', B.IsIsotopic B' ∧ B'.IsCrossingless ∧ A.IsInGeneralPosition B') :
    Submodule.span ℤ (range (IntegerLamination.bangle (S := S))) = ⊤ := by
  set W := Submodule.span ℤ (range (IntegerLamination.bangle (S := S)))
  set W₀ := Submodule.span ℤ (ClassicalSkeinAlgebra.mk '' {G : CurveDiagram S | G.IsCrossingless})
  have hW : W₀ ≤ W := Submodule.span_le.2 (by
    rintro _ ⟨G, hG, rfl⟩
    exact CurveDiagram.IsCrossingless.mk_mem_span_range_bangle hG)
  have hD : ∀ n, ∀ D : CurveDiagram S, D.crossingPoints.ncard = n → ClassicalSkeinAlgebra.mk
      D ∈ W₀ := fun n => by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro D hn
      by_cases hc : D.IsCrossingless
      · exact Submodule.subset_span ⟨D, hc, rfl⟩
      · obtain ⟨φ, DA, DB, h, hA, hB⟩ := hres D hc
        rw [ClassicalSkeinAlgebra.mk_eq_of_isResolution h]
        exact add_mem (ih _ (hn ▸ hA) DA rfl) (ih _ (hn ▸ hB) DB rfl)
  have hmul : ∀ x ∈ W₀, ∀ y ∈ W₀, x * y ∈ W₀ := fun x hx y hy => by
    induction hx, hy using Submodule.span_induction₂ with
    | mem_mem x y hx hy =>
      obtain ⟨A, -, rfl⟩ := hx
      obtain ⟨B, hB, rfl⟩ := hy
      obtain ⟨B', hBB, -, hAB⟩ := hgen A B hB
      rw [ClassicalSkeinAlgebra.mk_eq_of_isIsotopic hBB, ClassicalSkeinAlgebra.mk_mul_mk_of_isUnion
          hAB.isUnion]
      exact hD _ _ rfl
    | zero_left y hy => rw [zero_mul]; exact zero_mem _
    | zero_right x hx => rw [mul_zero]; exact zero_mem _
    | add_left x y z _ _ _ h₁ h₂ => rw [add_mul]; exact add_mem h₁ h₂
    | add_right x y z _ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
    | smul_left r x y _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h
    | smul_right r x y _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h
  have h1 : (1 : ClassicalSkeinAlgebra S) ∈ W₀ :=
    Submodule.subset_span ⟨CurveDiagram.empty S, fun i => i.elim0,
        ClassicalSkeinAlgebra.mk_empty_eq_one⟩
  refine eq_top_iff.2 fun x hx => hW ?_
  clear hx
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [show MvPolynomial.C a = (a : MvPolynomial (CurveDiagram S) ℤ) by simp, map_intCast,
      ← zsmul_one]
    exact Submodule.smul_mem _ _ h1
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p D hp => rw [map_mul]; exact hmul _ hp _ (hD _ D rfl)

end Canon.MarkedSurface

end
