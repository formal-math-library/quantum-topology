import Canon.Skein.Diagram.Taut
import Canon.Lemmas.CurveDiagram.KinkedArc
import Canon.Lemmas.CurveDiagram.HomotopicTrans
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real

open Set Topology
open scoped Manifold ContDiff

/-- Each path of a family runs inside its concatenation `Path.concat`. -/
theorem Path.range_subset_range_concat {X : Type*} [TopologicalSpace X] {n : ℕ}
    (p : Fin (n + 1) → X) (F : (k : Fin n) → Path (p k.castSucc) (p k.succ)) (k : Fin n) :
    range (F k) ⊆ range (concat p F) := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    have h : range (concat p F) =
        range (concat (p ∘ Fin.castSucc) fun k ↦ F k.castSucc) ∪ range (F (Fin.last n)) := by
      rw [concat_succ]
      exact trans_range _ _
    rw [h]
    induction k using Fin.lastCases with
    | last => exact subset_union_right
    | cast k => exact (ih (p ∘ Fin.castSucc) (fun k ↦ F k.castSucc) k).trans subset_union_left

namespace CurveDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S}

/-- The plane `ℂ` is a surface. -/
instance : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩

theorem cross_empty' : (empty I S P).cross = ∅ := by
  ext x
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨a, -⟩
  exact a.1.elim Fin.elim0 Fin.elim0

theorem curve_mem_support (D : CurveDiagram I S P) (c : Fin D.nA ⊕ Fin D.nL) (s : ℝ) :
    D.curve c s ∈ D.support := by
  rcases c with i | j
  · exact mem_iUnion.2 ⟨.inl i, _, (projIcc 0 1 zero_le_one s).2, rfl⟩
  · exact mem_iUnion.2 ⟨.inr j, s, trivial, rfl⟩

theorem IsReparam.nL_eq {D D' : CurveDiagram I S P} {γ : Fin D.nA ⊕ Fin D.nL → ℝ → S}
    (h : D.IsReparam γ D') : D.nL = D'.nL := by
  obtain ⟨-, σL, -⟩ := h
  simpa using Fintype.card_congr σL

/-- Regular isotopy (the equivalence closure) keeps the number of loops. -/
theorem nL_eq_of_eqvGen {D D' : CurveDiagram I S P}
    (h : Relation.EqvGen (fun D D' : CurveDiagram I S P ↦
      D.AmbientIsotopic D' ∨ D.RegularlyIsotopic D') D D') : D.nL = D'.nL := by
  induction h with
  | rel x y hxy =>
    rcases hxy with ⟨_, -, -, -, hr⟩ | ⟨d, -⟩
    exacts [hr.nL_eq, d.one.nL_eq]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- In the plane with no marked points every loop component is trivial. -/
theorem isTrivialComponent_plane_loop (D : CurveDiagram 𝓘(ℝ, ℂ) ℂ ∅) (j : Fin D.nL) :
    D.IsTrivialComponent (.inr j) := by
  have hc : Continuous (D.path (.inr j)) := by
    have := (D.contMDiffOn (.inr j)).continuousOn
    simpa [dom, continuousOn_univ] using this
  refine ⟨fun p ↦ ((1 - p.1 : ℝ) : ℂ) * D.path (.inr j) p.2, 0,
    (Continuous.mul (by fun_prop) (hc.comp continuous_snd)).continuousOn,
    fun s _ ↦ ⟨by simp, by simp⟩, ⟨fun t _ s _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩, ?_⟩
  simp only [Sum.elim_inr]
  intro t s
  simp [D.periodic j s]

/-- The unit circle `s ↦ exp(2πis)` is injective on `[0, 1)`. -/
theorem exp_two_pi_I_injOn {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1)
    (h : Complex.exp (2 * Real.pi * Complex.I * s) = Complex.exp (2 * Real.pi * Complex.I * t)) :
    s = t := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h2 : ((s - t - n : ℝ) : ℂ) * (2 * Real.pi * Complex.I) = 0 := by
    push_cast; linear_combination hn
  have h3 : s - t = n := by
    have := (mul_eq_zero.1 h2).resolve_right Complex.two_pi_I_ne_zero
    exact_mod_cast sub_eq_zero.1 (Complex.ofReal_eq_zero.1 this)
  have h4 : n < 1 := by exact_mod_cast h3 ▸ (by linarith [hs.2, ht.1] : s - t < 1)
  have h5 : -1 < n := by exact_mod_cast h3 ▸ (by linarith [hs.1, ht.2] : -1 < s - t)
  have : n = 0 := by omega
  subst this
  simpa [sub_eq_zero] using h3

/-- Two interior points of the one-loop parameter space with the same image on the unit circle
are equal. -/
theorem eq_of_exp_eq (a b : (Fin 0 ⊕ Fin 1) × ℝ) (ha : a.2 ∈ openDom a.1)
    (hb : b.2 ∈ openDom b.1) (h : Complex.exp (2 * Real.pi * Complex.I * a.2) =
      Complex.exp (2 * Real.pi * Complex.I * b.2)) : a = b := by
  obtain ⟨i | i, s⟩ := a
  · exact i.elim0
  obtain ⟨j | j, t⟩ := b
  · exact j.elim0
  obtain rfl := Subsingleton.elim i j
  rw [show s = t from exp_two_pi_I_injOn ha hb h]

/-- The velocity of the unit circle `s ↦ exp(2πis)`. -/
theorem hasDerivAt_exp_two_pi_I (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * s))
      (Complex.exp (2 * Real.pi * Complex.I * s) * (2 * Real.pi * Complex.I * 1)) s :=
  (((hasDerivAt_id s).ofReal_comp).const_mul (2 * Real.pi * Complex.I)).cexp

/-- The unit circle `s ↦ exp(2πis)` is smooth. -/
theorem contDiff_exp_two_pi_I :
    ContDiff ℝ ∞ (fun s : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * s)) :=
  Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

/-- The unit circle `s ↦ exp(2πis)` in `ℂ` with the mark `0`, a one-loop diagram. -/
noncomputable def unitCircle : CurveDiagram 𝓘(ℝ, ℂ) ℂ ({0} : Finset ℂ) where
  nA := 0
  nL := 1
  path _ s := Complex.exp (2 * Real.pi * Complex.I * s)
  contMDiffOn _ := contDiff_exp_two_pi_I.contMDiff.contMDiffOn
  mfderivWithin_ne_zero c s _ := by
    rcases c with i | j
    · exact i.elim0
    change mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) _ univ s ≠ 0
    rw [mfderivWithin_univ, mfderiv_eq_fderiv, (hasDerivAt_exp_two_pi_I s).hasFDerivAt.fderiv]
    intro h
    have := congrArg (fun L ↦ L (1 : ℝ)) h
    change (1 : ℝ) • (Complex.exp (2 * Real.pi * Complex.I * s) *
      (2 * Real.pi * Complex.I * 1)) = 0 at this
    rw [one_smul, mul_one] at this
    exact mul_ne_zero (Complex.exp_ne_zero _) Complex.two_pi_I_ne_zero this
  periodic _ s := by
    simp only [Complex.ofReal_add, Complex.ofReal_one, mul_add, mul_one, Complex.exp_add,
      Complex.exp_two_pi_mul_I]
  end_mem i := i.elim0
  notMem _ _ _ := by
    simp [ModelWithCorners.Boundaryless.boundary_eq_empty, Complex.exp_ne_zero]
  simple a b _ ha hb _ hab _ := Or.inl (eq_of_exp_eq a b ha hb hab)
  transverse a b ha hb hne hab := absurd (eq_of_exp_eq a b ha hb hab) hne
  doublePoints_finite := finite_empty.subset fun _ ⟨a, b, hne, ha, hb, hxa, hxb⟩ ↦
    hne (eq_of_exp_eq a b ha hb (hxa.trans hxb.symm))

/-- The unit circle has no crossings. -/
theorem cross_unitCircle : unitCircle.cross = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ ⟨a, b, hne, ha, hb, hxa, hxb⟩ ↦
    hne (eq_of_exp_eq a b ha hb (hxa.trans hxb.symm))

/-- Two interior points of the one-arc parameter space with the same image `s ↦ (s : ℂ)` are
equal. -/
theorem eq_of_ofReal_eq (a b : (Fin 1 ⊕ Fin 0) × ℝ) (h : (a.2 : ℂ) = b.2) : a = b := by
  obtain ⟨i | i, s⟩ := a
  · obtain ⟨j | j, t⟩ := b
    · obtain rfl := Subsingleton.elim i j
      rw [show s = t from Complex.ofReal_inj.1 h]
    · exact j.elim0
  · exact i.elim0

/-- The straight arc `s ↦ (s : ℂ)` from `0` to `1` in `ℂ` with the marks `{0, 1}`, a one-arc
diagram. -/
noncomputable def straightArc : CurveDiagram 𝓘(ℝ, ℂ) ℂ ({0, 1} : Finset ℂ) where
  nA := 1
  nL := 0
  path _ s := s
  contMDiffOn _ := Complex.ofRealCLM.contDiff.contMDiff.contMDiffOn
  mfderivWithin_ne_zero c s hs := by
    rcases c with i | j
    · change mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) Complex.ofRealCLM (Icc 0 1) s ≠ 0 at *
      rw [mfderivWithin_eq_fderivWithin,
        Complex.ofRealCLM.fderivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
      intro h
      have := congrArg (fun L ↦ L (1 : ℝ)) h
      exact Complex.ofReal_ne_zero.2 one_ne_zero this
    · exact j.elim0
  periodic j := j.elim0
  end_mem _ := by simp
  notMem c s hs := by
    rcases c with i | j
    · have hs : s ∈ Ioo (0 : ℝ) 1 := hs
      simp [ModelWithCorners.Boundaryless.boundary_eq_empty, hs.1.ne', hs.2.ne]
    · exact j.elim0
  simple a b _ _ _ _ hab _ := Or.inl (eq_of_ofReal_eq a b hab)
  transverse a b _ _ hne hab := absurd (eq_of_ofReal_eq a b hab) hne
  doublePoints_finite := finite_empty.subset fun _ ⟨a, b, hne, _, _, hxa, hxb⟩ ↦
    hne (eq_of_ofReal_eq a b (hxa.trans hxb.symm))

/-- On `[0, 1]` the straight arc, as a continuous map `ℝ → ℂ`, is `s ↦ (s : ℂ)`. -/
theorem curve_straightArc {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (i : Fin 1) :
    straightArc.curve (.inl i) s = s := by
  simp [curve, straightArc, projIcc_of_mem _ hs]

/-- The empty diagram has no weak segments. -/
theorem isEmpty_weakSegment_empty : IsEmpty (empty I S P).WeakSegment :=
  ⟨fun σ ↦ σ.comp.elim Fin.elim0 Fin.elim0⟩

/-- In a crossingless diagram a weak segment is a whole arc, run end to end. -/
theorem WeakSegment.isLeft_and_abs_eq_one {D : CurveDiagram I S P} (hX : D.cross = ∅)
    (σ : D.WeakSegment) : σ.comp.isLeft ∧ |σ.tgt - σ.src| = 1 := by
  have h1 := σ.isSegmentEnd_src
  have h2 := σ.isSegmentEnd_tgt
  have hne := σ.src_ne_tgt
  simp only [IsSegmentEnd, hX, mem_empty_iff_false, false_or] at h1 h2
  refine ⟨h1.1, ?_⟩
  rcases h1.2 with h | h <;> rcases h2.2 with h' | h' <;> simp_all

/-- A segment on a loop component runs less than once round. -/
theorem WeakSegment.IsSegment.abs_sub_lt_one {D : CurveDiagram I S P} {σ : D.WeakSegment}
    (h : σ.IsSegment) (hc : σ.comp.isRight) : |σ.tgt - σ.src| < 1 := by
  rcases h with h | h
  · rcases hσ : σ.comp with i | j <;> simp_all
  · exact h

/-- The whole straight arc, run forwards from `0` to `1`. -/
noncomputable def straightArcFwd : straightArc.WeakSegment :=
  ⟨.inl (0 : Fin 1), 0, 1, left_mem_Icc.2 zero_le_one, right_mem_Icc.2 zero_le_one, zero_ne_one,
    .inr ⟨rfl, .inl rfl⟩, .inr ⟨rfl, .inr rfl⟩⟩

/-- The whole straight arc, run backwards from `1` to `0`. -/
noncomputable def straightArcBwd : straightArc.WeakSegment :=
  ⟨.inl (0 : Fin 1), 1, 0, right_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one, one_ne_zero,
    .inr ⟨rfl, .inr rfl⟩, .inr ⟨rfl, .inl rfl⟩⟩

/-- A whole arc is a segment, although it spans a parameter interval of length `1`. -/
theorem isSegment_straightArcFwd :
    straightArcFwd.IsSegment ∧ ¬ |straightArcFwd.tgt - straightArcFwd.src| < 1 :=
  ⟨.inl rfl, by simp only [straightArcFwd, sub_zero, abs_one, lt_self_iff_false,
    not_false_eq_true]⟩

/-- Two distinct weak segments over the same stretch of the arc are not disjoint. -/
theorem straightArcFwd_ne_bwd_and_not_isDisjoint :
    straightArcFwd ≠ straightArcBwd ∧ ¬ straightArcFwd.IsDisjoint straightArcBwd := by
  refine ⟨fun h ↦ zero_ne_one (congrArg WeakSegment.src h), ?_⟩
  rintro (h | h)
  · exact h rfl
  · exact h 0 left_mem_uIcc 0 right_mem_uIcc 0 (fun _ ↦ rfl)
      (by simp only [Int.cast_zero, add_zero])

/-- A simple diagram is taut. -/
theorem isTaut_of_isSimple {D : CurveDiagram I S P} (h : D.IsSimple) : D.IsTaut :=
  ⟨fun D' _ ↦ by rw [h.1, ncard_empty]; exact Nat.zero_le _, h.2⟩

/-- The unit circle is not a trivial component in `ℂ \ {0}`: a free null-homotopy, lifted through
the covering `exp : ℂ → ℂ \ {0}`, would carry the lift `s ↦ 2πis` (ends `2πi` apart) to a lift of
a constant (ends equal). -/
theorem not_isTrivialComponent_unitCircle (c : Fin unitCircle.nA ⊕ Fin unitCircle.nL) :
    ¬ unitCircle.IsTrivialComponent c := by
  rcases c with i | j
  · exact i.elim0
  rintro ⟨F, x, hF, h01, hP, hper⟩
  have hne : ∀ p : unitInterval × unitInterval, F (p.1, p.2) ≠ 0 := fun p h ↦ by
    rcases p.1.2.2.lt_or_eq with ht | ht
    · refine hP.1 p.1 ⟨p.1.2.1, ht⟩ _ ⟨Int.fract_nonneg (p.2 : ℝ), Int.fract_lt_one _⟩ ?_
      have := (hper p.1).sub_int_mul_eq (x := (p.2 : ℝ)) ⌊(p.2 : ℝ)⌋
      simp only [mul_one] at this
      rw [show Int.fract (p.2 : ℝ) = p.2 - ⌊(p.2 : ℝ)⌋ from rfl, this, h]
      simp
    · exact hP.2 rfl (by rw [← (h01 p.2 trivial).2, ← ht]; simpa using h)
  let H : C(unitInterval × unitInterval, {z : ℂ // z ≠ 0}) :=
    ⟨fun p ↦ ⟨F (p.1, p.2), hne p⟩, (hF.comp_continuous (by fun_prop)
      fun p ↦ ⟨p.1.2, trivial⟩).subtype_mk _⟩
  let f : C(unitInterval, ℂ) := ⟨fun s ↦ 2 * Real.pi * Complex.I * (s : ℝ), by fun_prop⟩
  have H_0 : ∀ s, H (0, s) = ⟨_, (f s).exp_ne_zero⟩ := fun s ↦ Subtype.ext (h01 s trivial).1
  set cov := Complex.isCoveringMap_exp
  set G := cov.liftHomotopy H f H_0
  have hG : ∀ p, Complex.exp (G p) = F (p.1, p.2) := fun p ↦
    congrArg Subtype.val (congr_fun (cov.liftHomotopy_lifts H f H_0) p)
  have h1 : (fun t ↦ G (t, 1)) = fun t ↦ G (t, 0) + 2 * Real.pi * Complex.I := by
    refine cov.eq_of_comp_eq (by fun_prop) (by fun_prop) (funext fun t ↦ Subtype.ext ?_) 0 ?_
    · simp only [Function.comp_apply, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, hG]
      simpa using hper t 0
    · simp only [cov.liftHomotopy_zero, G, f, ContinuousMap.coe_mk, Set.Icc.coe_one,
        Set.Icc.coe_zero, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, zero_add]
  have h2 : G (1, 1) = G (1, 0) := cov.const_of_comp (g := fun s ↦ G (1, s)) (by fun_prop)
    (fun s s' ↦ Subtype.ext (by
      change Complex.exp (G (1, s)) = Complex.exp (G (1, s'))
      rw [hG, hG]
      exact (h01 _ trivial).2.trans (h01 _ trivial).2.symm))
    1 0
  have := (congr_fun h1 1).symm.trans h2
  simp at this

/-- The unit circle in `ℂ` with the mark `0` is a single loop, simple and taut. -/
theorem exists_isLoop_isSimple_isTaut_circle :
    ∃ D : CurveDiagram 𝓘(ℝ, ℂ) ℂ ({0} : Finset ℂ), D.IsLoop ∧
      (∀ j s, D.path (.inr j) s = Complex.exp (2 * Real.pi * Complex.I * s)) ∧
      D.IsSimple ∧ D.IsTaut :=
  ⟨unitCircle, ⟨rfl, rfl⟩, fun _ _ ↦ rfl, ⟨cross_unitCircle, not_isTrivialComponent_unitCircle⟩,
    isTaut_of_isSimple ⟨cross_unitCircle, not_isTrivialComponent_unitCircle⟩⟩

/-- The empty diagram is simple and taut. -/
theorem isSimple_empty : (empty I S P).IsSimple :=
  ⟨cross_empty', fun c ↦ c.elim Fin.elim0 Fin.elim0⟩

/-- In the plane with no marks a taut diagram has no loops (each would be trivial). -/
theorem IsTaut.nL_eq_zero_plane {D : CurveDiagram 𝓘(ℝ, ℂ) ℂ ∅} (h : D.IsTaut) : D.nL = 0 := by
  by_contra hn
  exact h.2 _ (isTrivialComponent_plane_loop D ⟨0, Nat.pos_of_ne_zero hn⟩)

/-- A diagram without trivial components is homotopic to a taut diagram: among the diagrams
homotopic to it, one with the least number of crossings. -/
theorem exists_homotopic_isTaut (D : CurveDiagram I S P) (hD : ∀ c, ¬ D.IsTrivialComponent c) :
    ∃ D' : CurveDiagram I S P, D.Homotopic D' ∧ D'.IsTaut := by
  classical
  have hne : ∃ n, ∃ D' : CurveDiagram I S P, D.Homotopic D' ∧ D'.cross.ncard = n :=
    ⟨_, D, homotopic_refl D, rfl⟩
  obtain ⟨D', hDD', hn⟩ := Nat.find_spec hne
  refine ⟨D', hDD', fun D'' h'' ↦ ?_, fun c hc ↦ ?_⟩
  · rw [hn]
    exact Nat.find_min' hne ⟨D'', hDD'.trans h'', rfl⟩
  · obtain ⟨c₀, hc₀⟩ := hDD'.exists_isTrivialComponent hc
    exact hD c₀ hc₀

/-- Tautness depends only on the homotopy class and the number of crossings: a diagram without
trivial components that is homotopic to a taut diagram and has as many crossings is taut. -/
theorem IsTaut.of_homotopic {D D' : CurveDiagram I S P} (h : D.IsTaut) (hDD' : D.Homotopic D')
    (hn : D'.cross.ncard = D.cross.ncard) (hD' : ∀ c, ¬ D'.IsTrivialComponent c) : D'.IsTaut :=
  ⟨fun D'' h'' ↦ hn ▸ h.1 D'' (hDD'.trans h''), hD'⟩

/-- A taut diagram has the least number of crossings among the diagrams that a diagram homotopic
to it can be deformed to: two taut diagrams of which the first is deformed to the second and the
second to the first have the same number of crossings. -/
theorem IsTaut.ncard_cross_eq {D D' : CurveDiagram I S P} (h : D.IsTaut) (h' : D'.IsTaut)
    (hDD' : D.Homotopic D') (hD'D : D'.Homotopic D) : D.cross.ncard = D'.cross.ncard :=
  le_antisymm (h.1 D' hDD') (h'.1 D hD'D)

/-- A taut diagram is weakly positive. -/
theorem isWeaklyPositive_of_isTaut {D : CurveDiagram I S P} (h : D.IsTaut) :
    D.IsWeaklyPositive :=
  ⟨D, h, rfl⟩

/-- In the plane with no marks a weakly positive diagram has no loops. -/
theorem IsWeaklyPositive.nL_eq_zero_plane {D : CurveDiagram 𝓘(ℝ, ℂ) ℂ ∅}
    (h : D.IsWeaklyPositive) : D.nL = 0 := by
  obtain ⟨D', hT, hq⟩ := h
  exact (nL_eq_of_eqvGen (Quot.eqvGen_exact hq)).trans hT.nL_eq_zero_plane

/-- The straight arc starts at the mark `0`. -/
theorem curve_straightArc_zero : straightArc.curve (.inl (0 : Fin 1)) 0 = 0 := by
  rw [curve_straightArc (left_mem_Icc.2 zero_le_one), Complex.ofReal_zero]

/-- The straight arc ends at the mark `1`. -/
theorem curve_straightArc_one : straightArc.curve (.inl (0 : Fin 1)) 1 = 1 := by
  rw [curve_straightArc (right_mem_Icc.2 zero_le_one), Complex.ofReal_one]

/-- The tail `[3/4, 1]` of the straight arc lies in the disc of radius `1/2` about the mark `1`. -/
theorem curve_straightArc_mem_closedBall_one {s : ℝ} (hs : s ∈ Icc (3 / 4 : ℝ) 1) :
    straightArc.curve (.inl (0 : Fin 1)) s ∈ Metric.closedBall (1 : ℂ) (1 / 2) := by
  rw [curve_straightArc ⟨by linarith [hs.1], hs.2⟩, Metric.mem_closedBall, dist_eq_norm,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (by linarith [hs.2])]
  linarith [hs.1]

/-- The head `[0, 1/4]` of the straight arc lies in the disc of radius `1/2` about the mark `0`. -/
theorem curve_straightArc_mem_closedBall_zero {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 4)) :
    straightArc.curve (.inl (0 : Fin 1)) s ∈ Metric.closedBall (0 : ℂ) (1 / 2) := by
  rw [curve_straightArc ⟨hs.1, by linarith [hs.2]⟩, Metric.mem_closedBall, dist_zero_right,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
  linarith [hs.2]

/-- The closed disc of radius `1/2` about `c ∈ ℂ` is a closed disc: the image of the unit disc
under `z ↦ c + z / 2`. -/
theorem isClosedDisc_closedBall_half (c : ℂ) : IsClosedDisc ℂ (Metric.closedBall c (1 / 2)) := by
  refine ⟨fun z ↦ c + z / 2, ?_, ?_⟩
  · convert ((Homeomorph.addLeft c).isEmbedding.comp
      (Homeomorph.mulRight₀ (1 / 2 : ℂ) (by norm_num)).isEmbedding).comp IsEmbedding.subtypeVal
      using 1
    funext z
    simp [div_eq_mul_inv]
  · ext w
    simp only [mem_range, Subtype.exists, Metric.mem_closedBall, dist_eq_norm, sub_zero]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [add_sub_cancel_left, norm_div, Complex.norm_two]
      linarith
    · intro hw
      refine ⟨2 * (w - c), ?_, by ring⟩
      rw [norm_mul, Complex.norm_two]
      linarith

end CurveDiagram

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X]

/-- With the trivial connecting path, the holonomy of `L` is its class in `π₁`. -/
theorem holonomy_refl_left {x : X} (L : Path x x) :
    holonomy (Path.refl x) L = fromPath (Path.Homotopic.Quotient.mk L) :=
  Path.Homotopic.Quotient.eq.2
    ((Path.Homotopic.refl_trans _).trans (Path.Homotopic.trans_refl L))

/-- The holonomy of a constant loop is trivial, whatever the connecting path. -/
theorem holonomy_refl_right {x y : X} (δ : Path x y) : holonomy δ (Path.refl y) = 1 :=
  Path.Homotopic.Quotient.eq.2
    ⟨(Path.Homotopy.hcomp (Path.Homotopy.refl δ) (Path.Homotopy.reflTrans δ.symm)).trans
      (Path.Homotopy.reflTransSymm δ).symm⟩

/-- The holonomy is Mathlib's change of basepoint along `δ⁻¹` applied to the class of `L`. -/
theorem holonomy_eq_fundamentalGroupMulEquivOfPath {x y : X} (δ : Path x y) (L : Path y y) :
    holonomy δ L =
      fundamentalGroupMulEquivOfPath δ.symm (fromPath (Path.Homotopic.Quotient.mk L)) := by
  change _ = fromPath (Path.Homotopic.Quotient.mk (δ.symm.symm.trans (L.trans δ.symm)))
  rw [Path.symm_symm]
  rfl

end FundamentalGroup

section PositiveBasis

/-- The monomial basis of `ℤ[X]` is positive (`X^i X^j = X^{i+j}`). -/
theorem Polynomial.basisMonomials_isPositive : (Polynomial.basisMonomials ℤ).IsPositive := by
  intro i j k
  have e : Polynomial.basisMonomials ℤ i * Polynomial.basisMonomials ℤ j =
      Polynomial.basisMonomials ℤ (i + j) := by
    simp [Polynomial.monomial_mul_monomial]
  rw [e, Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs <;> norm_num

/-- Non-instance: the basis `(-X^i)` of `ℤ[X]` is not positive (`(-1)(-1) = -(-1)`). -/
theorem Polynomial.not_isPositive_neg_basisMonomials :
    ¬ ((Polynomial.basisMonomials ℤ).unitsSMul fun _ ↦ -1).IsPositive := by
  intro h
  have h0 := h 0 0 0
  set b := (Polynomial.basisMonomials ℤ).unitsSMul fun _ ↦ (-1 : ℤˣ)
  have e : b 0 * b 0 = -b 0 := by
    simp [b, Module.Basis.unitsSMul_apply, Units.smul_def]
  rw [e, map_neg, Module.Basis.repr_self] at h0
  simp at h0

/-- The group ring: the basis of group elements of `ℤ[G]` is positive, since `g · h = gh` is again
a basis element. -/
theorem MonoidAlgebra.basis_isPositive (G : Type*) [Monoid G] :
    (MonoidAlgebra.basis G ℤ).IsPositive := by
  classical
  intro g h k
  have e : MonoidAlgebra.basis G ℤ g * MonoidAlgebra.basis G ℤ h =
      MonoidAlgebra.basis G ℤ (g * h) := by
    simp [MonoidAlgebra.single_mul_single]
  rw [e, Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs <;> norm_num

/-- The structure constants of the monomial basis of `ℤ[X]`: `m^k_{ij}` is `1` for `k = i + j` and
`0` otherwise. -/
theorem Polynomial.basisMonomials_repr_mul (i j k : ℕ) :
    (Polynomial.basisMonomials ℤ).repr
      (Polynomial.basisMonomials ℤ i * Polynomial.basisMonomials ℤ j) k =
        if i + j = k then 1 else 0 := by
  have e : Polynomial.basisMonomials ℤ i * Polynomial.basisMonomials ℤ j =
      Polynomial.basisMonomials ℤ (i + j) := by
    simp [Polynomial.monomial_mul_monomial]
  rw [e, Module.Basis.repr_self, Finsupp.single_apply]

/-- The structure constants are the coefficients of the products: for a positive basis,
`xᵢ xⱼ = Σₖ mᵏᵢⱼ xₖ` with natural numbers `mᵏᵢⱼ`. -/
theorem Module.Basis.IsPositive.exists_nat_mul_eq {ι A : Type*} [Ring A] {b : Module.Basis ι ℤ A}
    (h : b.IsPositive) (i j : ι) :
    ∃ m : ι →₀ ℕ, b i * b j = m.sum fun k c => (c : ℤ) • b k := by
  refine ⟨(b.repr (b i * b j)).mapRange Int.toNat rfl, ?_⟩
  conv_lhs => rw [← b.linearCombination_repr (b i * b j)]
  rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
  refine Finsupp.sum_congr fun k _ => ?_
  rw [Int.toNat_of_nonneg (h i j k)]

end PositiveBasis

namespace CurveDiagram

/-- Two paths that are equal are homotopic through their own points. -/
theorem exists_homotopy_mem_of_eq {X : Type*} [TopologicalSpace X] {x y : X} {γ₀ γ₁ : Path x y}
    (h : γ₀ = γ₁) {A : Set X} (hA : ∀ t, γ₁ t ∈ A) : ∃ F : Path.Homotopy γ₀ γ₁, ∀ p, F p ∈ A := by
  subst h
  exact ⟨Path.Homotopy.refl γ₀, fun p ↦ hA p.2⟩

/-- `exp(2πit)` lies on the unit circle. -/
theorem norm_exp_two_pi_I_ofReal (t : ℝ) : ‖Complex.exp (2 * Real.pi * Complex.I * t)‖ = 1 := by
  rw [show (2 * Real.pi * Complex.I * t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- `exp(2πis) = 1` for no `s ∈ (0, 1)`. -/
theorem exp_two_pi_I_ne_one {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    Complex.exp (2 * Real.pi * Complex.I * s) ≠ 1 := by
  intro h
  have h1 : Complex.exp (2 * Real.pi * Complex.I * s) =
      Complex.exp (2 * Real.pi * Complex.I * ((0 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, h]
  exact hs.1.ne' (exp_two_pi_I_injOn ⟨hs.1.le, hs.2⟩ ⟨le_rfl, zero_lt_one⟩ h1)

/-- Two interior points of the one-arc parameter space with the same image under
`s ↦ exp(2πis) - 1` are equal. -/
theorem cornerArc_eq_of_eq (a b : (Fin 1 ⊕ Fin 0) × ℝ) (ha : a.2 ∈ openDom a.1)
    (hb : b.2 ∈ openDom b.1) (h : Complex.exp (2 * Real.pi * Complex.I * a.2) - 1 =
      Complex.exp (2 * Real.pi * Complex.I * b.2) - 1) : a = b := by
  obtain ⟨i | i, s⟩ := a
  · obtain ⟨j | j, t⟩ := b
    · obtain rfl := Subsingleton.elim i j
      have hs : s ∈ Ioo (0 : ℝ) 1 := ha
      have ht : t ∈ Ioo (0 : ℝ) 1 := hb
      rw [show s = t from exp_two_pi_I_injOn ⟨hs.1.le, hs.2⟩ ⟨ht.1.le, ht.2⟩ (sub_left_inj.1 h)]
    · exact j.elim0
  · exact i.elim0

/-- The arc `s ↦ exp(2πis) - 1` in `ℂ` with the mark `0`: a one-arc diagram whose two ends lie at
the one mark `0`, a puncture of `ℂ`. -/
noncomputable def cornerArc : CurveDiagram 𝓘(ℝ, ℂ) ℂ ({0} : Finset ℂ) where
  nA := 1
  nL := 0
  path _ s := Complex.exp (2 * Real.pi * Complex.I * s) - 1
  contMDiffOn _ := (contDiff_exp_two_pi_I.sub contDiff_const).contMDiff.contMDiffOn
  mfderivWithin_ne_zero c s hs := by
    rcases c with i | j
    · change mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ)
        (fun s : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * s) - 1) (Icc 0 1) s ≠ 0 at *
      rw [mfderivWithin_eq_fderivWithin, ((hasDerivAt_exp_two_pi_I s).sub_const
        1).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
      intro h
      have := congrArg (fun L ↦ L (1 : ℝ)) h
      change (1 : ℝ) • (Complex.exp (2 * Real.pi * Complex.I * s) *
        (2 * Real.pi * Complex.I * 1)) = 0 at this
      rw [one_smul, mul_one] at this
      exact mul_ne_zero (Complex.exp_ne_zero _) Complex.two_pi_I_ne_zero this
    · exact j.elim0
  periodic j := j.elim0
  end_mem _ := ⟨by norm_num, by simp [Complex.exp_two_pi_mul_I]⟩
  notMem c s hs := by
    rcases c with i | j
    · have hs : s ∈ Ioo (0 : ℝ) 1 := hs
      change Complex.exp (2 * Real.pi * Complex.I * s) - 1 ∉
        𝓘(ℝ, ℂ).boundary ℂ ∪ ↑({0} : Finset ℂ)
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty, empty_union, Finset.coe_singleton,
        mem_singleton_iff, sub_eq_zero]
      exact exp_two_pi_I_ne_one hs
    · exact j.elim0
  simple a b _ ha hb _ hab _ := Or.inl (cornerArc_eq_of_eq a b ha hb hab)
  transverse a b ha hb hne hab := absurd (cornerArc_eq_of_eq a b ha hb hab) hne
  doublePoints_finite := finite_empty.subset fun _ ⟨a, b, hne, ha, hb, hxa, hxb⟩ ↦
    hne (cornerArc_eq_of_eq a b ha hb (hxa.trans hxb.symm))

/-- On `[0, 1]` the arc `cornerArc`, as a continuous map `ℝ → ℂ`, is `s ↦ exp(2πis) - 1`. -/
theorem curve_cornerArc {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (i : Fin 1) :
    cornerArc.curve (.inl i) s = Complex.exp (2 * Real.pi * Complex.I * s) - 1 := by
  simp [curve, cornerArc, projIcc_of_mem _ hs]

/-- The arc `cornerArc` lies in the disc of radius `3` about `0`. -/
theorem curve_cornerArc_mem_closedBall (i : Fin 1) (s : ℝ) :
    cornerArc.curve (.inl i) s ∈ Metric.closedBall (0 : ℂ) 3 := by
  change Complex.exp (2 * Real.pi * Complex.I * ((projIcc 0 1 zero_le_one s : ℝ) : ℂ)) - 1 ∈ _
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_exp_two_pi_I_ofReal, norm_one]
  norm_num

/-- The arc `cornerArc` starts at the mark `0`. -/
theorem curve_cornerArc_zero : cornerArc.curve (.inl (0 : Fin 1)) 0 = 0 := by
  rw [curve_cornerArc (left_mem_Icc.2 zero_le_one)]
  norm_num

/-- The arc `cornerArc` ends at the mark `0`. -/
theorem curve_cornerArc_one : cornerArc.curve (.inl (0 : Fin 1)) 1 = 0 := by
  rw [curve_cornerArc (right_mem_Icc.2 zero_le_one)]
  simp [Complex.exp_two_pi_mul_I]

/-- The whole arc `cornerArc`, run forwards from `0` to `1`. -/
noncomputable def cornerArcSeg : cornerArc.WeakSegment :=
  ⟨.inl (0 : Fin 1), 0, 1, left_mem_Icc.2 zero_le_one, right_mem_Icc.2 zero_le_one, zero_ne_one,
    .inr ⟨rfl, .inl rfl⟩, .inr ⟨rfl, .inr rfl⟩⟩

/-- The closed disc of radius `3` about `0 ∈ ℂ` is a closed disc: the image of the unit disc
under `z ↦ 3 z`. -/
theorem isClosedDisc_closedBall_three : IsClosedDisc ℂ (Metric.closedBall (0 : ℂ) 3) := by
  refine ⟨fun z ↦ 3 * z, ?_, ?_⟩
  · exact (Homeomorph.mulLeft₀ (3 : ℂ) (by norm_num)).isEmbedding.comp IsEmbedding.subtypeVal
  · ext w
    simp only [mem_range, Subtype.exists, Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num]
      linarith
    · intro hw
      refine ⟨w / 3, ?_, by ring⟩
      rw [norm_div, show ‖(3 : ℂ)‖ = 3 by norm_num]
      linarith

/-- The real part of `exp(2πit) - 1` is at most `-1` for `t ∈ [1/4, 3/4]`. -/
theorem re_curve_cornerArc_le {t : ℝ} (ht : t ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    (cornerArc.curve (.inl (0 : Fin 1)) t).re ≤ -1 := by
  rw [curve_cornerArc ⟨by linarith [ht.1], by linarith [ht.2]⟩, Complex.sub_re, Complex.one_re,
    show (2 * Real.pi * Complex.I * t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I_re]
  have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := 2 * Real.pi * t)
    (by nlinarith [Real.pi_pos, ht.1]) (by nlinarith [Real.pi_pos, ht.2])
  linarith

/-- The loop `s ↦ c + w exp(2πis)`, once round `c`, from `c + w` back to `c + w`. -/
noncomputable def windingLoop (c w : ℂ) : Path (c + w) (c + w) where
  toFun s := c + w * Complex.exp (2 * Real.pi * Complex.I * (s : ℝ))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp [Complex.exp_two_pi_mul_I]

/-- The loop `windingLoop c w` keeps the distance `‖w‖` from `c`. -/
theorem norm_windingLoop_sub (c w : ℂ) (s : unitInterval) : ‖windingLoop c w s - c‖ = ‖w‖ := by
  change ‖c + w * Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)) - c‖ = ‖w‖
  rw [add_sub_cancel_left, norm_mul, norm_exp_two_pi_I_ofReal, mul_one]

/-- A homotopy, ends fixed, from a path with constant values to a loop once round `c` passes
through `c`: lifted through the covering `exp : ℂ → ℂ \ {0}` (after `z ↦ z - c`), the lift of the
loop would have equal ends, and it has ends `2πi` apart. -/
theorem exists_eq_of_homotopy_circle {x y c w : ℂ} (hw : w ≠ 0) {γ₀ γ₁ : Path x y}
    (h₀ : ∀ s, γ₀ s = x)
    (h₁ : ∀ s : unitInterval, γ₁ s = c + w * Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)))
    (F : Path.Homotopy γ₀ γ₁) : ∃ p, F p = c := by
  by_contra hne
  simp only [not_exists] at hne
  have hx : x - c = w := by
    have := h₁ 0
    rw [γ₁.source] at this
    rw [this]
    simp
  have hy : y = x := γ₀.target.symm.trans (h₀ 1)
  let H : C(unitInterval × unitInterval, {z : ℂ // z ≠ 0}) :=
    ⟨fun p ↦ ⟨F p - c, sub_ne_zero.2 (hne p)⟩, (F.continuous.sub continuous_const).subtype_mk _⟩
  let f : C(unitInterval, ℂ) := ⟨fun _ ↦ Complex.log w, continuous_const⟩
  have H_0 : ∀ s, H (0, s) = ⟨_, (f s).exp_ne_zero⟩ := fun s ↦ Subtype.ext (by
    change F (0, s) - c = Complex.exp (Complex.log w)
    rw [F.apply_zero]
    change γ₀ s - c = _
    rw [h₀, Complex.exp_log hw, hx])
  set cov := Complex.isCoveringMap_exp
  set G := cov.liftHomotopy H f H_0
  have hG : ∀ p, Complex.exp (G p) = F p - c := fun p ↦
    congrArg Subtype.val (congr_fun (cov.liftHomotopy_lifts H f H_0) p)
  have hG0 : ∀ s, G (0, s) = Complex.log w := fun s ↦ cov.liftHomotopy_zero H f H_0 s
  have e0 : G (1, 0) = G (0, 0) := cov.const_of_comp (g := fun t ↦ G (t, 0)) (by fun_prop)
    (fun t t' ↦ Subtype.ext (by
      change Complex.exp (G (t, 0)) = Complex.exp (G (t', 0))
      rw [hG, hG, F.source, F.source])) 1 0
  have e1 : G (1, 1) = G (0, 1) := cov.const_of_comp (g := fun t ↦ G (t, 1)) (by fun_prop)
    (fun t t' ↦ Subtype.ext (by
      change Complex.exp (G (t, 1)) = Complex.exp (G (t', 1))
      rw [hG, hG, F.target, F.target])) 1 0
  have hl : (fun s ↦ G (1, s)) = fun s : unitInterval ↦
      Complex.log w + 2 * Real.pi * Complex.I * (s : ℝ) := by
    refine cov.eq_of_comp_eq (by fun_prop) (by fun_prop) (funext fun s ↦ Subtype.ext ?_) 0 ?_
    · change Complex.exp (G (1, s)) =
        Complex.exp (Complex.log w + 2 * Real.pi * Complex.I * (s : ℝ))
      rw [hG, F.apply_one]
      change γ₁ s - c = _
      rw [h₁, Complex.exp_add, Complex.exp_log hw]
      ring
    · rw [e0, hG0]
      simp
  have := congr_fun hl 1
  change G (1, 1) = _ at this
  rw [e1, hG0] at this
  simp at this

/-- The parameter `3/4` of the straight arc is the point `1 - 1/4`. -/
theorem curve_straightArc_three_quarters :
    straightArc.curve (.inl (0 : Fin 1)) (3 / 4) = 1 + ((-(1 / 4) : ℝ) : ℂ) := by
  rw [curve_straightArc ⟨by norm_num, by norm_num⟩]
  push_cast
  norm_num

/-- The parameter `1/4` of the straight arc is the point `0 + 1/4`. -/
theorem curve_straightArc_one_quarter :
    straightArc.curve (.inl (0 : Fin 1)) (1 / 4) = 0 + ((1 / 4 : ℝ) : ℂ) := by
  rw [curve_straightArc ⟨by norm_num, by norm_num⟩, zero_add]

/-- The figure-eight `t ↦ sin(2πt) + i sin(4πt)/2`. -/
noncomputable def eightCurve (t : ℝ) : ℂ :=
  (Real.sin (2 * Real.pi * t) : ℂ) + Complex.I * ((Real.sin (4 * Real.pi * t) / 2 : ℝ) : ℂ)

/-- The velocity of the figure-eight: `2π cos(2πt) + i 2π cos(4πt)`. -/
noncomputable def eightVel (t : ℝ) : ℂ :=
  ((2 * Real.pi * Real.cos (2 * Real.pi * t) : ℝ) : ℂ) +
    Complex.I * ((2 * Real.pi * Real.cos (4 * Real.pi * t) : ℝ) : ℂ)

/-- The figure-eight has velocity `eightVel`. -/
theorem hasDerivAt_eightCurve (t : ℝ) : HasDerivAt eightCurve (eightVel t) t := by
  have h2 := HasDerivAt.ofReal_comp (HasDerivAt.sin (HasDerivAt.const_mul (2 * Real.pi)
    (hasDerivAt_id' t)))
  have h4 := HasDerivAt.ofReal_comp (HasDerivAt.div_const (HasDerivAt.sin
    (HasDerivAt.const_mul (4 * Real.pi) (hasDerivAt_id' t))) 2)
  convert HasDerivAt.add h2 (HasDerivAt.const_mul Complex.I h4) using 1
  all_goals first
    | rfl
    | (simp only [eightVel]; push_cast; ring)

/-- The figure-eight is smooth. -/
theorem contDiff_eightCurve : ContDiff ℝ ∞ eightCurve := by
  have h2 : ContDiff ℝ ∞ fun t : ℝ ↦ Real.sin (2 * Real.pi * t) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have h4 : ContDiff ℝ ∞ fun t : ℝ ↦ Real.sin (4 * Real.pi * t) / 2 :=
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const 2
  exact (Complex.ofRealCLM.contDiff.comp h2).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h4))

/-- The real part of the figure-eight. -/
theorem re_eightCurve (t : ℝ) : (eightCurve t).re = Real.sin (2 * Real.pi * t) := by
  simp only [eightCurve, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im]
  ring

/-- The imaginary part of the figure-eight. -/
theorem im_eightCurve (t : ℝ) : (eightCurve t).im = Real.sin (4 * Real.pi * t) / 2 := by
  simp only [eightCurve, Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_im]
  ring

/-- The velocity of the figure-eight never vanishes: where `cos(2πt) = 0`, `cos(4πt) = -1`. -/
theorem eightVel_ne_zero (t : ℝ) : eightVel t ≠ 0 := by
  intro h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [eightVel, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.zero_re,
    Complex.zero_im] at h1 h2
  have hc : Real.cos (2 * Real.pi * t) = 0 := by
    have := Real.pi_pos
    nlinarith [h1]
  have hc4 : Real.cos (4 * Real.pi * t) = -1 := by
    rw [show 4 * Real.pi * t = 2 * (2 * Real.pi * t) by ring, Real.cos_two_mul, hc]
    norm_num
  rw [hc4] at h2
  have := Real.pi_pos
  nlinarith [h2]

/-- The figure-eight is `1`-periodic. -/
theorem eightCurve_periodic : Function.Periodic eightCurve 1 := by
  intro t
  simp only [eightCurve]
  rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring,
    show 4 * Real.pi * (t + 1) = 4 * Real.pi * t + (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
    Real.sin_add_two_pi, Real.sin_add_nat_mul_two_pi]

/-- `sin(2πs) = 0` for `s ∈ [0, 1)` only at `s = 0` and `s = 1/2`. -/
theorem eq_zero_or_half_of_sin {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1)
    (h : Real.sin (2 * Real.pi * s) = 0) : s = 0 ∨ s = 1 / 2 := by
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
  have hn' : (n : ℝ) = 2 * s :=
    mul_right_cancel₀ Real.pi_ne_zero (by linarith [hn] : (n : ℝ) * Real.pi = 2 * s * Real.pi)
  have h0 : (0 : ℝ) ≤ n := by linarith [hs.1]
  have h2 : (n : ℝ) < 2 := by linarith [hs.2]
  have h0' : 0 ≤ n := by exact_mod_cast h0
  have h2' : n < 2 := by exact_mod_cast h2
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · left
    push_cast at hn'
    linarith
  · right
    push_cast at hn'
    linarith

/-- `exp(2πis)` in terms of `cos(2πs)` and `sin(2πs)`. -/
theorem exp_two_pi_I_eq_cos_add_sin (s : ℝ) : Complex.exp (2 * Real.pi * Complex.I * s) =
    (Real.cos (2 * Real.pi * s) : ℂ) + (Real.sin (2 * Real.pi * s) : ℂ) * Complex.I := by
  rw [show (2 * Real.pi * Complex.I * s : ℂ) = ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- Two parameters in `[0, 1)` with one image on the figure-eight are equal, or both lie over the
crossing (`0` or `1/2`). -/
theorem eightCurve_eq_cases {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1)
    (h : eightCurve s = eightCurve t) :
    s = t ∨ ((s = 0 ∨ s = 1 / 2) ∧ (t = 0 ∨ t = 1 / 2)) := by
  have hre : Real.sin (2 * Real.pi * s) = Real.sin (2 * Real.pi * t) := by
    rw [← re_eightCurve, ← re_eightCurve, h]
  have him : Real.sin (4 * Real.pi * s) = Real.sin (4 * Real.pi * t) := by
    have := congrArg Complex.im h
    rw [im_eightCurve, im_eightCurve] at this
    linarith
  by_cases h0 : Real.sin (2 * Real.pi * s) = 0
  · exact Or.inr ⟨eq_zero_or_half_of_sin hs h0, eq_zero_or_half_of_sin ht (hre ▸ h0)⟩
  · left
    rw [show 4 * Real.pi * s = 2 * (2 * Real.pi * s) by ring,
      show 4 * Real.pi * t = 2 * (2 * Real.pi * t) by ring, Real.sin_two_mul, Real.sin_two_mul,
      ← hre] at him
    have hcos : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * t) := by
      have h2 : (2 : ℝ) * Real.sin (2 * Real.pi * s) ≠ 0 := mul_ne_zero two_ne_zero h0
      exact mul_left_cancel₀ h2 (by linarith [him])
    refine exp_two_pi_I_injOn hs ht ?_
    rw [exp_two_pi_I_eq_cos_add_sin, exp_two_pi_I_eq_cos_add_sin, hcos, hre]

/-- Two points of the one-loop parameter space with the same second coordinate are equal. -/
theorem eq_of_snd_eq_loop (a b : (Fin 0 ⊕ Fin 1) × ℝ) (h : a.2 = b.2) : a = b := by
  obtain ⟨i | i, s⟩ := a
  · exact i.elim0
  obtain ⟨j | j, t⟩ := b
  · exact j.elim0
  obtain rfl := Subsingleton.elim i j
  change s = t at h
  rw [h]

/-- Two interior points of the one-loop parameter space with one image on the figure-eight are
equal, or both lie over the crossing. -/
theorem eightCurve_pair_cases (a b : (Fin 0 ⊕ Fin 1) × ℝ) (ha : a.2 ∈ openDom a.1)
    (hb : b.2 ∈ openDom b.1) (h : eightCurve a.2 = eightCurve b.2) :
    a = b ∨ ((a.2 = 0 ∨ a.2 = 1 / 2) ∧ (b.2 = 0 ∨ b.2 = 1 / 2)) := by
  obtain ⟨i | i, s⟩ := a
  · exact i.elim0
  obtain ⟨j | j, t⟩ := b
  · exact j.elim0
  rcases eightCurve_eq_cases ha hb h with h' | h'
  · exact Or.inl (eq_of_snd_eq_loop _ _ h')
  · exact Or.inr h'

/-- The figure-eight passes through `0` at `0`. -/
theorem eightCurve_zero : eightCurve 0 = 0 := by
  simp [eightCurve]

/-- The figure-eight passes through `0` at `1/2`. -/
theorem eightCurve_half : eightCurve (1 / 2) = 0 := by
  simp only [eightCurve]
  rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring,
    show 4 * Real.pi * (1 / 2) = 2 * Real.pi by ring, Real.sin_pi, Real.sin_two_pi]
  simp

/-- The velocities of the figure-eight at `0` and at `1/2`, the two branches through the
crossing, are independent over `ℝ`. -/
theorem linearIndependent_eightVel {s t : ℝ} (hs : s = 0 ∨ s = 1 / 2) (ht : t = 0 ∨ t = 1 / 2)
    (hst : s ≠ t) : LinearIndependent ℝ ![eightVel s, eightVel t] := by
  have c0 : Real.cos (2 * Real.pi * 0) = 1 := by simp
  have c0' : Real.cos (4 * Real.pi * 0) = 1 := by simp
  have c1 : Real.cos (2 * Real.pi * (1 / 2)) = -1 := by
    rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
  have c1' : Real.cos (4 * Real.pi * (1 / 2)) = 1 := by
    rw [show 4 * Real.pi * (1 / 2) = 2 * Real.pi by ring, Real.cos_two_pi]
  have hπ : (0 : ℝ) < 4 * Real.pi := by positivity
  rw [LinearIndependent.pair_iff]
  intro x y hxy
  have h1 := congrArg Complex.re hxy
  have h2 := congrArg Complex.im hxy
  simp only [eightVel, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.zero_re, Complex.zero_im, smul_eq_mul] at h1 h2
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · exact absurd rfl hst
  · simp only [c0, c0', c1, c1'] at h1 h2
    have hx : x * (4 * Real.pi) = 0 := by linear_combination h1 + h2
    have hy : y * (4 * Real.pi) = 0 := by linear_combination h2 - h1
    exact ⟨(mul_eq_zero.1 hx).resolve_right hπ.ne', (mul_eq_zero.1 hy).resolve_right hπ.ne'⟩
  · simp only [c0, c0', c1, c1'] at h1 h2
    have hx : x * (4 * Real.pi) = 0 := by linear_combination h2 - h1
    have hy : y * (4 * Real.pi) = 0 := by linear_combination h1 + h2
    exact ⟨(mul_eq_zero.1 hx).resolve_right hπ.ne', (mul_eq_zero.1 hy).resolve_right hπ.ne'⟩
  · exact absurd rfl hst

/-- The figure-eight has, at each parameter, the derivative `eightVel` as a manifold map. -/
theorem mfderiv_eightCurve (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) eightCurve t (1 : ℝ) = eightVel t := by
  rw [mfderiv_eq_fderiv, (hasDerivAt_eightCurve t).hasFDerivAt.fderiv]
  change (1 : ℝ) • eightVel t = eightVel t
  exact one_smul ℝ _

/-- The figure-eight `t ↦ sin(2πt) + i sin(4πt)/2` in the plane `ℂ` with no marks, a one-loop
diagram with one crossing, at `0`. -/
noncomputable def figureEight : CurveDiagram 𝓘(ℝ, ℂ) ℂ (∅ : Finset ℂ) where
  nA := 0
  nL := 1
  path _ := eightCurve
  contMDiffOn _ := contDiff_eightCurve.contMDiff.contMDiffOn
  mfderivWithin_ne_zero c s _ := by
    rcases c with i | j
    · exact i.elim0
    change mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) eightCurve univ s ≠ 0
    rw [mfderivWithin_univ]
    intro h
    have := congrArg (fun L ↦ L (1 : ℝ)) h
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) eightCurve s (1 : ℝ) = 0 at this
    rw [mfderiv_eightCurve] at this
    exact eightVel_ne_zero s this
  periodic _ := eightCurve_periodic
  end_mem i := i.elim0
  notMem _ _ _ := by
    simp [ModelWithCorners.Boundaryless.boundary_eq_empty]
  simple a b d ha hb hd hab had := by
    rcases eightCurve_pair_cases a b ha hb hab with h | ⟨h1, h2⟩
    · exact Or.inl h
    rcases eightCurve_pair_cases a d ha hd had with h | ⟨-, h3⟩
    · exact Or.inr (Or.inl h)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
      first
        | exact Or.inl (eq_of_snd_eq_loop a b (h1.trans h2.symm))
        | exact Or.inr (Or.inl (eq_of_snd_eq_loop a d (h1.trans h3.symm)))
        | exact Or.inr (Or.inr (eq_of_snd_eq_loop b d (h2.trans h3.symm)))
  transverse a b ha hb hne hab := by
    rcases eightCurve_pair_cases a b ha hb hab with h | ⟨h1, h2⟩
    · exact absurd h hne
    rw [mfderiv_eightCurve, mfderiv_eightCurve]
    exact linearIndependent_eightVel h1 h2 fun h ↦ hne (eq_of_snd_eq_loop a b h)
  doublePoints_finite := (finite_singleton (0 : ℂ)).subset fun x ⟨a, b, hne, ha, hb, hxa, hxb⟩ ↦ by
    rcases eightCurve_pair_cases a b ha hb (hxa.trans hxb.symm) with h | ⟨h1, -⟩
    · exact absurd h hne
    change eightCurve a.2 = x at hxa
    rw [mem_singleton_iff, ← hxa]
    rcases h1 with h1 | h1 <;> rw [h1]
    · exact eightCurve_zero
    · exact eightCurve_half

/-- The crossing point `0` of the figure-eight is a crossing of the diagram. -/
theorem zero_mem_cross_figureEight : (0 : ℂ) ∈ figureEight.cross :=
  ⟨(.inr (0 : Fin 1), 0), (.inr (0 : Fin 1), 1 / 2), fun h ↦ by norm_num at h,
    ⟨le_rfl, by norm_num⟩, ⟨by norm_num, by norm_num⟩, eightCurve_zero, eightCurve_half⟩

/-- The half of the figure-eight from the parameter `0` to `1/2`, between the two passes through
its crossing: one lobe, a segment. -/
noncomputable def figureEightSeg : figureEight.WeakSegment where
  comp := .inr (0 : Fin 1)
  src := 0
  tgt := 1 / 2
  src_mem := trivial
  tgt_mem := trivial
  src_ne_tgt := by norm_num
  isSegmentEnd_src := Or.inl (by
    change eightCurve 0 ∈ figureEight.cross
    rw [eightCurve_zero]
    exact zero_mem_cross_figureEight)
  isSegmentEnd_tgt := Or.inl (by
    change eightCurve (1 / 2) ∈ figureEight.cross
    rw [eightCurve_half]
    exact zero_mem_cross_figureEight)

/-! ### Simple and taut diagrams on the once-punctured plane

Three one-loop diagrams on the plane with the marked point `1`: the core loop
`s ↦ 1 + exp (2πis)`; the kinked loop `s ↦ exp (2πis) + exp (2πis) ^ 2`, a limaçon round the
marked point with one crossing, at `-1`; and the far loop `s ↦ -1 + exp (2πis) / 2`, a circle
that does not surround the marked point. -/

/-- The core loop of the once-punctured plane is simple and taut. -/
theorem isSimple_isTaut_coreLoop : coreLoop.IsSimple ∧ coreLoop.IsTaut :=
  ⟨⟨cross_coreLoop, not_isTrivialComponent_coreLoop⟩,
    isTaut_of_isSimple ⟨cross_coreLoop, not_isTrivialComponent_coreLoop⟩⟩

/-- The kinked loop has no trivial component and is not simple: it has a crossing. -/
theorem not_isSimple_kinkedLoop :
    (∀ c, ¬ kinkedLoop.IsTrivialComponent c) ∧ ¬ kinkedLoop.IsSimple :=
  ⟨not_isTrivialComponent_kinkedLoop, fun h ↦ by
    have h1 := h.1
    rw [cross_kinkedLoop] at h1
    exact singleton_ne_empty _ h1⟩

/-- The far loop has no crossing and is not simple: its loop is trivial. -/
theorem not_isSimple_farLoop : farLoop.cross = ∅ ∧ ¬ farLoop.IsSimple :=
  ⟨cross_farLoop, fun h ↦ h.2 _ (isTrivialComponent_farLoop (.inr (0 : Fin 1)))⟩

/-- The figure-eight in the plane without marked points is not simple: it has a crossing. -/
theorem not_isSimple_figureEight : ¬ figureEight.IsSimple := fun h ↦ by
  have h0 := zero_mem_cross_figureEight
  rw [h.1] at h0
  exact h0

/-- The kinked loop has no trivial component and is not taut: it has one crossing and is
homotopic to the core loop, which has none. -/
theorem not_isTaut_kinkedLoop :
    (∀ c, ¬ kinkedLoop.IsTrivialComponent c) ∧ ¬ kinkedLoop.IsTaut :=
  ⟨not_isTrivialComponent_kinkedLoop, fun h ↦ by
    have h1 := h.1 coreLoop homotopic_kinkedLoop_coreLoop
    rw [cross_coreLoop, cross_kinkedLoop, ncard_empty, ncard_singleton] at h1
    exact Nat.not_succ_le_zero 0 h1⟩

/-- The far loop has no crossing, so that no diagram has fewer crossings, and is not taut: its
loop is trivial. -/
theorem not_isTaut_farLoop : farLoop.cross = ∅ ∧ ¬ farLoop.IsTaut :=
  ⟨cross_farLoop, fun h ↦ h.2 _ (isTrivialComponent_farLoop (.inr (0 : Fin 1)))⟩

/-! ### Weak segments of the kinked loop and of the kinked arc

The kinked loop of the once-punctured plane has one crossing, `-1`, and lies over it at the
parameters `1 / 3` and `2 / 3` of each period. The kinked arc is the same curve run once, from
the marked point `2` back to it: its parameters `0` and `1` are the two boundary points of `X`,
and it lies over the crossing at `1 / 3` and `2 / 3`. -/

/-- Both ends of a weak segment of the kinked loop lie over its crossing: a loop has no
boundary point. -/
theorem path_weakSegment_kinkedLoop (σ : kinkedLoop.WeakSegment) :
    kinkedLoop.path σ.comp σ.src = -1 ∧ kinkedLoop.path σ.comp σ.tgt = -1 := by
  have h : ∀ s, kinkedLoop.IsSegmentEnd σ.comp s → kinkedLoop.path σ.comp s = -1 := by
    rintro s (hs | hs)
    · rwa [cross_kinkedLoop] at hs
    · rcases hσ : σ.comp with i | j
      · exact i.elim0
      · rw [hσ] at hs
        exact absurd hs.1 (by simp)
  exact ⟨h _ σ.isSegmentEnd_src, h _ σ.isSegmentEnd_tgt⟩

/-- The inner loop of the limaçon, from the crossing back to the crossing, is a weak segment of
the kinked loop, and it is a segment. -/
theorem exists_weakSegment_kinkedLoop_isSegment :
    ∃ σ : kinkedLoop.WeakSegment, σ.src = 1 / 3 ∧ σ.tgt = 2 / 3 ∧ σ.IsSegment := by
  refine ⟨⟨.inr (0 : Fin 1), 1 / 3, 2 / 3, mem_univ _, mem_univ _, by norm_num, .inl ?_, .inl ?_⟩,
    rfl, rfl, .inr ?_⟩
  · rw [cross_kinkedLoop]
    exact exp_add_exp_sq_one_third
  · rw [cross_kinkedLoop]
    exact exp_add_exp_sq_two_thirds
  · change |(2 / 3 : ℝ) - 1 / 3| < 1
    rw [abs_of_nonneg (by norm_num)]
    norm_num

/-- A weak segment may run round a loop more than once: for each `n ≥ 1` the kinked loop has a
weak segment from the parameter `1 / 3` to the parameter `1 / 3 + n`, that is `n` times round
from the crossing back to it, and this is not a segment. -/
theorem exists_weakSegment_kinkedLoop_not_isSegment (n : ℕ) (hn : n ≠ 0) :
    ∃ σ : kinkedLoop.WeakSegment, σ.src = 1 / 3 ∧ σ.tgt = 1 / 3 + n ∧ ¬ σ.IsSegment := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  refine ⟨⟨.inr (0 : Fin 1), 1 / 3, 1 / 3 + n, mem_univ _, mem_univ _, by linarith, .inl ?_,
    .inl ?_⟩, rfl, rfl, ?_⟩
  · rw [cross_kinkedLoop]
    exact exp_add_exp_sq_one_third
  · rw [cross_kinkedLoop]
    have h := (kinkedLoop.periodic (0 : Fin 1)).nat_mul n (1 / 3)
    rw [mul_one] at h
    exact h.trans exp_add_exp_sq_one_third
  · rintro (h | h)
    · exact Bool.false_ne_true h
    · change |(1 / 3 + n : ℝ) - 1 / 3| < 1 at h
      rw [add_sub_cancel_left, abs_of_nonneg (by linarith)] at h
      linarith

/-- The ends of a weak segment of the kinked arc are among the four parameters `0`, `1 / 3`,
`2 / 3` and `1`: the two boundary points of `X` and the two points over the crossing. -/
theorem mem_weakSegment_kinkedArc (σ : kinkedArc.WeakSegment) :
    σ.src ∈ ({0, 1 / 3, 2 / 3, 1} : Set ℝ) ∧ σ.tgt ∈ ({0, 1 / 3, 2 / 3, 1} : Set ℝ) := by
  have h : ∀ s ∈ dom σ.comp, kinkedArc.IsSegmentEnd σ.comp s →
      s ∈ ({0, 1 / 3, 2 / 3, 1} : Set ℝ) := by
    rintro s hs (h | h)
    · have hs' : s ∈ Icc (0 : ℝ) 1 := by
        rcases hσ : σ.comp with i | j
        · rwa [hσ] at hs
        · exact j.elim0
      rw [cross_kinkedArc, mem_singleton_iff, path_kinkedArc_eq_neg_one_iff _ hs'] at h
      rcases h with rfl | rfl <;> simp
    · rcases h.2 with rfl | rfl <;> simp
  exact ⟨h _ σ.src_mem σ.isSegmentEnd_src, h _ σ.tgt_mem σ.isSegmentEnd_tgt⟩

/-- Any two distinct ones of the four parameters `0`, `1 / 3`, `2 / 3` and `1` are the start and
the end of a weak segment of the kinked arc. -/
theorem exists_weakSegment_kinkedArc {a b : ℝ} (ha : a ∈ ({0, 1 / 3, 2 / 3, 1} : Set ℝ))
    (hb : b ∈ ({0, 1 / 3, 2 / 3, 1} : Set ℝ)) (hab : a ≠ b) :
    ∃ σ : kinkedArc.WeakSegment, σ.src = a ∧ σ.tgt = b := by
  have h : ∀ s ∈ ({0, 1 / 3, 2 / 3, 1} : Set ℝ), s ∈ Icc (0 : ℝ) 1 ∧
      kinkedArc.IsSegmentEnd (.inl (0 : Fin 1)) s := by
    rintro s (rfl | rfl | rfl | rfl)
    · exact ⟨⟨le_rfl, zero_le_one⟩, .inr ⟨rfl, .inl rfl⟩⟩
    · refine ⟨⟨by norm_num, by norm_num⟩, .inl ?_⟩
      rw [cross_kinkedArc]
      exact exp_add_exp_sq_one_third
    · refine ⟨⟨by norm_num, by norm_num⟩, .inl ?_⟩
      rw [cross_kinkedArc]
      exact exp_add_exp_sq_two_thirds
    · exact ⟨⟨zero_le_one, le_rfl⟩, .inr ⟨rfl, .inr rfl⟩⟩
  exact ⟨⟨.inl (0 : Fin 1), a, b, (h a ha).1, (h b hb).1, hab, (h a ha).2, (h b hb).2⟩, rfl, rfl⟩

/-- The kinked arc has twelve weak segments: the ordered pairs of distinct points among the two
boundary points of `X` and the two points over the crossing. -/
theorem card_weakSegment_kinkedArc : Nat.card kinkedArc.WeakSegment = 12 := by
  classical
  have hinj : Function.Injective fun σ : kinkedArc.WeakSegment ↦ (σ.src, σ.tgt) := by
    rintro ⟨c, s, t, h1, h2, h3, h4, h5⟩ ⟨c', s', t', h1', h2', h3', h4', h5'⟩ h
    have hc : c = c' := by
      rcases c with i | j
      · rcases c' with i' | j'
        · rw [Subsingleton.elim (α := Fin 1) i i']
        · exact j'.elim0
      · exact j.elim0
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    subst hc
    rfl
  have hrange : range (fun σ : kinkedArc.WeakSegment ↦ (σ.src, σ.tgt)) =
      ↑(({0, 1 / 3, 2 / 3, 1} : Finset ℝ).offDiag) := by
    ext ⟨a, b⟩
    simp only [mem_range, Prod.mk.injEq, Finset.coe_offDiag, Finset.coe_insert,
      Finset.coe_singleton, mem_offDiag]
    constructor
    · rintro ⟨σ, rfl, rfl⟩
      exact ⟨(mem_weakSegment_kinkedArc σ).1, (mem_weakSegment_kinkedArc σ).2, σ.src_ne_tgt⟩
    · rintro ⟨ha, hb, hab⟩
      exact exists_weakSegment_kinkedArc ha hb hab
  rw [Nat.card_congr (Equiv.ofInjective _ hinj), hrange, Nat.card_coe_set_eq,
    ncard_coe_finset, Finset.offDiag_card]
  have h4 : ({0, 1 / 3, 2 / 3, 1} : Finset ℝ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by norm_num), Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]
  rw [h4]

end CurveDiagram

namespace FundamentalGroup

open unitInterval

variable {X : Type*} [TopologicalSpace X]

/-- Changing the connecting path by a loop `γ` at the basepoint conjugates the holonomy: the
class of `(γ · δ) · L · (γ · δ)⁻¹` is that of `γ · (δ · L · δ⁻¹) · γ⁻¹`. -/
theorem holonomy_trans {x y : X} (γ : Path x x) (δ : Path x y) (L : Path y y) :
    holonomy (γ.trans δ) L =
      fromPath (((Path.Homotopic.Quotient.mk γ).trans (toPath (holonomy δ L))).trans
        (Path.Homotopic.Quotient.mk γ).symm) := by
  refine Path.Homotopic.Quotient.eq.2 ?_
  have h1 : ((γ.trans δ).trans (L.trans (γ.trans δ).symm)).Homotopic
      (γ.trans (δ.trans (L.trans (δ.symm.trans γ.symm)))) := by
    rw [Path.trans_symm]
    exact ⟨Path.Homotopy.transAssoc γ δ _⟩
  have h2 : ((γ.trans (δ.trans (L.trans δ.symm))).trans γ.symm).Homotopic
      (γ.trans (δ.trans (L.trans (δ.symm.trans γ.symm)))) :=
    (Path.Homotopic.trans_assoc γ _ γ.symm).trans
      (Path.Homotopic.hcomp (Path.Homotopic.refl γ)
        ((Path.Homotopic.trans_assoc δ _ γ.symm).trans
          (Path.Homotopic.hcomp (Path.Homotopic.refl δ)
            (Path.Homotopic.trans_assoc L δ.symm γ.symm))))
  exact h1.trans h2.symm

/-- The loop once around the circle `ℝ / ℤ`, based at `0`. -/
def addCircleLoop : Path (0 : AddCircle (1 : ℝ)) 0 where
  toFun t := ((t : ℝ) : AddCircle (1 : ℝ))
  continuous_toFun := (AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val
  source' := by simp
  target' := by simp [AddCircle.coe_period]

/-- The loop once around the circle is not null-homotopic: its lift to the line through the
covering `ℝ → ℝ / ℤ` runs from `0` to `1`, while the constant loop lifts to a constant path. -/
theorem not_homotopic_addCircleLoop_refl :
    ¬ Path.Homotopic addCircleLoop (Path.refl (0 : AddCircle (1 : ℝ))) := by
  rintro ⟨H⟩
  have cov : IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) := AddCircle.isCoveringMap_coe 1
  have h0 : addCircleLoop.toContinuousMap 0 = ((0 : ℝ) : AddCircle (1 : ℝ)) := by simp
  have h1 : (Path.refl (0 : AddCircle (1 : ℝ))).toContinuousMap 0 =
      ((0 : ℝ) : AddCircle (1 : ℝ)) := by simp
  have h := cov.liftPath_apply_one_eq_of_homotopicRel (γ₀ := addCircleLoop.toContinuousMap)
    (γ₁ := (Path.refl (0 : AddCircle (1 : ℝ))).toContinuousMap) ⟨H⟩ (0 : ℝ) h0 h1
  have e0 : cov.liftPath addCircleLoop.toContinuousMap 0 h0 =
      ⟨fun t : I => (t : ℝ), continuous_subtype_val⟩ :=
    ((cov.eq_liftPath_iff' (γ := addCircleLoop.toContinuousMap) (e := (0 : ℝ)) (γ_0 := h0)).mpr
      ⟨funext fun t => rfl, by simp⟩).symm
  have e1 : cov.liftPath (Path.refl (0 : AddCircle (1 : ℝ))).toContinuousMap 0 h1 =
      ContinuousMap.const I (0 : ℝ) :=
    ((cov.eq_liftPath_iff' (γ := (Path.refl (0 : AddCircle (1 : ℝ))).toContinuousMap)
      (e := (0 : ℝ)) (γ_0 := h1)).mpr ⟨funext fun t => by simp, rfl⟩).symm
  rw [e0, e1] at h
  simp at h

/-- The loop once around the cylinder `(ℝ / ℤ) × ℝ` at height `0`. -/
def cylinderLoop : Path ((0, 0) : AddCircle (1 : ℝ) × ℝ) (0, 0) :=
  addCircleLoop.prod (Path.refl 0)

/-- The loop around the cylinder is not null-homotopic: a null-homotopy would project to one of
the loop around the circle. -/
theorem not_homotopic_cylinderLoop_refl :
    ¬ Path.Homotopic cylinderLoop (Path.refl ((0, 0) : AddCircle (1 : ℝ) × ℝ)) := fun h =>
  not_homotopic_addCircleLoop_refl (h.map ⟨Prod.fst, continuous_fst⟩)

/-- Example: on the cylinder `(ℝ / ℤ) × ℝ`, a surface without marked points, the holonomy of the
loop around the cylinder is non-trivial for every basepoint `x` and every connecting path `δ`. -/
theorem holonomy_cylinderLoop_ne_one {x : AddCircle (1 : ℝ) × ℝ} (δ : Path x (0, 0)) :
    holonomy δ cylinderLoop ≠ 1 := by
  rw [holonomy_eq_fundamentalGroupMulEquivOfPath, Ne, MulEquiv.map_eq_one_iff]
  exact fun h => not_homotopic_cylinderLoop_refl (Path.Homotopic.Quotient.eq.1 h)

/-- On the circle itself, with the constant connecting path, the holonomy of the loop once
around is non-trivial. -/
theorem holonomy_addCircleLoop_ne_one : holonomy (Path.refl 0) addCircleLoop ≠ 1 := by
  rw [holonomy_refl_left]
  exact fun h => not_homotopic_addCircleLoop_refl (Path.Homotopic.Quotient.eq.1 h)

end FundamentalGroup
