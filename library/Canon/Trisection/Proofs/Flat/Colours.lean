/-
The loose system of the surface of handles seen from above.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.SameRange
import Canon.Trisection.Proofs.Flat.Shift
import Canon.Trisection.Proofs.Loose.Basic

/-!
# The three colours

The first colour holds the meridians of all handles, the second one the rims of the dual handles,
each based where it crosses its meridian, and parallels close to the meridians of the dotted
handles, the third one the curves read from above.  They form a loose system.

## Main definitions

* `HandleCalculus.Flat.revRim`: the rim from its lowest point against its direction.
* `HandleCalculus.Flat.secondCurve`, `HandleCalculus.Flat.systemCurve`: the curves.

## Main results

* `HandleCalculus.Flat.isLooseSystem_systemCurve`: they form a loose system.
* `HandleCalculus.Flat.crossing_cases`: their crossings.
-/

open Set Function
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus.Flat

open Canon Canon.SurgeryDiagram
open Canon.RegularFunction (incl unitLoop)
open Canon.Link (planeCross)

variable {n : ℕ} (w : BraidWord (n + 1)) (k : Fin (codeWord w).length)

/-- The rim from its lowest point against its direction. -/
def revRim : SimpleClosedCurve (𝓡 2) (surfaceFunction w).ZeroSet :=
  (surfaceFunction w).curveOfSpace (fun t => incl ((handledSphere w).rim k (3 / 4 - t)))
    (((RegularFunction.contMDiff_incl.comp
      ((handledSphere w).rim k).contMDiff_toFun).contDiff).comp (contDiff_const.sub contDiff_id))
    (fun t => congrArg incl (by
      show (handledSphere w).rim k (3 / 4 - (t + 1)) = _
      rw [show (3 : ℝ) / 4 - (t + 1) = 3 / 4 - t - 1 by ring]
      exact ((handledSphere w).rim k).periodic.sub_eq _))
    (fun s t h => by
      obtain ⟨z, hz⟩ := ((handledSphere w).rim k).injective_mod _ _
        (RegularFunction.isEmbedding_incl.injective h)
      exact ⟨-z, by push_cast; linarith⟩)
    (fun t h => by
      rw [deriv_comp_const_sub (f := fun u => incl ((handledSphere w).rim k u)),
        neg_eq_zero, ← RegularFunction.differential_incl_velocity] at h
      exact ((handledSphere w).rim k).immersion _
        (RegularFunction.injective_differential_incl _ (h.trans (map_zero _).symm)))
    fun t => RegularFunction.toFun_incl _

theorem revRim_apply (t : ℝ) : revRim w k t = (handledSphere w).rim k (3 / 4 - t) :=
  Subtype.ext rfl

theorem range_revRim : (revRim w k).range = ((handledSphere w).rim k).range := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨3 / 4 - t, (revRim_apply w k t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨3 / 4 - t, by rw [show revRim w k _ = _ from revRim_apply w k _, sub_sub_cancel]⟩

variable {p q g : ℕ} (σ : Fin (p + q) → Fin (codeWord w).length) {δ : ℝ} (hδ : |δ| ≤ 1 / 8)
  (γ : Fin g → SimpleClosedCurve (𝓡 2) (surfaceFunction w).ZeroSet)

/-- The curves of the second colour: a rim at a dual handle, a parallel at a dotted one. -/
def secondCurve (i : Fin (p + q)) : SimpleClosedCurve (𝓡 2) (surfaceFunction w).ZeroSet :=
  Fin.addCases (fun j => revRim w (σ (dualHandle j)))
    (fun j => parallel w (σ (dottedHandle j)) (abs_lt_half hδ)) i

theorem secondCurve_dual (i : Fin p) :
    secondCurve w σ hδ (dualHandle i) = revRim w (σ (dualHandle i)) :=
  Fin.addCases_left _

theorem secondCurve_dotted (i : Fin q) :
    secondCurve w σ hδ (dottedHandle i) = parallel w (σ (dottedHandle i)) (abs_lt_half hδ) :=
  Fin.addCases_right _

/-- The colours of the system. -/
def systemColour (p q g : ℕ) : (Fin (p + q) ⊕ Fin (p + q)) ⊕ Fin g → Fin 3 :=
  Sum.elim (Sum.elim (fun _ => 0) fun _ => 1) fun _ => 2

/-- The curves of the system. -/
def systemCurve : (Fin (p + q) ⊕ Fin (p + q)) ⊕ Fin g →
    SimpleClosedCurve (𝓡 2) (surfaceFunction w).ZeroSet :=
  Sum.elim (Sum.elim (fun i => (handledSphere w).meridian (σ i)) (secondCurve w σ hδ)) γ

variable {w σ hδ γ}

theorem incl_secondCurve_mem (i : Fin (p + q)) (t : ℝ) :
    incl (secondCurve w σ hδ i t) ∈ (handledSphere w).handle (σ i) '' handleBox := by
  induction i using Fin.addCases with
  | left i =>
    rw [secondCurve_dual, revRim_apply]
    exact (handledSphere w).incl_rim_mem _ _
  | right i =>
    rw [secondCurve_dotted]
    exact ⟨_, handleCore_subset (parallelPoint_mem_core (abs_lt_half hδ) t), rfl⟩

theorem disjoint_secondCurve (hσ : Injective σ) {i i' : Fin (p + q)} (h : i ≠ i') :
    Disjoint (secondCurve w σ hδ i).range (secondCurve w σ hδ i').range :=
  (handledSphere w).disjoint_of_ne (hσ.ne h) (incl_secondCurve_mem i) (incl_secondCurve_mem i')

theorem disjoint_meridian_secondCurve (hσ : Injective σ) {i i' : Fin (p + q)} (h : i ≠ i') :
    Disjoint ((handledSphere w).meridian (σ i)).range (secondCurve w σ hδ i').range :=
  (handledSphere w).disjoint_of_ne (hσ.ne h) ((handledSphere w).incl_meridian_mem _)
    (incl_secondCurve_mem i')

/-- A parallel at a positive distance does not meet the meridian. -/
theorem disjoint_meridian_parallel (h0 : δ ≠ 0) (k : Fin (codeWord w).length) :
    Disjoint ((handledSphere w).meridian k).range (parallel w k (abs_lt_half hδ)).range := by
  refine disjoint_left.2 ?_
  rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
  have e := (handledSphere w).injOn_handle k
    (handleCore_subset (parallelPoint_mem_core (abs_lt_half hδ) b))
    (handleCore_subset (meridianDisc_mem_core (RegularFunction.norm_unitLoop a).le))
    (congrArg incl hb)
  exact h0 (congrArg (fun x : ℝ × ℝ × ℝ => x.1) e)

/-- Of the second colour only the rim of a dual handle meets its meridian, at the start. -/
theorem meridian_inter_secondCurve (hσ : Injective σ) (h0 : δ ≠ 0) {i i' : Fin (p + q)}
    {z : (surfaceFunction w).ZeroSet} (hz : z ∈ ((handledSphere w).meridian (σ i)).range)
    (hz' : z ∈ (secondCurve w σ hδ i').range) :
    ∃ j : Fin p, i = dualHandle j ∧ i' = dualHandle j ∧
      z = (handledSphere w).meridian (σ i) 0 := by
  obtain rfl : i = i' := by_contra fun h =>
    disjoint_left.1 (disjoint_meridian_secondCurve hσ h) hz hz'
  induction i using Fin.addCases with
  | left j =>
    refine ⟨j, rfl, rfl, ?_⟩
    rw [secondCurve_dual, range_revRim] at hz'
    obtain ⟨a, ha⟩ := ncard_eq_one.1 ((handledSphere w).meetsOnce_meridian_rim
      (σ (dualHandle j))).2
    have hm : (handledSphere w).meridian (σ (dualHandle j)) 0 ∈
        ((handledSphere w).meridian (σ (dualHandle j))).range ∩
          ((handledSphere w).rim (σ (dualHandle j))).range := by
      refine ⟨mem_range_self 0, (handledSphere w).mem_range_rim_iff.2 ⟨-Complex.I, by simp, ?_⟩⟩
      rw [(handledSphere w).incl_meridian, show unitLoop 0 = 1 by simp [unitLoop]]
      exact congrArg _ ((meridianDisc_eq_rimDisc_iff (by simp) (by simp)).2 ⟨rfl, rfl⟩).symm
    have hz2 : z ∈ ((handledSphere w).meridian (σ (dualHandle j))).range ∩
        ((handledSphere w).rim (σ (dualHandle j))).range := ⟨hz, hz'⟩
    rw [ha, mem_singleton_iff] at hm hz2
    exact hz2.trans hm.symm
  | right j =>
    rw [secondCurve_dotted] at hz'
    exact absurd hz' (disjoint_left.1 (disjoint_meridian_parallel (hδ := hδ) h0 _) hz)

variable {hσ : Injective σ} {hγ : Pairwise fun i j => Disjoint (γ i).range (γ j).range}
  {F : HandleForm p q g} {place : F.Meet → Fin g × ℝ} {η : ℝ}
  {shift : (Σ i, Fin (F.r i)) → ℝ}

/-- Coordinates across one another give transverse curves. -/
theorem span_velocity_eq_top_of_coord {i : Fin (p + q)}
    {a b : SimpleClosedCurve (𝓡 2) (surfaceFunction w).ZeroSet} {t s : ℝ} (he : a t = b s)
    (hm : incl (a t) ∈ (charts w σ hσ).over i 2)
    (hc : planeCross (deriv (fun u => (charts w σ hσ).coord i (incl (a u))) t)
      (deriv (fun u => (charts w σ hσ).coord i (incl (b u))) s) ≠ 0) :
    Submodule.span ℝ {a.velocity t, b.velocity s} = ⊤ := by
  obtain ⟨D, hD, hD'⟩ := cross_eq_mul he hm
  refine RegularFunction.span_velocity_eq_top he ?_
  have hne := mul_ne_zero hD.ne' hc
  rw [← hD', (hasDerivAt_curveShadow (hasDerivAt_incl_curve a t)).deriv,
    (hasDerivAt_curveShadow (hasDerivAt_incl_curve b s)).deriv] at hne
  refine LinearIndependent.pair_iff.2 fun x y h => ?_
  have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at e0 e1
  simp only [planeCross] at hne
  constructor
  · refine (mul_eq_zero.1 ?_).resolve_right hne
    linear_combination deriv (fun u => incl (b u)) s 1 * e0 -
      deriv (fun u => incl (b u)) s 0 * e1
  · refine (mul_eq_zero.1 ?_).resolve_right hne
    linear_combination deriv (fun u => incl (a u)) t 0 * e1 -
      deriv (fun u => incl (a u)) t 1 * e0

/-- The parallel runs against the first coordinate. -/
theorem deriv_coord_parallel (i : Fin (p + q)) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hy : parallelLevel δ t < 3 / 8) :
    (deriv (fun u => (charts w σ hσ).coord i
      (incl (parallel w (σ i) (abs_lt_half hδ) u))) t).1 < 0 ∧
    (deriv (fun u => (charts w σ hσ).coord i
      (incl (parallel w (σ i) (abs_lt_half hδ) u))) t).2 = 0 := by
  refine ⟨?_, deriv_snd_eq_zero (a := 8 / 5 * δ) (fun u => by rw [coord_parallel hδ]) t⟩
  have hP : ContDiff ℝ ∞ (parallelPoint δ) :=
    contDiff_parallelPoint contDiff_const contDiff_id fun _ => abs_lt_half hδ
  have h := ((hasDerivAt_components (hP.differentiable (by simp) t).hasDerivAt).2.1.const_mul
    (-4 : ℝ)).prodMk (hasDerivAt_const t (8 / 5 * δ))
  rw [show (fun u => (charts w σ hσ).coord i (incl (parallel w (σ i) (abs_lt_half hδ) u))) =
    fun u => (-4 * (parallelPoint δ u).2.1, 8 / 5 * δ) from funext (coord_parallel hδ), h.deriv]
  exact mul_neg_of_neg_of_pos (by norm_num) (deriv_parallelPoint_pos (abs_lt_half hδ) ht hy)

variable (hR : IsPlumbedReading (charts w σ hσ) (curvesLink γ hγ) F place)
  (hvis : ∀ j, (γ j).range ⊆ visibleSet w) (hS : IsShift hσ γ F place δ η shift)

include hvis in
theorem isVisible_curve (j : Fin g) (t : ℝ) : IsVisible w (incl (γ j t)) := hvis j ⟨t, rfl⟩

include hS hvis in
/-- A crossing with a parallel is on it. -/
theorem shift_mem_range (v : Σ i, Fin (F.r i)) :
    ∃ t ∈ Ioo (0 : ℝ) 1, parallel w (σ (dottedHandle v.1)) (abs_lt_half hS.abs_le) t =
      γ (place (.inr v)).1 (shift v) ∧ parallelLevel δ t < 3 / 8 :=
  exists_parallel_eq (isVisible_curve hvis _ _) hS.abs_le (hS.mem v).1 (hS.mem v).2.1
    (hS.mem v).2.2

theorem mem_over_two {i : Fin (p + q)} {x : EuclideanSpace ℝ (Fin 3)}
    (h : x ∈ (charts w σ hσ).over i 1) : x ∈ (charts w σ hσ).over i 2 :=
  image_mono (s := closedSquare 1) (t := closedSquare 2) (fun z hz =>
    ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩) h

include hS hvis in
/-- The curves cross the parallels. -/
theorem isTransverse_parallel (i : Fin q) (j : Fin g) :
    (parallel w (σ (dottedHandle i)) (abs_lt_half hS.abs_le)).IsTransverse (γ j) := by
  intro s t he
  obtain ⟨l, hj, m, rfl⟩ := hS.complete j t i ⟨s, he⟩
  obtain ⟨a, ha, hae, hy⟩ := shift_mem_range hvis hS ⟨i, l⟩
  have hper : γ j (shift ⟨i, l⟩ + m) = γ j (shift ⟨i, l⟩) := by
    simpa only [mul_one] using (γ j).periodic.int_mul m (shift ⟨i, l⟩)
  rw [hj] at hae
  obtain ⟨z, rfl⟩ := (parallel w _ _).injective_mod a s (hae.trans (hper.symm.trans he.symm))
  rw [SimpleClosedCurve.velocity_add_int, SimpleClosedCurve.velocity_add_int]
  obtain ⟨h1, h2⟩ := deriv_coord_parallel (hσ := hσ) (hδ := hS.abs_le) (dottedHandle i) ha hy
  refine span_velocity_eq_top_of_coord (hσ := hσ) (i := dottedHandle i) hae (hae ▸ ?_) ?_
  · have := (hS.mem ⟨i, l⟩).1
    rw [hj] at this
    exact mem_over_two this
  · have := hS.deriv_ne ⟨i, l⟩
    rw [hj] at this
    rw [planeCross, h2, zero_mul, sub_zero]
    exact mul_ne_zero h1.ne this

include hvis in
/-- What is seen is on no two of the arcs. -/
theorem notMem_of_mem_meridian {i : Fin (p + q)} {j : Fin g} {z : (surfaceFunction w).ZeroSet}
    (hz : z ∈ ((handledSphere w).meridian (σ i)).range) (hzj : z ∈ (γ j).range)
    (i' : Fin (p + q)) (hσ : Injective σ) : z ∉ ((handledSphere w).rim (σ i')).range := fun h =>
  notMem_betaArc_of_mem_alphaArc ((mem_alphaArc_iff (hσ := hσ) (hvis j hzj)).2 hz)
    ((mem_betaArc_iff (hσ := hσ) (hvis j hzj)).2 h)

include hS hvis in
/-- The curves form a loose system. -/
theorem isLooseSystem_systemCurve (hA : ∀ i j, ((handledSphere w).meridian (σ i)).IsTransverse
      (γ j)) (hB : ∀ i j, ((handledSphere w).rim (σ i)).IsTransverse (γ j))
    (hγ : Pairwise fun i j => Disjoint (γ i).range (γ j).range) :
    IsLooseSystem (systemColour p q g) (systemCurve w σ hS.abs_le γ) := by
  have h01 : ∀ i i', ((handledSphere w).meridian (σ i)).IsTransverse
      (secondCurve w σ hS.abs_le i') := fun i i' s t he => by
    obtain ⟨j, rfl, rfl, -⟩ := meridian_inter_secondCurve hσ hS.pos.ne' ⟨s, rfl⟩ ⟨t, he.symm⟩
    exact ((handledSphere w).meetsOnce_meridian_rim _).1.of_range_eq rfl
      (by rw [secondCurve_dual, range_revRim]) s t he
  have h12 : ∀ i j, (secondCurve w σ hS.abs_le i).IsTransverse (γ j) := fun i j => by
    induction i using Fin.addCases with
    | left i => rw [secondCurve_dual]; exact (hB _ j).of_range_eq (range_revRim ..) rfl
    | right i => rw [secondCurve_dotted]; exact isTransverse_parallel hvis hS i j
  have symm : ∀ {a b : SimpleClosedCurve (𝓡 2) (surfaceFunction w).ZeroSet},
      a.IsTransverse b → b.IsTransverse a := fun h s t e => by
    rw [Set.pair_comm]
    exact h t s e.symm
  refine ⟨?_, ?_, ?_⟩
  · rintro ((i | i) | j) ((i' | i') | j') hc hne <;>
      simp only [systemColour, Sum.elim_inl, Sum.elim_inr] at hc <;>
      first
        | exact absurd hc (by decide)
        | skip
    · exact (handledSphere w).disjoint_of_ne (hσ.ne fun e => hne (by rw [e]))
        ((handledSphere w).incl_meridian_mem _) ((handledSphere w).incl_meridian_mem _)
    · exact disjoint_secondCurve (hδ := hS.abs_le) hσ fun e => hne (by rw [e])
    · exact hγ fun e => hne (by rw [e])
  · rintro ((i | i) | j) ((i' | i') | j') hne <;>
      simp only [systemColour, Sum.elim_inl, Sum.elim_inr] at hne <;>
      first
        | exact absurd rfl hne
        | exact h01 _ _
        | exact symm (h01 _ _)
        | exact hA _ _
        | exact symm (hA _ _)
        | exact h12 _ _
        | exact symm (h12 _ _)
  · have key : ∀ i i' j z, z ∈ ((handledSphere w).meridian (σ i)).range →
        z ∈ (secondCurve w σ hS.abs_le i').range → z ∉ (γ j).range := fun i i' j z hz hz' hzj => by
      obtain ⟨l, rfl, rfl, -⟩ := meridian_inter_secondCurve hσ hS.pos.ne' hz hz'
      rw [secondCurve_dual, range_revRim] at hz'
      exact notMem_of_mem_meridian hvis hz hzj _ hσ hz'
    rintro ((i | i) | j) ((i' | i') | j') ((i'' | i'') | j'') h h' h'' z hz hz' hz'' <;>
      simp only [systemColour, Sum.elim_inl, Sum.elim_inr] at h h' h'' <;>
      first
        | exact absurd rfl h
        | exact absurd rfl h'
        | exact absurd rfl h''
        | exact key _ _ _ z hz hz' hz''
        | exact key _ _ _ z hz' hz'' hz
        | exact key _ _ _ z hz'' hz hz'
        | exact key _ _ _ z hz hz'' hz'
        | exact key _ _ _ z hz' hz hz''
        | exact key _ _ _ z hz'' hz' hz

include hS hR hvis in
/-- The crossings of the system. -/
theorem crossing_cases {i i' : (Fin (p + q) ⊕ Fin (p + q)) ⊕ Fin g}
    {z : (surfaceFunction w).ZeroSet} (hc : systemColour p q g i ≠ systemColour p q g i')
    (hz : z ∈ (systemCurve w σ hS.abs_le γ i).range)
    (hz' : z ∈ (systemCurve w σ hS.abs_le γ i').range) :
    (∃ j : Fin p, z = (handledSphere w).meridian (σ (dualHandle j)) 0) ∨
      (∃ x, z = γ (place x).1 (place x).2) ∨ ∃ v, z = γ (place (.inr v)).1 (shift v) := by
  have hfr : ∀ j t, γ j (Int.fract t) = γ j t := fun j t => by
    simpa only [Int.fract, mul_one] using (γ j).periodic.sub_int_mul_eq ⌊t⌋ (x := t)
  have hread : ∀ j t, ((∃ k, incl (γ j (Int.fract t)) ∈ (charts w σ hσ).alphaArc k) ∨
      ∃ k : Fin p, incl (γ j (Int.fract t)) ∈ (charts w σ hσ).betaArc (dualHandle k)) →
      ∃ x, γ j t = γ (place x).1 (place x).2 := fun j t h => by
    obtain ⟨x, hx⟩ := (hR.exists_iff j _ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩).2 h
    exact ⟨x, by rw [hx, hfr]⟩
  have h02 : ∀ k j, z ∈ ((handledSphere w).meridian (σ k)).range → z ∈ (γ j).range →
      ∃ x, z = γ (place x).1 (place x).2 := by
    rintro k j hk ⟨t, rfl⟩
    refine hread j t (.inl ⟨k, ?_⟩)
    rw [hfr]
    exact (mem_alphaArc_iff (isVisible_curve hvis j t)).2 hk
  have h12 : ∀ k j, z ∈ (secondCurve w σ hS.abs_le k).range → z ∈ (γ j).range →
      (∃ x, z = γ (place x).1 (place x).2) ∨ ∃ v, z = γ (place (.inr v)).1 (shift v) := by
    rintro k j hk ⟨t, rfl⟩
    induction k using Fin.addCases with
    | left k =>
      refine .inl (hread j t (.inr ⟨k, ?_⟩))
      rw [secondCurve_dual, range_revRim] at hk
      rw [hfr]
      exact (mem_betaArc_iff (isVisible_curve hvis j t)).2 hk
    | right k =>
      rw [secondCurve_dotted] at hk
      obtain ⟨l, hj, m, rfl⟩ := hS.complete j t k hk
      refine .inr ⟨⟨k, l⟩, ?_⟩
      rw [hj]
      simpa only [mul_one] using (γ j).periodic.int_mul m (shift ⟨k, l⟩)
  have h01 : ∀ k k', z ∈ ((handledSphere w).meridian (σ k)).range →
      z ∈ (secondCurve w σ hS.abs_le k').range →
      ∃ j : Fin p, z = (handledSphere w).meridian (σ (dualHandle j)) 0 := fun k k' hk hk' => by
    obtain ⟨j, rfl, -, e⟩ := meridian_inter_secondCurve hσ hS.pos.ne' hk hk'
    exact ⟨j, e⟩
  rcases i with (i | i) | i <;> rcases i' with (i' | i') | i'
  · exact absurd rfl hc
  · exact .inl (h01 _ _ hz hz')
  · exact .inr (.inl (h02 _ _ hz hz'))
  · exact .inl (h01 _ _ hz' hz)
  · exact absurd rfl hc
  · exact .inr (h12 _ _ hz hz')
  · exact .inr (.inl (h02 _ _ hz' hz))
  · exact .inr (h12 _ _ hz' hz)
  · exact absurd rfl hc

end HandleCalculus.Flat

end
