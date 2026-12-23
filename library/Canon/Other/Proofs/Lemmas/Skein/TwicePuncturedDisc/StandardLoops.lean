import Canon.Other.Proofs.Lemmas.Skein.CurveWinding
import Canon.Other.Proofs.Lemmas.Skein.Diagram.Monomials
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.CurveClassification
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.PunctureDirection

/-!
# The three classes of loops of the twice-punctured disc

The loops around the left puncture, around the right one and around both bound no discs and are
pairwise non-isotopic: the direction seen from a puncture inside a circle is injective on it, and
seen from a puncture beside it has a continuous argument. Concentric circles realise any numbers
of parallel copies of the three loops by one simple diagram.

## Main results

* `Canon.Skein.TwicePuncturedDisc.eq_of_isIsotopic_standardLoop`: the classes are distinct;
* `Canon.Skein.TwicePuncturedDisc.exists_simpleDiagram_standardLoop`: parallel copies.
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff Topology Real

namespace Canon.Skein.TwicePuncturedDisc

/-- Seen from a point inside it a circle has no two points in one direction. -/
lemma injOn_punctureDirection_circleCurve {a c r : ℝ} (hr : 0 < r) (hb : |c| + r < 4)
    (h₁ : |2 - c| ≠ r) (h₂ : |-2 - c| ≠ r) (ha : ((a, 0) : ℝ × ℝ) ∉ twicePuncturedDisc)
        (hin : |c - a| < r) :
    InjOn (punctureDirection ha) (circleCurve c r hr hb h₁ h₂).range := by
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ h
  set γ := circleCurve c r hr hb h₁ h₂
  set v := axisOffset a (γ.toFun s).1
  set w := axisOffset a (γ.toFun t).1
  have hv : 0 < ‖v‖ := norm_pos_iff.2 (axisOffset_ne_zero ha _)
  have hw : 0 < ‖w‖ := norm_pos_iff.2 (axisOffset_ne_zero ha _)
  have hcirc : ∀ u, (axisOffset a (γ.toFun u).1).re * (axisOffset a (γ.toFun u).1).re +
      2 * (a - c) * (axisOffset a (γ.toFun u).1).re +
      (axisOffset a (γ.toFun u).1).im * (axisOffset a (γ.toFun u).1).im + (a - c) ^ 2 = r ^ 2 :=
    fun u => by
      show (c + r * Real.cos (2 * π * u) - a) * _ + _ + _ + _ = _
      simp only [axisOffset, γ, circleCurve, curveOfPlane, circlePoint]
      linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (2 * π * u)
  have e : w = ((‖w‖ / ‖v‖ : ℝ) : ℂ) * v := by
    have h' : v / (‖v‖ : ℂ) = w / (‖w‖ : ℂ) := congrArg Subtype.val h
    have hv' : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
    have hw' : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
    field_simp at h' ⊢
    push_cast
    field_simp
    linear_combination -h'
  set k := ‖w‖ / ‖v‖
  have h1 : w.re * w.re + 2 * (a - c) * w.re + w.im * w.im + (a - c) ^ 2 = r ^ 2 := hcirc t
  have h2 : v.re * v.re + 2 * (a - c) * v.re + v.im * v.im + (a - c) ^ 2 = r ^ 2 := hcirc s
  rw [e, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at h1
  have hlt : (a - c) ^ 2 < r ^ 2 :=
    sq_lt_sq' (by linarith [(abs_lt.1 hin).2]) (by linarith [(abs_lt.1 hin).1])
  have hk : 0 < k := div_pos hw hv
  have hk1 : k = 1 := by
    have h3 : (k - 1) * (k * (v.re * v.re + v.im * v.im) + (r ^ 2 - (a - c) ^ 2)) = 0 := by
      linear_combination h1 - k * h2
    have h4 : 0 < k * (v.re * v.re + v.im * v.im) + (r ^ 2 - (a - c) ^ 2) :=
      add_pos_of_nonneg_of_pos (mul_nonneg hk.le (by nlinarith)) (sub_pos.2 hlt)
    linarith [(mul_eq_zero.1 h3).resolve_right h4.ne']
  rw [hk1, Complex.ofReal_one, one_mul] at e
  refine Subtype.ext (Prod.ext ?_ ?_)
  · have := congrArg Complex.re e
    simp only [v, w, axisOffset] at this
    linarith
  · exact (congrArg Complex.im e).symm

/-- A circle around a puncture bounds no disc. -/
lemma not_boundsDisc_circleCurve {a c r : ℝ} (hr : 0 < r) (hb : |c| + r < 4) (h₁ : |2 - c| ≠ r)
    (h₂ : |-2 - c| ≠ r) (ha : ((a, 0) : ℝ × ℝ) ∉ twicePuncturedDisc) (hin : |c - a| < r) :
    ¬(circleCurve c r hr hb h₁ h₂).BoundsDisc :=
  SimpleClosedCurve.not_boundsDisc_of_injOn (continuous_punctureDirection ha)
    (injOn_punctureDirection_circleCurve hr hb h₁ h₂ ha hin)

/-- On a curve lying on one side of the vertical line through `a` the direction from `a` has a
continuous argument. -/
lemma not_isIsotopic_of_side {a : ℝ} (ha : ((a, 0) : ℝ × ℝ) ∉ twicePuncturedDisc)
    {γ δ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc}
    (hγ : InjOn (punctureDirection ha) γ.range)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (hδ : ∀ q ∈ δ.range, 0 < ε * (q.1.1 - a)) :
    ¬γ.IsIsotopic δ := by
  have hslit : ∀ q ∈ δ.range, (ε : ℂ) * axisOffset a q.1 ∈ Complex.slitPlane := fun q hq => by
    rw [Complex.mem_slitPlane_iff, Complex.re_ofReal_mul]
    exact .inl (hδ q hq)
  refine SimpleClosedCurve.not_isIsotopic_of_injOn (continuous_punctureDirection ha) hγ
    (ℓ := fun q => ((ε : ℂ) * axisOffset a q.1).arg + (if ε = 1 then 0 else π))
    (ContinuousOn.add (fun q hq => ((Complex.continuousAt_arg (hslit q hq)).comp
      (f := fun q : twicePuncturedDisc => (ε : ℂ) * axisOffset a q.1)
      (continuous_const.mul (continuous_axisOffset a)).continuousAt).continuousWithinAt)
      continuousOn_const) fun q hq => Circle.ext ?_
  show (Circle.exp _ : ℂ) = axisOffset a q.1 / (‖axisOffset a q.1‖ : ℂ)
  set z := axisOffset a q.1
  have hz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (axisOffset_ne_zero ha q))
  rw [Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add, eq_div_iff hz]
  rcases hε with rfl | rfl
  · rw [if_pos rfl, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      mul_one, mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I z
  · rw [if_neg (by norm_num), Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul,
      Complex.exp_pi_mul_I]
    have h1 := Complex.norm_mul_exp_arg_mul_I (-z)
    rw [norm_neg] at h1
    linear_combination -h1

lemma coe_loopLeft (t : ℝ) : ((loopLeft t : twicePuncturedDisc) : ℝ × ℝ) = circlePoint (-2) 1 t :=
  rfl

lemma coe_loopRight (t : ℝ) : ((loopRight t : twicePuncturedDisc) : ℝ × ℝ) = circlePoint 2 1 t :=
  rfl

/-- The standard loops are pairwise non-isotopic. -/
theorem eq_of_isIsotopic_standardLoop {i j : Fin 3}
    (h : (standardLoop i).IsIsotopic (standardLoop j)) : i = j := by
  have hl : ∀ q ∈ loopLeft.range, 0 < (-1 : ℝ) * (q.1.1 - 2) := by
    rintro _ ⟨t, rfl⟩
    rw [coe_loopLeft, circlePoint]
    linarith [Real.cos_le_one (2 * π * t)]
  have hr : ∀ q ∈ loopRight.range, 0 < (1 : ℝ) * (q.1.1 - -2) := by
    rintro _ ⟨t, rfl⟩
    rw [coe_loopRight, circlePoint]
    linarith [Real.neg_one_le_cos (2 * π * t)]
  have h₁ : ¬loopRight.IsIsotopic loopLeft :=
    not_isIsotopic_of_side notMem_puncture_right
      (injOn_punctureDirection_circleCurve _ _ _ _ _ (by norm_num)) (.inr rfl) hl
  have h₂ : ¬loopOuter.IsIsotopic loopLeft :=
    not_isIsotopic_of_side notMem_puncture_right
      (injOn_punctureDirection_circleCurve _ _ _ _ _ (by norm_num)) (.inr rfl) hl
  have h₃ : ¬loopOuter.IsIsotopic loopRight :=
    not_isIsotopic_of_side notMem_puncture_left
      (injOn_punctureDirection_circleCurve _ _ _ _ _ (by norm_num)) (.inl rfl) hr
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact absurd h h₁
    | exact absurd h h₂
    | exact absurd h h₃
    | exact absurd h.symm h₁
    | exact absurd h.symm h₂
    | exact absurd h.symm h₃

/-- The isotopy classes of the standard loops are distinct. -/
theorem injective_mk_standardLoop : Injective fun i =>
    (Quot.mk _ (standardLoop i) : SimpleClosedCurve.IsotopyClass 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc) :=
  fun _ _ h => eq_of_isIsotopic_standardLoop
    ((⟨SimpleClosedCurve.IsIsotopic.refl, SimpleClosedCurve.IsIsotopic.symm,
      SimpleClosedCurve.IsIsotopic.trans⟩ : Equivalence
        (SimpleClosedCurve.IsIsotopic (I := 𝓘(ℝ, ℝ × ℝ)) (F := twicePuncturedDisc))).eqvGen_iff.1
      (Quot.eqvGen_exact h))

/-- The centres of the standard loops. -/
def centre : Fin 3 → ℝ := ![-2, 2, 0]

/-- The radius of the `j`-th copy of a standard loop, decreasing from that of the loop. -/
def copyRadius (i : Fin 3) (j : ℕ) : ℝ := (if i = 2 then 3 else 1 / 2) + 1 / (2 * (j + 1))

lemma copyRadius_mem (j : ℕ) : (1 / (2 * ((j : ℝ) + 1))) ∈ Ioc 0 (1 / 2) :=
  ⟨by positivity, div_le_div_of_nonneg_left zero_le_one two_pos (by
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])⟩

/-- A circle of admissible radius about the centre of a standard loop lies in the disc off the
punctures, and one of the punctures is inside it. -/
lemma admissible_radius {i : Fin 3} {x : ℝ}
    (hx : if i = 2 then x ∈ Ioc 3 (7 / 2) else x ∈ Ioc (1 / 2) 1) :
    0 < x ∧ |centre i| + x < 4 ∧ |2 - centre i| ≠ x ∧ |-2 - centre i| ≠ x ∧
      ∃ a, ((a, 0) : ℝ × ℝ) ∉ twicePuncturedDisc ∧ |centre i - a| < x := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> fin_cases i <;> norm_num [centre] at hx ⊢ <;>
    obtain ⟨h1, h2⟩ := hx
  all_goals try linarith
  · exact ⟨-2, notMem_puncture_left, by norm_num; linarith⟩
  · exact ⟨2, notMem_puncture_right, by norm_num; linarith⟩
  · exact ⟨2, notMem_puncture_right, by norm_num; linarith⟩

lemma copyRadius_admissible (i : Fin 3) (j : ℕ) :
    if i = 2 then copyRadius i j ∈ Ioc 3 (7 / 2) else copyRadius i j ∈ Ioc (1 / 2) 1 := by
  obtain ⟨h1, h2⟩ := copyRadius_mem j
  unfold copyRadius
  split_ifs <;> constructor <;> linarith

/-- The `j`-th parallel copy of a standard loop. -/
def copyCurve (i : Fin 3) (j : ℕ) : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc :=
  circleCurve (centre i) (copyRadius i j) (admissible_radius (copyRadius_admissible i j)).1
    (admissible_radius (copyRadius_admissible i j)).2.1
    (admissible_radius (copyRadius_admissible i j)).2.2.1
    (admissible_radius (copyRadius_admissible i j)).2.2.2.1

lemma planeSet_copyCurve (i : Fin 3) (j : ℕ) :
    planeSet (copyCurve i j) = roundSet (centre i) (copyRadius i j) :=
  planeSet_circleCurve _ _ _ _ _ _

lemma planeSet_standardLoop_eq (i : Fin 3) :
    planeSet (standardLoop i) = roundSet (centre i) (if i = 2 then 7 / 2 else 1) := by
  obtain ⟨h0, h1, h2⟩ := planeSet_standardLoop
  fin_cases i <;> simp [centre, h0, h1, h2]

/-- A parallel copy is isotopic to its loop. -/
lemma isIsotopic_copyCurve (i : Fin 3) (j : ℕ) : (copyCurve i j).IsIsotopic (standardLoop i) := by
  refine IsIsotopicToSet.isIsotopic ?_
  rw [planeSet_standardLoop_eq]
  refine IsIsotopicToSet.resize (r := copyRadius i j)
    (planeSet_copyCurve i j ▸ isIsotopicToSet_self _) fun x hx => ?_
  have hx' : if i = 2 then x ∈ Ioc 3 (7 / 2) else x ∈ Ioc (1 / 2) 1 := by
    have h := copyRadius_admissible i j
    split_ifs at hx h ⊢ with hi
    all_goals rw [uIcc_of_le h.2] at hx
    all_goals exact ⟨lt_of_lt_of_le h.1 hx.1, hx.2⟩
  obtain ⟨hpos, hb, h₁, h₂, -⟩ := admissible_radius hx'
  refine ⟨hpos, ?_⟩
  rw [← planeSet_circleCurve (centre i) x hpos hb h₁ h₂]
  exact planeSet_subset _

lemma norm_sub_of_mem_roundSet {a z : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : z ∈ roundSet a r) :
    ‖z - a‖ = r := by
  obtain ⟨w, hw, rfl⟩ := h
  rw [add_sub_cancel_left, norm_smul, mem_sphere_zero_iff_norm.1 hw, mul_one,
    Real.norm_of_nonneg hr]

/-- Distinct copies are disjoint. -/
lemma disjoint_copyCurve {i i' : Fin 3} {j j' : ℕ} (h : (i, j) ≠ (i', j')) :
    Disjoint (copyCurve i j).range (copyCurve i' j').range := by
  rw [Set.disjoint_left]
  rintro q ⟨t, rfl⟩ ⟨t', ht'⟩
  have key : ∀ (i : Fin 3) (j : ℕ) (t : ℝ),
      ‖Complex.equivRealProdCLM.symm ((copyCurve i j).toFun t).1 - centre i‖ = copyRadius i j :=
    fun i j t => norm_sub_of_mem_roundSet (admissible_radius (copyRadius_admissible i j)).1.le
      (by rw [← planeSet_copyCurve]; exact ⟨t, rfl⟩)
  have h1 := key i j t
  have h2 := key i' j' t'
  rw [show (copyCurve i' j').toFun t' = (copyCurve i j).toFun t from ht'] at h2
  generalize Complex.equivRealProdCLM.symm ((copyCurve i j).toFun t).1 = z at h1 h2
  have hd := norm_sub_le_norm_sub_add_norm_sub (centre i' : ℂ) z (centre i : ℂ)
  have hd' := norm_sub_le_norm_sub_add_norm_sub z (centre i : ℂ) (centre i' : ℂ)
  rw [norm_sub_rev (centre i' : ℂ) z, h1, h2, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at hd
  rw [h1, h2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hd'
  have hd'' := norm_sub_le_norm_sub_add_norm_sub z (centre i' : ℂ) (centre i : ℂ)
  rw [h1, h2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hd''
  have hr := copyRadius_admissible i j
  have hr' := copyRadius_admissible i' j'
  by_cases hi : i = i'
  · subst hi
    have hj : copyRadius i j = copyRadius i j' := h1.symm.trans h2
    refine h (Prod.ext rfl ?_)
    unfold copyRadius at hj
    simpa using hj
  · fin_cases i <;> fin_cases i' <;> first
      | exact absurd rfl hi
      | (norm_num [centre] at hd hd' hd'' hr hr'; linarith [hr.1, hr.2, hr'.1, hr'.2])

/-- Any numbers of parallel copies of the three standard loops form a simple diagram. -/
theorem exists_simpleDiagram_standardLoop (n : Fin 3 → ℕ) :
    ∃ (D : SimpleDiagram 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc)
      (e : Fin D.numComponents ≃ Σ i, Fin (n i)),
      ∀ k, (D.component k).IsIsotopic (standardLoop (e k).1) := by
  let e := (Fintype.equivFin (Σ i, Fin (n i))).symm
  refine ⟨⟨_, fun k => copyCurve (e k).1 (e k).2, fun k k' hk => disjoint_copyCurve fun h => hk ?_,
    fun k => ?_⟩, e, fun k => isIsotopic_copyCurve _ _⟩
  · simp only [Prod.mk.injEq] at h
    exact e.injective (Sigma.ext h.1 ((Fin.heq_ext_iff (congrArg n h.1)).2 h.2))
  · obtain ⟨_, _, _, _, a, ha, hin⟩ := admissible_radius (copyRadius_admissible (e k).1 (e k).2)
    exact not_boundsDisc_circleCurve _ _ _ _ ha hin

end Canon.Skein.TwicePuncturedDisc

end
