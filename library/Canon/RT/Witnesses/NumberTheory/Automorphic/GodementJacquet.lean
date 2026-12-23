import Canon.NumberTheory.Automorphic.GodementJacquet
import Canon.NumberTheory.Automorphic.GodementJacquet.Sanity
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.MeasureTheory.Measure.Haar.Basic

open MeasureTheory WithZero

namespace RT.Witnesses.NumberTheory.Automorphic.GodementJacquet

/-- The local field `F₂((X))`, with Mathlib's `X`-adic valuation. -/
abbrev K2 : Type := LaurentSeries (ZMod 2)

/-- The residue `res f = f_{-1}` of a Laurent series, as an additive map to `F₂`. -/
noncomputable def residue : K2 →+ ZMod 2 := HahnSeries.coeff.addMonoidHom (-1)

/-- The residue character `ψ(f) = exp(π i res f)` of `F₂((X))`. -/
noncomputable def residueChar : AddChar K2 Circle :=
  ZMod.toCircle.compAddMonoidHom residue

theorem residueChar_apply (f : K2) : residueChar f = ZMod.toCircle (f.coeff (-1)) := rfl

/-- The uniformiser `X` has valuation `exp (-1)`. -/
theorem valuation_X : Valued.v (HahnSeries.single (1 : ℤ) (1 : ZMod 2) : K2) = exp (-1 : ℤ) :=
  LaurentSeries.valuation_single_zpow (ZMod 2) 1

/-- The residue character of `F₂((X))` has conductor `0`: it is trivial on `𝒪 = F₂[[X]]`, not on
`X^{-1} 𝒪`. -/
theorem residueChar_conductor : residueChar.conductor = 0 := by
  refine AddChar.conductor_eq_of_uniformizer residueChar valuation_X 0 (fun y hy => ?_) ?_
  · rw [neg_zero, zpow_zero, one_mul, residueChar_apply]
    have h0 : Valued.v y ≤ exp (-(0 : ℤ)) := by simpa using hy
    rw [(LaurentSeries.valuation_le_iff_coeff_lt_eq_zero (ZMod 2)).mp h0 (-1) (by norm_num),
      AddChar.map_zero_eq_one]
  · refine ⟨1, by simp, ?_⟩
    have hinv : (HahnSeries.single (1 : ℤ) (1 : ZMod 2) : K2) ^ (-(0 + 1) : ℤ) =
        HahnSeries.single (-1 : ℤ) 1 := by
      rw [zero_add, zpow_neg_one]
      refine inv_eq_of_mul_eq_one_right ?_
      rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]
      rfl
    rw [mul_one, hinv, residueChar_apply, HahnSeries.coeff_single_same]
    intro h
    rw [← AddChar.map_zero_eq_one (ZMod.toCircle (N := 2))] at h
    exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (ZMod.injective_toCircle h)

/-- Every `x ∈ F₂[[X]]` is within `X^N F₂[[X]]` of one of finitely many truncations. -/
theorem integer_finite_cover (N : ℕ) : ∃ t : Set K2, t.Finite ∧
    ∀ x : K2, Valued.v x ≤ 1 → ∃ y ∈ t, Valued.v (x - y) ≤ exp (-(N : ℤ)) := by
  induction N with
  | zero => exact ⟨{0}, Set.finite_singleton 0, fun x hx => ⟨0, rfl, by simpa using hx⟩⟩
  | succ N ih =>
    obtain ⟨t, ht, hcov⟩ := ih
    refine ⟨(fun p : K2 × ZMod 2 => p.1 + HahnSeries.single (N : ℤ) p.2) '' t ×ˢ Set.univ,
      (ht.prod Set.finite_univ).image _, fun x hx => ?_⟩
    obtain ⟨y, hy, hxy⟩ := hcov x hx
    refine ⟨y + HahnSeries.single (N : ℤ) ((x - y).coeff N), ⟨(y, _), ⟨hy, trivial⟩, rfl⟩, ?_⟩
    have h0 := (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero (ZMod 2)).mp hxy
    apply (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero (ZMod 2)).mpr
    intro n hn
    rw [← sub_sub, HahnSeries.coeff_sub, HahnSeries.coeff_single]
    have hn' : n < (N : ℤ) + 1 := by exact_mod_cast hn
    rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp hn') with h | rfl
    · rw [h0 n h, if_neg h.ne, sub_zero]
    · rw [if_pos rfl, sub_self]

/-- The valuation ring `F₂[[X]]` of `F₂((X))` is compact. -/
theorem isCompact_integer : IsCompact {x : K2 | Valued.v x ≤ 1} := by
  rw [isCompact_iff_totallyBounded_isComplete]
  refine ⟨totallyBounded_iff_subset_finite_iUnion_nhds_zero.mpr fun U hU => ?_,
    (Valued.isClosed_integer K2).isComplete⟩
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp hU
  have hg : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 :=
    (γ.isUnit.map MonoidWithZeroHom.ValueGroup₀.embedding).ne_zero
  obtain ⟨t, ht, hcov⟩ :=
    integer_finite_cover (-(log (MonoidWithZeroHom.ValueGroup₀.embedding γ.1)) + 1).toNat
  refine ⟨t, ht, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := hcov x hx
  refine Set.mem_biUnion hy ⟨x - y, hγ ?_, by simp⟩
  rw [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding]
  refine lt_of_le_of_lt hxy ?_
  exact lt_of_lt_of_eq (exp_lt_exp.mpr (by omega)) (exp_log hg)

/-- `F₂((X))` is locally compact. -/
instance : LocallyCompactSpace K2 :=
  isCompact_integer.locallyCompactSpace_of_mem_nhds_of_addGroup
    (show {x : K2 | Valued.v x ≤ 1} ∈ nhds (0 : K2) from
      (Valued.isOpen_integer K2).mem_nhds (by simp))

/-- Borel sets on `M_1(F₂((X)))`. -/
noncomputable instance : MeasurableSpace (Matrix (Fin 1) (Fin 1) K2) := borel _

instance : BorelSpace (Matrix (Fin 1) (Fin 1) K2) := ⟨rfl⟩

/-- `GL_1(F₂((X))) → M_1(F₂((X)))` is a topological embedding (matrix inversion is continuous
on invertible matrices). -/
theorem isEmbedding_val_gl : Topology.IsEmbedding (Units.val : GL (Fin 1) K2 → _) :=
  Units.isEmbedding_val_mk' (f := Inv.inv) (fun A hA =>
    (continuousAt_matrix_inv A (by
      have hd : A.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det A).mp hA |>.ne_zero
      simpa [Ring.inverse_eq_inv'] using continuousAt_inv₀ hd)).continuousWithinAt)
    (fun u => (Matrix.coe_units_inv u).symm)

/-- `GL_1(F₂((X)))` is open in `M_1(F₂((X)))`. -/
theorem isOpen_range_val_gl : IsOpen (Set.range (Units.val : GL (Fin 1) K2 → _)) := by
  have h : Set.range (Units.val : GL (Fin 1) K2 → _) = Matrix.det ⁻¹' {0}ᶜ := by
    ext A
    simp only [Set.mem_range, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
    rw [← ne_eq, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
    exact ⟨fun ⟨u, hu⟩ => hu ▸ u.isUnit, fun h => ⟨h.unit, rfl⟩⟩
  rw [h]
  exact isOpen_compl_singleton.preimage (Continuous.matrix_det continuous_id)

/-- The inclusion `GL_1 → M_1` is a measurable embedding. -/
theorem measurableEmbedding_val_gl :
    MeasurableEmbedding (Units.val : GL (Fin 1) K2 → Matrix (Fin 1) (Fin 1) K2) where
  injective := Units.val_injective
  measurable := comap_measurable _
  measurableSet_image' := by
    rintro _ ⟨s, hs, rfl⟩
    rw [Set.image_preimage_eq_inter_range]
    exact hs.inter isOpen_range_val_gl.measurableSet

instance : BorelSpace (GL (Fin 1) K2) :=
  measurableEmbedding_val_gl.borelSpace isEmbedding_val_gl.isInducing

instance : LocallyCompactSpace (Matrix (Fin 1) (Fin 1) K2) :=
  inferInstanceAs (LocallyCompactSpace (Fin 1 → Fin 1 → K2))

/-- `X^j ∈ F₂((X))`. -/
noncomputable def Xpow (j : ℤ) : K2 := HahnSeries.single j 1

theorem valuation_Xpow (j : ℤ) : Valued.v (Xpow j) = exp (-j) :=
  LaurentSeries.valuation_single_zpow (ZMod 2) j

theorem Xpow_ne_zero (j : ℤ) : Xpow j ≠ 0 := by
  intro h
  have := valuation_Xpow j
  rw [h, map_zero] at this
  exact exp_ne_zero this.symm

theorem Xpow_add (i j : ℤ) : Xpow (i + j) = Xpow i * Xpow j := by
  simp [Xpow, HahnSeries.single_mul_single]

theorem coeff_Xpow (j n : ℤ) : (Xpow j).coeff n = if n = j then 1 else 0 := by
  unfold Xpow
  convert HahnSeries.coeff_single

theorem coeff_Xpow_mul (j n : ℤ) (x : K2) : (Xpow j * x).coeff n = x.coeff (n - j) := by
  have h := HahnSeries.coeff_single_mul_add (r := (1 : ZMod 2)) (x := x) (a := n - j) (b := j)
  rw [sub_add_cancel, one_mul] at h
  exact h

/-- The ball `X^j F₂[[X]] = {x | v x ≤ exp (-j)}`. -/
def ball (j : ℤ) : Set K2 := {x | Valued.v x ≤ exp (-j)}

theorem mem_ball_iff {j : ℤ} {x : K2} : x ∈ ball j ↔ ∀ n < j, x.coeff n = 0 :=
  LaurentSeries.valuation_le_iff_coeff_lt_eq_zero (ZMod 2)

theorem ball_zero : ball 0 = {x : K2 | Valued.v x ≤ 1} := by
  simp [ball]

theorem ball_anti {i j : ℤ} (h : i ≤ j) : ball j ⊆ ball i := fun _ hx =>
  mem_ball_iff.mpr fun n hn => mem_ball_iff.mp hx n (by omega)

theorem zero_mem_ball (j : ℤ) : (0 : K2) ∈ ball j := mem_ball_iff.mpr fun _ _ => rfl

theorem add_mem_ball {j : ℤ} {x y : K2} (hx : x ∈ ball j) (hy : y ∈ ball j) : x + y ∈ ball j :=
  mem_ball_iff.mpr fun n hn => by
    rw [HahnSeries.coeff_add, mem_ball_iff.mp hx n hn, mem_ball_iff.mp hy n hn, add_zero]

theorem Xpow_mem_ball (j : ℤ) : Xpow j ∈ ball j :=
  mem_ball_iff.mpr fun _ hn => by rw [coeff_Xpow, if_neg hn.ne]

theorem mem_ball_iff_Xpow_mul {j : ℤ} {x : K2} : x ∈ ball j ↔ Xpow (-j) * x ∈ ball 0 := by
  simp only [mem_ball_iff, coeff_Xpow_mul, sub_neg_eq_add]
  exact ⟨fun h n hn => h _ (by omega), fun h n hn => by simpa using h (n - j) (by omega)⟩

theorem ball_eq_preimage (j : ℤ) :
    ball j = (Homeomorph.mulLeft₀ (Xpow (-j)) (Xpow_ne_zero _)) ⁻¹' ball 0 := by
  ext x
  exact mem_ball_iff_Xpow_mul

theorem isCompact_ball (j : ℤ) : IsCompact (ball j) := by
  rw [ball_eq_preimage, Homeomorph.isCompact_preimage, ball_zero]
  exact isCompact_integer

theorem isOpen_ball (j : ℤ) : IsOpen (ball j) := by
  rw [ball_eq_preimage, ball_zero]
  exact (Valued.isOpen_integer K2).preimage (Homeomorph.continuous _)

theorem isClosed_ball (j : ℤ) : IsClosed (ball j) := by
  rw [ball_eq_preimage, ball_zero]
  exact (Valued.isClosed_integer K2).preimage (Homeomorph.continuous _)

theorem ball_mem_nhds (j : ℤ) : ball j ∈ nhds (0 : K2) :=
  (isOpen_ball j).mem_nhds (zero_mem_ball j)

theorem exists_mem_ball (x : K2) : ∃ j : ℤ, x ∈ ball j := by
  by_cases hx : x = 0
  · exact ⟨0, hx ▸ zero_mem_ball 0⟩
  · exact ⟨x.order, mem_ball_iff.mpr fun _ hn => HahnSeries.coeff_eq_zero_of_lt_order hn⟩

theorem hasBasis_nhds_zero : (nhds (0 : K2)).HasBasis (fun _ : ℤ => True) ball := by
  refine ⟨fun U => ⟨fun hU => ?_, fun ⟨j, _, hj⟩ => Filter.mem_of_superset (ball_mem_nhds j) hj⟩⟩
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp hU
  have hg : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 :=
    (γ.isUnit.map MonoidWithZeroHom.ValueGroup₀.embedding).ne_zero
  refine ⟨-(log (MonoidWithZeroHom.ValueGroup₀.embedding γ.1)) + 1, trivial, fun x hx => hγ ?_⟩
  rw [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding]
  refine lt_of_le_of_lt hx ?_
  exact lt_of_lt_of_eq (exp_lt_exp.mpr (by omega)) (exp_log hg)

instance : (nhds (0 : K2)).IsCountablyGenerated := hasBasis_nhds_zero.isCountablyGenerated

instance : (uniformity K2).IsCountablyGenerated :=
  IsUniformAddGroup.uniformity_countably_generated

instance : SigmaCompactSpace K2 :=
  ⟨⟨fun n : ℕ => ball (-n), fun _ => isCompact_ball _, by
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨j, hj⟩ := exists_mem_ball x
    exact Set.mem_iUnion.mpr ⟨j.natAbs, ball_anti (by omega) hj⟩⟩⟩

instance : SecondCountableTopology K2 := by
  let := UniformSpace.pseudoMetricSpace K2
  exact EMetric.secondCountable_of_sigmaCompact K2

theorem residueChar_add_of_mem_ball (f g : K2) (hg : g ∈ ball 0) :
    residueChar (f + g) = residueChar f := by
  rw [residueChar_apply, residueChar_apply, HahnSeries.coeff_add,
    mem_ball_iff.mp hg (-1) (by norm_num), add_zero]

theorem residueChar_of_mem_ball (g : K2) (hg : g ∈ ball 0) : residueChar g = 1 := by
  simpa [AddChar.map_zero_eq_one] using residueChar_add_of_mem_ball 0 g hg

theorem residueChar_Xpow_neg_one : residueChar (Xpow (-1)) ≠ 1 := by
  rw [residueChar_apply, coeff_Xpow, if_pos rfl]
  intro h
  rw [← AddChar.map_zero_eq_one (ZMod.toCircle (N := 2))] at h
  exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (ZMod.injective_toCircle h)

/-- A function invariant under translation by a ball `X^k F₂[[X]]` is continuous. -/
theorem continuous_of_add_ball {X : Type*} [TopologicalSpace X] (k : ℤ) (h : K2 → X)
    (hh : ∀ f g, g ∈ ball k → h (f + g) = h f) : Continuous h := by
  refine continuous_iff_continuousAt.mpr fun f => (continuousAt_const (y := h f)).congr ?_
  filter_upwards [((isOpen_ball k).preimage (continuous_const_add (-f))).mem_nhds
    (by simpa using zero_mem_ball k)] with y hy
  have := hh f (-f + y) hy
  rw [add_neg_cancel_left] at this
  exact this.symm

theorem continuous_residueChar : Continuous (fun x : K2 => (residueChar x : ℂ)) :=
  continuous_of_add_ball 0 _ fun f g hg => by rw [residueChar_add_of_mem_ball f g hg]

/-- Borel sets on `F₂((X))`. -/
noncomputable instance : MeasurableSpace K2 := borel _

instance : BorelSpace K2 := ⟨rfl⟩

section HaarBalls

variable (vol : Measure K2) [vol.IsAddHaarMeasure]

theorem measure_ball_eq_two_mul (j : ℤ) : vol (ball j) = 2 * vol (ball (j + 1)) := by
  have hsplit : ball j = ball (j + 1) ∪ (fun x => -Xpow j + x) ⁻¹' ball (j + 1) := by
    ext x
    simp only [Set.mem_union, Set.mem_preimage]
    constructor
    · intro hx
      have hc : ∀ c : ZMod 2, x.coeff j = c →
          x ∈ ball (j + 1) ∨ -Xpow j + x ∈ ball (j + 1) := by
        intro c hc
        rcases (show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide) c with rfl | rfl
        · left
          refine mem_ball_iff.mpr fun n hn => ?_
          rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp hn) with h | rfl
          · exact mem_ball_iff.mp hx n h
          · exact hc
        · right
          refine mem_ball_iff.mpr fun n hn => ?_
          rw [HahnSeries.coeff_add, HahnSeries.coeff_neg, coeff_Xpow]
          rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp hn) with h | rfl
          · rw [if_neg h.ne, mem_ball_iff.mp hx n h, neg_zero, add_zero]
          · rw [if_pos rfl, hc]
            decide
      exact hc _ rfl
    · rintro (h | h)
      · exact ball_anti (by omega) h
      · have := add_mem_ball (Xpow_mem_ball j) (ball_anti (show j ≤ j + 1 by omega) h)
        rwa [add_neg_cancel_left] at this
  have hdisj : Disjoint (ball (j + 1)) ((fun x => -Xpow j + x) ⁻¹' ball (j + 1)) := by
    refine Set.disjoint_left.mpr fun x hx hx' => ?_
    have h1 := mem_ball_iff.mp hx j (by omega)
    have h2 := mem_ball_iff.mp hx' j (by omega)
    rw [Set.mem_preimage] at hx'
    rw [HahnSeries.coeff_add, HahnSeries.coeff_neg, coeff_Xpow, if_pos rfl, h1] at h2
    exact absurd h2 (by decide)
  rw [hsplit, measure_union hdisj ((isOpen_ball _).measurableSet.preimage
    (measurable_const_add _)), measure_preimage_add, two_mul]

theorem measure_ball_lt_top (j : ℤ) : vol (ball j) < ⊤ := (isCompact_ball j).measure_lt_top

theorem measure_ball_toReal (j : ℤ) :
    (vol (ball j)).toReal = (2 : ℝ) ^ (-j) * (vol (ball 0)).toReal := by
  have key : ∀ j : ℤ, (vol (ball j)).toReal = 2 * (vol (ball (j + 1))).toReal := fun j => by
    rw [measure_ball_eq_two_mul vol j, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  induction j using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [key i] at ih
    rw [neg_add, zpow_add₀ two_ne_zero, zpow_neg_one]
    linarith [ih]
  | pred i ih =>
    rw [key (-(i : ℤ) - 1), sub_add_cancel, ih, neg_sub, sub_neg_eq_add, add_comm,
      zpow_add₀ two_ne_zero, zpow_one]
    ring

theorem measure_ball_zero_pos : 0 < (vol (ball 0)).toReal :=
  ENNReal.toReal_pos ((isOpen_ball 0).measure_ne_zero vol ⟨0, zero_mem_ball 0⟩)
    (measure_ball_lt_top vol 0).ne

end HaarBalls

theorem neg_mem_ball {j : ℤ} {x : K2} (hx : x ∈ ball j) : -x ∈ ball j :=
  mem_ball_iff.mpr fun n hn => by rw [HahnSeries.coeff_neg, mem_ball_iff.mp hx n hn, neg_zero]

theorem add_mem_ball_iff {j : ℤ} {y z : K2} (hz : z ∈ ball j) : y + z ∈ ball j ↔ y ∈ ball j :=
  ⟨fun h => by simpa using add_mem_ball h (neg_mem_ball hz), fun h => add_mem_ball h hz⟩

theorem mul_mem_ball {i j : ℤ} {x y : K2} (hx : x ∈ ball i) (hy : y ∈ ball j) :
    x * y ∈ ball (i + j) := by
  change Valued.v (x * y) ≤ exp (-(i + j))
  rw [map_mul, neg_add, exp_add]
  exact mul_le_mul' hx hy

theorem exists_Xpow_of_notMem_ball {j : ℤ} {x : K2} (hx : x ∉ ball (-j)) :
    ∃ z ∈ ball j, x * z = Xpow (-1) := by
  have hx0 : x ≠ 0 := fun h => hx (h ▸ zero_mem_ball _)
  refine ⟨Xpow (-1) * x⁻¹, ?_, by rw [mul_comm, mul_assoc, inv_mul_cancel₀ hx0, mul_one]⟩
  have hv0 : Valued.v x ≠ 0 := (map_ne_zero _).mpr hx0
  have hlt : exp j < Valued.v x := by
    simpa [ball, neg_neg] using hx
  rw [← exp_log hv0, exp_lt_exp] at hlt
  change Valued.v (Xpow (-1) * x⁻¹) ≤ exp (-j)
  rw [map_mul, map_inv₀, valuation_Xpow, ← exp_log hv0, ← exp_neg, ← exp_add, exp_le_exp]
  omega

theorem isClopen_ball (j : ℤ) : IsClopen (ball j) := ⟨isClosed_ball j, isOpen_ball j⟩

section HaarAnalysis

variable (vol : Measure K2) [vol.IsAddHaarMeasure]

open scoped Classical in
theorem setIntegral_residueChar_mul (j : ℤ) (x : K2) :
    ∫ y in ball j, (residueChar (x * y) : ℂ) ∂vol =
      if x ∈ ball (-j) then ((vol (ball j)).toReal : ℂ) else 0 := by
  split_ifs with hx
  · rw [setIntegral_congr_fun (isOpen_ball j).measurableSet (g := fun _ => (1 : ℂ)) fun y hy => by
      have := mul_mem_ball hx hy
      rw [neg_add_cancel] at this
      simp only [residueChar_of_mem_ball _ this, Circle.coe_one]]
    rw [setIntegral_const, measureReal_def, Complex.real_smul, mul_one]
  · obtain ⟨z, hz, hxz⟩ := exists_Xpow_of_notMem_ball hx
    have h1 := integral_add_right_eq_self (μ := vol)
      (fun y => (ball j).indicator (fun y => (residueChar (x * y) : ℂ)) y) z
    have h2 : (fun y => (ball j).indicator (fun y => (residueChar (x * y) : ℂ)) (y + z)) =
        fun y => (residueChar (x * z) : ℂ) *
          (ball j).indicator (fun y => (residueChar (x * y) : ℂ)) y := by
      funext y
      by_cases hy : y ∈ ball j
      · rw [Set.indicator_of_mem ((add_mem_ball_iff hz).mpr hy), Set.indicator_of_mem hy,
          mul_add, AddChar.map_add_eq_mul, Circle.coe_mul, mul_comm]
      · rw [Set.indicator_of_notMem (mt (add_mem_ball_iff hz).mp hy),
          Set.indicator_of_notMem hy, mul_zero]
    rw [h2, integral_const_mul, integral_indicator (isOpen_ball j).measurableSet] at h1
    have hne : (residueChar (x * z) : ℂ) ≠ 1 := by
      rw [hxz]
      intro h
      exact residueChar_Xpow_neg_one (Circle.ext (by simpa using h))
    have h3 : (1 - (residueChar (x * z) : ℂ)) * ∫ y in ball j, (residueChar (x * y) : ℂ) ∂vol =
        0 := by
      rw [sub_mul, one_mul, h1, sub_self]
    exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hne.symm)

/-- The (unnormalised) Fourier transform `ϕ̂(y) = ∫ ψ(xy) ϕ(x) dx` on `F₂((X))`. -/
noncomputable def fhat (ϕ : K2 → ℂ) (y : K2) : ℂ := ∫ x, (residueChar (x * y) : ℂ) * ϕ x ∂vol

theorem setIntegral_fhat (ϕ : K2 → ℂ) (hϕ : Continuous ϕ) (hϕc : HasCompactSupport ϕ) (j : ℤ) :
    ∫ y in ball j, fhat vol ϕ y ∂vol = (vol (ball j)).toReal * ∫ x in ball (-j), ϕ x ∂vol := by
  have hind : Continuous ((ball j).indicator (fun _ => (1 : ℂ))) :=
    continuous_of_add_ball j _ fun f g hg => by
      by_cases hf : f ∈ ball j
      · rw [Set.indicator_of_mem ((add_mem_ball_iff hg).mpr hf), Set.indicator_of_mem hf]
      · rw [Set.indicator_of_notMem (mt (add_mem_ball_iff hg).mp hf), Set.indicator_of_notMem hf]
  have hint : Integrable (Function.uncurry fun y x =>
      (ball j).indicator (fun _ => (1 : ℂ)) y * ((residueChar (x * y) : ℂ) * ϕ x))
      (vol.prod vol) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (hind.comp continuous_fst).mul
        ((continuous_residueChar.comp (continuous_snd.mul continuous_fst)).mul
          (hϕ.comp continuous_snd))
    · refine HasCompactSupport.intro ((isCompact_ball j).prod hϕc) fun p hp => ?_
      rw [Set.mem_prod, not_and_or] at hp
      rcases hp with h | h
      · simp [Function.uncurry, Set.indicator_of_notMem h]
      · simp [Function.uncurry, image_eq_zero_of_notMem_tsupport h]
  calc ∫ y in ball j, fhat vol ϕ y ∂vol
      = ∫ y, ∫ x, (ball j).indicator (fun _ => (1 : ℂ)) y *
          ((residueChar (x * y) : ℂ) * ϕ x) ∂vol ∂vol := by
        rw [← integral_indicator (isOpen_ball j).measurableSet]
        congr 1
        funext y
        rw [integral_const_mul]
        by_cases hy : y ∈ ball j <;> simp [hy, fhat]
    _ = ∫ x, ∫ y, (ball j).indicator (fun _ => (1 : ℂ)) y *
          ((residueChar (x * y) : ℂ) * ϕ x) ∂vol ∂vol := integral_integral_swap hint
    _ = ∫ x, (ball (-j)).indicator (fun x => ((vol (ball j)).toReal : ℂ) * ϕ x) x ∂vol := by
        congr 1
        funext x
        have : ∀ y, (ball j).indicator (fun _ => (1 : ℂ)) y * ((residueChar (x * y) : ℂ) * ϕ x)
            = (ball j).indicator (fun y => (residueChar (x * y) : ℂ)) y * ϕ x := fun y => by
          by_cases hy : y ∈ ball j <;> simp [hy]
        simp_rw [this]
        rw [integral_mul_const, integral_indicator (isOpen_ball j).measurableSet,
          setIntegral_residueChar_mul]
        by_cases hx : x ∈ ball (-j) <;> simp [hx]
    _ = _ := by
        rw [integral_indicator (isOpen_ball _).measurableSet, integral_const_mul]

/-- The ball integrals `A_j(ϕ) = ∫_{X^j F₂[[X]]} ϕ`. -/
noncomputable def ballInt (ϕ : K2 → ℂ) (j : ℤ) : ℂ := ∫ x in ball j, ϕ x ∂vol

theorem ballInt_of_le (ϕ : K2 → ℂ) {M : ℤ} (hM : ∀ x ∉ ball M, ϕ x = 0) {j : ℤ} (hj : j ≤ M) :
    ballInt vol ϕ j = ∫ x, ϕ x ∂vol :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hM x fun h => hx (ball_anti hj h)

theorem ballInt_of_ge (ϕ : K2 → ℂ) {N : ℤ} (hN : ∀ x ∈ ball N, ϕ x = ϕ 0) {j : ℤ}
    (hj : N ≤ j) : ballInt vol ϕ j = (2 : ℂ) ^ (-j) * (vol (ball 0)).toReal * ϕ 0 := by
  rw [ballInt, setIntegral_congr_fun (isOpen_ball j).measurableSet (g := fun _ => ϕ 0)
    fun x hx => hN x (ball_anti hj hx), setIntegral_const, measureReal_def,
    measure_ball_toReal vol j, Complex.real_smul]
  push_cast
  ring

theorem continuous_fhat (ϕ : K2 → ℂ) {M : ℤ} (hM : ∀ x ∉ ball M, ϕ x = 0) :
    Continuous (fhat vol ϕ) :=
  continuous_of_add_ball (-M) _ fun f g hg => by
    unfold fhat
    congr 1
    funext x
    by_cases hx : x ∈ ball M
    · have := mul_mem_ball hx hg
      rw [add_neg_cancel] at this
      rw [mul_add, AddChar.map_add_eq_mul, residueChar_of_mem_ball _ this, mul_one]
    · rw [hM x hx, mul_zero, mul_zero]

theorem ballInt_fhat (ϕ : K2 → ℂ) (hϕ : Continuous ϕ) (hϕc : HasCompactSupport ϕ) (j : ℤ) :
    ballInt vol (fun y => ((vol (ball 0)).toReal : ℂ)⁻¹ * fhat vol ϕ y) j =
      (2 : ℂ) ^ (-j) * ballInt vol ϕ (-j) := by
  have hR : ((vol (ball 0)).toReal : ℂ) ≠ 0 := by exact_mod_cast (measure_ball_zero_pos vol).ne'
  rw [ballInt, integral_const_mul, setIntegral_fhat vol ϕ hϕ hϕc, measure_ball_toReal vol j,
    ballInt]
  push_cast
  field_simp

/-- A continuous compactly supported function vanishes off some ball. -/
theorem exists_support_ball (ϕ : K2 → ℂ) (hϕc : HasCompactSupport ϕ) :
    ∃ M : ℤ, ∀ x ∉ ball M, ϕ x = 0 := by
  obtain ⟨n, hn⟩ := hϕc.isCompact.elim_directed_cover (fun n : ℕ => ball (-n))
    (fun n => isOpen_ball _) (fun x _ => by
      obtain ⟨j, hj⟩ := exists_mem_ball x
      exact Set.mem_iUnion.mpr ⟨j.natAbs, ball_anti (by omega) hj⟩)
    (Monotone.directed_le fun a b hab => ball_anti (by omega))
  exact ⟨-n, fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hn h)⟩

/-- A locally constant function is constant on some ball around `0`. -/
theorem exists_const_ball (ϕ : K2 → ℂ) (hϕ : IsLocallyConstant ϕ) :
    ∃ N : ℤ, ∀ x ∈ ball N, ϕ x = ϕ 0 := by
  obtain ⟨N, -, hN⟩ := hasBasis_nhds_zero.mem_iff.mp
    ((hϕ.isOpen_fiber (ϕ 0)).mem_nhds (show (0 : K2) ∈ {x | ϕ x = ϕ 0} from rfl))
  exact ⟨N, fun x hx => hN hx⟩

end HaarAnalysis

open scoped NNReal ENNReal Classical

/-- `M_1(F₂((X))) ≃+ F₂((X))`, `M ↦ M₀₀`. -/
def entryEquiv : Matrix (Fin 1) (Fin 1) K2 ≃+ K2 where
  toFun M := M 0 0
  invFun x := Matrix.of fun _ _ => x
  left_inv M := by
    ext i j
    fin_cases i
    fin_cases j
    rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp] theorem entryEquiv_apply (M : Matrix (Fin 1) (Fin 1) K2) : entryEquiv M = M 0 0 := rfl

@[simp] theorem entryEquiv_symm_apply (x : K2) (i j : Fin 1) : entryEquiv.symm x i j = x := rfl

theorem continuous_entryEquiv : Continuous entryEquiv := continuous_id.matrix_elem 0 0

theorem continuous_entryEquiv_symm : Continuous entryEquiv.symm := by
  change Continuous fun x : K2 => fun (_ : Fin 1) (_ : Fin 1) => x
  exact continuous_pi fun _ => continuous_pi fun _ => continuous_id

/-- `M_1(F₂((X))) ≃ₜ F₂((X))`. -/
def entryHomeo : Matrix (Fin 1) (Fin 1) K2 ≃ₜ K2 :=
  ⟨entryEquiv.toEquiv, continuous_entryEquiv, continuous_entryEquiv_symm⟩

theorem trace_mul_fin_one (x y : Matrix (Fin 1) (Fin 1) K2) :
    Matrix.trace (x * y) = entryEquiv x * entryEquiv y := by
  simp [Matrix.trace, Matrix.mul_apply]

/-- The Haar measure on `F₂((X))` carried over from `Measure.addHaar` on `M_1(F₂((X)))`. -/
noncomputable def vol1 : Measure K2 := Measure.map entryEquiv Measure.addHaar

instance : vol1.IsAddHaarMeasure :=
  AddEquiv.isAddHaarMeasure_map (μ := Measure.addHaar) entryEquiv continuous_entryEquiv
    continuous_entryEquiv_symm

/-- `x ↦ (x) ∈ GL_1(F₂((X)))`, junk `1` at `0`. -/
noncomputable def toGL (x : K2) : GL (Fin 1) K2 :=
  if h : x = 0 then 1 else
    Units.map (Matrix.scalar (Fin 1) : K2 →+* Matrix (Fin 1) (Fin 1) K2).toMonoidHom
      (Units.mk0 x h)

theorem val_toGL (x : K2) (hx : x ≠ 0) :
    ((toGL x : GL (Fin 1) K2) : Matrix (Fin 1) (Fin 1) K2) = entryEquiv.symm x := by
  rw [toGL, dif_neg hx]
  ext i j
  fin_cases i
  fin_cases j
  simp

theorem valuation_eq_iff_mem (m : ℤ) (x : K2) :
    Valued.v x = exp (-m) ↔ x ∈ ball m \ ball (m + 1) := by
  by_cases hx : x = 0
  · subst hx
    simp only [map_zero, Set.mem_diff, zero_mem_ball, not_true_eq_false, and_false, iff_false]
    exact fun h => exp_ne_zero h.symm
  · have hv0 : Valued.v x ≠ 0 := (map_ne_zero _).mpr hx
    simp only [Set.mem_diff, ball, Set.mem_setOf_eq]
    rw [← exp_log hv0, exp_inj, exp_le_exp, exp_le_exp]
    omega

theorem measurable_log_valuation : Measurable fun x : K2 => log (Valued.v x) := by
  refine measurable_to_countable' fun k => ?_
  have : (fun x : K2 => log (Valued.v x)) ⁻¹' {k} =
      (ball (-k) \ ball (-k + 1)) ∪ ({0} ∩ (fun x : K2 => log (Valued.v x)) ⁻¹' {k}) := by
    ext x
    by_cases hx : x = 0
    · subst hx
      simp [zero_mem_ball]
    · have hv0 : Valued.v x ≠ 0 := (map_ne_zero _).mpr hx
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff, hx,
        false_and, or_false]
      rw [← valuation_eq_iff_mem, neg_neg]
      constructor
      · intro h
        rw [← h, exp_log hv0]
      · intro h
        rw [h, log_exp]
  rw [this]
  exact ((isOpen_ball _).measurableSet.diff (isOpen_ball _).measurableSet).union
    (Set.subsingleton_singleton.anti Set.inter_subset_left).measurableSet

/-- The density `|x|⁻¹ = 2^{ord x}` of the multiplicative Haar measure, `0` at `0`. -/
noncomputable def absInv (x : K2) : ℝ≥0 := if x = 0 then 0 else 2 ^ (-log (Valued.v x))

theorem measurable_absInv : Measurable absInv :=
  Measurable.ite (show MeasurableSet {a : K2 | a = 0} from measurableSet_singleton 0)
    measurable_const
    ((measurable_of_countable fun k : ℤ => (2 : ℝ≥0) ^ (-k)).comp measurable_log_valuation)

/-- The measure `d^×x = |x|⁻¹ dx` on `GL_1(F₂((X))) = F₂((X))ˣ` (`dx = vol1`), Tate's
multiplicative Haar measure; its left-invariance is not proved in this file. -/
noncomputable def glMeasure : Measure (GL (Fin 1) K2) :=
  Measure.map toGL (vol1.withDensity fun x => (absInv x : ℝ≥0∞))

theorem measurable_toGL : Measurable toGL := by
  have h : (fun x => ((toGL x : GL (Fin 1) K2) : Matrix (Fin 1) (Fin 1) K2)) =
      fun x => if x = 0 then 1 else entryEquiv.symm x := by
    funext x
    by_cases hx : x = 0
    · simp [hx, toGL]
    · rw [if_neg hx, val_toGL x hx]
  have hm : Measurable fun x => ((toGL x : GL (Fin 1) K2) : Matrix (Fin 1) (Fin 1) K2) := by
    rw [h]
    exact Measurable.ite (show MeasurableSet {a : K2 | a = 0} from measurableSet_singleton 0)
      measurable_const continuous_entryEquiv_symm.measurable
  rintro s ⟨t, ht, rfl⟩
  exact hm ht

theorem measurable_units_val_gl :
    Measurable (Units.val : GL (Fin 1) K2 → Matrix (Fin 1) (Fin 1) K2) := comap_measurable _

theorem shell_integral (ϕ : K2 → ℂ) (hϕ : Continuous ϕ) (c : ℂ) (m : ℤ) :
    ∫ g in {g : GL (Fin 1) K2 | Valued.v (g : Matrix (Fin 1) (Fin 1) K2).det = exp (-m)},
      ϕ (entryEquiv (g : Matrix (Fin 1) (Fin 1) K2)) * c ∂glMeasure =
    c * (2 : ℂ) ^ m * (ballInt vol1 ϕ m - ballInt vol1 ϕ (m + 1)) := by
  have hshell : MeasurableSet {y : K2 | Valued.v y = exp (-m)} := by
    have : {y : K2 | Valued.v y = exp (-m)} = ball m \ ball (m + 1) := by
      ext y
      exact valuation_eq_iff_mem m y
    rw [this]
    exact (isOpen_ball _).measurableSet.diff (isOpen_ball _).measurableSet
  have hS : MeasurableSet
      {g : GL (Fin 1) K2 | Valued.v (g : Matrix (Fin 1) (Fin 1) K2).det = exp (-m)} :=
    ((Continuous.matrix_det continuous_id).measurable.comp measurable_units_val_gl) hshell
  have hf : AEStronglyMeasurable
      (fun g : GL (Fin 1) K2 => ϕ (entryEquiv (g : Matrix (Fin 1) (Fin 1) K2)) * c)
      (Measure.map toGL (vol1.withDensity fun x => (absInv x : ℝ≥0∞))) :=
    (((hϕ.comp continuous_entryEquiv).measurable.comp
      measurable_units_val_gl).mul_const c).aestronglyMeasurable
  rw [glMeasure, setIntegral_map hS hf measurable_toGL.aemeasurable,
    setIntegral_withDensity_eq_setIntegral_smul measurable_absInv _ (measurable_toGL hS),
    ← integral_indicator (measurable_toGL hS)]
  have hpt : (toGL ⁻¹' {g : GL (Fin 1) K2 |
      Valued.v (g : Matrix (Fin 1) (Fin 1) K2).det = exp (-m)}).indicator
      (fun x => absInv x • (ϕ (entryEquiv ((toGL x : GL (Fin 1) K2) :
        Matrix (Fin 1) (Fin 1) K2)) * c)) =
      (ball m \ ball (m + 1)).indicator (fun x => (c * (2 : ℂ) ^ m) * ϕ x) := by
    funext x
    by_cases hx : x = 0
    · subst hx
      have h0 : (0 : K2) ∉ ball m \ ball (m + 1) := fun h => h.2 (zero_mem_ball _)
      rw [Set.indicator_of_notMem h0]
      simp [absInv]
    · have hmem : x ∈ toGL ⁻¹' {g : GL (Fin 1) K2 |
          Valued.v (g : Matrix (Fin 1) (Fin 1) K2).det = exp (-m)} ↔
          x ∈ ball m \ ball (m + 1) := by
        rw [← valuation_eq_iff_mem, Set.mem_preimage, Set.mem_setOf_eq, val_toGL x hx,
          Matrix.det_unique]
        rfl
      by_cases hxm : x ∈ ball m \ ball (m + 1)
      · rw [Set.indicator_of_mem (hmem.mpr hxm), Set.indicator_of_mem hxm]
        have hv : Valued.v x = exp (-m) := (valuation_eq_iff_mem m x).mpr hxm
        rw [absInv, if_neg hx, hv, log_exp, neg_neg, val_toGL x hx,
          AddEquiv.apply_symm_apply, NNReal.smul_def, Complex.real_smul]
        push_cast
        ring
      · rw [Set.indicator_of_notMem (mt hmem.mp hxm), Set.indicator_of_notMem hxm]
  rw [hpt, integral_indicator ((isOpen_ball _).measurableSet.diff (isOpen_ball _).measurableSet),
    integral_const_mul, setIntegral_sdiff₀ (isOpen_ball _).measurableSet.nullMeasurableSet
      (hϕ.continuousOn.integrableOn_compact (isCompact_ball m)) (ball_anti (by omega))]
  rfl

/-- The zeta coefficient `2^m (A_m - A_{m+1})` of `ϕ`. -/
noncomputable def zc (ϕ : K2 → ℂ) (m : ℤ) : ℂ :=
  (2 : ℂ) ^ m * (ballInt vol1 ϕ m - ballInt vol1 ϕ (m + 1))

theorem zeta_coeff (ϕ : K2 → ℂ) (hϕ : Continuous ϕ) (c : ℂ) (f : GL (Fin 1) K2 → ℂ)
    (hf : ∀ g, f g = c) (hbdd : BddBelow (Function.support (zc ϕ))) (m : ℤ) :
    (Matrix.GeneralLinearGroup.godementJacquetZeta glMeasure (fun M => ϕ (entryEquiv M)) f).coeff
      m = c * zc ϕ m := by
  classical
  have hf' : f = fun _ => c := funext hf
  subst hf'
  unfold Matrix.GeneralLinearGroup.godementJacquetZeta
  dsimp only
  have ha : ∀ m : ℤ, (Real.sqrt (Nat.card (Valued.ResidueField K2)) : ℂ) ^
      ((1 - (Fintype.card (Fin 1) : ℤ)) * m) *
      ∫ g in {g : GL (Fin 1) K2 | Valued.v (g : Matrix (Fin 1) (Fin 1) K2).det = exp (-m)},
        ϕ (entryEquiv (g : Matrix (Fin 1) (Fin 1) K2)) * c ∂glMeasure = c * zc ϕ m :=
    fun m => by
      rw [shell_integral ϕ hϕ c m, zc]
      simp [mul_assoc]
  simp only [ha]
  rw [dif_pos (hbdd.mono fun m hm => by
    simp only [Function.mem_support, ne_eq] at hm ⊢
    intro h
    exact hm (by rw [h, mul_zero]))]
  rfl

theorem zc_of_lt (ϕ : K2 → ℂ) {M : ℤ} (hM : ∀ x ∉ ball M, ϕ x = 0) {m : ℤ} (hm : m < M) :
    zc ϕ m = 0 := by
  rw [zc, ballInt_of_le vol1 ϕ hM hm.le, ballInt_of_le vol1 ϕ hM (by omega), sub_self, mul_zero]

theorem bddBelow_zc (ϕ : K2 → ℂ) {M : ℤ} (hM : ∀ x ∉ ball M, ϕ x = 0) :
    BddBelow (Function.support (zc ϕ)) :=
  ⟨M, fun m hm => by
    by_contra h
    exact hm (zc_of_lt ϕ hM (not_le.mp h))⟩

theorem zc_of_ge (ϕ : K2 → ℂ) {N : ℤ} (hN : ∀ x ∈ ball N, ϕ x = ϕ 0) {m : ℤ} (hm : N ≤ m) :
    zc ϕ m = (vol1 (ball 0)).toReal / 2 * ϕ 0 := by
  rw [zc, ballInt_of_ge vol1 ϕ hN hm, ballInt_of_ge vol1 ϕ hN (by omega),
    show -(m + 1) = -m - 1 by ring, zpow_sub_one₀ two_ne_zero, zpow_neg]
  field_simp
  try ring

/-- `ϕ̂ = R⁻¹ ∫ ψ(xy) ϕ(x) dx`, `R = vol(F₂[[X]])`: the self-dual Fourier transform. -/
noncomputable def fhat1 (ϕ : K2 → ℂ) (y : K2) : ℂ :=
  ((vol1 (ball 0)).toReal : ℂ)⁻¹ * fhat vol1 ϕ y

theorem zc_fhat1 (ϕ : K2 → ℂ) (hϕ : Continuous ϕ) (hϕc : HasCompactSupport ϕ) (m : ℤ) :
    zc (fhat1 ϕ) m = ballInt vol1 ϕ (-m) - ballInt vol1 ϕ (-m - 1) / 2 := by
  have h1 : ballInt vol1 (fhat1 ϕ) m = _ := ballInt_fhat vol1 ϕ hϕ hϕc m
  have h2 : ballInt vol1 (fhat1 ϕ) (m + 1) = _ := ballInt_fhat vol1 ϕ hϕ hϕc (m + 1)
  rw [zc, h1, h2, show -(m + 1) = -m - 1 by ring, zpow_sub_one₀ two_ne_zero, zpow_neg]
  field_simp
  try ring

theorem bddBelow_zc_fhat1 (ϕ : K2 → ℂ) (hϕ : Continuous ϕ) (hϕc : HasCompactSupport ϕ) {N : ℤ}
    (hN : ∀ x ∈ ball N, ϕ x = ϕ 0) : BddBelow (Function.support (zc (fhat1 ϕ))) :=
  ⟨-N, fun m hm => by
    by_contra h
    apply hm
    rw [zc_fhat1 ϕ hϕ hϕc, ballInt_of_ge vol1 ϕ hN (show N ≤ -m by omega),
      ballInt_of_ge vol1 ϕ hN (show N ≤ -m - 1 by omega), show -(-m - 1) = m + 1 by ring,
      neg_neg, zpow_add₀ two_ne_zero, zpow_one]
    ring⟩

theorem dual_lattice_eq :
    {y : Matrix (Fin 1) (Fin 1) K2 | ∀ x : Matrix (Fin 1) (Fin 1) K2,
      (∀ i j, Valued.v (x i j) ≤ 1) → residueChar (Matrix.trace (x * y)) = 1} =
      entryEquiv ⁻¹' ball 0 := by
  ext y
  simp only [Set.mem_setOf_eq, Set.mem_preimage, trace_mul_fin_one, Fin.forall_fin_one]
  constructor
  · intro h
    by_contra hy
    obtain ⟨z, hz, hyz⟩ := exists_Xpow_of_notMem_ball (j := 0) (by simpa using hy)
    apply residueChar_Xpow_neg_one
    have := h (entryEquiv.symm z) (by simpa [ball] using hz)
    rwa [AddEquiv.apply_symm_apply, mul_comm, entryEquiv_apply, hyz] at this
  · intro hy x hx
    have := mul_mem_ball (show entryEquiv x ∈ ball 0 by simpa [ball] using hx) hy
    exact residueChar_of_mem_ball _ (by simpa using this)

theorem lattice_eq : {x : Matrix (Fin 1) (Fin 1) K2 | ∀ i j, Valued.v (x i j) ≤ 1} =
    entryEquiv ⁻¹' ball 0 := by
  ext x
  simp [ball, Fin.forall_fin_one]

theorem fourierTransform_eq (ϕ : K2 → ℂ) (hϕ : Continuous ϕ) :
    Matrix.fourierTransform residueChar Measure.addHaar (fun M => ϕ (entryEquiv M)) =
      fun y => fhat1 ϕ (entryEquiv y) := by
  funext y
  have hmeas : MeasurableSet (ball 0) := (isOpen_ball 0).measurableSet
  have hR : vol1 (ball 0) = Measure.addHaar (entryEquiv ⁻¹' ball 0) :=
    Measure.map_apply continuous_entryEquiv.measurable hmeas
  have hR0 : vol1 (ball 0) ≠ 0 := (isOpen_ball 0).measure_ne_zero vol1 ⟨0, zero_mem_ball 0⟩
  have hRt : vol1 (ball 0) ≠ ⊤ := (measure_ball_lt_top vol1 0).ne
  have hκ : (vol1 (ball 0) * vol1 (ball 0)) ^ (-(1 / 2 : ℝ)) = (vol1 (ball 0))⁻¹ := by
    rw [← pow_two, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
    exact ENNReal.rpow_neg_one _
  have hcont : Continuous fun x : K2 => (residueChar (x * entryEquiv y) : ℂ) * ϕ x :=
    (continuous_residueChar.comp (continuous_id.mul continuous_const)).mul hϕ
  unfold Matrix.fourierTransform VectorFourier.fourierIntegral Matrix.selfDualMeasure
  rw [lattice_eq, dual_lattice_eq, ← hR, hκ, integral_smul_measure, ENNReal.toReal_inv, fhat1,
    fhat]
  rw [vol1, integral_map continuous_entryEquiv.measurable.aemeasurable
    hcont.aestronglyMeasurable, Complex.real_smul, ← vol1]
  push_cast
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', Matrix.traceLinearMap_apply,
    mul_neg, Matrix.trace_neg, neg_neg, trace_mul_fin_one, Circle.smul_def, smul_eq_mul]

theorem coeff_one_sub_X_mul (x : LaurentSeries ℂ) (k : ℤ) :
    (HahnSeries.ofPowerSeries ℤ ℂ ((1 - Polynomial.X : Polynomial ℂ) : PowerSeries ℂ) * x).coeff
      k = x.coeff k - x.coeff (k - 1) := by
  rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X, map_sub, map_one,
    HahnSeries.ofPowerSeries_X, sub_mul, one_mul, HahnSeries.coeff_sub]
  congr 1
  have h := HahnSeries.coeff_single_mul_add (r := (1 : ℂ)) (x := x) (a := k - 1) (b := 1)
  rw [sub_add_cancel, one_mul] at h
  exact h

theorem support_ofPowerSeries_finite (P : Polynomial ℂ) :
    (HahnSeries.ofPowerSeries ℤ ℂ (P : PowerSeries ℂ)).support.Finite := by
  have := Representation.support_ofPowerSeries_mul_C_finite P 1
  rwa [map_one, mul_one] at this

theorem support_ofPowerSeries_nonneg (P : Polynomial ℂ) {k : ℤ}
    (hk : k ∈ (HahnSeries.ofPowerSeries ℤ ℂ (P : PowerSeries ℂ)).support) : 0 ≤ k := by
  rw [HahnSeries.ofPowerSeries_apply] at hk
  obtain ⟨n, -, rfl⟩ := HahnSeries.support_embDomain_subset hk
  exact Int.natCast_nonneg n

theorem coeff_ofPowerSeries_mul_C (P : Polynomial ℂ) (c : ℂ) (n : ℕ) :
    (HahnSeries.ofPowerSeries ℤ ℂ (P : PowerSeries ℂ) * HahnSeries.C c).coeff n =
      P.coeff n * c := by
  rw [← HahnSeries.ofPowerSeries_C, ← map_mul, HahnSeries.ofPowerSeries_apply_coeff,
    PowerSeries.coeff_mul_C, Polynomial.coeff_coe]

/-- The Schwartz–Bruhat data of a function on `M_1(F₂((X)))`. -/
theorem sb_data (φ : Matrix (Fin 1) (Fin 1) K2 → ℂ) (hφ : φ ∈ Matrix.schwartzBruhat) :
    ∃ ϕ : K2 → ℂ, φ = (fun M => ϕ (entryEquiv M)) ∧ Continuous ϕ ∧ HasCompactSupport ϕ ∧
      (∃ M, ∀ x ∉ ball M, ϕ x = 0) ∧ ∃ N, ∀ x ∈ ball N, ϕ x = ϕ 0 := by
  have hlc : IsLocallyConstant (fun x => φ (entryEquiv.symm x)) :=
    hφ.1.comp_continuous continuous_entryEquiv_symm
  have hcs : HasCompactSupport (fun x => φ (entryEquiv.symm x)) :=
    hφ.2.comp_homeomorph entryHomeo.symm
  exact ⟨fun x => φ (entryEquiv.symm x),
    funext fun M => congrArg φ (entryEquiv.symm_apply_apply M).symm, hlc.continuous, hcs,
    exists_support_ball _ hcs, exists_const_ball _ hlc⟩

theorem coefficient_trivial (u : Module.End ℂ ℂ) (g : GL (Fin 1) K2) :
    (Representation.trivial ℂ (GL (Fin 1) K2) ℂ).coefficient u g = u.finiteRankTrace := by
  have h : u ∘ₗ (Representation.trivial ℂ (GL (Fin 1) K2) ℂ) g = u := by
    ext
    simp
  rw [Representation.coefficient, h]

theorem finiteRankTrace_id : (LinearMap.id : Module.End ℂ ℂ).finiteRankTrace = 1 := by
  rw [LinearMap.finiteRankTrace]
  have hr : (LinearMap.id : ℂ →ₗ[ℂ] ℂ).restrict
      (fun x _ => LinearMap.mem_range_self LinearMap.id x) = LinearMap.id := by
    ext
    rfl
  rw [hr, LinearMap.trace_id, LinearMap.range_id, finrank_top, Module.finrank_self, Nat.cast_one]

/-- The test function `1_{F₂[[X]]}` on `F₂((X))`. -/
noncomputable def ind0 : K2 → ℂ := (ball 0).indicator fun _ => 1

theorem isLocallyConstant_ind0 : IsLocallyConstant ind0 := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro f
  filter_upwards [((isOpen_ball 0).preimage (continuous_const_add (-f))).mem_nhds
    (by simpa using zero_mem_ball 0)] with y hy
  have hy' : y = f + (-f + y) := by rw [add_neg_cancel_left]
  rw [hy']
  by_cases hf : f ∈ ball 0
  · rw [ind0, Set.indicator_of_mem ((add_mem_ball_iff hy).mpr hf), Set.indicator_of_mem hf]
  · rw [ind0, Set.indicator_of_notMem (mt (add_mem_ball_iff hy).mp hf),
      Set.indicator_of_notMem hf]

theorem ind0_sb : (fun M => ind0 (entryEquiv M)) ∈ Matrix.schwartzBruhat :=
  ⟨isLocallyConstant_ind0.comp_continuous continuous_entryEquiv,
    HasCompactSupport.intro (entryHomeo.isCompact_preimage.mpr (isCompact_ball 0))
      fun M hM => Set.indicator_of_notMem (s := ball 0) (a := entryEquiv M) hM fun _ => (1 : ℂ)⟩

theorem zc_ind0 (m : ℤ) :
    zc ind0 m = if 0 ≤ m then ((vol1 (ball 0)).toReal : ℂ) / 2 else 0 := by
  have hM : ∀ x ∉ ball 0, ind0 x = 0 := fun x hx => Set.indicator_of_notMem hx _
  have hN : ∀ x ∈ ball 0, ind0 x = ind0 0 := fun x hx => by
    rw [ind0, Set.indicator_of_mem hx, Set.indicator_of_mem (zero_mem_ball 0)]
  split_ifs with h
  · rw [zc_of_ge ind0 hN h, ind0, Set.indicator_of_mem (zero_mem_ball 0), mul_one]
  · exact zc_of_lt ind0 hM (not_le.mp h)

theorem one_sub_X_mul_zeta_ind0_coeff (c : ℂ) (k : ℤ) (f : GL (Fin 1) K2 → ℂ)
    (hf : ∀ g, f g = c) :
    (HahnSeries.ofPowerSeries ℤ ℂ ((1 - Polynomial.X : Polynomial ℂ) : PowerSeries ℂ) *
      Matrix.GeneralLinearGroup.godementJacquetZeta glMeasure (fun M => ind0 (entryEquiv M))
        f).coeff k = if k = 0 then c * (((vol1 (ball 0)).toReal : ℂ) / 2) else 0 := by
  have hM : ∀ x ∉ ball 0, ind0 x = 0 := fun x hx => Set.indicator_of_notMem hx _
  rw [coeff_one_sub_X_mul, zeta_coeff ind0 isLocallyConstant_ind0.continuous c f hf
      (bddBelow_zc ind0 hM), zeta_coeff ind0 isLocallyConstant_ind0.continuous c f hf
      (bddBelow_zc ind0 hM), zc_ind0, zc_ind0]
  split_ifs <;> first | (exfalso; omega) | ring

/-- Divisibility law of Tate's datum, for any coefficient constant in `g`. -/
theorem dvd_iff_aux (P : Polynomial ℂ) (F : Module.End ℂ ℂ → GL (Fin 1) K2 → ℂ)
    (hF : ∀ u g, F u g = u.finiteRankTrace) :
    (1 - Polynomial.X) ∣ P ↔ ∀ φ ∈ Matrix.schwartzBruhat,
      ∀ u ∈ (Representation.trivial ℂ (GL (Fin 1) K2) ℂ).smoothFiniteRankEnd,
      (HahnSeries.ofPowerSeries ℤ ℂ P *
        Matrix.GeneralLinearGroup.godementJacquetZeta glMeasure φ (F u)).support.Finite := by
  constructor
  · rintro ⟨Q, rfl⟩ φ hφ u -
    obtain ⟨ϕ, rfl, hϕ, -, ⟨M, hM⟩, ⟨N, hN⟩⟩ := sb_data φ hφ
    rw [Polynomial.coe_mul, map_mul, mul_comm (HahnSeries.ofPowerSeries ℤ ℂ _), mul_assoc]
    refine ((support_ofPowerSeries_finite Q).add ?_).subset HahnSeries.support_mul_subset
    refine (Set.finite_Icc M (N + 1)).subset fun k hk => ?_
    rw [HahnSeries.mem_support, coeff_one_sub_X_mul,
      zeta_coeff ϕ hϕ _ (F u) (hF u) (bddBelow_zc ϕ hM),
      zeta_coeff ϕ hϕ _ (F u) (hF u) (bddBelow_zc ϕ hM)] at hk
    refine ⟨not_lt.mp fun h => hk ?_, not_lt.mp fun h => hk ?_⟩
    · rw [zc_of_lt ϕ hM h, zc_of_lt ϕ hM (by omega), sub_self]
    · rw [zc_of_ge ϕ hN (by omega), zc_of_ge ϕ hN (by omega), sub_self]
  · intro h
    have hu : LinearMap.id ∈ (Representation.trivial ℂ (GL (Fin 1) K2) ℂ).smoothFiniteRankEnd :=
      ⟨inferInstance, ⊤, isOpen_univ, fun _ _ => by constructor <;> ext <;> simp⟩
    set Z := Matrix.GeneralLinearGroup.godementJacquetZeta glMeasure
      (fun M => ind0 (entryEquiv M)) (F LinearMap.id)
    set R : ℂ := ((vol1 (ball 0)).toReal : ℂ) / 2
    have hR : R ≠ 0 := div_ne_zero (by exact_mod_cast (measure_ball_zero_pos vol1).ne')
      two_ne_zero
    have hfin := h _ ind0_sb _ hu
    set s := HahnSeries.ofPowerSeries ℤ ℂ (P : PowerSeries ℂ) * Z
    have hZ : ∀ k, Z.coeff k = if 0 ≤ k then R else 0 := fun k => by
      have hM : ∀ x ∉ ball 0, ind0 x = 0 := fun x hx => Set.indicator_of_notMem hx _
      rw [zeta_coeff ind0 isLocallyConstant_ind0.continuous 1 _
        (fun g => (hF _ g).trans finiteRankTrace_id) (bddBelow_zc ind0 hM), zc_ind0, one_mul]
    have hneg : ∀ k < 0, s.coeff k = 0 := fun k hk => by
      by_contra hne
      obtain ⟨a, ha, b, hb, rfl⟩ := HahnSeries.support_mul_subset hne
      beta_reduce at hk
      have ha0 := support_ofPowerSeries_nonneg P ha
      have hb0 : 0 ≤ b := by
        by_contra hb'
        exact hb (by rw [hZ, if_neg hb'])
      omega
    have hdiff : ∀ n : ℕ, s.coeff n - s.coeff ((n : ℤ) - 1) = P.coeff n * R := fun n => by
      have h1 := coeff_one_sub_X_mul s n
      have h2 : HahnSeries.ofPowerSeries ℤ ℂ ((1 - Polynomial.X : Polynomial ℂ) : PowerSeries ℂ)
          * s = HahnSeries.ofPowerSeries ℤ ℂ (P : PowerSeries ℂ) * HahnSeries.C R := by
        have hc : HahnSeries.ofPowerSeries ℤ ℂ
            ((1 - Polynomial.X : Polynomial ℂ) : PowerSeries ℂ) * Z = HahnSeries.C R := by
          ext k
          rw [one_sub_X_mul_zeta_ind0_coeff 1 k (F LinearMap.id)
            (fun g => (hF _ g).trans finiteRankTrace_id), HahnSeries.C_apply,
            HahnSeries.coeff_single, one_mul]
          split_ifs <;> rfl
        show _ * (HahnSeries.ofPowerSeries ℤ ℂ (P : PowerSeries ℂ) * Z) = _
        rw [mul_left_comm, hc]
      rw [h2, coeff_ofPowerSeries_mul_C] at h1
      exact h1.symm
    obtain ⟨B, hB⟩ := hfin.bddAbove
    obtain ⟨n, hn1, hn2⟩ : ∃ n : ℕ, B.toNat + 2 ≤ n ∧ P.natDegree + 1 ≤ n :=
      ⟨_, le_max_left _ _, le_max_right _ _⟩
    have hsum : ∑ i ∈ Finset.range n, P.coeff i * R = s.coeff ((n : ℤ) - 1) := by
      have := Finset.sum_range_sub (fun i : ℕ => s.coeff ((i : ℤ) - 1)) n
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Nat.cast_zero, zero_sub,
        hneg (-1) (by norm_num), sub_zero] at this
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => (hdiff i).symm
    have hzero : s.coeff ((n : ℤ) - 1) = 0 := by
      by_contra hne
      have := hB hne
      omega
    have heval : P.eval 1 = 0 := by
      rw [Polynomial.eval_eq_sum_range' (show P.natDegree < n by omega)]
      simp only [one_pow, mul_one]
      rw [← Finset.sum_mul, hzero] at hsum
      exact (mul_eq_zero.mp hsum).resolve_right hR
    have hdvd : (Polynomial.X - Polynomial.C 1) ∣ P := Polynomial.dvd_iff_isRoot.mpr heval
    rw [show (1 : Polynomial ℂ) - Polynomial.X = -(Polynomial.X - Polynomial.C 1) by simp]
    exact (neg_dvd).mpr hdvd

/-- The residue field of `F₂((X))` has two elements. -/
theorem card_residueField : Nat.card (Valued.ResidueField K2) = 2 := by
  have hlt : ∀ y : Valued.integer K2, (∀ n < 1, (y : K2).coeff n = 0) →
      IsLocalRing.residue (Valued.integer K2) y = 0 := fun y hy => by
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      Valuation.Integer.not_isUnit_iff_valuation_lt_one]
    refine lt_of_le_of_lt (mem_ball_iff.mpr hy) ?_
    rw [← exp_zero, exp_lt_exp]
    norm_num
  rw [Nat.card_eq_two_iff]
  refine ⟨0, 1, zero_ne_one, Set.eq_univ_of_forall fun r => ?_⟩
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
  have hx1 : Valued.v (x : K2) ≤ 1 := x.2
  have hx0 : ∀ n < 0, (x : K2).coeff n = 0 := mem_ball_iff.mp (by rw [ball_zero]; exact hx1)
  rcases (show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide) ((x : K2).coeff 0) with h | h
  · left
    exact hlt x fun n hn => by
      rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp (show n < 0 + 1 by omega)) with h' | rfl
      · exact hx0 n h'
      · exact h
  · right
    rw [Set.mem_singleton_iff, ← sub_eq_zero, ← map_one (IsLocalRing.residue (Valued.integer K2)),
      ← map_sub]
    exact hlt _ fun n hn => by
      show ((x : K2) - 1).coeff n = 0
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_one]
      rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp (show n < 0 + 1 by omega)) with h' | rfl
      · rw [hx0 n h', if_neg h'.ne, sub_zero]
      · rw [h, if_pos rfl, sub_self]

/-- **Tate's datum** (Godement–Jacquet for `n = 1`): the trivial character of
`GL_1(F₂((X)))`, the residue character `ψ(f) = (-1)^{res f}` (conductor `0`), the Haar measure
`Measure.addHaar` on `M_1` and the measure `|x|⁻¹ dx` (`glMeasure`) on `GL_1`:
`L(π; t)⁻¹ = L(π̌; t)⁻¹ = 1 - t`, `ε = 1`, `a(π, ψ) = 0`. The functional equation is proved for
every Schwartz–Bruhat `φ` through the ball integrals `A_j = ∫_{X^j F₂[[X]]} φ`, using
`∫_{X^j F₂[[X]]} φ̂ = 2^{-j} A_{-j}` (Fubini and the character integral over a ball). -/
noncomputable def tateDatum :
    (Representation.trivial ℂ (GL (Fin 1) K2) ℂ).GodementJacquetFactors residueChar
      Measure.addHaar glMeasure where
  L := 1 - Polynomial.X
  Lv := 1 - Polynomial.X
  ε := 1
  exponent := 0
  L_coeff_zero := by simp
  Lv_coeff_zero := by simp
  ε_ne_zero := one_ne_zero
  L_dvd_iff P := dvd_iff_aux P _ fun u g => coefficient_trivial u g
  Lv_dvd_iff P := dvd_iff_aux P (fun u g => _) fun u g => coefficient_trivial u g⁻¹
  zeta_ne_zero := by
    refine ⟨_, ind0_sb, LinearMap.id,
      ⟨inferInstance, ⊤, isOpen_univ, fun _ _ => by constructor <;> ext <;> simp⟩, fun h => ?_⟩
    have hM : ∀ x ∉ ball 0, ind0 x = 0 := fun x hx => Set.indicator_of_notMem hx _
    have := congrArg (fun z : LaurentSeries ℂ => z.coeff 0) h
    simp only [HahnSeries.coeff_zero] at this
    rw [zeta_coeff ind0 isLocallyConstant_ind0.continuous 1 _
      (fun g => (coefficient_trivial _ g).trans finiteRankTrace_id) (bddBelow_zc ind0 hM),
      zc_ind0, if_pos le_rfl, one_mul] at this
    exact div_ne_zero (by exact_mod_cast (measure_ball_zero_pos vol1).ne') two_ne_zero this
  functional_equation φ hφ u _ k := by
    obtain ⟨ϕ, rfl, hϕ, hϕc, ⟨M, hM⟩, ⟨N, hN⟩⟩ := sb_data φ hφ
    have hc : ∀ g, (Representation.trivial ℂ (GL (Fin 1) K2) ℂ).coefficient u g⁻¹ =
        u.finiteRankTrace := fun g => coefficient_trivial u g⁻¹
    rw [fourierTransform_eq ϕ hϕ, card_residueField, coeff_one_sub_X_mul, coeff_one_sub_X_mul,
      zeta_coeff (fhat1 ϕ) (continuous_const.mul (continuous_fhat vol1 ϕ hM)) _ _ hc
        (bddBelow_zc_fhat1 ϕ hϕ hϕc hN),
      zeta_coeff (fhat1 ϕ) (continuous_const.mul (continuous_fhat vol1 ϕ hM)) _ _ hc
        (bddBelow_zc_fhat1 ϕ hϕ hϕc hN),
      zeta_coeff ϕ hϕ _ _ (coefficient_trivial u) (bddBelow_zc ϕ hM),
      zeta_coeff ϕ hϕ _ _ (coefficient_trivial u) (bddBelow_zc ϕ hM),
      zc_fhat1 ϕ hϕ hϕc, zc_fhat1 ϕ hϕ hϕc, zc, zc, sub_zero, neg_neg,
      show -(-k - 1) = k + 1 by ring, show k + 1 - 1 = k by ring, show k - 1 + 1 = k by ring,
      zpow_sub_one₀ two_ne_zero]
    push_cast
    ring

/-- The type of Tate's datum for the trivial character of `GL_1(F₂((X)))`, for the residue
character and Haar measures on `M_1` and `GL_1` (expected `L = L̃ = 1 - t`, `ε = 1`, `a = 0`). `tateDatum` inhabits the same
structure with `glMeasure = |x|⁻¹ dx` in place of `Measure.haar` (the two are not identified
here). -/
abbrev TateTrivialCharDatum : Type :=
  (Representation.trivial ℂ (GL (Fin 1) K2) ℂ).GodementJacquetFactors residueChar
    Measure.addHaar Measure.haar

end RT.Witnesses.NumberTheory.Automorphic.GodementJacquet
