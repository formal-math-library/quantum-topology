/-
Tests for the simplicial volume of an open manifold.
-/
import Canon.TopManifold.OpenSimplicialVolume
import Canon.TopManifold.SimplicialVolume.Sanity
import Canon.TopManifold.ROrientation.Sanity
import Canon.Lemmas.TopManifold.ChainCoefficient
import Canon.Lemmas.TopManifold.RelativeFundamentalClassExists

/-!
# Tests for `TopManifold.openSimplicialVolume`

* on the circle `ℝ / ℤ`, which is compact, the loops winding `k` times with coefficient `1 / k`
  are locally finite fundamental cycles, and the volume is `0`
  (`isLocallyFiniteFundamentalCycle_circle`, `openSimplicialVolume_circle`);
* on the line, whose fundamental cycles need infinitely many simplices with total coefficient at
  least one over each point, it is `∞` for both orientations (`openSimplicialVolume_line`);
* the zero chain is no fundamental cycle of the line (`not_isLocallyFiniteFundamentalCycle_zero`);
* opposite orientations have the same volume (`openSimplicialVolume_eq_of_neg`);
* on a compact space the fundamental cycles are finite chains, so for a compact manifold without
  boundary the volume is the simplicial volume
  (`finite_support_of_isLocallyFiniteFundamentalCycle`, `openSimplicialVolume_eq_simplicialVolume`).
-/

namespace TopManifold

universe u

open AlgebraicTopology CategoryTheory Opposite Simplicial Set

/-! ### The circle -/

/-- The orientation of the circle by the loop that winds once. -/
noncomputable def circleOrientation : ROrientation ℤ (0 + 1) UnitAddCircle where
  toFun x := ⟨relativeHomology.ofChain ℤ univ {x}ᶜ (subset_univ _) 1 (circleChain ℤ ![0, 1]),
    span_cycleClass_circleChain ℤ x⟩
  locally_consistent x := by
    have hcyc : ∀ B : Set UnitAddCircle,
        IsCycleModulo ℤ univ B (subset_univ _) 1 (circleChain ℤ ![0, 1]) := fun B =>
      isCycle_toRelativeChainComplex_circleChain_one ℤ B (a := 0) (b := 1) (m := 1) (by norm_num)
    have hres : ∀ y (hy : y ∈ (univ : Set UnitAddCircle)),
        (homologyAlong.restrict ℤ (singleton_subset_iff.2 hy) 1).hom
          (relativeHomology.ofChain ℤ univ (univ : Set UnitAddCircle)ᶜ (subset_univ _) 1
            (circleChain ℤ ![0, 1])) =
        relativeHomology.ofChain ℤ univ {y}ᶜ (subset_univ _) 1 (circleChain ℤ ![0, 1]) := by
      intro y hy
      unfold homologyAlong.restrict relativeHomology.ofChain
      refine (relativeHomology.map_cycleClass ℤ (subset_univ _) 1 (ContinuousMap.id UnitAddCircle)
        (subset_univ _) (mapsTo_univ _ _) _ _ (hcyc _)).trans ?_
      have e : ((singularChainMap ℤ (restrictPair (ContinuousMap.id UnitAddCircle)
          (mapsTo_univ _ _ : MapsTo (ContinuousMap.id UnitAddCircle) univ univ))).f 1).hom
          (circleChain ℤ ![0, 1]) = circleChain ℤ ![0, 1] := by
        unfold circleChain
        rw [singularChainComplexB.map_ofSimplex]
        rfl
      rw [e]
    refine ⟨univ, isOpen_univ, mem_univ x, _, fun y hy => ?_, hres⟩
    rw [hres y hy]
    exact span_cycleClass_circleChain ℤ y

open Classical in
/-- The loop winding `k` times with coefficient `1 / k`, as a coefficient function. -/
noncomputable def windingCoefficient (k : ℕ) : C(stdSimplex ℝ (Fin (0 + 2)), UnitAddCircle) → ℝ :=
  fun σ => if σ = circleAffineSimplex ![0, (k : ℝ)] then (k : ℝ)⁻¹ else 0

/-- **Example.**  The loop winding `k ≥ 1` times with coefficient `1 / k` is a locally finite
fundamental cycle of the circle. -/
theorem isLocallyFiniteFundamentalCycle_circle (k : ℕ) (hk : k ≠ 0) :
    IsLocallyFiniteFundamentalCycle circleOrientation (windingCoefficient k) := by
  classical
  set s : C(stdSimplex ℝ (Fin (0 + 2)), UnitAddCircle) := circleAffineSimplex ![0, (k : ℝ)] with hs
  have hsum : ∀ (S : Set C(stdSimplex ℝ (Fin (0 + 2)), UnitAddCircle)) {A : Type}
      [AddCommMonoid A] (f : C(stdSimplex ℝ (Fin (0 + 2)), UnitAddCircle) → A),
      (∀ σ, σ ≠ s → f σ = 0) → ∑ᶠ σ ∈ S, f σ = if s ∈ S then f s else 0 := by
    intro S A _ f hf
    rw [finsum_mem_def, finsum_eq_single _ s fun σ hσ => by
      rw [indicator_apply]
      split_ifs
      · exact hf σ hσ
      · rfl, indicator_apply]
  refine ⟨fun K _ => (finite_singleton s).subset fun σ hσ => ?_, fun τ => ?_, fun x => ?_⟩
  · by_contra hne
    exact hσ.1 (if_neg hne)
  · rw [Fin.sum_univ_two, hsum _ (windingCoefficient k) (fun σ h => if_neg h),
      hsum _ (windingCoefficient k) (fun σ h => if_neg h)]
    have hface : s.comp (stdFace 0) = s.comp (stdFace 1) := by
      rw [hs, circleAffineSimplex_comp_stdFace, circleAffineSimplex_comp_stdFace]
      have h0 : ![0, (k : ℝ)] ∘ (0 : Fin 2).succAbove = fun i => ![(0 : ℝ)] i + ((k : ℤ) : ℝ) := by
        ext i
        fin_cases i
        simp
      have h1 : ![0, (k : ℝ)] ∘ (1 : Fin 2).succAbove = ![(0 : ℝ)] := by
        ext i
        fin_cases i
        rfl
      rw [h0, h1, circleAffineSimplex_add_intCast]
    simp only [mem_ofPred_eq, hface]
    split_ifs <;> simp
  · have hx : x ∈ range s := by
      obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective x
      have hk' : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
      let t : unitInterval := ⟨Int.fract b / k, div_nonneg (Int.fract_nonneg b) hk'.le,
        (div_le_one hk').2 ((Int.fract_lt_one b).le.trans (Nat.one_le_cast.2
          (Nat.pos_of_ne_zero hk)))⟩
      refine ⟨stdSimplexHomeomorphUnitInterval.symm t, ?_⟩
      have ht : (stdSimplexHomeomorphUnitInterval.symm t : stdSimplex ℝ (Fin 2)) 1 =
          Int.fract b / k := by
        rfl
      rw [hs, circleAffineSimplex_apply, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add]
      rw [ht, mul_div_cancel₀ _ hk'.ne']
      show QuotientAddGroup.mk _ = QuotientAddGroup.mk b
      rw [QuotientAddGroup.eq]
      exact ⟨⌊b⌋, by simp; linarith [Int.floor_add_fract b]⟩
    refine ⟨circleChain ℤ ![0, 1], isCycle_toRelativeChainComplex_circleChain_one ℤ _ (a := 0)
      (b := 1) (m := 1) (by norm_num), rfl, ?_⟩
    rw [hsum _ _ (fun σ h => by rw [windingCoefficient, if_neg h, zero_smul]), if_pos (show s ∈ _
      from hx), windingCoefficient, if_pos rfl]
    have hP : singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set UnitAddCircle) 1
        (circleChain ℤ ![0, 1]) = circleChain ℝ ![0, 1] :=
      singularChainComplexB.changeCoeff_ofSimplex _ _
    rw [hP]
    obtain ⟨w, hw⟩ := exists_d_eq_inv_smul_circleChain_sub k hk
    exact (cycleClass_toRelativeChainComplex_eq_of_d_eq ℝ univ _ (subset_univ _) 1
      (isCycle_toRelativeChainComplex_circleChain_one ℝ _ (a := 0) (b := 1) (m := 1) (by norm_num))
      hw).2

/-- **Example.**  The volume of the circle is `0`, as is its simplicial volume. -/
theorem openSimplicialVolume_circle : openSimplicialVolume circleOrientation = 0 := by
  classical
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε from hε)
  refine iInf₂_le_of_le _ (isLocallyFiniteFundamentalCycle_circle (k + 1) (Nat.succ_ne_zero k)) ?_
  rw [tsum_eq_single (circleAffineSimplex ![0, ((k + 1 : ℕ) : ℝ)])
    (fun σ hσ => by rw [windingCoefficient, if_neg hσ, abs_zero, ENNReal.ofReal_zero]),
    windingCoefficient, if_pos rfl, zero_add, ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [abs_of_nonneg (by positivity), Nat.cast_succ, inv_eq_one_div]
  exact hk.le

/-! ### The line -/

/-- The coboundary of the indicator of the points after `x` on the line: it is bounded by one on
each simplex, and vanishes on boundaries and on the simplices off `x`. -/
theorem exists_crossing (x : EuclideanSpace ℝ (Fin 1)) :
    ∃ φ : (singularChainComplexB ℝ (univ : Set (EuclideanSpace ℝ (Fin 1)))).X 1 →ₗ[ℝ] ℝ,
      (∀ e, φ (((singularChainComplexB ℝ (univ : Set (EuclideanSpace ℝ (Fin 1)))).d 2 1).hom e)
        = 0) ∧
      (∀ τ, φ (singularChainComplexB.ofSimplex ℝ 1 τ) =
        (if x 0 < (τ (stdSimplex.vertex 1)).1 0 then 1 else 0) -
          (if x 0 < (τ (stdSimplex.vertex 0)).1 0 then 1 else 0)) ∧
      (∀ τ : C(stdSimplex ℝ (Fin 2), (univ : Set (EuclideanSpace ℝ (Fin 1)))),
        (∀ t, ((τ t).1 : EuclideanSpace ℝ (Fin 1)) ≠ x) →
          φ (singularChainComplexB.ofSimplex ℝ 1 τ) = 0) := by
  obtain ⟨φ, hφ, hd⟩ := exists_linearMap_sub_vertex
    fun p : ↥(univ : Set (EuclideanSpace ℝ (Fin 1))) => if x 0 < p.1 0 then (1 : ℝ) else 0
  refine ⟨φ, hd, hφ, fun τ hτ => ?_⟩
  have hne : ∀ t, (τ t).1 0 ≠ x 0 := fun t h => hτ t (by
    ext i
    fin_cases i
    exact h)
  have hcont : Continuous fun t => (τ t).1 0 := by fun_prop
  have hside : ∀ a b, (τ a).1 0 < x 0 → x 0 < (τ b).1 0 → False := fun a b ha hb => by
    obtain ⟨t, ht⟩ := intermediate_value_univ a b hcont ⟨ha.le, hb.le⟩
    exact hne t ht
  rw [hφ]
  rcases lt_or_gt_of_ne (hne (stdSimplex.vertex 1)) with h1 | h1 <;>
    rcases lt_or_gt_of_ne (hne (stdSimplex.vertex 0)) with h0 | h0
  · rw [if_neg (not_lt.2 h1.le), if_neg (not_lt.2 h0.le), sub_self]
  · exact (hside _ _ h1 h0).elim
  · exact (hside _ _ h0 h1).elim
  · rw [if_pos h1, if_pos h0, sub_self]

/-- A fundamental cycle of the line crosses each point with total coefficient at least one: for
every point the absolute values of the coefficients of the simplices through it add up to at
least one. -/
theorem one_le_sum_abs_through {μ : ROrientation ℤ (0 + 1) (EuclideanSpace ℝ (Fin 1))}
    {c : C(stdSimplex ℝ (Fin (0 + 2)), EuclideanSpace ℝ (Fin 1)) → ℝ}
    (hc : IsLocallyFiniteFundamentalCycle μ c) (x : EuclideanSpace ℝ (Fin 1))
    (F : Finset C(stdSimplex ℝ (Fin (0 + 2)), EuclideanSpace ℝ (Fin 1)))
    (hF : ∀ σ, c σ ≠ 0 → x ∈ range σ → σ ∈ F) : 1 ≤ ∑ σ ∈ F, |c σ| := by
  classical
  obtain ⟨φ, hd, hφ, hoff⟩ := exists_crossing x
  obtain ⟨c₁, hc₁, hμ, hR⟩ := hc.2.2 x
  have hle : ∀ τ, |φ (singularChainComplexB.ofSimplex ℝ 1 τ)| ≤ 1 := fun τ => by
    rw [hφ]
    split_ifs <;> norm_num
  have hB : ∀ b, φ (((inclusionChainMap ℝ (univ : Set (EuclideanSpace ℝ (Fin 1))) {x}ᶜ
      (subset_univ _)).f 1).hom b) = 0 := fun b => by
    rw [linearMap_singularChain_eq_sum ℝ 1 φ]
    refine Finset.sum_eq_zero fun σ hσ => ?_
    beta_reduce
    rw [hoff _ fun t => forall_mem_of_mem_support_inclusionChainMap ℝ 1 _ _ _ b σ hσ t, smul_zero]
  have heq : ∀ a b : (singularChainComplexB ℝ (univ : Set (EuclideanSpace ℝ (Fin 1)))).X 1,
      IsCycleModulo ℝ univ {x}ᶜ (subset_univ _) 1 a →
      IsCycleModulo ℝ univ {x}ᶜ (subset_univ _) 1 b →
      relativeHomology.ofChain ℝ univ {x}ᶜ (subset_univ _) 1 a =
        relativeHomology.ofChain ℝ univ {x}ᶜ (subset_univ _) 1 b → φ a = φ b := by
    intro a b ha hb hab
    obtain ⟨e, i, hei⟩ := exists_sub_eq_d_add_inclusionChainMap ℝ 1 _ _ (subset_univ _) a b ha hb
      hab
    rw [← sub_eq_zero, ← map_sub, hei, map_add, hd, hB, add_zero]
  have hchange : ∀ a : (singularChainComplexB ℤ (univ : Set (EuclideanSpace ℝ (Fin 1)))).X 1,
      IsCycleModulo ℤ univ {x}ᶜ (subset_univ _) 1 a → IsCycleModulo ℝ univ {x}ᶜ (subset_univ _) 1
        (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) _ 1 a) := fun a ha => by
    unfold IsCycleModulo
    rw [← relativeChainComplex.changeCoeff_toRelativeChainComplex]
    exact IsCycle.map_addMonoidHom _
      (fun _ x => relativeChainComplex.changeCoeff_d (Int.castRingHom ℝ) (subset_univ _) x) ha
  -- the crossing number of `c₁` is an integer
  have hint : ∃ m : ℤ, φ (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) _ 1 c₁) = m := by
    have h0 : ∀ τ, ∃ m : ℤ, φ (singularChainComplexB.ofSimplex ℝ 1 τ) = m := fun τ => by
      rw [hφ]
      split_ifs
      · exact ⟨0, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨-1, by norm_num⟩
      · exact ⟨0, by norm_num⟩
    choose m hm using h0
    refine ⟨(singularChainLinearEquivFinsupp ℤ _ 1 c₁).sum fun σ r =>
      r * m (TopCat.toSSetObjEquiv (TopCat.of _) (op ⦋1⦌) σ), ?_⟩
    conv_lhs => rw [singularChain_eq_sum_smul_ofSimplex ℤ 1 c₁]
    simp only [Finsupp.sum, map_sum, singularChainComplexB.changeCoeff_smul,
      singularChainComplexB.changeCoeff_ofSimplex, map_smul, smul_eq_mul, hm, Int.cast_sum,
      Int.cast_mul, eq_intCast]
  -- and it divides that of a segment through the point
  have hne : φ (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) _ 1 c₁) ≠ 0 := by
    let seg : C(stdSimplex ℝ (Fin 2), (univ : Set (EuclideanSpace ℝ (Fin 1)))) :=
      ⟨fun t => ⟨x + (2 * t.1 1 - 1) • EuclideanSpace.single 0 1, mem_univ _⟩, by
        have h1 : Continuous fun t : stdSimplex ℝ (Fin 2) => t.1 1 :=
          (continuous_apply 1).comp continuous_subtype_val
        exact (continuous_const.add
          (((continuous_const.mul h1).sub continuous_const).smul continuous_const)).subtype_mk _⟩
    have hv1 : (seg (stdSimplex.vertex 1)).1 0 = x 0 + 1 := by simp [seg, stdSimplex.vertex]; norm_num
    have hv0 : (seg (stdSimplex.vertex 0)).1 0 = x 0 - 1 := by simp [seg, stdSimplex.vertex]; ring
    have hseg : φ (singularChainComplexB.ofSimplex ℝ 1 seg) = 1 := by
      rw [hφ, hv1, hv0, if_pos (by linarith), if_neg (by linarith), sub_zero]
    have hends : ∀ (i : Fin 2) (t : stdSimplex ℝ (Fin 1)), (seg (stdFace i t)).1 ≠ x := by
      intro i t h
      have h' := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h
      rw [stdFace_zero_apply] at h'
      fin_cases i
      · simp only [Fin.zero_eta, Fin.succAbove_zero] at h'
        have : (seg (stdSimplex.vertex 1)).1 0 = x 0 := h'
        linarith
      · have : (seg (stdSimplex.vertex 0)).1 0 = x 0 := h'
        linarith
    have hcycZ : IsCycleModulo ℤ univ {x}ᶜ (subset_univ _) 1
        (singularChainComplexB.ofSimplex ℤ 1 seg) :=
      isCycle_toRelativeChainComplex_ofSimplex ℤ univ {x}ᶜ (subset_univ _) 0
        ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥(univ : Set (EuclideanSpace ℝ (Fin 1))),
          EuclideanSpace ℝ (Fin 1))).comp seg) (fun _ => mem_univ _) hends
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.1 ((μ.toFun x).span_eq_top.ge
      (Submodule.mem_top (x := relativeHomology.ofChain ℤ univ {x}ᶜ (subset_univ _) 1
        (singularChainComplexB.ofSimplex ℤ 1 seg))))
    rw [← hμ] at hk
    have hkc : IsCycleModulo ℤ univ {x}ᶜ (subset_univ _) 1 (k • c₁) := by
      unfold IsCycleModulo
      rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℤ]
      exact IsCycle.smul ℤ 1 _ hc₁
    have hk' : relativeHomology.ofChain ℤ univ {x}ᶜ (subset_univ _) 1 (k • c₁) =
        relativeHomology.ofChain ℤ univ {x}ᶜ (subset_univ _) 1
          (singularChainComplexB.ofSimplex ℤ 1 seg) := by
      rw [← hk]
      unfold relativeHomology.ofChain
      rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℤ]
      exact cycleClass_smul ℤ 1 _ _ hc₁
    have h1 := heq _ _ (hchange _ hkc) (hchange _ hcycZ)
      (ofChain_changeCoeff_eq_of_ofChain_eq univ _ (subset_univ _) 1 _ _ hkc hcycZ hk')
    rw [singularChainComplexB.changeCoeff_ofSimplex, hseg, map_zsmul, map_zsmul] at h1
    intro h0
    rw [h0, smul_zero] at h1
    exact zero_ne_one h1
  -- the crossing number of `c₁` is that of the simplices through `x`
  let S : Set C(stdSimplex ℝ (Fin (0 + 2)), EuclideanSpace ℝ (Fin 1)) := {σ | x ∈ range σ}
  have hsumEq : (∑ᶠ σ ∈ S, c σ • singularChainComplexB.ofSimplex ℝ 1
      (corestrict σ (univ : Set (EuclideanSpace ℝ (Fin 1))) fun _ => mem_univ _)) =
      ∑ σ ∈ F.filter (fun σ : C(stdSimplex ℝ (Fin (0 + 2)), EuclideanSpace ℝ (Fin 1)) => x ∈ range σ),
        c σ • singularChainComplexB.ofSimplex ℝ 1
        (corestrict σ (univ : Set (EuclideanSpace ℝ (Fin 1))) fun _ => mem_univ _) := by
    refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
    ext σ
    simp only [mem_inter_iff, Function.mem_support, Finset.coe_filter, mem_ofPred_eq]
    exact ⟨fun h => ⟨⟨hF σ (fun h0 => h.2 (by rw [h0, zero_smul])) h.1, h.1⟩, h.2⟩,
      fun h => ⟨h.1.2, h.2⟩⟩
  by_cases hcyc : IsCycleModulo ℝ univ {x}ᶜ (subset_univ _) 1
      (∑ᶠ σ ∈ S, c σ • singularChainComplexB.ofSimplex ℝ 1
        (corestrict σ (univ : Set (EuclideanSpace ℝ (Fin 1))) fun _ => mem_univ _))
  · have h1 := heq _ _ hcyc (hchange _ hc₁) hR
    obtain ⟨m, hm⟩ := hint
    rw [hm] at hne h1
    have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
      have : m ≠ 0 := by exact_mod_cast hne
      exact_mod_cast Int.one_le_abs this
    refine hm1.trans ?_
    rw [← h1, hsumEq, map_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _) |>.trans' (Finset.sum_le_sum ?_))
    intro σ _
    rw [map_smul, smul_eq_mul, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hle _)
  · exfalso
    have h0 := hR
    unfold relativeHomology.ofChain at h0
    rw [cycleClass_of_not_isCycle ℝ 1 _ hcyc] at h0
    have hz : IsCycleModulo ℝ univ {x}ᶜ (subset_univ _) 1
        (0 : (singularChainComplexB ℝ (univ : Set (EuclideanSpace ℝ (Fin 1)))).X 1) := by
      unfold IsCycleModulo
      rw [map_zero]
      exact IsCycle.zero ℝ 1
    have h1 := heq 0 _ hz (hchange _ hc₁) (by
      unfold relativeHomology.ofChain
      rw [map_zero, cycleClass_zero ℝ 1]
      exact h0)
    rw [map_zero] at h1
    exact hne h1.symm

/-- **Example.**  The volume of the line is `∞`. -/
theorem openSimplicialVolume_line
    (μ : ROrientation ℤ (0 + 1) (EuclideanSpace ℝ (Fin 1))) : openSimplicialVolume μ = ⊤ := by
  classical
  refine top_le_iff.1 (le_iInf₂ fun c hc => top_le_iff.2 ?_)
  by_contra hfin
  obtain ⟨G, hG⟩ := (ENNReal.tendsto_tsum_compl_atTop_zero hfin).eventually
    (gt_mem_nhds (show (0 : ENNReal) < ENNReal.ofReal (1 / 2) by simp)) |>.exists
  -- a point off the finitely many simplices of `G`
  obtain ⟨x, hx⟩ : ∃ x : EuclideanSpace ℝ (Fin 1), ∀ σ ∈ G, x ∉ range σ := by
    obtain ⟨R, hR⟩ := ((G.finite_toSet.isCompact_biUnion fun σ _ =>
      isCompact_range σ.continuous).isBounded).exists_norm_le
    refine ⟨EuclideanSpace.single 0 (|R| + 1), fun σ hσ hmem => ?_⟩
    have h := hR _ (mem_biUnion (Finset.mem_coe.2 hσ) hmem)
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
    linarith [le_abs_self R]
  let F := (hc.1 {x} isCompact_singleton).toFinset
  have hFmem : ∀ σ, c σ ≠ 0 → x ∈ range σ → σ ∈ F := fun σ h1 h2 =>
    (hc.1 {x} isCompact_singleton).mem_toFinset.2 ⟨h1, x, h2, rfl⟩
  have hdis : ∀ σ ∈ F, σ ∉ G := fun σ hσ hG' => by
    obtain ⟨-, y, hy1, hy2⟩ := (hc.1 {x} isCompact_singleton).mem_toFinset.1 hσ
    exact hx σ hG' (mem_singleton_iff.1 hy2 ▸ hy1)
  have h1 := one_le_sum_abs_through hc x F hFmem
  have h2 : ENNReal.ofReal (∑ σ ∈ F, |c σ|) ≤ ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
    refine le_trans ?_ hG.le
    exact (Finset.sum_attach F _).symm.trans_le ((Finset.sum_map F.attach
      ⟨fun σ : F => (⟨σ.1, hdis σ.1 σ.2⟩ : {σ // σ ∉ G}), fun a b h =>
        Subtype.ext (congrArg (fun z => z.1) h)⟩
      (fun σ : {σ // σ ∉ G} => ENNReal.ofReal |c σ|)).symm.trans_le (ENNReal.sum_le_tsum _))
  linarith [(ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 h2]

/-- **Non-example.**  The zero chain is no locally finite fundamental cycle of the line. -/
theorem not_isLocallyFiniteFundamentalCycle_zero
    (μ : ROrientation ℤ (0 + 1) (EuclideanSpace ℝ (Fin 1))) :
    ¬ IsLocallyFiniteFundamentalCycle μ (fun _ => 0) := fun h => by
  have h1 := one_le_sum_abs_through h 0 ∅ (fun σ h0 _ => absurd rfl h0)
  norm_num at h1

/-- The line has orientations. -/
theorem nonempty_rOrientation_line :
    Nonempty (ROrientation ℤ (0 + 1) (EuclideanSpace ℝ (Fin 1))) :=
  nonempty_rOrientation_euclideanSpace ℤ 1

/-! ### Reversing the orientation -/

/-- **Reversing the orientation.**  Two orientations which are opposite at every point give the
same volume. -/
theorem openSimplicialVolume_eq_of_neg {n : ℕ} {M : Type u} [TopologicalSpace M]
    {μ ν : ROrientation ℤ (n + 1) M} (hν : ∀ x, (ν.toFun x).val = -(μ.toFun x).val) :
    openSimplicialVolume ν = openSimplicialVolume μ := by
  have key : ∀ {μ ν : ROrientation ℤ (n + 1) M}, (∀ x, (ν.toFun x).val = -(μ.toFun x).val) →
      openSimplicialVolume ν ≤ openSimplicialVolume μ := by
    intro μ ν hν
    refine le_iInf₂ fun c hc => iInf₂_le_of_le (fun σ => -c σ)
      ⟨fun K hK => ?_, fun τ => ?_, fun x => ?_⟩ (by simp only [abs_neg, le_refl])
    · simpa only [neg_ne_zero] using hc.1 K hK
    · simpa only [finsum_neg_distrib, mul_neg, Finset.sum_neg_distrib, neg_eq_zero] using hc.2.1 τ
    · obtain ⟨c₁, hc₁, hμ, hR⟩ := hc.2.2 x
      refine ⟨-c₁, ?_, ?_, ?_⟩
      · unfold IsCycleModulo
        rw [map_neg]
        exact IsCycle.neg ℤ _ hc₁
      · rw [hν x, ← hμ, ofChain_neg]
      · simp only [neg_smul, finsum_neg_distrib, map_neg, ofChain_neg, hR]
  exact le_antisymm (key hν) (key fun x => by rw [hν x, neg_neg])

/-! ### Compact manifolds -/

/-- **Compact spaces.**  A locally finite fundamental cycle of a compact space is a finite
chain. -/
theorem finite_support_of_isLocallyFiniteFundamentalCycle (n : ℕ) (M : Type) [TopologicalSpace M]
    [CompactSpace M] (μ : ROrientation ℤ (n + 1) M) (c : C(stdSimplex ℝ (Fin (n + 2)), M) → ℝ)
    (hc : IsLocallyFiniteFundamentalCycle μ c) : {σ | c σ ≠ 0}.Finite :=
  (hc.1 univ isCompact_univ).subset fun σ h =>
    ⟨h, σ (stdSimplex.vertex 0), mem_range_self _, mem_univ _⟩

variable {n : ℕ} {M : Type u} [TopologicalSpace M]

/-- The norm of a chain is the sum of the absolute values of its coefficients. -/
theorem tsum_ofReal_abs_chainCoefficient (k : ℕ)
    (C : (singularChainComplexB ℝ (univ : Set M)).X k) :
    ∑' σ, ENNReal.ofReal |chainCoefficient k C σ| =
      ENNReal.ofReal (relativeChainNorm (univ : Set M) univᶜ k C) := by
  rw [compl_univ, relativeChainNorm_empty, Finsupp.sum,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _,
    ← tsum_eq_sum (L := SummationFilter.unconditional _)
      (f := fun s => ENNReal.ofReal |singularChainLinearEquivFinsupp ℝ (univ : Set M) k C s|)
      (s := (singularChainLinearEquivFinsupp ℝ (univ : Set M) k C).support)
      fun s hs => by rw [Finsupp.notMem_support_iff.1 hs, abs_zero, ENNReal.ofReal_zero]]
  exact (Equiv.ofBijective _ (bijective_simplexToUniv k)).tsum_eq
    fun s => ENNReal.ofReal |singularChainLinearEquivFinsupp ℝ (univ : Set M) k C s|

/-- **Compact manifolds.**  For a compact manifold the volume is the `ℓ¹` norm of its
fundamental class with real coefficients. -/
theorem openSimplicialVolume_eq_gromovNorm [CompactSpace M] (hM : IsTopologicalManifold (n + 1) M)
    (ν : ROrientation ℤ (n + 1) M) (c₀ : (singularChainComplexB ℤ (univ : Set M)).X (n + 1))
    (hc₀ : IsCycleModulo ℤ univ (univ : Set M)ᶜ (subset_univ _) (n + 1) c₀)
    (hν : ∀ x, relativeHomology.ofChain ℤ univ {x}ᶜ (subset_univ _) (n + 1) c₀ =
      (ν.toFun x).val) :
    openSimplicialVolume ν = ENNReal.ofReal
      (relativeHomology.gromovNorm univ (univ : Set M)ᶜ (subset_univ _) (n + 1)
        (relativeHomology.ofChain ℝ univ (univ : Set M)ᶜ (subset_univ _) (n + 1)
          (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set M) (n + 1) c₀))) := by
  classical
  set P := singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set M) (n + 1) c₀
    with hP
  have hd₀ := d_eq_zero_of_isCycleModulo_univ_compl hc₀
  have hPd : ((singularChainComplexB ℝ (univ : Set M)).d (n + 1) n).hom P = 0 := by
    rw [hP, ← singularChainComplexB.changeCoeff_d, hd₀, map_zero]
  have hPc := isCycleModulo_of_d_eq_zero (univ : Set M)ᶜ hPd
  refine le_antisymm ?_ (le_iInf₂ fun c hc => ?_)
  · -- a real cycle in the class is a locally finite fundamental cycle
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨r, ⟨C, hC, hCP, rfl⟩, hr⟩ := exists_lt_of_csInf_lt
      (s := {r | ∃ C, IsCycleModulo ℝ univ (univ : Set M)ᶜ (subset_univ _) (n + 1) C ∧
        relativeHomology.ofChain ℝ univ (univ : Set M)ᶜ (subset_univ _) (n + 1) C =
          relativeHomology.ofChain ℝ univ (univ : Set M)ᶜ (subset_univ _) (n + 1) P ∧
        relativeChainNorm univ (univ : Set M)ᶜ (n + 1) C = r})
      ⟨_, P, hPc, rfl, rfl⟩ (lt_add_of_pos_right _ (show (0 : ℝ) < ε from hε))
    refine iInf₂_le_of_le (chainCoefficient (n + 1) C) ⟨fun K _ => ?_, fun τ => ?_, fun x => ?_⟩ ?_
    · exact (finite_chainCoefficient_ne_zero (n + 1) C).subset fun σ h => h.1
    · rw [← chainCoefficient_d, d_eq_zero_of_isCycleModulo_univ_compl hC, chainCoefficient,
        map_zero, Finsupp.zero_apply]
    · refine ⟨c₀, isCycleModulo_of_d_eq_zero _ hd₀, hν x, ?_⟩
      rw [ofChain_finsum_through, ← restrict_ofChain_univ x hC, hCP, restrict_ofChain_univ x hPc]
    · rw [tsum_ofReal_abs_chainCoefficient, ← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_le_ofReal hr.le).trans ENNReal.ofReal_add_le
  · -- a locally finite fundamental cycle is a finite cycle in the class
    have hfin : {σ | c σ ≠ 0}.Finite := (hc.1 univ isCompact_univ).subset fun σ h =>
      ⟨h, σ (stdSimplex.vertex 0), mem_range_self _, mem_univ _⟩
    set C := ∑ᶠ σ, c σ • singularChainComplexB.ofSimplex ℝ (n + 1)
      (corestrict σ (univ : Set M) fun _ => mem_univ _) with hCdef
    have hco : chainCoefficient (n + 1) C = c := chainCoefficient_finsum (n + 1) c hfin
    have hCd : ((singularChainComplexB ℝ (univ : Set M)).d (n + 1) n).hom C = 0 := by
      apply (singularChainLinearEquivFinsupp ℝ (univ : Set M) n).injective
      ext s
      obtain ⟨τ, rfl⟩ := (bijective_simplexToUniv n).2 s
      show chainCoefficient n _ τ = _
      rw [chainCoefficient_d, hco, hc.2.1 τ, map_zero, Finsupp.zero_apply]
    have hCc := isCycleModulo_of_d_eq_zero (univ : Set M)ᶜ hCd
    have hpt : ∀ x, relativeHomology.ofChain ℝ univ {x}ᶜ (subset_univ _) (n + 1) C =
        relativeHomology.ofChain ℝ univ {x}ᶜ (subset_univ _) (n + 1) P := by
      intro x
      obtain ⟨c₁, hc₁, hc₁ν, hR⟩ := hc.2.2 x
      rw [← ofChain_finsum_through, hco, hR]
      exact ofChain_changeCoeff_eq_of_ofChain_eq univ _ (subset_univ _) (n + 1) c₁ c₀ hc₁
        (isCycleModulo_of_d_eq_zero _ hd₀) (hc₁ν.trans (hν x).symm)
    have hclass : relativeHomology.ofChain ℝ univ (univ : Set M)ᶜ (subset_univ _) (n + 1) C =
        relativeHomology.ofChain ℝ univ (univ : Set M)ᶜ (subset_univ _) (n + 1) P := by
      exact ofChain_univ_eq_of_forall_point hM hCc hPc hpt
    rw [← hco, tsum_ofReal_abs_chainCoefficient, ← hclass]
    exact ENNReal.ofReal_le_ofReal (relativeHomology.gromovNorm_le _ _ _ _ C hCc)

/-- **Agreement with the simplicial volume.**  For a compact manifold without boundary the volume
is the ordinary simplicial volume, for the orientation of the interior with the same local
classes. -/
theorem openSimplicialVolume_eq_simplicialVolume [CompactSpace M]
    (hM : IsTopologicalManifold (n + 1) M) (hB : manifoldBoundary (n + 1) M = ∅)
    (μ : ROrientation ℤ (n + 1) ↥(manifoldBoundary (n + 1) M)ᶜ) (ν : ROrientation ℤ (n + 1) M)
    (hμν : ∀ x : ↥(manifoldBoundary (n + 1) M)ᶜ,
      (relativeHomology.map ℤ
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(manifoldBoundary (n + 1) M)ᶜ, M))
        (subset_univ ({x}ᶜ : Set ↥(manifoldBoundary (n + 1) M)ᶜ))
        (subset_univ ({(x : M)}ᶜ : Set M)) (mapsTo_univ _ _)
        (mapsTo_val_compl_singleton x) (n + 1)).hom (μ.toFun x).val = (ν.toFun x).val) :
    openSimplicialVolume ν = ENNReal.ofReal (simplicialVolume μ) := by
  have hB' : manifoldBoundary (n + 1) M = (univ : Set M)ᶜ := hB.trans compl_univ.symm
  -- chains modulo the boundary are chains modulo the empty set
  have key : ∀ (B : Set M) (_ : B = (univ : Set M)ᶜ) (R : Type) [CommRing R]
      (c c' : (singularChainComplexB R (univ : Set M)).X (n + 1)),
      IsCycleModulo R univ B (subset_univ _) (n + 1) c →
        IsCycleModulo R univ B (subset_univ _) (n + 1) c' →
      IsCycleModulo R univ (univ : Set M)ᶜ (subset_univ _) (n + 1) c ∧
      (∀ x (hx : MapsTo (ContinuousMap.id M) B {x}ᶜ),
        (relativeHomology.map R (ContinuousMap.id M) (subset_univ B)
          (subset_univ ({x}ᶜ : Set M)) (mapsTo_univ _ _) hx (n + 1)).hom
            (relativeHomology.ofChain R univ B (subset_univ _) (n + 1) c) =
          relativeHomology.ofChain R univ {x}ᶜ (subset_univ _) (n + 1) c) ∧
      ((∀ x, relativeHomology.ofChain R univ {x}ᶜ (subset_univ _) (n + 1) c =
          relativeHomology.ofChain R univ {x}ᶜ (subset_univ _) (n + 1) c') →
        relativeHomology.ofChain R univ B (subset_univ _) (n + 1) c =
          relativeHomology.ofChain R univ B (subset_univ _) (n + 1) c') := by
    rintro B rfl R _ c c' hc hc'
    exact ⟨hc, fun x _ => restrict_ofChain_univ x hc,
      ofChain_univ_eq_of_forall_point hM hc hc'⟩
  obtain ⟨z, hz⟩ := exists_isRelativeFundamentalClass hM μ
  obtain ⟨c₀, hc₀, rfl⟩ := relativeHomology.exists_cycleClass_toRelativeChainComplex
    (n := n + 1) (R := ℤ) (h := subset_univ (manifoldBoundary (n + 1) M)) (z := z)
  have hx : ∀ x : M, x ∈ (manifoldBoundary (n + 1) M)ᶜ := fun x => by rw [hB]; simp
  have hat : ∀ c, IsCycleModulo ℤ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1) c →
      IsRelativeFundamentalClass μ
        (relativeHomology.ofChain ℤ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1) c) →
      ∀ x, relativeHomology.ofChain ℤ univ {x}ᶜ (subset_univ _) (n + 1) c = (ν.toFun x).val :=
    fun c hc h x => ((key _ hB' ℤ c c hc hc).2.1 x _).symm.trans
      ((h ⟨x, hx x⟩).trans (hμν ⟨x, hx x⟩))
  rw [openSimplicialVolume_eq_gromovNorm hM ν c₀ (key _ hB' ℤ c₀ c₀ hc₀ hc₀).1 (hat c₀ hc₀ hz),
    simplicialVolume_eq_gromovNorm μ c₀ hc₀ hz fun z' hz' => ?_]
  · congr 1
    have : ∀ (B : Set M) (_ : B = (univ : Set M)ᶜ)
        (C : (singularChainComplexB ℝ (univ : Set M)).X (n + 1)),
        relativeHomology.gromovNorm univ (univ : Set M)ᶜ (subset_univ _) (n + 1)
            (relativeHomology.ofChain ℝ univ (univ : Set M)ᶜ (subset_univ _) (n + 1) C) =
          relativeHomology.gromovNorm univ B (subset_univ _) (n + 1)
            (relativeHomology.ofChain ℝ univ B (subset_univ _) (n + 1) C) := by
      rintro B rfl C
      rfl
    exact this _ hB' _
  · obtain ⟨c', hc', rfl⟩ := relativeHomology.exists_cycleClass_toRelativeChainComplex
      (n := n + 1) (R := ℤ) (h := subset_univ (manifoldBoundary (n + 1) M)) (z := z')
    exact (key _ hB' ℤ c' c₀ hc' hc₀).2.2 fun x =>
      (hat c' hc' hz' x).trans (hat c₀ hc₀ hz x).symm


end TopManifold
