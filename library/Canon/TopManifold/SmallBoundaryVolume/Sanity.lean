/-
Tests for the simplicial volume with small boundary of a manifold with boundary.
-/
import Canon.TopManifold.SmallBoundaryVolume
import Canon.TopManifold.SimplicialVolume.Sanity
import Canon.Lemmas.Manifold3.ThickenedTorusVolume
import Canon.Lemmas.TopManifold.RelativeFundamentalClassExists

/-!
# Tests for `TopManifold.smallBoundaryVolume`

* it is at most `r` when there are fundamental cycles of norm at most `r` with boundaries as small
  as desired (`smallBoundaryVolume_le`), and it is at least the simplicial volume
  (`ofReal_simplicialVolume_le_smallBoundaryVolume`);
* on the closed manifold `ℝ / ℤ` it is `0`, as is the simplicial volume
  (`smallBoundaryVolume_unitAddCircle`);
* on `T² × [0, 1]`, which has two tori as boundary, it is `0`, a finite value although no
  fundamental cycle has boundary `0` (`smallBoundaryVolume_thickenedTorus`);
* on a manifold without boundary it is the simplicial volume
  (`smallBoundaryVolume_eq_of_boundary_eq_empty`);
* on the unit interval, whose boundary class has positive norm, it is `∞`, while the simplicial
  volume is `1`: the bound on the boundary matters (`smallBoundaryVolume_unitInterval`).
-/

namespace TopManifold

universe u

open AlgebraicTopology CategoryTheory Opposite Simplicial Set

section General

variable {n : ℕ} {M : Type u} [TopologicalSpace M]

/-- Fundamental cycles of norm at most `r` with boundaries as small as desired bound the
simplicial volume with small boundary by `r`. -/
theorem smallBoundaryVolume_le (μ : ROrientation ℤ (n + 1) ↥(manifoldBoundary (n + 1) M)ᶜ) (r : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ c : (singularChainComplexB ℝ (univ : Set M)).X (n + 1),
      IsCycleModulo ℝ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1) c ∧
      (∃ c₀ : (singularChainComplexB ℤ (univ : Set M)).X (n + 1),
        IsCycleModulo ℤ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1) c₀ ∧
        IsRelativeFundamentalClass μ
          (relativeHomology.ofChain ℤ univ (manifoldBoundary (n + 1) M) (subset_univ _)
            (n + 1) c₀) ∧
        relativeHomology.ofChain ℝ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1) c =
          relativeHomology.ofChain ℝ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1)
            (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set M) (n + 1) c₀)) ∧
      relativeChainNorm univ ∅ n
        (((singularChainComplexB ℝ (univ : Set M)).d (n + 1) n).hom c) ≤ ε ∧
      relativeChainNorm univ ∅ (n + 1) c ≤ r) :
    smallBoundaryVolume μ ≤ ENNReal.ofReal r := by
  refine iSup₂_le fun ε hε => ?_
  obtain ⟨c, h1, h2, h3, h4⟩ := h ε hε
  exact iInf₂_le_of_le c ⟨h1, h2, h3⟩ (ENNReal.ofReal_le_ofReal h4)

/-- The norm relative to a subset is at most the sum of the absolute values of all the
coefficients. -/
theorem relativeChainNorm_le_relativeChainNorm_empty {X : Type u} [TopologicalSpace X]
    (A B : Set X) (k : ℕ) (c : (singularChainComplexB ℝ A).X k) :
    relativeChainNorm A B k c ≤ relativeChainNorm A ∅ k c := by
  classical
  rw [relativeChainNorm_empty, relativeChainNorm]
  refine Finset.sum_le_sum fun σ _ => ?_
  dsimp only
  split_ifs
  · exact abs_nonneg _
  · exact le_rfl

/-- **Comparison.**  The simplicial volume with small boundary is at least the simplicial
volume. -/
theorem ofReal_simplicialVolume_le_smallBoundaryVolume
    (μ : ROrientation ℤ (n + 1) ↥(manifoldBoundary (n + 1) M)ᶜ) :
    ENNReal.ofReal (simplicialVolume μ) ≤ smallBoundaryVolume μ := by
  refine le_iSup₂_of_le (1 : ℝ) one_pos (le_iInf₂ ?_)
  rintro c ⟨hc, ⟨c₀, hc₀, hfund, hcc₀⟩, -⟩
  refine ENNReal.ofReal_le_ofReal ?_
  have hle : simplicialVolume μ ≤ relativeHomology.gromovNorm univ (manifoldBoundary (n + 1) M)
      (subset_univ _) (n + 1) (relativeHomology.ofChain ℝ univ (manifoldBoundary (n + 1) M)
        (subset_univ _) (n + 1)
        (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set M) (n + 1) c₀)) := by
    refine csInf_le ⟨0, ?_⟩ ⟨c₀, hc₀, hfund, rfl⟩
    rintro r ⟨c', -, -, rfl⟩
    exact relativeHomology.gromovNorm_nonneg _ _ _ _ _
  refine hle.trans ?_
  rw [← hcc₀]
  exact (relativeHomology.gromovNorm_le _ _ _ _ c hc).trans
    (relativeChainNorm_le_relativeChainNorm_empty _ _ _ c)

/-- **Closed manifolds.**  Without boundary, and with a fundamental cycle, the simplicial
volume with small boundary is the simplicial volume: all boundaries of fundamental cycles are
then zero. -/
theorem smallBoundaryVolume_eq_of_boundary_eq_empty
    (μ : ROrientation ℤ (n + 1) ↥(manifoldBoundary (n + 1) M)ᶜ)
    (hB : manifoldBoundary (n + 1) M = ∅)
    (hμ : ∃ c₀ : (singularChainComplexB ℤ (univ : Set M)).X (n + 1),
      IsCycleModulo ℤ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1) c₀ ∧
      IsRelativeFundamentalClass μ
        (relativeHomology.ofChain ℤ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1) c₀)) :
    smallBoundaryVolume μ = ENNReal.ofReal (simplicialVolume μ) := by
  refine le_antisymm ?_ (ofReal_simplicialVolume_le_smallBoundaryVolume μ)
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (simplicialVolume_nonneg μ) δ.coe_nonneg]
  obtain ⟨c₁, hc₁, hf₁⟩ := hμ
  obtain ⟨r, ⟨c₀, hc₀, hf₀, rfl⟩, hr⟩ :=
    exists_lt_of_csInf_lt (s := {r | ∃ c₀ : (singularChainComplexB ℤ (univ : Set M)).X (n + 1),
      IsCycleModulo ℤ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1) c₀ ∧
      IsRelativeFundamentalClass μ
        (relativeHomology.ofChain ℤ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1) c₀) ∧
      relativeHomology.gromovNorm univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1)
        (relativeHomology.ofChain ℝ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1)
          (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set M) (n + 1) c₀)) = r})
      ⟨_, c₁, hc₁, hf₁, rfl⟩
      (show simplicialVolume μ < simplicialVolume μ + δ from lt_add_of_pos_right _ hδ)
  obtain ⟨c', hc', hc'γ⟩ := relativeHomology.exists_cycleClass_toRelativeChainComplex
    (subset_univ (manifoldBoundary (n + 1) M)) ℝ
    (relativeHomology.ofChain ℝ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1)
      (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set M) (n + 1) c₀))
  obtain ⟨t, ⟨c, hc, hcγ, rfl⟩, ht⟩ := exists_lt_of_csInf_lt
    (s := {r | ∃ c : (singularChainComplexB ℝ (univ : Set M)).X (n + 1),
      IsCycleModulo ℝ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1) c ∧
      relativeHomology.ofChain ℝ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1) c =
        relativeHomology.ofChain ℝ univ (manifoldBoundary (n + 1) M) (subset_univ _) (n + 1)
          (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set M) (n + 1) c₀) ∧
      relativeChainNorm univ (manifoldBoundary (n + 1) M) (n + 1) c = r})
    ⟨_, c', hc', hc'γ, rfl⟩ hr
  refine smallBoundaryVolume_le μ _ fun ε hε => ⟨c, hc, ⟨c₀, hc₀, hf₀, hcγ⟩, ?_, ?_⟩
  · have hd : ((toRelativeChainComplex ℝ univ (manifoldBoundary (n + 1) M) (subset_univ _)).f n).hom
        (((singularChainComplexB ℝ (univ : Set M)).d (n + 1) n).hom c) = 0 := by
      have h0 := (isCycle_succ_iff ℝ n _).1 hc
      rw [← h0]
      exact (congrArg (fun φ => φ.hom c) ((toRelativeChainComplex ℝ univ
        (manifoldBoundary (n + 1) M) (subset_univ _)).comm (n + 1) n)).symm
    have h1 := relativeChainNorm_eq_of_toRelativeChainComplex_eq univ
      (manifoldBoundary (n + 1) M) (subset_univ _) n _ 0 (hd.trans (map_zero _).symm)
    rw [relativeChainNorm_zero, hB] at h1
    exact h1.le.trans hε.le
  · have h2 : relativeChainNorm univ (manifoldBoundary (n + 1) M) (n + 1) c =
        relativeChainNorm univ ∅ (n + 1) c := by rw [hB]
    exact h2 ▸ ht.le

end General

/-- **Example.**  The simplicial volume with small boundary of the circle `ℝ / ℤ` is `0`: the
loops that wind `k` times, divided by `k`, are fundamental cycles without boundary of norm
`1 / k`. -/
theorem smallBoundaryVolume_unitAddCircle
    (μ : ROrientation ℤ (0 + 1) ↥(manifoldBoundary (0 + 1) UnitAddCircle)ᶜ) :
    smallBoundaryVolume μ = 0 := by
  obtain ⟨c₀, hc₀, hcyc, hfund⟩ := exists_isRelativeFundamentalClass_circleChain μ
  have key : ∀ k : ℕ, k ≠ 0 → smallBoundaryVolume μ ≤ ENNReal.ofReal (k : ℝ)⁻¹ := by
    intro k hk
    refine smallBoundaryVolume_le μ _ fun ε hε => ?_
    obtain ⟨w, hw⟩ := exists_d_eq_inv_smul_circleChain_sub k hk
    have hbase := isCycle_toRelativeChainComplex_circleChain_one ℝ
      (manifoldBoundary 1 UnitAddCircle) (a := 0) (b := 1) (m := 1) (by norm_num)
    have hk' := cycleClass_toRelativeChainComplex_eq_of_d_eq ℝ univ
      (manifoldBoundary 1 UnitAddCircle) (subset_univ _) 1 hbase hw
    have hd : ((singularChainComplexB ℝ (univ : Set UnitAddCircle)).d 1 0).hom
        ((k : ℝ)⁻¹ • circleChain ℝ ![0, (k : ℝ)]) = 0 := by
      have h0 := isCycle_circleChain_one ℝ (a := 0) (b := (k : ℝ)) (m := (k : ℤ)) (by simp)
      rw [isCycle_succ_iff] at h0
      rw [map_smul, h0, smul_zero]
    have hnorm : relativeChainNorm (univ : Set UnitAddCircle) ∅ 1
        ((k : ℝ)⁻¹ • circleChain ℝ ![0, (k : ℝ)]) ≤ (k : ℝ)⁻¹ := by
      refine le_of_eq ((relativeChainNorm_smul_ofSimplex_of_not_mem univ ∅ 1 _ _
        fun h => h (stdSimplex.vertex 0)).trans (abs_of_nonneg ?_))
      positivity
    have hP : singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set UnitAddCircle) 1
        (circleChain ℤ ![0, 1]) = circleChain ℝ ![0, 1] :=
      singularChainComplexB.changeCoeff_ofSimplex _ _
    rcases hc₀ with rfl | rfl
    · refine ⟨_, hk'.1, ⟨_, hcyc, hfund, hk'.2.trans ?_⟩, ?_, hnorm⟩
      · rw [relativeHomology.ofChain, hP]
      · rw [hd, relativeChainNorm_zero]
        exact hε.le
    · refine ⟨-((k : ℝ)⁻¹ • circleChain ℝ ![0, (k : ℝ)]), ?_, ⟨_, hcyc, hfund, ?_⟩, ?_, ?_⟩
      · unfold IsCycleModulo
        rw [map_neg]
        exact IsCycle.neg ℝ 1 hk'.1
      · unfold relativeHomology.ofChain
        rw [map_neg, map_neg, hP, map_neg]
        exact (cycleClass_neg ℝ 1 _ hk'.1).trans
          ((congrArg Neg.neg hk'.2).trans (cycleClass_neg ℝ 1 _ hbase).symm)
      · rw [map_neg, relativeChainNorm_neg, hd, relativeChainNorm_zero]
        exact hε.le
      · rw [relativeChainNorm_neg]
        exact hnorm
  refine le_antisymm ?_ zero_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε from hε)
  rw [zero_add]
  refine (key (k + 1) (Nat.succ_ne_zero k)).trans ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Nat.cast_succ, inv_eq_one_div]
  exact hk.le

/-- The coboundary of the indicator function of the end point `1` bounds the value of a `1`-chain
by the norm of the boundary of the chain. -/
theorem exists_coboundary_le_norm_d :
    ∃ φ : (singularChainComplexB ℝ (univ : Set unitInterval)).X 1 →ₗ[ℝ] ℝ,
      (∀ c, |φ c| ≤ relativeChainNorm univ ∅ 0
        (((singularChainComplexB ℝ (univ : Set unitInterval)).d 1 0).hom c)) ∧
      (∀ e, φ (((singularChainComplexB ℝ (univ : Set unitInterval)).d 2 1).hom e) = 0) ∧
      (∀ τ : C(stdSimplex ℝ (Fin 2), (univ : Set unitInterval)),
        (∀ t, ((τ t : (univ : Set unitInterval)) : unitInterval) ∈ boundary 1 unitInterval) →
        φ (singularChainComplexB.ofSimplex ℝ 1 τ) = 0) ∧
      φ (singularChainComplexB.ofSimplex ℝ 1
        (corestrict unitIntervalSimplex univ fun _ => mem_univ _)) = 1 := by
  classical
  let χ : ↥(univ : Set unitInterval) → ℝ := fun x => if (x : unitInterval) = 1 then 1 else 0
  obtain ⟨η, hη⟩ := exists_linearMap_ofSimplex ℝ 0 (X := (univ : Set unitInterval)) (N := ℝ)
    fun p => χ (p (stdSimplex.vertex 0))
  let φ := η ∘ₗ ((singularChainComplexB ℝ (univ : Set unitInterval)).d 1 0).hom
  have hφ : ∀ τ, φ (singularChainComplexB.ofSimplex ℝ 1 τ) =
      χ (τ (stdSimplex.vertex 1)) - χ (τ (stdSimplex.vertex 0)) := by
    intro τ
    rw [LinearMap.comp_apply, singularChainComplexB.d_ofSimplex, Fin.sum_univ_two, map_add,
      map_zsmul, map_zsmul, hη, hη, ContinuousMap.comp_apply, ContinuousMap.comp_apply,
      stdFace_zero_apply, stdFace_zero_apply]
    simp [sub_eq_add_neg]
  refine ⟨φ, fun c => ?_, fun e => ?_, fun τ hτ => ?_, ?_⟩
  · rw [LinearMap.comp_apply, relativeChainNorm_empty, linearMap_singularChain_eq_sum ℝ 0 η]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
    beta_reduce
    rw [hη, smul_eq_mul, abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    simp only [χ]
    split_ifs <;> norm_num
  · have h := congrArg (fun f => f.hom e)
      ((singularChainComplexB ℝ (univ : Set unitInterval)).d_comp_d 2 1 0)
    have h' : ((singularChainComplexB ℝ (univ : Set unitInterval)).d 1 0).hom
        (((singularChainComplexB ℝ (univ : Set unitInterval)).d 2 1).hom e) = 0 := h
    rw [LinearMap.comp_apply, h', map_zero]
  · have e := eq_of_forall_mem_boundary_unitInterval
      ((⟨Subtype.val, continuous_subtype_val⟩ : C((univ : Set unitInterval), unitInterval)).comp
        τ) hτ (stdSimplex.vertex 1) (stdSimplex.vertex 0)
    have e' : ((τ (stdSimplex.vertex 1) : (univ : Set unitInterval)) : unitInterval) =
        ((τ (stdSimplex.vertex 0) : (univ : Set unitInterval)) : unitInterval) := e
    rw [hφ]
    simp only [χ, e', sub_self]
  · rw [hφ]
    have v1 : ((corestrict unitIntervalSimplex univ (fun _ => mem_univ _)
        (stdSimplex.vertex 1) : (univ : Set unitInterval)) : unitInterval) = 1 :=
      unitIntervalSimplex_vertex_one
    have v0 : ((corestrict unitIntervalSimplex univ (fun _ => mem_univ _)
        (stdSimplex.vertex 0) : (univ : Set unitInterval)) : unitInterval) = 0 :=
      unitIntervalSimplex_vertex_zero
    simp only [χ, v1, v0]
    norm_num

/-- **Example.**  The simplicial volume with small boundary of the unit interval is `∞`, while
its simplicial volume is `1`: every fundamental cycle has a boundary of norm at least `1`. -/
theorem smallBoundaryVolume_unitInterval
    (μ : ROrientation ℤ (0 + 1) ↥(manifoldBoundary (0 + 1) unitInterval)ᶜ) :
    smallBoundaryVolume μ = ⊤ := by
  refine top_le_iff.1 (le_iSup₂_of_le (1 / 2 : ℝ) one_half_pos (le_iInf₂ ?_))
  rintro c ⟨hc, ⟨c₀, hc₀, hfund, hcc₀⟩, hsmall⟩
  refine absurd hsmall (not_le.2 ?_)
  obtain ⟨φ, hle, hd, hB, h1⟩ := exists_coboundary_le_norm_d
  have hu := isRelativeFundamentalClass_ofChain_unitIntervalSimplex_or_neg μ
  have huniq : ∀ {z w}, IsRelativeFundamentalClass μ z → IsRelativeFundamentalClass μ w →
      w = z := fun {z w} hz hw =>
    (bijective_map_id_unitInterval ℤ ⟨_, half_mem_compl_boundary_unitInterval⟩ 1).1
      ((hw _).trans (hz _).symm)
  -- the chain is `±` the identity simplex modulo boundaries and chains of the end points
  obtain ⟨b', hb'cyc, hcb', hb'⟩ : ∃ b' : (singularChainComplexB ℝ (univ : Set unitInterval)).X 1,
      IsCycleModulo ℝ univ (manifoldBoundary 1 unitInterval) (subset_univ _) 1 b' ∧
      relativeHomology.ofChain ℝ univ (manifoldBoundary 1 unitInterval) (subset_univ _) 1 c =
        relativeHomology.ofChain ℝ univ (manifoldBoundary 1 unitInterval) (subset_univ _) 1 b' ∧
      |φ b'| = 1 := by
    rcases hu with h | h
    · refine ⟨_, isCycleModulo_unitIntervalSimplex ℝ, hcc₀.trans ?_, by rw [h1, abs_one]⟩
      rw [ofChain_changeCoeff_eq_of_ofChain_eq univ _ (subset_univ _) 1 c₀ _ hc₀
        (isCycleModulo_unitIntervalSimplex ℤ) (huniq h hfund),
        singularChainComplexB.changeCoeff_ofSimplex]
    · have hneg : ∀ (R : Type) [CommRing R], IsCycleModulo R univ (manifoldBoundary 1 unitInterval)
          (subset_univ _) 1 (-singularChainComplexB.ofSimplex R 1
            (corestrict unitIntervalSimplex univ fun _ => mem_univ _)) := fun R _ => by
        unfold IsCycleModulo
        rw [map_neg]
        exact IsCycle.neg R 1 (isCycleModulo_unitIntervalSimplex R)
      refine ⟨_, hneg ℝ, hcc₀.trans ?_, by rw [map_neg, h1, abs_neg, abs_one]⟩
      rw [ofChain_changeCoeff_eq_of_ofChain_eq univ _ (subset_univ _) 1 c₀ _ hc₀
        (hneg ℤ) (huniq h hfund), map_neg, singularChainComplexB.changeCoeff_ofSimplex]
  obtain ⟨e, b, heb⟩ := exists_sub_eq_d_add_inclusionChainMap ℝ 1 (univ : Set unitInterval)
    (manifoldBoundary 1 unitInterval) (subset_univ _) c b' hc hb'cyc hcb'
  have hb : φ (((inclusionChainMap ℝ (univ : Set unitInterval) (manifoldBoundary 1 unitInterval)
      (subset_univ _)).f 1).hom b) = 0 := by
    rw [linearMap_singularChain_eq_sum ℝ 1 φ]
    refine Finset.sum_eq_zero fun σ hσ => ?_
    beta_reduce
    rw [hB _ (forall_mem_of_mem_support_inclusionChainMap ℝ 1 _ _ _ b σ hσ), smul_zero]
  have hc' : φ c = φ b' := by
    rw [← sub_eq_zero, ← map_sub, heb, map_add, hd, hb, add_zero]
  calc (1 / 2 : ℝ) < 1 := by norm_num
    _ = |φ c| := by rw [hc', hb']
    _ ≤ _ := hle c

/-- The simplicial volume with small boundary of the unit interval is not its simplicial
volume. -/
theorem smallBoundaryVolume_unitInterval_ne
    (μ : ROrientation ℤ (0 + 1) ↥(manifoldBoundary (0 + 1) unitInterval)ᶜ) :
    smallBoundaryVolume μ ≠ ENNReal.ofReal (simplicialVolume μ) := by
  rw [smallBoundaryVolume_unitInterval]
  exact ENNReal.ofReal_ne_top.symm

section SelfMap

variable {M : Type} [TopologicalSpace M] {n : ℕ}

/-- A self-map of the pair that doubles the real classes makes the simplicial volume with small
boundary vanish: pushing a fundamental cycle forward and halving it halves its norm and that of
its boundary. -/
theorem smallBoundaryVolume_eq_zero_of_map_eq_add_self
    (μ : ROrientation ℤ (n + 1) ↥(manifoldBoundary (n + 1) M)ᶜ) (f : C(M, M))
    (hB : MapsTo f (manifoldBoundary (n + 1) M) (manifoldBoundary (n + 1) M))
    (hf : ∀ γ, (relativeHomology.map ℝ f (subset_univ (manifoldBoundary (n + 1) M))
      (subset_univ (manifoldBoundary (n + 1) M)) (mapsTo_univ _ _) hB (n + 1)).hom γ = γ + γ)
    (hμ : ∃ z, IsRelativeFundamentalClass μ z) :
    smallBoundaryVolume μ = 0 := by
  obtain ⟨z, hz⟩ := hμ
  obtain ⟨c₀, hc₀, rfl⟩ := relativeHomology.exists_cycleClass_toRelativeChainComplex
    (subset_univ (manifoldBoundary (n + 1) M)) ℤ z
  let B : Set M := manifoldBoundary (n + 1) M
  let γ := relativeHomology.ofChain ℝ univ B (subset_univ _) (n + 1)
    (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set M) (n + 1) c₀)
  obtain ⟨c₁, hc₁, hcγ₁⟩ := relativeHomology.exists_cycleClass_toRelativeChainComplex
    (subset_univ B) ℝ γ
  -- one step: push forward and halve
  let F := singularChainMap ℝ (restrictPair f (mapsTo_univ f univ))
  have hstep : ∀ c, IsCycleModulo ℝ univ B (subset_univ _) (n + 1) c →
      relativeHomology.ofChain ℝ univ B (subset_univ _) (n + 1) c = γ →
      IsCycleModulo ℝ univ B (subset_univ _) (n + 1) ((1 / 2 : ℝ) • (F.f (n + 1)).hom c) ∧
      relativeHomology.ofChain ℝ univ B (subset_univ _) (n + 1)
        ((1 / 2 : ℝ) • (F.f (n + 1)).hom c) = γ ∧
      relativeChainNorm univ ∅ (n + 1) ((1 / 2 : ℝ) • (F.f (n + 1)).hom c) ≤
        1 / 2 * relativeChainNorm univ ∅ (n + 1) c ∧
      relativeChainNorm univ ∅ n (((singularChainComplexB ℝ (univ : Set M)).d (n + 1) n).hom
          ((1 / 2 : ℝ) • (F.f (n + 1)).hom c)) ≤
        1 / 2 * relativeChainNorm univ ∅ n
          (((singularChainComplexB ℝ (univ : Set M)).d (n + 1) n).hom c) := by
    intro c hc hcγ
    have hto : ((toRelativeChainComplex ℝ univ B (subset_univ _)).f (n + 1)).hom
          ((F.f (n + 1)).hom c) =
        ((relativeChainMap ℝ f (subset_univ B) (subset_univ B) (mapsTo_univ _ _) hB).f
          (n + 1)).hom (((toRelativeChainComplex ℝ univ B (subset_univ _)).f (n + 1)).hom c) :=
      (congrArg (fun φ => (φ.f (n + 1)).hom c) (toRelativeChainComplex_relativeChainMap ℝ f
        (subset_univ B) (subset_univ B) (mapsTo_univ _ _) hB)).symm
    have hc' : IsCycleModulo ℝ univ B (subset_univ _) (n + 1) ((F.f (n + 1)).hom c) := by
      unfold IsCycleModulo
      rw [hto]
      exact isCycle_map ℝ _ _ _ hc
    have hγ' : relativeHomology.ofChain ℝ univ B (subset_univ _) (n + 1)
        ((F.f (n + 1)).hom c) = γ + γ := by
      unfold relativeHomology.ofChain
      rw [hto, ← homologyMap_cycleClass ℝ _ _ _ hc]
      rw [← hf γ, ← hcγ]
      rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold IsCycleModulo
      rw [map_smul]
      exact hc'.smul ℝ _ _
    · unfold relativeHomology.ofChain at hγ' ⊢
      rw [map_smul]
      refine (cycleClass_smul ℝ _ _ _ hc').trans ((congrArg _ hγ').trans ?_)
      refine (smul_add (1 / 2 : ℝ) γ γ).trans ((add_smul (1 / 2 : ℝ) (1 / 2) γ).symm.trans ?_)
      rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
      exact one_smul ℝ γ
    · rw [relativeChainNorm_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact mul_le_mul_of_nonneg_left (relativeChainNorm_map_le f (mapsTo_empty _ _) _ c)
        (by norm_num)
    · have hd : ((singularChainComplexB ℝ (univ : Set M)).d (n + 1) n).hom
          ((F.f (n + 1)).hom c) =
          (F.f n).hom (((singularChainComplexB ℝ (univ : Set M)).d (n + 1) n).hom c) :=
        congrArg (fun φ => φ.hom c) (F.comm (n + 1) n)
      rw [map_smul, hd, relativeChainNorm_smul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact mul_le_mul_of_nonneg_left (relativeChainNorm_map_le f (mapsTo_empty _ _) _ _)
        (by norm_num)
  have hiter : ∀ k : ℕ, ∃ c, IsCycleModulo ℝ univ B (subset_univ _) (n + 1) c ∧
      relativeHomology.ofChain ℝ univ B (subset_univ _) (n + 1) c = γ ∧
      relativeChainNorm univ ∅ (n + 1) c ≤
        (1 / 2) ^ k * relativeChainNorm univ ∅ (n + 1) c₁ ∧
      relativeChainNorm univ ∅ n (((singularChainComplexB ℝ (univ : Set M)).d (n + 1) n).hom c) ≤
        (1 / 2) ^ k * relativeChainNorm univ ∅ n
          (((singularChainComplexB ℝ (univ : Set M)).d (n + 1) n).hom c₁) := by
    intro k
    induction k with
    | zero => exact ⟨c₁, hc₁, hcγ₁, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨c, h1, h2, h3, h4⟩ := ih
      obtain ⟨g1, g2, g3, g4⟩ := hstep c h1 h2
      refine ⟨_, g1, g2, g3.trans ?_, g4.trans ?_⟩ <;> rw [pow_succ', mul_assoc]
      · exact mul_le_mul_of_nonneg_left h3 (by norm_num)
      · exact mul_le_mul_of_nonneg_left h4 (by norm_num)
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_) zero_le
  rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
  refine smallBoundaryVolume_le μ _ fun ε hε => ?_
  have hlim : ∀ a : ℝ, Filter.Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k * a) Filter.atTop (nhds 0) :=
    fun a => by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).mul_const a
  obtain ⟨k, hk1, hk2⟩ :=
    (((hlim (relativeChainNorm univ ∅ (n + 1) c₁)).eventually_le_const
      (show (0 : ℝ) < δ from hδ)).and
    ((hlim (relativeChainNorm univ ∅ n
      (((singularChainComplexB ℝ (univ : Set M)).d (n + 1) n).hom c₁))).eventually_le_const
        hε)).exists
  obtain ⟨c, h1, h2, h3, h4⟩ := hiter k
  exact ⟨c, h1, ⟨c₀, hc₀, hz, h2⟩, h4.trans hk2, h3.trans hk1⟩

end SelfMap

section ThickenedTorus

open Manifold3 Manifold3.ThickenedTorusVolume

/-- **Example.**  The simplicial volume with small boundary of `T² × [0, 1]` is `0`, a finite
value on a manifold with two tori as boundary. -/
theorem smallBoundaryVolume_thickenedTorus
    (μ : ROrientation ℤ (2 + 1) ↥(manifoldBoundary (2 + 1) Thickened)ᶜ) :
    smallBoundaryVolume μ = 0 := by
  let B : Set ((Circle × unitInterval) × Circle) :=
    TopManifold.boundary 3 ((Circle × unitInterval) × Circle)
  have hBS : ∀ x, x ∈ TopManifold.boundary 3 Thickened ↔ toProduct x ∈ B := fun x =>
    (Set.ext_iff.1 (preimage_boundary toProduct) x).symm
  let f : C(Thickened, (Circle × unitInterval) × Circle) := toProduct
  let g : C((Circle × unitInterval) × Circle, Thickened) := toProduct.symm
  have hf : MapsTo f (TopManifold.boundary 3 Thickened) B := fun x hx => (hBS x).1 hx
  have hg : MapsTo g B (TopManifold.boundary 3 Thickened) := fun x hx => (hBS _).2 (by
    change toProduct (toProduct.symm x) ∈ B
    rwa [toProduct.apply_symm_apply])
  have hs : MapsTo (CircleProduct.squaring : C((Circle × unitInterval) × Circle, _)) B B :=
    collared.mapsTo fun _ => rfl
  suffices key : ∀ γ : relativeHomology ℝ (univ : Set Thickened) (TopManifold.boundary 3 Thickened)
      (subset_univ _) 3,
      (relativeHomology.map ℝ (g.comp (CircleProduct.squaring.comp f))
        (subset_univ (TopManifold.boundary 3 Thickened))
        (subset_univ (TopManifold.boundary 3 Thickened)) (mapsTo_univ _ _)
        ((hg.comp hs).comp hf) 3).hom γ = γ + γ from
    smallBoundaryVolume_eq_zero_of_map_eq_add_self μ
      (g.comp (CircleProduct.squaring.comp f)) ((hg.comp hs).comp hf) key
      (exists_isRelativeFundamentalClass (isTopologicalManifold_torus.prod_one
        isTopologicalManifold_unitInterval) μ)
  intro γ
  rw [relativeHomology.map_comp ℝ (CircleProduct.squaring.comp f) g (subset_univ _)
      (subset_univ B) _ (mapsTo_univ _ _) (hs.comp hf) (mapsTo_univ _ _) hg 3,
    relativeHomology.map_comp ℝ f CircleProduct.squaring (subset_univ _) (subset_univ B) _
      (mapsTo_univ _ _) hf (mapsTo_univ _ _) hs 3]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  erw [collared.map_squaring ℝ, map_add]
  have hid : relativeHomology.map ℝ f (subset_univ (TopManifold.boundary 3 Thickened))
        (subset_univ B) (mapsTo_univ _ _) hf 3 ≫
      relativeHomology.map ℝ g (subset_univ B) (subset_univ (TopManifold.boundary 3 Thickened))
        (mapsTo_univ _ _) hg 3 = 𝟙 _ :=
    ((relativeHomology.map_comp ℝ f g _ (subset_univ B) _ _ hf _ hg 3).symm.trans
      (relativeHomology.map_congr ℝ (g := ContinuousMap.id Thickened)
        (ContinuousMap.ext toProduct.symm_apply_apply) _ _ _ _ (mapsTo_univ _ _) (mapsTo_id _)
          3)).trans (relativeHomology.map_id ℝ _ _ _ 3)
  have e' := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hid) γ
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
    LinearMap.id_apply] at e'
  rw [e']

end ThickenedTorus

end TopManifold
