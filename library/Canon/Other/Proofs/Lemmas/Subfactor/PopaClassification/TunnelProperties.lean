import Canon.Other.Proofs.Lemmas.Subfactor.HyperfiniteUniqueness.MatrixApproximation
import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.TunnelFrame

/-!
# Matrix algebras and fine partitions in a tunnel

The levels of a tunnel of hyperfinite II₁ factors are hyperfinite: as `e j S j e j = S (j + 2) e j`,
finite dimensional algebras in the corner of `e j` give such algebras in `S (j + 2)`. The
projections `e i`, `e (i + 2)`, … commute and are independent, so their products give partitions
of the unit of small trace in the relative commutants.

## Main results

* `Canon.Subfactor.PopaClassification.IsTunnel.exists_matrix_approx`
* `Canon.Subfactor.PopaClassification.IsTunnel.exists_small`
-/

noncomputable section

open scoped ComplexOrder
open Matrix

universe u

namespace Canon.FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]

/-- Finitely many elements of the corner of a projection are near a finite dimensional ⋆-algebra
in the corner with the projection as unit, if the factor is hyperfinite. -/
theorem exists_corner_approx
    (happ : ∀ (F : Finset M), ∀ ε > (0 : ℝ), ∃ B : StarSubalgebra ℂ M, FiniteDimensional ℂ B ∧
      ∀ x ∈ F, ∃ y ∈ B, ‖toL2 (x - y)‖ < ε)
    {e : M} (he : IsStarProjection e) (F : Finset M) (hF : ∀ x ∈ F, e * x * e = x) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ V : Submodule ℂ M, FiniteDimensional ℂ V ∧ e ∈ V ∧ (∀ a ∈ V, ∀ b ∈ V, a * b ∈ V) ∧
      (∀ a ∈ V, star a ∈ V) ∧ ∀ x ∈ F, ∃ a ∈ V, ‖toL2 (x - a)‖ < ε := by
  classical
  set C := ∑ x ∈ F, ‖x‖ + 1
  have hC : 0 < C := by positivity
  -- the scale
  set η := min 1 (ε / (128 * C))
  have hη : 0 < η := lt_min one_pos (by positivity)
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((η ^ 2)⁻¹ ^ 2)
  obtain ⟨K, hK⟩ := exists_matrix_approx_of_forall_approx happ (insert e F) (ε := η ^ 2)
    (by positivity)
  set n := K + K₀ + 1
  have hn : (n : ℕ) ≠ 0 := Nat.succ_ne_zero _
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  obtain ⟨G, hG⟩ := hK n (by omega) hn
  -- a subprojection of trace a multiple of `1/n`
  have ht0 : 0 ≤ (tr e).re := by rw [tr_re_isStarProjection he]; positivity
  have ht1 : (tr e).re ≤ 1 := by
    have h := tr_re_isStarProjection he.one_sub
    rw [map_sub, Complex.sub_re, tr_one, Complex.one_re] at h
    nlinarith [sq_nonneg ‖toL2 (1 - e)‖]
  set m := ⌊(n : ℝ) * (tr e).re⌋₊
  have hm : (m : ℝ) ≤ n * (tr e).re := Nat.floor_le (by positivity)
  have hmn : m ≤ n := Nat.floor_le_of_le (mul_le_of_le_one_right hn'.le ht1)
  obtain ⟨e', he', he'e, he't⟩ := exists_le_of_tr he (t := (m : ℝ) / n) (by positivity) (by
    rw [div_le_iff₀ hn', mul_comm]; exact hm)
  have hee' : e * e' = e' := by
    simpa [he.isSelfAdjoint.star_eq, he'.isSelfAdjoint.star_eq] using congrArg star he'e
  have hd : IsStarProjection (e - e') := he'.sub_of_mul_eq_left he he'e
  have hdd : ‖toL2 (e - e')‖ ≤ η ^ 2 := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [← tr_re_isStarProjection hd, map_sub, Complex.sub_re, he't]
    have h1 : (n : ℝ) * (tr e).re ≤ m + 1 := (Nat.lt_floor_add_one _).le
    have h2 : (η ^ 2)⁻¹ ^ 2 ≤ n := hK₀.le.trans (by exact_mod_cast (by omega : K₀ ≤ n))
    rw [inv_pow, inv_le_iff_one_le_mul₀ (by positivity)] at h2
    rw [sub_le_iff_le_add, ← mul_le_mul_iff_of_pos_left hn', mul_add, mul_div_cancel₀ _ hn'.ne']
    linarith
  obtain ⟨Y, hY⟩ := hG e (Finset.mem_insert_self _ _)
  obtain ⟨G', T, hrange, hTm, hTd⟩ := exists_diagonal_near hn hmn G he' he't (Y := Y)
    (δ := 2 * η ^ 2) (by
      rw [show e' - G Y = (e - G Y) - (e - e') by abel, map_sub]
      exact (norm_sub_le _ _).trans (by linarith))
  set f := ∑ i ∈ T, G' (single i i 1) with hf'
  have hfT : ∀ {i}, i ∈ T → f * G' (single i i 1) = G' (single i i 1) := fun {i} hi => by
    rw [hf', Finset.sum_mul, Finset.sum_eq_single i (fun j _ hj => by
        rw [← map_mul, single_mul_single_of_ne (h := hj), map_zero]) (fun h => absurd hi h),
      ← map_mul, single_mul_single_same, mul_one]
  have hf : IsStarProjection f := by
    refine ⟨?_, isSelfAdjoint_sum _ fun i _ => (isStarProjection_map_single G' i).isSelfAdjoint⟩
    show f * f = f
    conv_lhs => arg 2; rw [hf']
    rw [Finset.mul_sum, hf']
    exact Finset.sum_congr rfl fun i hi => hfT hi
  have htrf : (tr e').re = (tr f).re := by
    have hcard : (T.card : ℝ) = m := by exact_mod_cast hTm
    rw [he't, hf', map_sum, Complex.re_sum, Finset.sum_congr rfl fun i _ => tr_map_single G' i,
      Finset.sum_const, nsmul_eq_mul, hcard, Fintype.card_fin, div_eq_mul_inv]
  obtain ⟨v, hv, hv', hvf, hev, hvd⟩ := exists_partialIsometry_near he' hf htrf
  have hdev : (e - e') * v = 0 := by
    rw [sub_mul, hev, ← hev, ← mul_assoc, hee', hev, sub_self]
  have hvde : star v * (e - e') = 0 := by
    simpa [hd.isSelfAdjoint.star_eq] using congrArg star hdev
  -- the algebra in the corner
  set B := Submodule.span ℂ (Set.range fun p : T × T => G' (single (p.1 : Fin n) (p.2 : Fin n) 1))
  let L : M →ₗ[ℂ] M := (LinearMap.mulLeft ℂ v).comp (LinearMap.mulRight ℂ (star v))
  have hBmul : ∀ a ∈ B, ∀ b ∈ B, a * f * b ∈ B := by
    intro a ha b hb
    induction ha using Submodule.span_induction with
    | mem a ha =>
      induction hb using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨⟨i, j⟩, rfl⟩ := ha
        obtain ⟨⟨k, l⟩, rfl⟩ := hb
        dsimp only
        rw [show G' (single (i : Fin n) (j : Fin n) 1) =
            G' (single (i : Fin n) (j : Fin n) 1) * G' (single (j : Fin n) (j : Fin n) 1) by
          rw [← map_mul, single_mul_single_same, mul_one],
          mul_assoc _ _ f, show G' (single (j : Fin n) (j : Fin n) 1) * f =
            G' (single (j : Fin n) (j : Fin n) 1) by
          simpa [hf.isSelfAdjoint.star_eq, (isStarProjection_map_single G' _).isSelfAdjoint.star_eq]
            using congrArg star (hfT j.2),
          mul_assoc _ (G' (single (j : Fin n) (j : Fin n) 1)) (G' _), ← map_mul, ← map_mul]
        rcases eq_or_ne (j : Fin n) k with hjk | hjk
        · rw [← hjk, single_mul_single_same, single_mul_single_same, mul_one, mul_one]
          exact Submodule.subset_span ⟨(i, l), rfl⟩
        · rw [single_mul_single_of_ne (h := hjk), mul_zero, map_zero]
          exact B.zero_mem
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add]; exact B.add_mem hx hy
      | smul c x _ hx => rw [mul_smul_comm]; exact B.smul_mem c hx
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul, add_mul]; exact B.add_mem hx hy
    | smul c x _ hx => rw [smul_mul_assoc, smul_mul_assoc]; exact B.smul_mem c hx
  have hBstar : ∀ a ∈ B, star a ∈ B := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨⟨i, j⟩, rfl⟩ := ha
      refine Submodule.subset_span ⟨(j, i), ?_⟩
      simp [← map_star, Matrix.star_eq_conjTranspose]
    | zero => simp
    | add x y _ _ hx hy => rw [star_add]; exact B.add_mem hx hy
    | smul c x _ hx => rw [star_smul]; exact B.smul_mem _ hx
  have hfB : f ∈ B :=
    Submodule.sum_mem _ fun i hi => Submodule.subset_span ⟨(⟨i, hi⟩, ⟨i, hi⟩), rfl⟩
  have hf0 : ∀ {i}, i ∉ T → f * G' (single i i 1) = 0 ∧ G' (single i i 1) * f = 0 :=
      fun {i} hi => by
    have h0 : f * G' (single i i 1) = 0 := by
      rw [hf', Finset.sum_mul]
      exact Finset.sum_eq_zero fun j hj => by
        rw [← map_mul, single_mul_single_of_ne (h := fun h => hi (by rw [← h]; exact hj)), map_zero]
    exact ⟨h0, by simpa [hf.isSelfAdjoint.star_eq,
      (isStarProjection_map_single G' i).isSelfAdjoint.star_eq] using congrArg star h0⟩
  have hff : ∀ X, f * G' X * f ∈ B := fun X => by
    rw [Matrix.matrix_eq_sum_single X]
    simp only [map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
    rw [show single i j (X i j) =
        X i j • (single i i (1 : ℂ) * single i j 1 * single j j 1) by simp,
      map_smul, mul_smul_comm, smul_mul_assoc]
    refine B.smul_mem _ ?_
    rw [map_mul, map_mul, show f * (G' (single i i 1) * G' (single i j 1) * G' (single j j 1)) * f =
      f * G' (single i i 1) * G' (single i j 1) * (G' (single j j 1) * f) by noncomm_ring]
    by_cases hi : i ∈ T
    · by_cases hj : j ∈ T
      · rw [hfT hi, show G' (single j j 1) * f = G' (single j j 1) by
          simpa [hf.isSelfAdjoint.star_eq, (isStarProjection_map_single G' _).isSelfAdjoint.star_eq]
            using congrArg star (hfT hj), ← map_mul, ← map_mul, single_mul_single_same,
          single_mul_single_same, one_mul, mul_one]
        exact Submodule.subset_span ⟨(⟨i, hi⟩, ⟨j, hj⟩), rfl⟩
      · rw [(hf0 hj).2, mul_zero]; exact B.zero_mem
    · rw [(hf0 hi).1, zero_mul, zero_mul]; exact B.zero_mem
  refine ⟨B.map L ⊔ ℂ ∙ (e - e'), ?_, ?_, ?_, ?_, fun x hx => ?_⟩
  · have : FiniteDimensional ℂ B := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    infer_instance
  · refine Submodule.mem_sup.2 ⟨L f, ⟨f, hfB, rfl⟩, e - e', Submodule.mem_span_singleton_self _, ?_⟩
    simp only [L, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    rw [← mul_assoc, hvf, hv', add_sub_cancel]
  · intro a ha b hb
    obtain ⟨_, ⟨a, ha', rfl⟩, _, hc, rfl⟩ := Submodule.mem_sup.1 ha
    obtain ⟨_, ⟨b, hb', rfl⟩, _, hd', rfl⟩ := Submodule.mem_sup.1 hb
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hc
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hd'
    refine Submodule.mem_sup.2 ⟨L (a * f * b), ⟨_, hBmul a ha' b hb', rfl⟩, (c * d) • (e - e'),
      Submodule.mem_span_singleton.2 ⟨_, rfl⟩, ?_⟩
    simp only [L, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
      hd.isIdempotentElem.eq]
    rw [show v * (a * star v) * (v * (b * star v)) = v * (a * (star v * v) * b * star v) by
        noncomm_ring, hv, show v * (a * star v) * (e - e') = v * a * (star v * (e - e')) by
        noncomm_ring, hvde, show (e - e') * (v * (b * star v)) = (e - e') * v * (b * star v) by
        noncomm_ring, hdev]
    simp [smul_smul, mul_comm c d]
  · intro a ha
    obtain ⟨_, ⟨a, ha', rfl⟩, _, hc, rfl⟩ := Submodule.mem_sup.1 ha
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hc
    refine Submodule.mem_sup.2 ⟨L (star a), ⟨_, hBstar a ha', rfl⟩, star c • (e - e'),
      Submodule.mem_span_singleton.2 ⟨_, rfl⟩, ?_⟩
    simp [L, star_smul, hd.isSelfAdjoint.star_eq, mul_assoc]
  · obtain ⟨X, hX⟩ := hG x (Finset.mem_insert_of_mem hx)
    obtain ⟨X', hX'⟩ := hrange.symm.subset ⟨X, rfl⟩
    refine ⟨L (f * G' X' * f), Submodule.mem_sup_left ⟨_, hff X', rfl⟩, ?_⟩
    simp only [L, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    have hvs : f * star v = star v := by
      simpa [hf.isSelfAdjoint.star_eq] using congrArg star hvf
    rw [show v * (f * G' X' * f * star v) = v * f * G' X' * (f * star v) by noncomm_ring, hvf, hvs,
      hX']
    have hxn : ‖x‖ ≤ C := (Finset.single_le_sum (fun z _ => norm_nonneg z) hx).trans
      (le_add_of_nonneg_right zero_le_one)
    have he'f : ‖toL2 (e' - f)‖ ≤ 6 * η := by
      refine hTd.trans ?_
      have h2 : Real.sqrt (2 * (2 * η ^ 2)) ≤ 2 * η := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        nlinarith [sq_nonneg η]
      nlinarith [min_le_left (1 : ℝ) (ε / (128 * C)), sq_nonneg η]
    have hv1 : ‖v‖ ≤ 1 := by
      have := congrArg (‖·‖) hv
      simp only [CStarRing.norm_star_mul_self] at this
      nlinarith [norm_nonneg v, hf.norm_le, norm_nonneg f]
    have hve : ‖toL2 (e' - v)‖ ≤ 54 * η := by
      rw [map_sub, norm_sub_rev, ← map_sub]
      exact hvd.trans (by linarith)
    have h2 : ‖toL2 ((e - e') * x * e)‖ ≤ η ^ 2 * C := (norm_toL2_mul_le' _ _).trans <|
      (mul_le_of_le_one_right (norm_nonneg _) he.norm_le).trans <| (norm_toL2_mul_le' _ _).trans <|
      mul_le_mul hdd hxn (norm_nonneg _) (by positivity)
    have h2' : ‖toL2 (e' * x * (e - e'))‖ ≤ η ^ 2 * C := by
      refine (norm_toL2_mul_le _ _).trans ?_
      rw [mul_comm]
      exact mul_le_mul hdd ((norm_mul_le _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) he'.norm_le).trans hxn)) (norm_nonneg _)
        (by positivity)
    have h3 : ‖toL2 ((e' - v) * x * e')‖ ≤ 54 * η * C := (norm_toL2_mul_le' _ _).trans <|
      (mul_le_of_le_one_right (norm_nonneg _) he'.norm_le).trans <|
      (norm_toL2_mul_le' _ _).trans <| mul_le_mul hve hxn (norm_nonneg _) (by positivity)
    have h4 : ‖toL2 (v * x * (e' - star v))‖ ≤ 54 * η * C := by
      refine (norm_toL2_mul_le _ _).trans ?_
      rw [show e' - star v = star (e' - v) by rw [star_sub, he'.isSelfAdjoint.star_eq],
        norm_toL2_star, mul_comm]
      exact mul_le_mul hve ((norm_mul_le _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hv1).trans hxn)) (norm_nonneg _) (by positivity)
    have h5 : ‖toL2 (v * (x - G X) * star v)‖ ≤ η ^ 2 :=
      (norm_toL2_mul_le' _ _).trans <| (mul_le_of_le_one_right (norm_nonneg _)
        (by rw [norm_star]; exact hv1)).trans <| (norm_toL2_mul_le _ _).trans <|
        (mul_le_of_le_one_left (norm_nonneg _) hv1).trans hX.le
    have hsum : x - v * G X * star v = (e - e') * x * e + e' * x * (e - e') +
        (e' - v) * x * e' + v * x * (e' - star v) + v * (x - G X) * star v := by
      conv_lhs => rw [← hF x hx]
      noncomm_ring
    rw [hsum]
    simp only [map_add]
    refine lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans
      (add_le_add_left ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)) _)) ?_
    have hC1 : 1 ≤ C := le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    have hη1 : η ≤ 1 := min_le_left _ _
    have hη2 : η * (128 * C) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith [mul_le_mul_of_nonneg_left hη1 (mul_pos hη hC).le, mul_le_mul hη1 hC1]

end Canon.FiniteVonNeumannAlgebra

namespace Canon.Subfactor.PopaClassification

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]

namespace IsTunnel

variable {S : ℕ → Subfactor M} {e : ℕ → M} {lam : ℝ} (h : IsTunnel S e lam)

include h

/-- Right multiplication by a projection of the tunnel scales the trace norm of the next level. -/
theorem norm_toL2_mul_proj (j : ℕ) {a : M} (ha : a ∈ S (j + 1)) :
    ‖toL2 (a * e j)‖ = Real.sqrt lam * ‖toL2 a‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (toL2 (a * e j))), ← Real.sqrt_sq (norm_nonneg (toL2 a)),
    ← Real.sqrt_mul h.lam_pos.le, norm_toL2_sq, norm_toL2_sq, ← Complex.re_ofReal_mul,
    ← h.tr_mul_proj j (mul_mem (star_mem ha) ha), star_mul,
    (h.isStarProjection j).isSelfAdjoint.star_eq, mul_assoc, tr_mul_comm]
  rw [mul_assoc, mul_assoc, (h.isStarProjection j).isIdempotentElem.eq, ← mul_assoc]

/-- The corner of `e j` in `S j` is `S (j + 2) e j`. -/
theorem exists_proj_mul_mul_eq (j : ℕ) {x : M} (hx : x ∈ S j) :
    ∃ c ∈ S (j + 2), e j * x * e j = c * e j := by
  have hs := h.span j x hx
  clear hx
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    refine ⟨(S (j + 2)).condExp a * (S (j + 2)).condExp b,
      mul_mem ((S (j + 2)).condExp a).2 ((S (j + 2)).condExp b).2, ?_⟩
    rw [show e j * (a * e j * b) * e j = (e j * a * e j) * (b * e j) by noncomm_ring,
      h.corner j a ha, mul_assoc, ← mul_assoc (e j), h.corner j b hb, mul_assoc]
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨c, hc, hc'⟩ := ihx
    obtain ⟨d, hd, hd'⟩ := ihy
    exact ⟨c + d, add_mem hc hd, by rw [mul_add, add_mul, hc', hd', add_mul]⟩
  | smul c x _ ih =>
    obtain ⟨d, hd, hd'⟩ := ih
    exact ⟨c • d, SMulMemClass.smul_mem c hd, by
      rw [mul_smul_comm, smul_mul_assoc, hd', smul_mul_assoc]⟩

/-- Finitely many elements of a level are near a finite dimensional algebra in that level. -/
theorem exists_finiteDimensional_approx_level (hM : IsHyperfinite M) (hN : IsHyperfinite (S 1)) :
    ∀ j (F : Finset (S j)), ∀ ε > (0 : ℝ), ∃ B : StarSubalgebra ℂ (S j), FiniteDimensional ℂ B ∧
      ∀ x ∈ F, ∃ y ∈ B, ‖toL2 (x - y)‖ < ε
  | 0, F, ε, hε => by
    classical
    obtain ⟨B, hB, happ⟩ := FiniteVonNeumannAlgebra.exists_finiteDimensional_approx hM
      (F.image (fun x : S 0 => (x : M))) hε
    let inc : S 0 →⋆ₐ[ℂ] M := (S 0).toStarSubalgebra.subtype
    refine ⟨B.comap inc, ?_, fun x hx => ?_⟩
    · exact FiniteDimensional.of_injective
        ({ toFun := fun a => ⟨inc a.1, a.2⟩
           map_add' := fun a b => Subtype.ext (map_add inc a.1 b.1)
           map_smul' := fun c a => Subtype.ext (map_smul inc c a.1) } :
          B.comap inc →ₗ[ℂ] B)
        fun a b hab => Subtype.ext (Subtype.ext (congrArg (fun z : B => (z : M)) hab))
    · obtain ⟨y, hy, hlt⟩ := happ _ (Finset.mem_image_of_mem _ hx)
      exact ⟨⟨y, h.top y⟩, hy, by rw [norm_toL2] at hlt ⊢; exact hlt⟩
  | 1, F, ε, hε => FiniteVonNeumannAlgebra.exists_finiteDimensional_approx hN F hε
  | j + 2, F, ε, hε => by
    classical
    have he := h.isStarProjection j
    have hmem : ∀ {a : M}, a ∈ S (j + 2) → a ∈ S j := fun ha => h.subset (by omega) ha
    let ej : S j := ⟨e j, h.mem j⟩
    have hej : IsStarProjection ej :=
      ⟨Subtype.ext he.isIdempotentElem.eq, Subtype.ext he.isSelfAdjoint.star_eq⟩
    let up : S (j + 2) →ₗ[ℂ] S j :=
      { toFun := fun a => ⟨(a : M) * e j, mul_mem (hmem a.2) (h.mem j)⟩
        map_add' := fun a b => Subtype.ext (add_mul (a : M) b (e j))
        map_smul' := fun c a => Subtype.ext (smul_mul_assoc c (a : M) (e j)) }
    have hmul : ∀ a b, up (a * b) = up a * up b := fun a b => Subtype.ext <| by
      show (a : M) * b * e j = a * e j * (b * e j)
      rw [mul_assoc (a : M) (e j), ← mul_assoc (e j), ← h.commute j b b.2, mul_assoc (b : M),
        he.isIdempotentElem.eq, mul_assoc]
    have hstar : ∀ a, up (star a) = star (up a) := fun a => Subtype.ext <| by
      show star (a : M) * e j = star ((a : M) * e j)
      rw [star_mul, he.isSelfAdjoint.star_eq, h.commute j _ (star_mem a.2)]
    have hone : up 1 = ej := Subtype.ext (one_mul _)
    have hnorm : ∀ a, ‖toL2 (up a)‖ = Real.sqrt lam * ‖toL2 a‖ := fun a => by
      have := h.norm_toL2_mul_proj j (h.antitone (j + 1) a.2)
      rw [norm_toL2, norm_toL2] at this ⊢
      exact this
    have hlam := Real.sqrt_pos.2 h.lam_pos
    have hinj : Function.Injective up := (injective_iff_map_eq_zero up).2 fun a ha => by
      refine toL2_injective ?_
      have := hnorm a
      rw [ha, map_zero, norm_zero, eq_comm, mul_eq_zero_iff_left hlam.ne', norm_eq_zero] at this
      rw [this, map_zero]
    have hcorner : ∀ a, ej * up a * ej = up a := fun a => Subtype.ext <| by
      show e j * ((a : M) * e j) * e j = a * e j
      rw [← mul_assoc, ← h.commute j a a.2, mul_assoc, mul_assoc, he.isIdempotentElem.eq,
        he.isIdempotentElem.eq]
    have hsurj : ∀ x : S j, ej * x * ej = x → ∃ a, up a = x := fun x hx => by
      obtain ⟨c, hc, hc'⟩ := h.exists_proj_mul_mul_eq j x.2
      exact ⟨⟨c, hc⟩, (Subtype.ext (by exact hc'.symm)).trans hx⟩
    obtain ⟨V, hV, hone', hVmul, hVstar, happ⟩ := FiniteVonNeumannAlgebra.exists_corner_approx
      (exists_finiteDimensional_approx_level hM hN j) hej (F.image up)
      (fun x hx => by obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx; exact hcorner a)
      (ε := Real.sqrt lam * ε) (by positivity)
    let A : StarSubalgebra ℂ (S (j + 2)) :=
      { carrier := {a | up a ∈ V}
        mul_mem' := fun {a b} ha hb => by
          show up (a * b) ∈ V
          rw [hmul]; exact hVmul _ ha _ hb
        one_mem' := show up 1 ∈ V from hone ▸ hone'
        add_mem' := fun {a b} ha hb => by
          show up (a + b) ∈ V
          rw [map_add]; exact V.add_mem ha hb
        zero_mem' := show up 0 ∈ V by rw [map_zero]; exact V.zero_mem
        algebraMap_mem' := fun c => by
          show up (algebraMap ℂ _ c) ∈ V
          rw [Algebra.algebraMap_eq_smul_one, map_smul, hone]; exact V.smul_mem c hone'
        star_mem' := fun {a} ha => by
          show up (star a) ∈ V
          rw [hstar]; exact hVstar _ ha }
    refine ⟨A, FiniteDimensional.of_injective
      ({ toFun := fun a => ⟨up a.1, a.2⟩
         map_add' := fun a b => Subtype.ext (map_add up a.1 b.1)
         map_smul' := fun c a => Subtype.ext (map_smul up c a.1) } : A →ₗ[ℂ] V)
      fun a b hab => Subtype.ext (hinj (congrArg Subtype.val hab)), fun x hx => ?_⟩
    obtain ⟨b, hb, hlt⟩ := happ _ (Finset.mem_image_of_mem up hx)
    set b' := ej * b * ej with hb'
    have hb'V : b' ∈ V := hVmul _ (hVmul _ hone' _ hb) _ hone'
    obtain ⟨y, hy⟩ := hsurj b' (by
      rw [hb', ← mul_assoc, ← mul_assoc, hej.isIdempotentElem.eq, mul_assoc, mul_assoc,
        hej.isIdempotentElem.eq, ← mul_assoc])
    refine ⟨y, show up y ∈ V by rw [hy]; exact hb'V, lt_of_mul_lt_mul_left ?_ hlam.le⟩
    rw [← hnorm, map_sub, hy, hb']
    refine lt_of_le_of_lt ?_ hlt
    rw [show up x - ej * b * ej = ej * (up x - b) * ej by rw [mul_sub, sub_mul, hcorner]]
    exact (norm_toL2_mul_le' _ _).trans <|
      (mul_le_of_le_one_right (norm_nonneg _) hej.norm_le).trans
      <| (norm_toL2_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hej.norm_le)

/-- The levels of a tunnel of hyperfinite factors contain approximating matrix algebras. -/
theorem exists_matrix_approx (hM : IsHyperfinite M) (hN : IsHyperfinite (S 1)) :
    ∀ j (F : Finset M), (∀ x ∈ F, x ∈ S j) → ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ n ≥ K, n ≠ 0 →
      ∃ φ : Matrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] M, (∀ X, φ X ∈ S j) ∧
        ∀ x ∈ F, ∃ X, twoNorm (x - φ X) < ε := by
  classical
  intro j F hF ε hε
  obtain ⟨K, hK⟩ := FiniteVonNeumannAlgebra.exists_matrix_approx_of_forall_approx
    (h.exists_finiteDimensional_approx_level hM hN j)
    (F.attach.image fun x : {z // z ∈ F} => (⟨x.1, hF x.1 x.2⟩ : S j)) hε
  refine ⟨K, fun n hn hn0 => ?_⟩
  obtain ⟨φ, hφ⟩ := hK n hn hn0
  let inc : S j →⋆ₐ[ℂ] M := (S j).toStarSubalgebra.subtype
  refine ⟨inc.comp φ, fun X => (φ X).2, fun x hx => ?_⟩
  obtain ⟨X, hX⟩ := hφ _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨x, hx⟩))
  exact ⟨X, by rw [norm_toL2] at hX; exact hX⟩

/-- The products of `L` alternate projections of the tunnel and their complements. -/
theorem exists_partition_relComm (L : ℕ) : ∀ i, ∃ (r : ℕ) (q : Fin r → M),
    (∀ k, q k ∈ relComm S i (i + 2 * L) ∧ IsStarProjection (q k) ∧
      (tr (q k)).re ≤ max lam (1 - lam) ^ L) ∧
      (∀ k k', k ≠ k' → q k * q k' = 0) ∧ ∑ k, q k = 1 := by
  induction L with
  | zero =>
    exact fun i => ⟨1, fun _ => 1, fun _ => ⟨one_mem _, .one _, by simp [tr_one]⟩,
      fun k k' hk => absurd (Subsingleton.elim k k') hk, by simp⟩
  | succ L ih =>
    intro i
    obtain ⟨r, q, hq, hort, hone⟩ := ih (i + 2)
    have he := h.isStarProjection i
    let g : Bool → M := fun b => if b then e i else 1 - e i
    have hgp : ∀ b, IsStarProjection (g b) := fun b => by cases b <;> simp [g, he, he.one_sub]
    have hgc : ∀ b, ∀ y ∈ S (i + 2), y * g b = g b * y := fun b y hy => by
      cases b <;> simp [g, mul_sub, sub_mul, h.commute i y hy]
    have hgg : ∀ b b', b ≠ b' → g b * g b' = 0 := fun b b' hb => by
      cases b <;> cases b' <;> simp_all [g, mul_sub, sub_mul, he.isIdempotentElem.eq]
    let σ : Fin (2 * r) ≃ Bool × Fin r :=
      (Fintype.equivFinOfCardEq (by simp)).symm
    have hqS : ∀ k, q k ∈ S (i + 2) := fun k => (mem_relComm_iff.1 (hq k).1).1
    refine ⟨2 * r, fun k => g (σ k).1 * q (σ k).2, fun k => ⟨?_, ?_, ?_⟩, fun k k' hk => ?_, ?_⟩
    · refine mem_relComm_iff.2 ⟨mul_mem ?_ (h.subset (by omega) (hqS _)), fun y hy => ?_⟩
      · cases (σ k).1 <;> simp only [g, if_true, Bool.false_eq_true, if_false]
        · exact sub_mem (one_mem _) (h.mem i)
        · exact h.mem i
      · rw [← mul_assoc, hgc _ y (h.subset (by omega) hy), mul_assoc,
          (mem_relComm_iff.1 (hq _).1).2 y (by
            rwa [show i + 2 + 2 * L = i + 2 * (L + 1) by ring]), mul_assoc]
    · exact (hgp _).mul (hq _).2.1 (hgc _ _ (hqS _)).symm
    · have ht := (hq (σ k).2).2.2
      have ht0 : 0 ≤ (tr (q (σ k).2)).re := by
        rw [tr_re_isStarProjection (hq _).2.1]; positivity
      have htr := h.tr_mul_proj i (h.antitone (i + 1) (hqS (σ k).2))
      rw [tr_mul_comm] at htr
      cases hb : (σ k).1
      · simp only [hb, g, Bool.false_eq_true, if_false, sub_mul, one_mul, map_sub,
          Complex.sub_re, htr, Complex.re_ofReal_mul, pow_succ']
        nlinarith [le_max_right lam (1 - lam), h.lam_lt_one]
      · simp only [hb, g, if_true, htr, Complex.re_ofReal_mul, pow_succ']
        exact mul_le_mul (le_max_left _ _) ht ht0 (h.lam_pos.le.trans (le_max_left _ _))
    · rw [mul_assoc, ← mul_assoc (q _), hgc _ _ (hqS _), mul_assoc, ← mul_assoc]
      by_cases hb : (σ k).1 = (σ k').1
      · rw [hort _ _ fun h' => hk (σ.injective (Prod.ext hb h')), mul_zero]
      · rw [hgg _ _ hb, zero_mul]
    · rw [σ.sum_comp fun p => g p.1 * q p.2, Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, hone, mul_one]
      simp [g]

/-- The relative commutants contain partitions of the unit into projections of small trace. -/
theorem exists_small : ∀ i, ∀ δ > (0 : ℝ), ∃ n ≥ i, ∃ (r : ℕ) (q : Fin r → M),
    (∀ k, q k ∈ relComm S i n ∧ IsStarProjection (q k) ∧ (tr (q k)).re < δ) ∧
      (∀ k k', k ≠ k' → q k * q k' = 0) ∧ ∑ k, q k = 1 := by
  intro i δ hδ
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one hδ
    (max_lt h.lam_lt_one (sub_lt_self 1 h.lam_pos))
  obtain ⟨r, q, hq, hort, hone⟩ := h.exists_partition_relComm L i
  exact ⟨i + 2 * L, Nat.le_add_right _ _, r, q,
    fun k => ⟨(hq k).1, (hq k).2.1, (hq k).2.2.trans_lt hL⟩, hort, hone⟩

end IsTunnel

end Canon.Subfactor.PopaClassification

end
