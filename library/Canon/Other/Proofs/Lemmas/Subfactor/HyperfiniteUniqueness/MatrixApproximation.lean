import Canon.Other.Proofs.Lemmas.Subfactor.HyperfiniteUniqueness.ProjectionTrace
import Canon.Other.Proofs.Lemmas.Subfactor.MatrixProjection
import Canon.Other.Proofs.Lemmas.Subfactor.MinimalProjection
import Canon.Other.Proofs.Lemmas.Subfactor.DoubleCommutant
import Canon.Other.Proofs.Subfactor.Hyperfinite
import Canon.Other.Proofs.Lemmas.Subfactor.StandardForm
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Approximation by matrix algebras in a hyperfinite II₁ factor

In a hyperfinite II₁ factor finitely many elements are near every large enough unital matrix
subalgebra suitably placed, and a given unital matrix subalgebra can be enlarged to one that is
near prescribed elements.

## Main results

* `Canon.FiniteVonNeumannAlgebra.exists_matrix_approx`
* `Canon.FiniteVonNeumannAlgebra.exists_matrix_refinement`
-/

open Filter Topology Matrix
open scoped InnerProductSpace ComplexOrder Kronecker

universe u

namespace Canon.FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M]

section MatrixHom

variable {ι : Type} [Fintype ι] [DecidableEq ι] {w : ι → M} {q : M}

/-- The unital ⋆-homomorphism of a matrix algebra given by columns of matrix units. -/
noncomputable def matrixHom (w : ι → M) (q : M)
    (hw : ∀ i j, star (w i) * w j = if i = j then q else 0) (hwq : ∀ i, w i * q = w i)
    (h1 : ∑ i, w i * star (w i) = 1) : Matrix ι ι ℂ →⋆ₐ[ℂ] M where
  toFun X := ∑ i, ∑ j, X i j • (w i * star (w j))
  map_one' := by simp [Matrix.one_apply, ite_smul, h1]
  map_mul' X Y := by
    have hterm : ∀ i j k l, w i * star (w j) * (w k * star (w l)) =
        if j = k then w i * star (w l) else 0 := fun i j k l => by
      rw [show w i * star (w j) * (w k * star (w l)) = w i * (star (w j) * w k) * star (w l) by
        noncomm_ring, hw]
      split_ifs with h
      · rw [hwq]
      · simp
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, hterm, smul_ite, smul_zero,
      Matrix.mul_apply, Finset.sum_smul]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
  map_zero' := by simp
  map_add' X Y := by simp [add_smul, Finset.sum_add_distrib]
  commutes' c := by
    simp [Matrix.algebraMap_matrix_apply, ite_smul, Algebra.algebraMap_eq_smul_one,
      ← Finset.smul_sum, h1]
  map_star' X := by
    simp only [Matrix.star_apply, star_sum, star_smul, star_mul, star_star]
    exact Finset.sum_comm

/-- The value of the homomorphism on a matrix unit. -/
theorem matrixHom_single (hw : ∀ i j, star (w i) * w j = if i = j then q else 0)
    (hwq : ∀ i, w i * q = w i) (h1 : ∑ i, w i * star (w i) = 1) (a b : ι) :
    matrixHom w q hw hwq h1 (single a b 1) = w a * star (w b) := by
  show ∑ i, ∑ j, single a b (1 : ℂ) i j • (w i * star (w j)) = w a * star (w b)
  rw [Finset.sum_eq_single a (fun i _ hi => ?_) (by simp),
    Finset.sum_eq_single b (fun j _ hj => ?_) (by simp)]
  · simp
  · simp [single, Ne.symm hj]
  · simp [single, Ne.symm hi]

end MatrixHom

/-- The image of a diagonal matrix unit is a projection. -/
theorem isStarProjection_map_single {ι : Type} [Fintype ι] [DecidableEq ι]
    (φ : Matrix ι ι ℂ →⋆ₐ[ℂ] M) (i : ι) : IsStarProjection (φ (single i i 1)) :=
  (Subfactor.MatrixProjection.isStarProjection_single i).map φ

variable [FiniteVonNeumannAlgebra M]

/-- A unital matrix subalgebra carries the normalised trace of matrices. -/
theorem tr_map_matrix {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (φ : Matrix ι ι ℂ →⋆ₐ[ℂ] M) (X : Matrix ι ι ℂ) :
    tr (φ X) = (Fintype.card ι : ℂ)⁻¹ * X.trace := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h := Subfactor.MatrixProjection.eq_smul_trace (φ := (tr (M := M)).comp
      φ.toAlgHom.toLinearMap)
    (fun A B => by simp [tr_mul_comm (φ A)]) i
  have h1 := h 1
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, StarAlgHom.coe_toAlgHom, map_one,
    tr_one, Matrix.trace_one] at h h1
  rw [h, eq_inv_of_mul_eq_one_left h1.symm]

/-- The trace of the image of a matrix unit. -/
theorem tr_map_single {ι : Type} [Fintype ι] [DecidableEq ι] (φ : Matrix ι ι ℂ →⋆ₐ[ℂ] M)
    (i : ι) : (tr (φ (single i i 1))).re = (Fintype.card ι : ℝ)⁻¹ := by
  have : Nonempty ι := ⟨i⟩
  simp [tr_map_matrix]

/-- The norm of the trace on a unital matrix subalgebra depends on the matrix alone. -/
theorem norm_toL2_map_matrix_sq {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (φ : Matrix ι ι ℂ →⋆ₐ[ℂ] M) (X : Matrix ι ι ℂ) :
    ‖toL2 (φ X)‖ ^ 2 = ((Fintype.card ι : ℂ)⁻¹ * (star X * X).trace).re := by
  rw [norm_toL2_sq, ← map_star, ← map_mul, tr_map_matrix]

/-- In a hyperfinite algebra finitely many elements are near one finite dimensional subalgebra. -/
theorem exists_finiteDimensional_approx (hM : IsHyperfinite M) (F : Finset M) {ε : ℝ}
    (hε : 0 < ε) : ∃ B : StarSubalgebra ℂ M, FiniteDimensional ℂ B ∧
      ∀ x ∈ F, ∃ y ∈ B, ‖toL2 (x - y)‖ < ε := by
  classical
  obtain ⟨A, hmono, hfd, hA⟩ := hM
  have happ : ∀ x : M, ∃ n y, leftMul y ∈ A n ∧ ‖toL2 (x - y)‖ < ε := fun x => by
    have hx : leftMul x ∈ Set.centralizer (Set.centralizer (⋃ n, (A n : Set (L2 M →L[ℂ] L2 M)))) :=
      hA ▸ (⟨x, rfl⟩ : leftMul x ∈ ((leftMul (M := M)).range : Set (L2 M →L[ℂ] L2 M)))
    obtain ⟨_, hv, hlt⟩ := Metric.mem_closure_iff.1
      (apply_mem_closure_of_mem_centralizer_centralizer hmono hx (toL2 1)) ε hε
    obtain ⟨n, T, hT, rfl⟩ := Set.mem_iUnion.1 hv
    obtain ⟨y, rfl⟩ : T ∈ ((leftMul (M := M)).range : Set (L2 M →L[ℂ] L2 M)) :=
      hA ▸ Set.subset_centralizer_centralizer (Set.mem_iUnion.2 ⟨n, hT⟩)
    refine ⟨n, y, hT, ?_⟩
    change dist (leftMul x (toL2 1)) (leftMul y (toL2 1)) < ε at hlt
    rwa [leftMul_toL2, leftMul_toL2, mul_one, mul_one, dist_eq_norm, ← map_sub] at hlt
  choose n y hy hlt using happ
  refine ⟨(A (F.sup n)).comap leftMul, ?_, fun x hx =>
    ⟨y x, hmono (Finset.le_sup hx) (hy x), hlt x⟩⟩
  have := hfd (F.sup n)
  let f : (A (F.sup n)).comap (leftMul (M := M)) →ₗ[ℂ] A (F.sup n) :=
    { toFun := fun a => ⟨leftMul (a : M), a.2⟩
      map_add' := fun a b => Subtype.ext (map_add leftMul (a : M) b)
      map_smul' := fun c a => Subtype.ext (map_smul leftMul c (a : M)) }
  exact FiniteDimensional.of_injective f fun a b hab =>
    Subtype.ext (leftMul_injective (congrArg Subtype.val hab))

variable [IIOneFactor M]

/-- Projections of equal trace are equivalent. -/
theorem exists_partialIsometry_of_tr_eq {e f : M} (he : IsStarProjection e)
    (hf : IsStarProjection f) (h : (tr e).re = (tr f).re) :
    ∃ v : M, star v * v = f ∧ v * star v = e ∧ v * f = v ∧ e * v = v :=
  let ⟨v, h1, h2, h3, h4, _⟩ := exists_partialIsometry_near he hf h
  ⟨v, h1, h2, h3, h4⟩

open scoped Classical in
/-- A finite dimensional subalgebra is near every large enough matrix algebra, suitably placed. -/
theorem exists_matrix_approx_of_finiteDimensional (B : StarSubalgebra ℂ M)
    [FiniteDimensional ℂ B] {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ n ≥ K, n ≠ 0 → ∃ φ : Matrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] M,
      ∀ x ∈ B, ∃ X, ‖toL2 (x - φ X)‖ ≤ ‖x‖ * ε := by
  let τ : B →ₗ[ℂ] ℂ := (tr (M := M)).comp B.toSubalgebra.val.toLinearMap
  have hτ : ∀ x : B, x ≠ 0 → 0 < τ (star x * x) := fun x hx =>
    tr_star_mul_self_pos (x : M) fun h => hx (Subtype.ext h)
  obtain ⟨m, a, hamin, haorth, hasum⟩ :=
    Subfactor.exists_isMinimalProjection_sum_eq (IsStarProjection.one B)
  obtain ⟨S, hSmin, hS⟩ := Subfactor.exists_minimalProjection_representatives hτ
  have hS' : ∀ i, ∃ s : S, ∃ v, star v * v = a i ∧ v * star v = s.1 := fun i => by
    obtain ⟨s, ⟨hs, v, hv⟩, -⟩ := hS _ (hamin i)
    exact ⟨⟨s, hs⟩, v, hv⟩
  choose cls v hv hv' using hS'
  obtain ⟨K, hK⟩ := exists_nat_gt ((m : ℝ) / ε ^ 2)
  refine ⟨K, fun n hn hn0 => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hSproj : ∀ s : S, IsStarProjection ((s : B) : M) := fun s => (hSmin s s.2).1.map B.subtype
  let r : S → ℕ := fun s => ⌊(n : ℝ) * (tr ((s : B) : M)).re⌋₊
  have hnn : ∀ s : S, 0 ≤ (n : ℝ) * (tr ((s : B) : M)).re := fun s => by
    rw [tr_re_isStarProjection (hSproj s)]; positivity
  choose π hπ hπs hπorth hπt using fun s : S =>
    exists_partition (hSproj s) (inv_nonneg.2 hn'.le) (r s) (by
      rw [← div_eq_mul_inv, div_le_iff₀ hn', mul_comm _ (n : ℝ)]
      exact Nat.floor_le (hnn s))
  obtain ⟨q, hq, -, hqt⟩ := exists_le_of_tr (IsStarProjection.one M)
    (t := (n : ℝ)⁻¹) (inv_nonneg.2 hn'.le) (by
      simpa [tr_one] using inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ n by
        exact_mod_cast Nat.one_le_iff_ne_zero.2 hn0))
  choose W hW hW' hWq hπW using fun (s : S) (c : Fin (r s)) =>
    exists_partialIsometry_of_tr_eq (hπ s c) hq (by rw [hπt s c, hqt])
  let W₀ : S → ℕ → M := fun s c => if h : c < r s then W s ⟨c, h⟩ else 0
  let U : Fin m → M := fun i => ((v i : B) : M)
  let A : Fin m → M := fun i => ((a i : B) : M)
  have hU : ∀ i, star (U i) * U i = A i := fun i => congrArg Subtype.val (hv i)
  have hU' : ∀ i, U i * star (U i) = ((cls i : B) : M) := fun i => congrArg Subtype.val (hv' i)
  have hA : ∀ i, IsStarProjection (A i) := fun i => (hamin i).1.map B.subtype
  have hA1 : ∑ i, A i = 1 := by simpa [A] using congrArg (fun x : B => (x : M)) hasum
  have hUorth : ∀ i j, i ≠ j → U i * star (U j) = 0 := fun i j hij => by
    have h0 : star (U i * star (U j)) * (U i * star (U j)) = 0 := by
      rw [star_mul, star_star,
        show U j * star (U i) * (U i * star (U j)) = U j * (star (U i) * U i) * star (U j) by
          noncomm_ring, hU]
      refine CStarRing.star_mul_self_eq_zero_iff _ |>.1 ?_
      rw [star_mul, star_mul, star_star, (hA i).isSelfAdjoint.star_eq,
        show U j * (A i * star (U j)) * (U j * A i * star (U j)) =
          U j * (A i * (star (U j) * U j) * A i) * star (U j) by noncomm_ring, hU,
        show A i * A j = 0 from congrArg Subtype.val (haorth i j hij), zero_mul, mul_zero,
        zero_mul]
    exact CStarRing.star_mul_self_eq_zero_iff _ |>.1 h0
  have hsW : ∀ (s : S) c, ((s : B) : M) * W₀ s c = W₀ s c := fun s c => by
    simp only [W₀]
    split_ifs with h
    · have hsπ : ((s : B) : M) * π s ⟨c, h⟩ = π s ⟨c, h⟩ :=
        (Subfactor.mul_eq_right_iff_mul_eq_left (hSproj s) (hπ s _)).2 (hπs s _)
      rw [← hπW s ⟨c, h⟩, ← mul_assoc, hsπ]
    · simp
  have hWW : ∀ (s : S) {c d : ℕ}, c < r s → d < r s →
      star (W₀ s c) * W₀ s d = if c = d then q else 0 := fun s c d hc hd => by
    simp only [W₀, dif_pos hc, dif_pos hd]
    split_ifs with h
    · subst h; exact hW s _
    · rw [← hπW s ⟨c, hc⟩, ← hπW s ⟨d, hd⟩, star_mul, (hπ s _).isSelfAdjoint.star_eq, mul_assoc,
        ← mul_assoc (π s _), hπorth s _ _ (fun e => h (congrArg Fin.val e)), zero_mul, mul_zero]
  let I := {p : Fin m × Fin n // (p.2 : ℕ) < r (cls p.1)}
  have hr : ∀ s : S, r s ≤ n := fun s => Nat.floor_le_of_le (by
    have h := (Complex.le_def.1 (show tr ((s : B) : M) ≤ 1 by
      let _ := CStarAlgebra.spectralOrder M
      have := CStarAlgebra.spectralOrderedRing M
      simpa [tr_one] using OrderHomClass.mono (tracePos M) (hSproj s).le_one)).1
    exact mul_le_of_le_one_right hn'.le h)
  let w : I → M := fun p => star (U p.1.1) * W₀ (cls p.1.1) p.1.2
  have hw : ∀ p p' : I, star (w p) * w p' = if p = p' then q else 0 := fun p p' => by
    simp only [w, star_mul, star_star]
    rw [show star (W₀ (cls p.1.1) p.1.2) * U p.1.1 * (star (U p'.1.1) * W₀ (cls p'.1.1) p'.1.2) =
      star (W₀ (cls p.1.1) p.1.2) * (U p.1.1 * star (U p'.1.1)) * W₀ (cls p'.1.1) p'.1.2 by
      noncomm_ring]
    obtain ⟨⟨i, c⟩, hc⟩ := p
    obtain ⟨⟨j, d⟩, hd⟩ := p'
    rcases eq_or_ne i j with rfl | hij
    · rw [hU', mul_assoc, hsW, hWW _ hc hd]
      exact if_congr ⟨fun h => Subtype.ext (Prod.ext rfl (Fin.ext h)),
          fun h => congrArg (fun z : I => (z.1.2 : ℕ)) h⟩ rfl rfl
    · rw [hUorth i j hij, mul_zero, zero_mul, if_neg fun h => hij (by
        simpa using congrArg (fun z : I => z.1.1) h)]
  have hWp : ∀ (s : S) c, W₀ s c * q = W₀ s c := fun s c => by
    simp only [W₀]
    split_ifs with h
    · exact hWq s _
    · simp
  have hwq : ∀ p, w p * q = w p := fun p => by simp only [w, mul_assoc, hWp]
  set P := ∑ p, w p * star (w p) with hP
  have hPproj : IsStarProjection P := isStarProjection_sum_copies hw hwq
  have htrP : (tr P).re = Fintype.card I * (n : ℝ)⁻¹ := by
    simp [hP, map_sum, tr_mul_comm (w _) (star (w _)), hw, hqt]
  have hRtr : (tr (1 - P)).re = 1 - Fintype.card I * (n : ℝ)⁻¹ := by
    rw [map_sub, Complex.sub_re, tr_one, htrP, Complex.one_re]
  have hcard : Fintype.card I = ∑ i, r (cls i) := by
    let e : I ≃ Σ i, Fin (r (cls i)) :=
      { toFun := fun p => ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
        invFun := fun p => ⟨(p.1, ⟨p.2, p.2.2.trans_le (hr _)⟩), p.2.2⟩
        left_inv := fun p => rfl
        right_inv := fun p => rfl }
    rw [Fintype.card_congr e]
    simp
  have hIn : Fintype.card I ≤ n := by
    have h := tr_re_isStarProjection hPproj.one_sub
    rw [hRtr] at h
    have h2 : (Fintype.card I : ℝ) * (n : ℝ)⁻¹ ≤ 1 := by nlinarith [sq_nonneg ‖toL2 (1 - P)‖]
    rw [← div_eq_mul_inv, div_le_one hn'] at h2
    exact_mod_cast h2
  have hfree : ((n - Fintype.card I : ℕ) : ℝ) ≤ m := by
    have hsum : ∑ i, (n : ℝ) * (tr ((cls i : B) : M)).re = n := by
      rw [← Finset.mul_sum]
      conv_rhs => rw [← mul_one (n : ℝ)]
      congr 1
      simp only [← hU', tr_mul_comm (U _), hU, ← Complex.re_sum, ← map_sum, hA1, tr_one,
        Complex.one_re]
    rw [Nat.cast_sub hIn, hcard, Nat.cast_sum]
    have h2 : ∑ i, ((n : ℝ) * (tr ((cls i : B) : M)).re - (r (cls i) : ℝ)) ≤ ∑ _i : Fin m, 1 :=
      Finset.sum_le_sum fun i _ => (by
        have := Nat.lt_floor_add_one ((n : ℝ) * (tr ((cls i : B) : M)).re)
        show (n : ℝ) * _ - (⌊(n : ℝ) * (tr ((cls i : B) : M)).re⌋₊ : ℝ) ≤ 1
        linarith)
    rw [Finset.sum_sub_distrib, hsum] at h2
    simpa using h2
  obtain ⟨π', hπ', hπ'R, hπ'orth, hπ't⟩ := exists_partition hPproj.one_sub (inv_nonneg.2 hn'.le)
    (n - Fintype.card I) (by
      rw [hRtr, Nat.cast_sub hIn, sub_mul, mul_inv_cancel₀ hn'.ne'])
  choose V hV hV' hVq hπV using fun c => exists_partialIsometry_of_tr_eq (hπ' c) hq
    (by rw [hπ't c, hqt])
  have hPV : ∀ c, P * V c = 0 := fun c => by
    have h := (Subfactor.mul_eq_right_iff_mul_eq_left hPproj.one_sub (hπ' c)).2 (hπ'R c)
    rw [← hπV c, ← h, ← mul_assoc, ← mul_assoc, mul_sub, mul_one, hPproj.isIdempotentElem.eq,
      sub_self, zero_mul, zero_mul]
  have hwV : ∀ p c, star (w p) * V c = 0 := fun p c => by
    have hPw : P * w p = w p := by
      rw [hP, Finset.sum_mul, Finset.sum_eq_single p (fun k _ hk => by
        rw [mul_assoc, hw, if_neg hk, mul_zero]) (by simp), mul_assoc, hw, if_pos rfl, hwq]
    rw [← hPw, star_mul, hPproj.isSelfAdjoint.star_eq, mul_assoc, hPV, mul_zero]
  have hsum' : ∑ c, V c * star (V c) = 1 - P := by
    have hVV : ∀ c d, star (V c) * V d = if c = d then q else 0 := fun c d => by
      split_ifs with h
      · subst h; exact hV c
      · rw [← hπV c, ← hπV d, star_mul, (hπ' c).isSelfAdjoint.star_eq, mul_assoc,
          ← mul_assoc (π' c), hπ'orth c d h, zero_mul, mul_zero]
    refine eq_of_mul_eq_of_tr_eq hPproj.one_sub (isStarProjection_sum_copies hVV hVq) ?_ ?_
    · rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ => by rw [hV', hπ'R]
    · rw [hRtr]
      simp [map_sum, hV', hπ't, Nat.cast_sub hIn, sub_mul, hn'.ne']
  let e : Fin n ≃ I ⊕ Fin (n - Fintype.card I) := Fintype.equivOfCardEq (by simp; omega)
  let wf : I ⊕ Fin (n - Fintype.card I) → M := Sum.elim w V
  have hwf : ∀ i j, star (wf i) * wf j = if i = j then q else 0 := by
    rintro (p | c) (p' | d)
    · simpa [wf] using hw p p'
    · simpa [wf] using hwV p d
    · simpa [wf] using congrArg star (hwV p' c)
    · rcases eq_or_ne c d with rfl | h
      · simpa [wf] using hV c
      · simp only [wf, Sum.elim_inr]
        rw [if_neg fun e => h (Sum.inr.inj e), ← hπV c, ← hπV d, star_mul,
          (hπ' c).isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc (π' c), hπ'orth c d h, zero_mul,
          mul_zero]
  have hwfq : ∀ i, wf i * q = wf i := by rintro (p | c) <;> simp [wf, hwq, hVq]
  let φ := matrixHom (fun i => wf (e i)) q
    (fun i j => by rw [hwf]; exact if_congr (by simp) rfl rfl) (fun i => hwfq _)
    (by
      rw [e.sum_comp (fun i => wf i * star (wf i)), Fintype.sum_sum_type]
      simp only [wf, Sum.elim_inl, Sum.elim_inr]
      rw [hsum', ← hP, add_sub_cancel])
  refine ⟨φ, fun x hx => ?_⟩
  obtain ⟨X, hX⟩ : x * P ∈ (φ.toAlgHom.toLinearMap).range := by
    rw [show x * P = ∑ i, ∑ p, A i * x * (w p * star (w p)) by
      rw [hP]
      simp only [← Finset.sum_mul, ← Finset.mul_sum, hA1, one_mul]]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ ?_
    rintro ⟨⟨j, c⟩, hc⟩ -
    let xB : B := ⟨x, hx⟩
    have hsUs : ∀ k, ((cls k : B) : M) * U k * A k = U k := fun k => by
      rw [← hU k, mul_assoc, ← mul_assoc (U k) (star (U k)), hU', ← mul_assoc,
        (hSproj _).isIdempotentElem.eq, ← hU']
      refine sub_eq_zero.1 (CStarRing.star_mul_self_eq_zero_iff _ |>.1 ?_)
      rw [star_sub, sub_mul, mul_sub, mul_sub]
      simp only [star_mul, star_star]
      have h4 : star (U k) * U k * (star (U k) * U k) = star (U k) * U k := by
        rw [hU]; exact (hA k).isIdempotentElem.eq
      simp only [← mul_assoc] at h4 ⊢
      simp only [h4, sub_self]
    have key : ∀ y : B, (cls i : B) * y * (cls j : B) = 0 ∨ cls i = cls j := fun y => by
      by_contra! h
      obtain ⟨u, hu, hu'⟩ := (hSmin _ (cls j).2).exists_partialIsometry_of_ne_zero hτ
        (hSmin _ (cls i).2) h.1
      exact h.2 (Subtype.ext ((hS _ (hSmin _ (cls j).2)).unique
        ⟨(cls i).2, u, hu, hu'⟩
        ⟨(cls j).2, (cls j : B), by simp [(hSmin _ (cls j).2).1.isSelfAdjoint.star_eq,
          (hSmin _ (cls j).2).1.isIdempotentElem.eq]⟩))
    have hexp : A i * x * (w ⟨(j, c), hc⟩ * star (w ⟨(j, c), hc⟩)) = star (U i) *
        ((cls i : B) * (v i * xB * star (v j)) * (cls j : B) : B) *
        (W₀ (cls j) c * star (W₀ (cls j) c)) * U j := by
      have hw1 : w ⟨(j, c), hc⟩ = star (U j) * ((cls j : B) : M) * W₀ (cls j) c := by
        simp only [w, mul_assoc, hsW]
      nth_rw 1 [hw1]
      simp only [w, star_mul, star_star, MulMemClass.coe_mul]
      have hAi : A i = star (U i) * ((cls i : B) : M) * U i := by
        rw [← hU i, ← hU' i]
        have h4 : star (U i) * U i * (star (U i) * U i) = star (U i) * U i := by
          rw [hU]; exact (hA i).isIdempotentElem.eq
        simp only [← mul_assoc] at h4 ⊢
        exact h4.symm
      rw [hAi]
      simp only [mul_assoc]
      rfl
    rw [hexp]
    rcases key (v i * xB * star (v j)) with h | h
    · rw [h]; simp
    · obtain ⟨z, hz⟩ := (hSmin _ (cls j).2).exists_mul_mul_eq_smul hτ (v i * xB * star (v j))
      rw [h, hz]
      have hci : (c : ℕ) < r (cls i) := by rw [h]; exact hc
      refine ⟨z • single (e.symm (Sum.inl ⟨(i, c), hci⟩)) (e.symm (Sum.inl ⟨(j, c), hc⟩)) 1, ?_⟩
      rw [AlgHom.toLinearMap_apply, map_smul, StarAlgHom.coe_toAlgHom]
      simp only [φ, matrixHom_single, Equiv.apply_symm_apply, wf, Sum.elim_inl, w, star_mul,
        star_star, h, SetLike.val_smul, mul_smul_comm, smul_mul_assoc]
      congr 1
      rw [mul_assoc (star (U i)) ((cls j : B) : M), ← mul_assoc ((cls j : B) : M) (W₀ _ _), hsW]
      simp only [mul_assoc]
  refine ⟨X, ?_⟩
  rw [show φ X = x * P from hX, show x - x * P = x * (1 - P) by rw [mul_sub, mul_one]]
  refine (norm_toL2_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine le_of_pow_le_pow_left₀ two_ne_zero hε.le ?_
  have hbound : 1 - Fintype.card I * (n : ℝ)⁻¹ ≤ m / n := by
    rw [Nat.cast_sub hIn] at hfree
    rw [← div_eq_mul_inv, one_sub_div hn'.ne']
    gcongr
  rw [← tr_re_isStarProjection hPproj.one_sub, hRtr]
  refine hbound.trans ?_
  rw [div_le_iff₀ hn']
  rw [div_lt_iff₀ (by positivity)] at hK
  have : (K : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [sq_nonneg ε]

/-- If finitely many elements are always near a finite dimensional algebra, then they are near
every large enough matrix algebra, suitably placed. -/
theorem exists_matrix_approx_of_forall_approx
    (happ : ∀ (F : Finset M), ∀ ε > (0 : ℝ), ∃ B : StarSubalgebra ℂ M, FiniteDimensional ℂ B ∧
      ∀ x ∈ F, ∃ y ∈ B, ‖toL2 (x - y)‖ < ε) (F : Finset M) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ n ≥ K, n ≠ 0 → ∃ φ : Matrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] M,
      ∀ x ∈ F, ∃ X, ‖toL2 (x - φ X)‖ < ε := by
  classical
  obtain ⟨B, hfd, hB⟩ := happ F (ε / 2) (half_pos hε)
  choose! y hy hlt using hB
  set C := ∑ x ∈ F, ‖y x‖ + 1
  have hC : 0 < C := by positivity
  obtain ⟨K, hK⟩ := exists_matrix_approx_of_finiteDimensional B (ε := ε / (2 * C)) (by positivity)
  refine ⟨K, fun n hn hn0 => ?_⟩
  obtain ⟨φ, hφ⟩ := hK n hn hn0
  refine ⟨φ, fun x hx => ?_⟩
  obtain ⟨X, hX⟩ := hφ _ (hy x hx)
  refine ⟨X, ?_⟩
  rw [← sub_add_sub_cancel x (y x) (φ X), map_add]
  refine (norm_add_le _ _).trans_lt ((add_lt_add_of_lt_of_le (hlt x hx) hX).trans_le ?_)
  have h1 : ‖y x‖ ≤ C := (Finset.single_le_sum (fun z _ => norm_nonneg (y z)) hx).trans
    (le_add_of_nonneg_right zero_le_one)
  have h2 : ‖y x‖ * (ε / (2 * C)) ≤ C * (ε / (2 * C)) :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  have h3 : C * (ε / (2 * C)) = ε / 2 := by field_simp
  linarith

/-- Finitely many elements of a hyperfinite II₁ factor are near every large enough matrix
algebra, suitably placed. -/
theorem exists_matrix_approx (hM : IsHyperfinite M) (F : Finset M) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ n ≥ K, n ≠ 0 → ∃ φ : Matrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] M,
      ∀ x ∈ F, ∃ X, ‖toL2 (x - φ X)‖ < ε :=
  exists_matrix_approx_of_forall_approx
    (fun F _ hε => exists_finiteDimensional_approx hM F hε) F hε

omit [IIOneFactor M] in
/-- A matrix algebra that is near a projection of trace `m / n` has a projection of that trace in
new matrix units near it. -/
theorem exists_diagonal_near {n m : ℕ} (hn : n ≠ 0) (hm : m ≤ n)
    (G : Matrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] M) {e : M} (he : IsStarProjection e)
    (htr : (tr e).re = m / n) {Y : Matrix (Fin n) (Fin n) ℂ} {δ : ℝ}
    (hY : ‖toL2 (e - G Y)‖ ≤ δ) :
    ∃ (G' : Matrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] M) (T : Finset (Fin n)),
      Set.range G' = Set.range G ∧ T.card = m ∧
        ‖toL2 (e - ∑ i ∈ T, G' (single i i 1))‖ ≤ 2 * δ + Real.sqrt (2 * δ) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hY
  set H := (2⁻¹ : ℂ) • (Y + star Y) with hHdef
  have hH : H.IsHermitian := by
    show star H = H
    rw [hHdef, star_smul, star_add, star_star, add_comm (star Y)]
    norm_num
  have hHd : ‖toL2 (e - G H)‖ ≤ δ := by
    have h1 : e - G H = (2⁻¹ : ℂ) • ((e - G Y) + star (e - G Y)) := by
      rw [hHdef, map_smul, map_add, map_star, star_sub, he.isSelfAdjoint.star_eq]
      module
    rw [h1, map_smul, norm_smul, map_add]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans ?_
    rw [norm_toL2_star, norm_inv, Complex.norm_two]
    linarith
  set G' := G.comp (Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary).toStarAlgHom with hG'
  set lam := hH.eigenvalues
  have hrange : Set.range G' = Set.range G := Set.ext fun z => ⟨fun ⟨X, hX⟩ => ⟨_, hX⟩,
    fun ⟨X, hX⟩ => ⟨(Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary).symm X, by
      rw [← hX]
      show G (Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary _) = G X
      rw [StarAlgEquiv.apply_symm_apply]⟩⟩
  let g : Fin n → M := fun i => G' (single i i 1)
  have hg : ∀ i, IsStarProjection (g i) := fun i => isStarProjection_map_single G' i
  have hgt : ∀ i, (tr (g i)).re = (n : ℝ)⁻¹ := fun i => by
    rw [tr_map_single, Fintype.card_fin]
  have hg1 : ∑ i, g i = 1 := by
    simp only [g, ← map_sum, Matrix.sum_single_eq_diagonal]
    simp
  have hgg : ∀ i j, i ≠ j → g i * g j = 0 := fun i j h => by
    show G' (single i i 1) * G' (single j j 1) = 0
    rw [← map_mul, single_mul_single_of_ne (h := h), map_zero]
  have hGH : G H = ∑ i, (lam i : ℂ) • g i := by
    conv_lhs => rw [hH.spectral_theorem]
    show G' (diagonal (RCLike.ofReal ∘ lam)) = _
    rw [← Matrix.sum_single_eq_diagonal, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [g, ← map_smul, smul_single, smul_eq_mul, mul_one]
    rfl
  let c : Fin n → ℝ := fun i => (tr (g i * e)).re
  have hcsum : ∑ i, c i = (tr e).re := by
    simp only [c, ← Complex.re_sum, ← map_sum, ← Finset.sum_mul, hg1, one_mul]
  have hc : ∀ i, 0 ≤ c i ∧ c i ≤ (n : ℝ)⁻¹ := fun i => by
    have h : c i = ‖toL2 (e * g i)‖ ^ 2 := by
      rw [norm_toL2_sq, star_mul, he.isSelfAdjoint.star_eq, (hg i).isSelfAdjoint.star_eq,
        show g i * e * (e * g i) = g i * (e * e) * g i by noncomm_ring,
        he.isIdempotentElem.eq, tr_mul_comm, ← mul_assoc, (hg i).isIdempotentElem.eq]
    rw [h]
    refine ⟨by positivity, ?_⟩
    rw [← hgt i, tr_re_isStarProjection (hg i)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_toL2_mul_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) he.norm_le)) 2
  have hsq : ∀ l : Fin n → ℝ, ‖toL2 (∑ i, (l i : ℂ) • g i - e)‖ ^ 2 =
      ∑ i, (l i ^ 2 * (n : ℝ)⁻¹ - 2 * (l i * c i) + c i) := fun l => by
    set L := ∑ i, (l i : ℂ) • g i with hL
    have hLs : star L = L := by simp [hL, (hg _).isSelfAdjoint.star_eq]
    have hLL : L * L = ∑ i, (l i : ℂ) ^ 2 • g i := by
      simp only [hL, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ hj => by
        rw [smul_mul_smul_comm, hgg i j (Ne.symm hj), smul_zero]) (by simp),
        smul_mul_smul_comm, (hg i).isIdempotentElem.eq, sq]
    rw [norm_toL2_sq, star_sub, hLs, he.isSelfAdjoint.star_eq, sub_mul, mul_sub, mul_sub, hLL,
      he.isIdempotentElem.eq, map_sub, map_sub, map_sub, tr_mul_comm e L, Finset.sum_add_distrib,
      hcsum, Finset.sum_sub_distrib]
    simp only [hL, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul,
      Complex.sub_re, Complex.re_sum, ← Complex.ofReal_pow, Complex.re_ofReal_mul, hgt]
    rw [← Finset.mul_sum]
    ring
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hkey : ∑ i, (c i - n * c i ^ 2) ≤ δ ^ 2 := by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_)
      ((hsq lam).symm.trans_le (pow_le_pow_left₀ (norm_nonneg _) ?_ 2))
    · have : 0 ≤ (n : ℝ)⁻¹ * (lam i - n * c i) ^ 2 := by positivity
      have h2 : (n : ℝ)⁻¹ * (lam i - n * c i) ^ 2 =
          lam i ^ 2 * (n : ℝ)⁻¹ - 2 * (lam i * c i) + n * c i ^ 2 := by field_simp; ring
      linarith
    · rw [← hGH, map_sub, norm_sub_rev, ← map_sub]; exact hHd
  let T₀ := Finset.univ.filter fun i => (1 / 2 : ℝ) ≤ n * c i
  let f : Finset (Fin n) → M := fun T => ∑ i ∈ T, g i
  have hsum : ∀ T, f T = ∑ i, ((if i ∈ T then 1 else 0 : ℝ) : ℂ) • g i := fun T => by
    simp [f, apply_ite (Complex.ofReal), ite_smul, Finset.sum_ite_mem]
  have hT₀ : ‖toL2 (e - f T₀)‖ ≤ 2 * δ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [map_sub, norm_sub_rev, ← map_sub, hsum, hsq]
    refine le_trans (Finset.sum_le_sum (g := fun i => 4 * (c i - n * c i ^ 2)) fun i _ => ?_) ?_
    · obtain ⟨h0, h1⟩ := hc i
      have h1' : n * c i ≤ 1 := by
        calc (n : ℝ) * c i ≤ n * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_left h1 hn'.le
          _ = 1 := mul_inv_cancel₀ hn'.ne'
      by_cases hi : i ∈ T₀
      · rw [if_pos hi]
        have hi' : (1 / 2 : ℝ) ≤ n * c i := (Finset.mem_filter.1 hi).2
        have h3 : 0 ≤ (n : ℝ)⁻¹ * ((1 - n * c i) * (4 * (n * c i) - 1)) :=
          mul_nonneg (inv_nonneg.2 hn'.le) (mul_nonneg (by linarith) (by linarith))
        have h4 : (n : ℝ)⁻¹ * ((1 - n * c i) * (4 * (n * c i) - 1)) =
            4 * (c i - n * c i ^ 2) - ((n : ℝ)⁻¹ - c i) := by field_simp
        linarith
      · rw [if_neg hi]
        have hi' : n * c i < 1 / 2 := not_le.1 fun h =>
          hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
        nlinarith [mul_nonneg h0 (show (0 : ℝ) ≤ 3 - 4 * (n * c i) by linarith)]
    · rw [← Finset.mul_sum]
      nlinarith [hkey]
  have hfproj : ∀ {S T : Finset (Fin n)}, S ⊆ T →
      ‖toL2 (f T - f S)‖ ^ 2 = ((T.card : ℝ) - S.card) / n := fun {S T} hST => by
    have hd : f T - f S = f (T \ S) := by
      simp only [f]; rw [← Finset.sum_sdiff hST, add_sub_cancel_right]
    have hp : IsStarProjection (f (T \ S)) := by
      refine ⟨?_, isSelfAdjoint_sum _ fun i _ => (hg i).isSelfAdjoint⟩
      show f (T \ S) * f (T \ S) = f (T \ S)
      simp only [f, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ hj => hgg i j (Ne.symm hj))
        (fun h => absurd hi h), (hg i).isIdempotentElem.eq]
    rw [hd, ← tr_re_isStarProjection hp]
    simp only [f, map_sum, Complex.re_sum, hgt, Finset.sum_const, nsmul_eq_mul,
      Finset.card_sdiff_of_subset hST, Nat.cast_sub (Finset.card_le_card hST), div_eq_mul_inv]
  have hdiff : |((T₀.card : ℝ) - m) / n| ≤ 2 * δ := by
    have h1 : (tr (f T₀ - e)).re = ((T₀.card : ℝ) - m) / n := by
      simp only [f, map_sub, map_sum, Complex.sub_re, Complex.re_sum, hgt, htr,
        Finset.sum_const, nsmul_eq_mul]
      ring
    rw [← h1]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [show tr (f T₀ - e) = ⟪toL2 (1 : M), toL2 (f T₀ - e)⟫_ℂ by rw [inner_toL2]; simp]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_toL2, twoNorm, star_one, one_mul, tr_one, Complex.one_re, Real.sqrt_one, one_mul,
      map_sub, norm_sub_rev, ← map_sub]
    exact hT₀
  obtain ⟨T, hTm, hT⟩ : ∃ T : Finset (Fin n), T.card = m ∧
      ‖toL2 (f T₀ - f T)‖ ^ 2 ≤ 2 * δ := by
    rcases le_total m T₀.card with h | h
    · obtain ⟨T, hTsub, hTm⟩ := Finset.exists_subset_card_eq h
      refine ⟨T, hTm, ?_⟩
      rw [hfproj hTsub, hTm]
      exact (le_abs_self _).trans hdiff
    · obtain ⟨T, hTsub, -, hTm⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ T₀) h
        (by simpa using hm)
      refine ⟨T, hTm, ?_⟩
      rw [map_sub, norm_sub_rev, ← map_sub, hfproj hTsub, hTm, ← neg_sub (T₀.card : ℝ), neg_div]
      exact (neg_le_abs _).trans hdiff
  refine ⟨G', T, hrange, hTm, ?_⟩
  calc ‖toL2 (e - f T)‖ ≤ ‖toL2 (e - f T₀)‖ + ‖toL2 (f T₀ - f T)‖ := by
        rw [← sub_add_sub_cancel e (f T₀) (f T), map_add]; exact norm_add_le _ _
    _ ≤ 2 * δ + Real.sqrt (2 * δ) := add_le_add hT₀ (Real.le_sqrt_of_sq_le hT)

/-- A unital matrix subalgebra of a hyperfinite II₁ factor extends to a larger one that is near
prescribed elements, of every large enough relative size. -/
theorem exists_matrix_refinement (hM : IsHyperfinite M) {N : ℕ} (hN : N ≠ 0)
    (φ : Matrix (Fin N) (Fin N) ℂ →⋆ₐ[ℂ] M) (F : Finset M) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ m ≥ K, m ≠ 0 → ∃ ψ : Matrix (Fin N × Fin m) (Fin N × Fin m) ℂ →⋆ₐ[ℂ] M,
      (∀ X, ψ (X ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) = φ X) ∧
        ∀ x ∈ F, ∃ X, ‖toL2 (x - ψ X)‖ < ε := by
  classical
  let o : Fin N := ⟨0, Nat.pos_of_ne_zero hN⟩
  have : Nonempty (Fin N) := ⟨o⟩
  set e := φ (single o o 1) with he'
  have he : IsStarProjection e := isStarProjection_map_single φ o
  let u : Fin N → M := fun i => φ (single i o 1)
  have hu : ∀ i j, star (u i) * u j = if i = j then e else 0 := fun i j => by
    simp only [u, he', ← map_star, Matrix.star_eq_conjTranspose, conjTranspose_single, star_one,
      ← map_mul]
    rcases eq_or_ne i j with rfl | h
    · simp
    · rw [single_mul_single_of_ne (h := h), map_zero, if_neg h]
  have hu' : ∀ i j, u i * star (u j) = φ (single i j 1) := fun i j => by
    simp only [u, ← map_star, Matrix.star_eq_conjTranspose, conjTranspose_single, star_one,
      ← map_mul, single_mul_single_same, mul_one]
  have hue : ∀ i, u i * e = u i := fun i => by
    simp only [u, he', ← map_mul, single_mul_single_same, mul_one]
  have hunorm : ∀ i, ‖u i‖ ≤ 1 := fun i => by
    have h := congrArg (‖·‖) (hu i i)
    simp only [if_pos] at h
    rw [CStarRing.norm_star_mul_self] at h
    nlinarith [norm_nonneg (u i), he.norm_le, norm_nonneg e]
  set B := ∑ x ∈ F, ‖x‖ + 1
  have hB : 0 < B := by positivity
  set η := min 1 (ε / (2 * ((N : ℝ) ^ 2 + 1) * (72 * B + 1)))
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  obtain ⟨K, hK⟩ := exists_matrix_approx hM
    (insert e (((F ×ˢ (Finset.univ : Finset (Fin N × Fin N)))).image fun p =>
      star (u p.2.1) * p.1 * u p.2.2)) (ε := η ^ 2) (by positivity)
  refine ⟨K, fun m hm hm0 => ?_⟩
  have hNm : N * m ≠ 0 := mul_ne_zero hN hm0
  obtain ⟨G, hG⟩ := hK (N * m) (hm.trans (Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero hN))) hNm
  obtain ⟨Y, hY⟩ := hG e (Finset.mem_insert_self _ _)
  obtain ⟨G', T, hrange, hTm, hTd⟩ := exists_diagonal_near hNm
    (Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero hN)) G he
    (by
      rw [he', tr_map_single, Fintype.card_fin]
      push_cast
      field_simp) hY.le
  set f := ∑ i ∈ T, G' (single i i 1) with hf'
  have hTd' : ‖toL2 (e - f)‖ ≤ 4 * η := by
    refine hTd.trans ?_
    have h2 : Real.sqrt (2 * η ^ 2) ≤ 2 * η := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      nlinarith [sq_nonneg η]
    nlinarith
  have hf : IsStarProjection f := by
    refine ⟨?_, isSelfAdjoint_sum _ fun i _ => (isStarProjection_map_single G' i).isSelfAdjoint⟩
    show f * f = f
    simp only [hf', Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ hj => by
        rw [← map_mul, single_mul_single_of_ne (h := Ne.symm hj), map_zero])
      (fun h => absurd hi h), ← map_mul, single_mul_single_same, mul_one]
  have hftr : (tr e).re = (tr f).re := by
    rw [he', hf', map_sum, Complex.re_sum, tr_map_single, Fintype.card_fin,
      Finset.sum_congr rfl fun i _ => tr_map_single G' i, Finset.sum_const, nsmul_eq_mul, hTm,
      Fintype.card_fin]
    push_cast
    field_simp
  obtain ⟨v, hv, hv', hvf, hev, hvd⟩ := exists_partialIsometry_near he hf hftr
  have hσ : Fintype.card (Fin m) = Fintype.card T := by simp [hTm]
  let σ : Fin m ≃ T := Fintype.equivOfCardEq hσ
  let t : Fin m → Fin (N * m) := fun a => (σ a : Fin (N * m))
  have ht : Function.Injective t := Subtype.val_injective.comp σ.injective
  let t₀ := t ⟨0, Nat.pos_of_ne_zero hm0⟩
  let w : Fin N × Fin m → M := fun p => u p.1 * v * G' (single (t p.2) t₀ 1)
  have hfG : ∀ (a : Fin m) b, f * G' (single (t a) b 1) = G' (single (t a) b 1) := fun a b => by
    rw [hf', Finset.sum_mul, Finset.sum_eq_single (t a) (fun j _ hj => by
        rw [← map_mul, single_mul_single_of_ne (h := hj), map_zero])
      (fun h => absurd (σ a).2 h), ← map_mul, single_mul_single_same, mul_one]
  have hw : ∀ p p', star (w p) * w p' = if p = p' then G' (single t₀ t₀ 1) else 0 := by
    rintro ⟨i, a⟩ ⟨j, b⟩
    simp only [w, star_mul, ← map_star, Matrix.star_eq_conjTranspose, conjTranspose_single,
      star_one]
    rw [show G' (single t₀ (t a) 1) * (star v * star (u i)) * (u j * v * G' (single (t b) t₀ 1)) =
        G' (single t₀ (t a) 1) * star v * (star (u i) * u j) * (v * G' (single (t b) t₀ 1)) by
      noncomm_ring, hu]
    rcases eq_or_ne i j with rfl | hij
    · rw [if_pos rfl, show G' (single t₀ (t a) 1) * star v * e * (v * G' (single (t b) t₀ 1)) =
          G' (single t₀ (t a) 1) * ((star v * (e * v)) * G' (single (t b) t₀ 1)) by noncomm_ring,
        hev, hv, hfG, ← map_mul]
      rcases eq_or_ne a b with rfl | hab
      · simp
      · rw [single_mul_single_of_ne (h := fun h => hab (ht h)), map_zero, if_neg (by simp [hab])]
    · rw [if_neg hij, mul_zero, zero_mul, if_neg (by simp [hij])]
  have hwq : ∀ p, w p * G' (single t₀ t₀ 1) = w p := fun p => by
    simp only [w, mul_assoc, ← map_mul, single_mul_single_same, mul_one]
  have hww : ∀ i j a b, w (i, a) * star (w (j, b)) =
      u i * (v * G' (single (t a) (t b) 1) * star v) * star (u j) := fun i j a b => by
    simp only [w, star_mul, ← map_star, Matrix.star_eq_conjTranspose, conjTranspose_single,
      star_one]
    rw [show u i * v * G' (single (t a) t₀ 1) * (G' (single t₀ (t b) 1) * (star v * star (u j))) =
        u i * (v * (G' (single (t a) t₀ 1) * G' (single t₀ (t b) 1)) * star v) * star (u j) by
      noncomm_ring, ← map_mul, single_mul_single_same, mul_one]
  have hdiag : ∀ i j, ∑ a, w (i, a) * star (w (j, a)) = φ (single i j 1) := fun i j => by
    simp only [hww, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [show ∑ a, G' (single (t a) (t a) 1) = f by
        rw [hf', ← Finset.sum_coe_sort T]
        exact σ.sum_comp fun k : T => G' (single (k : Fin (N * m)) k 1),
      hvf, hv', hue, hu']
  let ψ := matrixHom w (G' (single t₀ t₀ 1)) hw hwq (by
    rw [Fintype.sum_prod_type]
    simp only [hdiag, ← map_sum]
    rw [Matrix.sum_single_eq_diagonal]
    simp)
  have hψsingle : ∀ i j (X : ℂ), ψ (single i j X ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) =
      φ (single i j X) := fun i j X => by
    have h1 : single i j X ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) =
        X • ∑ a, single (i, a) (j, a) (1 : ℂ) := by
      ext ⟨a, b⟩ ⟨c, d⟩
      rw [Matrix.smul_apply, Matrix.sum_apply]
      by_cases h : i = a ∧ j = c
      · obtain ⟨rfl, rfl⟩ := h
        by_cases hbd : b = d
        · subst hbd
          simp [single]
        · rw [Finset.sum_eq_zero fun k _ => ?_]
          · simp [hbd]
          · simp only [single, of_apply, Prod.mk.injEq, true_and]
            exact if_neg fun e => hbd (e.1.symm.trans e.2)
      · rw [Finset.sum_eq_zero fun k _ => ?_]
        · simp [single, h]
        · simp only [single, of_apply, Prod.mk.injEq]
          exact if_neg fun e => h ⟨e.1.1, e.2.1⟩
    rw [h1, map_smul, map_sum]
    simp only [ψ, matrixHom_single, hdiag, ← map_smul, smul_single, smul_eq_mul, mul_one]
  refine ⟨ψ, fun X => ?_, fun x hx => ?_⟩
  · induction X using Matrix.induction_on' with
    | h_zero => simp
    | h_add A B hA hB => rw [Matrix.add_kronecker, map_add, map_add, hA, hB]
    | h_std_basis i j c => exact hψsingle i j c
  have hxB : ‖x‖ ≤ B := (Finset.single_le_sum (fun z _ => norm_nonneg z) hx).trans
    (le_add_of_nonneg_right zero_le_one)
  have hblock : ∀ i j, ∃ Z, ‖toL2 (u i * (star (u i) * x * u j) * star (u j) - ψ Z)‖ ≤
      (72 * B + 1) * η := fun i j => by
    set y := star (u i) * x * u j with hy'
    have hyn : ‖y‖ ≤ B := by
      refine norm_mul₃_le.trans ?_
      rw [norm_star]
      calc ‖u i‖ * ‖x‖ * ‖u j‖ ≤ 1 * B * 1 := by gcongr <;> exact hunorm _
        _ = B := by ring
    have heye : e * y * e = y := by
      simp only [hy', ← mul_assoc]
      rw [show e * star (u i) = star (u i) by
        simpa [he.isSelfAdjoint.star_eq] using congrArg star (hue i)]
      simp only [mul_assoc, hue]
    obtain ⟨Z₀, hZ₀⟩ := hG y (Finset.mem_insert_of_mem (Finset.mem_image.2
      ⟨(x, i, j), Finset.mem_product.2 ⟨hx, Finset.mem_univ _⟩, rfl⟩))
    obtain ⟨Z, hZ⟩ : ∃ Z, G' Z = G Z₀ :=
      Set.mem_range.1 (hrange.ge ⟨Z₀, rfl⟩)
    refine ⟨∑ a, ∑ b, Z (t a) (t b) • single (i, a) (j, b) 1, ?_⟩
    have hψZ : ψ (∑ a, ∑ b, Z (t a) (t b) • single (i, a) (j, b) 1) =
        u i * (v * G Z₀ * star v) * star (u j) := by
      have hfZf : f * G' Z * f = ∑ a, ∑ b, Z (t a) (t b) • G' (single (t a) (t b) 1) := by
        have h1 : ∀ k l, G' (single k k 1) * G' Z * G' (single l l 1) =
            Z k l • G' (single k l 1) := fun k l => by
          rw [← map_mul, ← map_mul, ← map_smul, single_mul_mul_single, smul_single]
          simp
        rw [hf', Finset.sum_mul, Finset.sum_mul, ← Finset.sum_coe_sort T]
        refine (σ.sum_comp fun k : T => G' (single (k : Fin (N * m)) k 1) * G' Z *
          ∑ l ∈ T, G' (single l l 1)).symm.trans (Finset.sum_congr rfl fun a _ => ?_)
        rw [Finset.mul_sum, ← Finset.sum_coe_sort T]
        refine (σ.sum_comp fun l : T => G' (single (σ a : Fin (N * m)) (σ a) 1) * G' Z *
          G' (single (l : Fin (N * m)) l 1)).symm.trans (Finset.sum_congr rfl fun b _ => ?_)
        exact h1 _ _
      have hfv : f * star v = star v := by
        simpa [hf.isSelfAdjoint.star_eq] using congrArg star hvf
      rw [show v * G Z₀ * star v = v * (f * G' Z * f) * star v by
        rw [hZ, show v * (f * G Z₀ * f) * star v = v * f * G Z₀ * (f * star v) by noncomm_ring,
          hvf, hfv], hfZf]
      simp only [map_sum, map_smul, ψ, matrixHom_single, hww, Finset.mul_sum, Finset.sum_mul,
        mul_smul_comm, smul_mul_assoc]
    rw [hψZ, ← sub_mul, ← mul_sub]
    refine (norm_toL2_mul_le' _ _).trans ?_
    rw [norm_star]
    refine (mul_le_mul ((norm_toL2_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
      (hunorm i))) (hunorm j) (norm_nonneg _) (norm_nonneg _)).trans ?_
    rw [mul_one]
    have hvn : ‖v‖ ≤ 1 := by
      have h := congrArg (‖·‖) hv
      simp only [CStarRing.norm_star_mul_self] at h
      nlinarith [norm_nonneg v, hf.norm_le, norm_nonneg f]
    have h1 : ‖toL2 (v - e)‖ ≤ 36 * η := hvd.trans (by linarith)
    have hs : y - v * G Z₀ * star v =
        (e - v) * y * e + v * y * star (e - v) + v * (y - G Z₀) * star v := by
      conv_lhs => rw [← heye]
      rw [star_sub, he.isSelfAdjoint.star_eq]
      noncomm_ring
    have hev' : ‖toL2 (e - v)‖ ≤ 36 * η := by rwa [map_sub, norm_sub_rev, ← map_sub]
    have t1 : ‖toL2 ((e - v) * y * e)‖ ≤ 36 * η * B := by
      refine (norm_toL2_mul_le' _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
        he.norm_le).trans ((norm_toL2_mul_le' _ _).trans ?_))
      exact mul_le_mul hev' hyn (norm_nonneg _) (by positivity)
    have t2 : ‖toL2 (v * y * star (e - v))‖ ≤ B * (36 * η) := by
      refine (norm_toL2_mul_le _ _).trans ?_
      rw [norm_toL2_star]
      exact mul_le_mul ((norm_mul_le _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hvn).trans hyn)) hev' (norm_nonneg _) hB.le
    have t3 : ‖toL2 (v * (y - G Z₀) * star v)‖ ≤ η := by
      refine (norm_toL2_mul_le' _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
        (by rwa [norm_star])).trans ((norm_toL2_mul_le _ _).trans
          ((mul_le_of_le_one_left (norm_nonneg _) hvn).trans (hZ₀.le.trans ?_))))
      nlinarith
    rw [hs, map_add, map_add]
    refine norm_add₃_le.trans ?_
    linarith
  choose Z hZ using hblock
  refine ⟨∑ i, ∑ j, Z i j, ?_⟩
  have hxsum : x = ∑ i, ∑ j, u i * (star (u i) * x * u j) * star (u j) := by
    have h1 : ∑ i, u i * star (u i) = 1 := by
      simp only [hu', ← map_sum, Matrix.sum_single_eq_diagonal]; simp
    conv_lhs => rw [← mul_one x, ← one_mul (x * 1), ← h1]
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  calc ‖toL2 (x - ψ (∑ i, ∑ j, Z i j))‖
      = ‖∑ i, ∑ j, toL2 (u i * (star (u i) * x * u j) * star (u j) - ψ (Z i j))‖ := by
        simp only [map_sum, map_sub, Finset.sum_sub_distrib]
        conv_lhs => rw [hxsum]
        simp only [map_sum]
    _ ≤ ∑ i : Fin N, ∑ j : Fin N, (72 * B + 1) * η :=
        norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun j _ => hZ i j
    _ < ε := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h1 : η * (2 * ((N : ℝ) ^ 2 + 1) * (72 * B + 1)) ≤ ε :=
          (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
        nlinarith [mul_pos (mul_pos hη (show (0 : ℝ) < 72 * B + 1 by positivity))
          (show (0 : ℝ) < (N : ℝ) ^ 2 + 2 by positivity)]

end Canon.FiniteVonNeumannAlgebra
