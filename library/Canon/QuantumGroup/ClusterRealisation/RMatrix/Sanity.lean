/-
Tests for the completion of `D_n ⊗ D_n`, the quantum dilogarithms and the R-matrix.
-/
import Canon.QuantumGroup.ClusterRealisation.RMatrix
import Canon.Lemmas.QuantumGroup.ClusterRealisation.CartanExtension
import Canon.Lemmas.QuantumGroup.ClusterRealisation.CartanShift
import Canon.Lemmas.QuantumGroup.ClusterRealisation.QuasiRImage
import Canon.Skein.Cluster.FockGoncharov.Dilogarithm

/-!
# Tests: the completion of `D_n ⊗ D_n` and the R-matrix

The flip exchanges the factors; the completion contains `D_n ⊗ D_n` and is larger; the quantum
dilogarithm has the coefficients of Euler's expansion and satisfies its functional equation; for
`n = 1`, with the vertices `vA`, `vB` on the left and `vC`, `vD` on the right, the Cartan factor
acts as on p.23 of the source and is multiplicative. For every `n` the Cartan factor is multiplicative and
multiplies the pieces of the `V`-paths as the Cartan relations prescribe, fixing their inner
variables.
-/

namespace QuantumGroup.ClusterRealisation.RMatrixSanity

open Cluster Skein HahnSeries

/-- The vertex on the left boundary of the `D_1`-quiver. -/
def vA : DiscVertex 1 := ⟨false, .of 0 1 1 (by decide), by decide⟩

/-- The vertex `(1, 1, 0)` of the left triangle. -/
def vB : DiscVertex 1 := ⟨false, .of 1 1 0 (by decide), by decide⟩

/-- The vertex on the right boundary of the `D_1`-quiver. -/
def vC : DiscVertex 1 := ⟨true, .of 0 1 1 (by decide), by decide⟩

/-- The vertex `(1, 1, 0)` of the right triangle. -/
def vD : DiscVertex 1 := ⟨true, .of 1 1 0 (by decide), by decide⟩

/-- The exponent of a single variable. -/
abbrev var {n : ℕ} (a : DiscVertex n) : DiscVertex n → ℤ := Pi.single a 1

/-- The `D_1`-quiver has the four vertices `vA`, `vB`, `vC`, `vD`. -/
theorem univ_eq : (Finset.univ : Finset (DiscVertex 1)) = {vA, vB, vC, vD} := by decide

/-- A sum over the vertices of the `D_1`-quiver. -/
theorem sum_discVertex (f : DiscVertex 1 → ℤ) : ∑ x, f x = f vA + f vB + f vC + f vD := by
  rw [univ_eq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- The form of the `D_1`-quiver. -/
theorem form_one (a b : DiscVertex 1 → ℤ) :
    quiverForm (discMatrix 1) a b =
      2 * (b vA * a vB - a vA * b vB) + 2 * (b vB * a vC - a vB * b vC) +
        2 * (b vC * a vD - a vC * b vD) + 2 * (a vA * b vD - b vA * a vD) := by
  let l : List (DiscVertex 1 × DiscVertex 1) := [(vB, vA), (vC, vB), (vD, vC), (vA, vD)]
  have e : ∀ p : DiscVertex 1 × DiscVertex 1, discMatrix 1 p.1 p.2 =
      if p ∈ l then 2 else if p.swap ∈ l then -2 else 0 := by decide +kernel
  simp only [quiverForm_apply, sum_discVertex]
  simp (decide := true) [fun u w => e (u, w), l]
  ring

/-- The exponent of the image of `K` for `n = 1`. -/
theorem exponentK_one : exponentK (n := 1) 0 = var vA + var vB + var vC := by decide

/-- The exponent of the image of `K'` for `n = 1`. -/
theorem exponentK'_one : exponentK' (n := 1) 0 = var vC + var vD + var vA := by decide

/-- The inverse of the Cartan matrix of type `A_1` is `1 / 2`. -/
theorem inverseCartan_one : inverseCartan 1 0 0 = 1 / 2 := by
  rw [inverseCartan, Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_fin_one, Matrix.det_fin_one]
  simp [CartanMatrix.A]

/-- For `n = 1` the Cartan factor moves an exponent `(a, b)` by half the pairings with `K`,
`K'`, which are integers. -/
theorem cartanShift_one (a b : DiscVertex 1 → ℤ) :
    cartanShift (Sum.elim a b) =
      Sum.elim (a + (b vC - b vA) • exponentK 0) (b + (a vA - a vC) • exponentK' 0) := by
  have hK : quiverForm (discMatrix 1) (exponentK 0) a = 2 * (a vA - a vC) := by
    rw [form_one, exponentK_one]
    simp (decide := true) [var]
    ring
  have hK' : quiverForm (discMatrix 1) (exponentK' 0) b = 2 * (b vC - b vA) := by
    rw [form_one, exponentK'_one]
    simp (decide := true) [var]
    ring
  simp only [cartanShift, Sum.elim_comp_inl, Sum.elim_comp_inr, Fin.sum_univ_one,
    Fin.isValue, hK, hK', inverseCartan_one]
  have half : ∀ m : ℤ, ⌊(1 / 2 : ℚ) * ((2 * m : ℤ) : ℚ)⌋ = m := fun m => by
    rw [show (1 / 2 : ℚ) * ((2 * m : ℤ) : ℚ) = (m : ℚ) by push_cast; ring, Int.floor_intCast]
  rw [half, half]

variable {k : Type*} [Field k] (v : kˣ) {n : ℕ}

/-- The monomial of a pair of exponents. -/
noncomputable abbrev mono (a b : DiscVertex n → ℤ) : DoubleTorus k v n :=
  QuantumTorus.e v _ (Sum.elim a b)

/-- The flip sends `x ⊗ y` to `y ⊗ x`. -/
theorem flip_tensor (x y : DiscTorus k v n) :
    flip v (firstFactor v x * secondFactor v y) = secondFactor v x * firstFactor v y := by
  have h1 : (flip v).comp (firstFactor v) = secondFactor (n := n) v :=
    QuantumTorus.algHom_ext fun a => by
      simp only [AlgHom.comp_apply, flip, firstFactor, secondFactor, QuantumTorus.map_e]
      congr 1
      ext (i | i) <;> rfl
  have h2 : (flip v).comp (secondFactor v) = firstFactor (n := n) v :=
    QuantumTorus.algHom_ext fun a => by
      simp only [AlgHom.comp_apply, flip, firstFactor, secondFactor, QuantumTorus.map_e]
      congr 1
      ext (i | i) <;> rfl
  rw [map_mul, ← AlgHom.comp_apply, h1, ← AlgHom.comp_apply, h2]

/-- The two tensor factors commute. -/
theorem firstFactor_mul_secondFactor (a b : DiscVertex n → ℤ) :
    firstFactor v (QuantumTorus.e v _ a) * secondFactor v (QuantumTorus.e v _ b) = mono v a b ∧
      secondFactor v (QuantumTorus.e v _ b) * firstFactor v (QuantumTorus.e v _ a) = mono v a b := by
  simp only [firstFactor, secondFactor, QuantumTorus.map_e, QuantumTorus.e_mul_e]
  simp [firstExponent, secondExponent, form_doubleMatrix, mono, ← Sum.elim_add_add]

/-- A monomial goes to a single term in the degree that is the sum of its exponents. -/
theorem toCompletion_mono (a b : DiscVertex n → ℤ) :
    toCompletion v (mono v a b) = single (∑ i, a i + ∑ i, b i) (mono v a b) := by
  rw [toCompletion, QuantumTorus.lift_e]
  simp [totalDegree, Fintype.sum_sum_type]

/-- `D_n ⊗ D_n` is contained in the completion. -/
theorem toCompletion_injective : Function.Injective (toCompletion (n := n) v) := by
  intro x y hxy
  apply (QuantumTorus.basis v (quiverForm (doubleMatrix n))).repr.injective
  ext a
  let B := QuantumTorus.basis v (quiverForm (doubleMatrix n))
  let L : DoubleTorus k v n →ₗ[k] k := (Finsupp.lapply a).comp B.repr.toLinearMap
  let L' : DoubleTorus k v n →ₗ[k] k :=
    { toFun := fun z => L ((toCompletion v z).coeff (totalDegree n a))
      map_add' := fun z w => by simp
      map_smul' := fun c z => by simp }
  have h : L' = L := B.ext fun b => by
    show L ((toCompletion v (B b)).coeff (totalDegree n a)) = L (B b)
    rw [QuantumTorus.basis_apply, toCompletion, QuantumTorus.lift_e, coeff_single]
    split_ifs with e
    · rfl
    · rw [← QuantumTorus.basis_apply, map_zero]
      show (0 : k) = B.repr (B b) a
      rw [B.repr_self, Finsupp.single_eq_of_ne]
      exact fun hab => e (by rw [hab])
  show L x = L y
  rw [← h]
  exact congrArg (fun z => L (z.coeff (totalDegree n a))) hxy

/-- The completion contains series with terms in infinitely many degrees. -/
theorem exists_coeff_ne_zero (a : DiscVertex n ⊕ DiscVertex n → ℤ) :
    ∃ x : Completion k v n, ∀ j : ℕ, x.coeff j = QuantumTorus.e v _ ((j : ℤ) • a) :=
  ⟨ofSuppBddBelow (fun d : ℤ => if 0 ≤ d then QuantumTorus.e v _ (d • a) else 0)
    ⟨0, fun _ hd => le_of_not_gt fun hlt => hd (if_neg (not_le.2 hlt))⟩,
    fun j => by simp⟩

/-- The degrees of an element of the completion are bounded below. -/
theorem not_coeff_ne_zero_below (x : Completion k v n) :
    ¬ ∀ d : ℤ, d < 0 → x.coeff d ≠ 0 := by
  intro h
  by_cases hx : x = 0
  · exact h (-1) (by norm_num) (by rw [hx, HahnSeries.coeff_zero])
  · have hd := order_le_of_coeff_ne_zero (h (min x.order 0 - 1) (by omega))
    omega

/-- The flip of the completion extends that of `D_n ⊗ D_n`. -/
theorem flipCompletion_toCompletion_mono (a b : DiscVertex n → ℤ) :
    flipCompletion v (toCompletion v (mono v a b)) = toCompletion v (mono v b a) := by
  have e : flip v (mono v a b) = mono v b a := by
    rw [mono, flip, QuantumTorus.map_e]
    congr 1
    ext (i | i) <;> rfl
  rw [toCompletion_mono, toCompletion_mono, flipCompletion, add_comm (∑ i, b i)]
  ext d
  by_cases h : d = ∑ i, a i + ∑ i, b i <;> simp [h, e]

/-- The flip of the completion is an involutive automorphism, also on infinite series. -/
theorem flipCompletion_automorphism (x y : Completion k v n) :
    flipCompletion v (x * y) = flipCompletion v x * flipCompletion v y ∧
      flipCompletion v (x + y) = flipCompletion v x + flipCompletion v y ∧
      flipCompletion v (1 : Completion k v n) = 1 ∧
      flipCompletion v (flipCompletion v x) = x := by
  have h : (flip v).comp (flip v) = AlgHom.id k (DoubleTorus k v n) :=
    QuantumTorus.algHom_ext fun a => by
      simp only [AlgHom.comp_apply, flip, QuantumTorus.map_e, AlgHom.id_apply]
      congr 1
      ext (i | i) <;> rfl
  refine ⟨HahnSeries.map_mul (flip (n := n) v).toRingHom.toNonUnitalRingHom, ?_, ?_, ?_⟩
  · ext d
    simp [flipCompletion]
  · ext d
    by_cases hd : d = 0 <;> simp [flipCompletion, HahnSeries.coeff_one, hd]
  · ext d
    exact DFunLike.congr_fun h _

/-- On all of `D_n ⊗ D_n` the flip of the completion is the flip. -/
theorem flipCompletion_toCompletion_flip (x : DoubleTorus k v n) :
    flipCompletion v (toCompletion v x) = toCompletion v (flip v x) := by
  have hmem : x ∈ Submodule.span k
      (Set.range (QuantumTorus.basis v (quiverForm (doubleMatrix n)))) := by
    rw [Module.Basis.span_eq]; exact Submodule.mem_top
  induction hmem using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨c, rfl⟩ := hz
    have h := flipCompletion_toCompletion_mono v (c ∘ Sum.inl) (c ∘ Sum.inr)
    have h' : flip v (mono v (c ∘ Sum.inl) (c ∘ Sum.inr)) =
        mono v (c ∘ Sum.inr) (c ∘ Sum.inl) := by
      rw [mono, flip, QuantumTorus.map_e]
      congr 1
      ext (i | i) <;> rfl
    rw [← h'] at h
    simpa [mono, QuantumTorus.basis_apply, Sum.elim_comp_inl_inr] using h
  | zero => ext d; simp [flipCompletion]
  | add _ _ _ _ h h' =>
    rw [map_add, map_add, map_add, (flipCompletion_automorphism v _ _).2.1, h, h']
  | smul c _ _ h =>
    rw [map_smul, map_smul, map_smul, ← h]
    ext d
    simp [flipCompletion]

/-- The combinations of the monomials of total degree `d`. -/
abbrev homogeneous (d : ℤ) : Submodule k (DoubleTorus k v n) :=
  Submodule.span k (QuantumTorus.e v _ '' {a | totalDegree n a = d})

/-- Products of homogeneous elements are homogeneous. -/
theorem mul_mem_homogeneous {c d : ℤ} {x y : DoubleTorus k v n} (hx : x ∈ homogeneous v c)
    (hy : y ∈ homogeneous v d) : x * y ∈ homogeneous v (c + d) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      rw [QuantumTorus.e_mul_e]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨a + b, ?_, rfl⟩)
      simp only [Set.mem_ofPred_eq, map_add, Set.mem_ofPred.1 ha, Set.mem_ofPred.1 hb]
    | zero => simp
    | add _ _ _ _ h h' => rw [mul_add]; exact add_mem h h'
    | smul r _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h
  | zero => simp
  | add _ _ _ _ h h' => rw [add_mul]; exact add_mem h h'
  | smul r _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h

/-- The graded completion inside this one: the series whose coefficient in each degree is
homogeneous of that degree are closed under products and hold `D_n ⊗ D_n`. -/
theorem graded_completion :
    (∀ (x : DoubleTorus k v n) (d : ℤ), (toCompletion v x).coeff d ∈ homogeneous v d) ∧
      ∀ x y : Completion k v n, (∀ d, x.coeff d ∈ homogeneous v d) →
        (∀ d, y.coeff d ∈ homogeneous v d) → ∀ d, (x * y).coeff d ∈ homogeneous v d := by
  refine ⟨fun x d => ?_, fun x y hx hy d => ?_⟩
  · have hmem : x ∈ Submodule.span k
        (Set.range (QuantumTorus.basis v (quiverForm (doubleMatrix n)))) := by
      rw [Module.Basis.span_eq]; exact Submodule.mem_top
    induction hmem using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨c, rfl⟩ := hz
      rw [QuantumTorus.basis_apply, toCompletion, QuantumTorus.lift_e, coeff_single]
      split_ifs with e
      · exact Submodule.subset_span ⟨c, e.symm, rfl⟩
      · exact zero_mem _
    | zero => simp
    | add _ _ _ _ h h' => rw [map_add, coeff_add]; exact add_mem h h'
    | smul r _ _ h => rw [map_smul, coeff_smul]; exact Submodule.smul_mem _ r h
  · rw [coeff_mul]
    refine sum_mem fun ij hij => ?_
    obtain ⟨-, -, h⟩ := Finset.mem_antidiagonal.1 hij
    exact h ▸ mul_mem_homogeneous v (hx ij.1) (hy ij.2)

/-- The completion is strictly wider: `1` in degree `1` is not homogeneous of that degree. -/
theorem single_one_not_graded :
    ((single 1 1 : Completion k v n)).coeff 1 ∉ homogeneous v 1 := by
  have h : homogeneous (n := n) v 1 ≤ Submodule.span k
      (QuantumTorus.basis v (quiverForm (doubleMatrix n)) '' {a | totalDegree n a = 1}) := by
    refine Submodule.span_mono ?_
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, ha, by rw [QuantumTorus.basis_apply]⟩
  intro hm
  have hm' := h hm
  rw [coeff_single_same, ← QuantumTorus.e_zero (q := v) (ω := quiverForm (doubleMatrix n)),
    ← QuantumTorus.basis_apply, Module.Basis.mem_span_image, Module.Basis.repr_self,
    Finsupp.support_single_ne_zero _ one_ne_zero] at hm'
  simpa using hm' (Finset.mem_singleton_self 0)

/-- The quantum dilogarithm of `0` is `1`. -/
theorem dilogSeries_zero (q : kˣ) : dilogSeries v q (0 : Completion k v n) = 1 := by
  ext d
  show (if 0 ≤ d then _ else 0) = _
  rw [coeff_one]
  split_ifs with h0 h h
  · subst h
    simp [dilogCoeff]
  · refine Finset.sum_eq_zero fun j hj => ?_
    rcases j with - | j
    · simp [h]
    · simp [zero_pow]
  · omega
  · rfl

/-- The coefficients of the quantum dilogarithm of a monomial of degree `1`. -/
theorem coeff_dilogSeries_single (q : kˣ) (x : DoubleTorus k v n) (j : ℕ) :
    (dilogSeries v q (single 1 x)).coeff j = dilogCoeff (q : k) j • x ^ j := by
  show (if (0 : ℤ) ≤ (j : ℤ) then ∑ i ∈ Finset.range ((j : ℤ).toNat + 1),
    dilogCoeff (q : k) i • (single (1 : ℤ) x ^ i).coeff (j : ℤ) else 0) = _
  rw [if_pos (Int.natCast_nonneg j), Int.toNat_natCast]
  rw [Finset.sum_eq_single j]
  · rw [single_pow, nsmul_one, coeff_single_same]
  · intro i _ hi
    rw [single_pow, coeff_single_of_ne (by simpa using hi.symm), smul_zero]
  · simp

/-- The first coefficients: `1`, `-q / (1 - q²)` and `q² / ((1 - q²) (1 - q⁴))`. -/
theorem dilogSeries_values (q : kˣ) (x : DoubleTorus k v n) :
    (dilogSeries v q (single 1 x)).coeff 0 = 1 ∧
    (dilogSeries v q (single 1 x)).coeff 1 = (-(q : k) / (1 - (q : k) ^ 2)) • x ∧
    (dilogSeries v q (single 1 x)).coeff 2 =
      ((q : k) ^ 2 / ((1 - (q : k) ^ 2) * (1 - (q : k) ^ 4))) • x ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [dilogCoeff] using coeff_dilogSeries_single v q x 0
  · simpa [dilogCoeff] using coeff_dilogSeries_single v q x 1
  · simpa [dilogCoeff, Finset.prod_range_succ] using coeff_dilogSeries_single v q x 2

/-- The functional equation `Ψ^q(q² u) = (1 + q u) Ψ^q(u)` of the infinite product. -/
theorem dilogSeries_functional_equation (q : kˣ) (hq : ∀ m : ℕ, 0 < m → (q : k) ^ (2 * m) ≠ 1)
    (x : DoubleTorus k v n) :
    dilogSeries v q (single 1 (((q : k) ^ 2) • x)) =
      (1 + single 1 ((q : k) • x)) * dilogSeries v q (single 1 x) := by
  have neg : ∀ (y : DoubleTorus k v n) (d : ℤ), d < 0 →
      (dilogSeries v q (single 1 y)).coeff d = 0 := fun y d hd => if_neg (not_le.2 hd)
  ext d
  rw [add_mul, one_mul, HahnSeries.coeff_add]
  conv_rhs => arg 2; rw [coeff_single_mul]
  rcases lt_trichotomy d 0 with hd | rfl | hd
  · simp [neg _ _ hd, neg _ (d - 1) (by omega)]
  · rw [neg _ _ (by norm_num : (0 : ℤ) - 1 < 0), mul_zero, add_zero,
      ← Nat.cast_zero, coeff_dilogSeries_single, coeff_dilogSeries_single]
    simp
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, d = ((j + 1 : ℕ) : ℤ) := ⟨(d - 1).toNat, by omega⟩
    rw [coeff_dilogSeries_single, coeff_dilogSeries_single,
      show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by omega, coeff_dilogSeries_single,
      smul_pow, smul_mul_assoc, mul_smul_comm, ← pow_succ', smul_smul, smul_smul, ← add_smul]
    congr 1
    have h : 1 - (q : k) ^ (2 * (j + 1)) ≠ 0 := sub_ne_zero.2 (hq _ j.succ_pos).symm
    have h' : ∏ l ∈ Finset.range j, (1 - (q : k) ^ (2 * (l + 1))) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun l _ => sub_ne_zero.2 (hq _ l.succ_pos).symm
    simp only [dilogCoeff, Finset.prod_range_succ, pow_succ]
    field_simp
    ring

/-- In positive degree the cut-off is harmless: the coefficient in degree `d` is that of every
partial sum of Euler's series with at least `d` terms. -/
theorem coeff_dilogSeries_eq_sum (q : kˣ) (u : Completion k v n) (hu : ∀ d ≤ 0, u.coeff d = 0)
    (d N : ℕ) (hN : d ≤ N) :
    (dilogSeries v q u).coeff d =
      ∑ j ∈ Finset.range (N + 1), dilogCoeff (q : k) j • (u ^ j).coeff d := by
  have low : ∀ (j : ℕ) (m : ℤ), m < j → (u ^ j).coeff m = 0 := by
    intro j
    induction j with
    | zero =>
      intro m hm
      rw [pow_zero, coeff_one, if_neg (by omega)]
    | succ j ih =>
      intro m hm
      rw [pow_succ, HahnSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.mem_antidiagonal, HahnSeries.mem_support, HahnSeries.mem_support] at hp
      obtain ⟨h1, h2, h3⟩ := hp
      have a1 : (j : ℤ) ≤ p.1 := le_of_not_gt fun h => h1 (ih _ h)
      have a2 : 1 ≤ p.2 := le_of_not_gt fun h => h2 (hu _ (by omega))
      omega
  show (if (0 : ℤ) ≤ (d : ℤ) then ∑ j ∈ Finset.range ((d : ℤ).toNat + 1),
    dilogCoeff (q : k) j • (u ^ j).coeff (d : ℤ) else 0) = _
  rw [if_pos (Int.natCast_nonneg d), Int.toNat_natCast]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
  rw [Finset.mem_range] at hj
  rw [low j d (by omega), smul_zero]

/-- The arguments of the dilogarithms in the image of the quasi R-matrix lie in positive degrees
of the completion. -/
theorem toCompletion_pair_pos {c : DiscVertex n ⊕ DiscVertex n → ℤ} (hc : c ∈ pairExponents n)
    {d : ℤ} (hd : (toCompletion v (QuantumTorus.e v _ c)).coeff d ≠ 0) : 0 < d := by
  rw [toCompletion, QuantumTorus.lift_e] at hd
  rw [eq_of_mem_support_single hd]
  exact totalDegree_pairExponents_pos hc

/-- A monomial in the variables with non-negative exponents, not all zero, lies in a positive
degree of the completion. -/
theorem toCompletion_pos (a b : DiscVertex n → ℤ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hne : ∃ i, 0 < a i) {d : ℤ} (hd : (toCompletion v (mono v a b)).coeff d ≠ 0) : 0 < d := by
  rw [toCompletion_mono] at hd
  rw [eq_of_mem_support_single hd]
  obtain ⟨i, hi⟩ := hne
  exact add_pos_of_pos_of_nonneg
    (Finset.sum_pos' (fun j _ => ha j) ⟨i, Finset.mem_univ i, hi⟩)
    (Finset.sum_nonneg fun j _ => hb j)

/-- The rounding in `adCartan` is never active: the sums `∑ c i j h' j` and `∑ c i j h i` are
integers at every exponent. -/
theorem cartan_sums_integral (x : DiscVertex n → ℤ) (i : Fin n) :
    (∃ m : ℤ, ∑ j, inverseCartan n i j * (quiverForm (discMatrix n) (exponentK' j) x : ℚ) = m) ∧
    ∃ m : ℤ, ∑ j, inverseCartan n j i * (quiverForm (discMatrix n) (exponentK j) x : ℚ) = m := by
  obtain ⟨w, hw⟩ := exists_weight x
  have h : ∀ j, quiverForm (discMatrix n) (exponentK' j) x =
      ∑ l, CartanMatrix.A n j l * (-w) l := fun j => by
    have := form_exponentK_add_exponentK' j x
    rw [map_add, AddMonoidHom.add_apply, hw] at this
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    omega
  have hsymm : ∀ a b, inverseCartan n a b = inverseCartan n b a := fun a b => by
    have : (inverseCartan n).transpose = inverseCartan n := by
      rw [inverseCartan, Matrix.transpose_nonsing_inv]
      congr 1
      ext p q
      simp [Matrix.map_apply, cartanA_comm p q]
    rw [← this, Matrix.transpose_apply, this]
  exact ⟨⟨(-w) i, by simp only [h, sum_inverseCartan_mul]⟩,
    ⟨w i, by simp only [hw, hsymm _ i, sum_inverseCartan_mul]⟩⟩

/-- The Cartan factor fixes `1`. -/
theorem adCartan_one : adCartan (n := n) v 1 = 1 := by
  rw [← QuantumTorus.e_zero, adCartan, ← QuantumTorus.basis_apply, Module.Basis.constr_basis,
    QuantumTorus.basis_apply]
  congr 1
  ext (i | i) <;> simp [cartanShift]

/-- The value on a monomial for `n = 1`. -/
theorem adCartan_mono_one (a b : DiscVertex 1 → ℤ) :
    adCartan v (mono v a b) =
      mono v (a + (b vC - b vA) • exponentK 0) (b + (a vA - a vC) • exponentK' 0) := by
  rw [mono, adCartan, ← QuantumTorus.basis_apply, Module.Basis.constr_basis, cartanShift_one]

/-- `Ad_𝒦` sends `X_A ⊗ 1` to `X_A ⊗ K'`, `1 ⊗ X_A` to `K⁻¹ ⊗ X_A`, and fixes the variables
that are not frozen. -/
theorem adCartan_values :
    adCartan v (mono v (var vA) 0) = mono v (var vA) (exponentK' 0) ∧
    adCartan v (mono v 0 (var vA)) = mono v (-exponentK 0) (var vA) ∧
    adCartan v (mono v (var vB) 0) = mono v (var vB) 0 ∧
    adCartan v (mono v 0 (var vD)) = mono v 0 (var vD) := by
  simp (decide := true) [adCartan_mono_one, var]

/-- The formula of p.23 for the glued variable `X₁ Y₁`, where `X₁, X₂` are `vC`, `vD` of the left
disc and `Y₁, Y₂` are `vA`, `vB` of the right one. -/
theorem flip_adCartan_glued :
    flip v (adCartan v (mono v (var vC) (var vA))) =
      mono v (-var vC - var vD) (-var vA - var vB) := by
  rw [adCartan_mono_one, mono, flip, QuantumTorus.map_e]
  refine congrArg (QuantumTorus.e v _) ?_
  simp only [exponentK_one, exponentK'_one]
  ext (i | i) <;> revert i <;> decide

/-- For `n = 1` conjugation by the Cartan factor is multiplicative. -/
theorem adCartan_mul_one (x y : DoubleTorus k v 1) :
    adCartan v (x * y) = adCartan v x * adCartan v y := by
  let B := QuantumTorus.basis v (quiverForm (doubleMatrix 1))
  have key : (LinearMap.mul k (DoubleTorus k v 1)).compr₂ (adCartan v) =
      (LinearMap.mul k (DoubleTorus k v 1)).compl₁₂ (adCartan v) (adCartan v) := by
    refine B.ext fun a => B.ext fun b => ?_
    obtain ⟨a₁, a₂, rfl⟩ : ∃ a₁ a₂, Sum.elim a₁ a₂ = a := ⟨_, _, Sum.elim_comp_inl_inr a⟩
    obtain ⟨b₁, b₂, rfl⟩ : ∃ b₁ b₂, Sum.elim b₁ b₂ = b := ⟨_, _, Sum.elim_comp_inl_inr b⟩
    simp only [B, QuantumTorus.basis_apply, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
      LinearMap.mul_apply', QuantumTorus.e_mul_e, map_smul, ← Sum.elim_add_add]
    rw [adCartan_mono_one, adCartan_mono_one, adCartan_mono_one]
    simp only [mono, QuantumTorus.e_mul_e, ← Sum.elim_add_add]
    congr 1
    · congr 2
      simp only [form_doubleMatrix, form_one, exponentK_one, exponentK'_one]
      simp (decide := true) [var]
      ring
    · congr 1
      ext (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
        ring
  exact LinearMap.congr_fun₂ key x y

/-- For every rank the Cartan factor multiplies a proper piece of the `V`-path of `i`, in the first
factor, by `1 ⊗ K' i`: this is `K i X = q² X K i` and `K j X = q^(a i j) X K j` read through the
inverse Cartan matrix. -/
theorem adCartan_piece (i : Fin n) {J : ℕ} (h0 : 0 < J) (hJ : J ≤ 2 * (i : ℕ) + 2) :
    adCartan v (mono v (pathExponent false i J) 0) =
      mono v (pathExponent false i J) (exponentK' i) := by
  rw [mono, adCartan, ← QuantumTorus.basis_apply, Module.Basis.constr_basis, cartanShift_eq,
    Sum.elim_comp_inl, Sum.elim_comp_inr, map_zero,
    pathWeight_pathExponent false i (by omega : J ≤ 2 * (i : ℕ) + 3), pieceWeight,
    if_pos ⟨h0, hJ⟩]
  simp [mono, Pi.single_apply]

/-- For every rank conjugation by the Cartan factor is multiplicative. -/
theorem adCartan_mul (x y : DoubleTorus k v n) :
    adCartan v (x * y) = adCartan v x * adCartan v y := by
  obtain ⟨σ, hσ⟩ := exists_algEquiv_eq_adCartan (n := n) v
  simp only [← hσ, map_mul]

/-- For every `n` the first variable of the `i`-th path gets `K' i` on the other side, or
`(K i)⁻¹` on the left, and an inner variable of the path is fixed: the inverse Cartan matrix
leaves no other node. -/
theorem adCartan_path_values (i : Fin n) :
    adCartan v (mono v (var (pathVertex false i 0)) 0) =
        mono v (var (pathVertex false i 0)) (exponentK' i) ∧
    adCartan v (mono v 0 (var (pathVertex false i 0))) =
        mono v (-exponentK i) (var (pathVertex false i 0)) ∧
    ∀ l : Fin (2 * (i : ℕ) + 3), 0 < (l : ℕ) → (l : ℕ) < 2 * (i : ℕ) + 2 →
      adCartan v (mono v (var (pathVertex false i l)) 0) =
        mono v (var (pathVertex false i l)) 0 := by
  have h : ∀ a, adCartan v (QuantumTorus.e v (quiverForm (doubleMatrix n)) a) =
      QuantumTorus.e v _ (cartanShift a) := fun a => by
    rw [adCartan, ← QuantumTorus.basis_apply, Module.Basis.constr_basis]
  have w0 : pathWeight n (var (pathVertex false i 0)) = Pi.single i 1 := by
    rw [var, pathWeight_pathVertex]
    simp [pieceWeight]
  refine ⟨?_, ?_, fun l h0 h1 => ?_⟩
  · simp only [mono, h, cartanShift_eq, Sum.elim_comp_inl, Sum.elim_comp_inr, w0, map_zero]
    congr 2 <;> simp [Pi.single_apply]
  · simp only [mono, h, cartanShift_eq, Sum.elim_comp_inl, Sum.elim_comp_inr, w0, map_zero]
    congr 2 <;> simp [Pi.single_apply]
  · have w : pathWeight n (var (pathVertex false i l)) = 0 := by
      rw [var, pathWeight_pathVertex]
      simp [pieceWeight, h0, h1.le, Nat.succ_le_of_lt h1]
    simp only [mono, h, cartanShift_eq, Sum.elim_comp_inl, Sum.elim_comp_inr, w, map_zero]
    simp

/-- The positive roots of `A₂` in their normal ordering. -/
theorem normalOrdering_two : normalOrdering 2 = [(0, 0), (0, 1), (1, 1)] := by decide

/-- The coefficients agree with those of `PowerSeries.quantumDilogarithm`, read in a field where
the series in `q` converge and `q` is no root of unity. -/
theorem dilogCoeff_eq_quantumDilogarithm (φ : PowerSeries ℤ →+* k) (q : k)
    (hX : φ PowerSeries.X = q) (hq : ∀ m : ℕ, 0 < m → q ^ (2 * m) ≠ 1) (j : ℕ) :
    φ (PowerSeries.coeff j (PowerSeries.quantumDilogarithm ℤ)) = dilogCoeff q j := by
  have h : ∏ l ∈ Finset.range j, (1 - q ^ (2 * (l + 1))) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun l _ => sub_ne_zero.2 (hq _ l.succ_pos).symm
  rw [dilogCoeff, eq_div_iff h, PowerSeries.coeff_quantumDilogarithm, map_mul, mul_assoc]
  have e : ∏ l ∈ Finset.range j, (1 - q ^ (2 * (l + 1))) =
      φ (∏ l ∈ Finset.range j, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (l + 1)))) := by
    simp [map_prod, map_pow, hX]
  rw [e, ← map_mul φ, mul_comm (PowerSeries.invOfUnit _ _), PowerSeries.mul_invOfUnit, map_one,
    mul_one, map_pow, map_neg, hX]
  simp [map_prod]

end QuantumGroup.ClusterRealisation.RMatrixSanity
