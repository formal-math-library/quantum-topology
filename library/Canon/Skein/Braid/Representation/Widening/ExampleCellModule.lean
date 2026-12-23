import Canon.Skein.Braid.Representation

noncomputable section

namespace BraidRepresentationCellExample

variable {R : Type*} [CommRing R]

/-- `e_i² = δ e_i` in `TL_n(δ)`. -/
theorem e_mul_self (δ : R) (n : ℕ) (i : Fin (n - 1)) :
    TemperleyLieb.e R δ n i * TemperleyLieb.e R δ n i = δ • TemperleyLieb.e R δ n i := by
  simpa only [map_mul, map_smul, TemperleyLieb.e] using
    RingQuot.mkAlgHom_rel R (s := TemperleyLieb.Rel R δ n) (Or.inl ⟨i, rfl, rfl⟩)

/-- `e_i e_j e_i = e_i` in `TL_n(δ)` for neighbouring `i`, `j`. -/
theorem e_mul_e_mul_e (δ : R) (n : ℕ) (i j : Fin (n - 1))
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    TemperleyLieb.e R δ n i * TemperleyLieb.e R δ n j * TemperleyLieb.e R δ n i =
      TemperleyLieb.e R δ n i := by
  simpa only [map_mul, TemperleyLieb.e] using
    RingQuot.mkAlgHom_rel R (s := TemperleyLieb.Rel R δ n) (Or.inr (Or.inl ⟨i, j, h, rfl, rfl⟩))

/-- `f_1 = e_1` as soon as `n ≥ 2`. -/
theorem cupCap_one {δ : R} {n : ℕ} (h : 2 ≤ n) :
    TemperleyLieb.cupCap R δ n 1 = TemperleyLieb.e R δ n ⟨0, by omega⟩ := by
  rw [TemperleyLieb.cupCap, dif_pos (by omega), List.ofFn_succ, List.ofFn_zero]
  simp only [List.prod_cons, List.prod_nil, mul_one]
  rfl

/-- For `n = 2, 3` the left ideal defining `V^n_{n−2}` is the left annihilator of `e_1`:
`x` lies in it exactly when `x e_1 = 0` (there `f_2 = 0`). -/
theorem mem_standardIdeal_one {δ : R} {n : ℕ} (h2 : 2 ≤ n) (h4 : n < 4)
    (x : TemperleyLieb R δ n) :
    x ∈ TemperleyLieb.standardIdeal R δ n 1 ↔ x * TemperleyLieb.e R δ n ⟨0, by omega⟩ = 0 := by
  have hc : TemperleyLieb.cupCap R δ n (1 + 1) = 0 := dif_neg (by omega)
  simp only [TemperleyLieb.standardIdeal, Submodule.mem_comap, LinearMap.toSpanSingleton_apply,
    smul_eq_mul, hc, zero_mul, cupCap_one h2, Set.range_const, Submodule.span_zero_singleton,
    Submodule.mem_bot]

/-- In `V^n_{n−2}` for `n = 2, 3` the generator `e_1` acts on `[1]` by the loop value:
`e_1 [1] = δ [1]`.
Catalogue: qt-def-standard-cell-module-of-the-temperley-lieb-algebra. -/
theorem e_smul_one {δ : R} {n : ℕ} (h2 : 2 ≤ n) (h4 : n < 4) :
    TemperleyLieb.e R δ n ⟨0, by omega⟩ •
        (Submodule.Quotient.mk 1 : TemperleyLieb.StandardModule R δ n 1) =
      δ • (Submodule.Quotient.mk 1 : TemperleyLieb.StandardModule R δ n 1) := by
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
    Submodule.Quotient.eq, mem_standardIdeal_one h2 h4, sub_mul, smul_mul_assoc, one_mul,
    e_mul_self, sub_self]

/-- The matrix `[[δ, 1], [0, 0]]`. -/
def capMat (δ : R) : Matrix (Fin 2) (Fin 2) R := !![δ, 1; 0, 0]

/-- The matrix `[[0, 0], [1, δ]]`. -/
def cupMat (δ : R) : Matrix (Fin 2) (Fin 2) R := !![0, 0; 1, δ]

/-- `[[δ, 1], [0, 0]]² = δ [[δ, 1], [0, 0]]`. -/
theorem capMat_mul_self (δ : R) : capMat δ * capMat δ = δ • capMat δ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [capMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- `[[0, 0], [1, δ]]² = δ [[0, 0], [1, δ]]`. -/
theorem cupMat_mul_self (δ : R) : cupMat δ * cupMat δ = δ • cupMat δ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cupMat, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- The first Temperley–Lieb relation between the two matrices. -/
theorem capMat_cupMat_capMat (δ : R) : capMat δ * cupMat δ * capMat δ = capMat δ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [capMat, cupMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- The second Temperley–Lieb relation between the two matrices. -/
theorem cupMat_capMat_cupMat (δ : R) : cupMat δ * capMat δ * cupMat δ = cupMat δ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [capMat, cupMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- The character `e_1 ↦ δ` of `TL_2(δ)`. -/
def loopChar (δ : R) : TemperleyLieb R δ 2 →ₐ[R] R :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun _ => δ, by
    rintro x y (⟨i, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩)
    · simp
    · exact absurd hij (by omega)
    · exact absurd hij (by omega)⟩

/-- The representation `e_1 ↦ [[δ, 1], [0, 0]]` of `TL_2(δ)`. -/
def twoModel (δ : R) : TemperleyLieb R δ 2 →ₐ[R] Matrix (Fin 2) (Fin 2) R :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun _ => capMat δ, by
    rintro x y (⟨i, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩)
    · simp [capMat_mul_self]
    · exact absurd hij (by omega)
    · exact absurd hij (by omega)⟩

/-- The character sends `e_1` to `δ`. -/
theorem loopChar_e (δ : R) : loopChar δ (TemperleyLieb.e R δ 2 ⟨0, by norm_num⟩) = δ := by
  simp [loopChar, TemperleyLieb.e, RingQuot.liftAlgHom_mkAlgHom_apply]

/-- The matrix model sends `e_1` to `[[δ, 1], [0, 0]]`. -/
theorem twoModel_e (δ : R) : twoModel δ (TemperleyLieb.e R δ 2 ⟨0, by norm_num⟩) = capMat δ := by
  simp [twoModel, TemperleyLieb.e, RingQuot.liftAlgHom_mkAlgHom_apply]

/-- In `TL_2(δ)`, `x e_1 = χ(x) e_1` for the character `χ : e_1 ↦ δ`. -/
theorem mul_e_two (δ : R) (x : TemperleyLieb R δ 2) :
    x * TemperleyLieb.e R δ 2 ⟨0, by norm_num⟩ =
      loopChar δ x • TemperleyLieb.e R δ 2 ⟨0, by norm_num⟩ := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R (TemperleyLieb.Rel R δ 2) x
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  | grade1 i =>
    have hi : i = ⟨0, by norm_num⟩ := Fin.ext (by have := i.isLt; omega)
    subst hi
    show TemperleyLieb.e R δ 2 _ * _ = loopChar δ (TemperleyLieb.e R δ 2 _) • _
    rw [e_mul_self, loopChar_e]
  | mul a b ha hb =>
    rw [map_mul, mul_assoc, hb, mul_smul_comm, ha, map_mul, smul_smul, mul_comm]
  | add a b ha hb =>
    rw [map_add, add_mul, ha, hb, map_add, add_smul]

/-- `V^2_0(δ)` is free of rank one on `[1]`: `r ↦ r [1]` is a bijection `R → V^2_0(δ)`,
for every commutative ring `R` and every `δ`.
Catalogue: qt-def-standard-cell-module-of-the-temperley-lieb-algebra. -/
theorem standardModule_two_one_bijective (δ : R) :
    Function.Bijective fun r : R =>
      r • (Submodule.Quotient.mk 1 : TemperleyLieb.StandardModule R δ 2 1) := by
  constructor
  · intro r s hrs
    have h : (Submodule.Quotient.mk (r • 1) : TemperleyLieb.StandardModule R δ 2 1) =
        Submodule.Quotient.mk (s • 1) := by
      rw [Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul]
      exact hrs
    rw [Submodule.Quotient.eq, mem_standardIdeal_one (by norm_num) (by norm_num), sub_mul,
      smul_mul_assoc, smul_mul_assoc, one_mul, sub_eq_zero] at h
    have h' := congrFun (congrFun (congrArg (twoModel δ) h) 0) 1
    rw [map_smul, map_smul, twoModel_e] at h'
    simpa [capMat] using h'
  · intro v
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    refine ⟨loopChar δ x, ?_⟩
    show loopChar δ x • Submodule.Quotient.mk 1 = Submodule.Quotient.mk x
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
      mem_standardIdeal_one (by norm_num) (by norm_num), sub_mul, smul_mul_assoc, one_mul,
      mul_e_two, sub_self]

variable (A : Rˣ)

local notation "δA" => (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2)

/-- On `V^2_0` the braid generator `σ_1` acts by the kink factor `A + A⁻¹ δ = −A⁻³`,
`δ = −A² − A⁻²` (on `V^2_2` it acts by `A`).
Catalogue: qt-def-standard-cell-module-of-the-temperley-lieb-algebra. -/
theorem standardRep_two_one_sigma :
    TemperleyLieb.standardRep 2 A 1 (BraidGroup.sigma ⟨0, by norm_num⟩)
        (Submodule.Quotient.mk 1) =
      (-((A⁻¹ : Rˣ) : R) ^ 3) •
        (Submodule.Quotient.mk 1 : TemperleyLieb.StandardModule R δA 2 1) := by
  have hg : TemperleyLieb.braidRep 2 A (BraidGroup.sigma ⟨0, by norm_num⟩) =
      TemperleyLieb.braidGenerator 2 A ⟨0, by norm_num⟩ := PresentedGroup.toGroup.of _
  show ((TemperleyLieb.braidRep 2 A (BraidGroup.sigma ⟨0, by norm_num⟩) :
      (TemperleyLieb R δA 2)ˣ) : TemperleyLieb R δA 2) •
    (Submodule.Quotient.mk 1 : TemperleyLieb.StandardModule R δA 2 1) = _
  rw [hg]
  show ((A : R) • 1 + ((A⁻¹ : Rˣ) : R) • TemperleyLieb.e R δA 2 ⟨0, by norm_num⟩) •
    (Submodule.Quotient.mk 1 : TemperleyLieb.StandardModule R δA 2 1) = _
  have hA : (A : R) + ((A⁻¹ : Rˣ) : R) * δA = -((A⁻¹ : Rˣ) : R) ^ 3 := by
    linear_combination (-(A : R)) * A.mul_inv
  rw [add_smul, smul_assoc, one_smul, smul_assoc, e_smul_one (by norm_num) (by norm_num), ← hA]
  have hs := (add_smul (A : R) (((A⁻¹ : Rˣ) : R) * δA)
    (Submodule.Quotient.mk 1 : TemperleyLieb.StandardModule R δA 2 1)).trans
    (congrArg (fun t => (A : R) •
      (Submodule.Quotient.mk 1 : TemperleyLieb.StandardModule R δA 2 1) + t)
      (mul_smul ((A⁻¹ : Rˣ) : R) δA
        (Submodule.Quotient.mk 1 : TemperleyLieb.StandardModule R δA 2 1)))
  exact hs.symm

/-- Non-degeneracy: over `ℤ` at `A = 1` (loop value `−2`) the generator `σ_1` does not fix `[1]`
in `V^2_0`: it sends it to `−[1]`, whereas on `V^2_2` it acts by `A = 1`. -/
theorem standardRep_two_one_sigma_ne :
    TemperleyLieb.standardRep 2 (1 : ℤˣ) 1 (BraidGroup.sigma ⟨0, by norm_num⟩)
        (Submodule.Quotient.mk 1) ≠
      (Submodule.Quotient.mk 1 :
        TemperleyLieb.StandardModule ℤ (-((1 : ℤˣ) : ℤ) ^ 2 - ((1⁻¹ : ℤˣ) : ℤ) ^ 2) 2 1) := by
  rw [standardRep_two_one_sigma]
  intro h
  have h1 := (standardModule_two_one_bijective
    (-((1 : ℤˣ) : ℤ) ^ 2 - ((1⁻¹ : ℤˣ) : ℤ) ^ 2)).1 (a₁ := -((1⁻¹ : ℤˣ) : ℤ) ^ 3) (a₂ := 1)
    (h.trans (one_smul ℤ _).symm)
  norm_num at h1

/-- The representation `e_1 ↦ [[δ, 1], [0, 0]]`, `e_2 ↦ [[0, 0], [1, δ]]` of `TL_3(δ)`: the
standard module `V^3_1` in its diagram basis. -/
def burauModel (δ : R) : TemperleyLieb R δ 3 →ₐ[R] Matrix (Fin 2) (Fin 2) R :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun i : Fin (3 - 1) =>
      if (i : ℕ) = 0 then capMat δ else cupMat δ, by
    rintro x y (⟨i, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩)
    · obtain ⟨k, hk⟩ := i
      rcases k with _ | _ | k
      · simp [capMat_mul_self]
      · simp [cupMat_mul_self]
      · omega
    · obtain ⟨k, hk⟩ := i
      obtain ⟨l, hl⟩ := j
      simp only at hij
      rcases k with _ | _ | k
      · rcases l with _ | _ | l
        · omega
        · simp [capMat_cupMat_capMat]
        · omega
      · rcases l with _ | _ | l
        · simp [cupMat_capMat_cupMat]
        · omega
        · omega
      · omega
    · exact absurd hij (by omega)⟩

/-- The model sends `e_1` to `[[δ, 1], [0, 0]]`. -/
theorem burauModel_e_zero (δ : R) :
    burauModel δ (TemperleyLieb.e R δ 3 ⟨0, by norm_num⟩) = capMat δ := by
  simp [burauModel, TemperleyLieb.e, RingQuot.liftAlgHom_mkAlgHom_apply]

/-- The model sends `e_2` to `[[0, 0], [1, δ]]`. -/
theorem burauModel_e_one (δ : R) :
    burauModel δ (TemperleyLieb.e R δ 3 ⟨1, by norm_num⟩) = cupMat δ := by
  simp [burauModel, TemperleyLieb.e, RingQuot.liftAlgHom_mkAlgHom_apply]

/-- In `TL_3(δ)`, every `x e_1` lies in the span of `e_1` and `e_2 e_1`. -/
theorem mul_e_mem_span_three (δ : R) (x : TemperleyLieb R δ 3) :
    x * TemperleyLieb.e R δ 3 ⟨0, by norm_num⟩ ∈
      Submodule.span R {TemperleyLieb.e R δ 3 ⟨0, by norm_num⟩,
        TemperleyLieb.e R δ 3 ⟨1, by norm_num⟩ * TemperleyLieb.e R δ 3 ⟨0, by norm_num⟩} := by
  set W := Submodule.span R {TemperleyLieb.e R δ 3 ⟨0, by norm_num⟩,
    TemperleyLieb.e R δ 3 ⟨1, by norm_num⟩ * TemperleyLieb.e R δ 3 ⟨0, by norm_num⟩} with hW
  have h0 : TemperleyLieb.e R δ 3 ⟨0, by norm_num⟩ ∈ W := Submodule.subset_span (by simp)
  have h1 : TemperleyLieb.e R δ 3 ⟨1, by norm_num⟩ * TemperleyLieb.e R δ 3 ⟨0, by norm_num⟩ ∈ W :=
    Submodule.subset_span (by simp)
  suffices h : ∀ w ∈ W, x * w ∈ W from h _ h0
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R (TemperleyLieb.Rel R δ 3) x
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    intro w hw
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact W.smul_mem r hw
  | grade1 i =>
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      have hi : i = ⟨0, by norm_num⟩ ∨ i = ⟨1, by norm_num⟩ := by
        obtain ⟨k, hk⟩ := i
        rcases k with _ | _ | k
        · exact Or.inl rfl
        · exact Or.inr rfl
        · omega
      rcases hw with rfl | rfl <;> rcases hi with rfl | rfl
      · show TemperleyLieb.e R δ 3 _ * _ ∈ W
        rw [e_mul_self]
        exact W.smul_mem δ h0
      · exact h1
      · show TemperleyLieb.e R δ 3 _ * _ ∈ W
        rw [← mul_assoc, e_mul_e_mul_e δ 3 _ _ (Or.inl rfl)]
        exact h0
      · show TemperleyLieb.e R δ 3 _ * _ ∈ W
        rw [← mul_assoc, e_mul_self, smul_mul_assoc]
        exact W.smul_mem δ h1
    | zero => rw [mul_zero]; exact W.zero_mem
    | add u v _ _ hu hv => rw [mul_add]; exact W.add_mem hu hv
    | smul r u _ hu => rw [mul_smul_comm]; exact W.smul_mem r hu
  | mul a b ha hb =>
    intro w hw
    rw [map_mul, mul_assoc]
    exact ha _ (hb _ hw)
  | add a b ha hb =>
    intro w hw
    rw [map_add, add_mul]
    exact W.add_mem (ha _ hw) (hb _ hw)

/-- `V^3_1(δ)` is free of rank two on `[1]`, `[e_2]`: `(a, b) ↦ a [1] + b [e_2]` is a bijection
`R² → V^3_1(δ)`, for every commutative ring `R` and every `δ`.
Catalogue: qt-def-standard-cell-module-of-the-temperley-lieb-algebra. -/
theorem standardModule_three_one_bijective (δ : R) :
    Function.Bijective fun p : R × R =>
      p.1 • (Submodule.Quotient.mk 1 : TemperleyLieb.StandardModule R δ 3 1) +
        p.2 • (Submodule.Quotient.mk (TemperleyLieb.e R δ 3 ⟨1, by norm_num⟩) :
          TemperleyLieb.StandardModule R δ 3 1) := by
  constructor
  · intro p q hpq
    have h : (Submodule.Quotient.mk (p.1 • 1 + p.2 • TemperleyLieb.e R δ 3 ⟨1, by norm_num⟩) :
          TemperleyLieb.StandardModule R δ 3 1) =
        Submodule.Quotient.mk (q.1 • 1 + q.2 • TemperleyLieb.e R δ 3 ⟨1, by norm_num⟩) := by
      rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul,
        Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul]
      exact hpq
    rw [Submodule.Quotient.eq, mem_standardIdeal_one (by norm_num) (by norm_num), sub_mul,
      add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, one_mul,
      sub_eq_zero] at h
    have hm := congrArg (burauModel δ) h
    rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, map_mul, burauModel_e_zero,
      burauModel_e_one] at hm
    have h01 := congrFun (congrFun hm 0) 1
    have h11 := congrFun (congrFun hm 1) 1
    simp [capMat, cupMat] at h01 h11
    exact Prod.ext h01 h11
  · intro v
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    obtain ⟨c, d, hcd⟩ := Submodule.mem_span_pair.1 (mul_e_mem_span_three δ x)
    refine ⟨(c, d), ?_⟩
    show c • Submodule.Quotient.mk 1 + d • Submodule.Quotient.mk _ = Submodule.Quotient.mk x
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add,
      Submodule.Quotient.eq, mem_standardIdeal_one (by norm_num) (by norm_num), sub_mul,
      add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, hcd, sub_self]

/-- The action of `TL_3(δ)` on `V^3_1(δ)` in the basis `[1]`, `[e_2]`:
`e_1 [1] = δ [1]`, `e_1 [e_2] = [1]`, `e_2 [1] = [e_2]`, `e_2 [e_2] = δ [e_2]`.
Catalogue: qt-def-standard-cell-module-of-the-temperley-lieb-algebra. -/
theorem e_smul_standardModule_three_one (δ : R) :
    TemperleyLieb.e R δ 3 ⟨0, by norm_num⟩ •
        (Submodule.Quotient.mk 1 : TemperleyLieb.StandardModule R δ 3 1) =
      δ • (Submodule.Quotient.mk 1 : TemperleyLieb.StandardModule R δ 3 1) ∧
    TemperleyLieb.e R δ 3 ⟨0, by norm_num⟩ •
        (Submodule.Quotient.mk (TemperleyLieb.e R δ 3 ⟨1, by norm_num⟩) :
          TemperleyLieb.StandardModule R δ 3 1) =
      (Submodule.Quotient.mk 1 : TemperleyLieb.StandardModule R δ 3 1) ∧
    TemperleyLieb.e R δ 3 ⟨1, by norm_num⟩ •
        (Submodule.Quotient.mk 1 : TemperleyLieb.StandardModule R δ 3 1) =
      (Submodule.Quotient.mk (TemperleyLieb.e R δ 3 ⟨1, by norm_num⟩) :
          TemperleyLieb.StandardModule R δ 3 1) ∧
    TemperleyLieb.e R δ 3 ⟨1, by norm_num⟩ •
        (Submodule.Quotient.mk (TemperleyLieb.e R δ 3 ⟨1, by norm_num⟩) :
          TemperleyLieb.StandardModule R δ 3 1) =
      δ • (Submodule.Quotient.mk (TemperleyLieb.e R δ 3 ⟨1, by norm_num⟩) :
          TemperleyLieb.StandardModule R δ 3 1) := by
  refine ⟨e_smul_one (by norm_num) (by norm_num), ?_, ?_, ?_⟩
  · rw [← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.eq,
      mem_standardIdeal_one (by norm_num) (by norm_num), sub_mul, one_mul,
      e_mul_e_mul_e δ 3 _ _ (Or.inl rfl), sub_self]
  · rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  · rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, e_mul_self]

/-- The reduced Burau matrices on `V^3_1`, `δ = −A² − A⁻²`: `σ_1 [e_2] = A⁻¹ [1] + A [e_2]` and
`σ_2 [1] = A [1] + A⁻¹ [e_2]`; neither basis vector is an eigenvector of both generators.
Catalogue: qt-def-standard-cell-module-of-the-temperley-lieb-algebra. -/
theorem standardRep_three_one_sigma :
    TemperleyLieb.standardRep 3 A 1 (BraidGroup.sigma ⟨0, by norm_num⟩)
        (Submodule.Quotient.mk (TemperleyLieb.e R δA 3 ⟨1, by norm_num⟩)) =
      ((A⁻¹ : Rˣ) : R) • (Submodule.Quotient.mk 1 : TemperleyLieb.StandardModule R δA 3 1) +
        (A : R) • (Submodule.Quotient.mk (TemperleyLieb.e R δA 3 ⟨1, by norm_num⟩) :
          TemperleyLieb.StandardModule R δA 3 1) ∧
    TemperleyLieb.standardRep 3 A 1 (BraidGroup.sigma ⟨1, by norm_num⟩)
        (Submodule.Quotient.mk 1) =
      (A : R) • (Submodule.Quotient.mk 1 : TemperleyLieb.StandardModule R δA 3 1) +
        ((A⁻¹ : Rˣ) : R) • (Submodule.Quotient.mk (TemperleyLieb.e R δA 3 ⟨1, by norm_num⟩) :
          TemperleyLieb.StandardModule R δA 3 1) := by
  obtain ⟨-, h01, h10, -⟩ := e_smul_standardModule_three_one (R := R) δA
  have hg0 : TemperleyLieb.braidRep 3 A (BraidGroup.sigma ⟨0, by norm_num⟩) =
      TemperleyLieb.braidGenerator 3 A ⟨0, by norm_num⟩ := PresentedGroup.toGroup.of _
  have hg1 : TemperleyLieb.braidRep 3 A (BraidGroup.sigma ⟨1, by norm_num⟩) =
      TemperleyLieb.braidGenerator 3 A ⟨1, by norm_num⟩ := PresentedGroup.toGroup.of _
  constructor
  · show ((TemperleyLieb.braidRep 3 A (BraidGroup.sigma ⟨0, by norm_num⟩) :
        (TemperleyLieb R δA 3)ˣ) : TemperleyLieb R δA 3) •
      (Submodule.Quotient.mk (TemperleyLieb.e R δA 3 ⟨1, by norm_num⟩) :
        TemperleyLieb.StandardModule R δA 3 1) = _
    rw [hg0]
    show ((A : R) • 1 + ((A⁻¹ : Rˣ) : R) • TemperleyLieb.e R δA 3 ⟨0, by norm_num⟩) •
      (Submodule.Quotient.mk (TemperleyLieb.e R δA 3 ⟨1, by norm_num⟩) :
        TemperleyLieb.StandardModule R δA 3 1) = _
    rw [add_smul, smul_assoc, one_smul, smul_assoc, h01, add_comm]
  · show ((TemperleyLieb.braidRep 3 A (BraidGroup.sigma ⟨1, by norm_num⟩) :
        (TemperleyLieb R δA 3)ˣ) : TemperleyLieb R δA 3) •
      (Submodule.Quotient.mk 1 : TemperleyLieb.StandardModule R δA 3 1) = _
    rw [hg1]
    show ((A : R) • 1 + ((A⁻¹ : Rˣ) : R) • TemperleyLieb.e R δA 3 ⟨1, by norm_num⟩) •
      (Submodule.Quotient.mk 1 : TemperleyLieb.StandardModule R δA 3 1) = _
    rw [add_smul, smul_assoc, one_smul, smul_assoc, h10]

/-- Non-degeneracy: over `ℤ` with `δ = 2`, `[1] ≠ [e_2]` in `V^3_1`, so the module is not the
rank-one quotient of the `k = 0` case. -/
theorem standardModule_three_one_ne :
    (Submodule.Quotient.mk 1 : TemperleyLieb.StandardModule ℤ 2 3 1) ≠
      Submodule.Quotient.mk (TemperleyLieb.e ℤ 2 3 ⟨1, by norm_num⟩) := by
  intro h
  rw [Submodule.Quotient.eq, mem_standardIdeal_one (by norm_num) (by norm_num), sub_mul, one_mul,
    sub_eq_zero] at h
  have hm := congrFun (congrFun (congrArg (burauModel (2 : ℤ)) h) 0) 1
  rw [map_mul, burauModel_e_zero, burauModel_e_one] at hm
  simp [capMat, cupMat, Matrix.mul_apply, Fin.sum_univ_two] at hm

/-- `e_i e_j = e_j e_i` in `TL_n(δ)` for `i + 2 ≤ j`. -/
theorem e_mul_e_comm (δ : R) (n : ℕ) (i j : Fin (n - 1)) (h : (i : ℕ) + 2 ≤ j) :
    TemperleyLieb.e R δ n i * TemperleyLieb.e R δ n j =
      TemperleyLieb.e R δ n j * TemperleyLieb.e R δ n i := by
  simpa only [map_mul, TemperleyLieb.e] using
    RingQuot.mkAlgHom_rel R (s := TemperleyLieb.Rel R δ n) (Or.inr (Or.inr ⟨i, j, h, rfl, rfl⟩))

/-- `f_2 = e_1 e_3` in `TL_4(δ)`: two cups over two caps, the second generator taken at the
index `2 · 1`. -/
theorem cupCap_two_four {δ : R} :
    TemperleyLieb.cupCap R δ 4 2 =
      TemperleyLieb.e R δ 4 ⟨0, by norm_num⟩ * TemperleyLieb.e R δ 4 ⟨2, by norm_num⟩ := by
  rw [TemperleyLieb.cupCap, dif_pos (by norm_num), List.ofFn_succ, List.ofFn_succ,
    List.ofFn_zero]
  simp only [List.prod_cons, List.prod_nil, mul_one]
  rfl

/-- The left ideal defining `V^4_0` is the left annihilator of `f_2 = e_1 e_3` (there `f_3 = 0`).
-/
theorem mem_standardIdeal_four_two {δ : R} (x : TemperleyLieb R δ 4) :
    x ∈ TemperleyLieb.standardIdeal R δ 4 2 ↔
      x * (TemperleyLieb.e R δ 4 ⟨0, by norm_num⟩ * TemperleyLieb.e R δ 4 ⟨2, by norm_num⟩) =
        0 := by
  have hc : TemperleyLieb.cupCap R δ 4 (2 + 1) = 0 := dif_neg (by omega)
  simp only [TemperleyLieb.standardIdeal, Submodule.mem_comap, LinearMap.toSpanSingleton_apply,
    smul_eq_mul, hc, zero_mul, cupCap_two_four, Set.range_const, Submodule.span_zero_singleton,
    Submodule.mem_bot]

/-- The representation `e_1, e_3 ↦ [[δ, 1], [0, 0]]`, `e_2 ↦ [[0, 0], [1, δ]]` of `TL_4(δ)`:
the standard module `V^4_0` in its diagram basis. -/
def fourModel (δ : R) : TemperleyLieb R δ 4 →ₐ[R] Matrix (Fin 2) (Fin 2) R :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun i : Fin (4 - 1) =>
      if (i : ℕ) = 1 then cupMat δ else capMat δ, by
    rintro x y (⟨i, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩)
    · obtain ⟨k, hk⟩ := i
      rcases k with _ | _ | _ | k
      · simp [capMat_mul_self]
      · simp [cupMat_mul_self]
      · simp [capMat_mul_self]
      · omega
    · obtain ⟨k, hk⟩ := i
      obtain ⟨l, hl⟩ := j
      simp only at hij
      rcases k with _ | _ | _ | k <;> rcases l with _ | _ | _ | l <;>
        first | omega | simp [capMat_cupMat_capMat, cupMat_capMat_cupMat]
    · obtain ⟨k, hk⟩ := i
      obtain ⟨l, hl⟩ := j
      simp only at hij
      rcases k with _ | _ | _ | k <;> rcases l with _ | _ | _ | l <;> first | omega | simp⟩

/-- The model of `TL_4` sends `e_1` to `[[δ, 1], [0, 0]]`. -/
theorem fourModel_e_zero (δ : R) :
    fourModel δ (TemperleyLieb.e R δ 4 ⟨0, by norm_num⟩) = capMat δ := by
  simp [fourModel, TemperleyLieb.e, RingQuot.liftAlgHom_mkAlgHom_apply]

/-- The model of `TL_4` sends `e_2` to `[[0, 0], [1, δ]]`. -/
theorem fourModel_e_one (δ : R) :
    fourModel δ (TemperleyLieb.e R δ 4 ⟨1, by norm_num⟩) = cupMat δ := by
  simp [fourModel, TemperleyLieb.e, RingQuot.liftAlgHom_mkAlgHom_apply]

/-- The model of `TL_4` sends `e_3` to `[[δ, 1], [0, 0]]`. -/
theorem fourModel_e_two (δ : R) :
    fourModel δ (TemperleyLieb.e R δ 4 ⟨2, by norm_num⟩) = capMat δ := by
  simp [fourModel, TemperleyLieb.e, RingQuot.liftAlgHom_mkAlgHom_apply]

/-- The model of `TL_4` sends `f_2 = e_1 e_3` to `[[δ, 1], [0, 0]]²`. -/
theorem fourModel_f (δ : R) :
    fourModel δ (TemperleyLieb.e R δ 4 ⟨0, by norm_num⟩ *
      TemperleyLieb.e R δ 4 ⟨2, by norm_num⟩) = capMat δ * capMat δ := by
  rw [map_mul, fourModel_e_zero, fourModel_e_two]

/-- The model of `TL_4` sends `e_2 f_2` to `[[0, 0], [1, δ]] [[δ, 1], [0, 0]]²`. -/
theorem fourModel_e_f (δ : R) :
    fourModel δ (TemperleyLieb.e R δ 4 ⟨1, by norm_num⟩ *
      (TemperleyLieb.e R δ 4 ⟨0, by norm_num⟩ * TemperleyLieb.e R δ 4 ⟨2, by norm_num⟩)) =
      cupMat δ * (capMat δ * capMat δ) := by
  rw [map_mul, fourModel_e_one, fourModel_f]

/-- In `TL_4(δ)`, every `x f_2` lies in the span of `f_2 = e_1 e_3` and `e_2 f_2`. -/
theorem mul_f_mem_span_four (δ : R) (x : TemperleyLieb R δ 4) :
    x * (TemperleyLieb.e R δ 4 ⟨0, by norm_num⟩ * TemperleyLieb.e R δ 4 ⟨2, by norm_num⟩) ∈
      Submodule.span R
        {TemperleyLieb.e R δ 4 ⟨0, by norm_num⟩ * TemperleyLieb.e R δ 4 ⟨2, by norm_num⟩,
          TemperleyLieb.e R δ 4 ⟨1, by norm_num⟩ *
            (TemperleyLieb.e R δ 4 ⟨0, by norm_num⟩ * TemperleyLieb.e R δ 4 ⟨2, by norm_num⟩)} := by
  have hc02 : TemperleyLieb.e R δ 4 ⟨0, by norm_num⟩ * TemperleyLieb.e R δ 4 ⟨2, by norm_num⟩ =
      TemperleyLieb.e R δ 4 ⟨2, by norm_num⟩ * TemperleyLieb.e R δ 4 ⟨0, by norm_num⟩ :=
    e_mul_e_comm δ 4 _ _ (by simp)
  set W := Submodule.span R
    {TemperleyLieb.e R δ 4 ⟨0, by norm_num⟩ * TemperleyLieb.e R δ 4 ⟨2, by norm_num⟩,
      TemperleyLieb.e R δ 4 ⟨1, by norm_num⟩ *
        (TemperleyLieb.e R δ 4 ⟨0, by norm_num⟩ * TemperleyLieb.e R δ 4 ⟨2, by norm_num⟩)}
    with hW
  have h0 : TemperleyLieb.e R δ 4 ⟨0, by norm_num⟩ * TemperleyLieb.e R δ 4 ⟨2, by norm_num⟩ ∈ W :=
    Submodule.subset_span (by simp)
  have h1 : TemperleyLieb.e R δ 4 ⟨1, by norm_num⟩ *
      (TemperleyLieb.e R δ 4 ⟨0, by norm_num⟩ * TemperleyLieb.e R δ 4 ⟨2, by norm_num⟩) ∈ W :=
    Submodule.subset_span (by simp)
  suffices h : ∀ w ∈ W, x * w ∈ W from h _ h0
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R (TemperleyLieb.Rel R δ 4) x
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    intro w hw
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact W.smul_mem r hw
  | grade1 i =>
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      have hi : i = ⟨0, by norm_num⟩ ∨ i = ⟨1, by norm_num⟩ ∨ i = ⟨2, by norm_num⟩ := by
        obtain ⟨k, hk⟩ := i
        rcases k with _ | _ | _ | k
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · omega
      rcases hw with rfl | rfl <;> rcases hi with rfl | rfl | rfl
      · show TemperleyLieb.e R δ 4 _ * _ ∈ W
        rw [← mul_assoc, e_mul_self, smul_mul_assoc]
        exact W.smul_mem δ h0
      · exact h1
      · show TemperleyLieb.e R δ 4 _ * _ ∈ W
        rw [← mul_assoc, ← hc02, mul_assoc, e_mul_self, mul_smul_comm]
        exact W.smul_mem δ h0
      · show TemperleyLieb.e R δ 4 _ * _ ∈ W
        rw [← mul_assoc, ← mul_assoc, e_mul_e_mul_e δ 4 _ _ (Or.inl rfl)]
        exact h0
      · show TemperleyLieb.e R δ 4 _ * _ ∈ W
        rw [← mul_assoc, e_mul_self, smul_mul_assoc]
        exact W.smul_mem δ h1
      · show TemperleyLieb.e R δ 4 _ * _ ∈ W
        rw [hc02, ← mul_assoc, ← mul_assoc, e_mul_e_mul_e δ 4 _ _ (Or.inr rfl), ← hc02]
        exact h0
    | zero => rw [mul_zero]; exact W.zero_mem
    | add u v _ _ hu hv => rw [mul_add]; exact W.add_mem hu hv
    | smul r u _ hu => rw [mul_smul_comm]; exact W.smul_mem r hu
  | mul a b ha hb =>
    intro w hw
    rw [map_mul, mul_assoc]
    exact ha _ (hb _ hw)
  | add a b ha hb =>
    intro w hw
    rw [map_add, add_mul]
    exact W.add_mem (ha _ hw) (hb _ hw)

/-- `V^4_0(δ)` is free of rank two on `[1]`, `[e_2]` (the two cup diagrams `∪∪` and the nested
pair) over a domain with `δ ≠ 0`: `(a, b) ↦ a [1] + b [e_2]` is a bijection `R² → V^4_0(δ)`.
Catalogue: qt-def-standard-cell-module-of-the-temperley-lieb-algebra. -/
theorem standardModule_four_two_bijective [IsDomain R] (δ : R) (hδ : δ ≠ 0) :
    Function.Bijective fun p : R × R =>
      p.1 • (Submodule.Quotient.mk 1 : TemperleyLieb.StandardModule R δ 4 2) +
        p.2 • (Submodule.Quotient.mk (TemperleyLieb.e R δ 4 ⟨1, by norm_num⟩) :
          TemperleyLieb.StandardModule R δ 4 2) := by
  constructor
  · intro p q hpq
    have h : (Submodule.Quotient.mk (p.1 • 1 + p.2 • TemperleyLieb.e R δ 4 ⟨1, by norm_num⟩) :
          TemperleyLieb.StandardModule R δ 4 2) =
        Submodule.Quotient.mk (q.1 • 1 + q.2 • TemperleyLieb.e R δ 4 ⟨1, by norm_num⟩) := by
      rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul,
        Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul]
      exact hpq
    rw [Submodule.Quotient.eq, mem_standardIdeal_four_two, sub_mul, add_mul, add_mul,
      smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, one_mul, sub_eq_zero] at h
    have hm := congrArg (fourModel δ) h
    rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul, fourModel_e_f,
      fourModel_f] at hm
    have h01 := congrFun (congrFun hm 0) 1
    have h11 := congrFun (congrFun hm 1) 1
    simp [capMat, cupMat, hδ] at h01 h11
    exact Prod.ext h01 h11
  · intro v
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    obtain ⟨c, d, hcd⟩ := Submodule.mem_span_pair.1 (mul_f_mem_span_four δ x)
    refine ⟨(c, d), ?_⟩
    show c • Submodule.Quotient.mk 1 + d • Submodule.Quotient.mk _ = Submodule.Quotient.mk x
    rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add,
      Submodule.Quotient.eq, mem_standardIdeal_four_two, sub_mul, add_mul, smul_mul_assoc,
      smul_mul_assoc, one_mul, hcd, sub_self]

/-- Part of the action of `TL_4(δ)` on `V^4_0(δ)`, for every `R` and `δ`: `e_1` and `e_3` act on
`[1]` by the loop value, and both send `[e_2]` back to `[1]`.
Catalogue: qt-def-standard-cell-module-of-the-temperley-lieb-algebra. -/
theorem e_smul_standardModule_four_two (δ : R) :
    TemperleyLieb.e R δ 4 ⟨0, by norm_num⟩ •
        (Submodule.Quotient.mk 1 : TemperleyLieb.StandardModule R δ 4 2) =
      δ • (Submodule.Quotient.mk 1 : TemperleyLieb.StandardModule R δ 4 2) ∧
    TemperleyLieb.e R δ 4 ⟨2, by norm_num⟩ •
        (Submodule.Quotient.mk 1 : TemperleyLieb.StandardModule R δ 4 2) =
      δ • (Submodule.Quotient.mk 1 : TemperleyLieb.StandardModule R δ 4 2) ∧
    TemperleyLieb.e R δ 4 ⟨0, by norm_num⟩ •
        (Submodule.Quotient.mk (TemperleyLieb.e R δ 4 ⟨1, by norm_num⟩) :
          TemperleyLieb.StandardModule R δ 4 2) =
      (Submodule.Quotient.mk 1 : TemperleyLieb.StandardModule R δ 4 2) ∧
    TemperleyLieb.e R δ 4 ⟨2, by norm_num⟩ •
        (Submodule.Quotient.mk (TemperleyLieb.e R δ 4 ⟨1, by norm_num⟩) :
          TemperleyLieb.StandardModule R δ 4 2) =
      (Submodule.Quotient.mk 1 : TemperleyLieb.StandardModule R δ 4 2) := by
  have hc02 : TemperleyLieb.e R δ 4 ⟨0, by norm_num⟩ * TemperleyLieb.e R δ 4 ⟨2, by norm_num⟩ =
      TemperleyLieb.e R δ 4 ⟨2, by norm_num⟩ * TemperleyLieb.e R δ 4 ⟨0, by norm_num⟩ :=
    e_mul_e_comm δ 4 _ _ (by simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
      Submodule.Quotient.eq, mem_standardIdeal_four_two, sub_mul, smul_mul_assoc, one_mul,
      ← mul_assoc, e_mul_self, smul_mul_assoc, sub_self]
  · rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
      Submodule.Quotient.eq, mem_standardIdeal_four_two, sub_mul, smul_mul_assoc, one_mul,
      ← mul_assoc, ← hc02, mul_assoc, e_mul_self, mul_smul_comm, sub_self]
  · rw [← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.eq,
      mem_standardIdeal_four_two, sub_mul, one_mul, ← mul_assoc,
      e_mul_e_mul_e δ 4 _ _ (Or.inl rfl), sub_self]
  · rw [← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.eq,
      mem_standardIdeal_four_two, sub_mul, one_mul, hc02, ← mul_assoc,
      e_mul_e_mul_e δ 4 _ _ (Or.inr rfl), sub_self]

/-- Non-degeneracy: over `ℤ` with `δ = 2`, `[1] ≠ [e_2]` in `V^4_0`.
Catalogue: qt-def-standard-cell-module-of-the-temperley-lieb-algebra. -/
theorem standardModule_four_two_ne :
    (Submodule.Quotient.mk 1 : TemperleyLieb.StandardModule ℤ 2 4 2) ≠
      Submodule.Quotient.mk (TemperleyLieb.e ℤ 2 4 ⟨1, by norm_num⟩) := by
  intro h
  rw [Submodule.Quotient.eq, mem_standardIdeal_four_two, sub_mul, one_mul, sub_eq_zero] at h
  have hm := congrFun (congrFun (congrArg (fourModel (2 : ℤ)) h) 0) 1
  rw [fourModel_e_f, fourModel_f] at hm
  simp [capMat, cupMat] at hm

end BraidRepresentationCellExample
