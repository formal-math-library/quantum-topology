import Canon.RepresentationTheory.QuantumGroup.Habiro.PCompletion
import Canon.RepresentationTheory.QuantumGroup.Habiro.PSubmodule.Sanity
import Canon.Lemmas.QuantumSl2.HabiroPSeparated

noncomputable section

open Polynomial

namespace QuantumSl2

variable {𝕜 : Type*} [Field 𝕜]

/-- The elements of the subalgebra `P` are those of the submodule `P` of the source. -/
theorem mem_pSubalgebra (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) (p : 𝕜[X]) :
    p ∈ pSubalgebra v hv ↔ p ∈ pSubmodule v :=
  Iff.rfl

/-- The source's setting is covered: in `ℚ(v)` the variable `v` is not a root of unity, and `P`
is a subalgebra containing `P̃_1'` and its square. -/
theorem habiroPTilde_one_sq_mem_pSubalgebra_ratFunc :
    habiroPTilde ratFuncUnit 1 ^ 2 ∈ pSubalgebra ratFuncUnit ratFuncUnit_not_isOfFinOrder :=
  Subalgebra.pow_mem _ ((mem_pSubalgebra _ _ _).2 (Submodule.subset_span ⟨1, rfl⟩)) 2

/-- An element of `P` is in the ideal `P_k` exactly when it is in the span of the `P̃_n'` with
`n ≥ k`. -/
theorem mem_pIdeal {v : 𝕜ˣ} {hv : ¬IsOfFinOrder v} {k : ℕ} {x : pSubalgebra v hv} :
    x ∈ pIdeal v hv k ↔ (x : 𝕜[X]) ∈ pFiltration v k :=
  Iff.rfl

/-- The ideal `P_0` is all of `P`. -/
theorem pIdeal_zero (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) : pIdeal v hv 0 = ⊤ :=
  (Ideal.eq_top_iff_one _).2 (mem_pIdeal.2 (by
    rw [pFiltration_zero]
    exact one_mem_pSubmodule v))

/-- The ideal `P_1` is proper: `1 ∉ P_1`. -/
theorem pIdeal_one_ne_top (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) : pIdeal v hv 1 ≠ ⊤ := fun h =>
  one_not_mem_pFiltration_one v (mem_pIdeal.1 ((Ideal.eq_top_iff_one _).1 h))

/-- `P/P_0` is the zero ring. -/
theorem pQuotient_zero_subsingleton (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) :
    Subsingleton (pQuotient v hv 0) :=
  Ideal.Quotient.subsingleton_iff.2 (pIdeal_zero v hv)

/-- `P/P_1` is not the zero ring. -/
theorem pQuotient_one_nontrivial (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) :
    Nontrivial (pQuotient v hv 1) :=
  Ideal.Quotient.nontrivial_iff.2 (pIdeal_one_ne_top v hv)

/-- Two elements of `P` have the same class in `P/P_k` exactly when their difference is in
`P_k`. -/
theorem mk_eq_mk_iff (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) (k : ℕ) (x y : pSubalgebra v hv) :
    (Ideal.Quotient.mk (pIdeal v hv k) x = Ideal.Quotient.mk (pIdeal v hv k) y) ↔
      (x : 𝕜[X]) - y ∈ pFiltration v k := by
  rw [Ideal.Quotient.eq]
  rfl

/-- The operations of `P/P_k` are induced from those of `P`: the product of the classes of two
polynomials of `P` is the class of their product. -/
theorem mk_mul_mk (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) (k : ℕ) {p r : 𝕜[X]} (hp : p ∈ pSubmodule v)
    (hr : r ∈ pSubmodule v) :
    (Ideal.Quotient.mk (pIdeal v hv k) ⟨p, hp⟩ * Ideal.Quotient.mk (pIdeal v hv k) ⟨r, hr⟩ :
        pQuotient v hv k) =
      Ideal.Quotient.mk (pIdeal v hv k) ⟨p * r, mul_mem_pSubmodule v hv hp hr⟩ :=
  rfl

/-- The scalars `ℤ[q, q⁻¹]` act on `P/P_k` through `P`: `c · [x] = [c x]`. -/
theorem smul_mk (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) (k : ℕ) (c : qLaurentSubalgebra v)
    (x : pSubalgebra v hv) :
    (c • Ideal.Quotient.mk (pIdeal v hv k) x : pQuotient v hv k) =
      Ideal.Quotient.mk (pIdeal v hv k) (c • x) :=
  rfl

/-- The class of `P̃_1'` in `P/P_1` is `0`. -/
theorem mk_habiroPTilde_one_eq_zero (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) :
    (Ideal.Quotient.mk (pIdeal v hv 1)
      ⟨habiroPTilde v 1, Submodule.subset_span ⟨1, rfl⟩⟩ : pQuotient v hv 1) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (mem_pIdeal.2 (Submodule.subset_span ⟨1, Set.self_mem_Ici, rfl⟩))

/-- The class of `P̃_1'` in `P/P_2` is not `0`: a nonzero polynomial of degree at most `1` is not
in `P_2`, whose elements vanish at the two points `v + v⁻¹` and `v³ + v⁻³`. -/
theorem mk_habiroPTilde_one_ne_zero (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) :
    (Ideal.Quotient.mk (pIdeal v hv 2)
      ⟨habiroPTilde v 1, Submodule.subset_span ⟨1, rfl⟩⟩ : pQuotient v hv 2) ≠ 0 := by
  intro h
  have h1 := Ideal.Quotient.eq_zero_iff_mem.1 h
  rw [mem_pIdeal] at h1
  exact habiroPTilde_ne_zero v hv 1 (eq_zero_of_mem_pFiltration_of_natDegree_lt v hv h1
    (lt_of_le_of_lt (natDegree_habiroPTilde_le v 1) one_lt_two))

/-- The multiplication of `P/P_2`, by the source's formula (8.1): the square of the class of `P̃_1'`
is `(q - q⁻¹)` times that class, the term `(1 + q) P̃_2'` of the product lying in `P_2`. -/
theorem mk_habiroPTilde_one_mul_self (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) :
    Ideal.Quotient.mk (pIdeal v hv 2) ⟨habiroPTilde v 1, Submodule.subset_span ⟨1, rfl⟩⟩ *
        Ideal.Quotient.mk (pIdeal v hv 2) ⟨habiroPTilde v 1, Submodule.subset_span ⟨1, rfl⟩⟩ =
      (⟨(v : 𝕜) ^ 2 - ((v : 𝕜) ^ 2)⁻¹, sub_mem (q_mem_qLaurentSubalgebra v)
        (qInv_mem_qLaurentSubalgebra v)⟩ : qLaurentSubalgebra v) •
        Ideal.Quotient.mk (pIdeal v hv 2)
          ⟨habiroPTilde v 1, Submodule.subset_span ⟨1, rfl⟩⟩ := by
  rw [← map_mul, smul_mk, Ideal.Quotient.eq, mem_pIdeal]
  have h := habiroPTilde_one_mul_self v (val_pow_ne_one v hv two_ne_zero)
    (val_pow_ne_one v hv four_ne_zero)
  have hc : (1 : 𝕜) + (v : 𝕜) ^ 2 ∈ qLaurentSubalgebra v :=
    add_mem (one_mem _) (q_mem_qLaurentSubalgebra v)
  have e : habiroPTilde v 1 * habiroPTilde v 1 -
      C ((v : 𝕜) ^ 2 - ((v : 𝕜) ^ 2)⁻¹) * habiroPTilde v 1 =
      (⟨_, hc⟩ : qLaurentSubalgebra v) • habiroPTilde v 2 := by
    rw [h, Subalgebra.smul_def, smul_eq_C_mul, add_sub_cancel_right]
  show habiroPTilde v 1 * habiroPTilde v 1 -
    ((v : 𝕜) ^ 2 - ((v : 𝕜) ^ 2)⁻¹) • habiroPTilde v 1 ∈ pFiltration v 2
  rw [smul_eq_C_mul, e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, Set.self_mem_Ici, rfl⟩)

/-- Every element of `P` differs from a constant of `ℤ[q, q⁻¹]` by an element of `P_1`. -/
theorem exists_sub_C_mem_pFiltration_one (v : 𝕜ˣ) {p : 𝕜[X]} (hp : p ∈ pSubmodule v) :
    ∃ c : qLaurentSubalgebra v, p - C (c : 𝕜) ∈ pFiltration v 1 := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    rcases n with _ | n
    · exact ⟨1, by rw [habiroPTilde_zero, OneMemClass.coe_one, C_1, sub_self]; exact zero_mem _⟩
    · exact ⟨0, by
        rw [ZeroMemClass.coe_zero, C_0, sub_zero]
        exact Submodule.subset_span ⟨n + 1, Set.mem_Ici.2 (Nat.succ_pos n), rfl⟩⟩
  | zero => exact ⟨0, by rw [ZeroMemClass.coe_zero, C_0, sub_zero]; exact zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    exact ⟨c + d, by
      rw [AddMemClass.coe_add, C_add, add_sub_add_comm]
      exact add_mem hc hd⟩
  | smul a x _ hx =>
    obtain ⟨c, hc⟩ := hx
    refine ⟨a * c, ?_⟩
    have h := Submodule.smul_mem _ a hc
    rwa [smul_sub, Subalgebra.smul_def a (C (c : 𝕜)), smul_eq_C_mul, ← C_mul] at h

/-- `P/P_1` is `ℤ[q, q⁻¹]`: the structure map `ℤ[q, q⁻¹] → P/P_1` is bijective. -/
theorem algebraMap_pQuotient_one_bijective (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) :
    Function.Bijective (algebraMap (qLaurentSubalgebra v) (pQuotient v hv 1)) := by
  constructor
  · intro c d h
    have h1 : (algebraMap (qLaurentSubalgebra v) (pSubalgebra v hv) c : 𝕜[X]) -
        algebraMap (qLaurentSubalgebra v) (pSubalgebra v hv) d ∈ pFiltration v 1 :=
      (mk_eq_mk_iff v hv 1 _ _).1 h
    have h2 := eval_eq_zero_of_mem_pFiltration v le_rfl h1
    rw [eval_sub, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap] at h2
    change eval _ (C (c : 𝕜)) - eval _ (C (d : 𝕜)) = 0 at h2
    rw [eval_C, eval_C, sub_eq_zero] at h2
    exact Subtype.ext h2
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨c, hc⟩ := exists_sub_C_mem_pFiltration_one v x.2
    refine ⟨c, ((mk_eq_mk_iff v hv 1 _ _).2 ?_).symm⟩
    rw [Subalgebra.coe_algebraMap]
    exact hc

/-- Every `x ∈ P` gives the constant family `(x mod P_k)_k ∈ P̂`. -/
theorem mk_mem_pCompletion (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) (x : pSubalgebra v hv) :
    (fun k => Ideal.Quotient.mk (pIdeal v hv k) x) ∈ pCompletion v hv :=
  fun _ _ _ => rfl

/-- The source's remark that `P` may be regarded as a subalgebra of `P̂`, the intersection of the
`P_k` being `0`: two elements of `P` with the same constant family in `P̂` are equal. -/
theorem mk_family_injective (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) (x y : pSubalgebra v hv)
    (h : (fun k => (Ideal.Quotient.mk (pIdeal v hv k) x : pQuotient v hv k)) =
      fun k => Ideal.Quotient.mk (pIdeal v hv k) y) : x = y := by
  have hk := (mk_eq_mk_iff v hv (((x : 𝕜[X]) - y).natDegree + 1) x y).1 (congrFun h _)
  exact Subtype.ext (sub_eq_zero.1
    (eq_zero_of_mem_pFiltration_of_natDegree_lt v hv hk (Nat.lt_succ_self _)))

/-- The multiplication of `P̂` extends that of `P`: the product of the constant families of `x` and
`y` is the constant family of `x y`. -/
theorem mk_family_mul (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) (x y : pSubalgebra v hv) :
    ((fun k => (Ideal.Quotient.mk (pIdeal v hv k) x : pQuotient v hv k)) *
        fun k => Ideal.Quotient.mk (pIdeal v hv k) y) =
      fun k => Ideal.Quotient.mk (pIdeal v hv k) (x * y) :=
  rfl

/-- Every series `Σ_n a_n` with `a_n ∈ P_n` has a sum in `P̂`: the classes in the `P/P_k` of its
partial sums `Σ_{n<k} a_n` are compatible. -/
theorem partialSums_mem_pCompletion (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) (a : ℕ → pSubalgebra v hv)
    (ha : ∀ n, a n ∈ pIdeal v hv n) :
    (fun k => Ideal.Quotient.mk (pIdeal v hv k) (∑ n ∈ Finset.range k, a n)) ∈
      pCompletion v hv := by
  intro j k h
  refine (Ideal.Quotient.eq).2 ?_
  rw [← Finset.sum_range_add_sum_Ico _ h, add_sub_cancel_left]
  exact Ideal.sum_mem _ fun n hn => pIdeal_antitone v hv (Finset.mem_Ico.1 hn).1 (ha n)

/-- The completion is strictly larger than `P`: the sum `Σ_n P̃_n'` in `P̂`, given by the classes
of the partial sums, is not the constant family of any `x ∈ P`. -/
theorem partialSums_habiroPTilde_ne_mk (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) (x : pSubalgebra v hv) :
    (fun k => (Ideal.Quotient.mk (pIdeal v hv k) (∑ n ∈ Finset.range k,
      (⟨habiroPTilde v n, Submodule.subset_span ⟨n, rfl⟩⟩ : pSubalgebra v hv)) :
        pQuotient v hv k)) ≠
      fun k => Ideal.Quotient.mk (pIdeal v hv k) x := by
  intro h
  have hdeg : ∀ k, (x : 𝕜[X]).natDegree < k →
      (∑ n ∈ Finset.range k, habiroPTilde v n) = x := by
    intro k hk
    have hm := (mk_eq_mk_iff v hv k _ x).1 (congrFun h k)
    rw [AddSubmonoidClass.coe_finsetSum] at hm
    refine sub_eq_zero.1 (eq_zero_of_mem_pFiltration_of_natDegree_lt v hv hm ?_)
    refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ hk)
    refine lt_of_le_of_lt (natDegree_sum_le _ _) ?_
    rcases k with _ | k
    · exact absurd hk (Nat.not_lt_zero _)
    · refine Nat.lt_succ_of_le (Finset.sup_le fun n hn => ?_)
      exact (natDegree_habiroPTilde_le v n).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))
  have h1 := hdeg _ (Nat.lt_succ_self _)
  have h2 := hdeg _ (Nat.lt_succ_of_lt (Nat.lt_succ_self _))
  rw [Finset.sum_range_succ, h1, add_eq_left] at h2
  exact habiroPTilde_ne_zero v hv _ h2

/-- The family that is the class of `1` in `P/P_2` and `0` elsewhere is not in `P̂`: it is not
compatible, since `1 ∉ P_1`. -/
theorem single_not_mem_pCompletion (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) :
    (Pi.single 2 (1 : pQuotient v hv 2) : ∀ k, pQuotient v hv k) ∉ pCompletion v hv := by
  intro h
  have h12 := h 1 2 (by norm_num)
  rw [Pi.single_eq_same, Pi.single_eq_of_ne (by norm_num), map_one] at h12
  have := pQuotient_one_nontrivial v hv
  exact one_ne_zero h12

/-- The projections `P̂ → P/P_k` are compatible with the projections `P/P_k → P/P_j`, `j ≤ k`:
the image of `x_k` in `P/P_j` is `x_j`. -/
theorem pCompletion_factor_apply (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) (x : pCompletion v hv)
    {j k : ℕ} (h : j ≤ k) :
    Ideal.Quotient.factorₐ (qLaurentSubalgebra v) (pIdeal_antitone v hv h) (x.1 k) = x.1 j :=
  x.2 j k h

/-- `P̂` is the inverse limit of the algebras `P/P_k`: every family of algebra maps `A → P/P_k`
compatible with the projections `P/P_k → P/P_j` factors through a unique algebra map
`A → P̂`. -/
theorem pCompletion_existsUnique_lift (v : 𝕜ˣ) (hv : ¬IsOfFinOrder v) {A : Type*} [Semiring A]
    [Algebra (qLaurentSubalgebra v) A] (f : ∀ k, A →ₐ[qLaurentSubalgebra v] pQuotient v hv k)
    (hf : ∀ j k : ℕ, ∀ h : j ≤ k, ∀ a : A,
      Ideal.Quotient.factorₐ (qLaurentSubalgebra v) (pIdeal_antitone v hv h) (f k a) = f j a) :
    ∃! g : A →ₐ[qLaurentSubalgebra v] pCompletion v hv, ∀ k a, (g a).1 k = f k a := by
  refine ⟨AlgHom.codRestrict (AlgHom.pi f) (pCompletion v hv) fun a j k h => hf j k h a,
    fun k a => rfl, fun g hg => AlgHom.ext fun a => Subtype.ext (funext fun k => ?_)⟩
  exact hg k a

/-- The source's setting is covered: for `ℚ(v)` with its variable, `P̂` is not the zero ring. -/
theorem pCompletion_ratFunc_one_ne_zero :
    (1 : pCompletion ratFuncUnit ratFuncUnit_not_isOfFinOrder) ≠ 0 := by
  intro h
  have h1 := congrFun (congrArg Subtype.val h) 1
  have := pQuotient_one_nontrivial ratFuncUnit ratFuncUnit_not_isOfFinOrder
  exact one_ne_zero h1

end QuantumSl2

end
