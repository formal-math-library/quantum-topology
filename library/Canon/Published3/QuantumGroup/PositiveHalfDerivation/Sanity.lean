/-
Tests for the weight spaces and the skew derivations of the positive half of a quantum group.
-/
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Set.List
import Canon.Published3.QuantumGroup.PositiveHalfDerivation
import Canon.Published3.QuantumGroup.PositiveHalfSymmetry.Sanity
import Canon.Lemmas.QuantumGroup.LusztigSerre
import Canon.Lemmas.QuantumGroup.HadicWeightRepInverse

/-!
# Tests for the weight spaces and the skew derivations of the positive half

* The weight spaces grade the algebra: it is their direct sum.  The torus acts on them by
  characters, and they are its common eigenspaces if these characters are different.
* The skew derivations `_i r` and `r_i` have the stated values on the generators, satisfy the
  stated Leibniz rules, are exchanged by `σ`, and give the commutators with the `F_i` in the quantum
  group.  With one index, over `ℚ` at `q = 2`, they send `θ²` to `5 θ`.
* Over `ℚ(q)` the weight spaces and the skew derivations give those of Lusztig's algebra `f`.
-/

noncomputable section

namespace Published3.QuantumGroup.PositiveHalfDerivationSanity

open _root_.QuantumGroup PositiveHalf PositiveHalfSymmetrySanity

variable {I Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] (q : kˣ) (C : CartanDatum I)

/-- The words in the generators span the positive half. -/
theorem span_word :
    Submodule.span k (Set.range fun w : List I => (w.map (theta k q C)).prod) = ⊤ := by
  have h : Algebra.adjoin k (Set.range (theta k q C)) = ⊤ := Uq.adjoin_range_serreGen k q C
  rw [← Algebra.toSubmodule_eq_top, Algebra.adjoin_eq_span] at h
  refine top_unique (h.ge.trans (Submodule.span_mono fun x hx => ?_))
  obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hx
  obtain ⟨w, rfl⟩ : l ∈ Set.range (List.map (theta k q C)) := by rwa [Set.range_list_map]
  exact ⟨w, rfl⟩

/-! ### Weight spaces -/

/-- Example: a word in the generators has the sum of its letters as weight. -/
theorem word_mem_weightSpace (w : List I) :
    (w.map (theta k q C)).prod ∈ weightSpace k q C (w.map fun i => Finsupp.single i 1).sum :=
  Submodule.subset_span ⟨w, rfl, rfl⟩

/-- Example: the generator `θ_i` has weight `α_i`. -/
theorem theta_mem_weightSpace (i : I) :
    theta k q C i ∈ weightSpace k q C (Finsupp.single i 1) := by
  simpa using word_mem_weightSpace q C [i]

/-- Property: weights add in products. -/
theorem mul_mem_weightSpace {μ ν : I →₀ ℕ} {x y : PositiveHalf k q C}
    (hx : x ∈ weightSpace k q C μ) (hy : y ∈ weightSpace k q C ν) :
    x * y ∈ weightSpace k q C (μ + ν) := by
  have h : weightSpace k q C μ * weightSpace k q C ν ≤ weightSpace k q C (μ + ν) := by
    rw [weightSpace, weightSpace, Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨w, rfl, rfl⟩, _, ⟨w', rfl, rfl⟩, rfl⟩
    exact ⟨w ++ w', by simp, by simp⟩
  exact h (Submodule.mul_mem_mul hx hy)

/-- The algebra map `θ_i ↦ X^{α_i} θ_i` to the polynomials in `X^ν` over the positive half: it
sends `x` of weight `ν` to `X^ν x`. -/
def gradingHom : PositiveHalf k q C →ₐ[k] AddMonoidAlgebra (PositiveHalf k q C) (I →₀ ℕ) :=
  lift k q C (fun i => AddMonoidAlgebra.single (Finsupp.single i 1) (theta k q C i))
    fun i j hij => by
      have e : ∀ i : I, (AddMonoidAlgebra.single (Finsupp.single i 1) (theta k q C i) :
          AddMonoidAlgebra (PositiveHalf k q C) (I →₀ ℕ)) =
          (AddMonoidAlgebra.singleZeroAlgHom : PositiveHalf k q C →ₐ[k] _) (theta k q C i) *
            AddMonoidAlgebra.single (Finsupp.single i 1) 1 := fun i => by
        simp [AddMonoidAlgebra.single_mul_single]
      rw [e, e]
      refine qSerre_mul_right_eq_zero (a := 1) (b := 1) _ _ ?_ ?_ ?_ ?_ ?_
      · simp [AddMonoidAlgebra.single_mul_single]
      · simp [AddMonoidAlgebra.single_mul_single]
      · simp [AddMonoidAlgebra.single_mul_single]
      · simp [AddMonoidAlgebra.single_mul_single, add_comm]
      · rw [← map_qSerre, qSerre_theta k q hij, map_zero]

theorem gradingHom_of_mem {ν : I →₀ ℕ} {x : PositiveHalf k q C} (hx : x ∈ weightSpace k q C ν) :
    gradingHom q C x = AddMonoidAlgebra.single ν x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl, rfl⟩ := hx
    induction w with
    | nil => simp [AddMonoidAlgebra.one_def]
    | cons i w ih =>
      rw [List.map_cons, List.prod_cons, map_mul, ih, gradingHom, lift_theta,
        AddMonoidAlgebra.single_mul_single, List.map_cons, List.sum_cons]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, AddMonoidAlgebra.single_add]
  | smul c x _ hx => rw [map_smul, hx, AddMonoidAlgebra.smul_single]

/-- Property: the positive half is the direct sum of its weight spaces. -/
theorem isInternal_weightSpace [DecidableEq I] :
    DirectSum.IsInternal (weightSpace k q C) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun ν => ?_) ?_
  · let p : PositiveHalf k q C →ₗ[k] PositiveHalf k q C :=
      { toFun x := (gradingHom q C x).coeff ν
        map_add' x y := by simp
        map_smul' c x := by simp }
    have h0 : (⨆ μ, ⨆ (_ : μ ≠ ν), weightSpace k q C μ) ≤ LinearMap.ker p := by
      refine iSup₂_le fun μ hμ x hx => ?_
      change (gradingHom q C x).coeff ν = 0
      rw [gradingHom_of_mem q C hx]
      exact Finsupp.single_eq_of_ne hμ.symm
    refine Submodule.disjoint_def.mpr fun x hx hx' => ?_
    have h1 : (gradingHom q C x).coeff ν = 0 := h0 hx'
    rw [gradingHom_of_mem q C hx] at h1
    exact Finsupp.single_eq_same.symm.trans h1
  · refine top_unique ((span_word q C).ge.trans (Submodule.span_le.mpr ?_))
    rintro _ ⟨w, rfl⟩
    exact Submodule.mem_iSup_of_mem _ (word_mem_weightSpace q C w)

/-- Property: the torus acts on the elements of weight `ν` by the character `q ^ (μ, ν)`. -/
theorem torusAct_of_mem (R : LatticeDatum C Λ) (μ : Λ) {ν : I →₀ ℕ} {x : PositiveHalf k q C}
    (hx : x ∈ weightSpace k q C ν) :
    torusAct k q R μ x = ((q ^ (ν.sum fun i n => n * R.pairing i μ) : kˣ) : k) • x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl, rfl⟩ := hx
    induction w with
    | nil => simp
    | cons i w ih =>
      rw [List.map_cons, List.prod_cons, map_mul, ih, torusAct_theta, smul_mul_smul_comm,
        ← Units.val_mul, ← zpow_add, List.map_cons, List.sum_cons, Finsupp.sum_add_index',
        Finsupp.sum_single_index]
      · simp
      · simp
      · simp
      · intros; push_cast; ring
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul c x _ hx => rw [map_smul, hx, smul_comm]

/-- The component of weight `ν` of an element of the positive half. -/
def component (ν : I →₀ ℕ) : PositiveHalf k q C →ₗ[k] PositiveHalf k q C where
  toFun x := (gradingHom q C x).coeff ν
  map_add' x y := by simp
  map_smul' c x := by simp

/-- Property: if the characters `q ^ (·, ν)` of the torus are different, as they are for the weight
lattice and `q` no root of unity, the weight spaces are the spaces of common eigenvectors of the
torus. -/
theorem mem_weightSpace_iff (R : LatticeDatum C Λ)
    (hR : ∀ ν ν' : I →₀ ℕ, (∀ μ, q ^ (ν.sum fun i n => n * R.pairing i μ) =
      q ^ (ν'.sum fun i n => n * R.pairing i μ)) → ν = ν') (ν : I →₀ ℕ) (x : PositiveHalf k q C) :
    x ∈ weightSpace k q C ν ↔ ∀ μ, torusAct k q R μ x =
      ((q ^ (ν.sum fun i n => n * R.pairing i μ) : kˣ) : k) • x := by
  classical
  refine ⟨fun hx μ => torusAct_of_mem q C R μ hx, fun hx => ?_⟩
  have hw : ∀ (ν' : I →₀ ℕ) (w : List I), component q C ν' (w.map (theta k q C)).prod =
      if (w.map fun i => Finsupp.single i 1).sum = ν' then (w.map (theta k q C)).prod else 0 := by
    intro ν' w
    change (gradingHom q C _).coeff ν' = _
    rw [gradingHom_of_mem q C (word_mem_weightSpace q C w)]
    exact Finsupp.single_apply
  have h0 : ∀ ν', ν' ≠ ν → component q C ν' x = 0 := by
    intro ν' hν
    obtain ⟨μ, hμ⟩ : ∃ μ, q ^ (ν.sum fun i n => n * R.pairing i μ) ≠
        q ^ (ν'.sum fun i n => n * R.pairing i μ) := by
      by_contra! h
      exact hν (hR ν ν' h).symm
    have h1 : component q C ν' ∘ₗ (torusAct k q R μ).toLinearMap =
        ((q ^ (ν'.sum fun i n => n * R.pairing i μ) : kˣ) : k) • component q C ν' := by
      refine LinearMap.ext_on_range (span_word q C) fun w => ?_
      rw [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, LinearMap.smul_apply,
        torusAct_of_mem q C R μ (word_mem_weightSpace q C w), map_smul, hw]
      split_ifs with h
      · rw [h]
      · simp
    have h2 := DFunLike.congr_fun h1 x
    rw [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, LinearMap.smul_apply, hx μ, map_smul,
      ← sub_eq_zero, ← sub_smul] at h2
    exact (smul_eq_zero.mp h2).resolve_left fun h => hμ (Units.ext (sub_eq_zero.mp h))
  have hs : (Finsupp.lsum k fun _ : I →₀ ℕ => (LinearMap.id : PositiveHalf k q C →ₗ[k] _)) ∘ₗ
      (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap ∘ₗ (gradingHom q C).toLinearMap =
        LinearMap.id :=
    LinearMap.ext_on_range (span_word q C) fun w => by
      simp [gradingHom_of_mem q C (word_mem_weightSpace q C w)]
  have h3 : x = component q C ν x := by
    refine (DFunLike.congr_fun hs x).symm.trans ?_
    exact Finsupp.sum_eq_single ν (fun ν' _ hν => h0 ν' hν) fun _ => rfl
  have h4 : LinearMap.range (component q C ν) ≤ weightSpace k q C ν := by
    rw [LinearMap.range_eq_map, ← span_word q C, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    rw [hw]
    split_ifs with h
    · exact h ▸ word_mem_weightSpace q C w
    · exact Submodule.zero_mem _
  rw [h3]
  exact h4 ⟨x, rfl⟩

/-! ### The skew derivation `_i r` -/

/-- The entries of the matrix of `x` other than `_i r (x)`, for `x` of weight `μ`. -/
theorem derHom_apply (i : I) {μ : I →₀ ℕ} {x : PositiveHalf k q C} (hx : x ∈ weightSpace k q C μ) :
    derHom k q C i x 0 0 = ((q ^ (μ.sum fun j n => n * C.pairing i j) : kˣ) : k) • x ∧
      derHom k q C i x 1 0 = 0 ∧ derHom k q C i x 1 1 = x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl, rfl⟩ := hx
    induction w with
    | nil => simp
    | cons j w ih =>
      obtain ⟨h0, h1, h2⟩ := ih
      rw [List.map_cons, List.prod_cons, map_mul, List.map_cons, List.sum_cons,
        Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring),
        Finsupp.sum_single_index (by simp), Nat.cast_one, one_mul, zpow_add, Units.val_mul, derHom,
        lift_theta, ← derHom]
      simp [Matrix.mul_apply, Fin.sum_univ_two, h0, h1, h2, smul_smul, mul_comm]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx, smul_comm c]

open Classical in
/-- Value: `_i r (θ_j) = δ_ij`. -/
theorem der_theta (i j : I) : der k q C i (theta k q C j) = if j = i then 1 else 0 := by
  change derHom k q C i (theta k q C j) 0 1 = _
  rw [derHom, lift_theta]
  rfl

/-- Property: `_i r (x y) = _i r (x) y + q ^ (α_i, μ) x _i r (y)` for `x` of weight `μ`. -/
theorem der_mul (i : I) {μ : I →₀ ℕ} {x : PositiveHalf k q C} (hx : x ∈ weightSpace k q C μ)
    (y : PositiveHalf k q C) :
    der k q C i (x * y) = der k q C i x * y +
      ((q ^ (μ.sum fun j n => n * C.pairing i j) : kˣ) : k) • (x * der k q C i y) := by
  have hy : derHom k q C i y 1 1 = y :=
    DFunLike.congr_fun (LinearMap.ext_on_range (span_word q C)
      (f := Matrix.entryLinearMap k (PositiveHalf k q C) 1 1 ∘ₗ (derHom k q C i).toLinearMap)
      (g := LinearMap.id) fun w => (derHom_apply q C i (word_mem_weightSpace q C w)).2.2) y
  change derHom k q C i (x * y) 0 1 = derHom k q C i x 0 1 * y + _ • (x * derHom k q C i y 0 1)
  rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, (derHom_apply q C i hx).1, hy, smul_mul_assoc,
    add_comm]

/-- Property: `_i r` is the only linear map with these two properties. -/
theorem eq_der (i : I) (d : PositiveHalf k q C →ₗ[k] PositiveHalf k q C)
    (h1 : ∀ j, d (theta k q C j) = der k q C i (theta k q C j))
    (h2 : ∀ (μ : I →₀ ℕ), ∀ x ∈ weightSpace k q C μ, ∀ y, d (x * y) =
      d x * y + ((q ^ (μ.sum fun j n => n * C.pairing i j) : kˣ) : k) • (x * d y)) :
    d = der k q C i := by
  have h0 : ∀ d : PositiveHalf k q C →ₗ[k] PositiveHalf k q C, (∀ (μ : I →₀ ℕ),
      ∀ x ∈ weightSpace k q C μ, ∀ y, d (x * y) = d x * y +
        ((q ^ (μ.sum fun j n => n * C.pairing i j) : kˣ) : k) • (x * d y)) → d 1 = 0 := by
    intro d hd
    simpa using hd 0 1 (by simpa using word_mem_weightSpace q C []) 1
  refine LinearMap.ext_on_range (span_word q C) fun w => ?_
  induction w with
  | nil => exact (h0 d h2).trans (h0 _ fun μ x hx => der_mul q C i hx).symm
  | cons j w ih =>
    rw [List.map_cons, List.prod_cons, h2 _ _ (theta_mem_weightSpace q C j), h1, ih,
      der_mul q C i (theta_mem_weightSpace q C j)]

/-- Value: with one index, over `ℚ` at `q = 2`, the skew derivation sends `θ²` to `5 θ`. -/
theorem typeA_one_der :
    der ℚ (Units.mk0 2 two_ne_zero) (CartanDatum.typeA 1) 0 (theta _ _ _ 0 ^ 2) =
      (5 : ℚ) • theta _ _ _ 0 := by
  rw [pow_two, der_mul _ _ _ (theta_mem_weightSpace _ _ _), der_theta, if_pos rfl, one_mul, mul_one,
    Finsupp.sum_single_index (by simp), CartanDatum.pairing, CartanDatum.cartan_diag]
  have hd : ((CartanDatum.typeA 1).d 0 : ℤ) = 1 := rfl
  rw [hd]
  norm_num
  module

/-! ### The skew derivation `r_i` -/

theorem sigmaLinear_apply (x : PositiveHalf k q C) :
    sigmaLinear k q C x = (sigma k q C x).unop :=
  rfl

/-- Property: `σ` preserves weights. -/
theorem sigmaLinear_mem {ν : I →₀ ℕ} {x : PositiveHalf k q C} (hx : x ∈ weightSpace k q C ν) :
    sigmaLinear k q C x ∈ weightSpace k q C ν := by
  have h : (weightSpace k q C ν).map (sigmaLinear k q C) ≤ weightSpace k q C ν := by
    rw [weightSpace, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨w, rfl, rfl⟩, rfl⟩
    rw [sigmaLinear_apply, unop_sigma_word]
    exact Submodule.subset_span ⟨w.reverse, by rw [List.map_reverse, List.sum_reverse], rfl⟩
  exact h ⟨x, hx, rfl⟩

/-- Property: `σ ∘ r_i = _i r ∘ σ`. -/
theorem sigma_derRight (i : I) (x : PositiveHalf k q C) :
    (sigma k q C (derRight k q C i x)).unop = der k q C i (sigma k q C x).unop :=
  unop_sigma_unop_sigma q _

open Classical in
/-- Value: `r_i (θ_j) = δ_ij`. -/
theorem derRight_theta (i j : I) : derRight k q C i (theta k q C j) = if j = i then 1 else 0 := by
  change (sigma k q C (der k q C i (sigma k q C (theta k q C j)).unop)).unop = _
  rw [unop_sigma_theta, der_theta]
  split_ifs <;> simp

/-- Property: `r_i (x y) = q ^ (α_i, ν) r_i (x) y + x r_i (y)` for `y` of weight `ν`. -/
theorem derRight_mul (i : I) {ν : I →₀ ℕ} (x : PositiveHalf k q C) {y : PositiveHalf k q C}
    (hy : y ∈ weightSpace k q C ν) :
    derRight k q C i (x * y) =
      ((q ^ (ν.sum fun j n => n * C.pairing i j) : kˣ) : k) • (derRight k q C i x * y) +
        x * derRight k q C i y := by
  have h := der_mul q C i (sigmaLinear_mem q C hy) (sigma k q C x).unop
  refine (congrArg (fun z => (sigma k q C (der k q C i z)).unop) (unop_sigma_mul q x y)).trans ?_
  refine (congrArg (fun z => (sigma k q C z).unop) h).trans ?_
  rw [map_add, map_smul, MulOpposite.unop_add, MulOpposite.unop_smul, unop_sigma_mul,
    unop_sigma_mul, sigmaLinear_apply, unop_sigma_unop_sigma, unop_sigma_unop_sigma, add_comm]
  rfl

theorem der_one (i : I) : der k q C i 1 = 0 := by
  have h := der_mul q C i (μ := 0) (by simpa using word_mem_weightSpace q C []) 1
  rw [one_mul, one_mul, mul_one, left_eq_add, Finsupp.sum_zero_index, zpow_zero, Units.val_one,
    one_smul] at h
  exact h

theorem derRight_one (i : I) : derRight k q C i 1 = 0 := by
  have h := derRight_mul q C i (ν := 0) 1 (by simpa using word_mem_weightSpace q C [])
  rw [one_mul, one_mul, mul_one, right_eq_add, Finsupp.sum_zero_index, zpow_zero, Units.val_one,
    one_smul] at h
  exact h

/-! ### The commutator with `F_i` -/

/-- Link: in the quantum group with generators `E_i`, `F_i` and `K_μ` the skew derivations give the
commutators with the `F_i`: with `K_i = K_{α_i}` and `x ↦ x⁺` the embedding `θ_i ↦ E_i`,
`x⁺ F_i - F_i x⁺ = (q_i - q_i⁻¹)⁻¹ (r_i (x)⁺ K_i - K_i⁻¹ _i r (x)⁺)`. -/
theorem serreToE_commutator (R : LatticeDatum C Λ) (i : I) (x : PositiveHalf k q C) :
    Uq.serreToE k q R x * Uq.F k q R i - Uq.F k q R i * Uq.serreToE k q R x =
      (((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ))⁻¹ •
        (Uq.serreToE k q R (derRight k q C i x) * Uq.K k q R (R.root i) -
          Uq.K k q R (-R.root i) * Uq.serreToE k q R (der k q C i x)) := by
  let f : PositiveHalf k q C →ₐ[k] Uq k q R := Uq.serreToE k q R
  have hf : ∀ j, f (theta k q C j) = Uq.E k q R j := Uq.serreToE_serreGen k q R
  change f x * _ - _ * f x = _ • (f _ * _ - _ * f _)
  have hx : x ∈ Submodule.span k (Set.range fun w : List I => (w.map (theta k q C)).prod) :=
    (span_word q C).ge trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    induction w with
    | nil => simp [der_one, derRight_one]
    | cons j w ih =>
      have hw := word_mem_weightSpace q C w
      simp only [List.map_cons, List.prod_cons]
      beta_reduce at ih
      generalize (w.map (theta k q C)).prod = y at ih hw ⊢
      -- `K_i` and `y` commute up to a power of `q`, as do `K_i⁻¹` and `E_j`
      have hK : Uq.K k q R (R.root i) * f y = ((q ^ ((w.map fun i => Finsupp.single i 1).sum.sum
          fun j n => (n : ℕ) * C.pairing i j) : kˣ) : k) • (f y * Uq.K k q R (R.root i)) := by
        have h : f (torusAct k q R (R.root i) y) = _ * f y * _ := serreToE_torusAct q R (R.root i) y
        rw [torusAct_of_mem q C R _ hw, map_smul] at h
        have h' := congrArg (· * Uq.K k q R (R.root i)) h
        simp only [mul_assoc, Uq.K_neg_mul_K, mul_one, smul_mul_assoc, R.pairing_root] at h'
        exact h'.symm
      have hE : Uq.K k q R (-R.root i) * Uq.E k q R j =
          ((q ^ (-C.pairing i j) : kˣ) : k) • (Uq.E k q R j * Uq.K k q R (-R.root i)) := by
        rw [Uq.K_mul_E, map_neg, R.pairing_root]
        rfl
      have hKE : Uq.K k q R (-R.root i) * (((q ^ C.pairing i j : kˣ) : k) •
          (Uq.E k q R j * f (der k q C i y))) =
            Uq.E k q R j * (Uq.K k q R (-R.root i) * f (der k q C i y)) := by
        rw [mul_smul_comm, ← mul_assoc, hE, smul_mul_assoc, smul_smul, ← Units.val_mul, ← zpow_add,
          add_neg_cancel, zpow_zero, Units.val_one, one_smul, mul_assoc]
      rw [der_mul q C i (theta_mem_weightSpace q C j), derRight_mul q C i _ hw,
        Finsupp.sum_single_index (by simp), Nat.cast_one, one_mul, map_add, map_add, map_smul,
        map_smul, map_mul, map_mul, map_mul, map_mul, map_mul, hf, mul_add, hKE, add_mul,
        mul_assoc (Uq.E k q R j) (f _) (Uq.K k q R _)]
      have hE' : Uq.E k q R j * f y * Uq.F k q R i - Uq.F k q R i * (Uq.E k q R j * f y) =
          Uq.E k q R j * (f y * Uq.F k q R i - Uq.F k q R i * f y) +
            (Uq.E k q R j * Uq.F k q R i - Uq.F k q R i * Uq.E k q R j) * f y := by
        noncomm_ring
      rw [hE', ih]
      by_cases hj : j = i
      · subst hj
        rw [der_theta, derRight_theta, if_pos rfl, map_one, one_mul, smul_mul_assoc, ← hK,
          Uq.E_mul_F_sub, mul_smul_comm, smul_mul_assoc, ← smul_add, mul_sub, sub_mul]
        congr 1
        abel
      · rw [der_theta, derRight_theta, if_neg hj, map_zero, zero_mul, smul_zero, zero_mul, mul_zero,
          zero_add, zero_add, Uq.E_mul_F_comm hj, sub_self, zero_mul, add_zero, mul_smul_comm,
          mul_sub]
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add, add_mul, mul_add]
    rw [add_sub_add_comm, hx, hy, ← smul_add]
    congr 1
    abel
  | smul c x _ hx =>
    simp only [map_smul, smul_mul_assoc, mul_smul_comm]
    rw [← smul_sub, hx, ← smul_sub, smul_comm]

/-! ### Lusztig's algebra over `ℚ(q)` -/

/-- The algebra map `θ_i ↦ θ_i` from the positive half over `ℚ(q)`, at the parameter `q⁻¹`, to
Lusztig's algebra `f`, whose parameter `q` is Lusztig's `v⁻¹`. -/
def toLusztig :
    PositiveHalf (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹ C →ₐ[RatFunc ℚ]
      LusztigAlgebraB C :=
  lift _ _ C (LusztigAlgebraB.theta C) fun i j hij => by
    rw [inv_pow, qSerre_inv]
    exact LusztigAlgebraB.qSerre_theta C hij

/-- Link: on Lusztig's algebra `f` the skew derivation `_i r` is `LusztigAlgebraB.der`. -/
theorem toLusztig_der (i : I) (x : PositiveHalf (RatFunc ℚ) _ C) :
    toLusztig C (der _ _ C i x) = LusztigAlgebraB.der C i (toLusztig C x) := by
  refine DFunLike.congr_fun (LinearMap.ext_on_range (span_word _ C)
    (f := (toLusztig C).toLinearMap ∘ₗ der _ _ C i)
    (g := LusztigAlgebraB.der C i ∘ₗ (toLusztig C).toLinearMap) fun w => ?_) x
  change toLusztig C (der _ _ C i _) = LusztigAlgebraB.der C i (toLusztig C _)
  induction w with
  | nil => simp [der_one]
  | cons j w ih =>
    have hj : toLusztig C (theta _ _ C j) = LusztigAlgebraB.theta C j := lift_theta ..
    rw [List.map_cons, List.prod_cons, der_mul _ C i (theta_mem_weightSpace _ C j), der_theta,
      map_add, map_mul, map_smul, map_mul, ih, map_mul, hj, LusztigAlgebraB.der_theta_mul,
      Finsupp.sum_single_index (by simp), Nat.cast_one, one_mul, inv_zpow',
      Units.val_zpow_eq_zpow_val, Units.val_mk0]
    split_ifs <;> simp

theorem twist_toLusztig (i : I) (w : List I) :
    LusztigAlgebraB.twist C i (toLusztig C (w.map (theta _ _ C)).prod) =
      (((Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹ ^ ((w.map fun i => Finsupp.single i 1).sum.sum
        fun j n => (n : ℕ) * C.pairing i j) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
          toLusztig C (w.map (theta _ _ C)).prod := by
  induction w with
  | nil => simp
  | cons j w ih =>
    have hj : toLusztig C (theta _ _ C j) = LusztigAlgebraB.theta C j := lift_theta ..
    rw [List.map_cons, List.prod_cons, map_mul, map_mul, ih, hj, LusztigAlgebraB.twist_theta,
      List.map_cons, List.sum_cons, Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring),
      Finsupp.sum_single_index (by simp), Nat.cast_one, one_mul, zpow_add, Units.val_mul,
      smul_mul_smul_comm, inv_zpow', Units.val_zpow_eq_zpow_val, Units.val_mk0, inv_zpow',
      Units.val_zpow_eq_zpow_val, Units.val_mk0]

/-- Link: on Lusztig's algebra `f` the skew derivation `r_i` is `LusztigAlgebraB.derRight`. -/
theorem toLusztig_derRight (i : I) (x : PositiveHalf (RatFunc ℚ) _ C) :
    toLusztig C (derRight _ _ C i x) = LusztigAlgebraB.derRight C i (toLusztig C x) := by
  refine DFunLike.congr_fun (LinearMap.ext_on_range (span_word _ C)
    (f := (toLusztig C).toLinearMap ∘ₗ derRight _ _ C i)
    (g := LusztigAlgebraB.derRight C i ∘ₗ (toLusztig C).toLinearMap) fun w => ?_) x
  change toLusztig C (derRight _ _ C i _) = LusztigAlgebraB.derRight C i (toLusztig C _)
  induction w with
  | nil => simp [derRight_one]
  | cons j w ih =>
    have hj : toLusztig C (theta _ _ C j) = LusztigAlgebraB.theta C j := lift_theta ..
    rw [List.map_cons, List.prod_cons, derRight_mul _ C i _ (word_mem_weightSpace _ C w),
      derRight_theta, map_add, map_mul, map_smul, map_mul, ih, map_mul, hj,
      LusztigAlgebraB.derRight_mul, LusztigAlgebraB.derRight_theta, twist_toLusztig, mul_smul_comm]
    split_ifs <;> simp

/-- Link: the weight spaces of Lusztig's algebra `f` are the images of the weight spaces. -/
theorem map_weightSpace (ν : I →₀ ℕ) :
    (weightSpace _ _ C ν).map (toLusztig C).toLinearMap = LusztigAlgebraB.weightSpace C ν := by
  have h : ∀ w : List I, toLusztig C (w.map (theta _ _ C)).prod =
      LusztigAlgebraB.mk C (LusztigFree.word w) := fun w => by
    rw [LusztigFree.word, map_list_prod, map_list_prod, List.map_map, List.map_map]
    congr 2
    funext i
    exact lift_theta ..
  rw [weightSpace, LusztigAlgebraB.weightSpace, Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, h w⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, ⟨w, hw, rfl⟩, h w⟩

end Published3.QuantumGroup.PositiveHalfDerivationSanity

end
