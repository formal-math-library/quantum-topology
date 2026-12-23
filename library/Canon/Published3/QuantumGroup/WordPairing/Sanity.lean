/-
Tests for the pairing of the halves of a quantum group on words and for the canonical series.
-/
import Canon.Published3.QuantumGroup.WordPairing
import Canon.Published3.QuantumGroup.PositiveHalfDerivation.Sanity
import Canon.Lemmas.QuantumGroup.QuasiRFamily.FiniteType
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.LusztigWords
import Canon.Lemmas.Links3.Nichols.CanonicalForm
import Canon.Lemmas.Links3.QuantumGroup.WordPairing

/-!
# Tests for the pairing on words and for the canonical series

* The pairing: values on short words and on powers of a letter, for instance `⟨F², E²⟩ = 5` for
  quantum `sl(2)` at `q = 2` with `⟨F, E⟩ = 1`; it vanishes unless the words are permutations of
  each other.  With a fixed first word it is a linear form on the positive half of the quantum
  group.  Over `ℚ(q)` it is Lusztig's form on the free algebra, for his values
  `(θ_i, θ_i) = (1 - q_i²)⁻¹`.  It is also the canonical form of a diagonal braiding.
* The canonical series: with `⟨F_i, E_i⟩ = -1 / (q_i - q_i⁻¹)` its equation is that of a canonical
  element.  Over a field with `q_i² ≠ 1` every Cartan datum has a canonical series.  In finite type,
  for `q` not a root of unity, the sum `∑ θ(u, v) F_u ⊗ E_v` is the quasi-R-matrix.  For quantum
  `sl(2)` at `q = 2` it begins with `1 ⊗ 1 - 3 / 2 F ⊗ E + 9 / 20 F² ⊗ E²`, and the series with the
  only term `1 ⊗ 1` is not canonical.
-/

noncomputable section

namespace Published3.QuantumGroup.WordPairingSanity

open _root_.QuantumGroup Finsupp

variable {I : Type*} {k : Type*}

section Ring

variable [CommRing k] (q : kˣ) (C : CartanDatum I)

/-- Value: the pairing of the empty words is `1`. -/
theorem wordPairing_nil_nil (c : I → k) : wordPairing q C c [] [] = 1 := by
  simp [wordPairing]

open Classical in
/-- Value: `⟨F_i, E_j⟩ = δ_ij c i`. -/
theorem wordPairing_singleton (c : I → k) (i j : I) :
    wordPairing q C c [i] [j] = if i = j then c i else 0 := by
  simp [wordPairing, eq_comm]

open Classical in
/-- Value: the pairing of words of length two,
`⟨F_i F_j, E_a E_b⟩ = c i c j (δ_ia δ_jb + q ^ (α_i, α_a) δ_ib δ_ja)`. -/
theorem wordPairing_pair (c : I → k) (i j a b : I) :
    wordPairing q C c [i, j] [a, b] = c i * c j * ((if i = a ∧ j = b then 1 else 0) +
      if i = b ∧ j = a then ((q ^ C.pairing i a : kˣ) : k) else 0) := by
  rw [wordPairing, mul_assoc]
  refine congrArg (c i * ·) ((Fin.sum_univ_two _).trans ?_)
  simp [wordPairing_singleton, ite_and, eq_comm, mul_add, mul_comm]

/-- Value: the pairing `⟨F_i ^ n, E_i ^ n⟩`, for `⟨F_i, E_i⟩ = 1`, is the product of the numbers
`1 + q_i² + ⋯ + q_i ^ (2 m - 2)` for `1 ≤ m ≤ n`, a quantum factorial. -/
theorem wordPairing_replicate_succ (i : I) (n : ℕ) :
    wordPairing q C 1 (List.replicate (n + 1) i) (List.replicate (n + 1) i) =
      (∑ p ∈ Finset.range (n + 1), ((q ^ C.d i : kˣ) : k) ^ (2 * p)) *
        wordPairing q C 1 (List.replicate n i) (List.replicate n i) := by
  have h : ∀ p : Fin (List.replicate (n + 1) i).length,
      ((q ^ (((List.replicate (n + 1) i).take p).map (C.pairing i)).sum : kˣ) : k) *
        wordPairing q C 1 (List.replicate n i) ((List.replicate (n + 1) i).eraseIdx p) =
      ((q ^ C.d i : kˣ) : k) ^ (2 * (p : ℕ)) *
        wordPairing q C 1 (List.replicate n i) (List.replicate n i) := by
    intro p
    have hp : (p : ℕ) < n + 1 := by simpa using p.2
    rw [List.take_replicate, min_eq_left hp.le, List.map_replicate, List.sum_replicate,
      List.eraseIdx_replicate, if_pos hp, Nat.add_sub_cancel, CartanDatum.pairing,
      CartanDatum.cartan_diag, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_natCast,
      ← zpow_mul]
    congr 3
    push_cast
    ring
  rw [List.replicate_succ, wordPairing_one_cons, ← List.replicate_succ,
    Finset.sum_congr rfl fun p _ => (if_pos (by simp)).trans (h p), Finset.sum_mul,
    ← Fin.sum_univ_eq_sum_range (fun p => ((q ^ C.d i : kˣ) : k) ^ (2 * p) *
      wordPairing q C 1 (List.replicate n i) (List.replicate n i))]
  exact Fintype.sum_equiv (finCongr (by simp)) _ _ fun p => by simp

/-- Property: the pairing vanishes unless the two words are permutations of each other. -/
theorem perm_of_wordPairing_ne_zero {c : I → k} {u v : List I} (h : wordPairing q C c u v ≠ 0) :
    u.Perm v := by
  classical
  induction u generalizing v with
  | nil =>
    rw [wordPairing] at h
    by_cases hv : v = []
    · rw [hv]
    · exact absurd (if_neg hv) h
  | cons i u ih =>
    rw [wordPairing] at h
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
    by_cases hi : v.get p = i
    · rw [if_pos hi] at hp
      have := ih (right_ne_zero_of_mul hp)
      refine (this.cons i).trans ?_
      rw [← hi]
      exact (List.getElem_cons_eraseIdx_perm p.2)
    · exact absurd (if_neg hi) hp

/-- Property: the pairing is compatible with ring homomorphisms. -/
theorem map_wordPairing {k' : Type*} [CommRing k'] (f : k →+* k') (c : I → k) (u v : List I) :
    f (wordPairing q C c u v) = wordPairing (Units.map f.toMonoidHom q) C (f ∘ c) u v := by
  classical
  induction u generalizing v with
  | nil => rw [wordPairing, wordPairing]; split_ifs <;> simp
  | cons i u ih =>
    rw [wordPairing, wordPairing, map_mul, map_sum]
    refine congrArg (f (c i) * ·) (Finset.sum_congr rfl fun p _ => ?_)
    split_ifs
    · rw [map_mul, ih, ← map_zpow]
      rfl
    · exact map_zero f

variable {q C} {θ : List I → List I → k}

open Classical in
theorem permutations_replicate (i : I) (n : ℕ) :
    (List.replicate n i).permutations.toFinset = {List.replicate n i} := by
  ext u
  simp [List.perm_replicate]

/-- Property: a canonical series has `θ(u, v) = 0` unless `v` is a permutation of `u`. -/
theorem apply_eq_zero (h : IsCanonicalSeries q C θ) {u v : List I} (huv : ¬ u.Perm v) :
    θ u v = 0 := by
  by_contra h0
  exact huv (h.1 u v h0)

/-- Value: a canonical series begins with `1 ⊗ 1`. -/
theorem apply_nil_nil (h : IsCanonicalSeries q C θ) : θ [] [] = 1 := by
  simpa [wordPairing_nil_nil] using h.2 [] []

/-- Value: the coefficients `c_n` of the terms `c_n F_i ^ n ⊗ E_i ^ n` of a canonical series satisfy
`c_n ⟨F_i ^ n, E_i ^ n⟩² = (q_i⁻¹ - q_i) ^ n ⟨F_i ^ n, E_i ^ n⟩`, where `⟨F_i, E_i⟩ = 1`. -/
theorem apply_replicate (h : IsCanonicalSeries q C θ) (i : I) (n : ℕ) :
    θ (List.replicate n i) (List.replicate n i) *
        wordPairing q C 1 (List.replicate n i) (List.replicate n i) *
          wordPairing q C 1 (List.replicate n i) (List.replicate n i) =
      ((((q ^ C.d i)⁻¹ : kˣ) : k) - ((q ^ C.d i : kˣ) : k)) ^ n *
        wordPairing q C 1 (List.replicate n i) (List.replicate n i) := by
  have h1 := h.2 (List.replicate n i) (List.replicate n i)
  rwa [permutations_replicate, Finset.sum_singleton, Finset.sum_singleton, List.map_replicate,
    List.prod_replicate] at h1

/-- Value: the terms of degree one of a canonical series are `(q_i⁻¹ - q_i) F_i ⊗ E_i`. -/
theorem apply_singleton (h : IsCanonicalSeries q C θ) (i : I) :
    θ [i] [i] = (((q ^ C.d i)⁻¹ : kˣ) : k) - ((q ^ C.d i : kˣ) : k) := by
  have h1 := apply_replicate h i 1
  rwa [List.replicate_one, wordPairing_singleton, if_pos rfl, Pi.one_apply, mul_one, mul_one,
    mul_one, pow_one] at h1

open Classical in
/-- Link: with the values `⟨F_i, E_i⟩ = -1 / (q_i - q_i⁻¹)` of Balagović and Kolb, the equation of a
canonical series is `∑ θ(u, v) ⟨F_u, E_x⟩ ⟨F_y, E_v⟩ = ⟨F_y, E_x⟩`. -/
theorem isCanonicalSeries_iff_pairing {c : I → k}
    (hc : ∀ i, c i * ((((q ^ C.d i)⁻¹ : kˣ) : k) - ((q ^ C.d i : kˣ) : k)) = 1) :
    IsCanonicalSeries q C θ ↔ (∀ u v, θ u v ≠ 0 → u.Perm v) ∧
      ∀ x y : List I, ∑ u ∈ x.permutations.toFinset, ∑ v ∈ x.permutations.toFinset,
        θ u v * wordPairing q C c u x * wordPairing q C c y v = wordPairing q C c y x := by
  refine and_congr_right fun _ => forall₂_congr fun x y => ?_
  have hperm : ∀ {u : List I}, u ∈ x.permutations.toFinset → u.Perm x := by simp
  by_cases hy : y.Perm x
  · have hx : (x.map c).prod *
        (x.map fun i => (((q ^ C.d i)⁻¹ : kˣ) : k) - ((q ^ C.d i : kˣ) : k)).prod = 1 := by
      rw [← List.prod_map_mul, funext hc, List.map_const', List.prod_replicate, one_pow]
    have h : ∑ u ∈ x.permutations.toFinset, ∑ v ∈ x.permutations.toFinset,
          θ u v * wordPairing q C c u x * wordPairing q C c y v =
        (x.map c).prod ^ 2 * ∑ u ∈ x.permutations.toFinset, ∑ v ∈ x.permutations.toFinset,
          θ u v * wordPairing q C 1 u x * wordPairing q C 1 y v := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v _ => ?_
      rw [wordPairing_eq_prod_mul q C c, wordPairing_eq_prod_mul q C c,
        ((hperm hu).map c).prod_eq, (hy.map c).prod_eq]
      ring
    rw [h, wordPairing_eq_prod_mul q C c, (hy.map c).prod_eq]
    generalize (x.map fun i => (((q ^ C.d i)⁻¹ : kˣ) : k) - ((q ^ C.d i : kˣ) : k)).prod = D at hx ⊢
    generalize (x.map c).prod = P at hx ⊢
    constructor
    · intro h1
      linear_combination P ^ 2 * h1 + P * wordPairing q C 1 y x * hx
    · intro h1
      linear_combination D ^ 2 * h1 + (D * wordPairing q C 1 y x - (D * P + 1) *
        ∑ u ∈ x.permutations.toFinset, ∑ v ∈ x.permutations.toFinset,
          θ u v * wordPairing q C 1 u x * wordPairing q C 1 y v) * hx
  · have hz : ∀ (b : I → k) (v : List I), v.Perm x → wordPairing q C b y v = 0 := fun b v hv => by
      by_contra h
      exact hy ((perm_of_wordPairing_ne_zero q C h).trans hv)
    have h0 : ∀ b : I → k, ∑ u ∈ x.permutations.toFinset, ∑ v ∈ x.permutations.toFinset,
        θ u v * wordPairing q C b u x * wordPairing q C b y v = 0 := fun b =>
      Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v hv => by
        rw [hz b v (hperm hv), mul_zero]
    rw [h0, h0, hz 1 x (.refl x), hz c x (.refl x), mul_zero]

end Ring

section Field

variable [Field k] (q : kˣ) (C : CartanDatum I)

open Classical in
/-- The skew derivation `_i r` on the combinations of words takes away a letter `i` in all ways. -/
theorem derLWord_eq_sum (i : I) (v : List I) :
    Words.derLWord q C i v = ∑ p : Fin v.length, if v.get p = i then
      ((q ^ ((v.take p).map (C.pairing i)).sum : kˣ) : k) • single (v.eraseIdx p) 1 else 0 := by
  induction v with
  | nil => simp [Words.derLWord]
  | cons j v ih =>
    rw [Words.derLWord, ih, map_sum, Finset.smul_sum]
    refine Eq.trans ?_ (Fin.sum_univ_succ (M := List I →₀ k) (n := v.length) _).symm
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : v.get p = i
      · have hp' : (j :: v).get p.succ = i := hp
        rw [if_pos hp, if_pos hp', map_smul, Words.consL_single, smul_smul, ← Units.val_mul,
          ← zpow_add]
        simp
      · have hp' : ¬ (j :: v).get p.succ = i := hp
        rw [if_neg hp, if_neg hp', map_zero, smul_zero]

open Classical in
/-- Link: the pairing of words with the values `(q_i - q_i⁻¹)⁻¹` is the symmetric form on the
combinations of words with `(θ_i, θ_i) = (q_i - q_i⁻¹)⁻¹`. -/
theorem form_single_single (u v : List I) :
    Words.form q C (single u 1) (single v 1) = wordPairing q C (Words.cst q C) u v := by
  induction u generalizing v with
  | nil =>
    rw [Words.form_nil, single_apply, wordPairing]
    simp
  | cons i u ih =>
    rw [← Words.consL_single, Words.form_consL, Words.derL_single, one_smul, derLWord_eq_sum,
      map_sum, wordPairing]
    refine congrArg (Words.cst q C i * ·) (Finset.sum_congr rfl fun p _ => ?_)
    split_ifs with hp
    · rw [map_smul, ih, smul_eq_mul]
    · rw [map_zero]

/-! ### The pairing on the halves -/

open Classical PositiveHalf PositiveHalfDerivationSanity in
/-- The skew derivation `_i r` of the positive half, on a word. -/
theorem der_word (i : I) (v : List I) : der k q C i (v.map (theta k q C)).prod =
    Words.eval (theta k q C) (Words.derLWord q C i v) := by
  induction v with
  | nil => rw [List.map_nil, List.prod_nil, der_one, Words.derLWord, map_zero]
  | cons j v ih =>
    rw [List.map_cons, List.prod_cons, der_mul _ _ _ (theta_mem_weightSpace q C j), der_theta, ih,
      Words.derLWord, map_add, map_smul, Words.eval_consL, Finsupp.sum_single_index (by simp),
      Nat.cast_one, one_mul]
    congr 1
    split_ifs <;> simp

open PositiveHalf in
/-- Link: the pairing with the word `u` is a linear form on the positive half `U⁺` of the quantum
group, the algebra with generators `E_i` and the quantum Serre relations.  So the pairing depends on
the word `v` through the monomial `E_v` only. -/
theorem exists_linearMap (c : I → k) (u : List I) : ∃ f : PositiveHalf k q C →ₗ[k] k,
    ∀ v : List I, f (v.map (theta k q C)).prod = wordPairing q C c u v := by
  classical
  induction u with
  | nil =>
    refine ⟨(lift k q C (B := k) (fun _ => 0) fun _ _ _ => by simp [qSerre]).toLinearMap,
      fun v => ?_⟩
    cases v with
    | nil => simp [wordPairing]
    | cons j v =>
      rw [AlgHom.toLinearMap_apply, List.map_cons, List.prod_cons, map_mul, lift_theta, zero_mul,
        wordPairing, if_neg (List.cons_ne_nil j v)]
  | cons i u ih =>
    obtain ⟨f, hf⟩ := ih
    refine ⟨c i • f ∘ₗ der k q C i, fun v => ?_⟩
    rw [LinearMap.smul_apply, LinearMap.comp_apply, der_word, derLWord_eq_sum, map_sum, map_sum,
      wordPairing]
    refine congrArg (c i * ·) (Finset.sum_congr rfl fun p _ => ?_)
    split_ifs
    · rw [map_smul, map_smul, Words.eval_single, one_smul, hf, smul_eq_mul]
    · simp

/-! ### Canonical series -/

open Classical in
/-- A combination of the permutations of `x` is the sum of its terms. -/
theorem eq_sum_of_mem_wt {x : List I} {b : List I →₀ k} (hb : b ∈ Words.wt k (x : Multiset I)) :
    b = ∑ u ∈ x.permutations.toFinset, b u • single u 1 := by
  rw [Words.wt, ← Finsupp.supported_eq_span_single, Finsupp.mem_supported] at hb
  conv_lhs => rw [← b.sum_single]
  rw [Finsupp.sum_of_support_subset b (s := x.permutations.toFinset) _ _ (by simp)]
  · simp
  · intro u hu
    have h : (u : Multiset I) = x := hb hu
    simpa using Multiset.coe_eq_coe.mp h

/-- The scalars `⟨F_i, E_i⟩⁻¹ = q_i⁻¹ - q_i`, up to the sign. -/
theorem prod_cst_mul {x : List I} (hq : ∀ i, Words.cst q C i ≠ 0) :
    (x.map (Words.cst q C)).prod *
      (x.map fun i => (((q ^ C.d i)⁻¹ : kˣ) : k) - ((q ^ C.d i : kˣ) : k)).prod =
        (-1) ^ x.length := by
  induction x with
  | nil => simp
  | cons i x ih =>
    have h : Words.cst q C i * ((((q ^ C.d i)⁻¹ : kˣ) : k) - ((q ^ C.d i : kˣ) : k)) = -1 := by
      have h0 := hq i
      rw [Words.cst] at h0 ⊢
      rw [← neg_sub ((q ^ C.d i : kˣ) : k), mul_neg,
        inv_mul_cancel₀ (fun h => h0 (by rw [h, inv_zero]))]
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, List.length_cons, pow_succ,
      ← ih, mul_mul_mul_comm, h]
    ring

open Classical in
/-- Link: over a field with `q_i² ≠ 1` for all `i`, the equation of a canonical series for the
symmetric form with `(θ_i, θ_i) = (q_i - q_i⁻¹)⁻¹`. -/
theorem isCanonicalSeries_iff (hq : ∀ i, Words.cst q C i ≠ 0) (θ : List I → List I → k) :
    IsCanonicalSeries q C θ ↔ (∀ u v, θ u v ≠ 0 → u.Perm v) ∧
      ∀ x : List I, ∀ a ∈ Words.wt k (x : Multiset I), ∀ b ∈ Words.wt k (x : Multiset I),
        ∑ u ∈ x.permutations.toFinset, ∑ v ∈ x.permutations.toFinset,
          θ u v * Words.form q C (single u 1) a * Words.form q C b (single v 1) =
            (-1) ^ x.length * Words.form q C b a := by
  have hperm : ∀ {u x : List I}, u ∈ x.permutations.toFinset ↔ u.Perm x := by simp
  have hcst : ∀ {u x : List I}, u.Perm x →
      (u.map (Words.cst q C)).prod = (x.map (Words.cst q C)).prod := fun h => (h.map _).prod_eq
  have hne : ∀ x : List I, (x.map (Words.cst q C)).prod ≠ 0 := fun x => by
    simpa [List.prod_eq_zero_iff] using fun i _ => hq i
  have hform : ∀ u v : List I, Words.form q C (single u 1) (single v 1) =
      (u.map (Words.cst q C)).prod * wordPairing q C 1 u v := fun u v => by
    rw [form_single_single, wordPairing_eq_prod_mul]
  -- the two equations are equivalent on words
  have key : ∀ {x y : List I}, y.Perm x →
      (∑ u ∈ x.permutations.toFinset, ∑ v ∈ x.permutations.toFinset,
        θ u v * Words.form q C (single u 1) (single x 1) *
          Words.form q C (single y 1) (single v 1) =
            (-1) ^ x.length * Words.form q C (single y 1) (single x 1) ↔
      ∑ u ∈ x.permutations.toFinset, ∑ v ∈ x.permutations.toFinset,
        θ u v * wordPairing q C 1 u x * wordPairing q C 1 y v =
          (x.map fun i => (((q ^ C.d i)⁻¹ : kˣ) : k) - ((q ^ C.d i : kˣ) : k)).prod *
            wordPairing q C 1 y x) := by
    intro x y hy
    have h1 : ∑ u ∈ x.permutations.toFinset, ∑ v ∈ x.permutations.toFinset,
        θ u v * Words.form q C (single u 1) (single x 1) *
          Words.form q C (single y 1) (single v 1) =
        (x.map (Words.cst q C)).prod * ((x.map (Words.cst q C)).prod *
          ∑ u ∈ x.permutations.toFinset, ∑ v ∈ x.permutations.toFinset,
            θ u v * wordPairing q C 1 u x * wordPairing q C 1 y v) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v _ => ?_
      rw [hform, hform, hcst (hperm.mp hu), hcst hy]
      ring
    rw [h1, hform, hcst hy, ← prod_cst_mul q C hq]
    constructor
    · intro h
      refine mul_left_cancel₀ (hne x) (mul_left_cancel₀ (hne x) (h.trans ?_))
      ring
    · intro h
      rw [h]
      ring
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun x a ha b hb => ?_⟩
    have h1 : ∀ y : List I, y.Perm x → ∀ a ∈ Words.wt k (x : Multiset I),
        ∑ u ∈ x.permutations.toFinset, ∑ v ∈ x.permutations.toFinset,
          θ u v * Words.form q C (single u 1) a * Words.form q C (single y 1) (single v 1) =
            (-1) ^ x.length * Words.form q C (single y 1) a := by
      intro y hy a ha
      have h2 := Words.wt_le_comap
        ((∑ u ∈ x.permutations.toFinset, ∑ v ∈ x.permutations.toFinset,
          (θ u v * Words.form q C (single y 1) (single v 1)) • Words.form q C (single u 1)) -
            (-1 : k) ^ x.length • Words.form q C (single y 1)) ⊥ x (fun w hw => ?_) ha
      · simp only [Submodule.mem_comap, Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero,
          LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h2
        simpa only [mul_right_comm] using h2
      · have hw' : w.Perm x := Multiset.coe_eq_coe.mp hw
        have h3 := (key (hy.trans hw'.symm)).mpr (h w y)
        have hs : w.permutations.toFinset = x.permutations.toFinset := by
          ext u; rw [hperm, hperm]; exact ⟨fun h => h.trans hw', fun h => h.trans hw'.symm⟩
        rw [hs, hw'.length_eq] at h3
        simp only [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero,
          LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
        simpa only [mul_right_comm] using h3
    have h2 := Words.wt_le_comap
      ((∑ u ∈ x.permutations.toFinset, ∑ v ∈ x.permutations.toFinset,
        (θ u v * Words.form q C (single u 1) a) • (Words.form q C).flip (single v 1)) -
          (-1 : k) ^ x.length • (Words.form q C).flip a) ⊥ x (fun w hw => ?_) hb
    · simpa only [Submodule.mem_comap, Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero,
        LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.flip_apply] using h2
    · simpa only [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul, LinearMap.flip_apply] using
          h1 w (Multiset.coe_eq_coe.mp hw) a ha
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun x y => ?_⟩
    by_cases hy : y.Perm x
    · exact (key hy).mp (h x _ (Words.single_mem_wt x 1) _
        (Multiset.coe_eq_coe.mpr hy ▸ Words.single_mem_wt y 1))
    · have hz : ∀ v : List I, v.Perm x → wordPairing q C (1 : I → k) y v = 0 := fun v hv => by
        by_contra h
        exact hy ((perm_of_wordPairing_ne_zero q C h).trans hv)
      rw [hz x (List.Perm.refl x), mul_zero]
      exact Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v hv => by
        rw [hz v (hperm.mp hv), mul_zero]

open Classical in
/-- The form with a combination `b` of the permutations of `x`, term by term. -/
theorem sum_mul_form {x : List I} {b : List I →₀ k} (hb : b ∈ Words.wt k (x : Multiset I))
    (f : (List I →₀ k) →ₗ[k] k) :
    ∑ u ∈ x.permutations.toFinset, b u * f (single u 1) = f b := by
  conv_rhs => rw [eq_sum_of_mem_wt hb, map_sum]
  exact Finset.sum_congr rfl fun u _ => by rw [map_smul, smul_eq_mul]

/-- Example: every Cartan datum has a canonical series over every field in which `q_i² ≠ 1` for all
indices `i`. -/
theorem exists_isCanonicalSeries (hq : ∀ i, Words.cst q C i ≠ 0) :
    ∃ θ : List I → List I → k, IsCanonicalSeries q C θ := by
  classical
  choose n b b' hb using fun ν : Multiset I => Words.exists_isDualPair q C (k := k) ν
  let T (ν : Multiset I) (u v : List I) : k := ∑ s, b ν s u * b' ν s v
  refine ⟨fun u v => (-1) ^ u.length * T u u v,
    (isCanonicalSeries_iff q C hq _).mpr ⟨fun u v h => ?_, fun x a ha c hc => ?_⟩⟩
  · obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
    have h1 := (hb u).mem' s
    rw [Words.wt, ← Finsupp.supported_eq_span_single, Finsupp.mem_supported] at h1
    exact (Multiset.coe_eq_coe.mp (h1 (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hs)))).symm
  · have h3 : ∑ s, Words.form q C (b x s) a * Words.form q C c (b' x s) = Words.form q C c a := by
      have h := (Words.mem_radical q C).mp ((hb x).expand' a ha) c
      rw [Words.form_symm, map_sub, sub_eq_zero, map_sum] at h
      rw [h]
      exact Finset.sum_congr rfl fun s _ => by rw [map_smul, smul_eq_mul]
    have h1 : ∀ s, ∑ u ∈ x.permutations.toFinset, b x s u * Words.form q C (single u 1) a =
        Words.form q C (b x s) a := fun s =>
      sum_mul_form ((hb x).mem s) ((Words.form q C).flip a)
    have h2 : ∀ s, ∑ v ∈ x.permutations.toFinset, b' x s v * Words.form q C c (single v 1) =
        Words.form q C c (b' x s) := fun s => sum_mul_form ((hb x).mem' s) (Words.form q C c)
    have h4 : ∑ u ∈ x.permutations.toFinset, ∑ v ∈ x.permutations.toFinset, ∑ s,
        (b x s u * Words.form q C (single u 1) a) * (b' x s v * Words.form q C c (single v 1)) =
          Words.form q C c a := by
      rw [← h3, Finset.sum_congr rfl fun u _ => Finset.sum_comm, Finset.sum_comm]
      exact Finset.sum_congr rfl fun s _ => by rw [← h1, ← h2, Finset.sum_mul_sum]
    rw [← h4, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hu' : u.Perm x := by simpa using hu
    rw [hu'.length_eq, Multiset.coe_eq_coe.mpr hu', Finset.mul_sum, Finset.mul_sum, Finset.sum_mul,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by ring

end Field

section Nichols

open TensorProduct in
/-- Link: the pairing of words is the canonical form on the tensor algebra of the diagonal braiding
with the matrix `q ^ (α_i, α_j)`, with the same values at the pairs of generators. -/
theorem wordPairing_eq_nichols [Field k] [DecidableEq I] {V : Type*} [AddCommGroup V] [Module k V]
    (q : kˣ) (C : CartanDatum I) (B : I → kˣ) {c : V ⊗[k] V →ₗ[k] V ⊗[k] V}
    {x : Module.Basis I k V}
    (hc : ∀ i j, c (x i ⊗ₜ x j) = ((q ^ C.pairing i j : kˣ) : k) • x j ⊗ₜ x i)
    {F : LinearMap.BilinForm k (TensorAlgebra k V)} (hF : Nichols.IsCanonicalForm c x B F)
    (u v : List I) : wordPairing q C (fun i => B i) u v =
      F (v.map fun i => TensorAlgebra.ι k (x i)).prod
        (u.map fun i => TensorAlgebra.ι k (x i)).prod := by
  rw [hF.apply hc, map_list_prod (TensorAlgebra.equivFreeAlgebra x),
    map_list_prod (TensorAlgebra.equivFreeAlgebra x), ← Nichols.bilinForm_word_eq]
  simp [Function.comp_def]

end Nichols

section Lusztig

open Classical in
/-- Link: over `ℚ(q)` the pairing of two words at the unit `q⁻¹` with the values `(1 - q_i²)⁻¹` is
Lusztig's form on their monomials in the free algebra, for which `(θ_i, θ_i) = (1 - q_i²)⁻¹`. -/
theorem lusztigForm_word (C : CartanDatum I) (u v : List I) :
    LusztigFree.form C (LusztigFree.word u) (LusztigFree.word v) =
      wordPairing LusztigFree.vParameter C
        (fun i => (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹) u v := by
  have h : ∀ w : List I,
      LusztigFree.wordScale C w * (w.map (Words.cst LusztigFree.vParameter C)).prod =
      (w.map fun i => (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹).prod := by
    intro w
    induction w with
    | nil => simp [LusztigFree.wordScale_nil]
    | cons i w ih =>
      rw [LusztigFree.wordScale_cons, List.map_cons, List.prod_cons, mul_mul_mul_comm, ih,
        List.map_cons, List.prod_cons, LusztigFree.inv_one_sub_eq_mul_cst]
  rw [LusztigFree.form_eq, LusztigFree.toWords_word, LusztigFree.toWords_word,
    LusztigFree.scaleWords_single, one_mul, ← mul_one (LusztigFree.wordScale C u),
    ← smul_eq_mul, ← Finsupp.smul_single, map_smul, LinearMap.smul_apply, form_single_single,
    smul_eq_mul, wordPairing_eq_prod_mul, ← mul_assoc, h, ← wordPairing_eq_prod_mul]

end Lusztig

section QuasiRMatrix

open scoped TensorProduct

variable [Field k] {q : kˣ} {C : CartanDatum I}

open Classical in
/-- The reversed families of a dual pair are a dual pair. -/
theorem isDualPair_rev {ν : Multiset I} {n : ℕ} {b b' : Fin n → List I →₀ k}
    (hb : Words.IsDualPair q C ν b b') :
    Words.IsDualPair q C ν (fun s => Words.rev (b s)) fun s => Words.rev (b' s) := by
  have h : ∀ x ∈ Words.wt k ν, Words.rev x ∈ Words.wt k ν := fun x hx =>
    Submodule.mem_comap.1 (Words.wt_le_comap Words.rev (Words.wt k ν) ν (fun w hw => by
      rw [Words.rev_single, ← hw, ← Multiset.coe_reverse w]
      exact Words.single_mem_wt _ _) hx)
  refine ⟨fun s => h _ (hb.mem s), fun s => h _ (hb.mem' s), fun x hx => ?_, fun x hx => ?_⟩
  · have h1 := Words.rev_mem_radical q C (hb.expand _ (h x hx))
    rw [map_sub, Words.rev_rev, map_sum] at h1
    convert h1 using 3 with s
    rw [map_smul, ← Words.form_rev q C (Words.rev x), Words.rev_rev]
  · have h1 := Words.rev_mem_radical q C (hb.expand' _ (h x hx))
    rw [map_sub, Words.rev_rev, map_sum] at h1
    convert h1 using 3 with s
    rw [map_smul, ← Words.form_rev q C (b s), Words.rev_rev]

open Uq Classical in
/-- Link: if `θ` is a canonical series, then `∑ θ(u, v) F_u ⊗ E_v` is the quasi-R-matrix, for a
Cartan datum of finite type over a field in which `q` is not a root of unity.  Its component in the
degree of a word `x` is the sum over the permutations `u` and `v` of `x`. -/
theorem quasiRMatrix_apply [Fintype I] (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {Θ : (I →₀ ℤ) → Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C)}
    (hΘ : IsQuasiRMatrix k q C Θ) {θ : List I → List I → k} (hθ : IsCanonicalSeries q C θ)
    (x : List I) :
    Θ (x.map (RootDatum.rootLattice C).root).sum =
      ∑ u ∈ x.permutations.toFinset, ∑ v ∈ x.permutations.toFinset,
        θ u v • ((u.map (F k q _)).prod ⊗ₜ[k] (v.map (E k q _)).prod) := by
  obtain ⟨n, b, b', hb⟩ := Words.exists_isDualPair q C (k := k) (x : Multiset I)
  have hw : ∀ {u : List I}, u.Perm x → single u 1 ∈ Words.wt k (x : Multiset I) := fun h =>
    Multiset.coe_eq_coe.mpr h ▸ Words.single_mem_wt _ 1
  -- the monomials in terms of the dual pair
  have hF : ∀ u : List I, u.Perm x → (u.map (F k q (RootDatum.rootLattice C))).prod =
      ∑ s, Words.form q C (single u 1) (b' s) •
        Words.eval (F k q (RootDatum.rootLattice C)) (b s) := by
    intro u hu
    have h := eval_F_eq_zero_of_mem_radical hC hq (hb.expand _ (hw hu))
    rw [map_sub, sub_eq_zero, Words.eval_single, one_smul, map_sum] at h
    rw [h]
    exact Finset.sum_congr rfl fun s _ => map_smul _ _ _
  have hE : ∀ v : List I, v.Perm x → (v.map (E k q (RootDatum.rootLattice C))).prod =
      ∑ t, Words.form q C (b t) (single v 1) •
        Words.eval (E k q (RootDatum.rootLattice C)) (b' t) := by
    intro v hv
    have h := eval_E_eq_zero_of_mem_radical hC hq (hb.expand' _ (hw hv))
    rw [map_sub, sub_eq_zero, Words.eval_single, one_smul, map_sum] at h
    rw [h]
    exact Finset.sum_congr rfl fun s _ => map_smul _ _ _
  have hE' : ∀ s, Words.eval (E k q (RootDatum.rootLattice C)) (b' s) =
      ∑ t, Words.form q C (b t) (b' s) • Words.eval (E k q (RootDatum.rootLattice C)) (b' t) := by
    intro s
    have h := eval_E_eq_zero_of_mem_radical hC hq (hb.expand' _ (hb.mem' s))
    rw [map_sub, sub_eq_zero, map_sum] at h
    rw [h]
    exact Finset.sum_congr rfl fun s _ => map_smul _ _ _
  have hsum := ((isCanonicalSeries_iff q C (Words.cst_ne_zero hq) θ).mp hθ).2 x
  have h1 : ∑ u ∈ x.permutations.toFinset, ∑ v ∈ x.permutations.toFinset,
        θ u v • ((u.map (F k q (RootDatum.rootLattice C))).prod ⊗ₜ[k]
          (v.map (E k q (RootDatum.rootLattice C))).prod) =
      (-1 : k) ^ x.length • ∑ s, Words.eval (F k q (RootDatum.rootLattice C)) (b s) ⊗ₜ[k]
        Words.eval (E k q (RootDatum.rootLattice C)) (b' s) := by
    have h2 : ∀ u ∈ x.permutations.toFinset, ∀ v ∈ x.permutations.toFinset,
        θ u v • ((u.map (F k q (RootDatum.rootLattice C))).prod ⊗ₜ[k]
          (v.map (E k q (RootDatum.rootLattice C))).prod) =
        ∑ s, ∑ t, (θ u v * Words.form q C (single u 1) (b' s) * Words.form q C (b t) (single v 1)) •
          (Words.eval (F k q (RootDatum.rootLattice C)) (b s) ⊗ₜ[k]
            Words.eval (E k q (RootDatum.rootLattice C)) (b' t)) := by
      intro u hu v hv
      rw [hF u (by simpa using hu), hE v (by simpa using hv), TensorProduct.sum_tmul,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [TensorProduct.tmul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [TensorProduct.smul_tmul_smul, smul_smul, mul_assoc]
    rw [Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => h2 u hu v hv,
      Finset.sum_congr rfl fun u _ => Finset.sum_comm, Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hE' s, TensorProduct.tmul_sum, Finset.smul_sum,
      Finset.sum_congr rfl fun u _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [TensorProduct.tmul_smul, smul_smul, ← hsum _ (hb.mem' s) _ (hb.mem t), Finset.sum_smul]
    exact Finset.sum_congr rfl fun u _ => (Finset.sum_smul).symm
  rw [h1, hΘ.eq hC hq (isQuasiRMatrix_quasiFamily hC hq), ← multisetRoot_coe,
    quasiFamily_multisetRoot, Words.quasiR_eq _ _ (isDualPair_rev hb).symm]
  · rw [Words.canonSum, map_smul, map_sum, Multiset.coe_card]
    refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
    rw [Words.evalRev_tmul_one, Words.evalRev_one_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one, Algebra.TensorProduct.comm_tmul, Words.evalRev_eq_eval_rev,
      Words.evalRev_eq_eval_rev, Words.rev_rev, Words.rev_rev]
  · intro y hy
    rw [Words.evalRev_tmul_one, evalRev_E_eq_zero_of_mem_radical hC hq hy, TensorProduct.zero_tmul]
  · intro y hy
    rw [Words.evalRev_one_tmul, evalRev_F_eq_zero_of_mem_radical hC hq hy, TensorProduct.tmul_zero]

end QuasiRMatrix

/-! ### Values -/

section Values

/-- Value: for quantum `sl(2)` at `q = 2` the pairing `⟨F², E²⟩` is `1 + q² = 5` for the value
`⟨F, E⟩ = 1`. -/
theorem typeA_one :
    wordPairing (Units.mk0 (2 : ℚ) two_ne_zero) (CartanDatum.typeA 1) 1 [0, 0] [0, 0] = 5 := by
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  rw [wordPairing_pair, CartanDatum.pairing, CartanDatum.cartan_diag, hd]
  norm_num

/-- Value: for quantum `sl(2)` at `q = 2` the pairing `⟨F², E²⟩` is `20 / 9` for the value
`⟨F, E⟩ = -1 / (q - q⁻¹) = -2 / 3`. -/
theorem typeA_one_source : wordPairing (Units.mk0 (2 : ℚ) two_ne_zero) (CartanDatum.typeA 1)
    (fun _ => -(2 / 3)) [0, 0] [0, 0] = 20 / 9 := by
  rw [wordPairing_eq_prod_mul, typeA_one]
  norm_num

/-- Value: for quantum `sl(3)` at `q = 2` the pairing `⟨F₁ F₂, E₂ E₁⟩` is
`q ^ (α₁, α₂) ⟨F₁, E₁⟩ ⟨F₂, E₂⟩`, half the product of these values. -/
theorem typeA_two (c : Fin 2 → ℚ) :
    wordPairing (Units.mk0 (2 : ℚ) two_ne_zero) (CartanDatum.typeA 2) c [0, 1] [1, 0] =
      c 0 * c 1 / 2 := by
  have h : (CartanDatum.typeA 2).pairing 0 1 = -1 := by decide
  rw [wordPairing_pair, h]
  norm_num
  ring

/-- Value: for quantum `sl(2)` at `q = 2` there is a canonical series, and it begins with
`1 ⊗ 1 - 3 / 2 F ⊗ E + 9 / 20 F² ⊗ E²`. -/
theorem typeA_one_series :
    ∃ θ, IsCanonicalSeries (Units.mk0 (2 : ℚ) two_ne_zero) (CartanDatum.typeA 1) θ ∧
      θ [0] [0] = -(3 / 2) ∧ θ [0, 0] [0, 0] = 9 / 20 := by
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  obtain ⟨θ, hθ⟩ := exists_isCanonicalSeries (Units.mk0 (2 : ℚ) two_ne_zero)
    (CartanDatum.typeA 1) fun i => by
    rw [Fin.eq_zero i, Words.cst, hd]
    norm_num
  refine ⟨θ, hθ, ?_, ?_⟩
  · rw [apply_singleton hθ, hd]
    norm_num
  · have h := apply_replicate hθ 0 2
    rw [show List.replicate 2 (0 : Fin 1) = [0, 0] from rfl, typeA_one, hd] at h
    norm_num at h
    linarith

/-- Failing example: the series with the only term `1 ⊗ 1` is not canonical for quantum `sl(2)` at
`q = 2`. -/
theorem not_isCanonicalSeries_single :
    ¬ IsCanonicalSeries (Units.mk0 (2 : ℚ) two_ne_zero) (CartanDatum.typeA 1)
      fun u v => if u = [] ∧ v = [] then 1 else 0 := fun h => by
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  have h1 := apply_singleton h 0
  rw [hd] at h1
  norm_num at h1

/-- Value: a canonical series has no term `1 ⊗ E`; so also for `sl(2)` at `q = 1`, where the pairing
with the terms of positive degree gives no condition. -/
theorem typeA_one_nil_singleton (θ : List (Fin 1) → List (Fin 1) → ℚ)
    (h : IsCanonicalSeries 1 (CartanDatum.typeA 1) θ) : θ [] [0] = 0 :=
  apply_eq_zero h (by simp)

end Values

end Published3.QuantumGroup.WordPairingSanity

end
