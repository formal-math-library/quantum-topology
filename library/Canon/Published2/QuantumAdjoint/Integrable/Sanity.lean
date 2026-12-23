import Canon.Published2.QuantumAdjoint.Integrable
import Canon.Published2.QuantumAdjoint.Sanity

/-!
# Tests for integrable elements

* The scalars are integrable.  In rank one `K` is, and `F` is only if `E` is nilpotent.
* Products of integrable elements are integrable.
* All weight vectors of a finite-dimensional algebra are integrable.
* The vectors of a module, as maps from the trivial module, are integrable if and only if they are
  so in the usual sense.
* In the representation of `U_q(𝔰𝔩₂)` on functions on `ℤ` by a shift, `F` is not integrable.
-/

namespace Published2.QuantumAdjoint.IntegrableSanity

open QuantumGroup QuantumAdjoint QuantumAdjointSanity

variable {I : Type*} {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A] {Λ : Type*}
  [AddCommGroup Λ] {C : CartanDatum I} {q : kˣ} {R : LatticeDatum C Λ} {E F : I → A} {K : I → Aˣ}

/-- The conditions on an integrable element. -/
theorem mem_integrablePart {μ : Λ} {y : A} : y ∈ integrablePart q R E F K μ ↔
    y ∈ weightSpace q R K μ ∧
      ∀ i, (∃ n, ((adE k (E i) (K i)) ^ n) y = 0) ∧ ∃ n, ((adF k (F i) (K i)) ^ n) y = 0 := by
  simp [integrablePart]

/-- The scalars are integrable of weight `0`. -/
theorem one_mem : (1 : A) ∈ integrablePart q R E F K 0 :=
  mem_integrablePart.2 ⟨fun i => by rw [mul_one, Units.mul_inv, map_zero, zpow_zero, Units.val_one,
    one_smul], fun i => ⟨⟨1, by simp [adE]⟩, ⟨1, by simp [adF]⟩⟩⟩

/-- `K⁻¹` and `E` commute up to a scalar. -/
theorem inv_pow_mul_E (h : ChevalleyRelations q C E F K) (i : I) (b : ℕ) :
    (↑(K i ^ b)⁻¹ : A) * E i =
      ((((q ^ C.d i) ^ (2 : ℤ))⁻¹ ^ b : kˣ) : k) • (E i * ↑(K i ^ b)⁻¹) := by
  have h1 : (↑(K i)⁻¹ : A) * E i = ((((q ^ C.d i) ^ (2 : ℤ))⁻¹ : kˣ) : k) • (E i * ↑(K i)⁻¹) := by
    rw [Units.inv_mul_eq_iff_eq_mul, mul_smul_comm, ← mul_assoc, h.K_mul_E, C.cartan_diag,
      smul_smul, Units.inv_mul, one_smul]
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, mul_inv_rev, Units.val_mul, mul_assoc, ih, mul_smul_comm, ← mul_assoc, h1,
      smul_mul_assoc, smul_smul, mul_assoc, pow_succ, Units.val_mul]

/-- The adjoint action of `E` on monomials in `E` and `K⁻¹`. -/
theorem adE_pow_mul (h : ChevalleyRelations q C E F K) (i : I) (a b : ℕ) :
    adE k (E i) (K i) (E i ^ a * ↑(K i ^ b)⁻¹) =
      (1 - ((((q ^ C.d i) ^ (2 : ℤ))⁻¹ ^ b : kˣ) : k)) • (E i ^ (a + 1) * ↑(K i ^ (b + 1))⁻¹) := by
  change (E i * (E i ^ a * ↑(K i ^ b)⁻¹) - E i ^ a * ↑(K i ^ b)⁻¹ * E i) * ↑(K i)⁻¹ = _
  rw [mul_assoc (E i ^ a), inv_pow_mul_E h, mul_smul_comm, ← mul_assoc, ← mul_assoc, ← pow_succ,
    ← pow_succ', sub_mul, smul_mul_assoc, mul_assoc, ← Units.val_mul, ← mul_inv_rev, ← pow_succ',
    sub_smul, one_smul]

/-- In rank one `K` is integrable. -/
theorem K_mem [Subsingleton I] (h : ChevalleyRelations q C E F K) (i : I) :
    (K i : A) ∈ integrablePart q R E F K 0 := by
  refine mem_integrablePart.2 ⟨K_mem_weightSpace h i, fun j => ?_⟩
  rw [Subsingleton.elim j i]
  refine ⟨⟨2, ?_⟩, ⟨2, ?_⟩⟩
  · have h1 : adE k (E i) (K i) (K i) = (1 - (((q ^ C.d i) ^ C.cartan i i : kˣ) : k)) • E i := by
      change (E i * K i - K i * E i) * ↑(K i)⁻¹ = _
      rw [sub_mul, Units.mul_inv_cancel_right, h.K_mul_E, sub_smul, one_smul]
    rw [pow_two, Module.End.mul_apply, h1, map_smul, show adE k (E i) (K i) (E i) = 0 by simp [adE],
      smul_zero]
  · have hF : (K i : A) * F i = (((q ^ C.d i) ^ (-C.cartan i i) : kˣ) : k) • (F i * K i) := by
      rw [← smul_mul_assoc, ← h.K_mul_F, Units.inv_mul_cancel_right]
    have h1 : adF k (F i) (K i) (K i) =
        (1 - (((q ^ C.d i) ^ (-C.cartan i i) : kˣ) : k)) • (F i * K i) := by
      change F i * K i - ↑(K i)⁻¹ * K i * K i * F i = _
      rw [Units.inv_mul, one_mul, hF, sub_smul, one_smul]
    have h2 : adF k (F i) (K i) (F i * K i) = 0 := by
      change F i * (F i * K i) - ↑(K i)⁻¹ * (F i * K i) * K i * F i = 0
      rw [← mul_assoc (↑(K i)⁻¹ : A) (F i), inv_mul_F_mul h i i, mul_assoc _ (K i : A), hF,
        smul_mul_smul_comm, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
        one_smul, sub_self]
    rw [pow_two, Module.End.mul_apply, h1, map_smul, h2, smul_zero]

/-- If `F` is integrable, then `E` is nilpotent. -/
theorem isNilpotent_of_F_mem (h : ChevalleyRelations q C E F K) (hq : ¬ IsOfFinOrder q) {i : I}
    {μ : Λ} (hF : F i ∈ integrablePart q R E F K μ) : IsNilpotent (E i) := by
  have hv : ¬ IsOfFinOrder ((q ^ C.d i) ^ (2 : ℤ))⁻¹ := fun hv => hq (by
    have h1 := isOfFinOrder_inv_iff.1 hv
    rw [zpow_ofNat] at h1
    exact (h1.of_pow two_ne_zero).of_pow (C.d_pos i).ne')
  set c := ((q ^ C.d i) ^ (2 : ℤ))⁻¹
  have hc : ∀ b : ℕ, b ≠ 0 → 1 - ((c ^ b : kˣ) : k) ≠ 0 := fun b hb h0 =>
    hv (isOfFinOrder_iff_pow_eq_one.2 ⟨b, Nat.pos_of_ne_zero hb, Units.ext (sub_eq_zero.1 h0).symm⟩)
  obtain ⟨n, hn⟩ := ((mem_integrablePart.1 hF).2 i).1
  have hpow : ∀ n : ℕ, ∃ d : k, d ≠ 0 ∧
      ((adE k (E i) (K i)) ^ n) (↑(K i ^ 2)⁻¹ : A) = d • (E i ^ n * ↑(K i ^ (n + 2))⁻¹) := by
    intro n
    induction n with
    | zero => exact ⟨1, one_ne_zero, by simp⟩
    | succ n ih =>
      obtain ⟨d, hd, e⟩ := ih
      refine ⟨d * (1 - ((c ^ (n + 2) : kˣ) : k)), mul_ne_zero hd (hc _ (by omega)), ?_⟩
      rw [pow_succ', Module.End.mul_apply, e, map_smul, adE_pow_mul h, smul_smul, add_right_comm]
  obtain ⟨d, hd, e⟩ := hpow (n + 1)
  set w := ((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ) with hw
  have hw0 : w ≠ 0 := fun h0 => hc 1 one_ne_zero (by
    have h1 := Units.ext (sub_eq_zero.1 (hw.symm.trans h0))
    have h2 : c = 1 := inv_eq_one.2 (by
      rw [zpow_ofNat, pow_two]
      nth_rw 1 [h1]
      exact inv_mul_cancel _)
    rw [pow_one, h2, Units.val_one, sub_self])
  have hEF : adE k (E i) (K i) (F i) = w⁻¹ • (1 - (↑(K i ^ 2)⁻¹ : A)) := by
    change (E i * F i - F i * E i) * ↑(K i)⁻¹ = _
    rw [h.E_mul_F_self, smul_mul_assoc, sub_mul, Units.mul_inv, ← Units.val_mul, ← mul_inv_rev,
      pow_two]
  have h1 : ((adE k (E i) (K i)) ^ (n + 1)) 1 = 0 := by
    rw [pow_succ, Module.End.mul_apply, show adE k (E i) (K i) 1 = 0 by simp [adE], map_zero]
  have h2 : ((adE k (E i) (K i)) ^ (n + 1)) (adE k (E i) (K i) (F i)) = 0 := by
    rw [← Module.End.mul_apply, ← pow_succ, show n + 1 + 1 = 2 + n by omega, pow_add,
      Module.End.mul_apply, hn, map_zero]
  rw [hEF, map_smul, map_sub, h1, zero_sub, e, smul_neg, neg_eq_zero, smul_smul,
    smul_eq_zero_iff_right (mul_ne_zero (inv_ne_zero hw0) hd), Units.mul_left_eq_zero] at h2
  exact ⟨n + 1, h2⟩

/-- An operator that shifts the eigenvalues of another one maps eigenvectors to eigenvectors. -/
theorem apply_pow {V : Type*} [AddCommGroup V] [Module k V] {S T : Module.End k V} {c t : kˣ}
    (h : ∀ y, T (S y) = (c : k) • S (T y)) {y : V} (hy : T y = (t : k) • y) (n : ℕ) :
    T ((S ^ n) y) = ((c ^ n * t : kˣ) : k) • (S ^ n) y := by
  induction n with
  | zero => simpa using hy
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, h, ih, map_smul, smul_smul, ← Units.val_mul, pow_succ',
      mul_assoc]

/-- Such an operator is nilpotent on eigenvectors of a finite-dimensional space if the factor is no
root of unity. -/
theorem exists_pow_eq_zero {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {S T : Module.End k V} {c t : kˣ} (hc : ¬ IsOfFinOrder c) (h : ∀ y, T (S y) = (c : k) • S (T y))
    {y : V} (hy : T y = (t : k) • y) : ∃ n, (S ^ n) y = 0 := by
  by_contra! hne
  have hinj : Function.Injective fun n : ℕ => ((c ^ n * t : kˣ) : k) := fun m n e =>
    injective_pow_iff_not_isOfFinOrder.2 hc (mul_right_cancel (Units.ext e))
  have := (Module.End.eigenvectors_linearIndependent' T _ hinj (fun n => (S ^ n) y) fun n =>
    ⟨Module.End.mem_eigenspace_iff.2 (apply_pow h hy n), hne n⟩).finite
  exact not_finite ℕ

/-- Conjugation by `K` shifts the adjoint action of `E`. -/
theorem adK_adE (h : ChevalleyRelations q C E F K) (i : I) (y : A) :
    (adK k (K i)).val (adE k (E i) (K i) y) = (((q ^ C.d i) ^ C.cartan i i : kˣ) : k) •
      adE k (E i) (K i) ((adK k (K i)).val y) := by
  have h1 := (chevalleyRelations_ad h).K_mul_E i i
  rw [Units.mul_inv_eq_iff_eq_mul, smul_mul_assoc] at h1
  exact LinearMap.congr_fun h1 y

/-- Conjugation by `K` shifts the adjoint action of `F`. -/
theorem adK_adF (h : ChevalleyRelations q C E F K) (i : I) (y : A) :
    (adK k (K i)).val (adF k (F i) (K i) y) = (((q ^ C.d i) ^ (-C.cartan i i) : kˣ) : k) •
      adF k (F i) (K i) ((adK k (K i)).val y) := by
  have h1 := (chevalleyRelations_ad h).K_mul_F i i
  rw [Units.mul_inv_eq_iff_eq_mul, smul_mul_assoc] at h1
  exact LinearMap.congr_fun h1 y

/-- Weight vectors are eigenvectors of the conjugations. -/
theorem adK_apply {μ : Λ} {y : A} (hy : y ∈ weightSpace q R K μ) (i : I) :
    (adK k (K i)).val y = ((q ^ R.pairing i μ : kˣ) : k) • y :=
  (mul_assoc _ _ _).symm.trans (hy i)

/-- All weight vectors of a finite-dimensional algebra are integrable, for `q` no root of unity. -/
theorem integrablePart_eq_weightSpace [FiniteDimensional k A] (h : ChevalleyRelations q C E F K)
    (hq : ¬ IsOfFinOrder q) (μ : Λ) : integrablePart q R E F K μ = weightSpace q R K μ := by
  refine le_antisymm inf_le_left fun y hy => mem_integrablePart.2 ⟨hy, fun i => ?_⟩
  have hv : ¬ IsOfFinOrder ((q ^ C.d i) ^ C.cartan i i) := fun hv => hq (by
    rw [C.cartan_diag, zpow_ofNat] at hv
    exact (hv.of_pow two_ne_zero).of_pow (C.d_pos i).ne')
  exact ⟨exists_pow_eq_zero hv (adK_adE h i) (adK_apply hy i),
    exists_pow_eq_zero (by rwa [zpow_neg, isOfFinOrder_inv_iff]) (adK_adF h i) (adK_apply hy i)⟩

/-- An operator that obeys a twisted Leibniz rule is nilpotent on a product if it is on both
factors. -/
theorem exists_pow_mul_eq_zero {T : Module.End k A} {y z : A} {s t : ℕ → k}
    (h : ∀ a b, T ((T ^ a) y * (T ^ b) z) =
      s b • ((T ^ (a + 1)) y * (T ^ b) z) + t a • ((T ^ a) y * (T ^ (b + 1)) z))
    (hy : ∃ n, (T ^ n) y = 0) (hz : ∃ n, (T ^ n) z = 0) : ∃ n, (T ^ n) (y * z) = 0 := by
  obtain ⟨n, hn⟩ := hy
  obtain ⟨m, hm⟩ := hz
  suffices H : ∀ N a b, n + m ≤ N + a + b → (T ^ N) ((T ^ a) y * (T ^ b) z) = 0 from
    ⟨n + m, H _ 0 0 le_rfl⟩
  intro N
  induction N with
  | zero =>
    intro a b hab
    rcases le_or_gt n a with ha | ha
    · rw [Module.End.pow_map_zero_of_le ha hn, zero_mul, map_zero]
    · rw [Module.End.pow_map_zero_of_le (by omega : m ≤ b) hm, mul_zero, map_zero]
  | succ N ih =>
    intro a b hab
    rw [pow_succ, Module.End.mul_apply, h, map_add, map_smul, map_smul, ih _ _ (by omega),
      ih _ _ (by omega), smul_zero, smul_zero, add_zero]

/-- Products of integrable elements are integrable. -/
theorem mul_mem (h : ChevalleyRelations q C E F K) {μ ν : Λ} {y z : A}
    (hy : y ∈ integrablePart q R E F K μ) (hz : z ∈ integrablePart q R E F K ν) :
    y * z ∈ integrablePart q R E F K (μ + ν) := by
  rw [mem_integrablePart] at *
  refine ⟨mul_mem_weightSpace hy.1 hz.1, fun i => ⟨exists_pow_mul_eq_zero (t := fun _ => 1)
    (s := fun b => (((q ^ C.d i) ^ C.cartan i i) ^ b * q ^ R.pairing i ν : kˣ)) (fun a b => ?_)
    (hy.2 i).1 (hz.2 i).1, exists_pow_mul_eq_zero (s := fun _ => 1)
    (t := fun a => ((((q ^ C.d i) ^ (-C.cartan i i)) ^ a * q ^ R.pairing i μ)⁻¹ : kˣ))
    (fun a b => ?_) (hy.2 i).2 (hz.2 i).2⟩⟩
  · have h1 : ∀ y z : A, adE k (E i) (K i) (y * z) =
        adE k (E i) (K i) y * (adK k (K i)).val z + y * adE k (E i) (K i) z := fun y z => by
      change (E i * (y * z) - y * z * E i) * ↑(K i)⁻¹ = (E i * y - y * E i) * ↑(K i)⁻¹ *
        (K i * (z * ↑(K i)⁻¹)) + y * ((E i * z - z * E i) * ↑(K i)⁻¹)
      simp only [sub_mul, mul_sub, mul_assoc, Units.inv_mul_cancel_left]
      abel
    rw [h1, apply_pow (adK_adE h i) (adK_apply hz.1 i), mul_smul_comm, one_smul, pow_succ' _ a,
      pow_succ' _ b, Module.End.mul_apply, Module.End.mul_apply]
  · have h1 : ∀ y z : A, adF k (F i) (K i) (y * z) =
        adF k (F i) (K i) y * z + (adK k (K i)).inv y * adF k (F i) (K i) z := fun y z => by
      change F i * (y * z) - ↑(K i)⁻¹ * (y * z) * K i * F i =
        (F i * y - ↑(K i)⁻¹ * y * K i * F i) * z +
          ↑(K i)⁻¹ * (y * K i) * (F i * z - ↑(K i)⁻¹ * z * K i * F i)
      simp only [sub_mul, mul_sub, mul_assoc, Units.mul_inv_cancel_left]
      abel
    have h2 : ∀ {x : A} {c : kˣ}, (adK k (K i)).val x = (c : k) • x →
        (adK k (K i)).inv x = ((c⁻¹ : kˣ) : k) • x := fun {x c} hx => by
      have h3 := congrArg (adK k (K i)).inv hx
      rw [← Module.End.mul_apply, (adK k (K i)).inv_val, Module.End.one_apply, map_smul] at h3
      conv_rhs => rw [h3, smul_smul, Units.inv_mul, one_smul]
    rw [h1, h2 (apply_pow (adK_adF h i) (adK_apply hy.1 i) a), smul_mul_assoc, one_smul,
      pow_succ' _ a, pow_succ' _ b, Module.End.mul_apply, Module.End.mul_apply]

section Vector

variable {I : Type*} {k : Type*} [Field k] {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {q : kˣ}
  {R : LatticeDatum C Λ} {V : Type*} [AddCommGroup V] [Module k V]

/-- A vector of a module as a map from the trivial module `k`, inside the endomorphisms of
`V × k`. -/
def vec (m : V) : Module.End k (V × k) :=
  LinearMap.inl k V k ∘ₗ LinearMap.toSpanSingleton k V m ∘ₗ LinearMap.snd k V k

/-- The action of a generator `K` on `V × k`. -/
def extK (K : (Module.End k V)ˣ) : (Module.End k (V × k))ˣ where
  val := K.val.prodMap 1
  inv := K.inv.prodMap 1
  val_inv := by rw [LinearMap.prodMap_mul, K.val_inv, mul_one, LinearMap.prodMap_one]
  inv_val := by rw [LinearMap.prodMap_mul, K.inv_val, mul_one, LinearMap.prodMap_one]

/-- A vector of a module is integrable in the algebra of endomorphisms if and only if it is a weight
vector on which all raising and lowering operators are nilpotent. -/
theorem vec_mem_iff {E F : I → Module.End k V} {K : I → (Module.End k V)ˣ} {μ : Λ} {m : V} :
    vec m ∈ integrablePart q R (fun i => (E i).prodMap 0) (fun i => (F i).prodMap 0)
      (fun i => extK (K i)) μ ↔ ∀ i, (K i).val m = ((q ^ R.pairing i μ : kˣ) : k) • m ∧
        (∃ n, (E i ^ n) m = 0) ∧ ∃ n, (F i ^ n) m = 0 := by
  have hinj : ∀ m m' : V, vec (k := k) m = vec m' ↔ m = m' := fun m m' =>
    ⟨fun h => by simpa [vec] using LinearMap.congr_fun h (0, 1), fun h => h ▸ rfl⟩
  have hE : ∀ i (m : V), adE k ((E i).prodMap 0) (extK (K i)) (vec m) = vec (E i m) := fun i m => by
    change ((E i).prodMap 0 * vec m - vec m * (E i).prodMap 0) * (K i).inv.prodMap 1 = _
    ext <;> simp [vec]
  have hF : ∀ i (m : V), adF k ((F i).prodMap 0) (extK (K i)) (vec m) = vec (F i m) := fun i m => by
    change (F i).prodMap 0 * vec m - (K i).inv.prodMap 1 * vec m * (K i).val.prodMap 1 *
      (F i).prodMap 0 = _
    ext <;> simp [vec]
  have hK : ∀ i, (extK (K i)).val * vec m * (extK (K i)).inv = vec ((K i).val m) := fun i => by
    change (K i).val.prodMap 1 * vec m * (K i).inv.prodMap 1 = _
    ext <;> simp [vec]
  have hpow : ∀ {S : Module.End k (Module.End k (V × k))} {T : Module.End k V},
      (∀ m, S (vec m) = vec (T m)) → ∀ n, (S ^ n) (vec m) = 0 ↔ (T ^ n) m = 0 := by
    intro S T h n
    have h1 : ∀ m, (S ^ n) (vec m) = vec ((T ^ n) m) := by
      induction n with
      | zero => exact fun m => rfl
      | succ n ih =>
        exact fun m => by rw [pow_succ, Module.End.mul_apply, h, ih, pow_succ, Module.End.mul_apply]
    rw [h1, ← hinj, show vec (k := k) (0 : V) = 0 by ext <;> simp [vec]]
  have hs : ∀ c : k, c • vec (k := k) m = vec (c • m) := fun c => by ext <;> simp [vec]
  rw [mem_integrablePart]
  simp only [hpow (hE _), hpow (hF _), forall_and]
  refine and_congr_left' (forall_congr' fun i => ?_)
  rw [← hinj, ← hs, ← hK]
  rfl

end Vector

section Shift

/-- The parameter `2`. -/
noncomputable abbrev two : ℚˣ := Units.mk0 2 two_ne_zero

/-- `K` multiplies a function on `ℤ` by `4 ^ n`. -/
noncomputable def shiftK : (Module.End ℚ (ℤ → ℚ))ˣ where
  val := LinearMap.mulLeft ℚ fun n => 4 ^ n
  inv := LinearMap.mulLeft ℚ fun n => 4 ^ (-n)
  val_inv := by
    ext f n
    change 4 ^ n * (4 ^ (-n) * f n) = f n
    rw [← mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, one_mul]
  inv_val := by
    ext f n
    change 4 ^ (-n) * (4 ^ n * f n) = f n
    rw [← mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, one_mul]

/-- `E` shifts a function on `ℤ`. -/
def shiftE : Module.End ℚ (ℤ → ℚ) := LinearMap.funLeft ℚ ℚ fun n => n - 1

/-- `F` shifts a function on `ℤ` back and multiplies it by a function. -/
noncomputable def shiftF : Module.End ℚ (ℤ → ℚ) :=
  LinearMap.mulLeft ℚ (fun n => -(2 * 4 ^ n + 2⁻¹ * 4 ^ (-n)) * (4 / 9)) ∘ₗ
    LinearMap.funLeft ℚ ℚ fun n => n + 1

/-- The operators are a representation of `U_q(𝔰𝔩₂)` at `q = 2`. -/
theorem chevalleyRelations_shift : ChevalleyRelations two (CartanDatum.typeA 1) (fun _ => shiftE)
    (fun _ => shiftF) fun _ => shiftK := by
  have hK : ∀ (f : ℤ → ℚ) n, shiftK.val f n = 4 ^ n * f n := fun _ _ => rfl
  have hK' : ∀ (f : ℤ → ℚ) n, shiftK.inv f n = 4 ^ (-n) * f n := fun _ _ => rfl
  have hE : ∀ (f : ℤ → ℚ) n, shiftE f n = f (n - 1) := fun _ _ => rfl
  have hF : ∀ (f : ℤ → ℚ) n, shiftF f n =
    -(2 * 4 ^ n + 2⁻¹ * 4 ^ (-n)) * (4 / 9) * f (n + 1) := fun _ _ => rfl
  have hd : ∀ i, (CartanDatum.typeA 1).d i = 1 := fun _ => rfl
  refine ⟨fun i j => rfl, fun i j => ?_, fun i j => ?_, fun i => ?_,
    fun i j hij => absurd (Subsingleton.elim i j) hij,
    fun i j hij => absurd (Subsingleton.elim i j) hij,
    fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  · ext f n
    change shiftK.val (shiftE (shiftK.inv f)) n = _
    rw [Subsingleton.elim j i, CartanDatum.cartan_diag, hd, hK, hE, hK', LinearMap.smul_apply,
      Pi.smul_apply, hE, ← mul_assoc, ← zpow_add₀ (by norm_num)]
    norm_num
  · ext f n
    change shiftK.val (shiftF (shiftK.inv f)) n = _
    rw [Subsingleton.elim j i, CartanDatum.cartan_diag, hd, hK, hF, hK', LinearMap.smul_apply,
      Pi.smul_apply, hF, neg_add n, zpow_add₀ (by norm_num : (4 : ℚ) ≠ 0), zpow_neg]
    have h4 : (4 : ℚ) ^ n ≠ 0 := zpow_ne_zero _ (by norm_num)
    norm_num
    field_simp
  · ext f n
    change shiftE (shiftF f) n - shiftF (shiftE f) n = _ * (shiftK.val f n - shiftK.inv f n)
    rw [hE, hF, hF, hE, hK, hK', hd, sub_add_cancel, add_sub_cancel_right,
      zpow_sub₀ (by norm_num : (4 : ℚ) ≠ 0), neg_sub, zpow_sub₀ (by norm_num : (4 : ℚ) ≠ 0),
      zpow_neg]
    have h4 : (4 : ℚ) ^ n ≠ 0 := zpow_ne_zero _ (by norm_num)
    norm_num
    field_simp
    ring

/-- `F` is not integrable in this representation. -/
theorem shiftF_notMem (μ : Fin 1 →₀ ℤ) :
    shiftF ∉ integrablePart two (RootDatum.rootLattice (CartanDatum.typeA 1)) (fun _ => shiftE)
      (fun _ => shiftF) (fun _ => shiftK) μ := fun h => by
  have hq : ¬ IsOfFinOrder two := fun h => by
    obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    have e' : (2 : ℚ) ^ n = 1 := congrArg Units.val e
    exact absurd ((pow_eq_one_iff_of_nonneg (by norm_num) hn.ne').1 e') (by norm_num)
  obtain ⟨n, hn⟩ := isNilpotent_of_F_mem (i := 0) chevalleyRelations_shift hq h
  have h1 : ∀ n : ℕ, (shiftE ^ n) 1 = 1 := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, Module.End.mul_apply]; exact ih
  exact one_ne_zero ((h1 n).symm.trans (by rw [hn]; rfl))

end Shift

end Published2.QuantumAdjoint.IntegrableSanity
