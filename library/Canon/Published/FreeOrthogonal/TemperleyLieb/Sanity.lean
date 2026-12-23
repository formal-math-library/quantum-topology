import Canon.Lemmas.Links.FreeOrthogonal.TemperleyLieb
import Canon.Published.FreeOrthogonal.TemperleyLieb

/-!
# Tests for the Temperley–Lieb operators of a free orthogonal quantum group

* They intertwine the tensor powers of the fundamental corepresentation of `O⁺(F)`.
* There are none between tensor powers of different parity.
* The Temperley–Lieb relations: with `e₁ = t t* ⊗ 1` and `e₂ = 1 ⊗ t t*`, for `t = t_F`, one has
  `e₁ e₂ e₁ = c² e₁` if `F F̄ = c`.
* For the identity matrix with `n = 2`: the operators between small tensor powers; the flip of two
  tensor factors is not one of them.
-/

namespace Published.TemperleyLiebSanity

open FreeOrthogonal Matrix

variable {n k l : ℕ}

/-! ### Intertwiners -/

/-- The Temperley–Lieb operators are intertwiners between the tensor powers of the fundamental
corepresentation of the free orthogonal quantum group `O⁺(F)`. -/
theorem map_mul_wordPower_fund (F : GL (Fin n) ℂ) {T : Matrix (Fin l → Fin n) (Fin k → Fin n) ℂ}
    (hT : T ∈ temperleyLieb F.1 k l) :
    T.map (algebraMap ℂ _) * wordPower (CompactMatrixQuantumGroup.freeOrthogonal F).fund k =
      wordPower (CompactMatrixQuantumGroup.freeOrthogonal F).fund l * T.map (algebraMap ℂ _) :=
  map_mul_wordPower (CompactMatrixQuantumGroup.FreeOrthogonal.fundMatrix_spec F).1
    (CompactMatrixQuantumGroup.FreeOrthogonal.fundMatrix_spec F).2 hT

/-- The tensor powers of a unitary complex matrix `g` with `g F = F ḡ` commute with the
Temperley–Lieb operators. -/
theorem mul_wordPower {F g : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ unitary (Matrix (Fin n) (Fin n) ℂ))
    (hF : g * F = F * g.map star) {T : Matrix (Fin l → Fin n) (Fin k → Fin n) ℂ}
    (hT : T ∈ temperleyLieb F k l) : T * wordPower g k = wordPower g l * T := by
  simpa using map_mul_wordPower (B := ℂ) hg (by simpa using hF) hT

theorem wordPower_smul_one (c : ℂ) (k : ℕ) :
    wordPower (c • (1 : Matrix (Fin n) (Fin n) ℂ)) k = c ^ k • 1 := by
  ext w z
  simp only [wordPower, of_apply, List.prod_ofFn, Matrix.smul_apply, one_apply, smul_eq_mul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_ite_zero, one_pow, Finset.mem_univ, true_imp_iff, funext_iff]

/-- There are no Temperley–Lieb operators between tensor powers of different parity. -/
theorem temperleyLieb_eq_bot (F : Matrix (Fin n) (Fin n) ℂ) (h : Odd (k + l)) :
    temperleyLieb F k l = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun T hT => Matrix.ext fun w z => by_contra fun h0 => ?_
  have h1 := mul_wordPower (g := (-1 : ℂ) • 1) (by simp [Unitary.mem_iff])
    (by ext i j; simp [Matrix.mul_apply, one_apply]) hT
  rw [wordPower_smul_one, wordPower_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.one_mul] at h1
  have h2 : (-1 : ℂ) ^ k = (-1) ^ l := mul_right_cancel₀ h0 (congrFun (congrFun h1 w) z)
  have h3 : (-1 : ℂ) ^ (k + l) = -1 := h.neg_one_pow
  rw [pow_add, h2, ← mul_pow, neg_one_mul, neg_neg, one_pow] at h3
  norm_num at h3

/-! ### The Temperley–Lieb relations -/

/-- The entries of the vector `t_F`. -/
theorem cupMatrix_zero_zero (F : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) (z : Fin 0 → Fin n) :
    cupMatrix F 0 0 ![a, b] z = F b a :=
  toMatrix_cupAt_zero_zero F a b z

/-- The entries of `t_F ⊗ 1`. -/
theorem cupMatrix_zero_one (F : Matrix (Fin n) (Fin n) ℂ) (a b c d : Fin n) :
    cupMatrix F 0 1 ![a, b, c] ![d] = if c = d then F b a else 0 :=
  toMatrix_cupAt_zero_one F a b c d

/-- The entries of `1 ⊗ t_F`. -/
theorem cupMatrix_one_zero (F : Matrix (Fin n) (Fin n) ℂ) (a b c d : Fin n) :
    cupMatrix F 1 0 ![a, b, c] ![d] = if a = d then F c b else 0 :=
  toMatrix_cupAt_one_zero F a b c d

theorem exists_eq_one (x : Fin 1 → Fin n) : ∃ a, x = ![a] :=
  ⟨x 0, funext fun i => by rw [Subsingleton.elim i 0]; rfl⟩

theorem sum_three (f : (Fin 3 → Fin n) → ℂ) : ∑ w, f w = ∑ a, ∑ b, ∑ c, f ![a, b, c] :=
  (sum_cons f).trans (Finset.sum_congr rfl fun _ _ => sum_two _)

/-- The conjugate equation `(t* ⊗ 1) (1 ⊗ t) = c` for `t = t_F`, if `F F̄ = c`. -/
theorem conjTranspose_cupMatrix_mul_cupMatrix {F : GL (Fin n) ℂ} {c : ℝ}
    (hF : IsAdmissibleParameter F c) :
    (cupMatrix F.1 0 1)ᴴ * cupMatrix F.1 1 0 = (c : ℂ) • (1 : Matrix (Fin 1 → Fin n) _ ℂ) := by
  ext x y
  obtain ⟨x, rfl⟩ := exists_eq_one x
  obtain ⟨y, rfl⟩ := exists_eq_one y
  have h := congrFun (congrFun hF x) y
  rw [Matrix.mul_apply] at h
  refine (sum_three _).trans (Eq.trans ?_ (h.trans ?_))
  · simp [conjTranspose_apply, cupMatrix_zero_one, cupMatrix_one_zero, apply_ite, mul_comm]
  · simp [one_apply]

/-- The Temperley–Lieb relation `e₁ e₂ e₁ = c² e₁` for the operators `e₁ = t t* ⊗ 1` and
`e₂ = 1 ⊗ t t*` on the third tensor power, with `t = t_F` and `F F̄ = c`. -/
theorem temperleyLieb_relation {F : GL (Fin n) ℂ} {c : ℝ} (hF : IsAdmissibleParameter F c)
    {e₁ e₂ : Matrix (Fin 3 → Fin n) (Fin 3 → Fin n) ℂ}
    (h₁ : e₁ = cupMatrix F.1 0 1 * (cupMatrix F.1 0 1)ᴴ)
    (h₂ : e₂ = cupMatrix F.1 1 0 * (cupMatrix F.1 1 0)ᴴ) :
    e₁ ∈ temperleyLieb F.1 3 3 ∧ e₂ ∈ temperleyLieb F.1 3 3 ∧
      e₁ * e₂ * e₁ = (c ^ 2 : ℂ) • e₁ := by
  have h := conjTranspose_cupMatrix_mul_cupMatrix hF
  have h' : (cupMatrix F.1 1 0)ᴴ * cupMatrix F.1 0 1 =
      (c : ℂ) • (1 : Matrix (Fin 1 → Fin n) _ ℂ) := by
    simpa using congrArg conjTranspose h
  have key : ∀ A B : Matrix (Fin 3 → Fin n) (Fin 1 → Fin n) ℂ, Aᴴ * B = (c : ℂ) • 1 →
      Bᴴ * A = (c : ℂ) • 1 → A * Aᴴ * (B * Bᴴ) * (A * Aᴴ) = (c ^ 2 : ℂ) • (A * Aᴴ) :=
    fun A B h h' => calc A * Aᴴ * (B * Bᴴ) * (A * Aᴴ)
        = A * (Aᴴ * B) * (Bᴴ * A) * Aᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [h, h', Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_one, smul_smul,
          Matrix.smul_mul, sq]
  subst h₁ h₂
  exact ⟨mul_mem_temperleyLieb cupMatrix_mem_temperleyLieb
    (conjTranspose_mem_temperleyLieb cupMatrix_mem_temperleyLieb),
    mul_mem_temperleyLieb cupMatrix_mem_temperleyLieb
    (conjTranspose_mem_temperleyLieb cupMatrix_mem_temperleyLieb), key _ _ h h'⟩

/-! ### The identity matrix -/

theorem wordPower_diagonal {B : Type*} [Semiring B] (d : Fin n → B) (k : ℕ) :
    wordPower (diagonal d) k = diagonal fun z => (List.ofFn fun i => d (z i)).prod := by
  ext w z
  rw [wordPower, of_apply, diagonal_apply]
  split_ifs with h
  · simp [h]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact List.prod_eq_zero (List.mem_ofFn.2 ⟨i, diagonal_apply_ne _ hi⟩)

/-- Let `d₁, …, dₙ` be self-adjoint involutions, which need not commute. A Temperley–Lieb operator
of the identity matrix takes the word `z` only to words `w` with the same product of involutions. -/
theorem smul_prod_eq {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {T : Matrix (Fin l → Fin n) (Fin k → Fin n) ℂ} (hT : T ∈ temperleyLieb 1 k l) {d : Fin n → B}
    (hd : ∀ i, star (d i) = d i) (hd' : ∀ i, d i * d i = 1) (w : Fin l → Fin n)
    (z : Fin k → Fin n) :
    T w z • (List.ofFn fun i => d (z i)).prod = T w z • (List.ofFn fun i => d (w i)).prod := by
  have h1 : (diagonal d).map star = diagonal d := by
    rw [diagonal_map (star_zero _)]
    simp [hd]
  have h := map_mul_wordPower (u := diagonal d)
    (by simp [Unitary.mem_iff, star_eq_conjTranspose, diagonal_conjTranspose, hd, hd'])
    (by simp [h1]) hT
  have h2 := congrFun (congrFun h w) z
  rw [wordPower_diagonal, wordPower_diagonal, mul_diagonal, diagonal_mul, map_apply,
    ← Algebra.commutes, ← Algebra.smul_def, ← Algebra.smul_def] at h2
  exact h2

/-- The entries of a Temperley–Lieb operator of the identity matrix on the second tensor power are
invariant under orthogonal matrices. -/
theorem sum_mul_eq {T : Matrix (Fin 2 → Fin n) (Fin 2 → Fin n) ℂ} (hT : T ∈ temperleyLieb 1 2 2)
    {g : Matrix (Fin n) (Fin n) ℝ} (hg : gᵀ * g = 1) (a b c d : Fin n) :
    ∑ x, ∑ y, T ![a, b] ![x, y] * (g x c * g y d) =
      ∑ x, ∑ y, g a x * g b y * T ![x, y] ![c, d] := by
  have h1 : (g.map Complex.ofReal).map star = g.map Complex.ofReal :=
    Matrix.ext fun _ _ => Complex.conj_ofReal _
  have h2 : star (g.map Complex.ofReal) = gᵀ.map Complex.ofReal :=
    Matrix.ext fun _ _ => Complex.conj_ofReal _
  have h3 : star (g.map Complex.ofReal) * g.map Complex.ofReal = 1 := by
    rw [h2]
    exact (Matrix.map_mul (f := Complex.ofRealHom)).symm.trans (by simp [hg])
  have h := mul_wordPower (Unitary.mem_iff.2 ⟨h3, mul_eq_one_comm.1 h3⟩)
    (by rw [Matrix.mul_one, Matrix.one_mul, h1]) hT
  have h2 := congrFun (congrFun h ![a, b]) ![c, d]
  simpa [Matrix.mul_apply, sum_two, wordPower_two] using h2

theorem exists_eq_two (x : Fin 2 → Fin n) : ∃ a b, x = ![a, b] :=
  ⟨x 0, x 1, funext fun i => by fin_cases i <;> rfl⟩

/-- The operator `t t*`, for `t = ∑ i, e_i ⊗ e_i`. -/
theorem of_mem_temperleyLieb :
    (of fun w z => if w 0 = w 1 ∧ z 0 = z 1 then 1 else 0 :
      Matrix (Fin 2 → Fin n) (Fin 2 → Fin n) ℂ) ∈ temperleyLieb 1 2 2 := by
  have h : (of fun w z => if w 0 = w 1 ∧ z 0 = z 1 then 1 else 0 :
      Matrix (Fin 2 → Fin n) (Fin 2 → Fin n) ℂ) = cupMatrix 1 0 0 * (cupMatrix 1 0 0)ᴴ := by
    ext w z
    obtain ⟨a, b, rfl⟩ := exists_eq_two w
    obtain ⟨c, d, rfl⟩ := exists_eq_two z
    refine Eq.trans ?_ (Fintype.sum_subsingleton (fun x : Fin 0 → Fin n =>
      cupMatrix 1 0 0 ![a, b] x * star (cupMatrix 1 0 0 ![c, d] x)) ![]).symm
    rw [cupMatrix_zero_zero, cupMatrix_zero_zero, mul_comm]
    simp [one_apply, ite_and, eq_comm]
  rw [h]
  exact mul_mem_temperleyLieb cupMatrix_mem_temperleyLieb
    (conjTranspose_mem_temperleyLieb cupMatrix_mem_temperleyLieb)

theorem eq_zero_of_two {T : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ}
    (hT : T ∈ temperleyLieb 1 2 2) (a b : Fin 2) (hab : a ≠ b) :
    T ![a, b] ![b, a] = 0 ∧ T ![a, a] ![a, b] = 0 ∧ T ![a, a] ![b, a] = 0 ∧
      T ![a, b] ![a, a] = 0 ∧ T ![b, a] ![a, a] = 0 := by
  have h := smul_prod_eq (B := Matrix (Fin 2) (Fin 2) ℂ) hT
    (d := ![!![0, 1; 1, 0], !![1, 0; 0, -1]])
    (fun i => by ext j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [star_apply])
    (fun i => by fin_cases i <;> simp [one_fin_two])
  have h0 := fun w z i j => congrFun (congrFun (h w z) i) j
  have h1 := h0 ![a, b] ![b, a] 0 1
  have h2 := h0 ![a, a] ![a, b] 0 0
  have h3 := h0 ![a, a] ![b, a] 0 0
  have h4 := h0 ![a, b] ![a, a] 0 0
  have h5 := h0 ![b, a] ![a, a] 0 0
  fin_cases a <;> fin_cases b <;> simp at hab h1 h2 h3 h4 h5 ⊢
  · exact ⟨self_eq_neg.1 h1, h2.symm, h3.symm, h4, h5⟩
  · exact ⟨neg_eq_self.1 h1, h2.symm, h3.symm, h4, h5⟩

/-- For the identity matrix with `n = 2`, the Temperley–Lieb operators on the second tensor power
are the linear combinations of the identity and of `t t*`, for `t = ∑ i, e_i ⊗ e_i`. -/
theorem mem_temperleyLieb_two_two_iff {T : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ} :
    T ∈ temperleyLieb 1 2 2 ↔
      ∃ α β : ℂ, T = α • 1 + β • of fun w z => if w 0 = w 1 ∧ z 0 = z 1 then 1 else 0 := by
  constructor
  · intro hT
    have h0 := eq_zero_of_two hT 0 1 (by decide)
    have h1 := eq_zero_of_two hT 1 0 (by decide)
    have hs := sum_mul_eq hT (g := !![0, 1; 1, 0])
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply])
    have hr := sum_mul_eq hT (g := !![3 / 5, 4 / 5; -(4 / 5), 3 / 5])
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> norm_num) 0 0 0 1
    have h2 := hs 0 0 1 1
    have h3 := hs 0 1 1 0
    have h4 := hs 0 0 0 0
    simp only [Fin.sum_univ_two] at h2 h3 h4 hr
    simp [h0, h1] at h2 h3 h4 hr
    have h5 : T ![0, 0] ![0, 0] = T ![0, 1] ![0, 1] + T ![0, 0] ![1, 1] := by
      linear_combination 25 / 12 * hr
    refine ⟨T ![0, 1] ![0, 1], T ![0, 0] ![1, 1], ?_⟩
    ext w z
    obtain ⟨a, b, rfl⟩ := exists_eq_two w
    obtain ⟨c, d, rfl⟩ := exists_eq_two z
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, of_apply, one_apply]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [h0, h1, ← h2, ← h3, ← h4, h5]
  · rintro ⟨α, β, rfl⟩
    exact add_mem (Submodule.smul_mem _ _ one_mem_temperleyLieb)
      (Submodule.smul_mem _ _ of_mem_temperleyLieb)

/-- The flip of two tensor factors commutes with the tensor square of every orthogonal matrix, but
it is not a Temperley–Lieb operator. -/
theorem flip_notMem_temperleyLieb :
    (of fun w z => if w 0 = z 1 ∧ w 1 = z 0 then 1 else 0 :
      Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) ∉ temperleyLieb 1 2 2 := fun h => by
  simpa using (eq_zero_of_two h 0 1 (by decide)).1

/-- The invariant bilinear forms are the multiples of the standard one: for the identity matrix with
`n = 2`, the Temperley–Lieb operators from the second tensor power to the scalars. -/
theorem mem_temperleyLieb_two_zero_iff {T : Matrix (Fin 0 → Fin 2) (Fin 2 → Fin 2) ℂ} :
    T ∈ temperleyLieb 1 2 0 ↔ ∃ c : ℂ, T = c • of fun _ z => if z 0 = z 1 then 1 else 0 := by
  constructor
  · intro hT
    obtain ⟨α, β, h⟩ := mem_temperleyLieb_two_two_iff.1
      (mul_mem_temperleyLieb (cupMatrix_mem_temperleyLieb (r := 0) (s := 0)) hT)
    have h1 : ∀ a b z, (if b = a then 1 else 0) * T ![] z =
        (α • 1 + β • of fun w z => if w 0 = w 1 ∧ z 0 = z 1 then 1 else 0 :
          Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) ![a, b] z := by
      intro a b z
      rw [← h]
      refine Eq.trans ?_ (Fintype.sum_subsingleton (fun x : Fin 0 → Fin 2 =>
        cupMatrix 1 0 0 ![a, b] x * T x z) ![]).symm
      rw [cupMatrix_zero_zero, one_apply]
    have h2 : α = 0 := by simpa using (h1 0 1 ![0, 1]).symm
    refine ⟨β, Matrix.ext fun w z => ?_⟩
    have h3 := h1 0 0 z
    rw [if_pos rfl, one_mul, h2, zero_smul, zero_add] at h3
    rw [Subsingleton.elim w ![], h3]
    simp
  · rintro ⟨c, rfl⟩
    have h : (of fun _ z => if z 0 = z 1 then 1 else 0 :
        Matrix (Fin 0 → Fin 2) (Fin 2 → Fin 2) ℂ) = (cupMatrix 1 0 0)ᴴ := by
      ext w z
      obtain ⟨a, b, rfl⟩ := exists_eq_two z
      refine Eq.trans ?_ (congrArg star (cupMatrix_zero_zero 1 a b w)).symm
      simp [one_apply, eq_comm]
    rw [h]
    exact Submodule.smul_mem _ _
      (conjTranspose_mem_temperleyLieb (cupMatrix_mem_temperleyLieb (r := 0) (s := 0)))

end Published.TemperleyLiebSanity
