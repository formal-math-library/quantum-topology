import Canon.RepresentationTheory.Modular.Demazure.Operator

namespace CoxeterSystem

open Matrix

variable {B W K : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) [Field K]
  [MulSemiringAction W K] (α : B → K)

/-- Not the library's main version. `Δ_w`, along a chosen reduced word for `w`, for any action and any
`α`. -/
noncomputable def demazureOpOld (w : W) : K → K :=
  cs.demazureWord α (cs.exists_isReduced w).choose

/-- Not the library's main version. The coefficients `b_w(w')` of `Δ_w`, along the chosen reduced word for
`w`, for any action and any `α`. -/
noncomputable def demazureCoeffOld (w : W) : W →₀ K :=
  cs.demazureCoeffWord α (cs.exists_isReduced w).choose

/-- As it stood:
A record copy of the row `demazureWord_cons`: `Δ_{i :: ω} = Δ_i ∘ Δ_ω`. -/
theorem demazureWord_cons_rec (i : B) (ω : List B) :
    cs.demazureWord α (i :: ω) = cs.demazure α i ∘ cs.demazureWord α ω := by rfl

/-- As it stood:
A record copy of the row `demazureCoeffWord_nil`: the empty word has coefficients `δ_1`. -/
theorem demazureCoeffWord_nil_rec : cs.demazureCoeffWord α [] = Finsupp.single 1 1 := by rfl

/-- As it stood:
A record copy of the row `demazureWord_eq_sum`: `Δ_ω(a) = Σ_{w'} b(w') w'(a)`. -/
theorem demazureWord_eq_sum_rec (ω : List B) (a : K) :
    cs.demazureWord α ω a = (cs.demazureCoeffWord α ω).sum fun u c => c * (u • a) := by
  induction ω with
  | nil =>
    simp only [demazureWord, List.foldr_nil, id_eq, demazureCoeffWord_nil_rec, one_smul,
      zero_mul, Finsupp.sum_single_index, one_mul]
  | cons i ω ih =>
    rw [demazureWord_cons_rec, Function.comp_apply, ih]
    show _ = Finsupp.sum ((α i)⁻¹ • (Finsupp.mapDomain (cs.simple i * ·)
      ((cs.demazureCoeffWord α ω).mapRange (cs.simple i • ·) (smul_zero _)) -
        cs.demazureCoeffWord α ω)) _
    rw [Finsupp.sum_smul_index' (fun _ => zero_mul _),
      Finsupp.sum_sub_index (fun _ _ _ => by simp only [smul_eq_mul]; ring),
      Finsupp.sum_mapDomain_index (fun _ => by simp only [smul_eq_mul, mul_zero, zero_mul])
        (fun _ _ _ => by simp only [smul_eq_mul]; ring),
      Finsupp.sum_mapRange_index (fun _ => by simp only [smul_eq_mul, mul_zero, zero_mul])]
    simp only [demazure, Finsupp.sum, Finset.smul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [smul_eq_mul, smul_mul', mul_smul]
    ring

/-- As it stood:
A record copy of the row `demazureWord_one`: `Δ_ω(1) = 1` for the empty word and `0`
otherwise. -/
theorem demazureWord_one_rec (ω : List B) :
    cs.demazureWord α ω 1 = if ω = [] then 1 else 0 := by
  induction ω with
  | nil => rfl
  | cons i ω ih =>
    rw [demazureWord_cons_rec, Function.comp_apply, ih, if_neg (List.cons_ne_nil i ω)]
    split_ifs <;> simp only [demazure, smul_one, smul_zero, sub_self, mul_zero]

/-- For the original definition `demazureOpOld`: `Δ_1 = id` (the reduced word of `1` is
empty). -/
theorem demazureOp_one_old : cs.demazureOpOld α 1 = id := by
  obtain ⟨h1, h2⟩ := (cs.exists_isReduced (1 : W)).choose_spec
  have hl : (cs.exists_isReduced (1 : W)).choose.length = 0 := by
    rw [← h1.eq, ← h2, length_one]
  rw [demazureOpOld, List.length_eq_zero_iff.mp hl]
  rfl

/-- For the original definition `demazureOpOld`: `Δ_w(a) = Σ_{w'} b_w(w') w'(a)`. -/
theorem demazureOp_eq_sum_old (w : W) (a : K) :
    cs.demazureOpOld α w a = (cs.demazureCoeffOld α w).sum fun u c => c * (u • a) :=
  cs.demazureWord_eq_sum_rec α _ a

/-- For the original definition `demazureOpOld`: `Δ_w(1) = δ_{w,1}`. -/
theorem demazureOp_apply_one_old [DecidableEq W] (w : W) :
    cs.demazureOpOld α w 1 = if w = 1 then 1 else 0 := by
  obtain ⟨hred, h1⟩ := (cs.exists_isReduced w).choose_spec
  rw [demazureOpOld]
  generalize (cs.exists_isReduced w).choose = ω at hred h1 ⊢
  rw [demazureWord_one_rec]
  subst h1
  rcases ω with _ | ⟨i, ω⟩
  · simp only [↓reduceIte, wordProd_nil]
  · have : cs.wordProd (i :: ω) ≠ 1 := by
      intro h
      rw [IsReduced, h, length_one] at hred
      simp only [List.length_cons, Nat.right_eq_add, Nat.add_eq_zero_iff,
        List.length_eq_zero_iff, one_ne_zero, and_false] at hred
    simp only [reduceCtorEq, ↓reduceIte, this]

/-- `Δ_{s_α} = Δ_α`, since the chosen reduced word of `s_α` is `[α]`
(`cs.simple` is injective in every Coxeter system; Mathlib has no lemma for it, so it is a
hypothesis). -/
theorem demazureOp_simple_old (hinj : Function.Injective cs.simple) (i : B) :
    cs.demazureOpOld α (cs.simple i) = cs.demazure α i := by
  obtain ⟨hred, h1⟩ := (cs.exists_isReduced (cs.simple i)).choose_spec
  rw [demazureOpOld]
  generalize (cs.exists_isReduced (cs.simple i)).choose = ω at hred h1 ⊢
  have hl : ω.length = 1 := by rw [← hred.eq, ← h1, length_simple]
  obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp hl
  rw [wordProd_singleton] at h1
  obtain rfl := hinj h1
  rfl

/-- `b_{s_α} = α⁻¹ (δ_{s_α} - δ_1)`. -/
theorem demazureCoeff_simple_old (hinj : Function.Injective cs.simple) (i : B) :
    cs.demazureCoeffOld α (cs.simple i) =
      (α i)⁻¹ • (Finsupp.single (cs.simple i) 1 - Finsupp.single 1 1) := by
  obtain ⟨hred, h1⟩ := (cs.exists_isReduced (cs.simple i)).choose_spec
  rw [demazureCoeffOld]
  generalize (cs.exists_isReduced (cs.simple i)).choose = ω at hred h1 ⊢
  have hl : ω.length = 1 := by rw [← hred.eq, ← h1, length_simple]
  obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp hl
  rw [wordProd_singleton] at h1
  obtain rfl := hinj h1
  simp only [demazureCoeffWord, List.foldr_cons, List.foldr_nil, Finsupp.mapRange_single,
    smul_one, Finsupp.mapDomain_single, mul_one]

variable [Fintype W] [DecidableEq W]

/-- Not the library's main version. The matrix `(b_w(w'))_{w, w'}` of the Demazure operators in the basis
`W`, for any action and any `α`. -/
noncomputable def demazureMatrixOld : Matrix W W K :=
  Matrix.of fun w u => cs.demazureCoeffOld α w u

/-- Not the library's main version. Kostant–Kumar's `η^w : W → K`, `η^w(v) = (b⁻¹)_{v, w}`, for any action
and any `α`. -/
noncomputable def kostantKumarOld (w : W) : W → K := fun v => (cs.demazureMatrixOld α)⁻¹ v w

/-- Not the library's main version. The coefficients `c_w(a)` of `F(a) = Σ_w c_w(a) η^w`, for any action
and any `α`. -/
noncomputable def kostantKumarCoeffOld (a : K) : W → K :=
  (Matrix.of fun v w => cs.kostantKumarOld α w v)⁻¹ *ᵥ MulAction.toFun W K a

/-- The duality `Σ_w η^w(v) b_w(u) = δ_{v,u}`, once the `b`-matrix is
invertible. -/
theorem kostantKumar_dual_old (h : IsUnit (cs.demazureMatrixOld α).det) (v u : W) :
    ∑ w, cs.kostantKumarOld α w v * cs.demazureCoeffOld α w u = if v = u then 1 else 0 := by
  have := congrFun (congrFun (Matrix.nonsing_inv_mul _ h) v) u
  simpa only [kostantKumarOld, demazureMatrixOld, Matrix.mul_apply, of_apply, Matrix.one_apply]
    using this

/-- The Kostant–Kumar expansion `v(a) = Σ_w Δ_w(a) η^w(v)`, once the `b`-matrix is
invertible. -/
theorem smul_eq_sum_demazureOp_kostantKumar_old (h : IsUnit (cs.demazureMatrixOld α).det)
    (v : W) (a : K) : v • a = ∑ w, cs.demazureOpOld α w a * cs.kostantKumarOld α w v := by
  have e : ∀ w, cs.demazureOpOld α w a = ∑ u, cs.demazureCoeffOld α w u * (u • a) := fun w => by
    rw [cs.demazureOp_eq_sum_old, Finsupp.sum_fintype]
    exact fun _ => zero_mul _
  have key : ∀ u, ∑ w, cs.demazureCoeffOld α w u * (u • a) * cs.kostantKumarOld α w v =
      (if v = u then 1 else 0) * (u • a) := fun u => by
    rw [← cs.kostantKumar_dual_old α h v u, Finset.sum_mul]
    exact Finset.sum_congr rfl fun w _ => by ring
  simp_rw [e, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [key]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

omit [DecidableEq W] in
/-- The `b`-matrix applied to `F(a)` gives the vector of the `Δ_w(a)`. -/
theorem demazureMatrix_mulVec_toFun_old (a : K) (w : W) :
    (cs.demazureMatrixOld α *ᵥ MulAction.toFun W K a) w = cs.demazureOpOld α w a := by
  rw [demazureOp_eq_sum_old, Finsupp.sum_fintype _ _ fun _ => zero_mul _]
  rfl

omit [Fintype W] in
/-- Row `1` of the `b`-matrix is `δ_1`, since `Δ_1 = id`. -/
theorem demazureMatrix_one_apply_old (u : W) :
    cs.demazureMatrixOld α 1 u = if u = 1 then 1 else 0 := by
  obtain ⟨h1, h2⟩ := (cs.exists_isReduced (1 : W)).choose_spec
  have hl : (cs.exists_isReduced (1 : W)).choose.length = 0 := by
    rw [← h1.eq, ← h2, length_one]
  show cs.demazureCoeffWord α (cs.exists_isReduced (1 : W)).choose u = _
  rw [List.length_eq_zero_iff.mp hl, demazureCoeffWord_nil_rec, Finsupp.single_apply]
  simp only [eq_comm]

/-- `η^1 ≡ 1` (AJS D.1(d)), once the `b`-matrix is invertible. -/
theorem kostantKumar_one_old (h : IsUnit (cs.demazureMatrixOld α).det) (v : W) :
    cs.kostantKumarOld α 1 v = 1 := by
  have hF : cs.demazureMatrixOld α *ᵥ (fun _ => (1 : K)) = Pi.single 1 1 := by
    funext w
    have := cs.demazureMatrix_mulVec_toFun_old α 1 w
    change (cs.demazureMatrixOld α *ᵥ fun u : W => u • (1 : K)) w = _ at this
    simp only [smul_one] at this
    rw [this, demazureOp_apply_one_old, Pi.single_apply]
  have e := congrFun (congrArg ((cs.demazureMatrixOld α)⁻¹ *ᵥ ·) hF) v
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h, Matrix.one_mulVec] at e
  simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at e
  exact e.symm

/-- `η^w(1) = δ_{w,1}` (AJS D.1(a) at `x = 1`), once the `b`-matrix is
invertible. -/
theorem kostantKumar_apply_one_old (h : IsUnit (cs.demazureMatrixOld α).det) (w : W) :
    cs.kostantKumarOld α w 1 = if w = 1 then 1 else 0 := by
  have hr : Pi.single (1 : W) (1 : K) ᵥ* cs.demazureMatrixOld α = Pi.single 1 1 := by
    funext u
    simp only [vecMul, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, demazureMatrix_one_apply_old]
  have e := congrFun (congrArg (· ᵥ* (cs.demazureMatrixOld α)⁻¹) hr) w
  simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ h, Matrix.vecMul_one] at e
  simp only [Pi.single_apply, vecMul, dotProduct, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at e
  show (cs.demazureMatrixOld α)⁻¹ 1 w = _
  rw [← e]

/-- Old-convention version: for every `a`, the function `F(a)` expands as
`F(a) = Σ_w c_w(a) η^w`, provided the `b`-matrix is invertible. -/
theorem toFun_eq_sum_kostantKumarCoeff_old (h : IsUnit (cs.demazureMatrixOld α).det) (a : K)
    (v : W) : MulAction.toFun W K a v =
      ∑ w, cs.kostantKumarOld α w v * cs.kostantKumarCoeffOld α a w := by
  have hH : IsUnit (Matrix.of fun v w => cs.kostantKumarOld α w v).det :=
    Matrix.isUnit_nonsing_inv_det (cs.demazureMatrixOld α) h
  have e : (Matrix.of fun v w => cs.kostantKumarOld α w v) *ᵥ cs.kostantKumarCoeffOld α a =
      MulAction.toFun W K a := by
    rw [kostantKumarCoeffOld, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hH,
      Matrix.one_mulVec]
  rw [← e]
  rfl

/-- Old-convention version: `c_w(a) = Δ_w(a)` (AJS D.9, Lemma), provided the `b`-matrix is
invertible. -/
theorem kostantKumarCoeff_eq_demazureOp_old (h : IsUnit (cs.demazureMatrixOld α).det) (a : K)
    (w : W) : cs.kostantKumarCoeffOld α a w = cs.demazureOpOld α w a := by
  have hH : (Matrix.of fun v w => cs.kostantKumarOld α w v) = (cs.demazureMatrixOld α)⁻¹ := by
    ext v w
    rfl
  rw [kostantKumarCoeffOld, hH, Matrix.nonsing_inv_nonsing_inv _ h]
  exact cs.demazureMatrix_mulVec_toFun_old α a w

/-- Old-convention version: `F(1)` is constant, so `c_w(1) = δ_{w,1}`, provided the `b`-matrix
is invertible. -/
theorem kostantKumarCoeff_one_old (h : IsUnit (cs.demazureMatrixOld α).det) (w : W) :
    cs.kostantKumarCoeffOld α 1 w = if w = 1 then 1 else 0 := by
  rw [cs.kostantKumarCoeff_eq_demazureOp_old α h, demazureOp_apply_one_old]

end CoxeterSystem
