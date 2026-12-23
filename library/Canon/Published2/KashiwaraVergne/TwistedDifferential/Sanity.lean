import Canon.Lemmas.GoldmanTuraev.Centre.Center
import Canon.Lemmas.KashiwaraVergne.AlekseevTorossian
import Canon.Lemmas.KashiwaraVergne.DufloCocycle
import Canon.Lemmas.KashiwaraVergne.DufloUnique
import Canon.Published2.KashiwaraVergne.TwistedDifferential

/-!
# Tests for the differential `δ̃`

The differential in one and in two variables; it maps Lie series to Lie series, and its square is
zero. On the letter `x` it is `x + y - ch(x, y)`, which is not zero, and the class of this series is
zero. A Duflo function of a tangential automorphism is a power series `a` for which `δ̃` sends the
class of `a(x)` to the Jacobian cocycle. The first two cohomology groups of `δ̃` on cyclic words:
the kernel in one variable is spanned by the class of `x`, and every class in two variables in the
kernel is an image.
-/

namespace Published2.KashiwaraVergne.TwistedDifferentialTests

open KV KV.Ass

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] [CharZero K]

/-! ### One and two variables -/

/-- In one variable, `δ̃ f = f(y) - f(ch(x, y)) + f(x)`. -/
theorem twistedDifferential_one (f : Ass K (Fin 1)) :
    twistedDifferential K 1 f = subst ![(gen 1 : Ass K (Fin 2))] f -
      subst ![(ch (gen 0) (gen 1) : Ass K (Fin 2))] f + subst ![(gen 0 : Ass K (Fin 2))] f := by
  have e1 : (fun j : Fin 1 => (gen j.succ : Ass K (Fin 2))) = ![gen 1] := by
    funext j; fin_cases j; rfl
  have e2 : (fun j : Fin 1 => if j < 0 then (gen j.castSucc : Ass K (Fin 2))
      else if j = 0 then ch (gen (Fin.castSucc 0)) (gen (Fin.succ 0)) else gen j.succ) =
      ![ch (gen 0) (gen 1)] := by
    funext j; fin_cases j; rfl
  have e3 : (fun j : Fin 1 => (gen j.castSucc : Ass K (Fin 2))) = ![gen 0] := by
    funext j; fin_cases j; rfl
  simp only [twistedDifferential, LinearMap.add_apply, LinearMap.smul_apply,
    Fin.sum_univ_one, e1, e2, e3]
  simp [sub_eq_add_neg]

/-- In two variables, `δ̃ f = f(y, z) - f(ch(x, y), z) + f(x, ch(y, z)) - f(x, y)`. -/
theorem twistedDifferential_two (f : Ass K (Fin 2)) :
    twistedDifferential K 2 f = subst ![(gen 1 : Ass K (Fin 3)), gen 2] f -
      subst ![ch (gen 0) (gen 1), (gen 2 : Ass K (Fin 3))] f +
      subst ![(gen 0 : Ass K (Fin 3)), ch (gen 1) (gen 2)] f -
      subst ![(gen 0 : Ass K (Fin 3)), gen 1] f := by
  have e1 : (fun j : Fin 2 => (gen j.succ : Ass K (Fin 3))) = ![gen 1, gen 2] := by
    funext j; fin_cases j <;> rfl
  have e2 : (fun j : Fin 2 => if j < 0 then (gen j.castSucc : Ass K (Fin 3))
      else if j = 0 then ch (gen (Fin.castSucc 0)) (gen (Fin.succ 0)) else gen j.succ) =
      ![ch (gen 0) (gen 1), gen 2] := by
    funext j; fin_cases j <;> rfl
  have e3 : (fun j : Fin 2 => if j < 1 then (gen j.castSucc : Ass K (Fin 3))
      else if j = 1 then ch (gen (Fin.castSucc 1)) (gen (Fin.succ 1)) else gen j.succ) =
      ![gen 0, ch (gen 1) (gen 2)] := by
    funext j; fin_cases j <;> rfl
  have e4 : (fun j : Fin 2 => (gen j.castSucc : Ass K (Fin 3))) = ![gen 0, gen 1] := by
    funext j; fin_cases j <;> rfl
  simp only [twistedDifferential, LinearMap.add_apply, LinearMap.smul_apply,
    Fin.sum_univ_two, e1, e2, e3, e4]
  simp [sub_eq_add_neg, pow_succ, add_assoc]

/-- The differential maps Lie series to Lie series. -/
theorem twistedDifferential_mem_lie {n : ℕ} {f : Ass K (Fin n)} (hf : f ∈ lie K (Fin n)) :
    twistedDifferential K n f ∈ lie K (Fin (n + 1)) := by
  simp only [twistedDifferential, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply]
  refine add_mem (add_mem (subst_mem_lie (fun j => gen_mem_lie _) hf)
    (sum_mem fun i _ => SMulMemClass.smul_mem _ (subst_mem_lie (fun j => ?_) hf)))
    (SMulMemClass.smul_mem _ (subst_mem_lie (fun j => gen_mem_lie _) hf))
  split_ifs
  · exact gen_mem_lie _
  · exact ch_mem_lie (gen_mem_lie _) (gen_mem_lie _)
  · exact gen_mem_lie _

/-! ### The square of the differential -/

/-- The arguments of the `i`-th term of the differential, for `i` from `0` to `n + 1`. -/
private noncomputable def face (n i : ℕ) (j : Fin n) : Ass K (Fin (n + 1)) :=
  if j.val + 1 < i then gen j.castSucc
  else if j.val + 1 = i then ch (gen j.castSucc) (gen j.succ)
  else gen j.succ

omit [CharZero K] in
private theorem coeff_nil_gen {X : Type*} (x : X) : coeff [] (gen x : Ass K X) = 0 := by
  classical simp [coeff_gen]

private theorem coeff_nil_face (n i : ℕ) (j : Fin n) : coeff [] (face (K := K) n i j) = 0 := by
  unfold face
  split_ifs
  · exact coeff_nil_gen _
  · exact coeff_nil_ch _ _
  · exact coeff_nil_gen _

/-- The differential as one alternating sum. -/
private theorem twistedDifferential_eq_sum (n : ℕ) (f : Ass K (Fin n)) :
    twistedDifferential K n f =
      ∑ i ∈ Finset.range (n + 2), (-1 : K) ^ i • subst (face n i) f := by
  have e0 : (fun j : Fin n => (gen j.succ : Ass K (Fin (n + 1)))) = face n 0 := by
    funext j
    simp [face]
  have e1 : (fun j : Fin n => (gen j.castSucc : Ass K (Fin (n + 1)))) = face n (n + 1) := by
    funext j
    simp [face]
  have e2 (i : Fin n) : (fun j : Fin n => if j < i then (gen j.castSucc : Ass K (Fin (n + 1)))
      else if j = i then ch (gen i.castSucc) (gen i.succ) else gen j.succ) =
        face n (i.val + 1) := by
    funext j
    simp only [face, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff, Fin.lt_def, ← Fin.ext_iff]
    split_ifs with h1 h2
    · rfl
    · rw [h2]
    · rfl
  simp only [twistedDifferential, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    e0, e1, e2]
  rw [Finset.sum_range_succ, Finset.sum_range_succ', pow_zero, one_smul,
    Fin.sum_univ_eq_sum_range fun i => (-1 : K) ^ (i + 1) • subst (face n (i + 1)) f,
    add_comm (subst _ f)]

private theorem face_of_lt {n i : ℕ} {j : Fin n} (h : j.val + 1 < i) :
    face (K := K) n i j = gen j.castSucc :=
  if_pos h

private theorem face_of_eq {n i : ℕ} {j : Fin n} (h : j.val + 1 = i) :
    face (K := K) n i j = ch (gen j.castSucc) (gen j.succ) := by
  rw [face, if_neg (by omega), if_pos h]

private theorem face_of_gt {n i : ℕ} {j : Fin n} (h : i < j.val + 1) :
    face (K := K) n i j = gen j.succ := by
  rw [face, if_neg (by omega), if_neg (by omega)]

/-- The cosimplicial identities, for the arguments of the terms. -/
private theorem subst_face_apply {n i j : ℕ} (h : i ≤ j) (l : Fin n) :
    subst (face (K := K) (n + 1) (j + 1)) (face n i l) =
      subst (face (n + 1) i) (face n j l) := by
  have hg (m i : ℕ) (l : Fin m) : subst (face m i) (gen l : Ass K (Fin m)) = face m i l :=
    subst_gen_of_coeff_nil (coeff_nil_face m i l)
  have hc (m i : ℕ) (a b : Fin m) : subst (face m i) (ch (gen a) (gen b) : Ass K (Fin m)) =
      ch (face m i a) (face m i b) := by
    rw [(isFilteredAlgHom_subst _).map_ch (coeff_nil_gen a) (coeff_nil_gen b), hg, hg]
  have v1 : l.castSucc.val = l.val := rfl
  have v2 : l.succ.val = l.val + 1 := rfl
  rcases lt_trichotomy (l.val + 1) i with h1 | h1 | h1
  · rw [face_of_lt h1, face_of_lt (h1.trans_le h), hg, hg, face_of_lt (by omega),
      face_of_lt (by omega)]
  · rw [face_of_eq h1, hc, face_of_lt (by omega)]
    rcases h.lt_or_eq with h2 | h2
    · rw [face_of_lt (i := j) (by omega), hg, face_of_lt (by omega), face_of_eq (by omega)]
      rfl
    · rw [face_of_eq (i := j) (by omega), hc, face_of_eq (i := j + 1) (by omega),
        face_of_eq (i := i) (by omega), face_of_gt (by omega), ch_assoc]
      rfl
  · rw [face_of_gt h1, hg]
    rcases lt_trichotomy (l.val + 1) j with h2 | h2 | h2
    · rw [face_of_lt h2, hg, face_of_lt (by omega), face_of_gt (by omega)]
      rfl
    · rw [face_of_eq h2, hc, face_of_eq (by omega), face_of_gt (by omega), face_of_gt (by omega)]
      rfl
    · rw [face_of_gt h2, hg, face_of_gt (by omega), face_of_gt (by omega)]

omit [CharZero K] in
/-- The double alternating sum of a cosimplicial object vanishes. -/
private theorem sum_sum_eq_zero {M : Type*} [AddCommGroup M] [Module K M] (F : ℕ → ℕ → M)
    (hF : ∀ i j, i ≤ j → F (j + 1) i = F i j) (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), (-1 : K) ^ j • ∑ i ∈ Finset.range N, (-1 : K) ^ i • F j i = 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : ∑ i ∈ Finset.range (N + 1), (-1 : K) ^ i • F (N + 1) i =
        ∑ i ∈ Finset.range (N + 1), (-1 : K) ^ i • F i N :=
      Finset.sum_congr rfl fun i hi => by
        rw [hF i N (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
    have h2 : ∑ j ∈ Finset.range (N + 1), (-1 : K) ^ j •
        ∑ i ∈ Finset.range (N + 1), (-1 : K) ^ i • F j i =
          ∑ j ∈ Finset.range (N + 1), (-1 : K) ^ j • ((-1 : K) ^ N • F j N) := by
      have e (j : ℕ) : ∑ i ∈ Finset.range (N + 1), (-1 : K) ^ i • F j i =
          ∑ i ∈ Finset.range N, (-1 : K) ^ i • F j i + (-1 : K) ^ N • F j N :=
        Finset.sum_range_succ _ _
      simp only [e, smul_add, Finset.sum_add_distrib, ih, zero_add]
    rw [Finset.sum_range_succ, h1, h2, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [smul_comm, pow_succ, mul_neg_one, neg_smul, add_neg_cancel]

/-- The square of the differential on series is zero. -/
theorem twistedDifferential_twistedDifferential (n : ℕ) (f : Ass K (Fin n)) :
    twistedDifferential K (n + 1) (twistedDifferential K n f) = 0 := by
  rw [twistedDifferential_eq_sum, twistedDifferential_eq_sum]
  simp only [map_sum, map_smul]
  refine sum_sum_eq_zero (fun j i => subst (face (n + 1) j) (subst (face n i) f)) (fun i j h => ?_)
    (n + 2)
  rw [subst_subst _ _ (coeff_nil_face n i), subst_subst _ _ (coeff_nil_face n j)]
  exact congrArg (fun b => subst b f) (funext fun l => subst_face_apply h l)

/-- The differential of the class of `f` is the class of the differential of `f`. -/
theorem twistedDifferentialTr_mk {n : ℕ} (f : Ass K (Fin n)) :
    twistedDifferentialTr K n (tr.mk f) = tr.mk (twistedDifferential K n f) :=
  tr.lift_mk _ _ f

/-- The square of the differential on cyclic words is zero. -/
theorem twistedDifferentialTr_twistedDifferentialTr (n : ℕ) (t : tr K (Fin n)) :
    twistedDifferentialTr K (n + 1) (twistedDifferentialTr K n t) = 0 := by
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ t
  change twistedDifferentialTr K (n + 1) (twistedDifferentialTr K n (tr.mk f)) = 0
  rw [twistedDifferentialTr_mk, twistedDifferentialTr_mk, twistedDifferential_twistedDifferential,
    map_zero]

/-! ### Values in one variable -/

/-- The differential of `a(x)`, for a power series `a`, is `a(x) + a(y) - a(ch(x, y))`. -/
theorem twistedDifferential_evalSeries (a : PowerSeries K) :
    twistedDifferential K 1 (evalSeries a (gen 0)) =
      evalSeries a (gen 0) + evalSeries a (gen 1) - evalSeries a (ch (gen 0) (gen 1)) := by
  have key {b : Ass K (Fin 2)} (hb : coeff [] b = 0) :
      subst ![b] (evalSeries a (gen 0 : Ass K (Fin 1))) = evalSeries a b := by
    rw [map_evalSeries_of_isFilteredAlgHom (isFilteredAlgHom_subst _) a (coeff_nil_gen 0)]
    exact congrArg (evalSeries a) (subst_gen_of_coeff_nil (b := ![b]) (x := 0) hb)
  rw [twistedDifferential_one, key (coeff_nil_gen 1), key (coeff_nil_ch _ _),
    key (coeff_nil_gen 0)]
  abel

/-- The differential of the letter `x` is `x + y - ch(x, y)`. -/
theorem twistedDifferential_gen :
    twistedDifferential K 1 (gen 0) = gen 0 + gen 1 - ch (gen 0) (gen 1) := by
  have h := twistedDifferential_evalSeries (K := K) PowerSeries.X
  rwa [evalSeries_X (coeff_nil_gen _), evalSeries_X (coeff_nil_gen _),
    evalSeries_X (coeff_nil_gen _), evalSeries_X (coeff_nil_ch _ _)] at h

/-- The coefficient of `x y` in the differential of the letter `x` is `-1 / 2`. -/
theorem coeff_twistedDifferential_gen :
    coeff [0, 1] (twistedDifferential K 1 (gen 0)) = -(1 / 2) := by
  rw [twistedDifferential_gen, map_sub, map_add, coeff_ch_gen_zero_one]
  simp [coeff_gen]

/-- Over the rational numbers, the differential of the letter `x` begins with `-[x, y] / 2`. -/
theorem coeff_twistedDifferential_gen_rat :
    coeff [0, 1] (twistedDifferential ℚ 1 (gen 0)) = -(1 / 2) :=
  coeff_twistedDifferential_gen

/-- Over the rational numbers, the differential of the letter `x` has no term `x`. -/
theorem coeff_zero_twistedDifferential_gen_rat :
    coeff [0] (twistedDifferential ℚ 1 (gen 0)) = 0 := by
  rw [twistedDifferential_gen, map_sub, map_add,
    coeff_ch_of_length_lt_three (coeff_nil_gen _) (coeff_nil_gen _) (by simp)]
  simp [coeff_gen, coeff_gen_mul]

/-- The differential of the class of `x` is zero. -/
theorem twistedDifferentialTr_gen : twistedDifferentialTr K 1 (tr.mk (gen 0)) = 0 := by
  rw [twistedDifferentialTr_mk, twistedDifferential_gen, map_sub,
    tr.mk_ch (gen_mem_lie 0) (gen_mem_lie 1), sub_self]

/-- The differential of the class of `x ^ 2` is the class of `x ^ 2 + y ^ 2 - ch(x, y) ^ 2`. -/
theorem twistedDifferentialTr_sq :
    twistedDifferentialTr ℚ 1 (tr.mk (gen 0 ^ 2)) =
      tr.mk (gen 0 ^ 2 + gen 1 ^ 2 - ch (gen 0) (gen 1) ^ 2) := by
  have h := twistedDifferential_evalSeries (K := ℚ) (PowerSeries.monomial 2 1)
  rw [evalSeries_monomial (coeff_nil_gen _), evalSeries_monomial (coeff_nil_gen _),
    evalSeries_monomial (coeff_nil_gen _), evalSeries_monomial (coeff_nil_ch _ _), one_smul,
    one_smul, one_smul, one_smul] at h
  rw [twistedDifferentialTr_mk, h]

/-- A power series `a` in `s² K[[s]]` is a Duflo function of the automorphism `exp u` exactly when
the differential of the class of `a(x)` is the Jacobian cocycle of `exp u`. -/
theorem isDufloFunction_iff (u : tder K 2) (a : PowerSeries K) :
    IsDufloFunction u a ↔ PowerSeries.X ^ 2 ∣ a ∧
      jac (u : Fin 2 → Ass K (Fin 2)) =
        twistedDifferentialTr K 1 (tr.mk (evalSeries a (gen 0))) := by
  rw [twistedDifferentialTr_mk, twistedDifferential_evalSeries]
  rfl

/-! ### Cohomology in low degrees -/

omit [CharZero K] in
/-- Every series in one variable is the value of a power series. -/
private theorem exists_evalSeries_eq (f : Ass K (Fin 1)) :
    ∃ a : PowerSeries K, f = evalSeries a (gen 0) := by
  refine ⟨PowerSeries.mk fun k => coeff (List.replicate k 0) f, Ass.ext fun w => ?_⟩
  have hw : w = List.replicate w.length 0 :=
    List.eq_replicate_of_mem fun x _ => Subsingleton.elim x 0
  rw [coeff_evalSeries_gen, if_pos hw, PowerSeries.coeff_mk, ← hw]

/-- On the Lie series in one variable the differential is injective. -/
theorem eq_zero_of_twistedDifferential_eq_zero {f : Ass K (Fin 1)} (hf : f ∈ lie K (Fin 1))
    (h : twistedDifferential K 1 f = 0) : f = 0 := by
  have e : f = coeff [0] f • gen 0 := by
    refine Ass.ext fun w => ?_
    have hw : w = List.replicate w.length 0 :=
      List.eq_replicate_of_mem fun x _ => Subsingleton.elim x 0
    rw [map_smul, hw, smul_eq_mul, coeff_gen]
    by_cases h1 : w.length = 1
    · rw [h1]
      simp
    · rw [coeff_replicate_of_mem_lie hf 0 h1, if_neg, mul_zero]
      intro h2
      exact h1 (by simpa using congrArg List.length h2)
  rw [e, map_smul] at h
  have h1 := congrArg (coeff [0, 1]) h
  rw [map_smul, coeff_twistedDifferential_gen, map_zero, smul_eq_mul, mul_neg, neg_eq_zero] at h1
  rw [e, (mul_eq_zero.1 h1).resolve_right (by norm_num), zero_smul]

/-- The kernel of the differential on cyclic words in one variable is spanned by the class of the
variable. -/
theorem ker_twistedDifferentialTr_one :
    LinearMap.ker (twistedDifferentialTr K 1) = Submodule.span K {tr.mk (gen 0)} := by
  refine le_antisymm (fun t ht => ?_) ?_
  · obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ t
    obtain ⟨a, rfl⟩ := exists_evalSeries_eq f
    change twistedDifferentialTr K 1 (tr.mk (evalSeries a (gen 0))) = 0 at ht
    rw [twistedDifferentialTr_mk, twistedDifferential_evalSeries] at ht
    have e : a = PowerSeries.C (PowerSeries.coeff 0 a) + PowerSeries.coeff 1 a • PowerSeries.X := by
      ext k
      rcases lt_or_ge k 2 with hk | hk
      · interval_cases k <;> simp [PowerSeries.coeff_X]
      · rw [coeff_eq_zero_of_mk_duflo_eq_zero ht hk]
        simp [PowerSeries.coeff_X, PowerSeries.coeff_C, show k ≠ 0 by omega, show k ≠ 1 by omega]
    change tr.mk (evalSeries a (gen 0)) ∈ _
    rw [e, evalSeries_add, evalSeries_smul, evalSeries_X (coeff_nil_gen _), evalSeries_C,
      Algebra.algebraMap_eq_smul_one, map_add, map_smul, tr.mk_one, smul_zero, zero_add, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_singleton_le_iff_mem]
    exact twistedDifferentialTr_gen

/-- On cyclic words in two variables, the kernel of the differential is its image. -/
theorem ker_twistedDifferentialTr_two :
    LinearMap.ker (twistedDifferentialTr K 2) = LinearMap.range (twistedDifferentialTr K 1) := by
  refine le_antisymm (fun t ht => ?_) ?_
  · obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ t
    change twistedDifferentialTr K 2 (tr.mk f) = 0 at ht
    rw [twistedDifferentialTr_mk, twistedDifferential_two] at ht
    obtain ⟨a, -, ha⟩ := exists_duflo_of_cocycle ht
    exact ⟨tr.mk (evalSeries a (gen 0)), by
      rw [twistedDifferentialTr_mk, twistedDifferential_evalSeries]
      exact ha.symm⟩
  · rintro _ ⟨t, rfl⟩
    exact twistedDifferentialTr_twistedDifferentialTr 1 t

end Published2.KashiwaraVergne.TwistedDifferentialTests
