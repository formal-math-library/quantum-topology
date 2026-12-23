import Canon.RingTheory.FormalGroup.FormalAModule.DieudonneManin
import Canon.RingTheory.FormalGroup.FormalAModule.Height
import Canon.RingTheory.FormalGroup.Height.Field
import Mathlib.Algebra.Field.Rat
import Mathlib.RingTheory.WittVector.Frobenius

noncomputable section

universe u v

open CategoryTheory

namespace RamifiedWittVector.Sanity

/-- Agreement: at `A = ℤ`, `π = q = p` the ramified ghost polynomial `w^A_n` is Mathlib's `n`-th
Witt polynomial `Σ_{i ≤ n} p^i X_i^{p^{n-i}}`. -/
theorem ghostPolynomial_int (p n : ℕ) :
    RamifiedWittVector.ghostPolynomial (p : ℤ) p n = wittPolynomial p ℤ n := by
  rw [wittPolynomial_eq_sum_C_mul_X_pow]
  rfl

/-- Mathlib's `p`-typical Witt vectors `𝕎`, with `WittVector.map`, `WittVector.ghostComponent` and
`WittVector.frobenius`, as a ramified Witt vector functor for `A = ℤ`, `π = q = p`. -/
def wittVectorFunctor (p : ℕ) [Fact p.Prime] : RamifiedWittVectorFunctor.{0, v} ℤ (p : ℤ) p :=
   { toFunctor :=
      { obj := fun B ↦ CommAlgCat.of ℤ (WittVector p B)
        map := fun φ ↦ CommAlgCat.ofHom (WittVector.map φ.hom.toRingHom).toIntAlgHom
        map_id := fun _ ↦ by ext; rfl
        map_comp := fun _ _ ↦ by ext; rfl }
     coord := fun _ ↦ ⟨WittVector.coeff, WittVector.mk p, fun _ ↦ rfl, fun _ ↦ rfl⟩
     coord_map := fun _ _ ↦ rfl
     ghost := fun n B ↦
      { toRingHom := WittVector.ghostComponent (p := p) (R := B) n
        commutes' := fun r ↦ by simp }
     ghost_apply := fun n B x ↦ by
      change WittVector.ghostComponent n x = _
      rw [WittVector.ghostComponent_apply, ghostPolynomial_int]
      exact congrArg (fun I : Algebra ℤ B ↦ @MvPolynomial.aeval ℤ B ℕ _ _ I x.coeff
        (wittPolynomial p ℤ n)) (Subsingleton.elim _ _)
     frobenius :=
      { app := fun B ↦ CommAlgCat.ofHom (WittVector.frobenius (p := p) (R := B)).toIntAlgHom
        naturality := fun _ _ φ ↦ CommAlgCat.hom_ext (AlgHom.ext fun x ↦
          ((WittVector.frobenius_isPoly p).map φ.hom.toRingHom x).symm) }
     ghost_frobenius := fun n _ x ↦ WittVector.ghostComponent_frobenius n x }

/-- Test (the unramified case): Mathlib's `p`-typical Witt vectors `𝕎`, with `WittVector.map`,
`WittVector.ghostComponent` and `WittVector.frobenius`, form a ramified Witt vector functor for
`A = ℤ`, `π = q = p`. -/
theorem nonempty_wittVector (p : ℕ) [Fact p.Prime] :
    Nonempty (RamifiedWittVectorFunctor.{0, v} ℤ (p : ℤ) p) :=
  ⟨wittVectorFunctor p⟩

/-- The `2`-typical Witt vectors `W_{2,∞}(-) = 𝕎 2` on commutative `ℤ`-algebras: the ramified Witt
vector functor `W^A_{q,∞}` at `A = ℤ`, `π = q = 2` (Hazewinkel §29.6, the unramified case), with
ghost maps `w_n = Σ_{i ≤ n} 2^i b_i^{2^{n-i}}` and Frobenius `f_2`, `w_n ∘ f_2 = w_{n+1}`. -/
def wittVectorFunctorTwo : RamifiedWittVectorFunctor.{0, 0} ℤ (2 : ℤ) 2 :=
  wittVectorFunctor 2

variable {A : Type u} [CommRing A] {π : A} {q : ℕ}

/-- Degenerate case (`n = 0`): `w^A_0(V_q x) = 0` on every ramified Witt vector functor, since
`w^A_0` is the zeroth coordinate and `V_q` puts `0` there. -/
theorem ghost_zero_verschiebung (W : RamifiedWittVectorFunctor.{u, v} A π q)
    (B : CommAlgCat.{v} A) (x : W.toFunctor.obj B) : W.ghost 0 B (W.verschiebung B x) = 0 := by
  rw [W.ghost_apply]
  simp [RamifiedWittVectorFunctor.verschiebung, RamifiedWittVector.ghostPolynomial]

/-- Characterisation of `V_q` (`q ≠ 0`): `w^A_{n+1}(V_q x) = π w^A_n(x)` on every ramified Witt
vector functor. -/
theorem ghost_succ_verschiebung (W : RamifiedWittVectorFunctor.{u, v} A π q) (hq : q ≠ 0)
    (B : CommAlgCat.{v} A) (x : W.toFunctor.obj B) (n : ℕ) :
    W.ghost (n + 1) B (W.verschiebung B x) = algebraMap A B π * W.ghost n B x := by
  rw [W.ghost_apply, W.ghost_apply]
  simp only [RamifiedWittVectorFunctor.verschiebung, Equiv.apply_symm_apply,
    RamifiedWittVector.ghostPolynomial, map_sum, map_mul, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X, map_pow]
  rw [Finset.sum_range_succ', Finset.mul_sum]
  have h0 : (0 : B) ^ q ^ (n + 1 - 0) = 0 := zero_pow (pow_ne_zero _ hq)
  simp only [↓reduceIte, Nat.add_one_ne_zero, Nat.add_sub_cancel, Nat.add_sub_add_right, h0,
    mul_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Characterisation of `f_π` and `V_q` together (`q ≠ 0`): `w^A_n(f_π V_q x) = π w^A_n(x)`, the
ghost shadow of `f_π ∘ V_q = π`. -/
theorem ghost_frobenius_verschiebung (W : RamifiedWittVectorFunctor.{u, v} A π q) (hq : q ≠ 0)
    (B : CommAlgCat.{v} A) (x : W.toFunctor.obj B) (n : ℕ) :
    W.ghost n B ((W.frobenius.app B).hom (W.verschiebung B x)) =
      algebraMap A B π * W.ghost n B x := by
  rw [W.ghost_frobenius, ghost_succ_verschiebung W hq]

end RamifiedWittVector.Sanity

namespace FormalAModule.Sanity

open FormalAModule MvPowerSeries

variable {A : Type u} [CommRing A] {K : Type v} [Field K] [Algebra A K] {π : A} {q : ℕ}

/-- The functional-equation coefficients vanish off the exponents `q^k e_j` when `g` does. -/
theorem functionalEquationSeries_go_eq_zero {R L : Type*} [CommRing R] [CommRing L] [Algebra R L]
    {n : ℕ} (σ : L →+* L) (hq : 1 < q) (s : ℕ+ → Matrix (Fin n) (Fin n) L)
    (g : Fin n → MvPowerSeries (Fin n) R)
    (hg : ∀ m, (¬∃ j k, m = Finsupp.single j (q ^ k)) → ∀ j, coeff m (g j) = 0) (N : ℕ) :
    ∀ m, (¬∃ j k, m = Finsupp.single j (q ^ k)) →
      MvPowerSeries.functionalEquationSeries.go σ q s g hq N m = 0 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro m hm
  cases N with
  | zero => rw [MvPowerSeries.functionalEquationSeries.go.eq_1]
  | succ N =>
    rw [MvPowerSeries.functionalEquationSeries.go.eq_2]
    have h1 : (fun j ↦ algebraMap R L (coeff m (g j))) = 0 := by
      funext j
      simp [hg m hm j]
    rw [h1, zero_add]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs with hdiv
    · have hm' : ¬∃ j k, Finsupp.mapRange (fun x ↦ x / q ^ (i + 1)) (Nat.zero_div _) m =
          Finsupp.single j (q ^ k) := by
        rintro ⟨j, k, hjk⟩
        apply hm
        refine ⟨j, k + (i + 1), ?_⟩
        ext l
        have h := congrArg (· l) hjk
        simp only [Finsupp.mapRange_apply] at h
        rw [← Nat.div_mul_cancel (hdiv l), h, Finsupp.single_apply, Finsupp.single_apply]
        split_ifs <;> simp [pow_add]
      rw [ih _ (Nat.div_lt_self N.succ_pos (one_lt_pow₀ hq i.succ_ne_zero)) _ hm']
      ext j
      simp [Matrix.mulVec, dotProduct]
    · rfl

/-- `σ^t = expand (q^t)` under evaluation. -/
theorem eval_expand_pow {ι : Type*} (c : ι → K) (t : ℕ) (x : MvPolynomial ι K) :
    MvPolynomial.eval c (((MvPolynomial.expand q).toRingHom ^ t) x) =
      MvPolynomial.eval (fun v ↦ c v ^ q ^ t) x := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, RingHom.coe_mul, Function.comp_apply, ih, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, MvPolynomial.eval_expand]
    congr 2
    funext v
    simp [pow_succ, pow_mul]

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- The coefficient of `f^V` at `X_j^{q^k}` evaluates to `a_k(V)_{ij}`. -/
theorem eval_logV_go_single (hq : 2 ≤ q) {n : ℕ} (k : ℕ) :
    ∀ (V : ℕ → Matrix (Fin n) (Fin n) A) (N : ℕ), N = q ^ k → ∀ i j : Fin n,
    MvPolynomial.eval (fun v : VIdx n ↦ algebraMap A K (V v.1 v.2.1 v.2.2))
      (MvPowerSeries.functionalEquationSeries.go (A := MvPolynomial (VIdx n) A)
        (MvPolynomial.expand q).toRingHom q
        (fun i ↦ (MvPolynomial.C (algebraMap A K π)⁻¹ : MvPolynomial (VIdx n) K) •
          .of fun r j ↦ MvPolynomial.X (i, r, j)) (fun j ↦ X j) hq N
        (Finsupp.single j (q ^ k)) i) =
      typicalLogCoeff K π q k V i j := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro V N hN i j
  have hq1 : 1 < q := hq
  cases N with
  | zero => exact absurd hN.symm (pow_ne_zero _ (by omega))
  | succ N =>
  rw [MvPowerSeries.functionalEquationSeries.go.eq_2, Pi.add_apply, Finset.sum_apply, map_add,
    map_sum]
  have hdiv (t : ℕ) : (∀ l, q ^ (t + 1) ∣ Finsupp.single j (q ^ k) l) ↔ t + 1 ≤ k := by
    constructor
    · intro h
      have := h j
      rwa [Finsupp.single_eq_same, Nat.pow_dvd_pow_iff_le_right hq1] at this
    · intro h l
      rw [Finsupp.single_apply]
      split_ifs
      · exact pow_dvd_pow q h
      · exact dvd_zero _
  have hk : k < N + 1 := hN ▸ Nat.lt_pow_self hq1
  have hsum : ∀ t ∈ Finset.range (N + 1), MvPolynomial.eval
      (fun v : VIdx n ↦ algebraMap A K (V v.1 v.2.1 v.2.2))
      ((if ∀ l, q ^ (t + 1) ∣ Finsupp.single j (q ^ k) l then
        ((fun i ↦ (MvPolynomial.C (algebraMap A K π)⁻¹ : MvPolynomial (VIdx n) K) •
          Matrix.of fun r j ↦ MvPolynomial.X (i, r, j)) t.succPNat).mulVec fun l ↦
          ((MvPolynomial.expand q).toRingHom ^ (t + 1))
            (MvPowerSeries.functionalEquationSeries.go (A := MvPolynomial (VIdx n) A)
              (MvPolynomial.expand q).toRingHom q
              (fun i ↦ (MvPolynomial.C (algebraMap A K π)⁻¹ : MvPolynomial (VIdx n) K) •
                .of fun r j ↦ MvPolynomial.X (i, r, j)) (fun j ↦ X j) hq
              ((N + 1) / q ^ (t + 1))
              (Finsupp.mapRange (fun x ↦ x / q ^ (t + 1)) (Nat.zero_div _)
                (Finsupp.single j (q ^ k))) l)
        else 0) i) =
      if t + 1 ≤ k then ∑ l, (algebraMap A K π)⁻¹ * algebraMap A K (V (t + 1) i l) *
        typicalLogCoeff K π q (k - (t + 1)) (fun j ↦ (V j).map (· ^ q ^ (t + 1))) l j
      else 0 := by
    intro t _
    by_cases ht : t + 1 ≤ k
    · rw [if_pos ((hdiv t).2 ht), if_pos ht]
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [eval_expand_pow, Finsupp.mapRange_single, Nat.pow_div ht (by omega)]
      have := ih (k - (t + 1)) (by omega) (fun j ↦ (V j).map (· ^ q ^ (t + 1)))
        ((N + 1) / q ^ (t + 1)) (by rw [hN, Nat.pow_div ht (by omega)]) l j
      simp only [Matrix.map_apply, map_pow] at this
      rw [this]
      simp [Matrix.smul_apply, Nat.succPNat_coe]
    · rw [if_neg (mt (hdiv t).1 ht), if_neg ht]
      simp
  rw [Finset.sum_congr rfl hsum, ← Finset.sum_filter]
  have hfilter : (Finset.range (N + 1)).filter (fun t ↦ t + 1 ≤ k) = Finset.range k := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilter]
  cases k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, pow_zero, coeff_X,
      Finsupp.single_eq_single_iff]
    simp only [typicalLogCoeff, Matrix.one_apply]
    by_cases hij : j = i
    · subst hij
      simp
    · simp [hij, Ne.symm hij]
  | succ k =>
    have hne : Finsupp.single j (q ^ (k + 1)) ≠ Finsupp.single i 1 := by
      rw [Ne, Finsupp.single_eq_single_iff]
      have : q ^ (k + 1) ≠ 1 := (Nat.one_lt_pow (by omega) hq1).ne'
      tauto
    rw [coeff_X, if_neg hne, map_zero, map_zero, zero_add, typicalLogCoeff,
      Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_range]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.map_apply, show k + 1 - ((t : ℕ) + 1) = k - t by omega]
    ring

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- Agreement with the universal `A`-typical logarithm (Hazewinkel (29.8.2), `G_V` is the
specialisation of `F_V` at `V`): for `q ≥ 2`, `f_V` is the image of `FormalAModule.logV` under
`K[V] → K`, `V_i(r, j) ↦ (V_i)_{rj}`. -/
theorem typicalLog_eq_map_logV (hq : 2 ≤ q) {n : ℕ} (V : ℕ → Matrix (Fin n) (Fin n) A)
    (i : Fin n) :
    typicalLog K π q V i = MvPowerSeries.map
      (MvPolynomial.eval fun v : VIdx n ↦ algebraMap A K (V v.1 v.2.1 v.2.2))
      (logV A K π hq n i) := by
  have hq1 : 1 < q := hq
  ext e
  rw [coeff_map, MvPowerSeries.coeff_apply, MvPowerSeries.coeff_apply]
  simp only [typicalLog, logV, MvPowerSeries.functionalEquationSeries]
  by_cases he : ∃ j k, e = Finsupp.single j (q ^ k)
  · obtain ⟨j, k, rfl⟩ := he
    rw [Finsupp.degree_single, eval_logV_go_single hq k V _ rfl i j]
    rw [Finset.sum_eq_single j]
    · rw [Finsupp.single_eq_same, Nat.log_pow hq1, if_pos rfl]
    · intro l _ hl
      rw [if_neg]
      rw [Finsupp.single_apply, if_neg (Ne.symm hl), Nat.log_zero_right, pow_zero,
        Finsupp.single_eq_single_iff]
      have : q ^ k ≠ 0 := pow_ne_zero _ (by omega)
      tauto
    · simp
  · rw [functionalEquationSeries_go_eq_zero _ hq1 _ _ ?_ _ _ he]
    · rw [Pi.zero_apply, map_zero]
      refine Finset.sum_eq_zero fun l _ ↦ if_neg fun h ↦ he ⟨l, _, h⟩
    · intro m hm j
      rw [coeff_X, if_neg fun h ↦ hm ⟨j, 0, by rw [h, pow_zero]⟩]

/-- The recursion for `a_{k+1}` when every `V_j` is fixed by `V ↦ V^{(q^i)}`. -/
theorem typicalLogCoeff_succ_of_fixed {n : ℕ} (V : ℕ → Matrix (Fin n) (Fin n) A)
    (hV : ∀ k j, (V j).map (· ^ q ^ k) = V j) (k : ℕ) :
    typicalLogCoeff K π q (k + 1) V = (algebraMap A K π)⁻¹ • ∑ i : Fin (k + 1),
      (V (i + 1)).map (algebraMap A K) * typicalLogCoeff K π q (k - i) V := by
  rw [typicalLogCoeff]
  simp only [hV]

/-- At `π ↦ 0` (so `π⁻¹ = 0`) every `a_{k+1}(V)` vanishes. -/
theorem typicalLogCoeff_succ_of_eq_zero (hπ : algebraMap A K π = 0) {n : ℕ}
    (V : ℕ → Matrix (Fin n) (Fin n) A) (k : ℕ) : typicalLogCoeff K π q (k + 1) V = 0 := by
  rw [typicalLogCoeff, hπ, inv_zero, zero_smul]

/-- If `a_k(V) = 0` for `k ≥ 1`, the logarithm `f_V` is `X`. -/
theorem typicalLog_eq_X {n : ℕ} {V : ℕ → Matrix (Fin n) (Fin n) A}
    (hV : ∀ k, typicalLogCoeff K π q (k + 1) V = 0) (i : Fin n) :
    typicalLog K π q V i = MvPowerSeries.X i := by
  ext e
  rw [MvPowerSeries.coeff_X, MvPowerSeries.coeff_apply]
  have hterm (j : Fin n) : (if e = Finsupp.single j (q ^ Nat.log q (e j)) then
      typicalLogCoeff K π q (Nat.log q (e j)) V i j else 0) =
      if e = Finsupp.single j 1 then (1 : Matrix (Fin n) (Fin n) K) i j else 0 := by
    generalize hL : Nat.log q (e j) = L
    by_cases h1 : e = Finsupp.single j 1
    · have : L = 0 := by rw [← hL, h1, Finsupp.single_eq_same, Nat.log_one_right]
      subst this
      simp [h1, typicalLogCoeff]
    · rw [if_neg h1]
      cases L with
      | zero => rw [pow_zero, if_neg h1]
      | succ L => rw [hV, Matrix.zero_apply, ite_self]
  simp only [typicalLog, hterm]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [Matrix.one_apply_ne (Ne.symm hj), ite_self]
  · simp

/-- The law of a `TypicalSpecialization` whose logarithm is `X` is `X + Y`. -/
theorem law_eq_add_of_typicalLog_eq_X [IsDomain A] [IsFractionRing A K] {n : ℕ}
    {V : ℕ → Matrix (Fin n) (Fin n) A} (G : TypicalSpecialization K π q n V)
    (hlog : ∀ i, typicalLog K π q V i = MvPowerSeries.X i) (i : Fin n) :
    G.law i = MvPowerSeries.X (0, i) + MvPowerSeries.X (1, i) := by
  have hl := G.log_law i
  rw [hlog] at hl
  have hs : MvPowerSeries.HasSubst fun j ↦ MvPowerSeries.map (algebraMap A K) (G.law j) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun j ↦ by
      rw [MvPowerSeries.constantCoeff_map, G.constantCoeff_law, map_zero]
  have hX (c : Fin 2) : MvPowerSeries.HasSubst fun j : Fin n ↦
      (MvPowerSeries.X (c, j) : MvPowerSeries (Fin 2 × Fin n) K) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun j ↦ MvPowerSeries.constantCoeff_X _
  rw [MvPowerSeries.subst_X hs, MvPowerSeries.subst_X (hX 0), MvPowerSeries.subst_X (hX 1)] at hl
  have h2 : MvPowerSeries.map (algebraMap A K) (G.law i) =
      MvPowerSeries.map (algebraMap A K) (MvPowerSeries.X (0, i) + MvPowerSeries.X (1, i)) := by
    rw [map_add, MvPowerSeries.map_X, MvPowerSeries.map_X]
    exact hl
  ext e
  have he := congrArg (MvPowerSeries.coeff e) h2
  rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_map] at he
  exact IsFractionRing.injective A K he

/-- A `TypicalSpecialization` whose logarithm is `X` exists: `F = X + Y`, `[a](X) = aX`. -/
theorem nonempty_of_typicalLog_eq_X [IsDomain A] [IsFractionRing A K] {n : ℕ}
    {V : ℕ → Matrix (Fin n) (Fin n) A} (hlog : ∀ i, typicalLog K π q V i = MvPowerSeries.X i) :
    Nonempty (TypicalSpecialization K π q n V) := by
  have hs (f : Fin n → MvPowerSeries (Fin n) A) (hf : ∀ j, (f j).constantCoeff = 0) :
      MvPowerSeries.HasSubst fun j ↦ MvPowerSeries.map (algebraMap A K) (f j) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun j ↦ by
      rw [MvPowerSeries.constantCoeff_map, hf, map_zero]
  have hX (c : Fin 2) : MvPowerSeries.HasSubst fun j : Fin n ↦
      (MvPowerSeries.X (c, j) : MvPowerSeries (Fin 2 × Fin n) K) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun j ↦ MvPowerSeries.constantCoeff_X _
  have hl : MvPowerSeries.HasSubst fun j : Fin n ↦ MvPowerSeries.map (algebraMap A K)
      (MvPowerSeries.X (0, j) + MvPowerSeries.X (1, j) : MvPowerSeries (Fin 2 × Fin n) A) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun j ↦ by simp
  refine ⟨{ law := fun j ↦ MvPowerSeries.X (0, j) + MvPowerSeries.X (1, j),
             smul := fun a j ↦ MvPowerSeries.C a * MvPowerSeries.X j,
             constantCoeff_law := fun j ↦ by simp,
             constantCoeff_smul := fun a j ↦ by simp,
             log_law := fun i ↦ ?_,
             log_smul := fun a i ↦ ?_ }⟩
  · rw [hlog, MvPowerSeries.subst_X hl, MvPowerSeries.subst_X (hX 0),
      MvPowerSeries.subst_X (hX 1)]
    simp
  · rw [hlog, MvPowerSeries.subst_X
      (hs (fun j ↦ MvPowerSeries.C a * MvPowerSeries.X j) fun j ↦ by simp),
      MvPowerSeries.smul_eq_C_mul]
    simp

/-- A one-dimensional series with the coefficients of `f_V` at the `X^{q^k}` and `0` elsewhere is a
logarithm of the law of every `F_V`. -/
theorem log_law_of_coeff [IsDomain A] [IsFractionRing A K] (hq : 2 ≤ q)
    {V : ℕ → Matrix (Fin 1) (Fin 1) A} (G : TypicalSpecialization K π q 1 V)
    (f : MvPowerSeries (Fin 1) K)
    (hf : ∀ k, MvPowerSeries.coeff (Finsupp.single 0 (q ^ k)) f = typicalLogCoeff K π q k V 0 0)
    (hf0 : ∀ e, (¬∃ k, e = Finsupp.single 0 (q ^ k)) → MvPowerSeries.coeff e f = 0) :
    f.subst (fun j ↦ MvPowerSeries.map (algebraMap A K) (G.law j)) =
      f.subst (fun j ↦ (MvPowerSeries.X (0, j) : MvPowerSeries (Fin 2 × Fin 1) K)) +
        f.subst (fun j ↦ (MvPowerSeries.X (1, j) : MvPowerSeries (Fin 2 × Fin 1) K)) := by
  have hfl : f = typicalLog K π q V 0 := by
    ext e
    rw [MvPowerSeries.coeff_apply (typicalLog K π q V 0)]
    simp only [typicalLog, Fin.sum_univ_one]
    by_cases he : ∃ k, e = Finsupp.single 0 (q ^ k)
    · obtain ⟨k, rfl⟩ := he
      rw [hf, Finsupp.single_eq_same, Nat.log_pow hq, if_pos rfl]
    · rw [hf0 e he, if_neg fun h ↦ he ⟨_, h⟩]
  rw [hfl]
  exact G.log_law 0

/-- The entries of the matrices of `G_{n,m}`. -/
theorem dieudonneManinMatrices_apply (n m j : ℕ) (a b : Fin n) :
    dieudonneManinMatrices (A := A) n m j a b =
      (if j = 1 ∧ (b : ℕ) = a + 1 then 1 else 0) +
        (if j = m + 1 ∧ (a : ℕ) + 1 = n ∧ (b : ℕ) = 0 then 1 else 0) := by
  unfold dieudonneManinMatrices shiftMatrix cornerMatrix
  split_ifs <;> simp_all

/-- The matrices of `G_{n,m}` have entries `0` and `1`, so are fixed by `q`-th powers. -/
theorem dieudonneManinMatrices_fixed (hq : q ≠ 0) (n m k j : ℕ) :
    (dieudonneManinMatrices (A := A) n m j).map (· ^ q ^ k) = dieudonneManinMatrices n m j := by
  have hqk : q ^ k ≠ 0 := pow_ne_zero _ hq
  ext a b
  rw [Matrix.map_apply, dieudonneManinMatrices_apply]
  split_ifs <;> first | (exfalso; omega) | (simp; done) | simp [zero_pow hqk]

/-- The entries of `V_j` vanish for `j ∉ {1, m + 1}`. -/
theorem dieudonneManinMatrices_eq_zero {n m j : ℕ} (h1 : j ≠ 1) (h2 : j ≠ m + 1) :
    dieudonneManinMatrices (A := A) n m j = 0 := by
  simp [dieudonneManinMatrices, h1, h2]

/-- Test (`G_{1,∞}` is additive), logarithm form: the logarithm of `G_{1,∞}` is `f(X) = X`. -/
theorem infiniteHeight_one_log :
    typicalLog K π q (infiniteHeightMatrices (A := A) 1) 0 = MvPowerSeries.X 0 := by
  have hV : ∀ j, infiniteHeightMatrices (A := A) 1 j = 0 := fun j ↦ by
    ext a b
    fin_cases a; fin_cases b
    simp only [infiniteHeightMatrices]
    split_ifs <;> simp [shiftMatrix]
  exact typicalLog_eq_X (fun k ↦ by simp [typicalLogCoeff, hV]) 0

/-- Test (Hazewinkel (29.8.2)): the one-dimensional module `G_{1,∞}` of infinite height is
the additive formal group. For `A` a domain and `K = Frac A`, every `G_{1,∞}` has law
`F(X, Y) = X + Y`. -/
theorem infiniteHeight_one_law [IsDomain A] [IsFractionRing A K]
    (G : DieudonneManinInfinite K π q 1) :
    G.law 0 = MvPowerSeries.X (0, 0) + MvPowerSeries.X (1, 0) :=
  law_eq_add_of_typicalLog_eq_X G (fun i ↦ by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact infiniteHeight_one_log) 0

/-- Test, existence half: `G_{1,∞}` over `ℤ ⊂ ℚ` exists (`F(X, Y) = X + Y`, `[a](X) = aX`). -/
theorem infiniteHeight_one_nonempty (p q : ℕ) :
    Nonempty (DieudonneManinInfinite ℚ (p : ℤ) q 1) :=
  nonempty_of_typicalLog_eq_X fun i ↦ by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact infiniteHeight_one_log

/-- `a_1 = π⁻¹N` for `G_{2,∞}`. -/
theorem infiniteHeight_two_logCoeff_one_eq :
    typicalLogCoeff K π q 1 (infiniteHeightMatrices (A := A) 2) =
      (algebraMap A K π)⁻¹ • !![0, 1; 0, 0] := by
  have hV1 : (infiniteHeightMatrices (A := A) 2 1).map (algebraMap A K) = !![0, 1; 0, 0] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [infiniteHeightMatrices, shiftMatrix]
  rw [typicalLogCoeff]
  simp [hV1, typicalLogCoeff]

/-- Characterisation (`G_{n,∞}` is the quotient `W^{A,n}_q` of the Witt vectors): every `G_{2,∞}`
has logarithm coefficient `a_1 = π⁻¹N`, `N = [[0, 1], [0, 0]]`. -/
theorem infiniteHeight_two_logCoeff_one [IsDomain A] [IsFractionRing A K]
    (G : DieudonneManinInfinite K π q 2) :
    G.logCoeff 1 = (algebraMap A K π)⁻¹ • !![0, 1; 0, 0] :=
  infiniteHeight_two_logCoeff_one_eq

/-- Test (`G_{n,∞}` is the quotient `W^{A,n}_q` of the Witt vectors): for `q ≥ 2`, the first
logarithm component of `G_{2,∞}` is `X_0 + π⁻¹X_1^q`, i.e. `π f_0 = w^A_1(X_1, X_0)`; its
coefficient at `X_1^q` is `π⁻¹`. -/
theorem infiniteHeight_two_log_coeff [IsDomain A] [IsFractionRing A K] (hq : 2 ≤ q)
    (G : DieudonneManinInfinite K π q 2) :
    MvPowerSeries.coeff (Finsupp.single 1 q) (G.log 0) = (algebraMap A K π)⁻¹ := by
  have hlog : Nat.log q q = 1 := by simpa using Nat.log_pow (by omega : 1 < q) 1
  have hne : Finsupp.single (1 : Fin 2) q ≠ Finsupp.single 0 1 := fun h ↦ by
    have := congrArg (· 1) h
    simp only [Finsupp.single_eq_same] at this
    rw [Finsupp.single_eq_of_ne (by decide)] at this
    omega
  rw [MvPowerSeries.coeff_apply]
  simp only [TypicalSpecialization.log, typicalLog, Fin.sum_univ_two]
  simp [hne, hlog, infiniteHeight_two_logCoeff_one_eq]

/-- Characterisation (Lubin–Tate logarithm `Σ_k π^{-k} X^{q^k}`): the logarithm coefficients of
`G_{1,0}` are `a_k = π^{-k}`. -/
theorem lubinTateHeightOne_logCoeff (hq : q ≠ 0) (k : ℕ) :
    typicalLogCoeff K π q k (dieudonneManinMatrices (A := A) 1 0) =
      (algebraMap A K π)⁻¹ ^ k • (1 : Matrix (Fin 1) (Fin 1) K) := by
  have h1 : dieudonneManinMatrices (A := A) 1 0 1 = 1 := by
    ext a b
    fin_cases a; fin_cases b
    simp [dieudonneManinMatrices, shiftMatrix, cornerMatrix]
  induction k with
  | zero => simp [typicalLogCoeff]
  | succ k ih =>
    rw [typicalLogCoeff_succ_of_fixed _ (fun k j ↦ dieudonneManinMatrices_fixed hq 1 0 k j),
      Fin.sum_univ_succ]
    have hz : ∀ i : Fin k, dieudonneManinMatrices (A := A) 1 0 ((i.succ : ℕ) + 1) = 0 :=
      fun i ↦ dieudonneManinMatrices_eq_zero (by simp) (by simp)
    simp only [Fin.val_zero, zero_add, Nat.sub_zero, h1, hz,
      Matrix.map_zero (algebraMap A K) (map_zero _),
      Matrix.map_one (algebraMap A K) (map_zero _) (map_one _), one_mul, zero_mul,
      Finset.sum_const_zero, add_zero, ih, smul_smul, pow_succ']

/-- Non-instance: for `q ≥ 2` and `π ≠ 0` in `K`, the logarithm of `G_{1,0}` is not `X` (so
`G_{1,0}` is not the additive `G_{1,∞}`): its coefficient at `X^q` is `π⁻¹`. -/
theorem lubinTateHeightOne_log_ne (hq : 2 ≤ q) (hπ : algebraMap A K π ≠ 0) :
    typicalLog K π q (dieudonneManinMatrices (A := A) 1 0) 0 ≠ MvPowerSeries.X 0 := by
  intro h
  have h1 := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) q)) h
  have hlog : Nat.log q q = 1 := by simpa using Nat.log_pow (by omega : 1 < q) 1
  have ha := lubinTateHeightOne_logCoeff (K := K) (π := π) (A := A) (q := q) (by omega) 1
  have hne : Finsupp.single (0 : Fin 1) q ≠ Finsupp.single 0 1 := fun h ↦ by
    have := congrArg (· 0) h
    simp only [Finsupp.single_eq_same] at this
    omega
  rw [MvPowerSeries.coeff_X, if_neg hne, MvPowerSeries.coeff_apply] at h1
  simp only [typicalLog, Fin.sum_univ_one, Finsupp.single_eq_same, hlog, pow_one, if_true] at h1
  rw [ha] at h1
  simp [hπ] at h1

/-- Test (Hazewinkel (29.8.2), `G_{1,0}` is Lubin–Tate with logarithm `Σ_k π^{-k} X^{q^k}`): for
`q ≥ 2`, a series with coefficient `π^{-k}` at `X^{q^k}` and `0` elsewhere is a logarithm of the
law of every `G_{1,0}`: `f(F(X, Y)) = f(X) + f(Y)`. -/
theorem lubinTateHeightOne_log_law [IsDomain A] [IsFractionRing A K] (hq : 2 ≤ q)
    (G : LubinTateHeightOne K π q) (f : MvPowerSeries (Fin 1) K)
    (hf : ∀ k, MvPowerSeries.coeff (Finsupp.single 0 (q ^ k)) f = (algebraMap A K π)⁻¹ ^ k)
    (hf0 : ∀ e, (¬∃ k, e = Finsupp.single 0 (q ^ k)) → MvPowerSeries.coeff e f = 0) :
    f.subst (fun j ↦ MvPowerSeries.map (algebraMap A K) (G.law j)) =
      f.subst (fun j ↦ (MvPowerSeries.X (0, j) : MvPowerSeries (Fin 2 × Fin 1) K)) +
        f.subst (fun j ↦ (MvPowerSeries.X (1, j) : MvPowerSeries (Fin 2 × Fin 1) K)) :=
  log_law_of_coeff hq G f (fun k ↦ by
    rw [hf, lubinTateHeightOne_logCoeff (by omega)]
    simp) hf0

/-- Agreement (`G_{1,0}` is Lubin–Tate): for `q ≥ 2` the logarithm of `G_{1,0}` is the library's
Lubin–Tate logarithm `FormalGroup.lubinTateLog π q = Σ_k π^{-k} X^{q^k}`, coefficientwise. -/
theorem lubinTateHeightOne_log_eq_lubinTateLog (hq : 2 ≤ q) (e : Fin 1 →₀ ℕ) :
    MvPowerSeries.coeff e (typicalLog K π q (dieudonneManinMatrices (A := A) 1 0) 0) =
      PowerSeries.coeff (e 0) (FormalGroup.lubinTateLog (algebraMap A K π) q) := by
  have he : e = Finsupp.single 0 (e 0) := by
    refine Finsupp.ext fun j ↦ ?_
    fin_cases j; simp
  rw [MvPowerSeries.coeff_apply]
  simp only [typicalLog, Fin.sum_univ_one, FormalGroup.lubinTateLog, PowerSeries.coeff_mk,
    lubinTateHeightOne_logCoeff (K := K) (π := π) (by omega : q ≠ 0)]
  by_cases h : q ^ Nat.log q (e 0) = e 0
  · rw [if_pos h, if_pos (by rw [h]; exact he)]
    simp
  · rw [if_neg h, if_neg fun h' ↦ h (by
      have := congrArg (· 0) h'
      simpa using this.symm)]

/-- Agreement (`G_{1,0}` is `F_1^A`): for `A` local with residue field of `q ≥ 2` elements, the
logarithm of `G_{1,0}` is the logarithm `FormalAModule.standardLog A K π 1` of the standard formal
`A`-module of height `1`, coefficientwise. -/
theorem lubinTateHeightOne_log_eq_standardLog [IsDomain A] [IsLocalRing A] [IsFractionRing A K]
    (hq : q = Nat.card (IsLocalRing.ResidueField A)) (hq2 : 2 ≤ q) (e : Fin 1 →₀ ℕ) :
    MvPowerSeries.coeff e (typicalLog K π q (dieudonneManinMatrices (A := A) 1 0) 0) =
      PowerSeries.coeff (e 0) (FormalAModule.standardLog A K π 1) := by
  rw [lubinTateHeightOne_log_eq_lubinTateLog hq2, FormalAModule.standardLog, PNat.one_coe,
    pow_one, hq]

/-- Degenerate case (`π ↦ 0`, so `π⁻¹ = 0`): the logarithm of `G_{1,0}` collapses to `X`, and every
`G_{1,0}` is the additive law `X + Y`. -/
theorem lubinTateHeightOne_law_of_eq_zero [IsDomain A] [IsFractionRing A K]
    (hπ : algebraMap A K π = 0) (G : LubinTateHeightOne K π q) :
    G.law 0 = MvPowerSeries.X (0, 0) + MvPowerSeries.X (1, 0) :=
  law_eq_add_of_typicalLog_eq_X G (typicalLog_eq_X (typicalLogCoeff_succ_of_eq_zero hπ _)) 0

/-- Degenerate case, existence half: at `π ↦ 0` a `G_{1,0}` exists (the additive law). -/
theorem lubinTateHeightOne_nonempty_of_eq_zero [IsDomain A] [IsFractionRing A K]
    (hπ : algebraMap A K π = 0) : Nonempty (LubinTateHeightOne K π q) :=
  nonempty_of_typicalLog_eq_X (typicalLog_eq_X (typicalLogCoeff_succ_of_eq_zero hπ _))

/-- The recursion for `G_{n,1}`: `a_1 = π⁻¹ V_1 a_0` and `a_{k+2} = π⁻¹(V_1 a_{k+1} + V_2 a_k)`. -/
theorem simple_m_one_logCoeff (hq : q ≠ 0) (n : ℕ) :
    typicalLogCoeff K π q 1 (dieudonneManinMatrices (A := A) n 1) =
        (algebraMap A K π)⁻¹ • ((dieudonneManinMatrices (A := A) n 1 1).map (algebraMap A K) *
          typicalLogCoeff K π q 0 (dieudonneManinMatrices (A := A) n 1)) ∧
      ∀ k, typicalLogCoeff K π q (k + 2) (dieudonneManinMatrices (A := A) n 1) =
        (algebraMap A K π)⁻¹ • ((dieudonneManinMatrices (A := A) n 1 1).map (algebraMap A K) *
          typicalLogCoeff K π q (k + 1) (dieudonneManinMatrices (A := A) n 1) +
          (dieudonneManinMatrices (A := A) n 1 2).map (algebraMap A K) *
          typicalLogCoeff K π q k (dieudonneManinMatrices (A := A) n 1)) := by
  have hfix := fun k j ↦ dieudonneManinMatrices_fixed (A := A) hq n 1 k j
  refine ⟨?_, fun k ↦ ?_⟩
  · rw [typicalLogCoeff_succ_of_fixed _ hfix]
    simp
  · rw [typicalLogCoeff_succ_of_fixed _ hfix, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hz : ∀ i : Fin k,
        dieudonneManinMatrices (A := A) n 1 ((i : ℕ) + 1 + 1 + 1) = 0 :=
      fun i ↦ dieudonneManinMatrices_eq_zero (by simp) (by simp)
    simp only [Fin.val_zero, Fin.val_succ, zero_add, Nat.sub_zero, Nat.reduceAdd,
      Nat.add_sub_cancel]
    simp only [hz, Matrix.map_zero (algebraMap A K) (map_zero _), zero_mul,
      Finset.sum_const_zero, add_zero]

/-- Characterisation (`G_{1,1}` is Lubin–Tate of `A`-height `2`): the logarithm of `G_{1,1}` has
`a_1 = 0` and `a_2 = π⁻¹`. -/
theorem simple_one_one_logCoeff (hq : q ≠ 0) :
    typicalLogCoeff K π q 1 (dieudonneManinMatrices (A := A) 1 1) = 0 ∧
      typicalLogCoeff K π q 2 (dieudonneManinMatrices (A := A) 1 1) =
        (algebraMap A K π)⁻¹ • 1 := by
  have hfix := fun k j ↦ dieudonneManinMatrices_fixed (A := A) hq 1 1 k j
  have h1 : dieudonneManinMatrices (A := A) 1 1 1 = 0 := by
    ext a b
    fin_cases a; fin_cases b
    simp [dieudonneManinMatrices, shiftMatrix]
  have h2 : dieudonneManinMatrices (A := A) 1 1 2 = 1 := by
    ext a b
    fin_cases a; fin_cases b
    simp [dieudonneManinMatrices, cornerMatrix]
  have ha1 : typicalLogCoeff K π q 1 (dieudonneManinMatrices (A := A) 1 1) = 0 := by
    rw [typicalLogCoeff_succ_of_fixed _ hfix]
    simp [h1]
  refine ⟨ha1, ?_⟩
  rw [typicalLogCoeff_succ_of_fixed _ hfix, Fin.sum_univ_two]
  simp [h1, h2, typicalLogCoeff]

/-- Test (Hazewinkel (29.8.2), log periodicity `a_{k+n+m} = π^{-n} a_k`) for `G_{1,1}`:
`a_{k+2} = π⁻¹ a_k` for every `k`. -/
theorem simple_one_one_logCoeff_add_two (hq : q ≠ 0) (k : ℕ) :
    typicalLogCoeff K π q (k + 2) (dieudonneManinMatrices (A := A) 1 1) =
      (algebraMap A K π)⁻¹ • typicalLogCoeff K π q k (dieudonneManinMatrices (A := A) 1 1) := by
  have h1 : dieudonneManinMatrices (A := A) 1 1 1 = 0 := by
    ext a b
    fin_cases a; fin_cases b
    simp [dieudonneManinMatrices, shiftMatrix]
  have h2 : dieudonneManinMatrices (A := A) 1 1 2 = 1 := by
    ext a b
    fin_cases a; fin_cases b
    simp [dieudonneManinMatrices, cornerMatrix]
  rw [(simple_m_one_logCoeff hq 1).2 k, h1, h2]
  simp

/-- The logarithm of `G_{1,1}` is `Σ_j π^{-j} X^{q^{2j}}`: `a_{2j} = π^{-j}`, `a_{2j+1} = 0`. -/
theorem simple_one_one_logCoeff_eq (hq : q ≠ 0) (j : ℕ) :
    typicalLogCoeff K π q (2 * j) (dieudonneManinMatrices (A := A) 1 1) =
        (algebraMap A K π)⁻¹ ^ j • 1 ∧
      typicalLogCoeff K π q (2 * j + 1) (dieudonneManinMatrices (A := A) 1 1) = 0 := by
  induction j with
  | zero => exact ⟨by simp [typicalLogCoeff], (simple_one_one_logCoeff hq).1⟩
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, show 2 * j + 2 + 1 = 2 * j + 1 + 2 by ring,
      simple_one_one_logCoeff_add_two hq, simple_one_one_logCoeff_add_two hq, ih.1, ih.2,
      smul_smul, pow_succ', smul_zero]
    exact ⟨rfl, rfl⟩

/-- Test (Hazewinkel (29.8.2), `G_{1,1}` has logarithm `Σ_j π^{-j} X^{q^{2j}}`): for `q ≥ 2`, a
series with coefficient `π^{-j}` at `X^{q^{2j}}` and `0` elsewhere is a logarithm of the law of
every `G_{1,1}`: `f(F(X, Y)) = f(X) + f(Y)`. -/
theorem simple_one_one_log_law [IsDomain A] [IsFractionRing A K] (hq : 2 ≤ q)
    (G : DieudonneManinSimple K π q 1 1) (f : MvPowerSeries (Fin 1) K)
    (hf : ∀ j, MvPowerSeries.coeff (Finsupp.single 0 (q ^ (2 * j))) f = (algebraMap A K π)⁻¹ ^ j)
    (hf1 : ∀ j, MvPowerSeries.coeff (Finsupp.single 0 (q ^ (2 * j + 1))) f = 0)
    (hf0 : ∀ e, (¬∃ k, e = Finsupp.single 0 (q ^ k)) → MvPowerSeries.coeff e f = 0) :
    f.subst (fun j ↦ MvPowerSeries.map (algebraMap A K) (G.law j)) =
      f.subst (fun j ↦ (MvPowerSeries.X (0, j) : MvPowerSeries (Fin 2 × Fin 1) K)) +
        f.subst (fun j ↦ (MvPowerSeries.X (1, j) : MvPowerSeries (Fin 2 × Fin 1) K)) := by
  refine log_law_of_coeff hq G f (fun k ↦ ?_) hf0
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [hf, (simple_one_one_logCoeff_eq (by omega) j).1]
    simp
  · rw [hf1, (simple_one_one_logCoeff_eq (by omega) j).2]
    simp

/-- Characterisation (`f_q^2 = V_q` for `G_{2,1}`): the logarithm of `G_{2,1}` has
`a_1 = π⁻¹N`, `a_2 = π⁻¹E` and `a_3 = π⁻²`, since `NE + EN = 1`. -/
theorem simple_two_one_logCoeff (hq : q ≠ 0) :
    typicalLogCoeff K π q 3 (dieudonneManinMatrices (A := A) 2 1) =
      (algebraMap A K π)⁻¹ ^ 2 • 1 := by
  have hfix := fun k j ↦ dieudonneManinMatrices_fixed (A := A) hq 2 1 k j
  have h1 : (dieudonneManinMatrices (A := A) 2 1 1).map (algebraMap A K) = !![0, 1; 0, 0] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [dieudonneManinMatrices, shiftMatrix]
  have h2 : (dieudonneManinMatrices (A := A) 2 1 2).map (algebraMap A K) = !![0, 0; 1, 0] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [dieudonneManinMatrices, cornerMatrix]
  have h3 : dieudonneManinMatrices (A := A) 2 1 3 = 0 :=
    dieudonneManinMatrices_eq_zero (by decide) (by decide)
  have ha0 : typicalLogCoeff K π q 0 (dieudonneManinMatrices (A := A) 2 1) = 1 := by
    simp [typicalLogCoeff]
  have ha1 : typicalLogCoeff K π q 1 (dieudonneManinMatrices (A := A) 2 1) =
      (algebraMap A K π)⁻¹ • !![0, 1; 0, 0] := by
    rw [typicalLogCoeff_succ_of_fixed _ hfix]
    simp [h1, ha0]
  have ha2 : typicalLogCoeff K π q 2 (dieudonneManinMatrices (A := A) 2 1) =
      (algebraMap A K π)⁻¹ • !![0, 0; 1, 0] := by
    rw [typicalLogCoeff_succ_of_fixed _ hfix, Fin.sum_univ_two]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, zero_add, Nat.sub_zero, Nat.sub_self,
      Nat.reduceAdd, h1, h2, ha1, ha0]
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  rw [typicalLogCoeff_succ_of_fixed _ hfix, Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, Nat.sub_zero, h1, h2,
    h3, ha2, ha1, ha0]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [sq]

/-- Test (Hazewinkel (29.8.2), log periodicity `a_{k+n+m} = π^{-n} a_k`) for `G_{2,1}`:
`a_{k+3} = π⁻² a_k` for every `k` (`N² = E² = 0`, `NE + EN = 1`). -/
theorem simple_two_one_logCoeff_add_three (hq : q ≠ 0) (k : ℕ) :
    typicalLogCoeff K π q (k + 3) (dieudonneManinMatrices (A := A) 2 1) =
      (algebraMap A K π)⁻¹ ^ 2 • typicalLogCoeff K π q k (dieudonneManinMatrices (A := A) 2 1) := by
  obtain ⟨hrec1, hrec⟩ := simple_m_one_logCoeff (K := K) (π := π) (A := A) hq 2
  set N := (dieudonneManinMatrices (A := A) 2 1 1).map (algebraMap A K)
  set E := (dieudonneManinMatrices (A := A) 2 1 2).map (algebraMap A K)
  have hN : N = !![0, 1; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N, dieudonneManinMatrices, shiftMatrix]
  have hE : E = !![0, 0; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E, dieudonneManinMatrices, cornerMatrix]
  have hNN : N * N = 0 := by rw [hN]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hEE : E * E = 0 := by rw [hE]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hNE : N * E + E * N = 1 := by
    rw [hN, hE]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hEa : E * typicalLogCoeff K π q (k + 1) (dieudonneManinMatrices (A := A) 2 1) =
      (algebraMap A K π)⁻¹ •
        (E * N * typicalLogCoeff K π q k (dieudonneManinMatrices (A := A) 2 1)) := by
    cases k with
    | zero => rw [zero_add, hrec1, Matrix.mul_smul, Matrix.mul_assoc]
    | succ k =>
      rw [show k + 1 + 1 = k + 2 from rfl, hrec k, Matrix.mul_smul, Matrix.mul_add,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, hEE, Matrix.zero_mul, add_zero]
  rw [show k + 3 = k + 1 + 2 from rfl, hrec (k + 1), hEa, show k + 1 + 1 = k + 2 from rfl,
    hrec k, Matrix.mul_smul, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hNN,
    Matrix.zero_mul, zero_add, ← _root_.smul_add, ← Matrix.add_mul, hNE, Matrix.one_mul, smul_smul,
    sq]

/-- Degenerate case (`π ↦ 0`, so `π⁻¹ = 0`): every `a_{k+1}` of `G_{n,m}` vanishes, the logarithm
is `X`, and every `G_{n,m}` is the additive law `X + Y`. -/
theorem simple_law_of_eq_zero [IsDomain A] [IsFractionRing A K] (hπ : algebraMap A K π = 0)
    {n m : ℕ} (G : DieudonneManinSimple K π q n m) (i : Fin n) :
    G.law i = MvPowerSeries.X (0, i) + MvPowerSeries.X (1, i) :=
  law_eq_add_of_typicalLog_eq_X G (typicalLog_eq_X (typicalLogCoeff_succ_of_eq_zero hπ _)) i

/-- Degenerate case, existence half: at `π ↦ 0` a `G_{n,m}` exists (the additive law). -/
theorem simple_nonempty_of_eq_zero [IsDomain A] [IsFractionRing A K]
    (hπ : algebraMap A K π = 0) (n m : ℕ) : Nonempty (DieudonneManinSimple K π q n m) :=
  nonempty_of_typicalLog_eq_X (typicalLog_eq_X (typicalLogCoeff_succ_of_eq_zero hπ _))

end FormalAModule.Sanity

namespace FormalAModule.Sanity.InfiniteTwoPrep

open MvPowerSeries

/-- The coefficient `(a - a²)/2 = -a(a - 1)/2 ∈ ℤ` of `X_1²` in `[a](X)_0`. -/
def smulCoeff (a : ℤ) : ℤ := -(a * (a - 1) / 2)

theorem two_mul_smulCoeff (a : ℤ) : (2 : ℚ) * smulCoeff a = a - a ^ 2 := by
  have h : 2 * (a * (a - 1) / 2) = a * (a - 1) :=
    Int.mul_ediv_cancel' (even_iff_two_dvd.mp (Int.even_mul_pred_self a))
  have h' : (2 : ℚ) * ((a * (a - 1) / 2 : ℤ) : ℚ) = a * (a - 1) := by exact_mod_cast h
  simp only [smulCoeff, Int.cast_neg]
  linear_combination -h'

theorem shift_sq : !![(0 : ℚ), 1; 0, 0] ^ 2 = 0 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [sq]

theorem single_zero_one_ne :
    (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 2 := by
  rw [Ne, Finsupp.single_eq_single_iff]
  simp

theorem nat_log_two_two : Nat.log 2 2 = 1 := by
  simpa using Nat.log_pow (by norm_num : 1 < 2) 1

theorem two_mul_C_half {τ : Type} : (2 : MvPowerSeries τ ℚ) * C (2⁻¹ : ℚ) = 1 := by
  rw [← map_ofNat C 2, ← map_mul]
  norm_num

/-- The substitution `V` of `G_{2,∞}` over `ℤ`. -/
abbrev V2 : ℕ → Matrix (Fin 2) (Fin 2) ℤ := infiniteHeightMatrices 2

theorem V2_fixed (k j : ℕ) : (V2 j).map (· ^ 2 ^ k) = V2 j := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [V2, infiniteHeightMatrices, shiftMatrix] <;> split_ifs <;> simp

theorem V2_one : (V2 1).map (algebraMap ℤ ℚ) = !![0, 1; 0, 0] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [V2, infiniteHeightMatrices, shiftMatrix]

theorem V2_eq_zero {j : ℕ} (h : j ≠ 1) : V2 j = 0 := by
  simp [V2, infiniteHeightMatrices, h]

/-- `a_k(V) = 2^{-k} N^k` for `G_{2,∞}`. -/
theorem logCoeff_eq (k : ℕ) :
    typicalLogCoeff ℚ (2 : ℤ) 2 k V2 = ((2 : ℚ)⁻¹ ^ k) • !![(0 : ℚ), 1; 0, 0] ^ k := by
  induction k with
  | zero => simp [typicalLogCoeff]
  | succ k ih =>
    rw [Sanity.typicalLogCoeff_succ_of_fixed _ V2_fixed, Fin.sum_univ_succ]
    have hz : ∀ i : Fin k, V2 ((i.succ : ℕ) + 1) = 0 := fun i ↦ V2_eq_zero (by simp)
    simp only [Fin.val_zero, zero_add, Nat.sub_zero, V2_one, hz, ih,
      Matrix.map_zero (algebraMap ℤ ℚ) (map_zero _), zero_mul, Finset.sum_const_zero, add_zero,
      Matrix.mul_smul, smul_smul, pow_succ', map_ofNat]

theorem logCoeff_entry (k : ℕ) (a b : Fin 2) :
    typicalLogCoeff ℚ (2 : ℤ) 2 k V2 a b =
      if k = 0 then (if a = b then 1 else 0)
      else if k = 1 ∧ a = 0 ∧ b = 1 then 2⁻¹ else 0 := by
  rw [logCoeff_eq]
  rcases k with _ | _ | k
  · fin_cases a <;> fin_cases b <;> simp
  · fin_cases a <;> fin_cases b <;> simp
  · have : !![(0 : ℚ), 1; 0, 0] ^ (k + 1 + 1) = 0 := by
      rw [show k + 1 + 1 = 2 + k by omega, pow_add, shift_sq, zero_mul]
    rw [this]
    simp

theorem typicalLog_zero_eq :
    typicalLog ℚ (2 : ℤ) 2 V2 0 = X 0 + C (2⁻¹ : ℚ) * X 1 ^ 2 := by
  ext e
  rw [MvPowerSeries.coeff_apply]
  simp only [typicalLog, Fin.sum_univ_two, logCoeff_entry, map_add, coeff_X, coeff_C_mul,
    coeff_X_pow]
  by_cases h0 : e = Finsupp.single 0 1
  · subst h0
    simp [single_zero_one_ne]
  by_cases h1 : e = Finsupp.single 1 2
  · subst h1
    simp [single_zero_one_ne.symm, nat_log_two_two]
  simp only [h0, h1, if_false, mul_zero, add_zero]
  generalize Nat.log 2 (e 0) = L0
  generalize Nat.log 2 (e 1) = L1
  split_ifs <;> simp_all

theorem typicalLog_one_eq : typicalLog ℚ (2 : ℤ) 2 V2 1 = X 1 := by
  ext e
  rw [MvPowerSeries.coeff_apply]
  simp only [typicalLog, Fin.sum_univ_two, logCoeff_entry, coeff_X]
  by_cases h1 : e = Finsupp.single 1 1
  · subst h1
    simp [Finsupp.single_eq_single_iff]
  simp only [h1, if_false]
  generalize Nat.log 2 (e 0) = L0
  generalize Nat.log 2 (e 1) = L1
  split_ifs <;> subst_vars <;> simp_all [Finsupp.single_eq_single_iff]

theorem subst_typicalLog_zero {τ : Type} (a : Fin 2 → MvPowerSeries τ ℚ) (ha : HasSubst a) :
    (typicalLog ℚ (2 : ℤ) 2 V2 0).subst a = a 0 + C (2⁻¹ : ℚ) * a 1 ^ 2 := by
  rw [typicalLog_zero_eq, subst_add ha, subst_mul ha, subst_pow ha, subst_X ha, subst_X ha,
    subst_C]

theorem subst_typicalLog_one {τ : Type} (a : Fin 2 → MvPowerSeries τ ℚ) (ha : HasSubst a) :
    (typicalLog ℚ (2 : ℤ) 2 V2 1).subst a = a 1 := by
  rw [typicalLog_one_eq, subst_X ha]

/-- The law of `G_{2,∞}` over `ℤ` (`π = q = 2`): `F_0 = X_0 + Y_0 - X_1 Y_1`, `F_1 = X_1 + Y_1`. -/
def lawTwo : Fin 2 → MvPowerSeries (Fin 2 × Fin 2) ℤ :=
  ![X (0, 0) + X (1, 0) - X (0, 1) * X (1, 1), X (0, 1) + X (1, 1)]

/-- `[a](X)` of `G_{2,∞}` over `ℤ`: `([a]X)_0 = aX_0 + ((a - a²)/2) X_1²`, `([a]X)_1 = aX_1`. -/
def smulTwo (a : ℤ) : Fin 2 → MvPowerSeries (Fin 2) ℤ :=
  ![C a * X 0 + C (smulCoeff a) * X 1 ^ 2, C a * X 1]

end FormalAModule.Sanity.InfiniteTwoPrep

namespace FormalAModule.Sanity

open MvPowerSeries FormalAModule.Sanity.InfiniteTwoPrep

/-- Inhabitant of `TypicalSpecialization`: `G_{2,∞}(X, Y)` over `A = ℤ ⊂ K = ℚ` with `π = q = 2`
(Hazewinkel (29.8.2)), the two-dimensional formal `ℤ`-module of infinite height, the
specialisation of the universal `ℤ`-typical module at `V_1 = N = [[0, 1], [0, 0]]`, `V_i = 0` for
`i ≠ 1`. Its logarithm is `(X_0 + X_1²/2, X_1)`, `π f_0 = w_1(X_1, X_0)`, so it is the length-two
Witt vector group: `F(X, Y) = (X_0 + Y_0 - X_1 Y_1, X_1 + Y_1)`,
`[a](X) = (aX_0 + ((a - a²)/2) X_1², aX_1)`.
Catalogue: ht-con-the-explicit-simple-formal-a-module-g-n-m-x-y. -/
def infiniteTwo_prepWitness :
    TypicalSpecialization ℚ (2 : ℤ) 2 2 (infiniteHeightMatrices 2) where
  law := lawTwo
  smul := smulTwo
  constantCoeff_law i := by
    fin_cases i <;> simp [lawTwo]
  constantCoeff_smul a i := by
    fin_cases i <;> simp [smulTwo]
  log_law i := by
    have hl : HasSubst fun j ↦ MvPowerSeries.map (algebraMap ℤ ℚ) (lawTwo j) :=
      hasSubst_of_constantCoeff_zero fun j ↦ by
        rw [constantCoeff_map]
        fin_cases j <;> simp [lawTwo]
    have hX (c : Fin 2) : HasSubst fun j : Fin 2 ↦
        (X (c, j) : MvPowerSeries (Fin 2 × Fin 2) ℚ) :=
      hasSubst_of_constantCoeff_zero fun j ↦ constantCoeff_X _
    have h2 := two_mul_C_half (τ := Fin 2 × Fin 2)
    fin_cases i
    · change (typicalLog ℚ (2 : ℤ) 2 V2 0).subst _ = (typicalLog ℚ (2 : ℤ) 2 V2 0).subst _ +
        (typicalLog ℚ (2 : ℤ) 2 V2 0).subst _
      rw [subst_typicalLog_zero _ hl, subst_typicalLog_zero _ (hX 0),
        subst_typicalLog_zero _ (hX 1)]
      simp only [lawTwo, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_sub, map_mul,
        map_X]
      linear_combination (X (0, 1) * X (1, 1) : MvPowerSeries (Fin 2 × Fin 2) ℚ) * h2
    · change (typicalLog ℚ (2 : ℤ) 2 V2 1).subst _ = (typicalLog ℚ (2 : ℤ) 2 V2 1).subst _ +
        (typicalLog ℚ (2 : ℤ) 2 V2 1).subst _
      rw [subst_typicalLog_one _ hl, subst_typicalLog_one _ (hX 0),
        subst_typicalLog_one _ (hX 1)]
      simp [lawTwo]
  log_smul a i := by
    have hs : HasSubst fun j ↦ MvPowerSeries.map (algebraMap ℤ ℚ) (smulTwo a j) :=
      hasSubst_of_constantCoeff_zero fun j ↦ by
        rw [constantCoeff_map]
        fin_cases j <;> simp [smulTwo]
    have h2 := two_mul_C_half (τ := Fin 2)
    have hc : (2 : MvPowerSeries (Fin 2) ℚ) * C (smulCoeff a : ℚ) =
        C (a : ℚ) - C (a : ℚ) ^ 2 := by
      rw [← map_ofNat C 2, ← map_mul, two_mul_smulCoeff, map_sub, map_pow]
    fin_cases i
    · change (typicalLog ℚ (2 : ℤ) 2 V2 0).subst _ = _ • typicalLog ℚ (2 : ℤ) 2 V2 0
      rw [subst_typicalLog_zero _ hs, typicalLog_zero_eq, smul_eq_C_mul]
      simp only [smulTwo, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul, map_pow,
        map_X, eq_intCast, algebraMap_int_eq, map_intCast] at hc ⊢
      linear_combination (X 1 ^ 2 : MvPowerSeries (Fin 2) ℚ) *
        (-((smulCoeff a : ℤ) : MvPowerSeries (Fin 2) ℚ) * h2 + C (2⁻¹ : ℚ) * hc)
    · change (typicalLog ℚ (2 : ℤ) 2 V2 1).subst _ = _ • typicalLog ℚ (2 : ℤ) 2 V2 1
      rw [subst_typicalLog_one _ hs, typicalLog_one_eq, smul_eq_C_mul]
      simp [smulTwo]

end FormalAModule.Sanity

