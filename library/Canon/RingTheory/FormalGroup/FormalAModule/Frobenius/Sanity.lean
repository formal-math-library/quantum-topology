import Canon.Lemmas.ComplementaryLemmas.FormalGroup.FrobeniusComparison
import Canon.RingTheory.FormalGroup.FormalAModule.Frobenius
import Mathlib.RingTheory.WittVector.Verschiebung

noncomputable section

open MvPowerSeries

namespace FormalAModule.FrobeniusSanity

open FormalAModule MvFormalAModule

/-- `X_j(γ(t)) = γ_j(t)` for a curve `γ`. -/
theorem subst_X_curve {R : Type*} [CommRing R] {m : ℕ} (γ : Fin m → PowerSeries R)
    (hγ : ∀ j, PowerSeries.constantCoeff (γ j) = 0) (j : Fin m) :
    (X j : MvPowerSeries (Fin m) R).subst γ = γ j :=
  subst_X (hasSubst_of_constantCoeff_zero hγ) j

/-- In the additive law, `γ +_F δ = γ + δ`. -/
theorem additive_add_toFun {B : Type*} [CommRing B] {n : ℕ}
    (γ δ : (MvFormalGroup.additive B n).Curve) : (γ + δ).toFun = γ.toFun + δ.toFun := by
  funext i
  have ha : HasSubst (fun p : Fin 2 × Fin n ↦ ![γ.toFun, δ.toFun] p.1 p.2) :=
    hasSubst_of_constantCoeff_zero fun p ↦ by
      rcases p with ⟨k, j⟩
      fin_cases k
      exacts [γ.constantCoeff_eq_zero j, δ.constantCoeff_eq_zero j]
  change (X (0, i) + X (1, i) : MvPowerSeries (Fin 2 × Fin n) B).subst _ = _
  rw [subst_add ha, subst_X ha, subst_X ha]
  rfl

/-- The step `g ↦ X − (f − X)(g)` of the iteration defining `compInv f`. -/
def step {R : Type*} [CommRing R] {m : ℕ} (f : Fin m → MvPowerSeries (Fin m) R)
    (g : Fin m → MvPowerSeries (Fin m) R) : Fin m → MvPowerSeries (Fin m) R :=
  fun j ↦ X j - (f j - X j).subst g

/-- `compInv X = X`. -/
theorem compInv_X {R : Type*} [CommRing R] {m : ℕ} :
    compInv (fun i ↦ X i : Fin m → MvPowerSeries (Fin m) R) = fun i ↦ X i := by
  have hstep : step (fun i ↦ X i : Fin m → MvPowerSeries (Fin m) R) X = X := by
    funext i
    simp only [step, sub_self]
    rw [← coe_substAlgHom HasSubst.X, map_zero, sub_zero]
  funext i
  ext n
  change coeff n ((step _)^[n.degree] X i) = _
  rw [Function.iterate_fixed hstep]

/-- The iterates of `step f` have no constant term when `f` has none. -/
theorem constantCoeff_step_iterate {R : Type*} [CommRing R] {m : ℕ}
    {f : Fin m → MvPowerSeries (Fin m) R} (hf : ∀ j, constantCoeff (f j) = 0) (d : ℕ)
    (i : Fin m) : constantCoeff ((step f)^[d] X i) = 0 := by
  induction d generalizing i with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    simp only [step, map_sub, constantCoeff_X, zero_sub, neg_eq_zero]
    exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero ih) ih (by simp [hf])

/-- Coefficientwise maps commute with the iterates of `step`. -/
theorem map_step_iterate {R S : Type*} [CommRing R] [CommRing S] {m : ℕ} (φ : R →+* S)
    {f : Fin m → MvPowerSeries (Fin m) R} (hf : ∀ j, constantCoeff (f j) = 0) (d : ℕ) :
    (fun i ↦ map φ ((step f)^[d] X i)) = (step fun j ↦ map φ (f j))^[d] X := by
  induction d with
  | zero => funext i; simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    funext i
    simp only [step, map_sub, map_X]
    rw [map_subst (hasSubst_of_constantCoeff_zero (constantCoeff_step_iterate hf d))]
    simp only [map_sub, map_X]

/-- Coefficientwise maps commute with `compInv`. -/
theorem map_compInv {R S : Type*} [CommRing R] [CommRing S] {m : ℕ} (φ : R →+* S)
    {f : Fin m → MvPowerSeries (Fin m) R} (hf : ∀ j, constantCoeff (f j) = 0) (i : Fin m) :
    map φ (compInv f i) = compInv (fun j ↦ map φ (f j)) i := by
  ext n
  rw [coeff_map]
  change φ (coeff n ((step f)^[n.degree] X i)) = coeff n ((step _)^[n.degree] X i)
  rw [← congrFun (map_step_iterate φ hf n.degree) i, coeff_map]

/-- `compInv f` has no constant term. -/
theorem constantCoeff_compInv {R : Type*} [CommRing R] {m : ℕ}
    (f : Fin m → MvPowerSeries (Fin m) R) (i : Fin m) : constantCoeff (compInv f i) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  change coeff 0 ((step f)^[(0 : Fin m →₀ ℕ).degree] X i) = 0
  simp

/-- Agreement modulo degree `k` is agreement of the coefficients of degree `< k`. -/
theorem truncTotal_eq_iff {σ R : Type*} [Finite σ] [CommRing R] {k : ℕ}
    {f g : MvPowerSeries σ R} :
    truncTotal k f = truncTotal k g ↔ ∀ n : σ →₀ ℕ, n.degree < k → coeff n f = coeff n g := by
  constructor
  · intro h n hn
    rw [← coeff_truncTotal f hn, ← coeff_truncTotal g hn, h]
  · intro h
    ext n
    by_cases hn : n.degree < k
    · rw [coeff_truncTotal f hn, coeff_truncTotal g hn, h n hn]
    · rw [coeff_truncTotal_eq_zero _ (not_lt.mp hn), coeff_truncTotal_eq_zero _ (not_lt.mp hn)]

/-- Substitution respects congruence modulo degree `k`. -/
theorem truncTotal_subst_congr {σ τ R : Type*} [Finite σ] [Finite τ] [CommRing R] {k : ℕ}
    {f f' : MvPowerSeries σ R} {a a' : σ → MvPowerSeries τ R}
    (ha : ∀ i, constantCoeff (a i) = 0) (ha' : ∀ i, constantCoeff (a' i) = 0)
    (hf : truncTotal k f = truncTotal k f') (haa : ∀ i, truncTotal k (a i) = truncTotal k (a' i)) :
    truncTotal k (f.subst a) = truncTotal k (f'.subst a') := by
  rw [truncTotal_subst ha, truncTotal_subst ha', hf]
  simp_rw [haa]

/-- `f ≡ X` modulo degree `k` gives `compInv f ≡ X` modulo degree `k`. -/
theorem truncTotal_compInv {R : Type*} [CommRing R] {m k : ℕ}
    {f : Fin m → MvPowerSeries (Fin m) R} (hf0 : ∀ j, constantCoeff (f j) = 0)
    (hf : ∀ j, truncTotal k (f j) = truncTotal k (X j)) (i : Fin m) :
    truncTotal k (compInv f i) = truncTotal k (X i) := by
  have hit : ∀ d i, truncTotal k ((step f)^[d] X i) = truncTotal k (X i) := by
    intro d
    induction d with
    | zero => intro i; rfl
    | succ d ih =>
      intro i
      rw [Function.iterate_succ_apply']
      simp only [step, map_sub]
      have h0 := truncTotal_subst_congr (k := k) (f := f i - X i) (f' := 0)
        (constantCoeff_step_iterate hf0 d) (constantCoeff_step_iterate hf0 d)
        (by rw [map_sub, hf i, sub_self, map_zero]) (fun _ ↦ rfl)
      rw [h0, ← coe_substAlgHom (hasSubst_of_constantCoeff_zero (constantCoeff_step_iterate hf0 d)),
        map_zero, map_zero, sub_zero]
  refine truncTotal_eq_iff.mpr fun n hn ↦ ?_
  change coeff n ((step f)^[n.degree] X i) = _
  exact truncTotal_eq_iff.mp (hit _ i) n hn

/-- `f ≡ X` modulo degree `k` gives `f⁻¹(f(X) + f(Y)) ≡ X + Y` modulo degree `k`. -/
theorem truncTotal_lawOfLog {R : Type*} [CommRing R] {m k : ℕ}
    {f : Fin m → MvPowerSeries (Fin m) R} (hf0 : ∀ j, constantCoeff (f j) = 0)
    (hf : ∀ j, truncTotal k (f j) = truncTotal k (X j)) (i : Fin m) :
    truncTotal k (lawOfLog f i) =
      truncTotal k (X (0, i) + X (1, i) : MvPowerSeries (Fin 2 × Fin m) R) := by
  have hX : ∀ l : Fin 2, ∀ j,
      constantCoeff ((fun k ↦ (X (l, k) : MvPowerSeries (Fin 2 × Fin m) R)) j) = 0 :=
    fun _ _ ↦ constantCoeff_X _
  have hs : ∀ l : Fin 2, HasSubst (fun k ↦ (X (l, k) : MvPowerSeries (Fin 2 × Fin m) R)) :=
    fun l ↦ hasSubst_of_constantCoeff_zero (hX l)
  have ha : ∀ j, constantCoeff ((f j).subst (fun k ↦ (X (0, k) : MvPowerSeries (Fin 2 × Fin m) R)) +
      (f j).subst (fun k ↦ (X (1, k) : MvPowerSeries (Fin 2 × Fin m) R))) = 0 := fun j ↦ by
    rw [map_add, constantCoeff_subst_eq_zero (hs 0) (hX 0) (hf0 j),
      constantCoeff_subst_eq_zero (hs 1) (hX 1) (hf0 j), add_zero]
  have ha' : ∀ j, constantCoeff (X (0, j) + X (1, j) : MvPowerSeries (Fin 2 × Fin m) R) = 0 :=
    fun j ↦ by simp
  have haa : ∀ j, truncTotal k ((f j).subst (fun k ↦ (X (0, k) : MvPowerSeries (Fin 2 × Fin m) R)) +
      (f j).subst (fun k ↦ (X (1, k) : MvPowerSeries (Fin 2 × Fin m) R))) =
      truncTotal k (X (0, j) + X (1, j) : MvPowerSeries (Fin 2 × Fin m) R) := fun j ↦ by
    rw [map_add, map_add, truncTotal_subst_congr (hX 0) (hX 0) (hf j) (fun _ ↦ rfl),
      truncTotal_subst_congr (hX 1) (hX 1) (hf j) (fun _ ↦ rfl), subst_X (hs 0), subst_X (hs 1)]
  rw [lawOfLog, truncTotal_subst_congr ha ha' (truncTotal_compInv hf0 hf i) haa,
    subst_X (hasSubst_of_constantCoeff_zero ha')]

/-- The coefficients of `functionalEquationSeries`. -/
theorem coeff_functionalEquationSeries {A K : Type*} [CommRing A] [CommRing K] [Algebra A K]
    {n : ℕ} (σ : K →+* K) (q : ℕ) (hq : 1 < q) (s : ℕ+ → Matrix (Fin n) (Fin n) K)
    (g : Fin n → MvPowerSeries (Fin n) A) (j : Fin n) (e : Fin n →₀ ℕ) :
    coeff e (MvPowerSeries.functionalEquationSeries σ q hq s g j) =
      MvPowerSeries.functionalEquationSeries.go σ q s g hq e.degree e j := rfl

/-- The degree-`0` coefficient of `functionalEquationSeries` is `0`. -/
theorem functionalEquationSeries_go_zero {A K : Type*} [CommRing A] [CommRing K] [Algebra A K]
    {n : ℕ} (σ : K →+* K) (q : ℕ) (hq : 1 < q) (s : ℕ+ → Matrix (Fin n) (Fin n) K)
    (g : Fin n → MvPowerSeries (Fin n) A) (e : Fin n →₀ ℕ) (j : Fin n) :
    MvPowerSeries.functionalEquationSeries.go σ q s g hq 0 e j = 0 := by
  rw [MvPowerSeries.functionalEquationSeries.go.eq_def]; rfl

/-- Below degree `q` the functional-equation series agrees with `g`. -/
theorem functionalEquationSeries_go_of_degree_lt {A K : Type*} [CommRing A] [CommRing K]
    [Algebra A K] {n : ℕ} (σ : K →+* K) (q : ℕ) (hq : 1 < q) (s : ℕ+ → Matrix (Fin n) (Fin n) K)
    (g : Fin n → MvPowerSeries (Fin n) A) (e : Fin n →₀ ℕ) (he : e ≠ 0) (hq' : e.degree < q)
    (j : Fin n) :
    MvPowerSeries.functionalEquationSeries.go σ q s g hq e.degree e j =
      algebraMap A K (coeff e (g j)) := by
  obtain ⟨N, hN⟩ : ∃ N, e.degree = N + 1 :=
    Nat.exists_eq_succ_of_ne_zero (by rwa [Ne, Finsupp.degree_eq_zero_iff])
  obtain ⟨j', hj'⟩ : ∃ j', e j' ≠ 0 := by
    by_contra hc
    push Not at hc
    exact he (Finsupp.ext hc)
  rw [hN, MvPowerSeries.functionalEquationSeries.go.eq_def]
  dsimp only
  rw [Finset.sum_eq_zero, add_zero]
  intro i _
  rw [if_neg]
  intro hd
  exact hj' (Nat.eq_zero_of_dvd_of_lt (hd j') (lt_of_le_of_lt (Finsupp.le_degree j' e)
    (hq'.trans_le (Nat.le_self_pow (Nat.succ_ne_zero i) q))))

/-- A map killing the `sᵢ` sends the functional-equation series to `g`. -/
theorem map_functionalEquationSeries_go {A K S : Type*} [CommRing A] [CommRing K] [Algebra A K]
    [CommRing S] {n : ℕ} (σ : K →+* K) (q : ℕ) (hq : 1 < q) (s : ℕ+ → Matrix (Fin n) (Fin n) K)
    (g : Fin n → MvPowerSeries (Fin n) A) (ψ : K →+* S) (hs : ∀ i r k, ψ (s i r k) = 0)
    (N : ℕ) (e : Fin n →₀ ℕ) (j : Fin n) :
    ψ (MvPowerSeries.functionalEquationSeries.go σ q s g hq N e j) =
      if N = 0 then 0 else ψ (algebraMap A K (coeff e (g j))) := by
  rcases N with _ | N
  · rw [functionalEquationSeries_go_zero]; simp
  · rw [MvPowerSeries.functionalEquationSeries.go.eq_def]
    simp only [Pi.add_apply, Finset.sum_apply, map_add, map_sum, add_eq_left,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, add_eq_left]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs <;> simp [Matrix.mulVec, dotProduct, map_sum, hs]

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- The coefficients of a series given as a function. -/
theorem coeff_fun {σ R : Type*} [Semiring R] (F : (σ →₀ ℕ) → R) (n : σ →₀ ℕ) :
    coeff n (F : MvPowerSeries σ R) = F n := rfl

/-- `f^V` at `V = 0` is `X`. -/
theorem map_logV {A K S : Type*} [CommRing A] [Field K] [Algebra A K] [CommRing S] (π : A)
    {q : ℕ} (hq : 2 ≤ q) (m : ℕ) (ψ : MvPolynomial (VIdx m) K →+* S)
    (hψ : ∀ v, ψ (MvPolynomial.X v) = 0) (j : Fin m) :
    map ψ (logV A K π hq m j) = X j := by
  ext e
  rw [coeff_map, logV, coeff_functionalEquationSeries, map_functionalEquationSeries_go _ _ _ _ _ ψ
    (by intro i r k; simp [hψ])]
  split_ifs with h
  · rw [(Finsupp.degree_eq_zero_iff _).mp h]; simp
  · rw [coeff_X, coeff_X]; split_ifs <;> simp

/-- `f^V ≡ X` modulo degree `q`. -/
theorem truncTotal_logV {A K : Type*} [CommRing A] [Field K] [Algebra A K] (π : A)
    {q : ℕ} (hq : 2 ≤ q) (m : ℕ) {k : ℕ} (hk : k ≤ q) (j : Fin m) :
    truncTotal k (logV A K π hq m j) = truncTotal k (X j) := by
  refine truncTotal_eq_iff.mpr fun e he ↦ ?_
  rw [logV, coeff_functionalEquationSeries]
  by_cases h0 : e = 0
  · subst h0; rw [(Finsupp.degree_eq_zero_iff _).mpr rfl, functionalEquationSeries_go_zero]; simp
  · rw [functionalEquationSeries_go_of_degree_lt _ _ _ _ _ e h0 (he.trans_le hk), coeff_X, coeff_X]
    split_ifs <;> simp

/-- `f^S` at `S = 0` is `X`. -/
theorem map_logS {K S : Type*} [Field K] [CommRing S] (m : ℕ)
    (ψ : MvPolynomial (SIdx m) K →+* S) (hψ : ∀ v, ψ (MvPolynomial.X v) = 0) (j : Fin m) :
    map ψ (logS K m j) = X j := by
  ext n
  rw [coeff_map]
  unfold logS
  rw [coeff_fun]
  split_ifs with h h'
  · rw [hψ, coeff_X, if_neg]
    rintro rfl
    simp at h
  · rw [h', map_one, coeff_X, if_pos rfl]
  · rw [map_zero, coeff_X, if_neg h']

/-- `f^S ≡ X` modulo degree `2`. -/
theorem truncTotal_logS (K : Type*) [Field K] (m : ℕ) (j : Fin m) :
    truncTotal 2 (logS K m j) = truncTotal 2 (X j) := by
  refine truncTotal_eq_iff.mpr fun e he ↦ ?_
  unfold logS
  rw [coeff_fun, dif_neg fun h ↦ absurd h.1 (not_le.mpr he), coeff_X]

/-- `f^S` has no constant term. -/
theorem constantCoeff_logS (K : Type*) [Field K] (m : ℕ) (j : Fin m) :
    constantCoeff (logS K m j) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,
    ← coeff_truncTotal _ (by simp : (0 : Fin m →₀ ℕ).degree < 2),
    truncTotal_logS, coeff_truncTotal _ (by simp), coeff_zero_X]

/-- `f^# ≡ X` modulo degree `2`. -/
theorem truncTotal_logSharp {A K : Type*} [CommRing A] [Field K] [Algebra A K] (π : A)
    {q : ℕ} (hq : 2 ≤ q) (m : ℕ) (j : Fin m) :
    truncTotal 2 (logSharp A K π hq m j) = truncTotal 2 (X j) := by
  refine truncTotal_eq_iff.mpr fun e he ↦ ?_
  rw [logSharp]; erw [coeff_functionalEquationSeries]
  by_cases h0 : e = 0
  · subst h0
    rw [(Finsupp.degree_eq_zero_iff _).mpr rfl]
    erw [functionalEquationSeries_go_zero]
    simp
  · erw [functionalEquationSeries_go_of_degree_lt _ _ _ _ _ e h0 (he.trans_le hq)]
    erw [coeff_fun]
    have : ∀ l, ¬ 2 ≤ e l := fun l h ↦ absurd ((h.trans (Finsupp.le_degree l e)).trans_lt he)
      (lt_irrefl 2)
    simp only [coeff_X]
    rw [Finset.sum_eq_zero fun l _ ↦ dif_neg fun h ↦ this l h.2.1, add_zero]
    split_ifs <;> simp

/-- A series `≡ X_j` modulo degree `k ≥ 1` has no constant term. -/
theorem constantCoeff_of_truncTotal {σ R : Type*} [Finite σ] [CommRing R] {k : ℕ} (hk : 0 < k)
    {f : MvPowerSeries σ R} {j : σ} (h : truncTotal k f = truncTotal k (X j)) :
    constantCoeff f = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, truncTotal_eq_iff.mp h 0 (by simpa using hk),
    coeff_zero_X]

/-- `f ≡ X_j` modulo degree `k` is preserved by coefficientwise maps. -/
theorem truncTotal_map_of_eq_X {σ R S : Type*} [Finite σ] [CommRing R] [CommRing S] {k : ℕ}
    (ψ : R →+* S) {f : MvPowerSeries σ R} {j : σ} (h : truncTotal k f = truncTotal k (X j)) :
    truncTotal k (map ψ f) = truncTotal k (X j) := by
  classical
  refine truncTotal_eq_iff.mpr fun n hn ↦ ?_
  rw [coeff_map, truncTotal_eq_iff.mp h n hn, coeff_X, coeff_X]
  split_ifs <;> simp

/-- `f^{S#} ≡ X` modulo degree `2`. -/
theorem truncTotal_logSSharp {A K : Type*} [CommRing A] [Field K] [Algebra A K] (π : A)
    {q : ℕ} (hq : 2 ≤ q) (m : ℕ) (j : Fin m) :
    truncTotal 2 (logSSharp A K π hq m j) = truncTotal 2 (X j) := by
  rw [logSSharp, truncTotal_subst_congr (constantCoeff_logS K m) (fun _ ↦ constantCoeff_X _)
    (truncTotal_logSharp π hq m j) (truncTotal_logS K m), subst_X HasSubst.X]

/-- `f^{S#}` at `S = 0` is `X`. -/
theorem map_logSSharp {A K S : Type*} [CommRing A] [Field K] [Algebra A K] [CommRing S] (π : A)
    {q : ℕ} (hq : 2 ≤ q) (m : ℕ) (ψ : MvPolynomial (SIdx m) K →+* S)
    (hψ : ∀ v, ψ (MvPolynomial.X v) = 0) (j : Fin m) :
    map ψ (logSSharp A K π hq m j) = X j := by
  have hS : map ψ (logSharp A K π hq m j) = X j := by
    ext e
    rw [coeff_map, logSharp]
    erw [coeff_functionalEquationSeries]
    erw [map_functionalEquationSeries_go _ _ _ _ _ ψ (by intro i r k; simp [hψ])]
    split_ifs with h
    · rw [(Finsupp.degree_eq_zero_iff _).mp h]; simp
    · erw [coeff_fun]
      simp [coeff_X, apply_dite]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      split_ifs
      · exact hψ _
      · rfl
  rw [logSSharp, map_subst (hasSubst_of_constantCoeff_zero (constantCoeff_logS K m)), hS]
  simp_rw [map_logS m ψ hψ]
  exact subst_X HasSubst.X j

/-- The series `f(X) + f(Y)` has no constant term. -/
theorem constantCoeff_lawInput {R : Type*} [CommRing R] {m : ℕ}
    {f : Fin m → MvPowerSeries (Fin m) R} (hf0 : ∀ j, constantCoeff (f j) = 0) (j : Fin m) :
    constantCoeff ((f j).subst (fun k ↦ (X (0, k) : MvPowerSeries (Fin 2 × Fin m) R)) +
      (f j).subst (fun k ↦ (X (1, k) : MvPowerSeries (Fin 2 × Fin m) R))) = 0 := by
  have hX : ∀ l : Fin 2, ∀ j, constantCoeff
      ((fun k ↦ (X (l, k) : MvPowerSeries (Fin 2 × Fin m) R)) j) = 0 := fun _ _ ↦ constantCoeff_X _
  rw [map_add, constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero (hX 0)) (hX 0) (hf0 j),
    constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero (hX 1)) (hX 1) (hf0 j), add_zero]

/-- A map sending the logarithm to `X` sends its law to `X + Y`. -/
theorem map_lawOfLog_of_eq_X {R S : Type*} [CommRing R] [CommRing S] {m : ℕ} (ψ : R →+* S)
    {f : Fin m → MvPowerSeries (Fin m) R} (hf0 : ∀ j, constantCoeff (f j) = 0)
    (hX : ∀ j, map ψ (f j) = X j) (i : Fin m) :
    map ψ (lawOfLog f i) = X (0, i) + X (1, i) := by
  have hs : ∀ l : Fin 2, HasSubst (fun k ↦ (X (l, k) : MvPowerSeries (Fin 2 × Fin m) R)) :=
    fun l ↦ hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _
  have hs' : ∀ l : Fin 2, HasSubst (fun k ↦ (X (l, k) : MvPowerSeries (Fin 2 × Fin m) S)) :=
    fun l ↦ hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _
  rw [lawOfLog, map_subst (hasSubst_of_constantCoeff_zero (constantCoeff_lawInput hf0)),
    map_compInv ψ hf0]
  simp only [map_add, map_subst (hs 0), map_subst (hs 1), map_X, hX]
  rw [compInv_X, subst_X (hasSubst_of_constantCoeff_zero fun j ↦ by
    rw [subst_X (hs' 0), subst_X (hs' 1)]; simp), subst_X (hs' 0), subst_X (hs' 1)]

/-- A map sending the logarithm to `X` sends `ρ(a)` to `aX`. -/
theorem map_smulOfLog_of_eq_X {R S : Type*} [CommRing R] [CommRing S] {m : ℕ} (ψ : R →+* S)
    {f : Fin m → MvPowerSeries (Fin m) R} (hf0 : ∀ j, constantCoeff (f j) = 0)
    (hX : ∀ j, map ψ (f j) = X j) (a : R) (i : Fin m) :
    map ψ (smulOfLog f a i) = ψ a • X i := by
  rw [smulOfLog, map_subst (hasSubst_of_constantCoeff_zero fun j ↦ by simp [hf0]),
    map_compInv ψ hf0]
  simp only [smul_eq_C_mul, map_mul, map_C, hX]
  rw [compInv_X, subst_X (hasSubst_of_constantCoeff_zero fun j ↦ by simp)]

/-- For `A = K` a lift is the series itself. -/
theorem lift_eq {K ι σ : Type*} [Field K] {w u : MvPowerSeries σ (MvPolynomial ι K)}
    (h : map (MvPolynomial.map (algebraMap K K)) w = u) : w = u := by
  rw [← h]; ext; simp [coeff_map, MvPolynomial.map_id]

/-- For `A = K`, `u` pushes forward to `v` when its image is `v`. -/
theorem isPushforward_of_map_eq {K B ι σ : Type*} [Field K] [CommRing B] [Algebra K B]
    (φ : MvPolynomial ι K →ₐ[K] B) (u : MvPowerSeries σ (MvPolynomial ι K)) {v : MvPowerSeries σ B}
    (h : map (φ : MvPolynomial ι K →+* B) u = v) : IsPushforward φ u v :=
  ⟨u, by ext; simp [coeff_map, MvPolynomial.map_id], h⟩

/-- For `A = K` every series pushes forward to its image. -/
theorem isPushforward_self {K B ι σ : Type*} [Field K] [CommRing B] [Algebra K B]
    (φ : MvPolynomial ι K →ₐ[K] B) (u : MvPowerSeries σ (MvPolynomial ι K)) :
    IsPushforward φ u (map (φ : MvPolynomial ι K →+* B) u) :=
  ⟨u, by ext; simp [coeff_map, MvPolynomial.map_id], rfl⟩

/-- `f^V` has no constant term. -/
theorem constantCoeff_logV {A K : Type*} [CommRing A] [Field K] [Algebra A K] (π : A)
    {q : ℕ} (hq : 2 ≤ q) (m : ℕ) (j : Fin m) : constantCoeff (logV A K π hq m j) = 0 :=
  constantCoeff_of_truncTotal (by omega) (truncTotal_logV π hq m le_rfl j)

/-- `f^{S#}` has no constant term. -/
theorem constantCoeff_logSSharp {A K : Type*} [CommRing A] [Field K] [Algebra A K] (π : A)
    {q : ℕ} (hq : 2 ≤ q) (m : ℕ) (j : Fin m) : constantCoeff (logSSharp A K π hq m j) = 0 :=
  constantCoeff_of_truncTotal (by omega) (truncTotal_logSSharp π hq m j)

/-- A curve substituted into a series without constant term has none. -/
theorem constantCoeff_subst_curve {R : Type*} [CommRing R] {m : ℕ} {f : MvPowerSeries (Fin m) R}
    (hf0 : constantCoeff f = 0) {γ : Fin m → PowerSeries R}
    (hγ : ∀ j, PowerSeries.constantCoeff (γ j) = 0) :
    PowerSeries.constantCoeff (f.subst γ : PowerSeries R) = 0 :=
  constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hγ) hγ hf0

/-- The inner series `Σ π x_{qn} tⁿ` of `frobeniusOfLog` has no constant term. -/
theorem constantCoeff_frobeniusInput {R : Type*} [CommRing R] {m : ℕ}
    {f : Fin m → MvPowerSeries (Fin m) R} (hf0 : ∀ j, constantCoeff (f j) = 0) (π : R) (q : ℕ)
    {γ : Fin m → PowerSeries R} (hγ : ∀ j, PowerSeries.constantCoeff (γ j) = 0) (j : Fin m) :
    constantCoeff (PowerSeries.mk fun n ↦ π * PowerSeries.coeff (q * n) ((f j).subst γ) :
      PowerSeries R) = 0 := by
  change PowerSeries.constantCoeff _ = 0
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, mul_zero,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_subst_curve (hf0 j) hγ, mul_zero]

/-- The inner series `Σ x_{qⁱ} t^{qⁱ}` of `typificationOfLog` has no constant term. -/
theorem constantCoeff_typificationInput {R : Type*} [CommRing R] {m : ℕ}
    (f : Fin m → MvPowerSeries (Fin m) R) {q : ℕ} (hq : 2 ≤ q) (γ : Fin m → PowerSeries R)
    (j : Fin m) :
    constantCoeff (PowerSeries.mk fun n ↦
      if q ^ Nat.log q n = n then PowerSeries.coeff n ((f j).subst γ) else 0 :
        PowerSeries R) = 0 := by
  change PowerSeries.constantCoeff _ = 0
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
  simp

/-- Coefficientwise maps commute with `frobeniusOfLog`. -/
theorem map_frobeniusOfLog {R S : Type*} [CommRing R] [CommRing S] {m : ℕ} (ψ : R →+* S)
    {f : Fin m → MvPowerSeries (Fin m) R} (hf0 : ∀ j, constantCoeff (f j) = 0) (π : R) (q : ℕ)
    {γ : Fin m → PowerSeries R} (hγ : ∀ j, PowerSeries.constantCoeff (γ j) = 0) (i : Fin m) :
    map ψ (frobeniusOfLog f π q γ i) =
      frobeniusOfLog (fun j ↦ map ψ (f j)) (ψ π) q (fun j ↦ map ψ (γ j)) i := by
  rw [frobeniusOfLog_def, frobeniusOfLog_def]
  dsimp only
  rw [map_subst (hasSubst_of_constantCoeff_zero (constantCoeff_frobeniusInput hf0 π q hγ)),
    map_compInv ψ hf0]
  congr 1
  funext j
  ext n
  erw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  rw [map_mul, ← map_subst (hasSubst_of_constantCoeff_zero hγ)]
  rfl

/-- Coefficientwise maps commute with `typificationOfLog`. -/
theorem map_typificationOfLog {R S : Type*} [CommRing R] [CommRing S] {m : ℕ} (ψ : R →+* S)
    {f : Fin m → MvPowerSeries (Fin m) R} (hf0 : ∀ j, constantCoeff (f j) = 0) {q : ℕ}
    (hq : 2 ≤ q) {γ : Fin m → PowerSeries R} (hγ : ∀ j, PowerSeries.constantCoeff (γ j) = 0)
    (i : Fin m) :
    map ψ (typificationOfLog f q γ i) =
      typificationOfLog (fun j ↦ map ψ (f j)) q (fun j ↦ map ψ (γ j)) i := by
  rw [typificationOfLog_def, typificationOfLog_def]
  dsimp only
  rw [map_subst (hasSubst_of_constantCoeff_zero (constantCoeff_typificationInput f hq γ)),
    map_compInv ψ hf0]
  congr 1
  funext j
  ext n
  erw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  rw [← map_subst (hasSubst_of_constantCoeff_zero hγ)]
  split_ifs
  · rfl
  · exact map_zero ψ

/-- The coefficients of `g(t^k)` for `g` in one variable. -/
theorem coeff_subst_X_pow {R : Type*} [CommRing R] (g : MvPowerSeries (Fin 1) R) {k : ℕ}
    (hk : 0 < k) (n : ℕ) :
    PowerSeries.coeff n (g.subst fun _ ↦ (PowerSeries.X ^ k : PowerSeries R)) =
      if k ∣ n then coeff (Finsupp.single 0 (n / k)) g else 0 := by
  have ha : HasSubst (fun _ : Fin 1 ↦ (PowerSeries.X ^ k : PowerSeries R)) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ by
      change PowerSeries.constantCoeff _ = 0; simp [hk.ne']
  have hp : ∀ d : Fin 1 →₀ ℕ, (d.prod fun _ e ↦ (PowerSeries.X ^ k : PowerSeries R) ^ e) =
      PowerSeries.X ^ (k * d 0) := fun d ↦ by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_one, ← pow_mul]
  change coeff (Finsupp.single () n) _ = _
  rw [coeff_subst ha]
  simp_rw [hp]
  split_ifs with hd
  · rw [finsum_eq_single _ (Finsupp.single 0 (n / k))]
    · change _ • PowerSeries.coeff n _ = _
      rw [PowerSeries.coeff_X_pow, Finsupp.single_eq_same, Nat.mul_div_cancel' hd, if_pos rfl,
        smul_eq_mul, mul_one]
    · intro d hd'
      change _ • PowerSeries.coeff n _ = 0
      rw [PowerSeries.coeff_X_pow, if_neg, smul_zero]
      intro h
      apply hd'
      refine Finsupp.ext fun i ↦ ?_
      fin_cases i
      simp [h, Nat.mul_div_cancel_left _ hk]
  · refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
    change _ • PowerSeries.coeff n _ = 0
    rw [PowerSeries.coeff_X_pow, if_neg fun h ↦ hd ⟨d 0, h⟩, smul_zero]

/-- For a logarithm `g ≡ X` mod degree `2`, `f_π(t^q)` has linear coefficient `π`. -/
theorem coeff_one_frobeniusOfLog_X_pow {R : Type*} [CommRing R]
    {g : Fin 1 → MvPowerSeries (Fin 1) R} (hg0 : ∀ j, constantCoeff (g j) = 0)
    (hg : ∀ j, truncTotal 2 (g j) = truncTotal 2 (X j)) (π : R) {q : ℕ} (hq : 0 < q) :
    PowerSeries.coeff 1 (frobeniusOfLog g π q (fun _ ↦ PowerSeries.X ^ q) 0) = π := by
  have hγ : ∀ j : Fin 1,
      PowerSeries.constantCoeff ((fun _ ↦ (PowerSeries.X ^ q : PowerSeries R)) j) = 0 :=
    fun _ ↦ by simp [hq.ne']
  have hy := constantCoeff_frobeniusInput hg0 π q hγ
  have key := truncTotal_subst_congr (k := 2) (f := compInv g 0) (f' := X 0) hy hy
    (truncTotal_compInv hg0 hg 0) (fun _ ↦ rfl)
  rw [subst_X (hasSubst_of_constantCoeff_zero hy)] at key
  have h1 : (Finsupp.single () 1 : Unit →₀ ℕ).degree < 2 := by simp
  have h1' : (Finsupp.single (0 : Fin 1) 1 : Fin 1 →₀ ℕ).degree < 2 := by simp
  rw [frobeniusOfLog_def]
  change coeff (Finsupp.single () 1) ((compInv g 0).subst _) = π
  rw [← coeff_truncTotal _ h1, key, coeff_truncTotal _ h1]
  change PowerSeries.coeff 1 (PowerSeries.mk _) = π
  rw [PowerSeries.coeff_mk, mul_one, coeff_subst_X_pow _ hq, if_pos dvd_rfl, Nat.div_self hq,
    ← coeff_truncTotal _ h1', hg 0, coeff_truncTotal _ h1', coeff_X, if_pos rfl, mul_one]

/-- For `q = 2`, `e^2(t³) = 0` whatever the logarithm (no `t^{2ⁱ}` term in `g(t³)`). -/
theorem typificationOfLog_X_pow_three {R : Type*} [CommRing R]
    (g : Fin 1 → MvPowerSeries (Fin 1) R) :
    typificationOfLog g 2 (fun _ ↦ PowerSeries.X ^ 3) = 0 := by
  rw [typificationOfLog_def]
  funext i
  have hy : (fun j ↦ PowerSeries.mk fun n ↦ if 2 ^ Nat.log 2 n = n then
      PowerSeries.coeff n ((g j).subst fun _ ↦ (PowerSeries.X ^ 3 : PowerSeries R)) else 0) =
      0 := by
    funext j
    ext n
    rw [PowerSeries.coeff_mk]
    simp only [Pi.zero_apply, map_zero]
    split_ifs with h
    · rw [coeff_subst_X_pow _ (by norm_num), if_neg]
      rw [← h]
      exact fun hd ↦ absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_three hd) (by norm_num)
    · rfl
  beta_reduce
  rw [hy, subst_zero_of_constantCoeff_zero (constantCoeff_compInv g i)]
  rfl

/-- `e^q(0) = 0` for any logarithm. -/
theorem typificationOfLog_zero {R : Type*} [CommRing R] {m : ℕ}
    {g : Fin m → MvPowerSeries (Fin m) R} (hg0 : ∀ j, constantCoeff (g j) = 0) (q : ℕ) :
    typificationOfLog g q (fun _ ↦ 0) = 0 := by
  rw [typificationOfLog_def]
  funext i
  have hy : (fun j ↦ PowerSeries.mk fun n ↦ if q ^ Nat.log q n = n then
      PowerSeries.coeff n ((g j).subst fun _ ↦ (0 : PowerSeries R)) else 0) = 0 := by
    funext j
    ext n
    rw [PowerSeries.coeff_mk, show (fun _ : Fin m ↦ (0 : PowerSeries R)) = 0 from rfl,
      subst_zero_of_constantCoeff_zero (hg0 j)]
    simp
  beta_reduce
  rw [hy, subst_zero_of_constantCoeff_zero (constantCoeff_compInv g i)]
  rfl

/-- `f_π(0) = 0` for any logarithm without a constant term. -/
theorem frobeniusOfLog_zero {R : Type*} [CommRing R] {m : ℕ}
    {g : Fin m → MvPowerSeries (Fin m) R} (hg0 : ∀ j, constantCoeff (g j) = 0) (π : R) (q : ℕ) :
    frobeniusOfLog g π q (fun _ ↦ 0) = 0 := by
  rw [frobeniusOfLog_def]
  funext i
  have hy : (fun j ↦ PowerSeries.mk fun n ↦ π *
      PowerSeries.coeff (q * n) ((g j).subst fun _ ↦ (0 : PowerSeries R))) = 0 := by
    funext j
    ext n
    rw [PowerSeries.coeff_mk, show (fun _ : Fin m ↦ (0 : PowerSeries R)) = 0 from rfl,
      subst_zero_of_constantCoeff_zero (hg0 j)]
    simp
  rw [hy, subst_zero_of_constantCoeff_zero (constantCoeff_compInv g i)]
  rfl

/-- The map `S ↦ 0`, `C_n(i) ↦ γ_n(i)` on `ℚ[S; C]`. -/
def classifyingMap {m : ℕ} (γ : Fin m → PowerSeries ℚ) : MvPolynomial (SCIdx m) ℚ →ₐ[ℚ] ℚ :=
  MvPolynomial.aeval (Sum.elim (fun _ ↦ 0) fun p ↦ PowerSeries.coeff (p.1 : ℕ) (γ p.2))

/-- Pushing forward along `A[S] → A[S; C] → B` is pushing forward along the composite. -/
theorem map_map_rename {m : ℕ} {τ : Type*} (φ : MvPolynomial (SCIdx m) ℚ →ₐ[ℚ] ℚ)
    (u : MvPowerSeries τ (MvPolynomial (SIdx m) ℚ)) :
    map (φ : MvPolynomial (SCIdx m) ℚ →+* ℚ) (map (MvPolynomial.rename Sum.inl).toRingHom u) =
      map ((φ : MvPolynomial (SCIdx m) ℚ →+* ℚ).comp
        (MvPolynomial.rename Sum.inl).toRingHom) u := by
  ext; simp [coeff_map]

/-- The zero-dimensional formal `A`-module. -/
def zeroDim (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] : MvFormalAModule A B 0 where
  law := MvFormalGroup.additive B 0
  comm := ⟨funext fun i ↦ i.elim0⟩
  smul _ := fun i ↦ i.elim0
  constantCoeff_smul _ i := i.elim0
  smul_map_add _ := funext fun i ↦ i.elim0
  smul_add _ _ := funext fun i ↦ i.elim0
  smul_mul _ _ := funext fun i ↦ i.elim0
  smul_one := funext fun i ↦ i.elim0
  coeff_smul _ i := i.elim0

/-- `G_a^m(a, b) = a + b`. -/
theorem subst₂_additive {B τ : Type*} [CommRing B] {m : ℕ} (a b : Fin m → MvPowerSeries τ B) :
    MvFormalGroup.subst₂ (MvFormalGroup.additive B m).toFun a b = a + b := by
  funext i
  have e : (X (0, i) + X (1, i) : MvPowerSeries (Fin 2 × Fin m) B) =
      ((MvPolynomial.X (0, i) + MvPolynomial.X (1, i) : MvPolynomial (Fin 2 × Fin m) B) :
        MvPowerSeries (Fin 2 × Fin m) B) := by
    rw [MvPolynomial.coe_add, MvPolynomial.coe_X, MvPolynomial.coe_X]
  change (X (0, i) + X (1, i) : MvPowerSeries (Fin 2 × Fin m) B).subst _ = _
  rw [e, subst_coe]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, map_add, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.add_apply]

/-- `(r X_i)(a) = r a_i`. -/
theorem subst_smul_X {B τ : Type*} [CommRing B] {m : ℕ} (r : B) (i : Fin m)
    (a : Fin m → MvPowerSeries τ B) : (r • X i : MvPowerSeries (Fin m) B).subst a = r • a i := by
  have e : (r • X i : MvPowerSeries (Fin m) B) =
      ((MvPolynomial.C r * MvPolynomial.X i : MvPolynomial (Fin m) B) :
        MvPowerSeries (Fin m) B) := by
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_C, MvPolynomial.coe_X, smul_eq_C_mul]
  rw [e, subst_coe]
  simp [MvPolynomial.aeval_X, smul_eq_C_mul]
  rfl

/-- The additive formal `A`-module `G_a^m`, `ρ(a)(X) = aX`. -/
def additiveModule (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] (m : ℕ) :
    MvFormalAModule A B m where
  law := MvFormalGroup.additive B m
  comm := ⟨by rw [subst₂_additive]; funext i; exact add_comm _ _⟩
  smul a i := algebraMap A B a • X i
  constantCoeff_smul a i := by simp
  smul_map_add a := by
    rw [subst₂_additive]
    funext i
    simp only [subst_smul_X, Pi.add_apply]
    exact smul_add _ _ _
  smul_add a b := by
    rw [subst₂_additive]
    funext i
    simp [add_smul]
  smul_mul a b := by
    funext i
    rw [subst_smul_X, smul_smul, map_mul]
  smul_one := by funext i; simp
  coeff_smul a i j := by
    rw [MvPowerSeries.coeff_smul, coeff_X]
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg (fun h' ↦ h ((Finsupp.single_left_inj one_ne_zero).mp h').symm), if_neg h,
        mul_zero]

/-- Instance (`m ≥ 1` allowed): `G_a^m` with `ρ_F(a)(X) = aX` is an `m`-dimensional formal
`A`-module. -/
theorem exists_mvFormalAModule_additive (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    (m : ℕ) : ∃ M : MvFormalAModule A B m, M.law = MvFormalGroup.additive B m ∧
      ∀ a i, M.smul a i = algebraMap A B a • X i :=
  ⟨additiveModule A B m, rfl, fun _ _ ↦ rfl⟩

/-- Non-instance: over `ℤ × ℤ`, no formal `ℤ × ℤ`-module has `ρ(0, 1) = 0` (its linear term
must be `(0, 1) X`), though `ρ(a, b) = aX` on `𝔾_a` satisfies every other law. -/
theorem smul_ne_zero_prod (M : MvFormalAModule (ℤ × ℤ) (ℤ × ℤ) 1) : M.smul (0, 1) ≠ 0 := by
  intro h
  have := M.coeff_smul (0, 1) 0 0
  rw [h] at this
  simp at this
  exact absurd (congrArg Prod.snd this) (by norm_num)

/-- A pushforward of the zero series along `A[ι] → B` is zero when `A ⊆ K`. -/
theorem isPushforward_zero {A K B ι σ : Type*} [CommRing A] [Field K] [Algebra A K] [CommRing B]
    [Algebra A B] (hA : Function.Injective (algebraMap A K)) (φ : MvPolynomial ι A →ₐ[A] B)
    (v : MvPowerSeries σ B) (h : IsPushforward φ (0 : MvPowerSeries σ (MvPolynomial ι K)) v) :
    v = 0 := by
  obtain ⟨w, hw, rfl⟩ := h
  have hw0 : w = 0 := by
    ext n : 1
    apply MvPolynomial.map_injective _ hA
    have := congrArg (coeff n) hw
    rw [coeff_map, map_zero] at this
    simp [this]
  rw [hw0, map_zero]

variable {A : Type*} (K : Type*) [CommRing A] [Field K] [Algebra A K] (π : A) {q : ℕ}
  (hq : 2 ≤ q) {B : Type*} [CommRing B] [Algebra A B] {m : ℕ}

/-- Degenerate case: the zero-dimensional formal `A`-module is A-typical. -/
theorem zeroDim_isATypical : (zeroDim A B).IsATypical K π hq :=
  ⟨MvPolynomial.aeval fun _ ↦ 0, fun i ↦ i.elim0, fun _ i ↦ i.elim0⟩

/-- An A-typical module has its `ρ_F` pushed forward from `ρ^V` along the map classifying `F`. -/
theorem IsATypical.exists_smul {M : MvFormalAModule A B m} (h : M.IsATypical K π hq) :
    ∃ φ : MvPolynomial (VIdx m) A →ₐ[A] B,
      ∀ a i, IsPushforward φ (smulV A K π hq m a i) (M.smul a i) :=
  let ⟨φ, _, hs⟩ := h; ⟨φ, hs⟩

/-- Instance: for `A = K = ℚ`, the additive module `G_a^m`, `ρ(a)(X) = aX`, is A-typical, along
`φ : V ↦ 0`. -/
theorem additiveModule_isATypical (π : ℚ) {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    (additiveModule ℚ ℚ m).IsATypical ℚ π hq := by
  have hψ : ∀ v, ((MvPolynomial.aeval fun _ ↦ (0 : ℚ) : MvPolynomial (VIdx m) ℚ →ₐ[ℚ] ℚ) :
      MvPolynomial (VIdx m) ℚ →+* ℚ) (MvPolynomial.X v) = 0 := fun v ↦ by simp
  refine ⟨MvPolynomial.aeval fun _ ↦ 0, fun i ↦ ?_, fun a i ↦ ?_⟩
  · refine isPushforward_of_map_eq _ _ ?_
    rw [lawV, map_lawOfLog_of_eq_X _ (constantCoeff_logV π hq m) (map_logV π hq m _ hψ)]
    rfl
  · refine isPushforward_of_map_eq _ _ ?_
    rw [smulV, map_smulOfLog_of_eq_X _ (constantCoeff_logV π hq m) (map_logV π hq m _ hψ)]
    simp [additiveModule]

/-- Non-instance (dimension `1`): for `A = ℤ`, `K = ℚ`, `q = 3`, no formal `ℤ`-module with law
`X + Y + XY` is A-typical: `F^V ≡ X + Y` modulo degree `q`, so a pushforward of a lift of `F^V`
has no `XY` term. -/
theorem not_isATypical_of_law_eq {B : Type*} [CommRing B] [Nontrivial B] (π : ℤ)
    (M : MvFormalAModule ℤ B 1)
    (hM : M.law.toFun 0 = X (0, 0) + X (1, 0) + X (0, 0) * X (1, 0)) :
    ¬ M.IsATypical ℚ π (by norm_num : 2 ≤ 3) := by
  rintro ⟨φ, hlaw, -⟩
  obtain ⟨w, hw, hφ⟩ := hlaw 0
  set e : Fin 2 × Fin 1 →₀ ℕ := Finsupp.single (0, 0) 1 + Finsupp.single (1, 0) 1 with he
  have hdeg : e.degree < 3 := by simp [e]
  have h0 : e ≠ Finsupp.single (0, 0) 1 := fun h ↦ by
    have := congrArg (· (1, 0)) h
    simp [e] at this
  have h1 : e ≠ Finsupp.single (1, 0) 1 := fun h ↦ by
    have := congrArg (· (0, 0)) h
    simp [e] at this
  have hV : coeff e (lawV ℤ ℚ π (by norm_num : 2 ≤ 3) 1 0) = 0 := by
    rw [← coeff_truncTotal _ hdeg, lawV, truncTotal_lawOfLog (constantCoeff_logV π _ 1)
      (fun j ↦ truncTotal_logV π _ 1 le_rfl j) 0, coeff_truncTotal _ hdeg, map_add, coeff_X,
      coeff_X, if_neg h0, if_neg h1, add_zero]
  have hw0 : coeff e w = 0 := by
    have := congrArg (coeff e) hw
    rw [coeff_map, hV] at this
    exact MvPolynomial.map_injective _ (RingHom.injective_int (algebraMap ℤ ℚ))
      (this.trans (map_zero _).symm)
  have h3 := congrArg (coeff e) hφ
  rw [coeff_map, hw0, map_zero, hM, map_add, map_add, coeff_X, coeff_X, if_neg h0, if_neg h1,
    X_def, X_def, monomial_mul_monomial, coeff_monomial, if_pos rfl] at h3
  simp at h3

/-- The image of a lift `w` over `A[ι]` is a pushforward of `w` read over `K[ι]`. -/
theorem isPushforward_map {A K B ι σ : Type*} [CommRing A] [Field K] [Algebra A K] [CommRing B]
    [Algebra A B] (φ : MvPolynomial ι A →ₐ[A] B) (w : MvPowerSeries σ (MvPolynomial ι A)) :
    IsPushforward φ (map (MvPolynomial.map (algebraMap A K)) w)
      (map (φ : MvPolynomial ι A →+* B) w) :=
  ⟨w, rfl, rfl⟩

/-- For the additive logarithm `f = X`: `f_π(γ)(t) = Σ π γ_{qn} tⁿ`. -/
theorem frobeniusOfLog_X {R : Type*} [CommRing R] (π : R) (q : ℕ) (γ : Fin m → PowerSeries R)
    (hγ : ∀ j, PowerSeries.constantCoeff (γ j) = 0) :
    frobeniusOfLog (fun i ↦ X i) π q γ =
      fun i ↦ PowerSeries.mk fun n ↦ π * PowerSeries.coeff (q * n) (γ i) := by
  funext i
  have hy : HasSubst (fun j ↦ PowerSeries.mk fun n ↦ π * PowerSeries.coeff (q * n) (γ j)) :=
    hasSubst_of_constantCoeff_zero fun j ↦ by
      change PowerSeries.constantCoeff _ = 0
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, mul_zero,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hγ j, mul_zero]
  simp only [frobeniusOfLog_def, compInv_X, subst_X_curve γ hγ]
  exact subst_X hy i

/-- For `f = X`, `q = 2`, `π = 3` over `ℤ`: `f_π(t² + t³) = 3t`. -/
theorem frobeniusOfLog_X_example :
    frobeniusOfLog (fun i ↦ X i : Fin 1 → MvPowerSeries (Fin 1) ℤ) 3 2
      (fun _ ↦ PowerSeries.X ^ 2 + PowerSeries.X ^ 3) =
        fun _ ↦ PowerSeries.C (3 : ℤ) * PowerSeries.X := by
  rw [frobeniusOfLog_X _ _ _ fun _ ↦ by simp]
  funext i
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  by_cases h : n = 1
  · subst h; simp [PowerSeries.coeff_X_pow]
  · simp [PowerSeries.coeff_X_pow, h, show 2 * n ≠ 2 by omega, show 2 * n ≠ 3 by omega]

/-- The universal curve has constant term `0` and linear coefficient `C_1`. -/
theorem coeff_universalCurve {R : Type*} [CommRing R] (i : Fin m) :
    PowerSeries.coeff 0 (universalCurve R m i) = 0 ∧
      PowerSeries.coeff 1 (universalCurve R m i) = MvPolynomial.X (.inr (1, i)) := by
  simp only [universalCurve, PowerSeries.coeff_mk, lt_irrefl, dif_neg, not_false_eq_true,
    dif_pos Nat.one_pos, true_and]
  rfl

/-- A classifying map determines the curve it classifies. -/
theorem IsClassifying.curve_eq {M : MvFormalAModule A B m} {φ : MvPolynomial (SCIdx m) A →ₐ[A] B}
    {γ γ' : M.law.Curve} (h : M.IsClassifying K π hq φ γ) (h' : M.IsClassifying K π hq φ γ') :
    γ = γ' :=
  MvFormalGroup.Curve.ext (funext fun i ↦ (h.2.2 i).symm.trans (h'.2.2 i))

/-- The universal Frobenius `f_π(γ_C(t))` over `K[S; C]`. -/
def frobU (m : ℕ) : Fin m → PowerSeries (MvPolynomial (SCIdx m) K) :=
  frobeniusOfLog (fun j ↦ map (MvPolynomial.rename Sum.inl).toRingHom (logSSharp A K π hq m j))
    (algebraMap A _ π) q (universalCurve K m)

/-- The universal q-typification `e^q(γ_C(t))` over `K[S; C]`. -/
def typU (m : ℕ) : Fin m → PowerSeries (MvPolynomial (SCIdx m) K) :=
  typificationOfLog (fun j ↦ map (MvPolynomial.rename Sum.inl).toRingHom
    (logSSharp A K π hq m j)) q (universalCurve K m)

/-- If the pushforwards of `f_π(γ_C)` along maps classifying `(F, γ)` are all `δ`, and one
exists, then `f_π(γ) = δ`. -/
theorem frobenius_eq (M : MvFormalAModule A B m) (γ δ : M.law.Curve)
    (φ : MvPolynomial (SCIdx m) A →ₐ[A] B) (hφ : M.IsClassifying K π hq φ γ)
    (hδ : ∀ i, IsPushforward φ (frobU K π hq m i) (δ.toFun i))
    (huniq : ∀ δ' : M.law.Curve, (∃ φ', M.IsClassifying K π hq φ' γ ∧
      ∀ i, IsPushforward φ' (frobU K π hq m i) (δ'.toFun i)) → δ' = δ) :
    M.frobenius K π hq γ = δ :=
  huniq _ (Classical.epsilon_spec (p := fun δ' : M.law.Curve ↦ ∃ φ', M.IsClassifying K π hq φ' γ ∧
    ∀ i, IsPushforward φ' (frobU K π hq m i) (δ'.toFun i)) ⟨δ, φ, hφ, hδ⟩)

/-- Universality of `γ_C`: `C_n(i) ↦ γ_n(i)` (any values on `S`) sends `γ_C` to `γ`. -/
theorem map_universalCurve {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] {m : ℕ}
    (s : SIdx m → B) (γ : Fin m → PowerSeries B)
    (hγ : ∀ i, PowerSeries.constantCoeff (γ i) = 0) (i : Fin m) :
    PowerSeries.map ((MvPolynomial.aeval (Sum.elim s fun p ↦ PowerSeries.coeff (p.1 : ℕ) (γ p.2)) :
      MvPolynomial (SCIdx m) R →ₐ[R] B) : MvPolynomial (SCIdx m) R →+* B)
        (universalCurve R m i) = γ i := by
  ext n
  rw [PowerSeries.coeff_map, universalCurve, PowerSeries.coeff_mk]
  split_ifs with h
  · simp
  · rw [map_zero, Nat.eq_zero_of_not_pos h, PowerSeries.coeff_zero_eq_constantCoeff_apply, hγ]

/-- Instance: for `A = K = B = ℚ`, `S ↦ 0`, `C_n(i) ↦ γ_n(i)` classifies `(G_a^m, ρ, γ)`. -/
theorem additiveModule_isClassifying (π : ℚ) {q : ℕ} (hq : 2 ≤ q) {m : ℕ}
    (γ : (additiveModule ℚ ℚ m).law.Curve) :
    (additiveModule ℚ ℚ m).IsClassifying ℚ π hq (classifyingMap γ.toFun) γ := by
  have hψ : ∀ v, ((classifyingMap γ.toFun : MvPolynomial (SCIdx m) ℚ →+* ℚ).comp
      (MvPolynomial.rename Sum.inl).toRingHom) (MvPolynomial.X v) = 0 := fun v ↦ by
    simp [classifyingMap]
  refine ⟨fun i ↦ ?_, fun a i ↦ ?_, fun i ↦ map_universalCurve _ _ γ.constantCoeff_eq_zero i⟩
  · refine isPushforward_of_map_eq _ _ ?_
    rw [map_map_rename, lawS,
      map_lawOfLog_of_eq_X _ (constantCoeff_logSSharp π hq m) (map_logSSharp π hq m _ hψ)]
    rfl
  · refine isPushforward_of_map_eq _ _ ?_
    rw [map_map_rename, smulS,
      map_smulOfLog_of_eq_X _ (constantCoeff_logSSharp π hq m) (map_logSSharp π hq m _ hψ)]
    simp [additiveModule]

/-- (25.5.14) at `t¹`, additive module over `A = K = B = ℚ`: whichever map classifies
`(G_a, ρ, t^q)`, `f_π(t^q)` has linear coefficient `π · [t^q](t^q) = π` (`e^q(t^q)` has `0`). -/
theorem coeff_one_frobenius_additive (π : ℚ) {q : ℕ} (hq : 2 ≤ q)
    (γ : (additiveModule ℚ ℚ 1).law.Curve) (hγ : γ.toFun = fun _ ↦ PowerSeries.X ^ q) :
    PowerSeries.coeff 1 (((additiveModule ℚ ℚ 1).frobenius ℚ π hq γ).toFun 0) = π := by
  set L : Fin 1 → MvPowerSeries (Fin 1) (MvPolynomial (SCIdx 1) ℚ) :=
    fun j ↦ map (MvPolynomial.rename Sum.inl).toRingHom (logSSharp ℚ ℚ π hq 1 j) with hL
  have hL0 : ∀ j, constantCoeff (L j) = 0 := fun j ↦ by simp [L, constantCoeff_logSSharp]
  have hU : ∀ j, PowerSeries.constantCoeff (universalCurve ℚ 1 j) = 0 := fun j ↦ by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact (coeff_universalCurve j).1
  have key : ∀ δ : (additiveModule ℚ ℚ 1).law.Curve, (∃ φ,
      (additiveModule ℚ ℚ 1).IsClassifying ℚ π hq φ γ ∧ ∀ i, IsPushforward φ
        (frobeniusOfLog L (algebraMap ℚ _ π) q (universalCurve ℚ 1) i) (δ.toFun i)) →
      PowerSeries.coeff 1 (δ.toFun 0) = π := by
    rintro δ ⟨φ, hφ, hδ⟩
    obtain ⟨w, hw, hwφ⟩ := hδ 0
    have hc : (fun j ↦ map (φ : MvPolynomial (SCIdx 1) ℚ →+* ℚ) (universalCurve ℚ 1 j)) =
        fun _ ↦ PowerSeries.X ^ q := by
      funext j; rw [← congrFun hγ j]; exact hφ.2.2 j
    rw [← hwφ, lift_eq hw, map_frobeniusOfLog _ hL0 _ _ hU, hc,
      show (φ : MvPolynomial (SCIdx 1) ℚ →+* ℚ) (algebraMap ℚ _ π) = π from φ.commutes π]
    exact coeff_one_frobeniusOfLog_X_pow (fun j ↦ by rw [constantCoeff_map, hL0, map_zero]) (fun j ↦
      truncTotal_map_of_eq_X _ (truncTotal_map_of_eq_X _ (truncTotal_logSSharp π hq 1 j))) π
      (by omega)
  have hne : ∃ δ : (additiveModule ℚ ℚ 1).law.Curve, ∃ φ,
      (additiveModule ℚ ℚ 1).IsClassifying ℚ π hq φ γ ∧ ∀ i, IsPushforward φ
        (frobeniusOfLog L (algebraMap ℚ _ π) q (universalCurve ℚ 1) i) (δ.toFun i) :=
    ⟨⟨fun i ↦ map (classifyingMap γ.toFun : MvPolynomial (SCIdx 1) ℚ →+* ℚ)
      (frobeniusOfLog L (algebraMap ℚ _ π) q (universalCurve ℚ 1) i), fun i ↦ by
        rw [map_frobeniusOfLog _ hL0 _ _ hU, frobeniusOfLog_def]
        have hf : ∀ j, constantCoeff
            (map (classifyingMap γ.toFun : MvPolynomial (SCIdx 1) ℚ →+* ℚ) (L j)) = 0 :=
          fun j ↦ by rw [constantCoeff_map, hL0, map_zero]
        have hc : ∀ j, PowerSeries.constantCoeff (map (classifyingMap γ.toFun :
            MvPolynomial (SCIdx 1) ℚ →+* ℚ) (universalCurve ℚ 1 j)) = 0 :=
          fun j ↦ by erw [constantCoeff_map, hU, map_zero]
        have hy := constantCoeff_frobeniusInput hf
          ((classifyingMap γ.toFun : MvPolynomial (SCIdx 1) ℚ →+* ℚ) (algebraMap ℚ _ π)) q hc
        exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hy) hy
          (constantCoeff_compInv _ i)⟩,
      classifyingMap γ.toFun, additiveModule_isClassifying π hq γ, fun i ↦ isPushforward_self _ _⟩
  unfold MvFormalAModule.frobenius
  exact key _ (Classical.epsilon_spec hne)

/-- Degenerate case, additive module `G_a^m` over `A = K = B = ℚ`: `f_π(0) = 0`, for every map
classifying `(G_a^m, ρ, 0)`. -/
theorem frobenius_additive_zero (π : ℚ) {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    (additiveModule ℚ ℚ m).frobenius ℚ π hq 0 = 0 := by
  set L : Fin m → MvPowerSeries (Fin m) (MvPolynomial (SCIdx m) ℚ) :=
    fun j ↦ map (MvPolynomial.rename Sum.inl).toRingHom (logSSharp ℚ ℚ π hq m j) with hL
  have hL0 : ∀ j, constantCoeff (L j) = 0 := fun j ↦ by simp [L, constantCoeff_logSSharp]
  have hU : ∀ j, PowerSeries.constantCoeff (universalCurve ℚ m j) = 0 := fun j ↦ by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact (coeff_universalCurve j).1
  have hmap : ∀ φ : MvPolynomial (SCIdx m) ℚ →ₐ[ℚ] ℚ,
      (additiveModule ℚ ℚ m).IsClassifying ℚ π hq φ 0 → ∀ i,
        map (φ : MvPolynomial (SCIdx m) ℚ →+* ℚ)
          (frobeniusOfLog L (algebraMap ℚ _ π) q (universalCurve ℚ m) i) = 0 := by
    intro φ hφ i
    rw [map_frobeniusOfLog _ hL0 _ _ hU,
      show (fun j ↦ map (φ : MvPolynomial (SCIdx m) ℚ →+* ℚ) (universalCurve ℚ m j)) =
        fun _ ↦ 0 from funext hφ.2.2, frobeniusOfLog_zero fun j ↦ by
          rw [constantCoeff_map, hL0, map_zero]]
    rfl
  have key : ∀ δ : (additiveModule ℚ ℚ m).law.Curve, (∃ φ,
      (additiveModule ℚ ℚ m).IsClassifying ℚ π hq φ 0 ∧ ∀ i, IsPushforward φ
        (frobeniusOfLog L (algebraMap ℚ _ π) q (universalCurve ℚ m) i) (δ.toFun i)) →
        δ = 0 := by
    rintro δ ⟨φ, hφ, hδ⟩
    apply MvFormalGroup.Curve.ext
    funext i
    obtain ⟨w, hw, hwφ⟩ := hδ i
    rw [← hwφ, lift_eq hw, hmap φ hφ i]
    rfl
  have hne : ∃ δ : (additiveModule ℚ ℚ m).law.Curve, ∃ φ,
      (additiveModule ℚ ℚ m).IsClassifying ℚ π hq φ 0 ∧ ∀ i, IsPushforward φ
        (frobeniusOfLog L (algebraMap ℚ _ π) q (universalCurve ℚ m) i) (δ.toFun i) :=
    ⟨0, classifyingMap (0 : (additiveModule ℚ ℚ m).law.Curve).toFun,
      additiveModule_isClassifying π hq 0, fun i ↦ by
        have := isPushforward_self (classifyingMap (0 : (additiveModule ℚ ℚ m).law.Curve).toFun)
          (frobeniusOfLog L (algebraMap ℚ _ π) q (universalCurve ℚ m) i)
        rwa [hmap _ (additiveModule_isClassifying π hq 0) i] at this⟩
  unfold MvFormalAModule.frobenius
  exact key _ (Classical.epsilon_spec hne)

/-- For the additive logarithm `f = X`: `e^q(γ)` keeps exactly the `t^{qⁱ}` terms of `γ`. -/
theorem typificationOfLog_X {R : Type*} [CommRing R] (q : ℕ) (γ : Fin m → PowerSeries R)
    (hγ : ∀ j, PowerSeries.constantCoeff (γ j) = 0) :
    typificationOfLog (fun i ↦ X i) q γ = fun i ↦ PowerSeries.mk fun n ↦
      if q ^ Nat.log q n = n then PowerSeries.coeff n (γ i) else 0 := by
  funext i
  have hy : HasSubst (fun j ↦ PowerSeries.mk fun n ↦
      if q ^ Nat.log q n = n then PowerSeries.coeff n (γ j) else 0) :=
    hasSubst_of_constantCoeff_zero fun j ↦ by
      change PowerSeries.constantCoeff _ = 0
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
      simp
  simp only [typificationOfLog_def, compInv_X, subst_X_curve γ hγ]
  exact subst_X hy i

/-- Test (additive case): a curve supported in degrees `qⁱ` is fixed by `e^q`. -/
theorem typificationOfLog_X_eq_self {R : Type*} [CommRing R] (q : ℕ) (γ : Fin m → PowerSeries R)
    (hγ : ∀ j, PowerSeries.constantCoeff (γ j) = 0)
    (h : ∀ i n, q ^ Nat.log q n ≠ n → PowerSeries.coeff n (γ i) = 0) :
    typificationOfLog (fun i ↦ X i) q γ = γ := by
  rw [typificationOfLog_X q γ hγ]
  funext i
  ext n
  rw [PowerSeries.coeff_mk]
  split_ifs with hn
  · rfl
  · exact (h i n hn).symm

/-- No power of `2` is `3`. -/
theorem two_pow_ne_three (k : ℕ) : 2 ^ k ≠ 3 := by
  intro h
  rcases k with _ | k
  · norm_num at h
  · rw [pow_succ] at h; omega

/-- For `f = X`, `q = 2` over `ℤ`: `e^2(t + t³) = t` (`t¹ = t^{2⁰}` kept, `t³` removed). -/
theorem typificationOfLog_X_example :
    typificationOfLog (fun i ↦ X i : Fin 1 → MvPowerSeries (Fin 1) ℤ) 2
      (fun _ ↦ PowerSeries.X + PowerSeries.X ^ 3) = fun _ ↦ PowerSeries.X := by
  rw [typificationOfLog_X _ _ fun _ ↦ by simp]
  funext i
  ext n
  rw [PowerSeries.coeff_mk]
  by_cases h1 : n = 1
  · subst h1; simp [PowerSeries.coeff_X_pow]
  by_cases h3 : n = 3
  · subst h3; simp [two_pow_ne_three, PowerSeries.coeff_X]
  · split_ifs <;> simp [PowerSeries.coeff_X, PowerSeries.coeff_X_pow, h1, h3]

/-- If the pushforwards of `e^q(γ_C)` along maps classifying `(F, γ)` are all `δ`, and one
exists, then `e^q_F(γ) = δ`. -/
theorem qTypification_eq (M : MvFormalAModule A B m) (γ δ : M.law.Curve)
    (φ : MvPolynomial (SCIdx m) A →ₐ[A] B) (hφ : M.IsClassifying K π hq φ γ)
    (hδ : ∀ i, IsPushforward φ (typU K π hq m i) (δ.toFun i))
    (huniq : ∀ δ' : M.law.Curve, (∃ φ', M.IsClassifying K π hq φ' γ ∧
      ∀ i, IsPushforward φ' (typU K π hq m i) (δ'.toFun i)) → δ' = δ) :
    M.qTypification K π hq γ = δ :=
  huniq _ (Classical.epsilon_spec (p := fun δ' : M.law.Curve ↦ ∃ φ', M.IsClassifying K π hq φ' γ ∧
    ∀ i, IsPushforward φ' (typU K π hq m i) (δ'.toFun i)) ⟨δ, φ, hφ, hδ⟩)

/-- If `e^q_F` is idempotent at `γ`, then `e^q_F(γ)` is q-typical. -/
theorem qTypification_mem (M : MvFormalAModule A B m) (γ : M.law.Curve)
    (h : M.qTypification K π hq (M.qTypification K π hq γ) = M.qTypification K π hq γ) :
    M.qTypification K π hq γ ∈ M.qTypicalCurves K π hq :=
  h

/-- For the additive module over `ℚ`, `e^q_F(γ) = 0` whenever `e^q(γ) = 0` for every
logarithm without constant term. -/
theorem qTypification_additive_eq_zero (π : ℚ) {q : ℕ} (hq : 2 ≤ q) {m : ℕ}
    (γ : (additiveModule ℚ ℚ m).law.Curve)
    (h : ∀ g : Fin m → MvPowerSeries (Fin m) ℚ, (∀ j, constantCoeff (g j) = 0) →
      typificationOfLog g q γ.toFun = 0) :
    (additiveModule ℚ ℚ m).qTypification ℚ π hq γ = 0 := by
  set L : Fin m → MvPowerSeries (Fin m) (MvPolynomial (SCIdx m) ℚ) :=
    fun j ↦ map (MvPolynomial.rename Sum.inl).toRingHom (logSSharp ℚ ℚ π hq m j) with hL
  have hL0 : ∀ j, constantCoeff (L j) = 0 := fun j ↦ by simp [L, constantCoeff_logSSharp]
  have hU : ∀ j, PowerSeries.constantCoeff (universalCurve ℚ m j) = 0 := fun j ↦ by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact (coeff_universalCurve j).1
  have hmap : ∀ φ : MvPolynomial (SCIdx m) ℚ →ₐ[ℚ] ℚ,
      (additiveModule ℚ ℚ m).IsClassifying ℚ π hq φ γ → ∀ i,
        map (φ : MvPolynomial (SCIdx m) ℚ →+* ℚ) (typificationOfLog L q (universalCurve ℚ m) i)
          = 0 := by
    intro φ hφ i
    rw [map_typificationOfLog _ hL0 hq hU,
      show (fun j ↦ map (φ : MvPolynomial (SCIdx m) ℚ →+* ℚ) (universalCurve ℚ m j)) = γ.toFun
        from funext hφ.2.2, h _ fun j ↦ by rw [constantCoeff_map, hL0, map_zero]]
    rfl
  have key : ∀ δ : (additiveModule ℚ ℚ m).law.Curve, (∃ φ,
      (additiveModule ℚ ℚ m).IsClassifying ℚ π hq φ γ ∧ ∀ i, IsPushforward φ
        (typificationOfLog L q (universalCurve ℚ m) i) (δ.toFun i)) → δ = 0 := by
    rintro δ ⟨φ, hφ, hδ⟩
    apply MvFormalGroup.Curve.ext
    funext i
    obtain ⟨w, hw, hwφ⟩ := hδ i
    rw [← hwφ, lift_eq hw, hmap φ hφ i]
    rfl
  have hne : ∃ δ : (additiveModule ℚ ℚ m).law.Curve, ∃ φ,
      (additiveModule ℚ ℚ m).IsClassifying ℚ π hq φ γ ∧ ∀ i, IsPushforward φ
        (typificationOfLog L q (universalCurve ℚ m) i) (δ.toFun i) := ⟨0, classifyingMap γ.toFun,
    additiveModule_isClassifying π hq γ, fun i ↦ by
      have := isPushforward_self (classifyingMap γ.toFun)
        (typificationOfLog L q (universalCurve ℚ m) i)
      rwa [hmap _ (additiveModule_isClassifying π hq γ) i] at this⟩
  unfold MvFormalAModule.qTypification
  exact key _ (Classical.epsilon_spec hne)

/-- Non-member: for `q = 2`, `t³` is not 2-typical in `G_a` over `ℚ`, since
`f(t³) = t³` has no `t^{2ⁱ}` term: `e^2(t³) = 0`. -/
theorem not_mem_qTypicalCurves_X_pow_three (π : ℚ) (γ : (additiveModule ℚ ℚ 1).law.Curve)
    (hγ : γ.toFun = fun _ ↦ PowerSeries.X ^ 3) :
    γ ∉ (additiveModule ℚ ℚ 1).qTypicalCurves ℚ π (le_refl 2) := by
  intro hmem
  have h0 : (additiveModule ℚ ℚ 1).qTypification ℚ π (le_refl 2) γ = 0 :=
    qTypification_additive_eq_zero π _ γ fun g _ ↦ by rw [hγ]; exact typificationOfLog_X_pow_three g
  have hmem' : (additiveModule ℚ ℚ 1).qTypification ℚ π (le_refl 2) γ = γ := hmem
  have h3 := congrArg (fun δ : (additiveModule ℚ ℚ 1).law.Curve ↦ PowerSeries.coeff 3 (δ.toFun 0))
    (hmem'.symm.trans h0)
  change PowerSeries.coeff 3 (γ.toFun 0) = PowerSeries.coeff 3 0 at h3
  rw [hγ, PowerSeries.coeff_X_pow, if_pos rfl, map_zero] at h3
  exact one_ne_zero h3

/-- Member: the zero curve is q-typical in `G_a^m` over `ℚ`. -/
theorem zero_mem_qTypicalCurves (π : ℚ) {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    (0 : (additiveModule ℚ ℚ m).law.Curve) ∈ (additiveModule ℚ ℚ m).qTypicalCurves ℚ π hq :=
  qTypification_additive_eq_zero π hq 0 fun g hg ↦ typificationOfLog_zero hg q

/-- In the additive law the finite `F`-sums are ordinary sums. -/
theorem go_additive (b : ℕ → B) (k : ℕ) :
    (MvFormalGroup.wittToCurve.go (MvFormalGroup.additive B 1) hq b k).toFun 0 =
      ∑ i ∈ Finset.range (k + 1), PowerSeries.C (b i) * PowerSeries.X ^ q ^ i := by
  induction k with
  | zero => simp [MvFormalGroup.wittToCurve.go]
  | succ k ih =>
    simp only [MvFormalGroup.wittToCurve.go, additive_add_toFun, Pi.add_apply, ih,
      Finset.sum_range_succ _ (k + 1)]

/-- In the additive law, the coefficient of `t^{qʲ}` in `ε(b₀, b₁, …)` is `b_j`. -/
theorem coeff_wittToCurve_additive (b : ℕ → B) (j : ℕ) :
    PowerSeries.coeff (q ^ j) (((MvFormalGroup.additive B 1).wittToCurve hq b).toFun 0) =
      b j := by
  simp only [MvFormalGroup.wittToCurve, PowerSeries.coeff_mk, go_additive, map_sum,
    PowerSeries.coeff_C_mul_X_pow]
  have hj : j < q ^ j + 1 := Nat.lt_succ_of_lt (Nat.lt_pow_self (by omega))
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [if_neg]
    intro h
    exact hij (Nat.pow_right_injective hq h).symm
  · intro h
    exact absurd (Finset.mem_range.2 hj) h

/-- `V_q` on coordinates agrees with Mathlib's `WittVector.verschiebungFun`. -/
theorem wittVerschiebung_eq (p : ℕ) (b : ℕ → B) :
    wittVerschiebung b = (WittVector.verschiebungFun (WittVector.mk p b)).coeff := by
  funext n
  rw [WittVector.verschiebungFun_coeff, WittVector.coeff_mk]
  rfl

/-- For the additive law, `[tⁿ] ε(b) = Σ_{i ≤ n, qⁱ = n} b_i`. -/
theorem coeff_wittToCurve_additive_eq (b : ℕ → B) (n : ℕ) :
    PowerSeries.coeff n (((MvFormalGroup.additive B 1).wittToCurve hq b).toFun 0) =
      ∑ i ∈ Finset.range (n + 1), if n = q ^ i then b i else 0 := by
  simp only [MvFormalGroup.wittToCurve, PowerSeries.coeff_mk, go_additive, map_sum,
    PowerSeries.coeff_C_mul_X_pow]

/-- `ε(V_q b)(t) = ε(b)(t^q)` for the additive law: `[t^{qk}] ε(V_q b) = [t^k] ε(b)`, and the
other coefficients of `ε(V_q b)` vanish. -/
theorem wittToCurve_wittVerschiebung_additive (b : ℕ → B) :
    (∀ k, PowerSeries.coeff (q * k)
        (((MvFormalGroup.additive B 1).wittToCurve hq (wittVerschiebung b)).toFun 0) =
      PowerSeries.coeff k (((MvFormalGroup.additive B 1).wittToCurve hq b).toFun 0)) ∧
    ∀ n, ¬ q ∣ n → PowerSeries.coeff n
      (((MvFormalGroup.additive B 1).wittToCurve hq (wittVerschiebung b)).toFun 0) = 0 := by
  have hq1 : 1 < q := hq
  refine ⟨fun k ↦ ?_, fun n hn ↦ ?_⟩
  · rw [coeff_wittToCurve_additive_eq, coeff_wittToCurve_additive_eq, Finset.sum_range_succ']
    have e : ∀ i, (q * k = q ^ (i + 1)) ↔ k = q ^ i := fun i ↦ by
      rw [pow_succ', Nat.mul_left_cancel_iff (by omega)]
    simp only [wittVerschiebung, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, if_true,
      ite_self, add_zero, e]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [(pow_pos (by omega : 0 < q) _).ne]
    · have hle : k + 1 ≤ q * k := by nlinarith
      exact (Finset.sum_subset (Finset.range_mono hle) fun i _ hi ↦ if_neg fun h ↦
        hi (Finset.mem_range.mpr (by rw [h]; exact Nat.lt_succ_of_lt (Nat.lt_pow_self hq1)))).symm
  · rw [coeff_wittToCurve_additive_eq]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs with h
    · rcases i with _ | i
      · simp [wittVerschiebung]
      · exact absurd (h ▸ dvd_pow_self q (Nat.succ_ne_zero i)) hn
    · rfl

/-- The additive formal `A`-module over `K` has the logarithm `X`. -/
theorem isLogarithm_additiveModule {A K : Type*} [CommRing A] [CommRing K] [Algebra A K] :
    (additiveModule A K 1).toInfiniteDimFormalAModule.IsLogarithm (L := K) X := by
  have h0 (k : Fin 2) : HasSubst fun j : Fin 1 ↦ (X (k, j) : MvPowerSeries (Fin 2 × Fin 1) K) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _
  refine ⟨hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _, fun _ _ _ ↦ rfl, fun i ↦ ?_,
    fun a i ↦ ?_⟩
  · rw [subst_X (h0 0), subst_X (h0 1), subst_X (hasSubst_of_constantCoeff_zero fun _ ↦ ?_)]
    · exact (map_add _ _ _).trans (by rw [map_X, map_X])
    · exact (congrArg constantCoeff ((map_add _ _ _).trans (by rw [map_X, map_X]))).trans (by simp)
  · rw [subst_X (hasSubst_of_constantCoeff_zero fun _ ↦ ?_)]
    · refine MvPowerSeries.ext fun n ↦ ?_
      rw [coeff_map]
      rfl
    · rw [constantCoeff_map]
      exact (congrArg _ ((additiveModule A K 1).constantCoeff_smul a _)).trans (map_zero _)

/-- The value of the logarithm `X` on a curve. -/
theorem subst_X_map {K : Type*} [CommRing K] {y : Fin 1 → PowerSeries K}
    (hy : ∀ i, PowerSeries.constantCoeff (y i) = 0) (i : Fin 1) :
    (X i : MvPowerSeries (Fin 1) K).subst (fun j ↦ PowerSeries.map (algebraMap K K) (y j)) = y i :=
  (subst_X (hasSubst_of_constantCoeff_zero fun j ↦ (constantCoeff_map _ _).trans (hy j)) i).trans
    (PowerSeries.ext fun _ ↦ PowerSeries.coeff_map _ _ _)

section WittFrobenius

open IsLocalRing ComplementaryLemmas.FunctionalEquation

variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Finite (ResidueField A)] {K : Type*} [Field K] [Algebra A K] [FaithfulSMul A K] {π : A} {q : ℕ}

/-- The `q`-typification of a curve in the additive law over `K` keeps the terms in `t^{qⁱ}`. -/
theorem coeff_qTypification_additive (hπ : Irreducible π) (hcard : Nat.card (ResidueField A) = q)
    (hq : 2 ≤ q) (γ : (additiveModule A K 1).law.Curve) (n : ℕ) :
    PowerSeries.coeff n (((additiveModule A K 1).qTypification K π hq γ).toFun 0) =
      if q ^ Nat.log q n = n then PowerSeries.coeff n (γ.toFun 0) else 0 := by
  have h := toFun_qTypification (K := K) (M := additiveModule A K 1) (γ := γ) hπ hcard hq
    (B := K) (L := K) Function.injective_id isLogarithm_additiveModule (AlgHom.id A K)
    (fun _ ↦ MvPowerSeries.ext fun _ ↦ coeff_map _ _ _)
    (fun _ _ ↦ MvPowerSeries.ext fun _ ↦ coeff_map _ _ _) (γ' := γ.toFun)
    (δ' := fun i ↦ PowerSeries.mk fun n ↦
      if q ^ Nat.log q n = n then PowerSeries.coeff n (γ.toFun i) else 0)
    γ.constantCoeff_eq_zero (fun _ ↦ PowerSeries.ext fun _ ↦ PowerSeries.coeff_map _ _ _)
    (fun i ↦ by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]; simp)
    (fun i ↦ by
      rw [subst_X_map γ.constantCoeff_eq_zero, subst_X_map fun i ↦ by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]; simp]
      refine PowerSeries.ext fun n ↦ ?_
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      split_ifs <;> simp) 0
  rw [h, PowerSeries.coeff_map, PowerSeries.coeff_mk]
  rfl

/-- In the additive law over `K` the operator `f_π` carries `Σ x_n tⁿ` to `Σ π x_{qn} tⁿ`. -/
theorem coeff_frobenius_additive (hπ : Irreducible π) (hcard : Nat.card (ResidueField A) = q)
    (hq : 2 ≤ q) (γ : (additiveModule A K 1).law.Curve) (n : ℕ) :
    PowerSeries.coeff n (((additiveModule A K 1).frobenius K π hq γ).toFun 0) =
      algebraMap A K π * PowerSeries.coeff (q * n) (γ.toFun 0) := by
  have h0 (i : Fin 1) : PowerSeries.constantCoeff (PowerSeries.mk fun n ↦
      algebraMap A K π * PowerSeries.coeff (q * n) (γ.toFun i)) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, mul_zero,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, γ.constantCoeff_eq_zero, mul_zero]
  have h := toFun_frobenius (K := K) (M := additiveModule A K 1) (γ := γ) hπ hcard hq
    (B := K) (L := K) Function.injective_id isLogarithm_additiveModule (AlgHom.id A K)
    (fun _ ↦ MvPowerSeries.ext fun _ ↦ coeff_map _ _ _)
    (fun _ _ ↦ MvPowerSeries.ext fun _ ↦ coeff_map _ _ _) (γ' := γ.toFun)
    γ.constantCoeff_eq_zero (fun _ ↦ PowerSeries.ext fun _ ↦ PowerSeries.coeff_map _ _ _) h0
    (fun i ↦ by rw [subst_X_map γ.constantCoeff_eq_zero, subst_X_map h0]) 0
  rw [h, PowerSeries.coeff_map, PowerSeries.coeff_mk]
  rfl

/-- In the additive law over `K`, `f_π(b₀, b₁, b₂, …) = (π b₁, π b₂, π b₃, …)`. -/
theorem wittFrobenius_additive (hπ : Irreducible π) (hcard : Nat.card (ResidueField A) = q)
    (hq : 2 ≤ q) (b : ℕ → K) : (additiveModule A K 1).wittFrobenius K π hq b =
      fun i ↦ algebraMap A K π * b (i + 1) := by
  have hT (c : ℕ → K) (n : ℕ) : PowerSeries.coeff n (((additiveModule A K 1).qTypification K π hq
      ((additiveModule A K 1).law.wittToCurve hq c)).toFun 0) =
        if q ^ Nat.log q n = n then c (Nat.log q n) else 0 := by
    rw [coeff_qTypification_additive hπ hcard]
    split_ifs with h
    · conv_lhs => rw [← h]
      exact coeff_wittToCurve_additive hq c _
    · rfl
  have hF (c : ℕ → K) (n : ℕ) : PowerSeries.coeff n (((additiveModule A K 1).frobenius K π hq
      ((additiveModule A K 1).qTypification K π hq
        ((additiveModule A K 1).law.wittToCurve hq c))).toFun 0) =
        if q ^ Nat.log q n = n then algebraMap A K π * c (Nat.log q n + 1) else 0 := by
    rw [coeff_frobenius_additive hπ hcard, hT]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [mul_comm q n, Nat.log_mul_base (by omega) hn.ne', pow_succ]
      simp only [Nat.mul_left_inj (by omega : q ≠ 0), mul_ite, mul_zero]
  have h := Classical.epsilon_spec (p := fun b' ↦ (additiveModule A K 1).qTypification K π hq
      ((additiveModule A K 1).law.wittToCurve hq b') = (additiveModule A K 1).frobenius K π hq
        ((additiveModule A K 1).qTypification K π hq
          ((additiveModule A K 1).law.wittToCurve hq b)))
    ⟨fun i ↦ algebraMap A K π * b (i + 1), MvFormalGroup.Curve.ext (funext fun i ↦ by
      rw [Subsingleton.elim i 0]
      exact PowerSeries.ext fun n ↦ (hT _ n).trans (hF b n).symm)⟩
  funext j
  have hj := congrArg (fun γ : (additiveModule A K 1).law.Curve ↦
    PowerSeries.coeff (q ^ j) (γ.toFun 0)) h
  rw [hT, hF, Nat.log_pow (by omega), if_pos rfl, if_pos rfl] at hj
  exact hj

end WittFrobenius

end FormalAModule.FrobeniusSanity
