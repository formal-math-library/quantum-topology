import Canon.RingTheory.FormalGroup.FormalAModule.Curves
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.WittPolynomial

noncomputable section

open MvPowerSeries

namespace FormalAModule.CurvesSanity.Helpers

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

end FormalAModule.CurvesSanity.Helpers

namespace FormalAModule.CurvesSanity

open FormalAModule MvFormalAModule FormalAModule.CurvesSanity.Helpers

/-- In the additive law the finite `F`-sums of `E_F` are ordinary sums. -/
theorem wittCurve_go_additive {B : Type*} [CommRing B] (b : ℕ+ → B) (k : ℕ) :
    (MvFormalGroup.wittCurve.go (MvFormalGroup.additive B 1) b k).toFun 0 =
      ∑ n ∈ Finset.range k, PowerSeries.C (b n.succPNat) * PowerSeries.X ^ (n + 1) := by
  induction k with
  | zero => rw [Finset.sum_range_zero]; rfl
  | succ k ih =>
    simp only [MvFormalGroup.wittCurve.go, additive_add_toFun, Pi.add_apply, ih,
      Finset.sum_range_succ _ k]

/-- Agreement: for `F = G_a`, `E_F(b) = Σ b_n tⁿ`, i.e. `[t^{n+1}] E_F(b) = b_{n+1}`. -/
theorem coeff_wittCurve_additive {B : Type*} [CommRing B] (b : ℕ+ → B) (n : ℕ) :
    PowerSeries.coeff (n + 1) (((MvFormalGroup.additive B 1).wittCurve b).toFun 0) =
      b n.succPNat := by
  simp only [MvFormalGroup.wittCurve, PowerSeries.coeff_mk, wittCurve_go_additive, map_sum,
    PowerSeries.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single n]
  · simp
  · intro i _ hin
    rw [if_neg]
    omega
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_self n)) h

/-- The Witt vector `b` with `b₃ = 1` and all other `b_n = 0`. -/
def b3 : ℕ+ → ℚ := fun n ↦ if (n : ℕ) = 3 then 1 else 0

/-- `E_{G_a}(b) = t³` for `b = b3`. -/
theorem wittCurve_b3 :
    ((MvFormalGroup.additive ℚ 1).wittCurve b3).toFun = fun _ ↦ PowerSeries.X ^ 3 := by
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  ext n
  rcases n with _ | n
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply (((MvFormalGroup.additive ℚ 1).wittCurve
      b3).toFun 0), MvFormalGroup.Curve.constantCoeff_eq_zero, PowerSeries.coeff_X_pow]
    simp
  · rw [coeff_wittCurve_additive, PowerSeries.coeff_X_pow]
    simp [b3]

/-- Non-member: `b = (0, 0, 1, 0, …)` (`E_F(b) = t³`) is not in `W^2_{G_a,∞}(ℚ)`. -/
theorem b3_not_mem_qTypicalWittVectors (π : ℚ) :
    b3 ∉ (additiveModule ℚ ℚ 1).qTypicalWittVectors ℚ π (le_refl 2) :=
  not_mem_qTypicalCurves_X_pow_three π _ wittCurve_b3

/-- `E_{G_a}(0) = 0`. -/
theorem wittCurve_additive_zero {B : Type*} [CommRing B] :
    (MvFormalGroup.additive B 1).wittCurve (0 : ℕ+ → B) = 0 := by
  apply MvFormalGroup.Curve.ext
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  ext n
  rcases n with _ | n
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply (((MvFormalGroup.additive B 1).wittCurve
      0).toFun 0), MvFormalGroup.Curve.constantCoeff_eq_zero]
    exact (map_zero _).symm
  · rw [coeff_wittCurve_additive]
    exact (map_zero _).symm

/-- Member: the zero Witt vector lies in `W^q_{G_a,∞}(ℚ)`. -/
theorem zero_mem_qTypicalWittVectors (π : ℚ) {q : ℕ} (hq : 2 ≤ q) :
    (0 : ℕ+ → ℚ) ∈ (additiveModule ℚ ℚ 1).qTypicalWittVectors ℚ π hq := by
  show (MvFormalGroup.additive ℚ 1).wittCurve 0 ∈ (additiveModule ℚ ℚ 1).qTypicalCurves ℚ π hq
  rw [wittCurve_additive_zero]
  exact zero_mem_qTypicalCurves π hq 1

/-- `E_{G_a}` is injective. -/
theorem wittCurve_injective_additive {B : Type*} [CommRing B] {d e : ℕ+ → B}
    (h : (MvFormalGroup.additive B 1).wittCurve d = (MvFormalGroup.additive B 1).wittCurve e) :
    d = e := funext fun n ↦ by
  have := congrArg (fun γ : (MvFormalGroup.additive B 1).Curve ↦
    PowerSeries.coeff (n.natPred + 1) (γ.toFun 0)) h
  simp only [coeff_wittCurve_additive, PNat.succPNat_natPred] at this
  exact this

/-- `E_{G_a}(b + c) = E_{G_a}(b) + E_{G_a}(c)`. -/
theorem wittCurve_add_additive {B : Type*} [CommRing B] (b c : ℕ+ → B) :
    (MvFormalGroup.additive B 1).wittCurve (b + c) =
      (MvFormalGroup.additive B 1).wittCurve b + (MvFormalGroup.additive B 1).wittCurve c := by
  apply MvFormalGroup.Curve.ext
  rw [additive_add_toFun]
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  ext n
  rcases n with _ | n
  · simp only [Pi.add_apply, map_add, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      MvFormalGroup.Curve.constantCoeff_eq_zero, add_zero]
  · rw [Pi.add_apply, map_add, coeff_wittCurve_additive, coeff_wittCurve_additive,
      coeff_wittCurve_additive, Pi.add_apply]

/-- Agreement: for `F = G_a` the law of `W_F(B)` transported along `E_F` is coordinatewise
addition (not, e.g., `b` or the Witt-vector sum). -/
theorem wittAdd_additive {B : Type*} [CommRing B] (b c : ℕ+ → B) :
    (MvFormalGroup.additive B 1).wittAdd b c = b + c :=
  wittCurve_injective_additive ((Classical.epsilon_spec (p := fun d ↦
    (MvFormalGroup.additive B 1).wittCurve d = (MvFormalGroup.additive B 1).wittCurve b +
      (MvFormalGroup.additive B 1).wittCurve c) ⟨b + c, wittCurve_add_additive b c⟩).trans
    (wittCurve_add_additive b c).symm)

/-- Agreement: for `f = Σ p⁻ⁱ X^{pⁱ}` and `π = q = p`, `w_n^{F,π}` is Mathlib's `wittPolynomial`. -/
theorem ramifiedWittPolynomial_hazewinkelLog (p : ℕ) [Fact p.Prime] (n : ℕ) :
    PowerSeries.ramifiedWittPolynomial (PadicInt.hazewinkelLog p) (p : ℚ_[p]) p n =
      wittPolynomial p ℚ_[p] n := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [wittPolynomial_eq_sum_C_mul_X_pow, PowerSeries.ramifiedWittPolynomial]
  conv_lhs => rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  simp only [PadicInt.hazewinkelLog, PowerSeries.coeff_mk, Nat.log_pow hp,
    if_true, add_tsub_cancel_right]
  rw [show n - (n - j) = j by omega]
  congr 2
  rw [inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ hp0), ← pow_add,
    show j + (n - j) = n by omega]

/-- Characterisation: `Σ π⁻ⁱ t^{qⁱ}` is a unit for `⋆_π` on `R_q`. -/
theorem ramifiedMul_ramifiedOne {R : Type*} [CommRing R] (π : Rˣ) (q : ℕ) {x : PowerSeries R}
    (hx : x ∈ PowerSeries.qSeries R q) :
    PowerSeries.ramifiedMul (π : R) q (PowerSeries.ramifiedOne π q) x = x := by
  have hx' : ∀ n, q ^ Nat.log q n ≠ n → PowerSeries.coeff n x = 0 := hx
  ext n
  simp only [PowerSeries.ramifiedMul, PowerSeries.ramifiedOne, PowerSeries.coeff_mk]
  split_ifs with h
  · rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow,
      Units.val_one, one_mul]
  · exact (hx' n h).symm

/-- `2ᵏ ≠ 3`. -/
theorem two_pow_ne_three' (k : ℕ) : 2 ^ k ≠ 3 := by
  rcases k with _ | k
  · decide
  · rw [pow_succ]; omega

/-- Non-member: `t³ ∉ R_2(ℚ)`. -/
theorem X_pow_three_not_mem_qSeries :
    (PowerSeries.X ^ 3 : PowerSeries ℚ) ∉ PowerSeries.qSeries ℚ 2 := fun h ↦ by
  have h' : ∀ n, 2 ^ Nat.log 2 n ≠ n →
      PowerSeries.coeff n (PowerSeries.X ^ 3 : PowerSeries ℚ) = 0 := h
  have := h' 3 (two_pow_ne_three' _)
  simp [PowerSeries.coeff_X_pow] at this

/-- Characterisation: if some curve has logarithm `f(γ) ⋆_π f(δ)`, so does `γ ⋆_F δ`. -/
theorem logCurve_ramifiedMul {B K L : Type*} [CommRing B] [CommRing K] [CommRing L] [Algebra K L]
    [Algebra B L] (f : PowerSeries K) (π : K) (q : ℕ) {G : MvFormalGroup B 1}
    (γ δ ε : G.Curve) (h : ε.logCurve L f = PowerSeries.ramifiedMul (algebraMap K L π) q
      (γ.logCurve L f) (δ.logCurve L f)) :
    (MvFormalGroup.Curve.ramifiedMul L f π q γ δ).logCurve L f =
      PowerSeries.ramifiedMul (algebraMap K L π) q (γ.logCurve L f) (δ.logCurve L f) :=
  Classical.epsilon_spec (p := fun ε : G.Curve ↦ ε.logCurve L f =
    PowerSeries.ramifiedMul (algebraMap K L π) q (γ.logCurve L f) (δ.logCurve L f)) ⟨ε, h⟩

/-- For `f = X`, `f(γ(t)) = γ(t)` over `L`. -/
theorem logCurve_X {B L : Type*} [CommRing B] [CommRing L] [Algebra B L]
    {G : MvFormalGroup B 1} (γ : G.Curve) :
    γ.logCurve L (PowerSeries.X : PowerSeries L) =
      PowerSeries.map (algebraMap B L) (γ.toFun 0) := by
  rw [MvFormalGroup.Curve.logCurve, PowerSeries.map_X, PowerSeries.subst_X
    (PowerSeries.HasSubst.of_constantCoeff_zero' (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, γ.constantCoeff_eq_zero, map_zero]))]

/-- The curve `g(t)` in `G_a` over `ℤ`. -/
def curveOf (g : PowerSeries ℤ) (hg : g.constantCoeff = 0) : (MvFormalGroup.additive ℤ 1).Curve :=
  ⟨fun _ ↦ g, fun _ ↦ hg⟩

/-- `(t + t²) ⋆_3 t² = 3t²` for `q = 2` over `ℚ`. -/
theorem ramifiedMul_example :
    PowerSeries.ramifiedMul (3 : ℚ) 2 (PowerSeries.X + PowerSeries.X ^ 2) (PowerSeries.X ^ 2) =
      PowerSeries.C 3 * PowerSeries.X ^ 2 := by
  ext n
  rw [PowerSeries.ramifiedMul, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul_X_pow]
  by_cases hn : n = 2
  · subst hn
    have h2 : Nat.log 2 2 = 1 := by simpa using Nat.log_pow (b := 2) (by norm_num) 1
    simp [h2, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  · simp [hn, PowerSeries.coeff_X_pow]

/-- Computation: for `G_a` over `ℤ ⊂ ℚ` (`f = X`), `π = 3`, `q = 2`:
`(t + t²) ⋆_F t² = 3t²` (the twist `πⁱ` at `t^{q¹}`). -/
theorem ramifiedMul_additive_example :
    (MvFormalGroup.Curve.ramifiedMul ℚ (PowerSeries.X : PowerSeries ℚ) (3 : ℚ) 2
      (curveOf (PowerSeries.X + PowerSeries.X ^ 2) (by simp))
      (curveOf (PowerSeries.X ^ 2) (by simp))).toFun 0 = PowerSeries.C 3 * PowerSeries.X ^ 2 := by
  have hε : (curveOf (PowerSeries.C 3 * PowerSeries.X ^ 2) (by simp)).logCurve ℚ
      (PowerSeries.X : PowerSeries ℚ) = PowerSeries.ramifiedMul (algebraMap ℚ ℚ 3) 2
        ((curveOf (PowerSeries.X + PowerSeries.X ^ 2) (by simp)).logCurve ℚ
          (PowerSeries.X : PowerSeries ℚ))
        ((curveOf (PowerSeries.X ^ 2) (by simp)).logCurve ℚ (PowerSeries.X : PowerSeries ℚ)) := by
    rw [logCurve_X, logCurve_X, logCurve_X]
    simp only [curveOf, map_add, map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_C]
    rw [show algebraMap ℤ ℚ 3 = (3 : ℚ) from map_ofNat _ 3]
    exact ramifiedMul_example.symm
  have hs := (logCurve_ramifiedMul _ _ _ _ _ _ hε).trans hε.symm
  rw [logCurve_X, logCurve_X] at hs
  exact PowerSeries.map_injective _ (fun a b h ↦ by simpa using h) hs

/-- Degenerate case: for `G_a` over `ℤ ⊂ ℚ` (`f = X`), `π = 3`, `q = 2`: `γ ⋆_F 0 = 0` for every
curve `γ`. -/
theorem ramifiedMul_additive_zero (γ : (MvFormalGroup.additive ℤ 1).Curve) :
    MvFormalGroup.Curve.ramifiedMul ℚ (PowerSeries.X : PowerSeries ℚ) (3 : ℚ) 2 γ 0 = 0 := by
  have hε : (0 : (MvFormalGroup.additive ℤ 1).Curve).logCurve ℚ (PowerSeries.X : PowerSeries ℚ) =
      PowerSeries.ramifiedMul (algebraMap ℚ ℚ 3) 2 (γ.logCurve ℚ (PowerSeries.X : PowerSeries ℚ))
        ((0 : (MvFormalGroup.additive ℤ 1).Curve).logCurve ℚ (PowerSeries.X : PowerSeries ℚ)) := by
    rw [logCurve_X, logCurve_X]
    ext n
    simp [PowerSeries.ramifiedMul, show (0 : (MvFormalGroup.additive ℤ 1).Curve).toFun 0 = 0 from
      rfl]
  have hs := (logCurve_ramifiedMul _ _ _ _ _ _ hε).trans hε.symm
  rw [logCurve_X, logCurve_X] at hs
  exact MvFormalGroup.Curve.ext (funext fun i ↦ by
    rw [Subsingleton.elim i 0]
    exact PowerSeries.map_injective _ (fun a b h ↦ by simpa using h) hs)

/-- The unit `u(t) = Σ 3⁻ⁱ t^{2ⁱ}` as a curve in `G_a` over `ℚ`. -/
def ramifiedOneCurve : (MvFormalGroup.additive ℚ 1).Curve :=
  ⟨fun _ ↦ PowerSeries.ramifiedOne (Units.mk0 (3 : ℚ) three_ne_zero) 2, fun _ ↦ by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.ramifiedOne,
      PowerSeries.coeff_mk, Nat.log_zero_right, pow_zero, if_neg one_ne_zero]⟩

/-- Characterisation (unit law): for `G_a` over `ℚ` (`f = X`), `π = 3`, `q = 2`:
`u ⋆_F γ = γ` with `u = Σ 3⁻ⁱ t^{2ⁱ}`, for every curve `γ` supported on the powers of `2`. -/
theorem ramifiedOneCurve_ramifiedMul (γ : (MvFormalGroup.additive ℚ 1).Curve)
    (hγ : γ.toFun 0 ∈ PowerSeries.qSeries ℚ 2) :
    MvFormalGroup.Curve.ramifiedMul ℚ (PowerSeries.X : PowerSeries ℚ) (3 : ℚ) 2
      ramifiedOneCurve γ = γ := by
  have hε : γ.logCurve ℚ (PowerSeries.X : PowerSeries ℚ) =
      PowerSeries.ramifiedMul (algebraMap ℚ ℚ 3) 2
        (ramifiedOneCurve.logCurve ℚ (PowerSeries.X : PowerSeries ℚ))
        (γ.logCurve ℚ (PowerSeries.X : PowerSeries ℚ)) := by
    rw [logCurve_X, logCurve_X, Algebra.algebraMap_self, PowerSeries.map_id, RingHom.id_apply]
    exact (ramifiedMul_ramifiedOne (Units.mk0 (3 : ℚ) three_ne_zero) 2 hγ).symm
  have hs := (logCurve_ramifiedMul _ _ _ _ _ _ hε).trans hε.symm
  rw [logCurve_X, logCurve_X, Algebra.algebraMap_self, PowerSeries.map_id] at hs
  exact MvFormalGroup.Curve.ext (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact hs)

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- Characterisation (given the uniqueness half of the universality lemma): at the universal pair
over `A[C; D]` itself, the extended product is the torsion-free product. -/
theorem ramifiedMulExt_universalPair {A K : Type*} [CommRing A] [Field K] [Algebra A K] (π : A)
    {q : ℕ} (hq : 2 ≤ q) (f : PowerSeries K)
    (U : MvFormalAModule A (MvPolynomial (Fin 2 × ℕ) A) 1)
    (huniq : ∀ φ : MvPolynomial (Fin 2 × ℕ) A →ₐ[A] MvPolynomial (Fin 2 × ℕ) A,
      PowerSeries.map (φ : MvPolynomial (Fin 2 × ℕ) A →+* _) ((U.universalPair K π hq 0).toFun 0) =
        (U.universalPair K π hq 0).toFun 0 →
      PowerSeries.map (φ : MvPolynomial (Fin 2 × ℕ) A →+* _) ((U.universalPair K π hq 1).toFun 0) =
        (U.universalPair K π hq 1).toFun 0 → φ = AlgHom.id A _) :
    U.ramifiedMulExt K π hq f U (U.universalPair K π hq 0) (U.universalPair K π hq 1) =
      MvFormalGroup.Curve.ramifiedMul (MvPolynomial (Fin 2 × ℕ) K) f (algebraMap A K π) q
        (U.universalPair K π hq 0) (U.universalPair K π hq 1) := by
  have hid : ∀ x : PowerSeries (MvPolynomial (Fin 2 × ℕ) A),
      PowerSeries.map ((AlgHom.id A _ : MvPolynomial (Fin 2 × ℕ) A →ₐ[A] _) :
        MvPolynomial (Fin 2 × ℕ) A →+* _) x = x := fun x ↦ by ext; simp
  obtain ⟨φ, -, h0, h1, hε⟩ := Classical.epsilon_spec (p := fun ε : U.law.Curve ↦
    ∃ φ : MvPolynomial (Fin 2 × ℕ) A →ₐ[A] MvPolynomial (Fin 2 × ℕ) A,
      (∀ i, MvPowerSeries.map (φ : MvPolynomial (Fin 2 × ℕ) A →+* _) (U.law.toFun i) =
        U.law.toFun i) ∧
      PowerSeries.map (φ : MvPolynomial (Fin 2 × ℕ) A →+* _)
        ((U.universalPair K π hq 0).toFun 0) = (U.universalPair K π hq 0).toFun 0 ∧
      PowerSeries.map (φ : MvPolynomial (Fin 2 × ℕ) A →+* _)
        ((U.universalPair K π hq 1).toFun 0) = (U.universalPair K π hq 1).toFun 0 ∧
      PowerSeries.map (φ : MvPolynomial (Fin 2 × ℕ) A →+* _)
        ((MvFormalGroup.Curve.ramifiedMul (MvPolynomial (Fin 2 × ℕ) K) f (algebraMap A K π) q
          (U.universalPair K π hq 0) (U.universalPair K π hq 1)).toFun 0) = ε.toFun 0)
    ⟨_, AlgHom.id A _, fun i ↦ by ext; simp, hid _, hid _, hid _⟩
  have hφ := huniq φ h0 h1
  subst hφ
  have hε' := (hid _).symm.trans hε
  exact MvFormalGroup.Curve.ext (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact hε'.symm)

/-- `s t` has no coefficient of degree `≤ k` when `s` has no constant term and `t` no
coefficient of degree `< k`. -/
theorem coeff_mul_eq_zero_of_lt {σ R : Type*} [CommRing R] {k : ℕ} {s t : MvPowerSeries σ R}
    (hs : constantCoeff s = 0) (ht : ∀ e : σ →₀ ℕ, e.degree < k → coeff e t = 0)
    (e : σ →₀ ℕ) (he : e.degree < k + 1) : coeff e (s * t) = 0 := by
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  by_cases h0 : p.1 = 0
  · rw [h0, coeff_zero_eq_constantCoeff_apply, hs, zero_mul]
  · have h1 : p.1.degree ≠ 0 := fun h ↦ h0 ((Finsupp.degree_eq_zero_iff _).mp h)
    have h2 : p.1.degree + p.2.degree = e.degree := by rw [← hp, map_add]
    rw [ht p.2 (by omega), mul_zero]

/-- `xⁿ ≡ yⁿ` modulo degree `k + 1` when `x ≡ y` modulo degree `k`, `n ≥ 2`. -/
theorem coeff_pow_congr {σ R : Type*} [CommRing R] {k n : ℕ} (hn : 2 ≤ n)
    {x y : MvPowerSeries σ R} (hx : constantCoeff x = 0) (hy : constantCoeff y = 0)
    (hxy : ∀ e : σ →₀ ℕ, e.degree < k → coeff e x = coeff e y)
    (e : σ →₀ ℕ) (he : e.degree < k + 1) : coeff e (x ^ n) = coeff e (y ^ n) := by
  rw [← sub_eq_zero, ← map_sub, ← geom_sum₂_mul]
  refine coeff_mul_eq_zero_of_lt ?_ (fun e he ↦ by rw [map_sub, hxy e he, sub_self]) e he
  rw [map_sum]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [map_mul, map_pow, map_pow, hx, hy]
  rcases i with _ | i
  · rw [zero_pow (show n - 1 - 0 ≠ 0 by omega), mul_zero]
  · rw [zero_pow (Nat.succ_ne_zero i), zero_mul]

/-- For `h` without terms of degree `< 2`, `h(a) ≡ h(b)` modulo degree `k + 1` when
`a ≡ b` modulo degree `k` (one variable). -/
theorem coeff_subst_congr {σ R : Type*} [CommRing R] {k : ℕ} {h : MvPowerSeries (Fin 1) R}
    (hh : ∀ d : Fin 1 →₀ ℕ, d.degree < 2 → coeff d h = 0) {a b : Fin 1 → MvPowerSeries σ R}
    (ha : constantCoeff (a 0) = 0) (hb : constantCoeff (b 0) = 0)
    (hab : ∀ e : σ →₀ ℕ, e.degree < k → coeff e (a 0) = coeff e (b 0))
    (e : σ →₀ ℕ) (he : e.degree < k + 1) : coeff e (h.subst a) = coeff e (h.subst b) := by
  have ha' : HasSubst a := hasSubst_of_constantCoeff_zero fun i ↦ by
    rw [Subsingleton.elim i 0]; exact ha
  have hb' : HasSubst b := hasSubst_of_constantCoeff_zero fun i ↦ by
    rw [Subsingleton.elim i 0]; exact hb
  rw [coeff_subst ha', coeff_subst hb']
  refine finsum_congr fun d ↦ ?_
  by_cases hd : d.degree < 2
  · rw [hh d hd, zero_smul, zero_smul]
  · have hp : ∀ c : Fin 1 → MvPowerSeries σ R, (d.prod fun s e ↦ c s ^ e) = c 0 ^ d 0 :=
      fun c ↦ by rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_one]
    have hd0 : d.degree = d 0 := by rw [Finsupp.degree_eq_sum, Fin.sum_univ_one]
    rw [hp, hp, coeff_pow_congr (by omega) ha hb hab e he]

/-- The iterates `(step f)^[d] X` stabilise: they agree with the next one below
degree `d + 1`. -/
theorem coeff_step_iterate_succ {R : Type*} [CommRing R] {f : Fin 1 → MvPowerSeries (Fin 1) R}
    (hf0 : ∀ j, constantCoeff (f j) = 0)
    (hf : ∀ d : Fin 1 →₀ ℕ, d.degree < 2 → coeff d (f 0) = coeff d (X 0)) (d : ℕ) :
    ∀ e : Fin 1 →₀ ℕ, e.degree < d + 1 →
      coeff e ((step f)^[d + 1] X 0) = coeff e ((step f)^[d] X 0) := by
  have hh : ∀ d : Fin 1 →₀ ℕ, d.degree < 2 → coeff d (f 0 - X 0) = 0 := fun d hd ↦ by
    rw [map_sub, hf d hd, sub_self]
  induction d with
  | zero =>
    intro e he
    obtain rfl : e = 0 := (Finsupp.degree_eq_zero_iff _).mp (by omega)
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_step_iterate hf0, constantCoeff_step_iterate hf0]
  | succ d ih =>
    intro e he
    rw [Function.iterate_succ_apply' _ (d + 1), Function.iterate_succ_apply' _ d]
    simp only [step, map_sub]
    rw [← Function.iterate_succ_apply' (step f) d X]
    rw [coeff_subst_congr hh (constantCoeff_step_iterate hf0 (d + 1) 0)
      (constantCoeff_step_iterate hf0 d 0) ih e he]

/-- Below degree `N + 1` the `N`-th iterate of `step f` agrees with `compInv f`'s. -/
theorem coeff_step_iterate_of_le {R : Type*} [CommRing R] {f : Fin 1 → MvPowerSeries (Fin 1) R}
    (hf0 : ∀ j, constantCoeff (f j) = 0)
    (hf : ∀ d : Fin 1 →₀ ℕ, d.degree < 2 → coeff d (f 0) = coeff d (X 0)) (e : Fin 1 →₀ ℕ)
    (N : ℕ) (hN : e.degree ≤ N) :
    coeff e ((step f)^[N] X 0) = coeff e ((step f)^[e.degree] X 0) := by
  induction N, hN using Nat.le_induction with
  | base => rfl
  | succ N hN ih => rw [coeff_step_iterate_succ hf0 hf N e (by omega), ih]

/-- `f(f⁻¹(X)) = X` for `compInv` (one variable, `f ≡ X` modulo degree `2`). -/
theorem subst_compInv {R : Type*} [CommRing R] {f : Fin 1 → MvPowerSeries (Fin 1) R}
    (hf0 : ∀ j, constantCoeff (f j) = 0)
    (hf : ∀ d : Fin 1 →₀ ℕ, d.degree < 2 → coeff d (f 0) = coeff d (X 0)) :
    (f 0).subst (compInv f) = X 0 := by
  have hh : ∀ d : Fin 1 →₀ ℕ, d.degree < 2 → coeff d (f 0 - X 0) = 0 := fun d hd ↦ by
    rw [map_sub, hf d hd, sub_self]
  have hc : HasSubst (compInv f) := hasSubst_of_constantCoeff_zero (constantCoeff_compInv f)
  have hc' : ∀ e : Fin 1 →₀ ℕ, coeff e (compInv f 0) = coeff e ((step f)^[e.degree] X 0) :=
    fun _ ↦ rfl
  have hfix : compInv f 0 = X 0 - (f 0 - X 0).subst (compInv f) := by
    ext e
    rw [hc', ← coeff_step_iterate_of_le hf0 hf e (e.degree + 1) (by omega),
      Function.iterate_succ_apply']
    simp only [step, map_sub]
    rw [coeff_subst_congr hh (constantCoeff_compInv f 0) (constantCoeff_step_iterate hf0 _ 0)
      (fun e' he' ↦ by rw [hc', coeff_step_iterate_of_le hf0 hf e' e.degree he'.le]) e
      (Nat.lt_succ_self _)]
  have hs : (f 0 - X 0).subst (compInv f) = (f 0).subst (compInv f) - compInv f 0 := by
    rw [← coe_substAlgHom hc, map_sub, coe_substAlgHom hc, subst_X hc]
  rw [hs] at hfix
  linear_combination hfix

/-- `g(2X) = 2 g(X)` forces `g = X` over a `ℚ`-algebra (one variable). -/
theorem eq_X_of_smulOfLog_two {R : Type*} [CommRing R] [Algebra ℚ R]
    {g : Fin 1 → MvPowerSeries (Fin 1) R} (hg0 : ∀ j, constantCoeff (g j) = 0)
    (hg : ∀ d : Fin 1 →₀ ℕ, d.degree < 2 → coeff d (g 0) = coeff d (X 0))
    (h2 : smulOfLog g 2 0 = (2 : R) • X 0) : g 0 = X 0 := by
  have hc : HasSubst (compInv g) := hasSubst_of_constantCoeff_zero (constantCoeff_compInv g)
  have hb : HasSubst (fun j ↦ (2 : R) • g j) := hasSubst_of_constantCoeff_zero fun j ↦ by
    rw [smul_eq_C_mul, map_mul, hg0, mul_zero]
  have h2' : smulOfLog g 2 = (fun _ : Fin 1 ↦ (2 : R)) • (X : Fin 1 → MvPowerSeries (Fin 1) R) := by
    funext i; rw [Subsingleton.elim i 0, h2]; rfl
  have key : rescale (fun _ ↦ (2 : R)) (g 0) = (2 : R) • g 0 := by
    rw [rescale_eq_subst, ← h2']
    change subst (fun i ↦ (compInv g i).subst fun j ↦ (2 : R) • g j) (g 0) = _
    rw [← subst_comp_subst_apply hc hb, subst_compInv hg0 hg, subst_X hb]
  ext d
  by_cases hd : d.degree < 2
  · exact hg d hd
  have hd0 : d.degree = d 0 := by rw [Finsupp.degree_eq_sum, Fin.sum_univ_one]
  have hc2 := congrArg (coeff d) key
  rw [coeff_rescale, MvPowerSeries.coeff_smul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fin.prod_univ_one] at hc2
  have h4 : (4 : ℚ) ≤ 2 ^ d 0 := by
    calc (4 : ℚ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ d 0 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hne : ((2 : ℚ) ^ d 0 - 2) ≠ 0 := by linarith
  have hz : algebraMap ℚ R (2 ^ d 0 - 2) * coeff d (g 0) = 0 := by
    rw [map_sub, map_pow, map_ofNat]
    linear_combination hc2
  rw [((Ne.isUnit hne).map (algebraMap ℚ R)).mul_right_eq_zero] at hz
  rw [hz, coeff_X, if_neg]
  rintro rfl
  simp at hd

/-- Coefficientwise maps commute with `smulOfLog`. -/
theorem map_smulOfLog {R S : Type*} [CommRing R] [CommRing S] {m : ℕ} (ψ : R →+* S)
    {f : Fin m → MvPowerSeries (Fin m) R} (hf0 : ∀ j, constantCoeff (f j) = 0) (a : R)
    (i : Fin m) : map ψ (smulOfLog f a i) = smulOfLog (fun j ↦ map ψ (f j)) (ψ a) i := by
  rw [smulOfLog, smulOfLog, map_subst (hasSubst_of_constantCoeff_zero fun j ↦ by simp [hf0]),
    map_compInv ψ hf0]
  simp only [smul_eq_C_mul, map_mul, map_C]

/-- Pushing forward along `A[S] → A[S; C] → B` is pushing forward along the composite. -/
theorem map_map_rename' {B : Type*} [CommRing B] [Algebra ℚ B] {m : ℕ} {τ : Type*}
    (φ : MvPolynomial (SCIdx m) ℚ →ₐ[ℚ] B) (u : MvPowerSeries τ (MvPolynomial (SIdx m) ℚ)) :
    map (φ : MvPolynomial (SCIdx m) ℚ →+* B) (map (MvPolynomial.rename Sum.inl).toRingHom u) =
      map ((φ : MvPolynomial (SCIdx m) ℚ →+* B).comp
        (MvPolynomial.rename Sum.inl).toRingHom) u := by
  ext; simp [coeff_map]

/-- A map classifying `G_a` over a `ℚ`-algebra sends the universal logarithm to `X`. -/
theorem map_logSSharp_of_isClassifying {B : Type*} [CommRing B] [Algebra ℚ B] (π : ℚ) {q : ℕ}
    (hq : 2 ≤ q) {γ : (additiveModule ℚ B 1).law.Curve} {φ : MvPolynomial (SCIdx 1) ℚ →ₐ[ℚ] B}
    (hφ : (additiveModule ℚ B 1).IsClassifying ℚ π hq φ γ) (j : Fin 1) :
    map (φ : MvPolynomial (SCIdx 1) ℚ →+* B)
      (map (MvPolynomial.rename Sum.inl).toRingHom (logSSharp ℚ ℚ π hq 1 j)) = X j := by
  set ψ := (φ : MvPolynomial (SCIdx 1) ℚ →+* B).comp (MvPolynomial.rename Sum.inl).toRingHom
    with hψ
  rw [map_map_rename']
  obtain ⟨w, hw, hwφ⟩ := hφ.2.1 2 0
  rw [lift_eq hw, map_map_rename', smulS, map_smulOfLog ψ (constantCoeff_logSSharp π hq 1)]
    at hwφ
  have h2 : ψ (algebraMap ℚ (MvPolynomial (SIdx 1) ℚ) 2) = 2 := by
    rw [map_ofNat, map_ofNat]
  rw [h2] at hwφ
  change _ = algebraMap ℚ B 2 • X 0 at hwφ
  rw [map_ofNat] at hwφ
  rw [Subsingleton.elim j 0]
  exact eq_X_of_smulOfLog_two (fun j ↦ by rw [constantCoeff_map, constantCoeff_logSSharp, map_zero])
    (fun d hd ↦
      truncTotal_eq_iff.mp (truncTotal_map_of_eq_X ψ (truncTotal_logSSharp π hq 1 0)) d hd)
    hwφ

/-- The map `S ↦ 0`, `C_n(i) ↦ γ_n(i)` on `ℚ[S; C]`, into a `ℚ`-algebra. -/
def classifyingMapB {B : Type*} [CommRing B] [Algebra ℚ B] {m : ℕ} (γ : Fin m → PowerSeries B) :
    MvPolynomial (SCIdx m) ℚ →ₐ[ℚ] B :=
  MvPolynomial.aeval (Sum.elim (fun _ ↦ 0) fun p ↦ PowerSeries.coeff (p.1 : ℕ) (γ p.2))

/-- `S ↦ 0`, `C_n(i) ↦ γ_n(i)` classifies `(G_a^m, ρ, γ)` over a `ℚ`-algebra. -/
theorem additiveModule_isClassifyingB {B : Type*} [CommRing B] [Algebra ℚ B] (π : ℚ) {q : ℕ}
    (hq : 2 ≤ q) {m : ℕ} (γ : (additiveModule ℚ B m).law.Curve) :
    (additiveModule ℚ B m).IsClassifying ℚ π hq (classifyingMapB γ.toFun) γ := by
  have hψ : ∀ v, ((classifyingMapB γ.toFun : MvPolynomial (SCIdx m) ℚ →+* B).comp
      (MvPolynomial.rename Sum.inl).toRingHom) (MvPolynomial.X v) = 0 := fun v ↦ by
    simp [classifyingMapB]
  refine ⟨fun i ↦ ?_, fun a i ↦ ?_, fun i ↦ map_universalCurve _ _ γ.constantCoeff_eq_zero i⟩
  · refine isPushforward_of_map_eq _ _ ?_
    rw [map_map_rename', lawS,
      map_lawOfLog_of_eq_X _ (constantCoeff_logSSharp π hq m) (map_logSSharp π hq m _ hψ)]
    rfl
  · refine isPushforward_of_map_eq _ _ ?_
    rw [map_map_rename', smulS,
      map_smulOfLog_of_eq_X _ (constantCoeff_logSSharp π hq m) (map_logSSharp π hq m _ hψ)]
    simp [additiveModule]

/-- `e^q` on `G_a` over a `ℚ`-algebra keeps exactly the `t^{qⁱ}` terms. -/
theorem qTypification_additive_toFun {B : Type*} [CommRing B] [Algebra ℚ B] (π : ℚ) {q : ℕ}
    (hq : 2 ≤ q) (γ : (additiveModule ℚ B 1).law.Curve) :
    ((additiveModule ℚ B 1).qTypification ℚ π hq γ).toFun =
      typificationOfLog (fun i ↦ X i) q γ.toFun := by
  set L : Fin 1 → MvPowerSeries (Fin 1) (MvPolynomial (SCIdx 1) ℚ) :=
    fun j ↦ map (MvPolynomial.rename Sum.inl).toRingHom (logSSharp ℚ ℚ π hq 1 j) with hL
  have hL0 : ∀ j, constantCoeff (L j) = 0 := fun j ↦ by simp [L, constantCoeff_logSSharp]
  have hU : ∀ j, PowerSeries.constantCoeff (universalCurve ℚ 1 j) = 0 := fun j ↦ by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact (coeff_universalCurve j).1
  have hmap : ∀ φ : MvPolynomial (SCIdx 1) ℚ →ₐ[ℚ] B,
      (additiveModule ℚ B 1).IsClassifying ℚ π hq φ γ → ∀ i,
        map (φ : MvPolynomial (SCIdx 1) ℚ →+* B) (typificationOfLog L q (universalCurve ℚ 1) i) =
          typificationOfLog (fun i ↦ X i) q γ.toFun i := by
    intro φ hφ i
    rw [map_typificationOfLog _ hL0 hq hU,
      show (fun j ↦ map (φ : MvPolynomial (SCIdx 1) ℚ →+* B) (universalCurve ℚ 1 j)) = γ.toFun
        from funext hφ.2.2,
      show (fun j ↦ map (φ : MvPolynomial (SCIdx 1) ℚ →+* B) (L j)) = fun j ↦ X j
        from funext (map_logSSharp_of_isClassifying π hq hφ)]
  have key : ∀ δ : (additiveModule ℚ B 1).law.Curve, (∃ φ,
      (additiveModule ℚ B 1).IsClassifying ℚ π hq φ γ ∧ ∀ i, IsPushforward φ
        (typificationOfLog L q (universalCurve ℚ 1) i) (δ.toFun i)) →
        δ.toFun = typificationOfLog (fun i ↦ X i) q γ.toFun := by
    rintro δ ⟨φ, hφ, hδ⟩
    funext i
    obtain ⟨w, hw, hwφ⟩ := hδ i
    rw [← hwφ, lift_eq hw, hmap φ hφ i]
  have hne : ∃ δ : (additiveModule ℚ B 1).law.Curve, ∃ φ,
      (additiveModule ℚ B 1).IsClassifying ℚ π hq φ γ ∧ ∀ i, IsPushforward φ
        (typificationOfLog L q (universalCurve ℚ 1) i) (δ.toFun i) :=
    ⟨⟨typificationOfLog (fun i ↦ X i) q γ.toFun, fun i ↦ by
      rw [typificationOfLog_X q γ.toFun γ.constantCoeff_eq_zero,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
      simp⟩, classifyingMapB γ.toFun, additiveModule_isClassifyingB π hq γ, fun i ↦
        isPushforward_of_map_eq _ _ (hmap _ (additiveModule_isClassifyingB π hq γ) i)⟩
  unfold MvFormalAModule.qTypification
  exact key _ (Classical.epsilon_spec hne)

/-- In the additive law the finite `F`-sums of `ε` are ordinary sums. -/
theorem wittToCurve_go_additive {B : Type*} [CommRing B] {q : ℕ} (hq : 2 ≤ q) (b : ℕ → B)
    (k : ℕ) :
    (MvFormalGroup.wittToCurve.go (MvFormalGroup.additive B 1) hq b k).toFun 0 =
      ∑ i ∈ Finset.range (k + 1), PowerSeries.C (b i) * PowerSeries.X ^ q ^ i := by
  induction k with
  | zero => simp [MvFormalGroup.wittToCurve.go]
  | succ k ih =>
    simp only [MvFormalGroup.wittToCurve.go, additive_add_toFun, Pi.add_apply, ih,
      Finset.sum_range_succ _ (k + 1)]

/-- In the additive law `[tⁿ] ε(b) = b_i` for `n = qⁱ`, and `0` off the `q`-powers. -/
theorem coeff_wittToCurve_additive' {B : Type*} [CommRing B] {q : ℕ} (hq : 2 ≤ q) (b : ℕ → B)
    (n : ℕ) : PowerSeries.coeff n (((MvFormalGroup.additive B 1).wittToCurve hq b).toFun 0) =
      if q ^ Nat.log q n = n then b (Nat.log q n) else 0 := by
  simp only [MvFormalGroup.wittToCurve, PowerSeries.coeff_mk, wittToCurve_go_additive, map_sum,
    PowerSeries.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single (Nat.log q n)]
  · by_cases h : q ^ Nat.log q n = n
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (Ne.symm h), if_neg h]
  · intro i _ hi
    rw [if_neg]
    rintro rfl
    exact hi (Nat.log_pow (by omega : 1 < q) i).symm
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.log_le_self q n))) h

/-- Computation: on `G_a` over `ℚ[C; D]`, `γ_C = Σ Cᵢ t^{qⁱ}`, `γ_D = Σ Dᵢ t^{qⁱ}`. -/
theorem coeff_universalPair_additive (π : ℚ) {q : ℕ} (hq : 2 ≤ q) (j : Fin 2) (n : ℕ) :
    PowerSeries.coeff n (((additiveModule ℚ (MvPolynomial (Fin 2 × ℕ) ℚ) 1).universalPair
      ℚ π hq j).toFun 0) =
      if q ^ Nat.log q n = n then MvPolynomial.X (j, Nat.log q n) else 0 := by
  rw [MvFormalAModule.universalPair, qTypification_additive_toFun,
    typificationOfLog_X _ _ (MvFormalGroup.Curve.constantCoeff_eq_zero _), PowerSeries.coeff_mk]
  split_ifs with h
  · exact (coeff_wittToCurve_additive' hq _ n).trans (if_pos h)
  · rfl

/-- For `f = X` over `K`, `f(γ(t)) = γ(t)` in `L⟦t⟧`. -/
theorem logCurve_X' {K B L : Type*} [CommRing K] [CommRing B] [CommRing L] [Algebra K L]
    [Algebra B L] {G : MvFormalGroup B 1} (γ : G.Curve) :
    γ.logCurve L (PowerSeries.X : PowerSeries K) =
      PowerSeries.map (algebraMap B L) (γ.toFun 0) := by
  rw [MvFormalGroup.Curve.logCurve, PowerSeries.map_X, PowerSeries.subst_X
    (PowerSeries.HasSubst.of_constantCoeff_zero' (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, γ.constantCoeff_eq_zero, map_zero]))]

/-- The curve `t` in `G_a` over `ℚ`. -/
def tQ : (additiveModule ℚ ℚ 1).law.Curve := ⟨fun _ ↦ PowerSeries.X, fun _ ↦ by simp⟩

/-- `C_i, D_i ↦ 1` for `i = 0`, `↦ 0` otherwise: the map sending the universal pair to
`(t, t)`. -/
def phiT : MvPolynomial (Fin 2 × ℕ) ℚ →ₐ[ℚ] ℚ :=
  MvPolynomial.aeval fun ji ↦ if ji.2 = 0 then 1 else 0

/-- `n = qⁱ` is `1` exactly when `i = 0`. -/
theorem eq_one_iff_log_eq_zero {q n : ℕ} (h : q ^ Nat.log q n = n) :
    n = 1 ↔ Nat.log q n = 0 := by
  constructor
  · rintro rfl; exact Nat.log_one_right q
  · intro h0; rw [← h, h0, pow_zero]

/-- `1` is a `q`-power. -/
theorem one_isQPow (q : ℕ) : q ^ Nat.log q 1 = 1 := by rw [Nat.log_one_right, pow_zero]

/-- The universal pair over `ℚ[C; D]` goes to `(t, t)` under `φ` iff `φ = phiT`
(the uniqueness half of universality, in this instance). -/
theorem map_universalPair_eq_X_iff (π : ℚ) {q : ℕ} (hq : 2 ≤ q)
    (φ : MvPolynomial (Fin 2 × ℕ) ℚ →ₐ[ℚ] ℚ) :
    (∀ j, PowerSeries.map (φ : MvPolynomial (Fin 2 × ℕ) ℚ →+* ℚ)
      (((additiveModule ℚ (MvPolynomial (Fin 2 × ℕ) ℚ) 1).universalPair ℚ π hq j).toFun 0) =
        PowerSeries.X) ↔ φ = phiT := by
  constructor
  · intro h
    apply MvPolynomial.algHom_ext
    rintro ⟨j, i⟩
    have := congrArg (PowerSeries.coeff (q ^ i)) (h j)
    rw [PowerSeries.coeff_map, coeff_universalPair_additive, Nat.log_pow (by omega : 1 < q),
      if_pos rfl, PowerSeries.coeff_X] at this
    simp only [AlgHom.coe_toRingHom] at this
    rw [this, phiT, MvPolynomial.aeval_X]
    simp only [Nat.pow_eq_one, show q ≠ 1 by omega, false_or]
  · rintro rfl j
    ext n
    rw [PowerSeries.coeff_map, coeff_universalPair_additive, PowerSeries.coeff_X]
    by_cases h : q ^ Nat.log q n = n
    · rw [if_pos h, phiT]
      simp only [AlgHom.coe_toRingHom, MvPolynomial.aeval_X, eq_one_iff_log_eq_zero h]
    · rw [if_neg h, map_zero, if_neg]
      rintro rfl
      exact h (one_isQPow q)

/-- For `f = X` and `B → L` injective, the torsion-free product is the curve `P` with
`P = f(γ) ⋆_π f(δ)` in `L⟦t⟧`. -/
theorem ramifiedMul_X_toFun {K B L : Type*} [CommRing K] [CommRing B] [CommRing L] [Algebra K L]
    {instBL : Algebra B L} (hinj : Function.Injective (algebraMap B L)) (π : K) (q : ℕ)
    {G : MvFormalGroup B 1} (γ δ : G.Curve) (P : PowerSeries B)
    (hP0 : PowerSeries.constantCoeff P = 0)
    (hP : PowerSeries.map (algebraMap B L) P = PowerSeries.ramifiedMul (algebraMap K L π) q
      (PowerSeries.map (algebraMap B L) (γ.toFun 0))
      (PowerSeries.map (algebraMap B L) (δ.toFun 0))) :
    (MvFormalGroup.Curve.ramifiedMul L (PowerSeries.X : PowerSeries K) π q γ δ).toFun 0 = P := by
  have h := logCurve_ramifiedMul (L := L) (PowerSeries.X : PowerSeries K) π q γ δ
    (⟨fun _ ↦ P, fun _ ↦ hP0⟩ : G.Curve) (by rw [logCurve_X', logCurve_X', logCurve_X']; exact hP)
  rw [logCurve_X', logCurve_X', logCurve_X', ← hP] at h
  exact PowerSeries.map_injective _ hinj h

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- If `φ₀` sends `(U, γ_C, γ_D)` to `(M, γ, δ)` and is the only map sending the pair to
`(γ, δ)`, then `γ ⋆_F δ = φ₀*(γ_C ⋆_F γ_D)`. -/
theorem ramifiedMulExt_toFun_of_unique {A K B : Type*} [CommRing A] [Field K] [Algebra A K]
    (π : A) {q : ℕ} (hq : 2 ≤ q) [CommRing B] [Algebra A B] (f : PowerSeries K)
    (U : MvFormalAModule A (MvPolynomial (Fin 2 × ℕ) A) 1) (M : MvFormalAModule A B 1)
    (γ δ : M.law.Curve) (φ₀ : MvPolynomial (Fin 2 × ℕ) A →ₐ[A] B)
    (hlaw : ∀ i, MvPowerSeries.map (φ₀ : MvPolynomial (Fin 2 × ℕ) A →+* B) (U.law.toFun i) =
      M.law.toFun i)
    (hγ : PowerSeries.map (φ₀ : MvPolynomial (Fin 2 × ℕ) A →+* B)
      ((U.universalPair K π hq 0).toFun 0) = γ.toFun 0)
    (hδ : PowerSeries.map (φ₀ : MvPolynomial (Fin 2 × ℕ) A →+* B)
      ((U.universalPair K π hq 1).toFun 0) = δ.toFun 0)
    (huniq : ∀ φ : MvPolynomial (Fin 2 × ℕ) A →ₐ[A] B,
      PowerSeries.map (φ : MvPolynomial (Fin 2 × ℕ) A →+* B)
        ((U.universalPair K π hq 0).toFun 0) = γ.toFun 0 →
      PowerSeries.map (φ : MvPolynomial (Fin 2 × ℕ) A →+* B)
        ((U.universalPair K π hq 1).toFun 0) = δ.toFun 0 → φ = φ₀) :
    (MvFormalAModule.ramifiedMulExt K π hq f U M γ δ).toFun 0 =
      PowerSeries.map (φ₀ : MvPolynomial (Fin 2 × ℕ) A →+* B)
        ((MvFormalGroup.Curve.ramifiedMul (MvPolynomial (Fin 2 × ℕ) K) f (algebraMap A K π) q
          (U.universalPair K π hq 0) (U.universalPair K π hq 1)).toFun 0) := by
  obtain ⟨φ, -, h0, h1, hε⟩ := Classical.epsilon_spec (p := fun ε : M.law.Curve ↦
    ∃ φ : MvPolynomial (Fin 2 × ℕ) A →ₐ[A] B,
      (∀ i, MvPowerSeries.map (φ : MvPolynomial (Fin 2 × ℕ) A →+* B) (U.law.toFun i) =
        M.law.toFun i) ∧
      PowerSeries.map (φ : MvPolynomial (Fin 2 × ℕ) A →+* B)
        ((U.universalPair K π hq 0).toFun 0) = γ.toFun 0 ∧
      PowerSeries.map (φ : MvPolynomial (Fin 2 × ℕ) A →+* B)
        ((U.universalPair K π hq 1).toFun 0) = δ.toFun 0 ∧
      PowerSeries.map (φ : MvPolynomial (Fin 2 × ℕ) A →+* B)
        ((MvFormalGroup.Curve.ramifiedMul (MvPolynomial (Fin 2 × ℕ) K) f (algebraMap A K π) q
          (U.universalPair K π hq 0) (U.universalPair K π hq 1)).toFun 0) = ε.toFun 0)
    ⟨⟨fun _ ↦ PowerSeries.map (φ₀ : MvPolynomial (Fin 2 × ℕ) A →+* B)
        ((MvFormalGroup.Curve.ramifiedMul (MvPolynomial (Fin 2 × ℕ) K) f (algebraMap A K π) q
          (U.universalPair K π hq 0) (U.universalPair K π hq 1)).toFun 0), fun _ ↦ by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, MvFormalGroup.Curve.constantCoeff_eq_zero,
        map_zero]⟩, φ₀, hlaw, hγ, hδ, rfl⟩
  rw [huniq φ h0 h1] at hε
  exact hε.symm

/-- Computation: on `G_a` over `ℚ` with `f = X` (and `U = G_a` over `ℚ[C; D]`), `t ⋆_F t = t`;
the map sending the universal pair to `(t, t)` is unique here. -/
theorem ramifiedMulExt_additive_X (π : ℚ) {q : ℕ} (hq : 2 ≤ q) :
    (MvFormalAModule.ramifiedMulExt ℚ π hq (PowerSeries.X : PowerSeries ℚ)
      (additiveModule ℚ (MvPolynomial (Fin 2 × ℕ) ℚ) 1) (additiveModule ℚ ℚ 1) tQ tQ).toFun 0 =
        PowerSeries.X := by
  have hex := (map_universalPair_eq_X_iff π hq phiT).mpr rfl
  have hmap : ∀ x : PowerSeries (MvPolynomial (Fin 2 × ℕ) ℚ),
      PowerSeries.map (MvPolynomial.map (algebraMap ℚ ℚ)) x = x := fun x ↦ by
    ext n
    rw [PowerSeries.coeff_map, Algebra.algebraMap_self, MvPolynomial.map_id]
  rw [ramifiedMulExt_toFun_of_unique π hq _ _ _ tQ tQ phiT (fun i ↦ by
      change MvPowerSeries.map _ (X (0, i) + X (1, i)) = X (0, i) + X (1, i)
      rw [map_add, map_X, map_X]) (hex 0) (hex 1) fun φ h0 h1 ↦
      (map_universalPair_eq_X_iff π hq φ).mp fun j ↦ by fin_cases j; exacts [h0, h1]]
  rw [ramifiedMul_X_toFun ?inj _ q _ _ (PowerSeries.ramifiedMul (algebraMap ℚ _ π) q
    (((additiveModule ℚ (MvPolynomial (Fin 2 × ℕ) ℚ) 1).universalPair ℚ π hq 0).toFun 0)
    (((additiveModule ℚ (MvPolynomial (Fin 2 × ℕ) ℚ) 1).universalPair ℚ π hq 1).toFun 0)) ?c0 ?hP]
  case inj =>
    rw [MvPolynomial.algebraMap_def, Algebra.algebraMap_self]
    exact MvPolynomial.map_injective _ (RingHom.injective _)
  case c0 =>
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.ramifiedMul,
      PowerSeries.coeff_mk]
    simp
  case hP =>
    rw [MvPolynomial.algebraMap_def, hmap, hmap, hmap]
    rfl
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.ramifiedMul, PowerSeries.coeff_mk,
    PowerSeries.coeff_X, coeff_universalPair_additive, coeff_universalPair_additive]
  by_cases h : q ^ Nat.log q n = n
  · rw [if_pos h, if_pos h, if_pos h]
    simp only [map_mul, map_pow, AlgHom.coe_toRingHom, AlgHom.commutes, phiT,
      MvPolynomial.aeval_X, eq_one_iff_log_eq_zero h]
    split_ifs with h0 <;> simp [h0]
  · rw [if_neg h, map_zero, if_neg]
    rintro rfl
    exact h (one_isQPow q)

/-- Agreement: on `G_a^m` over `ℚ`, `a · γ = aγ` (not the reparametrisation `γ(at)`). -/
theorem curveSMul_additive {m : ℕ} (a : ℚ) (γ : (additiveModule ℚ ℚ m).law.Curve) :
    ((additiveModule ℚ ℚ m).curveSMul a γ).toFun = a • γ.toFun := by
  funext i
  exact subst_smul_X _ i γ.toFun

/-- Characterisation: `1 · γ = γ` in every formal `A`-module. -/
theorem curveSMul_one {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {m : ℕ}
    (M : MvFormalAModule A B m) (γ : M.law.Curve) : M.curveSMul 1 γ = γ := by
  apply MvFormalGroup.Curve.ext
  funext i
  show (M.smul 1 i).subst γ.toFun = γ.toFun i
  rw [M.smul_one]
  exact subst_X_curve γ.toFun γ.constantCoeff_eq_zero i

section Padic

variable (p : ℕ) [Fact p.Prime]

/-- `f(0) = 0` for `f = Σ p⁻ⁱ X^{pⁱ}`. -/
theorem constantCoeff_hazewinkelLog :
    PowerSeries.constantCoeff (PadicInt.hazewinkelLog p) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PadicInt.hazewinkelLog,
    PowerSeries.coeff_mk, if_neg]
  simp

/-- The curve `t` in `F` over `ℤ_p`. -/
def tCurve : (PadicInt.hazewinkelLaw p).Curve := ⟨fun _ ↦ PowerSeries.X, fun _ ↦ by simp⟩

/-- `f(t) = f`. -/
theorem logCurve_t : (tCurve p).logCurve ℚ_[p] (PadicInt.hazewinkelLog p) =
    PadicInt.hazewinkelLog p := by
  simp [MvFormalGroup.Curve.logCurve, tCurve, PowerSeries.X_subst]

/-- `f(0) = 0` on curves. -/
theorem logCurve_zero : (0 : (PadicInt.hazewinkelLaw p).Curve).logCurve ℚ_[p]
    (PadicInt.hazewinkelLog p) = 0 := by
  rw [MvFormalGroup.Curve.logCurve, show PowerSeries.map (algebraMap ℤ_[p] ℚ_[p])
    ((0 : (PadicInt.hazewinkelLaw p).Curve).toFun 0) = 0 from map_zero _]
  exact PowerSeries.subst_zero_of_constantCoeff_zero (by simp [constantCoeff_hazewinkelLog])

/-- `f ⋆_p f = f` (`pⁱ · p⁻ⁱ · p⁻ⁱ = p⁻ⁱ`). -/
theorem ramifiedMul_hazewinkelLog : PowerSeries.ramifiedMul (p : ℚ_[p]) p
    (PadicInt.hazewinkelLog p) (PadicInt.hazewinkelLog p) = PadicInt.hazewinkelLog p := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  ext n
  simp only [PowerSeries.ramifiedMul, PadicInt.hazewinkelLog, PowerSeries.coeff_mk]
  split_ifs with h
  all_goals first | rfl | rw [← mul_pow, mul_inv_cancel₀ hp0, one_pow, one_mul]

/-- `0 ⋆_π y = 0`. -/
theorem ramifiedMul_zero_left {R : Type*} [CommRing R] (π : R) (q : ℕ) (y : PowerSeries R) :
    PowerSeries.ramifiedMul π q 0 y = 0 := by
  ext n
  simp [PowerSeries.ramifiedMul]

/-- Characterisation: `t` is the unit at itself, `f(t · t) = f(t)` (fails without the `pⁱ`). -/
theorem logCurve_pTypicalCurveMul_t :
    (PadicInt.pTypicalCurveMul p (tCurve p) (tCurve p)).logCurve ℚ_[p]
      (PadicInt.hazewinkelLog p) = PadicInt.hazewinkelLog p := by
  have h := logCurve_ramifiedMul (L := ℚ_[p]) (PadicInt.hazewinkelLog p) (p : ℚ_[p]) p
    (tCurve p) (tCurve p) (tCurve p) (by rw [logCurve_t]; exact (ramifiedMul_hazewinkelLog p).symm)
  rw [logCurve_t] at h
  exact h.trans (ramifiedMul_hazewinkelLog p)

/-- Characterisation: `f(0 · δ) = 0` (the product is not the sum `f⁻¹(f(γ) + f(δ))`). -/
theorem logCurve_pTypicalCurveMul_zero (δ : (PadicInt.hazewinkelLaw p).Curve) :
    (PadicInt.pTypicalCurveMul p 0 δ).logCurve ℚ_[p] (PadicInt.hazewinkelLog p) = 0 := by
  have h := logCurve_ramifiedMul (L := ℚ_[p]) (PadicInt.hazewinkelLog p) (p : ℚ_[p]) p 0 δ 0
    (by rw [logCurve_zero, ramifiedMul_zero_left])
  rw [logCurve_zero, ramifiedMul_zero_left] at h
  exact h

/-- Characterisation: `f(Λ_F(1)) = f(t)`, i.e. `Λ_F(1) = t`. -/
theorem logCurve_toPTypicalCurve_one :
    (PadicInt.toPTypicalCurve p 1).logCurve ℚ_[p] (PadicInt.hazewinkelLog p) =
      PadicInt.hazewinkelLog p := by
  have h : (tCurve p).logCurve ℚ_[p] (PadicInt.hazewinkelLog p) =
      algebraMap ℤ_[p] ℚ_[p] 1 • PadicInt.hazewinkelLog p := by
    rw [logCurve_t, map_one, one_smul]
  have hs := Classical.epsilon_spec (p := fun c : (PadicInt.hazewinkelLaw p).Curve ↦
    c.logCurve ℚ_[p] (PadicInt.hazewinkelLog p) =
      algebraMap ℤ_[p] ℚ_[p] 1 • PadicInt.hazewinkelLog p) ⟨tCurve p, h⟩
  exact hs.trans (by rw [map_one, one_smul])

/-- Characterisation: `f(Λ_F(0)) = 0`, i.e. `Λ_F(0) = 0`. -/
theorem logCurve_toPTypicalCurve_zero :
    (PadicInt.toPTypicalCurve p 0).logCurve ℚ_[p] (PadicInt.hazewinkelLog p) = 0 := by
  have h : (0 : (PadicInt.hazewinkelLaw p).Curve).logCurve ℚ_[p] (PadicInt.hazewinkelLog p) =
      algebraMap ℤ_[p] ℚ_[p] 0 • PadicInt.hazewinkelLog p := by
    rw [logCurve_zero, map_zero, zero_smul]
  have hs := Classical.epsilon_spec (p := fun c : (PadicInt.hazewinkelLaw p).Curve ↦
    c.logCurve ℚ_[p] (PadicInt.hazewinkelLog p) =
      algebraMap ℤ_[p] ℚ_[p] 0 • PadicInt.hazewinkelLog p) ⟨0, h⟩
  exact hs.trans (by rw [map_zero, zero_smul])

end Padic

/-- `v(0) = ∞`. -/
theorem order_zero (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] :
    (0 : WittVector p R).order = ⊤ := by
  simp [WittVector.order, WittVector.zero_coeff]

/-- `v(1) = 0` over a nonzero ring. -/
theorem order_one (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [Nontrivial R] :
    (1 : WittVector p R).order = 0 := by
  unfold WittVector.order
  refine le_antisymm ?_ zero_le
  refine (iInf₂_le 0 ?_).trans_eq Nat.cast_zero
  rw [WittVector.one_coeff_zero]
  exact one_ne_zero

/-- Computation: `v(p) = 1` in `W_{p^∞}(𝔽_p)` (`p = (0, 1, 0, …)`). -/
theorem order_p (p : ℕ) [Fact p.Prime] : (p : WittVector p (ZMod p)).order = 1 := by
  unfold WittVector.order
  refine le_antisymm ((iInf₂_le 1 ?_).trans_eq Nat.cast_one) (le_iInf₂ fun n hn ↦ ?_)
  · rw [WittVector.coeff_p_one]
    exact one_ne_zero
  · rw [WittVector.coeff_p] at hn
    split_ifs at hn with h
    · simp [h]
    · exact absurd rfl hn

/-- Agreement: on `𝕎 k`, `k` a perfect field of characteristic `p`, `v` is Mathlib's DVR
valuation `IsDiscreteValuationRing.addVal`. -/
theorem order_eq_addVal (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    [PerfectRing k p] (b : WittVector p k) :
    b.order = IsDiscreteValuationRing.addVal (WittVector p k) b := by
  by_cases hb : b = 0
  · subst hb
    rw [AddValuation.map_zero]
    exact order_zero p k
  obtain ⟨m, u, rfl⟩ := WittVector.exists_eq_pow_p_mul' b hb
  rw [IsDiscreteValuationRing.addVal_def _ u (WittVector.irreducible p) m (mul_comm _ _)]
  have hu : (u : WittVector p k).coeff 0 ≠ 0 := fun h ↦ by
    have := (u.isUnit.map (WittVector.constantCoeff (p := p) (R := k))).ne_zero
    exact this h
  unfold WittVector.order
  refine le_antisymm (iInf₂_le m ?_) (le_iInf₂ fun n hn ↦ ?_)
  · have h := WittVector.mul_pow_charP_coeff_succ (p := p) (u : WittVector p k) (m := 0) (n := m)
    rw [zero_add] at h
    rw [mul_comm, h]
    exact pow_ne_zero _ hu
  · by_contra h
    push Not at h
    exact hn (by
      rw [mul_comm]
      exact WittVector.mul_pow_charP_coeff_zero _ (by exact_mod_cast h))

end FormalAModule.CurvesSanity
