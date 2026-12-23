import Canon.Other.Proofs.Lemmas.Subfactor.FiniteSystem.Moments
import Canon.Other.Proofs.Lemmas.Subfactor.TracialCarrier.Basic
import Canon.Other.Proofs.Subfactor.L2
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Completions of systems of finite-dimensional algebras

An increasing sequence of finite-dimensional ⋆-algebras with a compatible faithful trace has a
completion, a finite von Neumann algebra containing all of them densely in the norm of the trace,
with trace-preserving expectations back onto each of them.

## Main definitions

* `Canon.FiniteSystem`: the data.
* `Canon.FiniteSystem.Carrier`, `of`, `expect`: the completion, the embeddings, the expectations.

## Main results

* `Canon.FiniteSystem.tendsto_toL2_expect`
-/

noncomputable section

open scoped ComplexOrder InnerProductSpace ComplexConjugate
open Filter Topology

universe u

namespace Canon

/-- An increasing sequence of finite-dimensional ⋆-algebras with a compatible faithful trace. -/
structure FiniteSystem : Type (u + 1) where
  /-- The algebras. -/
  alg : ℕ → Type u
  [instRing : ∀ n, Ring (alg n)]
  [instAlgebra : ∀ n, Algebra ℂ (alg n)]
  [instStarRing : ∀ n, StarRing (alg n)]
  [instStarModule : ∀ n, StarModule ℂ (alg n)]
  [instFiniteDimensional : ∀ n, FiniteDimensional ℂ (alg n)]
  /-- The inclusions. -/
  incl : ∀ n, alg n →⋆ₐ[ℂ] alg (n + 1)
  /-- The traces. -/
  levelTr : ∀ n, alg n →ₗ[ℂ] ℂ
  levelTr_one : ∀ n, levelTr n 1 = 1
  levelTr_mul_comm : ∀ n a b, levelTr n (a * b) = levelTr n (b * a)
  levelTr_pos : ∀ n a, a ≠ 0 → 0 < levelTr n (star a * a)
  levelTr_incl : ∀ n a, levelTr (n + 1) (incl n a) = levelTr n a

namespace FiniteSystem

variable (S : FiniteSystem.{u})

instance (n : ℕ) : Ring (S.alg n) := S.instRing n
instance (n : ℕ) : Algebra ℂ (S.alg n) := S.instAlgebra n
instance (n : ℕ) : StarRing (S.alg n) := S.instStarRing n
instance (n : ℕ) : StarModule ℂ (S.alg n) := S.instStarModule n
instance (n : ℕ) : FiniteDimensional ℂ (S.alg n) := S.instFiniteDimensional n

/-- The functional of one algebra is positive. -/
theorem levelTr_star_mul_self_nonneg (n : ℕ) (a : S.alg n) : 0 ≤ S.levelTr n (star a * a) := by
  rcases eq_or_ne a 0 with rfl | h
  · simp
  · exact (S.levelTr_pos n a h).le

/-- The functional of one algebra as a positive trace. -/
def levelTrace (n : ℕ) : PositiveTrace (S.alg n) :=
  ⟨S.levelTr n, S.levelTr_mul_comm n, S.levelTr_star_mul_self_nonneg n⟩

/-- The inclusion of one algebra in a later one. -/
def inclLE {m : ℕ} : ∀ {n : ℕ}, m ≤ n → (S.alg m →⋆ₐ[ℂ] S.alg n) :=
  Nat.leRec (StarAlgHom.id ℂ _) fun k _ f => (S.incl k).comp f

@[simp]
theorem inclLE_self (m : ℕ) : S.inclLE le_rfl = StarAlgHom.id ℂ (S.alg m) := by
  simp [inclLE]

theorem inclLE_succ {m n : ℕ} (h : m ≤ n) :
    S.inclLE (h.trans n.le_succ) = (S.incl n).comp (S.inclLE h) := by
  simp only [inclLE]; rw [Nat.leRec_succ (h1 := h)]

theorem levelTr_inclLE {m n : ℕ} (h : m ≤ n) (x : S.alg m) : S.levelTr n (S.inclLE h
    x) = S.levelTr m x := by
  induction h with
  | refl => simp
  | step h ih => rw [S.inclLE_succ h, StarAlgHom.comp_apply, S.levelTr_incl, ih]

theorem inclLE_trans {l m n : ℕ} (h : l ≤ m) (h' : m ≤ n) :
    (S.inclLE h').comp (S.inclLE h) = S.inclLE (h.trans h') := by
  induction h' with
  | refl => rw [S.inclLE_self, StarAlgHom.id_comp]
  | step h' ih => rw [S.inclLE_succ h', S.inclLE_succ (h.trans h'), StarAlgHom.comp_assoc, ih]

instance : DirectedSystem S.alg (fun _ _ h => S.inclLE h) where
  map_self _ x := by rw [S.inclLE_self]; rfl
  map_map _ _ _ h h' x := by rw [← S.inclLE_trans h h']; rfl

/-- The algebraic union of the system. -/
abbrev Union : Type u :=
  DirectLimit S.alg (fun _ _ h => S.inclLE h)

/-- The inclusion of one algebra in the union. -/
def toUnion (n : ℕ) : S.alg n →⋆ₐ[ℂ] S.Union where
  __ := DirectLimit.Algebra.of S.alg (fun _ _ h => S.inclLE h) n
  map_star' x := (DirectLimit.star_def n x).symm

theorem toUnion_inclLE {m n : ℕ} (h : m ≤ n) (x : S.alg m) :
    S.toUnion n (S.inclLE h x) = S.toUnion m x :=
  DirectLimit.Algebra.of_f (f := fun _ _ h => S.inclLE h) h x

theorem toUnion_incl (n : ℕ) (x : S.alg n) :
    S.toUnion (n + 1) (S.incl n x) = S.toUnion n x := by
  conv_rhs => rw [← S.toUnion_inclLE n.le_succ x]
  rw [S.inclLE_succ le_rfl, S.inclLE_self, StarAlgHom.comp_id]

theorem exists_toUnion (x : S.Union) : ∃ n X, S.toUnion n X = x := by
  induction x using DirectLimit.induction with
  | _ n X => exact ⟨n, X, rfl⟩

/-- Two elements of the union come from a common algebra. -/
theorem exists_toUnion₂ (x y : S.Union) :
    ∃ n X Y, S.toUnion n X = x ∧ S.toUnion n Y = y := by
  obtain ⟨m, X, rfl⟩ := S.exists_toUnion x
  obtain ⟨n, Y, rfl⟩ := S.exists_toUnion y
  exact ⟨max m n, S.inclLE (le_max_left m n) X, S.inclLE (le_max_right m n) Y,
    S.toUnion_inclLE _ X, S.toUnion_inclLE _ Y⟩

/-- The trace on the union. -/
def unionTr : S.Union →ₗ[ℂ] ℂ :=
  DirectLimit.Module.lift ℂ ℕ S.alg (fun _ _ h => S.inclLE h) S.levelTr
    fun _ _ h x => S.levelTr_inclLE h x

theorem unionTr_toUnion (n : ℕ) (x : S.alg n) : S.unionTr (S.toUnion n x) = S.levelTr n x :=
  rfl

/-- The trace on the union as a positive trace. -/
def unionTrace : PositiveTrace S.Union where
  toLinearMap := S.unionTr
  tracial x y := by
    obtain ⟨n, X, Y, rfl, rfl⟩ := S.exists_toUnion₂ x y
    rw [← map_mul, ← map_mul, S.unionTr_toUnion, S.unionTr_toUnion, S.levelTr_mul_comm]
  nonneg x := by
    obtain ⟨n, X, rfl⟩ := S.exists_toUnion x
    rw [← map_star, ← map_mul, S.unionTr_toUnion]
    exact S.levelTr_star_mul_self_nonneg n X

/-- Left multiplication by an element of one algebra is bounded by its moments there. -/
theorem re_star_mul_le_of_moments {n : ℕ} {a : S.alg n} {r c : ℝ} (hr : 0 ≤ r)
    (h : ∀ j : ℕ, (S.levelTr n
      (star ((star a * a) ^ 2 ^ j) * (star a * a) ^ 2 ^ j)).re ≤ c * r ^ 2 ^ (j + 1))
    (z : S.Union) :
    (S.unionTr (star (S.toUnion n a * z) * (S.toUnion n a * z))).re ≤
      r * (S.unionTr (star z * z)).re :=
  S.unionTrace.re_star_mul_le_of_moments hr (fun j => by
    simp only [← map_star, ← map_mul, ← map_pow]
    exact h j) z

/-- The trace on the union as a bounded tracial state. -/
def state : BoundedTracialState S.Union where
  toLinearMap := S.unionTr
  map_one' := by rw [← map_one (S.toUnion 0), S.unionTr_toUnion, S.levelTr_one]
  tracial := S.unionTrace.tracial
  map_star := S.unionTrace.map_star
  nonneg := S.unionTrace.nonneg
  bounded x := by
    obtain ⟨n, a, rfl⟩ := S.exists_toUnion x
    obtain ⟨r, c, hr, h⟩ := (S.levelTrace n).exists_moment_bound a
    exact ⟨r, S.re_star_mul_le_of_moments hr h⟩

/-- The completion of the system. -/
def Carrier : Type u :=
  S.state.Carrier

instance : CStarAlgebra S.Carrier :=
  inferInstanceAs (CStarAlgebra S.state.Carrier)

instance : FiniteVonNeumannAlgebra S.Carrier :=
  inferInstanceAs (FiniteVonNeumannAlgebra S.state.Carrier)

/-- An element of the completion as an operator. -/
def toOp : S.Carrier →⋆ₐ[ℂ] (S.state.Space →L[ℂ] S.state.Space) :=
  S.state.toOp

theorem toOp_mem (x : S.Carrier) : S.toOp x ∈ S.state.factor :=
  S.state.toOp_mem x

theorem toOp_injective : Function.Injective S.toOp :=
  S.state.toOp_injective

open FiniteVonNeumannAlgebra

/-- The embedding of one algebra in the completion. -/
def of (n : ℕ) : S.alg n →⋆ₐ[ℂ] S.Carrier :=
  S.state.of.comp (S.toUnion n)

theorem toOp_of (n : ℕ) (a : S.alg n) : S.toOp (S.of n a) = S.state.lmul (S.toUnion n a) := rfl

theorem of_incl (n : ℕ) (a : S.alg n) : S.of (n + 1) (S.incl n a) = S.of n a :=
  S.toOp_injective (by rw [toOp_of, toOp_of, S.toUnion_incl])

theorem of_inclLE {m n : ℕ} (h : m ≤ n) (a : S.alg m) : S.of n (S.inclLE h a) = S.of m a :=
  S.toOp_injective (by rw [toOp_of, toOp_of, S.toUnion_inclLE])

@[simp]
theorem tr_of (n : ℕ) (a : S.alg n) : tr (S.of n a) = S.levelTr n a := by
  exact (S.state.tr_of (S.toUnion n a)).trans (S.unionTr_toUnion n a)

theorem of_injective (n : ℕ) : Function.Injective (S.of n) :=
  (injective_iff_map_eq_zero (S.of n)).2 fun a ha => by
    by_contra hne
    have := S.levelTr_pos n a hne
    rw [← S.tr_of n, map_mul, ha, mul_zero, map_zero] at this
    exact lt_irrefl _ this

/-- The distance of the trace is that of the vectors in the space of the state. -/
theorem norm_toL2_eq (x : S.Carrier) : ‖toL2 x‖ = ‖S.toOp x (S.state.vec 1)‖ :=
  S.state.norm_toL2_eq x

/-- The union is dense in the completion. -/
theorem exists_near (x : S.Carrier) {ε : ℝ} (hε : 0 < ε) :
    ∃ n a, ‖toL2 (x - S.of n a)‖ < ε := by
  obtain ⟨v, hv⟩ := S.state.exists_near x hε
  obtain ⟨n, a, rfl⟩ := S.exists_toUnion v
  exact ⟨n, a, hv⟩

/-- An element of the completion is determined by its traces against the union. -/
theorem ext_tr {x y : S.Carrier}
    (h : ∀ n a, tr (S.of n a * x) = tr (S.of n a * y)) : x = y :=
  S.state.ext_tr fun v => by
    obtain ⟨n, a, rfl⟩ := S.exists_toUnion v
    exact h n a

/-- The functional `z ↦ tr (z y)` on one algebra determines `y`. -/
theorem traceForm_injective (n : ℕ) :
    Function.Injective ((LinearMap.mul ℂ (S.alg n)).flip.compr₂ (S.levelTr n)) :=
  (injective_iff_map_eq_zero _).2 fun y hy => by
    by_contra hne
    have h := LinearMap.congr_fun hy (star y)
    simp only [LinearMap.compr₂_apply, LinearMap.flip_apply, LinearMap.mul_apply',
      LinearMap.zero_apply] at h
    exact (S.levelTr_pos n y hne).ne' h

/-- One algebra is its own dual under the trace. -/
def dualEquiv (n : ℕ) : S.alg n ≃ₗ[ℂ] Module.Dual ℂ (S.alg n) :=
  LinearEquiv.ofInjectiveOfFinrankEq _ (S.traceForm_injective n)
    Subspace.dual_finrank_eq.symm

/-- The trace-preserving expectation onto one algebra. -/
def expect (n : ℕ) : S.Carrier →ₗ[ℂ] S.alg n :=
  (S.dualEquiv n).symm.toLinearMap ∘ₗ
    (((LinearMap.mul ℂ S.Carrier).flip.compr₂ tr).compl₂ (S.of n).toAlgHom.toLinearMap)

theorem tr_mul_expect (n : ℕ) (z : S.alg n) (x : S.Carrier) :
    S.levelTr n (z * S.expect n x) = tr (S.of n z * x) :=
  LinearMap.congr_fun ((S.dualEquiv n).apply_symm_apply
    ((((LinearMap.mul ℂ S.Carrier).flip.compr₂ tr).compl₂
      (S.of n).toAlgHom.toLinearMap) x)) z

theorem expect_eq_of_forall {n : ℕ} {x : S.Carrier} {y : S.alg n}
    (h : ∀ z, S.levelTr n (z * y) = tr (S.of n z * x)) : S.expect n x = y :=
  S.traceForm_injective n (LinearMap.ext fun z => by
    simpa using (S.tr_mul_expect n z x).trans (h z).symm)

@[simp]
theorem expect_of (n : ℕ) (a : S.alg n) : S.expect n (S.of n a) = a :=
  S.expect_eq_of_forall fun z => by rw [← map_mul, S.tr_of]

theorem expect_mul_left (n : ℕ) (a : S.alg n) (x : S.Carrier) :
    S.expect n (S.of n a * x) = a * S.expect n x :=
  S.expect_eq_of_forall fun z => by
    rw [← mul_assoc, S.tr_mul_expect, map_mul (S.of n), mul_assoc]

theorem expect_mul_right (n : ℕ) (a : S.alg n) (x : S.Carrier) :
    S.expect n (x * S.of n a) = S.expect n x * a :=
  S.expect_eq_of_forall fun z => by
    rw [← mul_assoc, S.levelTr_mul_comm, ← mul_assoc, S.tr_mul_expect, map_mul (S.of n),
      FiniteVonNeumannAlgebra.tr_mul_comm (S.of n z) (x * S.of n a), mul_assoc x,
      FiniteVonNeumannAlgebra.tr_mul_comm x]

theorem expect_star (n : ℕ) (x : S.Carrier) : S.expect n (star x) = star (S.expect n x) :=
  S.expect_eq_of_forall fun z => by
    rw [S.levelTr_mul_comm, show star (S.expect n x) * z = star (star z * S.expect n x) by
      rw [star_mul, star_star], show S.levelTr n (star (star z * S.expect n x)) = _ from
      (S.levelTrace n).map_star _]
    show conj (S.levelTr n (star z * S.expect n x)) = _
    rw [S.tr_mul_expect, ← tr_star, star_mul, map_star, star_star,
      FiniteVonNeumannAlgebra.tr_mul_comm]

theorem inner_of_sub_expect (n : ℕ) (a : S.alg n) (x : S.Carrier) :
    ⟪toL2 (S.of n a), toL2 (x - S.of n (S.expect n x))⟫_ℂ = 0 := by
  rw [inner_toL2, ← map_star, mul_sub, map_sub, ← map_mul, S.tr_of, ← S.tr_mul_expect, sub_self]

theorem norm_toL2_sub_expect_le (n : ℕ) (a : S.alg n) (x : S.Carrier) :
    ‖toL2 (x - S.of n (S.expect n x))‖ ≤ ‖toL2 (x - S.of n a)‖ := by
  have h := S.inner_of_sub_expect n (S.expect n x - a) x
  have h1 : toL2 (x - S.of n a) =
      toL2 (x - S.of n (S.expect n x)) + toL2 (S.of n (S.expect n x - a)) := by
    rw [← map_add, map_sub (S.of n), sub_add_sub_cancel]
  rw [h1]
  have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (inner_eq_zero_symm.1 h)
  nlinarith [norm_nonneg (toL2 (x - S.of n (S.expect n x))),
    norm_nonneg (toL2 (x - S.of n (S.expect n x)) + toL2 (S.of n (S.expect n x - a))),
    mul_self_nonneg ‖toL2 (S.of n (S.expect n x - a))‖]

/-- The expectations tend to the element in the norm of the trace. -/
theorem tendsto_toL2_expect (x : S.Carrier) :
    Tendsto (fun n => toL2 (S.of n (S.expect n x))) atTop (𝓝 (toL2 x)) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨m, a, ha⟩ := S.exists_near x hε
  refine ⟨m, fun n hn => ?_⟩
  rw [dist_comm, dist_eq_norm, ← map_sub]
  refine (S.norm_toL2_sub_expect_le n (S.inclLE hn a) x).trans_lt ?_
  rwa [S.of_inclLE]

theorem norm_toL2_of_expect_le (n : ℕ) (x : S.Carrier) :
    ‖toL2 (S.of n (S.expect n x))‖ ≤ ‖toL2 x‖ := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    (S.inner_of_sub_expect n (S.expect n x) x)
  rw [← map_add, add_sub_cancel] at h
  nlinarith [norm_nonneg (toL2 (S.of n (S.expect n x))), norm_nonneg (toL2 x),
    mul_self_nonneg ‖toL2 (x - S.of n (S.expect n x))‖]

/-- A bound on the moments of an element of one algebra bounds it in the completion. -/
theorem norm_of_le_of_moments {n : ℕ} {a : S.alg n} {r c : ℝ} (hr : 0 ≤ r)
    (h : ∀ j : ℕ, (S.levelTr n
      (star ((star a * a) ^ 2 ^ j) * (star a * a) ^ 2 ^ j)).re ≤ c * r ^ 2 ^ (j + 1)) :
    ‖S.of n a‖ ≤ Real.sqrt r := by
  show ‖S.toOp (S.of n a)‖ ≤ _
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg r) fun ξ => ?_
  refine S.state.denseRange_vec.induction_on ξ ?_ fun z => ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · rw [toOp_of, S.state.lmul_vec]
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt hr, ← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← inner_self_eq_norm_sq (𝕜 := ℂ), S.state.inner_vec, S.state.inner_vec]
    exact S.re_star_mul_le_of_moments hr h z

/-- The expectation does not increase the norm. -/
theorem norm_of_expect_le (n : ℕ) (x : S.Carrier) : ‖S.of n (S.expect n x)‖ ≤ ‖x‖ := by
  set y := S.expect n x with hy
  have hmul : ∀ (u : S.Carrier) (z : S.alg n),
      ‖toL2 (S.of n (S.expect n u * z))‖ ≤ ‖u‖ * ‖toL2 (S.of n z)‖ := fun u z => by
    rw [← S.expect_mul_right]
    exact (S.norm_toL2_of_expect_le n _).trans (norm_toL2_mul_le _ _)
  have hk : ∀ k : ℕ, ‖toL2 (S.of n ((star y * y) ^ k))‖ ≤ (‖x‖ ^ 2) ^ k := fun k => by
    induction k with
    | zero =>
      rw [pow_zero, pow_zero, map_one, norm_toL2, twoNorm, star_one, one_mul,
        FiniteVonNeumannAlgebra.tr_one]
      simp
    | succ k ih =>
      have hs : star y = S.expect n (star x) := (S.expect_star n x).symm
      rw [pow_succ', mul_assoc, hs]
      rw [hs] at ih
      refine (hmul (star x) _).trans ?_
      rw [norm_star, pow_succ' (‖x‖ ^ 2), sq ‖x‖, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((hmul x _).trans ?_) (norm_nonneg _)
      rw [← sq]
      exact mul_le_mul_of_nonneg_left ih (norm_nonneg _)
  have h := S.norm_of_le_of_moments (n := n) (a := y) (r := ‖x‖ ^ 2) (c := 1) (sq_nonneg _)
    fun j => by
      rw [one_mul, ← S.tr_of, map_mul, map_star (S.of n), ← norm_toL2_sq, pow_succ 2 j,
        pow_mul (‖x‖ ^ 2)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hk _) 2
  rwa [Real.sqrt_sq (norm_nonneg x)] at h

end FiniteSystem

end Canon

end
