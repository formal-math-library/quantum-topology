import Canon.Lemmas.Published5.PathSystem
import Canon.Published5.PathSystem
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# The Hilbert space of open strings

An open string of a connection is a pair of paths with the same end: a path of the upper graph with
a vertical edge at its end, and a path of the lower graph. A longer path of the lower graph is
matched by moving the vertical edge to the end with the numbers of the connection.

## Main definitions

* `Published5.PathSystem.rewrite`: paths followed by an edge of the lower graph.
* `Published5.PathSystem.intertwiners`: the matrices between the long paths of two systems.
* `Published5.PathSystem.Space`: the Hilbert space of open strings.
* `Published5.PathSystem.toCLM`: the operators given by matrices between the paths.
* `Published5.Connection.leftMul`: the action of strings of the upper graph.
-/

open Filter Topology UniformSpace
open scoped ComplexOrder InnerProductSpace Matrix

noncomputable section

namespace Published5

namespace PathSystem

open PointedGraph

variable {L : PointedGraph}

/-- The paths of length `n` followed by an edge of `L` as combinations of the paths of length
`n + 1`. A path of `L` followed by an edge is a path again. A connection writes a vertical edge
followed by an edge of `L` as a combination of edges of `K` followed by a vertical edge. -/
def rewrite : ∀ (R : PathSystem L) (n : ℕ) (w : L.Vertex),
    Matrix (R.path (n + 1) w) (Prolong (R.path n) L.Edge w) ℂ
  | none, n, w => (1 : Matrix (Prolong (L.Path n) L.Edge w) (Prolong (L.Path n) L.Edge w) ℂ)
  | some ⟨K, α⟩, n, w => exchange (K.Path n) α.matrix w

theorem conjTranspose_mul_rewrite : ∀ (R : PathSystem L) (n : ℕ) (w : L.Vertex),
    (R.rewrite n w)ᴴ * R.rewrite n w = 1
  | none, _, _ => conjTranspose_one_submatrix_mul (Equiv.refl _) (Equiv.refl _)
  | some ⟨_, α⟩, _, w => conjTranspose_exchange_mul_exchange α.conjTranspose_mul_matrix w

theorem rewrite_mul_conjTranspose : ∀ (R : PathSystem L) (n : ℕ) (w : L.Vertex),
    R.rewrite n w * (R.rewrite n w)ᴴ = 1
  | none, _, _ => one_submatrix_mul_conjTranspose (Equiv.refl _) (Equiv.refl _)
  | some ⟨_, α⟩, _, w => exchange_mul_conjTranspose_exchange α.matrix_mul_conjTranspose w

variable (R R' : PathSystem L)

/-- The sequences of matrices between the paths of two systems that are, from some length on,
compatible with prolonging the paths by an edge of `L`. -/
def intertwiners : Submodule ℂ (∀ n w, Matrix (R'.path n w) (R.path n w) ℂ) where
  carrier := {T | ∀ᶠ n in atTop, ∀ w,
    T (n + 1) w * R.rewrite n w = R'.rewrite n w * amplify L.Edge (T n) w}
  add_mem' {S T} hS hT := by
    filter_upwards [hS, hT] with n h1 h2 w
    rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, Matrix.add_mul, h1, h2, amplify_add,
      Matrix.mul_add]
  zero_mem' := .of_forall fun n w => by
    rw [Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, Matrix.zero_mul, amplify_zero,
      Matrix.mul_zero]
  smul_mem' c T hT := by
    filter_upwards [hT] with n h w
    rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Matrix.smul_mul, h, amplify_smul,
      Matrix.mul_smul]

variable {R R'} {R'' : PathSystem L}

theorem intertwiners_succ {T : R.intertwiners R'} :
    ∀ᶠ n in atTop, ∀ w, T.1 (n + 1) w =
      R'.rewrite n w * amplify L.Edge (T.1 n) w * (R.rewrite n w)ᴴ := by
  filter_upwards [T.2] with n h w
  rw [← h, Matrix.mul_assoc, R.rewrite_mul_conjTranspose, Matrix.mul_one]

/-- The adjoint matrices. -/
def dagger (T : R.intertwiners R') : R'.intertwiners R := ⟨fun n w => (T.1 n w)ᴴ, by
  filter_upwards [intertwiners_succ (T := T)] with n h w
  rw [h, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    amplify_conjTranspose, Matrix.mul_assoc, Matrix.mul_assoc, R'.conjTranspose_mul_rewrite,
    Matrix.mul_one]⟩

/-- The products of matrices. -/
def comp (S : R'.intertwiners R'') (T : R.intertwiners R') : R.intertwiners R'' :=
  ⟨fun n w => S.1 n w * T.1 n w, by
    filter_upwards [S.2, T.2] with n h1 h2 w
    rw [Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, amplify_mul]⟩

variable (R) in
/-- The identity matrices. -/
def id : R.intertwiners R := ⟨fun n w => 1, .of_forall fun n w => by
  rw [Matrix.one_mul, amplify_one, Matrix.mul_one]⟩

variable (R : PathSystem L)

/-- The combinations of open strings. An open string of length `n` is a pair of a path `ρ` of the
system and a path `η` of `L`, both of length `n` and with the same end, so the combinations of open
strings are matrices. The pair `(ρ, η)` is identified with the sum of the pairs `(ρ σ, η σ)` over
the edges `σ` of `L`, where `ρ σ` is rewritten in paths of length `n + 1`. -/
def OpenStrings : Type := L.paths.intertwiners R

instance : AddCommGroup R.OpenStrings := (L.paths.intertwiners R).addCommGroup

instance : Module ℂ R.OpenStrings := (L.paths.intertwiners R).module

variable {R}

theorem exists_stringTrace_eq (x y : L.paths.intertwiners R) :
    ∃ c, ∀ᶠ n in atTop, stringTrace n (fun w => (x.1 n w)ᴴ * y.1 n w) = c := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (x.2.and y.2)
  exact ⟨_, eventually_atTop.2 ⟨N, fun n hn => stringTrace_eq_of_steps R.conjTranspose_mul_rewrite
    (fun n hn w => (Matrix.mul_one _).symm.trans ((hN n hn).1 w))
    (fun n hn w => (Matrix.mul_one _).symm.trans ((hN n hn).2 w)) hn⟩⟩

/-- The inner product `tr (x* y)` of two combinations of open strings. The trace is the same for all
large lengths. -/
def pairing (x y : L.paths.intertwiners R) : ℂ :=
  limUnder atTop fun n => stringTrace n fun w => (x.1 n w)ᴴ * y.1 n w

theorem pairing_eq (x y : L.paths.intertwiners R) :
    ∀ᶠ n in atTop, pairing x y = stringTrace n fun w => (x.1 n w)ᴴ * y.1 n w := by
  obtain ⟨c, hc⟩ := exists_stringTrace_eq x y
  filter_upwards [hc] with n hn
  exact (tendsto_const_nhds.congr' (hc.mono fun _ h => h.symm)).limUnder_eq.trans hn.symm

instance : PreInnerProductSpace.Core ℂ R.OpenStrings where
  inner := pairing
  conj_inner_symm x y := by
    obtain ⟨n, h1, h2⟩ := ((pairing_eq x y).and (pairing_eq y x)).exists
    rw [h1, h2, ← stringTrace_conjTranspose]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  re_inner_nonneg x := by
    obtain ⟨n, h⟩ := (pairing_eq x x).exists
    rw [h]
    exact (Complex.nonneg_iff.1
      (stringTrace_nonneg _ fun w => Matrix.posSemidef_conjTranspose_mul_self (x.1 n w))).1
  add_left x y z := by
    obtain ⟨n, h1, h2, h3⟩ := ((pairing_eq x z).and
      ((pairing_eq y z).and (pairing_eq (x + y) z))).exists
    rw [h1, h2, h3, ← map_add]
    exact congrArg _ (funext fun w => (congrArg (· * z.1 n w)
      (Matrix.conjTranspose_add (x.1 n w) (y.1 n w))).trans (Matrix.add_mul _ _ _))
  smul_left x y r := by
    obtain ⟨n, h1, h2⟩ := ((pairing_eq x y).and (pairing_eq (r • x) y)).exists
    rw [h1, h2, ← smul_eq_mul, ← map_smul]
    exact congrArg _ (funext fun w => (congrArg (· * y.1 n w)
      (Matrix.conjTranspose_smul r (x.1 n w))).trans (Matrix.smul_mul _ _ _))

instance : SeminormedAddCommGroup R.OpenStrings :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)

instance : InnerProductSpace ℂ R.OpenStrings := InnerProductSpace.ofCore _

variable (R) in
/-- The Hilbert space of the open strings of a connection, or of the strings of a graph: the
completion of their combinations for the inner product `tr (x* y)`. An open string is a pair of
paths with the same end, and the entries of the matrices of a combination are the coefficients of
these pairs.

See more: asaeda-haagerup-exotic-subfactors p.14
See more: asaeda-haagerup-exotic-subfactors p.15
See more: asaeda-haagerup-exotic-subfactors p.16
Convention: the inner product is the one used on p. 18; the weight printed on p. 16 is not kept when open strings are embedded into longer ones. -/
abbrev Space : Type := Completion R.OpenStrings

/-- The vector of a combination of open strings. -/
def vector (x : L.paths.intertwiners R) : R.Space := Completion.coe' (α := R.OpenStrings) x

theorem vector_add (x y : L.paths.intertwiners R) : vector (x + y) = vector x + vector y :=
  Completion.coe_add (α := R.OpenStrings) x y

theorem vector_smul (c : ℂ) (x : L.paths.intertwiners R) : vector (c • x) = c • vector x :=
  Completion.coe_smul (X := R.OpenStrings) c x

theorem inner_vector (x y : L.paths.intertwiners R) : ∀ᶠ n in atTop,
    ⟪vector x, vector y⟫_ℂ = stringTrace n fun w => (x.1 n w)ᴴ * y.1 n w :=
  (pairing_eq x y).mono fun _ h => (Completion.inner_coe (𝕜 := ℂ) (E := R.OpenStrings) x y).trans h

theorem norm_vector_sq (x : L.paths.intertwiners R) : ∀ᶠ n in atTop,
    ‖vector x‖ ^ 2 = (stringTrace n fun w => (x.1 n w)ᴴ * x.1 n w).re :=
  (inner_vector x x).mono fun n h => by
    rw [← h, inner_self_eq_norm_sq_to_K]
    norm_cast

/-- A continuous linear map is determined by its values on the open strings. -/
theorem ext_vector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : R.Space →L[ℂ] E}
    (h : ∀ x, f (vector x) = g (vector x)) : f = g :=
  ContinuousLinearMap.ext fun v =>
    Completion.induction_on v (isClosed_eq f.continuous g.continuous) h

variable {R' : PathSystem L}

/-- The product of matrices between the paths with combinations of open strings. -/
def mulLeft (T : R.intertwiners R') : R.OpenStrings →ₗ[ℂ] R'.OpenStrings where
  toFun x := comp T x
  map_add' x y := Subtype.ext <| funext fun n => funext fun w =>
    Matrix.mul_add (T.1 n w) (x.1 n w) (y.1 n w)
  map_smul' c x := Subtype.ext <| funext fun n => funext fun w =>
    Matrix.mul_smul (T.1 n w) c (x.1 n w)

theorem exists_norm_mulLeft_le (T : R.intertwiners R') : ∃ C, ∀ x, ‖mulLeft T x‖ ≤ C * ‖x‖ := by
  obtain ⟨C, hC⟩ := exists_bound_of_steps R.conjTranspose_mul_rewrite R.rewrite_mul_conjTranspose
    R'.conjTranspose_mul_rewrite (intertwiners_succ (T := T))
  refine ⟨√(max C 0), fun x => ?_⟩
  obtain ⟨n, ⟨B, hB⟩, h1, h2⟩ := (hC.and ((norm_vector_sq (R := R) x).and
    (norm_vector_sq (R := R') (comp T x)))).exists
  rw [← Completion.norm_coe, ← Completion.norm_coe x]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (le_max_right _ _)]
  exact (h2.trans_le (re_stringTrace_mul_le n hB (x.1 n))).trans <|
    (congrArg (C * ·) h1.symm).trans_le
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))

theorem completion_mulLeft_vector (T : R.intertwiners R') (x : L.paths.intertwiners R) :
    ((mulLeft T).mkContinuousOfExistsBound (exists_norm_mulLeft_le T)).completion (vector x) =
      vector (comp T x) :=
  ContinuousLinearMap.completion_apply_coe _ _

/-- The bounded operator of multiplication by matrices between the paths. -/
def toCLM : R.intertwiners R' →ₗ[ℂ] (R.Space →L[ℂ] R'.Space) where
  toFun T := ((mulLeft T).mkContinuousOfExistsBound (exists_norm_mulLeft_le T)).completion
  map_add' S T := ext_vector fun x => by
    rw [add_apply, completion_mulLeft_vector, completion_mulLeft_vector, completion_mulLeft_vector,
      ← vector_add]
    exact congrArg vector (Subtype.ext (funext fun n => funext fun w =>
      Matrix.add_mul (S.1 n w) (T.1 n w) (x.1 n w)))
  map_smul' c T := ext_vector fun x => by
    rw [RingHom.id_apply, smul_apply, completion_mulLeft_vector, completion_mulLeft_vector,
      ← vector_smul]
    exact congrArg vector (Subtype.ext (funext fun n => funext fun w =>
      Matrix.smul_mul c (T.1 n w) (x.1 n w)))

theorem toCLM_vector (T : R.intertwiners R') (x : L.paths.intertwiners R) :
    toCLM T (vector x) = vector (comp T x) :=
  completion_mulLeft_vector T x

end PathSystem

/-- Strings of `K` act from the left on the paths of `K` that end with a vertical edge: they change
the part of the path that lies in `K`. -/
def Connection.leftMul {K L : PointedGraph} (α : Connection K L)
    (a : K.paths.intertwiners K.paths) : α.paths.intertwiners α.paths :=
  ⟨fun n => amplify α.Edge (a.1 n), a.2.mono fun n h w => by
    have h1 : a.1 (n + 1) = amplify K.Edge (a.1 n) :=
      funext fun v => (Matrix.mul_one _).symm.trans ((h v).trans (Matrix.one_mul _))
    simp only [h1]
    exact amplify_amplify_mul_exchange (a.1 n) w⟩

end Published5
