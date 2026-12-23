import Canon.Other.Proofs.Lemmas.Subfactor.TracialCompletion
import Canon.Other.Proofs.Subfactor.L2

/-!
# The carrier of a bounded tracial state

The von Neumann algebra of a bounded tracial state, as a type with the structure of a finite von
Neumann algebra. The ⋆-algebra maps into it with the given trace and with dense image in the norm
of the trace.

## Main definitions

* `Canon.BoundedTracialState.Carrier`: the algebra.
* `Canon.BoundedTracialState.of`: the map into it.

## Main results

* `Canon.BoundedTracialState.tr_of`, `denseRange_toL2_of`.
-/

noncomputable section

open Filter Topology
open scoped ComplexOrder InnerProductSpace

universe u

namespace Canon.BoundedTracialState

open FiniteVonNeumannAlgebra

variable {A : Type u} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  (φ : BoundedTracialState A)

/-- If vectors of elements tend to that of an operator of the algebra, the vectors of their stars
tend to that of its adjoint. -/
theorem tendsto_vec_star {T : φ.Space →L[ℂ] φ.Space} (hT : T ∈ φ.factor) {a : ℕ → A}
    (ha : Tendsto (fun n => φ.vec (a n)) atTop (𝓝 (T (φ.vec 1)))) :
    Tendsto (fun n => φ.vec (star (a n))) atTop (𝓝 (star T (φ.vec 1))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at ha ⊢
  refine ha.congr fun n => ?_
  have hS : T - φ.lmul (a n) ∈ φ.factor := sub_mem hT (φ.lmul_mem_factor (a n))
  have h1 : (T - φ.lmul (a n)) (φ.vec 1) = T (φ.vec 1) - φ.vec (a n) := by
    rw [sub_apply, φ.lmul_vec, mul_one]
  have h2 : star (T - φ.lmul (a n)) (φ.vec 1) = star T (φ.vec 1) - φ.vec (star (a n)) := by
    rw [star_sub, ← StarHomClass.map_star, sub_apply, φ.lmul_vec, mul_one]
  rw [norm_sub_rev, norm_sub_rev (φ.vec (star (a n))), ← h1, ← h2,
    ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ),
    ← inner_self_eq_norm_sq (𝕜 := ℂ), φ.inner_star_apply hS hS]

/-- Every vector is a limit of vectors of elements. -/
theorem exists_tendsto_vec (ξ : φ.Space) :
    ∃ a : ℕ → A, Tendsto (fun n => φ.vec (a n)) atTop (𝓝 ξ) := by
  obtain ⟨b, hb, hlim⟩ := mem_closure_iff_seq_limit.1 (φ.denseRange_vec ξ)
  choose a ha using hb
  exact ⟨a, by simpa only [ha] using hlim⟩

/-- An operator commuting with the left multiplications commutes with the whole algebra. -/
theorem commute_of_commute_lmul {T : φ.Space →L[ℂ] φ.Space} (hT : T ∈ φ.factor)
    {S : φ.Space →L[ℂ] φ.Space} (hS : ∀ a, Commute (φ.lmul a) S) : Commute T S := by
  obtain ⟨a, ha⟩ := φ.exists_tendsto_vec (T (φ.vec 1))
  have key : ∀ {R : φ.Space →L[ℂ] φ.Space}, R ∈ φ.factor → ∀ {e : ℕ → A} (b : A),
      Tendsto (fun n => φ.vec (e n)) atTop (𝓝 (R (φ.vec 1))) →
      Tendsto (fun n => φ.lmul (e n) (φ.vec b)) atTop (𝓝 (R (φ.vec b))) := fun hR e b he => by
    rw [φ.apply_vec hR b]
    refine ((φ.rmul b).continuous.tendsto _).comp he |>.congr fun n => ?_
    simp [φ.rmul_vec, φ.lmul_vec]
  refine φ.ext_vec fun b => sub_eq_zero.1 (φ.eq_zero_of_forall_inner_vec fun c => ?_)
  rw [inner_sub_right, sub_eq_zero]
  simp only [mul_apply_eq_comp]
  refine tendsto_nhds_unique ?_ ((tendsto_const_nhds (x := φ.vec c)).inner (𝕜 := ℂ)
    ((S.continuous.tendsto _).comp (key hT b ha)))
  have h := key (star_mem (s := φ.factor) hT) c (φ.tendsto_vec_star hT ha)
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
  refine (h.inner tendsto_const_nhds).congr fun n => ?_
  rw [StarHomClass.map_star, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]
  exact congrArg (fun R : φ.Space →L[ℂ] φ.Space => ⟪φ.vec c, R (φ.vec b)⟫_ℂ) (hS (a n))

/-- The finite von Neumann algebra of the state. -/
def Carrier : Type u :=
  φ.factor.toStarSubalgebra

instance : CStarAlgebra φ.Carrier :=
  inferInstanceAs (CStarAlgebra φ.factor.toStarSubalgebra)

instance : FiniteVonNeumannAlgebra φ.Carrier :=
  φ.isTracialVector.finiteVonNeumannAlgebra

/-- An element of the algebra as an operator. -/
def toOp : φ.Carrier →⋆ₐ[ℂ] (φ.Space →L[ℂ] φ.Space) :=
  φ.factor.toStarSubalgebra.subtype

/-- The operators of elements lie in the von Neumann algebra. -/
theorem toOp_mem (x : φ.Carrier) : φ.toOp x ∈ φ.factor :=
  x.2

/-- An element is determined by its operator. -/
theorem toOp_injective : Function.Injective φ.toOp := fun _ _ h => Subtype.ext h

/-- The element with a given operator. -/
def ofOp {T : φ.Space →L[ℂ] φ.Space} (hT : T ∈ φ.factor) : φ.Carrier :=
  ⟨T, hT⟩

/-- The operator of the element with a given operator. -/
@[simp]
theorem toOp_ofOp {T : φ.Space →L[ℂ] φ.Space} (hT : T ∈ φ.factor) : φ.toOp (φ.ofOp hT) = T :=
  rfl

/-- The ⋆-algebra maps into the carrier. -/
def of : A →⋆ₐ[ℂ] φ.Carrier :=
  φ.lmul.codRestrict φ.factor.toStarSubalgebra fun a => φ.lmul_mem_factor a

/-- The operator of an element of the ⋆-algebra is left multiplication by it. -/
theorem toOp_of (a : A) : φ.toOp (φ.of a) = φ.lmul a :=
  rfl

/-- The trace is the functional of the vector of `1`. -/
theorem tr_eq (x : φ.Carrier) : tr x = ⟪φ.vec 1, φ.toOp x (φ.vec 1)⟫_ℂ :=
  rfl

/-- The trace extends the state. -/
@[simp]
theorem tr_of (a : A) : tr (φ.of a) = φ.toLinearMap a := by
  rw [tr_eq, toOp_of, φ.lmul_vec, mul_one, φ.inner_vec_one]

/-- The map into the carrier is injective if the state is faithful. -/
theorem of_injective (h : ∀ a, φ.toLinearMap (star a * a) = 0 → a = 0) :
    Function.Injective φ.of :=
  (injective_iff_map_eq_zero φ.of).2 fun a ha => h a (by
    rw [← φ.tr_of, map_mul, ha, mul_zero, map_zero])

/-- The norm of the trace is the norm of the vectors. -/
theorem norm_toL2_eq (x : φ.Carrier) : ‖toL2 x‖ = ‖φ.toOp x (φ.vec 1)‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_toL2_sq, tr_eq, map_mul,
    StarHomClass.map_star, IsSeparatingTracialVector.inner_star_mul_self, Complex.ofReal_re]

/-- Convergence in the norm of the trace is convergence of vectors. -/
theorem tendsto_toL2_of_iff {a : ℕ → A} {x : φ.Carrier} :
    Tendsto (fun n => toL2 (φ.of (a n))) atTop (𝓝 (toL2 x)) ↔
      Tendsto (fun n => φ.vec (a n)) atTop (𝓝 (φ.toOp x (φ.vec 1))) := by
  refine tendsto_iff_norm_sub_tendsto_zero.trans (Iff.trans (tendsto_congr fun n => ?_)
    tendsto_iff_norm_sub_tendsto_zero.symm)
  rw [← map_sub, φ.norm_toL2_eq, map_sub, sub_apply, toOp_of, φ.lmul_vec, mul_one]

/-- Every element is a limit of the ⋆-algebra in the norm of the trace. -/
theorem exists_tendsto_toL2_of (x : φ.Carrier) :
    ∃ a : ℕ → A, Tendsto (fun n => toL2 (φ.of (a n))) atTop (𝓝 (toL2 x)) := by
  obtain ⟨a, ha⟩ := φ.exists_tendsto_vec (φ.toOp x (φ.vec 1))
  exact ⟨a, φ.tendsto_toL2_of_iff.2 ha⟩

/-- The ⋆-algebra is dense in the Hilbert space of the trace. -/
theorem denseRange_toL2_of : DenseRange fun a => toL2 (φ.of a) := fun ξ => by
  refine closure_minimal ?_ isClosed_closure (denseRange_toL2 ξ)
  rintro _ ⟨x, rfl⟩
  obtain ⟨a, ha⟩ := φ.exists_tendsto_toL2_of x
  exact mem_closure_of_tendsto ha (Eventually.of_forall fun n => ⟨a n, rfl⟩)

/-- The ⋆-algebra is dense in the norm of the trace. -/
theorem exists_near (x : φ.Carrier) {ε : ℝ} (hε : 0 < ε) : ∃ a, ‖toL2 (x - φ.of a)‖ < ε := by
  obtain ⟨a, ha⟩ := φ.denseRange_toL2_of.exists_dist_lt (toL2 x) hε
  exact ⟨a, by rwa [map_sub, ← dist_eq_norm]⟩

/-- An element is determined by its traces against the ⋆-algebra. -/
theorem ext_tr {x y : φ.Carrier} (h : ∀ a, tr (φ.of a * x) = tr (φ.of a * y)) : x = y :=
  toL2_injective (φ.denseRange_toL2_of.eq_of_inner_right ℂ fun a => by
    rw [inner_toL2, inner_toL2, ← StarHomClass.map_star, h])

end Canon.BoundedTracialState

end
