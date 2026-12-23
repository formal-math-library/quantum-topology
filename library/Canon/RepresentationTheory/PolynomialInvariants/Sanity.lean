/-
Tests for polynomial functions and polynomial invariants.
-/
import Canon.Geometry.Manifold.LieGroup.InvariantPolynomial
import Canon.RepresentationTheory.Coxeter.ReflectionRepresentation
import Canon.RepresentationTheory.GeometricLanglands.Satake.Classical
import Canon.RepresentationTheory.PolynomialInvariants
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Tests for polynomial functions and polynomial invariants

In coordinates the polynomial functions are the values of polynomials and their pieces are the
values of the homogeneous polynomials. For `x ↦ -x` on the line the square is invariant and the
coordinate is not. The polynomial functions are the symmetric algebra of the dual space, and for
a group the invariant functions are the invariants of that algebra. For a Lie group they are the
invariant polynomials.
-/

namespace PolynomialInvariantsSanity

open Module MvPolynomial

variable {k : Type*} [Field k] {ι : Type*}

/-- In coordinates the algebra of polynomial functions is the image of the polynomial algebra. -/
theorem polynomialFunctions_pi [Finite ι] :
    polynomialFunctions k (ι → k) =
      (AlgHom.pi fun v : ι → k => aeval v).range := by
  classical
  have := Fintype.ofFinite ι
  refine le_antisymm (Algebra.adjoin_le ?_) ?_
  · rintro _ ⟨l, rfl⟩
    refine ⟨∑ i, C (l (Pi.single i 1)) * X i, ?_⟩
    funext v
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum, map_mul, Finset.sum_apply]
    conv_rhs => rw [pi_eq_sum_univ' v, map_sum]
    simp [mul_comm]
  · rintro _ ⟨p, rfl⟩
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simpa using add_mem hp hq
    | mul_X p i hp =>
      refine mul_mem ?_ ?_ |> fun h => by simpa using h
      · exact hp
      · refine Algebra.subset_adjoin ⟨LinearMap.proj i, ?_⟩
        funext v
        simp

/-- A homogeneous polynomial gives a homogeneous polynomial function. -/
theorem eval_mem_homogeneous [Finite ι] {p : MvPolynomial ι k} {n : ℕ} (hp : p.IsHomogeneous n) :
    (fun v : ι → k => eval v p) ∈ homogeneousPolynomialFunctions k (ι → k) n := by
  refine ⟨?_, fun c v => ?_⟩
  · rw [polynomialFunctions_pi]
    exact ⟨p, funext fun v => (aeval_eq_eval v ▸ rfl)⟩
  · simp only [eval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have h : ∑ i ∈ d.support, d i = n := by
      have h := hp (mem_support_iff.1 hd)
      rwa [Finsupp.weight_apply, Finsupp.sum, Finset.sum_congr rfl fun i _ => by
        rw [Pi.one_apply, smul_eq_mul, mul_one]] at h
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, h]
    ring

/-- Over an infinite field a homogeneous polynomial function has a homogeneous polynomial. -/
theorem exists_isHomogeneous_of_mem [Infinite k] [Finite ι] {n : ℕ} {f : (ι → k) → k}
    (hf : f ∈ homogeneousPolynomialFunctions k (ι → k) n) :
    ∃ p : MvPolynomial ι k, p.IsHomogeneous n ∧ (fun v => eval v p) = f := by
  classical
  obtain ⟨p, hp⟩ : f ∈ (AlgHom.pi fun v : ι → k => aeval v).range :=
    polynomialFunctions_pi (k := k) (ι := ι) ▸ hf.1
  refine ⟨homogeneousComponent n p, homogeneousComponent_isHomogeneous n p, funext fun v => ?_⟩
  have hf' : ∀ w, f w = eval w p := fun w => by
    rw [← hp]; simp [aeval_eq_eval]
  let N := max n p.totalDegree + 1
  let q : Polynomial k := ∑ i ∈ Finset.range N,
    Polynomial.monomial i (eval v (homogeneousComponent i p))
  have hsum : ∑ i ∈ Finset.range N, homogeneousComponent i p = p := by
    conv_rhs => rw [← sum_homogeneousComponent p]
    refine (Finset.sum_subset (fun i hi => ?_) fun i _ hi => ?_).symm
    · simp only [Finset.mem_range, N] at *; omega
    · simp only [Finset.mem_range, not_lt] at hi
      exact homogeneousComponent_eq_zero _ _ (by omega)
  have hq : q = Polynomial.monomial n (f v) := Polynomial.funext fun c => by
    rw [Polynomial.eval_monomial, mul_comm, ← hf.2, hf', ← hsum, map_sum]
    simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hh := (eval_mem_homogeneous (homogeneousComponent_isHomogeneous i p)).2 c v
    simp only at hh
    rw [hh, mul_comm]
  have := congrArg (fun r => r.coeff n) hq
  simpa [q, Polynomial.coeff_monomial, N] using this

/-- A linear form has degree one. -/
theorem linearForm_mem_homogeneous {V : Type*} [AddCommGroup V] [Module k V] (l : Dual k V) :
    (l : V → k) ∈ homogeneousPolynomialFunctions k V 1 :=
  ⟨Algebra.subset_adjoin ⟨l, rfl⟩, fun c v => by simp⟩

/-- A nonzero linear form is not of degree two. -/
theorem coordinate_not_mem_homogeneous_two :
    (fun v : Fin 1 → ℚ => v 0) ∉ homogeneousPolynomialFunctions ℚ (Fin 1 → ℚ) 2 := by
  rintro ⟨-, h⟩
  have := h 2 (fun _ => 1)
  norm_num at this

/-- The coordinate is of degree one. -/
theorem coordinate_mem_homogeneous_one :
    (fun v : Fin 1 → ℚ => v 0) ∈ homogeneousPolynomialFunctions ℚ (Fin 1 → ℚ) 1 :=
  ⟨Algebra.subset_adjoin ⟨LinearMap.proj 0, rfl⟩, fun c v => by simp⟩

/-- The indicator of the origin is no polynomial function on the rational line. -/
theorem indicator_not_mem :
    (fun v : Fin 1 → ℚ => if v 0 = 0 then (1 : ℚ) else 0) ∉
      polynomialFunctions ℚ (Fin 1 → ℚ) := by
  intro h
  rw [polynomialFunctions_pi] at h
  obtain ⟨p, hp⟩ := h
  have h1 : p * X 0 = 0 := MvPolynomial.funext fun v => by
    have := congrFun hp v
    simp [aeval_eq_eval] at this
    rw [map_mul, eval_X, map_zero, this]
    split_ifs with hv <;> simp [hv]
  have h0 := congrFun hp (fun _ => 0)
  rcases mul_eq_zero.1 h1 with h | h
  · simp [h] at h0
  · exact X_ne_zero 0 h

/-- A function on the plane can be linear on each line through the origin without being
polynomial. -/
theorem linearOnLines_not_mem :
    (fun v : Fin 2 → ℚ => if v 1 = 0 then v 0 else 0) ∉ polynomialFunctions ℚ (Fin 2 → ℚ) := by
  intro h
  rw [polynomialFunctions_pi] at h
  obtain ⟨p, hp⟩ := h
  have h1 : p * X 1 = 0 := MvPolynomial.funext fun v => by
    have := congrFun hp v
    simp [aeval_eq_eval] at this
    rw [map_mul, eval_X, map_zero, this]
    split_ifs with hv <;> simp [hv]
  have h0 := congrFun hp ![1, 0]
  rcases mul_eq_zero.1 h1 with h | h
  · simp [h] at h0
  · exact X_ne_zero 1 h

/-- The trivial representation fixes every polynomial function. -/
theorem polynomialInvariantFunctions_trivial {G V : Type*} [Monoid G] [AddCommGroup V] [Module k V] :
    (Representation.trivial k G V).polynomialInvariantFunctions = polynomialFunctions k V :=
  le_antisymm (fun _ hf => hf.1) fun _ hf => ⟨hf, fun _ _ => rfl⟩

/-- An invariant is constant on orbits. -/
theorem apply_eq_of_mem_orbit {G V : Type*} [Monoid G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) {f : V → k} (hf : f ∈ ρ.polynomialInvariantFunctions) {v w : V}
    (h : ∃ g, ρ g v = w) : f w = f v := by
  obtain ⟨g, rfl⟩ := h
  exact hf.2 g v

/-- The sign representation of `ℤˣ` on the line. -/
def signRep : Representation ℚ ℤˣ (Fin 1 → ℚ) where
  toFun e := ((e : ℤ) : ℚ) • LinearMap.id
  map_one' := by simp; rfl
  map_mul' a b := LinearMap.ext fun v => funext fun i => by simp; ring

/-- The square is invariant under the sign. -/
theorem square_mem_invariants :
    (fun v : Fin 1 → ℚ => v 0 * v 0) ∈ signRep.polynomialInvariantFunctions :=
  ⟨mul_mem (Algebra.subset_adjoin ⟨LinearMap.proj 0, rfl⟩)
    (Algebra.subset_adjoin ⟨LinearMap.proj 0, rfl⟩), fun g v => by
      rcases Int.units_eq_one_or g with rfl | rfl <;> simp [signRep]⟩

/-- The coordinate is not invariant under the sign. -/
theorem coordinate_not_mem_invariants :
    (fun v : Fin 1 → ℚ => v 0) ∉ signRep.polynomialInvariantFunctions := by
  rintro ⟨-, h⟩
  have := h (-1) (fun _ => 1)
  simp [signRep] at this
  norm_num at this

/-- Some representation does not fix every polynomial function. -/
theorem exists_not_invariant :
    ∃ (ρ : Representation ℚ ℤˣ (Fin 1 → ℚ)) (f : (Fin 1 → ℚ) → ℚ),
      f ∈ polynomialFunctions ℚ (Fin 1 → ℚ) ∧ f ∉ ρ.polynomialInvariantFunctions :=
  ⟨signRep, fun v => v 0, coordinate_mem_homogeneous_one.1, coordinate_not_mem_invariants⟩

section SymmetricAlgebra

variable {G V : Type*} [AddCommGroup V] [Module k V]

variable (k V) in
/-- The function on `V` of an element of the symmetric algebra of the dual space. -/
noncomputable def evalFunction : SymmetricAlgebra k (Dual k V) →ₐ[k] (V → k) :=
  AlgHom.pi fun v => SymmetricAlgebra.lift (Dual.eval k V v)

/-- The symmetric algebra of the dual space maps onto the polynomial functions. -/
theorem range_evalFunction : (evalFunction k V).range = polynomialFunctions k V := by
  refine le_antisymm ?_ (Algebra.adjoin_le ?_)
  · rintro _ ⟨r, rfl⟩
    induction r using SymmetricAlgebra.induction with
    | algebraMap c => simp
    | ι l =>
      refine Algebra.subset_adjoin ⟨l, ?_⟩
      funext v
      simp [evalFunction]
    | mul r s hr hs => simpa using mul_mem hr hs
    | add r s hr hs => simpa using add_mem hr hs
  · rintro _ ⟨l, rfl⟩
    exact ⟨SymmetricAlgebra.ι k _ l, funext fun v => by simp [evalFunction]⟩

/-- For an infinite field the symmetric algebra of the dual space is the algebra of polynomial
functions, in every dimension. -/
theorem evalFunction_injective [Infinite k] : Function.Injective (evalFunction k V) := by
  classical
  let b := Module.Free.chooseBasis k (Dual k V)
  let e := SymmetricAlgebra.equivMvPolynomial b
  have h : ∀ r v, evalFunction k V r v = MvPolynomial.eval (fun i => b i v) (e r) := by
    intro r v
    induction r using SymmetricAlgebra.induction with
    | algebraMap c => simp
    | ι l =>
      conv_lhs => rw [← b.linearCombination_repr l]
      conv_rhs => rw [← b.linearCombination_repr l]
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [SymmetricAlgebra.equivMvPolynomial_ι_apply, MvPolynomial.smul_eval]
      simp [evalFunction]
    | mul r s hr hs => simp only [map_mul, Pi.mul_apply, hr, hs]
    | add r s hr hs => simp only [map_add, Pi.add_apply, hr, hs]
  refine (injective_iff_map_eq_zero _).2 fun r hr => e.injective ?_
  obtain ⟨s, q, hq⟩ := MvPolynomial.exists_finset_rename (e r)
  -- finitely many basis forms take every tuple of values
  let Φ : V →ₗ[k] s → k := LinearMap.pi fun i => b i
  have hΦ : Function.Surjective Φ := by
    rw [← LinearMap.dualMap_injective_iff, injective_iff_map_eq_zero]
    intro c hc
    have hl := Fintype.linearIndependent_iff.1
      (b.linearIndependent.comp _ Subtype.val_injective) (fun i => c (Pi.single i 1))
      (LinearMap.ext fun v => ?_)
    · exact LinearMap.pi_ext' fun i => LinearMap.ext_ring (hl i)
    have := LinearMap.congr_fun hc v
    rw [LinearMap.dualMap_apply, pi_eq_sum_univ' (Φ v), map_sum] at this
    simpa [Φ, LinearMap.sum_apply, mul_comm] using this
  have h0 : q = 0 := MvPolynomial.funext fun x => by
    obtain ⟨v, rfl⟩ := hΦ x
    have := congrFun hr v
    rw [h, hq, MvPolynomial.eval_rename] at this
    rw [map_zero]
    exact this
  rw [map_zero, hq, h0, map_zero]

/-- For a group, the invariant functions are those of the invariants in the symmetric algebra. -/
theorem mem_polynomialInvariantFunctions_iff [Infinite k] [Group G]
    (ρ : Representation k G V) (f : V → k) :
    f ∈ ρ.polynomialInvariantFunctions ↔
      ∃ r ∈ ρ.polynomialInvariants Set.univ, evalFunction k V r = f := by
  have h : ∀ g r v, evalFunction k V (ρ.polynomialAction g r) v =
      evalFunction k V r (ρ g⁻¹ v) := by
    intro g r v
    induction r using SymmetricAlgebra.induction with
    | algebraMap c => simp
    | ι l =>
      simp [evalFunction, Representation.polynomialAction]
      rfl
    | mul r s hr hs => simp only [map_mul, Pi.mul_apply, hr, hs]
    | add r s hr hs => simp only [map_add, Pi.add_apply, hr, hs]
  constructor
  · intro hf
    obtain ⟨r, hr⟩ : f ∈ (evalFunction k V).range := by rw [range_evalFunction]; exact hf.1
    refine ⟨r, fun g _ => evalFunction_injective (funext fun v => ?_), hr⟩
    rw [h]
    change evalFunction k V r = f at hr
    rw [hr]
    exact hf.2 g⁻¹ v
  · rintro ⟨r, hr, rfl⟩
    refine ⟨by rw [← range_evalFunction]; exact ⟨r, rfl⟩, fun g v => ?_⟩
    have := congrFun (congrArg (evalFunction k V) (hr g⁻¹ trivial)) v
    rwa [h, inv_inv] at this

/-- The degree of the symmetric algebra of the dual space is homogeneity of functions. -/
theorem map_degree [Infinite k] (n : ℕ) :
    (PolynomialFunctions.degree k V n).map (evalFunction k V).toLinearMap =
      homogeneousPolynomialFunctions k V n := by
  classical
  have hle : ∀ i, (PolynomialFunctions.degree k V i).map (evalFunction k V).toLinearMap ≤
      homogeneousPolynomialFunctions k V i := by
    intro i
    rw [PolynomialFunctions.degree, Submodule.map_pow]
    induction i with
    | zero =>
      rw [pow_zero, Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
      exact ⟨one_mem _, fun c v => by simp⟩
    | succ i ih =>
      rw [pow_succ, Submodule.mul_le]
      intro a ha b hb
      obtain ⟨_, ⟨l, rfl⟩, rfl⟩ := hb
      obtain ⟨ha₁, ha₂⟩ := ih ha
      refine ⟨mul_mem ha₁ ?_, fun c v => ?_⟩
      · rw [← range_evalFunction]
        exact ⟨SymmetricAlgebra.ι k _ l, rfl⟩
      · simp [ha₂ c v, evalFunction, pow_succ]
        ring
  refine le_antisymm (hle n) fun f hf => ?_
  obtain ⟨r, hr⟩ : f ∈ (evalFunction k V).range := by rw [range_evalFunction]; exact hf.1
  have hmul : (⨆ i, PolynomialFunctions.degree k V i) * (⨆ i, PolynomialFunctions.degree k V i) ≤
      ⨆ i, PolynomialFunctions.degree k V i := by
    simp only [Submodule.iSup_mul, Submodule.mul_iSup, PolynomialFunctions.degree, ← pow_add]
    exact iSup_le fun i => iSup_le fun j => le_iSup_of_le (j + i) le_rfl
  have htop : ∀ r, r ∈ ⨆ i, PolynomialFunctions.degree k V i := fun r => by
    induction r using SymmetricAlgebra.induction with
    | algebraMap c => exact Submodule.mem_iSup_of_mem 0 (by
        rw [PolynomialFunctions.degree, pow_zero]; exact Submodule.algebraMap_mem c)
    | ι l => exact Submodule.mem_iSup_of_mem 1 (by
        rw [PolynomialFunctions.degree, pow_one]; exact ⟨l, rfl⟩)
    | mul a b ha hb => exact hmul (Submodule.mul_mem_mul ha hb)
    | add a b ha hb => exact add_mem ha hb
  obtain ⟨g, hg, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ r).1 (htop r)
  refine ⟨g n, hg n, funext fun v => ?_⟩
  have hq : Polynomial.monomial n (f v) =
      ∑ i ∈ g.support, Polynomial.monomial i (evalFunction k V (g i) v) :=
    Polynomial.funext fun c => by
      rw [Polynomial.eval_monomial, mul_comm, ← hf.2, ← hr]
      simp only [Finsupp.sum, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum, Finset.sum_apply,
        Polynomial.eval_finsetSum, Polynomial.eval_monomial]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm]
      exact (hle i ⟨g i, hg i, rfl⟩).2 c v
  have := congrArg (fun q => q.coeff n) hq
  simp only [Polynomial.coeff_monomial, if_true, Polynomial.finsetSum_coeff] at this
  rw [Finset.sum_ite_eq'] at this
  rw [this]
  split_ifs with h
  · rfl
  · simp [Finsupp.notMem_support_iff.1 h]

/-- For a group, the invariant functions are the invariant subring of the symmetric algebra of the
dual space. -/
theorem map_polynomialFunctionInvariants [Infinite k] [Group G]
    (ρ : Representation k G V) :
    ρ.polynomialFunctionInvariants.map (evalFunction k V) = ρ.polynomialInvariantFunctions := by
  ext f
  rw [mem_polynomialInvariantFunctions_iff, Subalgebra.mem_map]
  have h : ∀ g, ρ.polynomialFunctionAction g = ρ.polynomialAction g := fun g =>
    SymmetricAlgebra.algHom_ext (LinearMap.ext fun l => by
      simp [Representation.polynomialFunctionAction, Representation.polynomialAction]
      rfl)
  simp [Representation.polynomialFunctionInvariants, Representation.polynomialInvariants, h,
    AlgHom.mem_equalizer, Algebra.mem_iInf]

end SymmetricAlgebra

section LieGroup

open scoped Manifold ContDiff

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  (I : ModelWithCorners ℝ E M) (G : Type*) [TopologicalSpace G] [ChartedSpace M G] [Group G]
  [LieGroup I ∞ G]

/-- The invariant polynomials of a Lie group are the invariant functions of its adjoint
representation. -/
theorem invariantPolynomials_eq :
    LieGroup.invariantPolynomials I G =
      Representation.polynomialInvariantFunctions (LieGroup.adjointRepresentation I G) :=
  SetLike.ext fun _ => Iff.rfl

end LieGroup

end PolynomialInvariantsSanity
