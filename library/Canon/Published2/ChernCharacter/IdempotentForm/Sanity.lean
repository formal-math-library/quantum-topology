import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Published2.ChernCharacter.IdempotentForm
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Tests of the Chern character form of idempotents

* Values: the alternating sum; the trace in degree zero, a commutator in degree two, the density in
  degree four; the form of the projections on the lines of `ℂ²` is not zero.
* Properties: on the idempotents the form is the trace of a power of the curvature; along families
  of idempotents the form of a trace is closed.
-/

namespace Published2.ChernCharacter.Sanity

open scoped ContDiff

section Field

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : A →L[𝕜] F)

/-- Property.  The value on vectors is an alternating sum. -/
theorem idempotentForm_apply (k : ℕ) (a : A) (h : Fin (2 * k) → A) :
    idempotentForm T k a h = ∑ σ : Equiv.Perm (Fin (2 * k)),
      Equiv.Perm.sign σ • T (a * (List.ofFn (h ∘ σ)).prod) :=
  ContinuousMultilinearMap.alternatization_apply_apply _ _

/-- Value.  In degree two there is a commutator. -/
theorem idempotentForm_one (a b c : A) :
    idempotentForm T 1 a ![b, c] = T (a * (b * c - c * b)) := by
  rw [idempotentForm_apply]
  have h1 : (Finset.univ : Finset (Equiv.Perm (Fin (2 * 1)))) = {1, Equiv.swap 0 1} := by decide
  rw [h1, Finset.sum_pair (by decide), mul_sub, map_sub, sub_eq_add_neg]
  simp

/-- At an idempotent `p` a product of `2k` tangent vectors of the idempotents, multiplied by `p`, is
a product of `k` values of the curvature `p dp dp`. -/
private theorem mul_prod_ofFn {p : A} (hp : p * p = p) (k : ℕ) (g : Fin (2 * k) → A)
    (hg : ∀ i, p * g i + g i * p = g i) :
    p * (List.ofFn g).prod = p * (List.ofFn fun i : Fin k =>
      p * g ⟨2 * i, by omega⟩ * g ⟨2 * i + 1, by omega⟩).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih (fun i => g ⟨i + 2, by omega⟩) fun i => hg _
    have h2 (a b : A) (ha : p * a + a * p = a) (hb : p * b + b * p = b) :
        p * a * b * p = p * a * b := by
      rw [← eq_sub_iff_add_eq] at ha
      have h3 : b * p = (1 - p) * b := by rw [sub_mul, one_mul, eq_sub_iff_add_eq', hb]
      rw [mul_assoc _ b, h3, ← mul_assoc, mul_sub, mul_one, ha, sub_mul a _ p, mul_assoc a p p, hp,
        sub_self, sub_zero]
    have h3 := h2 (g ⟨0, by omega⟩) (g ⟨1, by omega⟩) (hg _) (hg _)
    have h4 : List.ofFn g = g ⟨0, by omega⟩ :: g ⟨1, by omega⟩ ::
        List.ofFn fun i : Fin (2 * k) => g ⟨i + 2, by omega⟩ :=
      (List.ofFn_succ (n := 2 * k + 1)).trans (congrArg _ List.ofFn_succ)
    rw [List.ofFn_succ (n := k), List.prod_cons, ← mul_assoc p (p * _ * _), ← mul_assoc p (p * _),
      ← mul_assoc p p, hp, h4, List.prod_cons, List.prod_cons, ← mul_assoc, ← mul_assoc, ← h3,
      mul_assoc _ p, h1, ← mul_assoc _ p, h3]
    rfl

/-- Property.  At an idempotent `p`, on vectors `h` tangent to the idempotents, the form is the
trace of the `k`-th power of the curvature `p dp dp`. -/
theorem idempotentForm_eq_curvature (k : ℕ) {p : A} (hp : p * p = p) (h : Fin (2 * k) → A)
    (hh : ∀ i, p * h i + h i * p = h i) :
    idempotentForm T k p h = ∑ σ : Equiv.Perm (Fin (2 * k)), Equiv.Perm.sign σ •
      T (p * (List.ofFn fun i : Fin k => p * h (σ ⟨2 * i, by omega⟩) *
        h (σ ⟨2 * i + 1, by omega⟩)).prod) := by
  rw [idempotentForm_apply]
  exact Finset.sum_congr rfl fun σ _ => congrArg (fun a => Equiv.Perm.sign σ • T a)
    (mul_prod_ofFn hp k (h ∘ σ) fun i => hh (σ i))

/-- Value.  In degree zero there is the trace of the element, the rank for a projection. -/
theorem familyForm_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (p : E → A) (x : E)
    (b : Fin 0 → E) : familyForm T 0 p x b = T (p x) := by
  refine (idempotentForm_apply T 0 (p x) _).trans ?_
  simp

/-- Value.  The density of degree four is the alternating sum of `T(p ∂p ∂p ∂p ∂p)` over the
coordinate directions. -/
theorem familyForm_two {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (p : E → A) (x : E)
    (b : Fin 4 → E) :
    familyForm T 2 p x b = ∑ σ : Equiv.Perm (Fin 4), Equiv.Perm.sign σ •
      T (p x * fderiv 𝕜 p x (b (σ 0)) * fderiv 𝕜 p x (b (σ 1)) * fderiv 𝕜 p x (b (σ 2)) *
        fderiv 𝕜 p x (b (σ 3))) := by
  refine (idempotentForm_apply T 2 (p x) _).trans (Finset.sum_congr rfl fun σ _ => ?_)
  simp [List.ofFn_succ, mul_assoc]

end Field

section Matrix

open scoped Matrix.Norms.L2Operator

/-- Example.  At the projection on the first coordinate axis of `ℂ²`, two directions in which the
axis is turned: the degree two form of the tautological line bundle of the projective line is not
zero. -/
theorem idempotentForm_axis :
    idempotentForm (Matrix.traceLinearMap (Fin 2) ℂ ℂ).toContinuousLinearMap 1 !![1, 0; 0, 0]
      ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0]] = 2 * Complex.I := by
  rw [idempotentForm_one]
  simp [Matrix.trace_fin_two, two_mul]

end Matrix

variable {A F E : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E] {T : A →L[ℝ] F}

omit [NormedAlgebra ℝ A] in
private theorem mul_prod {p : A} (l : List A) (hl : ∀ v ∈ l, p * v + v * p = v) :
    p * l.prod = l.prod * (if Even l.length then p else 1 - p) := by
  induction l with
  | nil => simp
  | cons v l ih =>
    have h1 := ih fun w hw => hl w (List.mem_cons_of_mem v hw)
    have h2 : p * v = v - v * p := eq_sub_of_add_eq (hl v List.mem_cons_self)
    rw [List.prod_cons, ← mul_assoc, h2, sub_mul, mul_assoc, h1, List.length_cons, mul_assoc]
    by_cases h : Even l.length
    · simp [h, Nat.even_add_one, mul_sub]
    · simp [h, Nat.even_add_one, mul_sub]

private theorem map_prod_eq_zero (hT : ∀ a b, T (a * b) = T (b * a)) {p : A} (hp : p * p = p)
    {l : List A} (hl : ∀ v ∈ l, p * v + v * p = v) (ho : Odd l.length) : T l.prod = 0 := by
  have h1 := mul_prod l hl
  rw [if_neg (Nat.not_even_iff_odd.2 ho)] at h1
  have h2 : T (p * l.prod) = 0 := by
    calc T (p * l.prod) = T (p * (p * l.prod)) := by rw [← mul_assoc, hp]
      _ = T (p * l.prod * (1 - p)) := by rw [mul_assoc, ← h1]
      _ = T ((1 - p) * (p * l.prod)) := hT _ _
      _ = 0 := by rw [← mul_assoc, sub_mul, one_mul, hp, sub_self, zero_mul, map_zero]
  have h3 : T (l.prod * p) = 0 := by
    rw [← hT, h2]
  have h4 : l.prod = p * l.prod + l.prod * p := by rw [h1, mul_sub, mul_one, sub_add_cancel]
  rw [h4, map_add, h2, h3, add_zero]

/-- Property.  For a trace `T` and a family of idempotents the form is closed. -/
theorem extDeriv_familyForm (hT : ∀ a b, T (a * b) = T (b * a)) (k : ℕ) {p : E → A}
    (hp : ContDiff ℝ 2 p) (hpp : ∀ x, p x * p x = p x) (x : E) :
    extDeriv (familyForm T k p) x = 0 := by
  obtain ⟨Alt, hAlt⟩ := Manifold.exists_alternatizationCLM A F (2 * k)
  -- the form is linear in the point
  let L : A →L[ℝ] A [⋀^Fin (2 * k)]→L[ℝ] F := Alt.comp
    (((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin (2 * k) => A) A F).flip
      (ContinuousMultilinearMap.mkPiAlgebraFin ℝ (2 * k) A)).comp
        ((ContinuousLinearMap.compL ℝ A A F T).comp (ContinuousLinearMap.mul ℝ A)))
  have hL : idempotentForm T k = L := by
    funext a
    ext h
    exact (idempotentForm_apply T k a h).trans (hAlt ((T.comp
      (ContinuousLinearMap.mul ℝ A a)).compContinuousMultilinearMap
        (ContinuousMultilinearMap.mkPiAlgebraFin ℝ (2 * k) A)) h).symm
  have h1 : DifferentiableAt ℝ (idempotentForm T k) (p x) := hL ▸ L.differentiableAt
  have h2 : extDeriv (familyForm T k p) x =
      (extDeriv (idempotentForm T k) (p x)).compContinuousLinearMap (fderiv ℝ p x) :=
    extDeriv_pullback h1 hp.contDiffAt (by simp)
  have hd := (hp.differentiable (by simp) x).hasFDerivAt
  have h3 : ∀ v, p x * fderiv ℝ p x v + fderiv ℝ p x v * p x = fderiv ℝ p x v := fun v => by
    have := (hd.mul' hd).congr_of_eventuallyEq (.of_forall fun y => (hpp y).symm)
    exact (DFunLike.congr_fun (this.unique hd) v :)
  ext v
  rw [h2, ContinuousAlternatingMap.compContinuousLinearMap_apply, extDeriv_apply h1]
  refine Finset.sum_eq_zero fun i _ => ?_
  set w : Fin (2 * k + 1) → A := fderiv ℝ p x ∘ v
  have h4 : fderiv ℝ (fun a => idempotentForm T k a (i.removeNth w)) (p x) (w i) =
      idempotentForm T k (w i) (i.removeNth w) := by
    rw [hL]
    exact DFunLike.congr_fun
      ((ContinuousAlternatingMap.apply ℝ A F (i.removeNth w)).comp L).fderiv (w i)
  rw [h4, idempotentForm_apply]
  refine (congrArg _ (Finset.sum_eq_zero fun σ _ => ?_)).trans (smul_zero _)
  rw [← List.prod_cons, map_prod_eq_zero hT (hpp x) (fun u hu => ?_) (by simp), smul_zero]
  obtain rfl | hu := List.mem_cons.1 hu
  · exact h3 _
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hu
    exact h3 _

end Published2.ChernCharacter.Sanity
