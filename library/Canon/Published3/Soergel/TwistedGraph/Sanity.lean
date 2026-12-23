/-
Tests for the functions on unions of twisted graphs.
-/
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Canon.Lemmas.Links3.Soergel.Reflection
import Canon.Published3.Soergel.TwistedGraph
import Canon.RepresentationTheory.Soergel.Bimodule
import Canon.Soergel.CartanRouquier

/-!
# Tests for `Published3.TwistedGraph`

* `pullback y r` is the function `r ∘ y`.
* Simple reflections of realizations of Coxeter systems are reflections, the identity, the map
  `v ↦ -v` of a plane and `(v₀, v₁) ↦ (-v₀, 2 v₁)` are not; the ring decomposes as `R^σ + α R^σ`.
* Over an infinite field an element of `R ⊗ R` is zero in `R(A)` exactly if it vanishes at all the
  points `(y v, v)` with `y` in `A`.
* If the elements of `A` keep degrees, `R(A)` is the direct sum of its homogeneous parts, and the
  bimodule structure adds degrees; so with the linear functions in degree two.
* The bimodule of one twisted graph is the standard bimodule, and `r 1_y = 1_y r^y` holds in it; the
  graphs of `v ↦ v` and `v ↦ -v` on a line form the pair of lines `u² = v²`.
-/

namespace Published3.TwistedGraph.Sanity

open MvPolynomial TensorProduct

section Reflection

variable {k : Type*} [Field k] {n : ℕ}

/-- `pullback y r` is the function `r ∘ y`. -/
theorem eval_pullback_apply (y : Module.End k (Fin n → k)) (r : MvPolynomial (Fin n) k)
    (v : Fin n → k) : eval v (pullback y r) = eval (y v) r :=
  eval_pullback y r v

/-- The first coordinate of `(v₁, 0)` is the second coordinate of `v`. -/
theorem eval_pullback_example :
    eval ![1, 2] (pullback (Matrix.toLin' !![0, 1; 0, 0] : Module.End ℚ (Fin 2 → ℚ)) (X 0)) = 2 := by
  rw [eval_pullback, eval_X]
  simp [Matrix.mulVec, dotProduct]

/-- The actions of the linear maps reverse products. -/
theorem pullback_mul_apply (y z : Module.End k (Fin n → k)) (r : MvPolynomial (Fin n) k) :
    pullback (y * z) r = pullback z (pullback y r) := by
  rw [pullback_mul, AlgHom.comp_apply]

/-- A simple reflection of a realization of a Coxeter system acts as a reflection. -/
theorem isReflection_rootReflection {k : Type} [Field k] (h2 : (2 : k) ≠ 0) {B : Type*}
    {W : CoxeterMatrix B} (P : W.Realization k (Fin n → k)) (s : B) :
    IsReflection (Soergel.rootReflection k P s) := by
  let t : Module.End k (Fin n → k) :=
    LinearMap.id - (P.root s).smulRight (P.coroot s)
  have ht (v : Fin n → k) : t v = v - P.root s v • P.coroot s := rfl
  have h : Soergel.rootReflection k P s = pullback t := by
    ext1 j
    rw [pullback_X_of_form ht, Soergel.rootReflection, aeval_X]
    rfl
  rw [h]
  exact isReflection_of_form h2 (P.root_coroot s) ht

/-- The map `v ↦ -v` of a line is a reflection. -/
theorem isReflection_neg_line : IsReflection (pullback (-1 : Module.End ℚ (Fin 1 → ℚ))) := by
  refine isReflection_of_form two_ne_zero (x := 1) (g := (2 : ℚ) • LinearMap.proj 0) (by simp)
    fun v => ?_
  ext i
  obtain rfl := Subsingleton.elim i 0
  simp
  ring

/-- The map `v ↦ -v` of a plane is not a reflection. -/
theorem not_isReflection_neg_plane :
    ¬ IsReflection (pullback (-1 : Module.End ℚ (Fin 2 → ℚ))) := by
  rw [isReflection_pullback_iff]
  rintro ⟨h1, -⟩
  have h : (-1 : Module.End ℚ (Fin 2 → ℚ)).eigenspace (-1) = ⊤ :=
    eq_top_iff.2 fun v _ => Module.End.mem_eigenspace_iff.2 (by simp)
  rw [h, finrank_top, Module.finrank_fin_fun] at h1
  exact absurd h1 (by decide)

/-- The map `(v₀, v₁) ↦ (-v₀, 2 v₁)` is not a reflection. -/
theorem not_isReflection_diag :
    ¬ IsReflection (pullback (Matrix.toLin' !![-1, 0; 0, 2] : Module.End ℚ (Fin 2 → ℚ))) := by
  rw [isReflection_pullback_iff]
  rintro ⟨h1, h2⟩
  obtain ⟨g, x, hx, -, hs⟩ := exists_reflection_form h1 h2
  have h3 := congrFun (hs ![0, 1]) 1
  have h4 := congrFun (hs x) 1
  simp [Matrix.mulVec, dotProduct, hx] at h3 h4
  have h5 : x 1 = 0 := by linarith
  rw [h5, mul_zero] at h3
  norm_num at h3

/-- The identity is not a reflection. -/
theorem not_isReflection_id : ¬ IsReflection (AlgHom.id k (MvPolynomial (Fin n) k)) := by
  rw [← pullback_one, isReflection_pullback_iff]
  rintro ⟨h1, h2⟩
  obtain ⟨g, x, hx, h0, hs⟩ := exists_reflection_form h1 h2
  have h := hs x
  rw [hx, Module.End.one_apply, eq_comm, sub_eq_self, smul_eq_zero_iff_right h0] at h
  rw [h, map_zero] at hx
  exact h0 hx.symm

/-- The ring decomposes under a reflection: with an equation `α` of the mirror every polynomial
is `a + α b` with `a` and `b` fixed. -/
theorem exists_root {σ : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k}
    (h : IsReflection σ) : ∃ α : MvPolynomial (Fin n) k, α ≠ 0 ∧ α.IsHomogeneous 1 ∧ σ α = -α ∧
      ∀ r, ∃ a b, σ a = a ∧ σ b = b ∧ r = a + α * b :=
  h.exists_root

end Reflection

section Functions

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]

theorem restrict_tmul (A : Set (R →ₐ[k] R)) (f g : R) (x : A) :
    restrict A (f ⊗ₜ g) x = f * x.1 g := by
  simp [restrict]

/-- Two functions on `V × V` are equal on `Gr(A)` if and only if they are on every graph. -/
theorem algebraMap_eq_iff {A : Set (R →ₐ[k] R)} {s t : R ⊗[k] R} :
    algebraMap _ (Functions A) s = algebraMap _ _ t ↔ restrict A s = restrict A t := by
  refine (Ideal.Quotient.mk_eq_mk_iff_sub_mem s t).trans ?_
  rw [RingHom.mem_ker, map_sub, sub_eq_zero]

/-- Every function on `Gr(A)` is the restriction of a function on `V × V`. -/
theorem algebraMap_surjective (A : Set (R →ₐ[k] R)) :
    Function.Surjective (algebraMap (R ⊗[k] R) (Functions A)) :=
  Ideal.Quotient.mk_surjective

/-- There is no function but zero on the empty union. -/
theorem subsingleton_functions_empty : Subsingleton (Functions (∅ : Set (R →ₐ[k] R))) := by
  refine Ideal.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun t _ => ?_)
  exact RingHom.mem_ker.2 (funext fun x => x.2.elim)

theorem ker_restrict_singleton (x : R →ₐ[k] R) : RingHom.ker (restrict {x}) =
    RingHom.ker (Algebra.TensorProduct.productMap (AlgHom.id k R) x) := by
  ext t
  rw [RingHom.mem_ker, RingHom.mem_ker, funext_iff]
  exact ⟨fun h => h ⟨x, rfl⟩, fun h ⟨y, hy⟩ => by obtain rfl := hy; exact h⟩

/-- The functions on one twisted graph are a copy of the functions on the space. -/
theorem exists_equiv_singleton (x : R →ₐ[k] R) :
    ∃ e : Functions {x} ≃+* R, ∀ f g, e (algebraMap _ _ (f ⊗ₜ[k] g)) = f * x g := by
  have hs : Function.Surjective (Algebra.TensorProduct.productMap (AlgHom.id k R) x) :=
    fun r => ⟨r ⊗ₜ 1, by simp⟩
  exact ⟨(Ideal.quotEquivOfEq (ker_restrict_singleton x)).trans
    (RingHom.quotientKerEquivOfSurjective hs),
    fun f g => Algebra.TensorProduct.productMap_apply_tmul _ _ f g⟩

/-- The bimodule of one twisted graph is the standard bimodule. -/
theorem nonempty_equiv_standardBimodule {k h B W : Type*} [CommRing k] [AddCommGroup h]
    [Module k h] [Module.Free k h] [Module.Finite k h] [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (P : M.Realization k h) (x : W) :
    Nonempty (Functions {P.polyAction cs x} ≃ₗ[SymmetricAlgebra k (Module.Dual k h) ⊗[k]
      SymmetricAlgebra k (Module.Dual k h)] P.StandardBimodule cs x) := by
  obtain ⟨e, he⟩ := exists_equiv_singleton (P.polyAction cs x)
  have he' (t) : e (algebraMap _ _ t) =
      Algebra.TensorProduct.productMap (AlgHom.id k _) (P.polyAction cs x) t := by
    induction t with
    | zero => simp
    | tmul f g => simp [he]
    | add s t hs ht => rw [map_add, map_add, hs, ht, map_add]
  refine ⟨{ e.toEquiv with map_add' := map_add e, map_smul' := fun t q => ?_ }⟩
  change e (t • q) = _ * e q
  rw [Algebra.smul_def, map_mul, he']
  rfl

/-- A real algebra with an automorphism: the complex numbers with the conjugation. The function
`i ⊗ 1` restricts to `i` on its graph. -/
theorem restrict_conj_left :
    restrict {Complex.conjAe.toAlgHom} (Complex.I ⊗ₜ 1) ⟨_, rfl⟩ = Complex.I := by
  rw [restrict_tmul, map_one, mul_one]

/-- The function `1 ⊗ i` restricts to `-i` on the graph of the conjugation. -/
theorem restrict_conj_right :
    restrict {Complex.conjAe.toAlgHom} (1 ⊗ₜ Complex.I) ⟨_, rfl⟩ = -Complex.I := by
  rw [restrict_tmul, one_mul]
  exact Complex.conj_I

/-- On the union of the graphs of the identity and of the conjugation `i ⊗ 1` and `1 ⊗ i` are
different functions. -/
theorem algebraMap_I_ne :
    algebraMap (ℂ ⊗[ℝ] ℂ) (Functions {AlgHom.id ℝ ℂ, Complex.conjAe.toAlgHom}) (Complex.I ⊗ₜ 1) ≠
      algebraMap (ℂ ⊗[ℝ] ℂ) _ (1 ⊗ₜ Complex.I) := by
  rw [Ne, algebraMap_eq_iff]
  intro h
  have h := congrFun h ⟨_, Or.inr rfl⟩
  rw [restrict_tmul, restrict_tmul, map_one, mul_one, one_mul] at h
  exact self_ne_neg.2 Complex.I_ne_zero (h.trans Complex.conj_I)

end Functions

section Graded

variable {k R ι : Type*} [CommRing k] [CommRing R] [Algebra k R] [DecidableEq ι] [AddCommMonoid ι]
  (𝒜 : ι → Submodule k R) (A : Set (R →ₐ[k] R))

/-- The bimodule structure adds the degrees. -/
theorem smul_mem_gradedPart [GradedAlgebra 𝒜] {i j n : ι} {f g : R} (hf : f ∈ 𝒜 i) (hg : g ∈ 𝒜 j)
    {q : Functions A} (hq : q ∈ gradedPart 𝒜 A n) :
    (f ⊗ₜ g : R ⊗[k] R) • q ∈ gradedPart 𝒜 A (i + j + n) := by
  induction hq using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a, b, rfl, u, hu, v, hv, rfl⟩ := hx
    refine AddSubgroup.subset_closure ⟨i + a, j + b, add_add_add_comm _ _ _ _, _,
      SetLike.mul_mem_graded hf hu, _, SetLike.mul_mem_graded hg hv, ?_⟩
    rw [Algebra.smul_def, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul]
  | zero => rw [smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | neg x _ hx => rw [smul_neg]; exact neg_mem hx

/-- The elements of the part of degree `n` are functions of degree `n` on every graph. -/
theorem exists_of_mem_gradedPart [GradedAlgebra 𝒜] (hA : ∀ x ∈ A, ∀ i, ∀ f ∈ 𝒜 i, x f ∈ 𝒜 i)
    {n : ι} {q : Functions A} (hq : q ∈ gradedPart 𝒜 A n) :
    ∃ t, algebraMap (R ⊗[k] R) _ t = q ∧ ∀ x, restrict A t x ∈ 𝒜 n := by
  induction hq using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a, b, rfl, u, hu, v, hv, rfl⟩ := hx
    refine ⟨_, rfl, fun x => ?_⟩
    rw [restrict_tmul]
    exact SetLike.mul_mem_graded hu (hA x x.2 b v hv)
  | zero => exact ⟨0, map_zero _, fun x => by rw [map_zero]; exact zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, rfl, hs⟩ := hx
    obtain ⟨t, rfl, ht⟩ := hy
    exact ⟨s + t, map_add _ _ _, fun x => by rw [map_add]; exact add_mem (hs x) (ht x)⟩
  | neg x _ hx =>
    obtain ⟨s, rfl, hs⟩ := hx
    exact ⟨-s, map_neg _ _, fun x => by rw [map_neg]; exact neg_mem (hs x)⟩

/-- **The grading.** If the elements of `A` keep the degrees of functions, the bimodule `R(A)` is
the direct sum of its homogeneous parts. -/
theorem isInternal_gradedPart [GradedAlgebra 𝒜] (hA : ∀ x ∈ A, ∀ i, ∀ f ∈ 𝒜 i, x f ∈ 𝒜 i) :
    DirectSum.IsInternal (gradedPart 𝒜 A) := by
  classical
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun s hs => ?_
    choose t ht hr using fun n => exists_of_mem_gradedPart 𝒜 A hA (s n).2
    rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum] at hs
    simp only [← ht, ← map_sum] at hs
    rw [← map_zero (algebraMap (R ⊗[k] R) _), algebraMap_eq_iff, map_sum, map_zero] at hs
    ext m
    rw [DirectSum.zero_apply, ZeroMemClass.coe_zero]
    by_cases hm : m ∈ DFinsupp.support s
    · rw [← ht m, ← map_zero (algebraMap (R ⊗[k] R) _), algebraMap_eq_iff, map_zero]
      funext x
      have h1 := congrArg (fun r => (DirectSum.decompose 𝒜 r m : R)) (congrFun hs x)
      rw [Finset.sum_apply, DirectSum.decompose_sum, DFinsupp.finsetSum_apply,
        AddSubmonoidClass.coe_finsetSum, Finset.sum_eq_single m (fun i _ hi =>
          DirectSum.decompose_of_mem_ne 𝒜 (hr i x) hi) (absurd hm),
        DirectSum.decompose_of_mem_same 𝒜 (hr m x)] at h1
      rw [h1, Pi.zero_apply, DirectSum.decompose_zero]
      rfl
    · rw [DFinsupp.notMem_support_iff.1 hm, ZeroMemClass.coe_zero]
  · intro q
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective q
    change algebraMap (R ⊗[k] R) (Functions A) t ∈ (DirectSum.coeAddMonoidHom (gradedPart 𝒜 A)).range
    induction t with
    | zero => rw [map_zero]; exact zero_mem _
    | add s t hs ht => rw [map_add]; exact add_mem hs ht
    | tmul f g =>
      rw [← DirectSum.sum_support_decompose 𝒜 f, ← DirectSum.sum_support_decompose 𝒜 g,
        TensorProduct.sum_tmul, map_sum]
      refine sum_mem fun i _ => ?_
      rw [TensorProduct.tmul_sum, map_sum]
      refine sum_mem fun j _ => ?_
      exact ⟨DirectSum.of (fun n => gradedPart 𝒜 A n) (i + j) ⟨_, AddSubgroup.subset_closure
        ⟨i, j, rfl, _, SetLike.coe_mem _, _, SetLike.coe_mem _, rfl⟩⟩,
        DirectSum.coeAddMonoidHom_of _ _ _⟩
end Graded

section Linear

variable {k : Type*} [Field k] {n : ℕ}

/-- Linear maps keep the degrees of polynomials. -/
theorem isWeightedHomogeneous_pullback (y : Module.End k (Fin n → k)) {c m : ℤ}
    {r : MvPolynomial (Fin n) k} (hr : r.IsWeightedHomogeneous (fun _ => c) m) :
    (pullback y r).IsWeightedHomogeneous (fun _ => c) m := by
  rw [r.as_sum, map_sum]
  refine (weightedHomogeneousSubmodule k (fun _ => c) m).sum_mem fun v hv => ?_
  rw [pullback, bind₁_monomial, ← hr (mem_support_iff.1 hv), ← zero_add (Finsupp.weight _ v)]
  refine (isWeightedHomogeneous_C _ _).mul ?_
  refine IsWeightedHomogeneous.prod _ _ (fun j => v j • c) fun j _ => IsWeightedHomogeneous.pow ?_ _
  exact IsWeightedHomogeneous.sum _ _ _ fun i _ =>
    isWeightedHomogeneous_monomial _ _ _ (by simp [Finsupp.weight_apply])

/-- **The source's case.** With the linear functions in degree two `R(A)` is graded, for every set
`A` of linear maps. -/
theorem isInternal_gradedPart_pullback (A : Set (Module.End k (Fin n → k))) :
    DirectSum.IsInternal
      (gradedPart (weightedHomogeneousSubmodule k fun _ => (2 : ℤ)) (pullback '' A)) := by
  have := weightedGradedAlgebra k fun _ : Fin n => (2 : ℤ)
  refine isInternal_gradedPart _ _ ?_
  rintro _ ⟨y, -, rfl⟩ i f hf
  exact isWeightedHomogeneous_pullback y hf

/-- On a line the function `1 ⊗ X` does not have degree zero. -/
theorem tmul_X_notMem : algebraMap (MvPolynomial (Fin 1) ℚ ⊗[ℚ] MvPolynomial (Fin 1) ℚ)
    (Functions {pullback (1 : Module.End ℚ (Fin 1 → ℚ))}) (1 ⊗ₜ X 0) ∉
      gradedPart (weightedHomogeneousSubmodule ℚ fun _ => (2 : ℤ)) {pullback 1} 0 := by
  have := weightedGradedAlgebra ℚ fun _ : Fin 1 => (2 : ℤ)
  intro h
  obtain ⟨t, ht, hr⟩ := exists_of_mem_gradedPart _ _ (by
    rintro _ rfl i f hf
    exact isWeightedHomogeneous_pullback 1 hf) h
  have h1 := hr ⟨_, rfl⟩
  rw [algebraMap_eq_iff.1 ht, restrict_tmul, one_mul, pullback_one] at h1
  have h2 := (isWeightedHomogeneous_X ℚ (fun _ => (2 : ℤ)) (0 : Fin 1)).inj_right (X_ne_zero 0) h1
  exact two_ne_zero h2

end Linear

section Geometry

variable {k : Type*} [Field k] {n : ℕ}

/-- Soergel's rule `r 1_y = 1_y r^y` in the bimodule `R(y)` of the graph `{(y v, v)}`. -/
theorem algebraMap_tmul_one (y : (Fin n → k) ≃ₗ[k] (Fin n → k)) (r : MvPolynomial (Fin n) k) :
    algebraMap (MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k)
        (Functions {pullback (y.symm : Module.End k (Fin n → k))}) (r ⊗ₜ 1) =
      algebraMap (MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) _
        (1 ⊗ₜ pullback (y : Module.End k (Fin n → k)) r) := by
  rw [algebraMap_eq_iff]
  refine funext fun x => ?_
  obtain ⟨_, rfl⟩ := x
  have h : (y : Module.End k (Fin n → k)) * (y.symm : Module.End k (Fin n → k)) = 1 :=
    LinearMap.ext fun v => y.apply_symm_apply v
  rw [restrict_tmul, restrict_tmul, map_one, mul_one, one_mul, ← AlgHom.comp_apply, ← pullback_mul,
    h, pullback_one, AlgHom.id_apply]

/-- Over an infinite field an element `t` of `R ⊗ R` vanishes in `R(A)` if and only if it vanishes
as a function on `V × V` at all the points `(y v, v)` with `y` in `A`. -/
theorem restrict_eq_zero_iff [Infinite k] (A : Set ((Fin n → k) ≃ₗ[k] (Fin n → k)))
    (t : MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin n) k) :
    restrict ((fun y => pullback (y.symm : Module.End k (Fin n → k))) '' A) t = 0 ↔
      ∀ y ∈ A, ∀ v, Algebra.TensorProduct.productMap (aeval (y v)) (aeval v) t = (0 : k) := by
  have h (y : (Fin n → k) ≃ₗ[k] (Fin n → k)) (v : Fin n → k) :
      (aeval (y v)).comp (Algebra.TensorProduct.productMap (AlgHom.id k _)
        (pullback (y.symm : Module.End k (Fin n → k)))) =
      Algebra.TensorProduct.productMap (aeval (y v)) (aeval v : MvPolynomial (Fin n) k →ₐ[k] k) := by
    ext j
    · simp
    · simp [aeval_eq_eval, eval_pullback]
  have h' (y : (Fin n → k) ≃ₗ[k] (Fin n → k)) : Algebra.TensorProduct.productMap (AlgHom.id k _)
      (pullback (y.symm : Module.End k (Fin n → k))) t = 0 ↔
        ∀ v, Algebra.TensorProduct.productMap (aeval (y v)) (aeval v) t = (0 : k) := by
    simp only [← h, AlgHom.comp_apply]
    refine ⟨fun h v => by rw [h, map_zero], fun h => MvPolynomial.funext fun v => ?_⟩
    rw [map_zero, ← h (y.symm v), y.apply_symm_apply, aeval_eq_eval]
  rw [_root_.funext_iff]
  constructor
  · exact fun H y hy => (h' y).1 (H ⟨_, y, hy, rfl⟩)
  · rintro H ⟨_, y, hy, rfl⟩
    exact (h' y).2 (H y hy)

/-- The union of the graphs of the identity and of `v ↦ -v` on a line is the pair of lines
`u² = v²` in the plane: there `u` and `v` are different functions with the same square. -/
theorem algebraMap_X_ne_and_eq (h2 : (2 : k) ≠ 0) :
    algebraMap (MvPolynomial (Fin 1) k ⊗[k] MvPolynomial (Fin 1) k)
        (Functions {pullback (1 : Module.End k (Fin 1 → k)), pullback (-1)}) (X 0 ⊗ₜ 1) ≠
      algebraMap (MvPolynomial (Fin 1) k ⊗[k] MvPolynomial (Fin 1) k) _ (1 ⊗ₜ X 0) ∧
    algebraMap (MvPolynomial (Fin 1) k ⊗[k] MvPolynomial (Fin 1) k)
        (Functions {pullback (1 : Module.End k (Fin 1 → k)), pullback (-1)}) (X 0 ⊗ₜ 1) ^ 2 =
      algebraMap (MvPolynomial (Fin 1) k ⊗[k] MvPolynomial (Fin 1) k) _ (1 ⊗ₜ X 0) ^ 2 := by
  have hX : pullback (-1 : Module.End k (Fin 1 → k)) (X 0) = -X 0 := by
    rw [pullback_X, Matrix.toMvPolynomial]
    simp [LinearMap.toMatrix'_apply, X]
  rw [Ne, ← map_pow, ← map_pow, algebraMap_eq_iff, algebraMap_eq_iff,
    Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow]
  constructor
  · intro h
    have h := congrFun h ⟨_, Or.inr rfl⟩
    rw [restrict_tmul, restrict_tmul, map_one, mul_one, one_mul, hX] at h
    have := congrArg (eval fun _ => 1) h
    simp only [eval_X, map_neg] at this
    exact h2 (by linear_combination this)
  · funext x
    obtain ⟨_, rfl | rfl⟩ := x
    · simp [restrict_tmul, pullback_one]
    · simp [restrict_tmul, hX]

/-- The function that is one on the first of two lines that meet and zero on the second is not
regular on their union. -/
theorem not_regular : ¬ ∃ t,
    restrict {pullback (1 : Module.End k (Fin 1 → k)), pullback (-1)} t ⟨_, Or.inl rfl⟩ = 1 ∧
    restrict {pullback (1 : Module.End k (Fin 1 → k)), pullback (-1)} t ⟨_, Or.inr rfl⟩ = 0 := by
  rintro ⟨t, h1, h2⟩
  have h : eval 0 (restrict {pullback (1 : Module.End k (Fin 1 → k)), pullback (-1)} t
        ⟨_, Or.inl rfl⟩) =
      eval 0 (restrict {pullback (1 : Module.End k (Fin 1 → k)), pullback (-1)} t
        ⟨_, Or.inr rfl⟩) := by
    clear h1 h2
    induction t with
    | zero => simp
    | tmul f g =>
      rw [restrict_tmul, restrict_tmul, map_mul, map_mul, eval_pullback, eval_pullback, map_zero,
        map_zero]
    | add s t hs ht => rw [map_add, Pi.add_apply, Pi.add_apply, map_add, map_add, hs, ht]
  rw [h1, h2] at h
  simp at h

end Geometry

end Published3.TwistedGraph.Sanity
