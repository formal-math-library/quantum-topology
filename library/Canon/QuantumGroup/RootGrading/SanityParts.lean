/-
Lemmas for the tests of the gradings of `U_h(𝔤)` and `U_q(𝔤)` by the root lattice.
-/
import Canon.QuantumGroup.RootGrading
import Canon.Hadic.Convergent.Sanity
import Canon.QuantumGroup.Grading.Sanity
import Canon.QuantumGroup.RootVector.Sanity
import Canon.Lemmas.QuantumGroup.UhRelations
import Canon.Lemmas.QuantumGroup.UhSl2Rep
import Canon.Lemmas.RootSystem.CartanDet

/-!
# Lemmas for the tests of the gradings of `U_h(𝔤)` and `U_q(𝔤)` by the root lattice

The tests of `Canon.QuantumGroup.RootGrading.Sanity` are stated for the triple
`QuantumGroup.rootGrading`; here its members `UhB.gradedPart` and `UhB.homogeneousPart` are
studied one at a time.

* The generators of `U_h(𝔤)` are homogeneous, the parts are closed, degrees add under
  products, and every element is a limit of sums of homogeneous elements.
* The class of a power series with homogeneous coefficients is homogeneous; so `K_i` and its
  inverse are of degree `0`.
* The grading does not depend on the normalisation of the Cartan generators.
* Homogeneous elements are weight vectors for the adjoint action of the Cartan generators;
  when the Cartan matrix is nondegenerate the converse holds, parts of different degrees meet
  in `0`, and the parts are independent.
* In rank one `E`, `F` and `1` are not zero.
* In `U_q(𝔤)` on the root lattice every `K γ` is a product of the `K (±α_i)`.
-/

namespace QuantumGroup

namespace RootGradingParts

open PowerSeries UhB Hadic.ConvergentSanity

section General

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)

/-! ### The generators are homogeneous -/

/-- A product of generators is homogeneous of the sum of their degrees. -/
theorem prod_generator_mem (l : List (I ⊕ I ⊕ I)) :
    (l.map (generator k C t)).prod ∈ gradedPart k C t (l.map symbolDegree).sum :=
  le_closure k _ (Submodule.subset_span ⟨l, rfl, rfl⟩)

/-- `E i` is homogeneous of degree `α_i`. -/
theorem E_mem (i : I) : E k C t i ∈ gradedPart k C t (Finsupp.single i 1) := by
  have h := prod_generator_mem k C t [Sum.inl i]
  simpa [generator, symbolDegree] using h

/-- `F i` is homogeneous of degree `-α_i`. -/
theorem F_mem (i : I) : F k C t i ∈ gradedPart k C t (-Finsupp.single i 1) := by
  have h := prod_generator_mem k C t [Sum.inr (Sum.inl i)]
  simpa [generator, symbolDegree] using h

/-- `H i` is homogeneous of degree `0`. -/
theorem H_mem (i : I) : H k C t i ∈ gradedPart k C t 0 := by
  have h := prod_generator_mem k C t [Sum.inr (Sum.inr i)]
  simpa [generator, symbolDegree] using h

/-- The unit is homogeneous of degree `0`. -/
theorem one_mem : (1 : UhB k C t) ∈ gradedPart k C t 0 := by
  have h := prod_generator_mem k C t []
  simpa using h

/-- The scalars are homogeneous of degree `0`. -/
theorem algebraMap_mem (r : k⟦X⟧) : algebraMap k⟦X⟧ (UhB k C t) r ∈ gradedPart k C t 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ (one_mem k C t)

/-! ### The parts are closed and multiply -/

/-- The part of degree `μ` is closed in the `h`-adic topology. -/
theorem closure_gradedPart (μ : I →₀ ℤ) :
    Hadic.closure k (gradedPart k C t μ) = gradedPart k C t μ :=
  closure_closure k _

variable {k C t} in
/-- The product of homogeneous elements of degrees `μ` and `ν` is homogeneous of degree
`μ + ν`. -/
theorem mul_mem {μ ν : I →₀ ℤ} {x y : UhB k C t} (hx : x ∈ gradedPart k C t μ)
    (hy : y ∈ gradedPart k C t ν) : x * y ∈ gradedPart k C t (μ + ν) := by
  intro n
  obtain ⟨a, ha, a', ha'⟩ := hx n
  obtain ⟨b, hb, b', hb'⟩ := hy n
  refine ⟨a * b, ?_, a' * y + a * b', ?_⟩
  · have h : Submodule.map₂ (LinearMap.mul k⟦X⟧ (UhB k C t))
        (Submodule.span k⟦X⟧ {x | ∃ l : List (I ⊕ I ⊕ I),
          (l.map symbolDegree).sum = μ ∧ x = (l.map (generator k C t)).prod})
        (Submodule.span k⟦X⟧ {x | ∃ l : List (I ⊕ I ⊕ I),
          (l.map symbolDegree).sum = ν ∧ x = (l.map (generator k C t)).prod}) ≤
        Submodule.span k⟦X⟧ {x | ∃ l : List (I ⊕ I ⊕ I),
          (l.map symbolDegree).sum = μ + ν ∧ x = (l.map (generator k C t)).prod} := by
      rw [Submodule.map₂_span_span, Submodule.span_le]
      rintro _ ⟨_, ⟨l₁, rfl, rfl⟩, _, ⟨l₂, rfl, rfl⟩, rfl⟩
      refine Submodule.subset_span ⟨l₁ ++ l₂, ?_, ?_⟩
      · rw [List.map_append, List.sum_append]
      · rw [List.map_append, List.prod_append]
        rfl
    exact h (Submodule.apply_mem_map₂ _ ha hb)
  · rw [smul_add, ← smul_mul_assoc, ← mul_smul_comm, ← ha', ← hb']
    noncomm_ring

/-- The parts of `U_h(𝔤)` form a grading by the root lattice: `1` has degree `0` and degrees
add under products. -/
instance gradedPart_gradedMonoid : SetLike.GradedMonoid (gradedPart k C t) where
  one_mem := one_mem k C t
  mul_mem := fun _ _ _ _ hx hy => mul_mem hx hy

/-- The commutator `E i * F i - F i * E i` is homogeneous of degree `0`. -/
theorem E_mul_F_sub_mem (i : I) :
    E k C t i * F k C t i - F k C t i * E k C t i ∈ gradedPart k C t 0 := by
  have h1 := mul_mem (E_mem k C t i) (F_mem k C t i)
  have h2 := mul_mem (F_mem k C t i) (E_mem k C t i)
  rw [add_neg_cancel] at h1
  rw [neg_add_cancel] at h2
  exact sub_mem h1 h2

/-- The twisted commutators `E i * E j - c • (E j * E i)`, such as the root vector
`E_i E_j - v⁻¹ E_j E_i` of the root `α_i + α_j` in type `A₂`, are homogeneous of degree
`α_i + α_j`. -/
theorem E_mul_E_sub_mem (i j : I) (c : k⟦X⟧) :
    E k C t i * E k C t j - c • (E k C t j * E k C t i) ∈
      gradedPart k C t (Finsupp.single i 1 + Finsupp.single j 1) := by
  have h1 := mul_mem (E_mem k C t i) (E_mem k C t j)
  have h2 := mul_mem (E_mem k C t j) (E_mem k C t i)
  rw [add_comm] at h2
  exact sub_mem h1 (Submodule.smul_mem _ c h2)

/-! ### Convergent series: the elements `K_i` -/

/-- The class in `U_h(𝔤)` of a power series over the free algebra is the limit of its partial
sums: the difference with the `n`-th partial sum is divisible by `hⁿ`. -/
theorem exists_mk_sub_sum (p : Pre k I) (n : ℕ) :
    ∃ y : UhB k C t, mk k C t p - ∑ m ∈ Finset.range n, (X : k⟦X⟧) ^ m •
      genHom k (E k C t) (F k C t) (H k C t) (coeff m p) = (X : k⟦X⟧) ^ n • y := by
  have h := algHom_mk (AlgHom.id k⟦X⟧ (UhB k C t)) p
  simp only [AlgHom.coe_id, id_eq] at h
  rw [h]
  exact Hadic.hsum_spec (X : k⟦X⟧) _ n

variable {k C t} in
/-- The class of a power series over the free algebra whose coefficients are all homogeneous of
degree `μ` is homogeneous of degree `μ`. -/
theorem mk_mem {μ : I →₀ ℤ} {p : Pre k I}
    (hp : ∀ m, genHom k (E k C t) (F k C t) (H k C t) (coeff m p) ∈ gradedPart k C t μ) :
    mk k C t p ∈ gradedPart k C t μ := by
  rw [← closure_gradedPart]
  intro n
  obtain ⟨y, hy⟩ := exists_mk_sub_sum k C t p n
  exact ⟨_, Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (hp m), y, hy⟩

/-- The value at `H i` of a polynomial is homogeneous of degree `0`. -/
theorem polyHom_H_mem (i : I) (f : Polynomial k) :
    polyHom k (H k C t i) f ∈ gradedPart k C t 0 := by
  induction f using Polynomial.induction_on with
  | C c =>
    rw [polyHom_C]
    exact algebraMap_mem k C t _
  | add f g hf hg =>
    rw [map_add]
    exact add_mem hf hg
  | monomial n c h =>
    rw [pow_succ, ← mul_assoc, map_mul, polyHom_X]
    have h1 := mul_mem h (H_mem k C t i)
    rwa [add_zero] at h1

/-- The value at `H i` of a power series with polynomial coefficients is homogeneous of degree
`0`. -/
theorem cartan_mem (i : I) (P : (Polynomial k)⟦X⟧) : cartan k C t i P ∈ gradedPart k C t 0 := by
  refine mk_mem fun m => ?_
  have h : genHom k (E k C t) (F k C t) (H k C t) (coeff m (preCartan k i P)) =
      polyHom k (H k C t i) (coeff m P) := by
    rw [← genHom_comp_aeval (E k C t) (F k C t) (H k C t) i]
    simp [preCartan]
  rw [h]
  exact polyHom_H_mem k C t i _

/-- The element `K_i = e^{d_i t h H_i}`, a series in `H i`, is homogeneous of degree `0`. -/
theorem K_mem (i : I) : (K k C t i : UhB k C t) ∈ gradedPart k C t 0 := by
  rw [K_val]
  exact cartan_mem k C t i _

/-- The inverse of `K_i` is homogeneous of degree `0`. -/
theorem K_inv_mem (i : I) :
    (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) ∈ gradedPart k C t 0 := by
  rw [K_inv_val]
  exact cartan_mem k C t i _

/-! ### Every element is a limit of sums of homogeneous elements -/

variable {k C t} in
/-- The sum of the parts is closed under products. -/
theorem mul_mem_iSup {x y : UhB k C t} (hx : x ∈ ⨆ μ, gradedPart k C t μ)
    (hy : y ∈ ⨆ μ, gradedPart k C t μ) : x * y ∈ ⨆ μ, gradedPart k C t μ := by
  refine Submodule.iSup_induction (gradedPart k C t) (motive := fun x => x * y ∈ _) hx
    (fun μ a ha => ?_) (by simp) (fun a b ha hb => by rw [add_mul]; exact add_mem ha hb)
  refine Submodule.iSup_induction (gradedPart k C t) (motive := fun y => a * y ∈ _) hy
    (fun ν b hb => ?_) (by simp) (fun b c hb hc => by rw [mul_add]; exact add_mem hb hc)
  exact Submodule.mem_iSup_of_mem _ (mul_mem ha hb)

/-- The value at the generators of a noncommutative polynomial is a sum of homogeneous
elements. -/
theorem genHom_mem_iSup (a : FreeAlgebra k (I ⊕ I ⊕ I)) :
    genHom k (E k C t) (F k C t) (H k C t) a ∈ ⨆ μ, gradedPart k C t μ := by
  induction a using FreeAlgebra.induction with
  | grade0 c =>
    rw [genHom_algebraMap]
    exact Submodule.mem_iSup_of_mem 0 (algebraMap_mem k C t _)
  | grade1 s =>
    rw [genHom_ι]
    rcases s with i | i | i
    · exact Submodule.mem_iSup_of_mem _ (E_mem k C t i)
    · exact Submodule.mem_iSup_of_mem _ (F_mem k C t i)
    · exact Submodule.mem_iSup_of_mem _ (H_mem k C t i)
  | mul a b ha hb =>
    rw [map_mul]
    exact mul_mem_iSup ha hb
  | add a b ha hb =>
    rw [map_add]
    exact add_mem ha hb

/-- Every element of `U_h(𝔤)` is a limit, in the `h`-adic topology, of sums of homogeneous
elements: the sum of the parts is dense. -/
theorem closure_iSup_gradedPart : Hadic.closure k (⨆ μ, gradedPart k C t μ) = ⊤ := by
  refine eq_top_iff.mpr fun x _ n => ?_
  obtain ⟨p, rfl⟩ := mk_surjective k C t x
  obtain ⟨y, hy⟩ := exists_mk_sub_sum k C t p n
  exact ⟨_, Submodule.sum_mem _ fun m _ =>
    Submodule.smul_mem _ _ (genHom_mem_iSup k C t _), y, hy⟩

/-! ### The normalisation of the Cartan generators -/

/-- The positive integers are invertible scalars. -/
theorem isUnit_natCast {n : ℕ} (hn : 0 < n) : IsUnit (n : k⟦X⟧) := by
  have h : IsUnit (algebraMap ℚ k⟦X⟧ (n : ℚ)) :=
    (Nat.cast_ne_zero.2 hn.ne' : (n : ℚ) ≠ 0).isUnit.map _
  rwa [map_natCast] at h

/-- A product of generators in which every `H i` is replaced by the source's Cartan generator
`H_α = d_i • H i`, `α = α_i`, is an invertible multiple of the product itself. -/
theorem exists_isUnit_prod_eq (l : List (I ⊕ I ⊕ I)) :
    ∃ c : k⟦X⟧, IsUnit c ∧
      (l.map (Sum.elim (E k C t) (Sum.elim (F k C t) fun i => (C.d i : k⟦X⟧) • H k C t i))).prod =
        c • (l.map (generator k C t)).prod := by
  induction l with
  | nil => exact ⟨1, isUnit_one, by simp⟩
  | cons s l ih =>
    obtain ⟨c, hc, h⟩ := ih
    simp only [List.map_cons, List.prod_cons, h]
    rcases s with i | i | i
    · exact ⟨c, hc, by simp [generator]⟩
    · exact ⟨c, hc, by simp [generator]⟩
    · exact ⟨(C.d i : k⟦X⟧) * c, (isUnit_natCast k (C.d_pos i)).mul hc, by
        simp only [generator, Sum.elim_inr]
        rw [smul_mul_assoc, mul_smul_comm, smul_smul]⟩

/-- The grading does not depend on the normalisation of the Cartan generators: the part of
degree `μ` is also the closure of the span of the products, of degrees adding up to `μ`, of
the `E i`, the `F i` and the source's Cartan generators `H_α = d_i • H i`, `α = α_i`. -/
theorem gradedPart_eq_closure_span_smul_H (μ : I →₀ ℤ) :
    gradedPart k C t μ = Hadic.closure k (Submodule.span k⟦X⟧ {x | ∃ l : List (I ⊕ I ⊕ I),
      (l.map symbolDegree).sum = μ ∧ x = (l.map (Sum.elim (E k C t)
        (Sum.elim (F k C t) fun i => (C.d i : k⟦X⟧) • H k C t i))).prod}) := by
  unfold gradedPart
  congr 1
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨l, rfl, rfl⟩
    obtain ⟨c, hc, h⟩ := exists_isUnit_prod_eq k C t l
    obtain ⟨u, rfl⟩ := hc
    have h1 : (l.map (generator k C t)).prod = ((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) •
        (l.map (Sum.elim (E k C t)
          (Sum.elim (F k C t) fun i => (C.d i : k⟦X⟧) • H k C t i))).prod := by
      rw [h, smul_smul, Units.inv_mul, one_smul]
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl, rfl⟩)
  · rintro _ ⟨l, rfl, rfl⟩
    obtain ⟨c, -, h⟩ := exists_isUnit_prod_eq k C t l
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl, rfl⟩)

/-! ### Homogeneous elements are weight vectors for the adjoint action -/

omit [Algebra ℚ k] in
/-- A linear map to a separated module that vanishes on a submodule vanishes on its closure. -/
theorem map_eq_zero_of_mem_closure {V W : Type*} [AddCommGroup V] [Module k⟦X⟧ V]
    [AddCommGroup W] [Module k⟦X⟧ W] [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) W]
    (φ : V →ₗ[k⟦X⟧] W) {S : Submodule k⟦X⟧ V} (hS : S ≤ LinearMap.ker φ) {x : V}
    (hx : x ∈ Hadic.closure k S) : φ x = 0 := by
  refine (Hadic.isHausdorff_span_iff (X : k⟦X⟧)).1 inferInstance _ fun n => ?_
  obtain ⟨w, hw, y, hy⟩ := hx n
  refine ⟨φ y, ?_⟩
  rw [← map_smul, ← hy, map_sub, LinearMap.mem_ker.1 (hS hw), sub_zero]

/-- A product of generators is a weight vector, of the weight of its degree, for the adjoint
action of the `H i`. -/
theorem prod_generator_mem_uhWeightSpace (l : List (I ⊕ I ⊕ I)) :
    (l.map (generator k C t)).prod ∈
      RootVectorSanity.uhWeightSpace k C t (l.map symbolDegree).sum := by
  induction l with
  | nil => exact SetLike.GradedOne.one_mem
  | cons s l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    refine SetLike.mul_mem_graded ?_ ih
    rcases s with i | i | i
    · exact RootVectorSanity.uh_E_mem_uhWeightSpace k C t i
    · exact RootVectorSanity.uh_F_mem_uhWeightSpace k C t i
    · intro j
      simp only [generator, symbolDegree, Sum.elim_inr]
      rw [Finsupp.sum_zero_index, zero_smul, sub_eq_zero]
      exact H_mul_H k C t j i

variable {k C t} in
/-- A homogeneous element `x` of degree `μ` is a weight vector of weight `μ` for the adjoint
action of the Cartan generators: `H_i x - x H_i = ⟨α_i^∨, μ⟩ x`, where
`⟨α_i^∨, μ⟩ = ∑_j μ_j a i j`. -/
theorem H_mul_sub_of_mem (i : I) {μ : I →₀ ℤ} {x : UhB k C t} (hx : x ∈ gradedPart k C t μ) :
    H k C t i * x - x * H k C t i = (μ.sum fun j n => n * C.cartan i j) • x := by
  have h := map_eq_zero_of_mem_closure k
    (LinearMap.mulLeft k⟦X⟧ (H k C t i) - LinearMap.mulRight k⟦X⟧ (H k C t i) -
      (μ.sum fun j n => n * C.cartan i j) • (LinearMap.id : UhB k C t →ₗ[k⟦X⟧] UhB k C t))
    (Submodule.span_le.2 ?_) hx
  · rwa [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, LinearMap.id_apply, sub_eq_zero] at h
  · rintro _ ⟨l, rfl, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      LinearMap.id_apply, sub_eq_zero]
    exact prod_generator_mem_uhWeightSpace k C t l i

variable {k C t} in
/-- The source's formula for homogeneous elements: `K_i x = v_i^{⟨α_i^∨, μ⟩} x K_i` for `x` of
degree `μ`, with `v_i = v^{d_i}` and `v = e^{t h}`; the exponent `d_i ⟨α_i^∨, μ⟩` is the value
`(α_i, μ)` of the invariant form. -/
theorem K_mul_of_mem (i : I) {μ : I →₀ ℤ} {x : UhB k C t} (hx : x ∈ gradedPart k C t μ) :
    (K k C t i : UhB k C t) * x =
      (((q k t ^ C.d i) ^ (μ.sum fun j n => n * C.cartan i j) : (k⟦X⟧)ˣ) : k⟦X⟧) •
        (x * K k C t i) := by
  rw [K_eq_cartanEval, q_pow_zpow_val]
  exact cartanEval_exp_mul_of_sub_eq_zsmul _ (H_mul_sub_of_mem i hx)

/-- The root vector `E_γ` at a position `r` of a word is homogeneous of the degree `γ_r`, the
root of that position: the source's `|E_γ| = γ`. -/
theorem posRootVector_mem [DecidableEq I] (w : List I) (r : Fin w.length) :
    posRootVector k C t w r ∈ gradedPart k C t (C.wordRoot w r) :=
  RootVectorSanity.rootVectorE_mem_graded (q k t) C (gradedPart k C t) (E k C t) (F k C t)
    (fun i => (K k C t i : UhB k C t)) (fun i => ((K k C t i)⁻¹ : (UhB k C t)ˣ))
    (E_mem k C t) (F_mem k C t) (K_mem k C t) (K_inv_mem k C t) w r

/-- The root vector `F_γ` at a position `r` of a word is homogeneous of degree `-γ_r`: the
source's `|F_γ| = -γ`. -/
theorem negRootVector_mem [DecidableEq I] (w : List I) (r : Fin w.length) :
    negRootVector k C t w r ∈ gradedPart k C t (-C.wordRoot w r) :=
  RootVectorSanity.rootVectorF_mem_graded (q k t) C (gradedPart k C t) (E k C t) (F k C t)
    (fun i => (K k C t i : UhB k C t)) (fun i => ((K k C t i)⁻¹ : (UhB k C t)ˣ))
    (E_mem k C t) (F_mem k C t) (K_mem k C t) (K_inv_mem k C t) w r

end General

section Projector

/-- In a module over a `ℚ`-algebra an element killed by a nonzero integer is zero. -/
theorem eq_zero_of_zsmul_eq_zero (R : Type*) {M : Type*} [CommRing R] [Algebra ℚ R]
    [AddCommGroup M] [Module R M] {m : ℤ} (hm : m ≠ 0) {x : M} (h : m • x = 0) : x = 0 := by
  have h1 : algebraMap ℚ R ((m : ℚ)⁻¹) • m • x = x := by
    rw [← Int.cast_smul_eq_zsmul R m x, smul_smul, ← map_intCast (algebraMap ℚ R) m, ← map_mul,
      inv_mul_cancel₀ (Int.cast_ne_zero.2 hm), map_one, one_smul]
  rw [← h1, h, smul_zero]

variable {J : Type*} {R M : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M] [Module R M]

/-- Joint eigenvectors with integer eigenvalues are separated by a linear map: for operators
`D j` on a module over a `ℚ`-algebra, a finite set `S` of families of integers and a family
`c₀`, some linear map fixes the joint eigenvectors of eigenvalues `c₀` and kills those of the
eigenvalues `c ≠ c₀` in `S`. -/
theorem exists_projector (D : J → M →ₗ[R] M) (S : Finset (J → ℤ)) (c₀ : J → ℤ) :
    ∃ P : M →ₗ[R] M, (∀ v, (∀ j, D j v = c₀ j • v) → P v = v) ∧
      ∀ c ∈ S, c ≠ c₀ → ∀ v, (∀ j, D j v = c j • v) → P v = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨LinearMap.id, fun _ _ => rfl, fun c hc => absurd hc (Finset.notMem_empty c)⟩
  | insert c S hcS ih =>
    obtain ⟨P, hP0, hP⟩ := ih
    by_cases hc : c = c₀
    · refine ⟨P, hP0, fun c' hc' hne v hv => ?_⟩
      rcases Finset.mem_insert.1 hc' with rfl | h'
      · exact absurd hc hne
      · exact hP c' h' hne v hv
    · obtain ⟨j, hj⟩ : ∃ j, c j ≠ c₀ j := by
        by_contra hcon
        exact hc (funext fun j => not_not.1 fun h => hcon ⟨j, h⟩)
      have hm : c₀ j - c j ≠ 0 := sub_ne_zero.2 (Ne.symm hj)
      obtain ⟨Q, hQ⟩ : ∃ Q : M →ₗ[R] M, ∀ (c' : J → ℤ) (v : M), D j v = c' j • v →
          Q v = algebraMap ℚ R (((c₀ j - c j : ℤ) : ℚ)⁻¹) • (c' j - c j) • v :=
        ⟨algebraMap ℚ R (((c₀ j - c j : ℤ) : ℚ)⁻¹) • (D j - c j • LinearMap.id),
          fun c' v hv => by
            rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
              LinearMap.id_apply, hv, ← sub_smul]⟩
      refine ⟨P.comp Q, fun v hv => ?_, fun c' hc' hne v hv => ?_⟩
      · rw [LinearMap.comp_apply, hQ c₀ v (hv j), ← Int.cast_smul_eq_zsmul R (c₀ j - c j) v,
          smul_smul, ← map_intCast (algebraMap ℚ R) (c₀ j - c j), ← map_mul,
          inv_mul_cancel₀ (Int.cast_ne_zero.2 hm), map_one, one_smul]
        exact hP0 v hv
      · rw [LinearMap.comp_apply, hQ c' v (hv j)]
        rcases Finset.mem_insert.1 hc' with rfl | h'
        · rw [sub_self, zero_smul, smul_zero, map_zero]
        · rw [map_smul, map_zsmul, hP c' h' hne v hv, smul_zero, smul_zero]

end Projector

section Nondegenerate

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧)

/-- When the Cartan matrix is nondegenerate, as in finite type, an element of the root lattice
is determined by its pairings `⟨α_i^∨, μ⟩ = ∑_j μ_j a i j` with the simple coroots. -/
theorem eq_of_sum_cartan_eq (hC : C.cartan.det ≠ 0) {μ ν : I →₀ ℤ}
    (h : ∀ i, (μ.sum fun j n => n * C.cartan i j) = ν.sum fun j n => n * C.cartan i j) :
    μ = ν := by
  have h1 : ∀ ξ : I →₀ ℤ, ∀ i, (ξ.sum fun j n => n * C.cartan i j) = (C.cartan.mulVec ξ) i :=
    fun ξ i => by
      rw [Finsupp.sum_fintype _ _ fun j => zero_mul _]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h2 : C.cartan.mulVec (⇑μ - ⇑ν) = 0 := by
    rw [Matrix.mulVec_sub, sub_eq_zero]
    exact funext fun i => by rw [← h1, ← h1, h i]
  exact DFunLike.coe_injective (sub_eq_zero.1 (Matrix.eq_zero_of_mulVec_eq_zero hC h2))

variable {k C t} in
/-- When the Cartan matrix is nondegenerate, as in finite type, a weight vector of weight `μ`
for the adjoint action of the Cartan generators is homogeneous of degree `μ`. -/
theorem mem_of_H_mul_sub (hC : C.cartan.det ≠ 0) {μ : I →₀ ℤ} {x : UhB k C t}
    (hx : ∀ i, H k C t i * x - x * H k C t i = (μ.sum fun j n => n * C.cartan i j) • x) :
    x ∈ gradedPart k C t μ := by
  classical
  rw [← closure_gradedPart]
  intro n
  have hdense : x ∈ Hadic.closure k (⨆ ν, gradedPart k C t ν) := by
    rw [closure_iSup_gradedPart]
    exact Submodule.mem_top
  obtain ⟨w, hw, y, hy⟩ := hdense n
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hw
  obtain ⟨P, hP0, hP⟩ := exists_projector
    (fun i => LinearMap.mulLeft k⟦X⟧ (H k C t i) - LinearMap.mulRight k⟦X⟧ (H k C t i))
    (f.support.image fun (ν : I →₀ ℤ) (i : I) => ν.sum fun j n => n * C.cartan i j)
    (fun i => μ.sum fun j n => n * C.cartan i j)
  have hPf : ∀ ν ∈ f.support, P (f ν) = if ν = μ then f μ else 0 := fun ν hν => by
    split_ifs with hνμ
    · subst hνμ
      exact hP0 _ fun i => H_mul_sub_of_mem i (hf ν)
    · exact hP _ (Finset.mem_image_of_mem _ hν)
        (fun h => hνμ (eq_of_sum_cartan_eq C hC fun i => congrFun h i)) _
        fun i => H_mul_sub_of_mem i (hf ν)
  have hPw : P (f.sum fun _ v => v) = f μ := by
    rw [Finsupp.sum, map_sum, Finset.sum_congr rfl hPf, Finset.sum_ite_eq' f.support μ]
    split_ifs with hμ
    · rfl
    · exact (Finsupp.notMem_support_iff.1 hμ).symm
  refine ⟨f μ, hf μ, P y, ?_⟩
  rw [← map_smul, ← hy, map_sub, hPw, hP0 x hx]

variable {k C t} in
/-- When the Cartan matrix is nondegenerate, as in finite type, the homogeneous elements of
degree `μ` are the weight vectors of weight `μ` for the adjoint action of the Cartan generators:
the source's description of the grading through the adjoint representation. -/
theorem mem_gradedPart_iff (hC : C.cartan.det ≠ 0) {μ : I →₀ ℤ} {x : UhB k C t} :
    x ∈ gradedPart k C t μ ↔
      ∀ i, H k C t i * x - x * H k C t i = (μ.sum fun j n => n * C.cartan i j) • x :=
  ⟨fun hx i => H_mul_sub_of_mem i hx, mem_of_H_mul_sub hC⟩

variable {k C t} in
/-- For a Cartan datum of finite type the homogeneous elements of degree `μ` are the weight
vectors of weight `μ` for the adjoint action of the Cartan generators. -/
theorem mem_gradedPart_iff_of_isFiniteType (hC : C.IsFiniteType) {μ : I →₀ ℤ} {x : UhB k C t} :
    x ∈ gradedPart k C t μ ↔
      ∀ i, H k C t i * x - x * H k C t i = (μ.sum fun j n => n * C.cartan i j) • x :=
  mem_gradedPart_iff hC.det_cartan_pos.ne'

/-- The source's own case: in the algebra `U_h(𝔤)` over `ℂ⟦h⟧` at `v = e^{h/2}`, for a Cartan
datum of finite type, the homogeneous elements of degree `μ` are the weight vectors of weight
`μ` for the adjoint action of the Cartan generators. -/
theorem mem_gradedPart_complex_iff (C : CartanDatum I) (hC : C.IsFiniteType) {μ : I →₀ ℤ}
    {x : UhB ℂ C (PowerSeries.C (1 / 2 : ℂ))} :
    x ∈ gradedPart ℂ C (PowerSeries.C (1 / 2 : ℂ)) μ ↔
      ∀ i, H ℂ C (PowerSeries.C (1 / 2 : ℂ)) i * x - x * H ℂ C (PowerSeries.C (1 / 2 : ℂ)) i =
        (μ.sum fun j n => n * C.cartan i j) • x :=
  mem_gradedPart_iff_of_isFiniteType hC

variable {k C t} in
/-- When the Cartan matrix is nondegenerate, as in finite type, an element that is homogeneous
of two different degrees is zero. -/
theorem eq_zero_of_mem_of_mem_of_ne (hC : C.cartan.det ≠ 0) {μ ν : I →₀ ℤ} (h : μ ≠ ν)
    {x : UhB k C t} (hμ : x ∈ gradedPart k C t μ) (hν : x ∈ gradedPart k C t ν) : x = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, (μ.sum fun j n => n * C.cartan i j) ≠ ν.sum fun j n => n * C.cartan i j := by
    by_contra hcon
    exact h (eq_of_sum_cartan_eq C hC fun i => not_not.1 fun h' => hcon ⟨i, h'⟩)
  refine eq_zero_of_zsmul_eq_zero k⟦X⟧ (sub_ne_zero.2 hi) ?_
  rw [sub_smul, ← H_mul_sub_of_mem i hμ, ← H_mul_sub_of_mem i hν, sub_self]

/-- When the Cartan matrix is nondegenerate, as in finite type, the homogeneous parts are
independent: each meets the sum of the others in `0`. -/
theorem iSupIndep_gradedPart (hC : C.cartan.det ≠ 0) : iSupIndep (gradedPart k C t) := by
  classical
  intro μ
  rw [Submodule.disjoint_def]
  intro x hxμ hx
  have hle : ⨆ ν, ⨆ (_ : ν ≠ μ), gradedPart k C t ν ≤
      ⨆ ν, (if ν = μ then ⊥ else gradedPart k C t ν : Submodule k⟦X⟧ (UhB k C t)) :=
    iSup₂_le fun ν hν => le_iSup_of_le ν (by rw [if_neg hν])
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 (hle hx)
  obtain ⟨P, hP0, hP⟩ := exists_projector
    (fun i => LinearMap.mulLeft k⟦X⟧ (H k C t i) - LinearMap.mulRight k⟦X⟧ (H k C t i))
    (f.support.image fun (ν : I →₀ ℤ) (i : I) => ν.sum fun j n => n * C.cartan i j)
    (fun i => μ.sum fun j n => n * C.cartan i j)
  have hPf : ∀ ν ∈ f.support, P (f ν) = 0 := fun ν hν => by
    have hfν := hf ν
    split_ifs at hfν with hνμ
    · rw [(Submodule.mem_bot _).1 hfν, map_zero]
    · exact hP _ (Finset.mem_image_of_mem _ hν)
        (fun h => hνμ (eq_of_sum_cartan_eq C hC fun i => congrFun h i)) _
        fun i => H_mul_sub_of_mem i hfν
  rw [← hP0 _ fun i => H_mul_sub_of_mem i hxμ, Finsupp.sum, map_sum]
  exact Finset.sum_eq_zero hPf

end Nondegenerate

section RankOne

variable {I : Type*} [Unique I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  [Nontrivial k] (C : CartanDatum I) (t : k⟦X⟧)

omit [DecidableEq I] in
/-- In rank one the generator `E` is not zero: it acts by a nonzero matrix in the vector
representation. -/
theorem E_ne_zero (i : I) : E k C t i ≠ 0 := fun h => by
  have h1 := congrArg (fun x => rankOneRep k C t x 0 1) h
  simp [rankOneRep_E] at h1

omit [DecidableEq I] in
/-- In rank one the generator `F` is not zero. -/
theorem F_ne_zero (i : I) : F k C t i ≠ 0 := fun h => by
  have h1 := congrArg (fun x => rankOneRep k C t x 1 0) h
  simp [rankOneRep_F] at h1

omit [DecidableEq I] in
/-- In rank one the algebra `U_h(𝔤)` is not zero. -/
theorem one_ne_zero : (1 : UhB k C t) ≠ 0 := fun h => by
  have h1 := congrArg (fun x => rankOneRep k C t x 0 0) h
  simp at h1

/-- The Cartan matrix of rank one is nondegenerate. -/
theorem det_cartan_ne_zero : C.cartan.det ≠ 0 := by
  rw [Matrix.det_unique, C.cartan_diag]
  norm_num

/-- In rank one the generator `E` is not homogeneous of degree `0`. -/
theorem E_notMem_gradedPart_zero (i : I) : E k C t i ∉ gradedPart k C t 0 := fun h =>
  E_ne_zero k C t i (eq_zero_of_mem_of_mem_of_ne (det_cartan_ne_zero C) (by simp)
    (E_mem k C t i) h)

/-- In rank one the generator `E` is not homogeneous of the degree `-α` of `F`. -/
theorem E_notMem_gradedPart_neg (i : I) :
    E k C t i ∉ gradedPart k C t (-Finsupp.single i 1) := fun h =>
  E_ne_zero k C t i (eq_zero_of_mem_of_mem_of_ne (det_cartan_ne_zero C)
    (fun h' => by simpa using DFunLike.congr_fun h' i) (E_mem k C t i) h)

/-- In rank one the generator `E` is not homogeneous of degree `2α`. -/
theorem E_notMem_gradedPart_two (i : I) :
    E k C t i ∉ gradedPart k C t (Finsupp.single i 2) := fun h =>
  E_ne_zero k C t i (eq_zero_of_mem_of_mem_of_ne (det_cartan_ne_zero C)
    (fun h' => by simpa using DFunLike.congr_fun h' i) (E_mem k C t i) h)

/-- In rank one the generator `F` is not homogeneous of the degree `α` of `E`. -/
theorem F_notMem_gradedPart_pos (i : I) :
    F k C t i ∉ gradedPart k C t (Finsupp.single i 1) := fun h =>
  F_ne_zero k C t i (eq_zero_of_mem_of_mem_of_ne (det_cartan_ne_zero C)
    (fun h' => by simpa using DFunLike.congr_fun h' i) (F_mem k C t i) h)

/-- In rank one the unit is homogeneous of degree `0` only. -/
theorem one_notMem_gradedPart {μ : I →₀ ℤ} (hμ : μ ≠ 0) : (1 : UhB k C t) ∉ gradedPart k C t μ :=
  fun h => one_ne_zero k C t (eq_zero_of_mem_of_mem_of_ne (det_cartan_ne_zero C) hμ h
    (one_mem k C t))

end RankOne

/-! ### The torus part of `U_q(𝔤)` -/

section Uq

variable {I : Type*} (k : Type*) [Field k] (q : kˣ) (C : CartanDatum I)

/-- Every `K γ` is a product of the source's generators `K_α^{±1} = K (±α_i)`: it belongs to
the subalgebra that they generate. -/
theorem uq_K_mem_adjoin (γ : I →₀ ℤ) :
    Uq.K k q (RootDatum.rootLattice C) γ ∈ Algebra.adjoin k
      (Set.range (fun i => Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1)) ∪
        Set.range fun i => Uq.K k q (RootDatum.rootLattice C) (-Finsupp.single i 1)) := by
  induction γ using Finsupp.induction_linear with
  | zero =>
    rw [Uq.K_zero]
    exact Subalgebra.one_mem _
  | add a b ha hb =>
    rw [← Uq.K_mul_K]
    exact Subalgebra.mul_mem _ ha hb
  | single i n =>
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · have h : (Finsupp.single i (m : ℤ) : I →₀ ℤ) = m • Finsupp.single i 1 := by simp
      rw [h, Uq.K_nsmul]
      exact pow_mem (Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_range_self i))) m
    · have h : (Finsupp.single i (-(m : ℤ)) : I →₀ ℤ) = m • -Finsupp.single i 1 := by simp
      rw [h, Uq.K_nsmul]
      exact pow_mem (Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_range_self i))) m

end Uq

end RootGradingParts

end QuantumGroup
