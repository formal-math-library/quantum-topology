/-
Tests for the gradings of `U_h(𝔤)` and `U_q(𝔤)` by the root lattice.
-/
import Canon.QuantumGroup.RootGrading
import Canon.QuantumGroup.RootGrading.SanityParts

/-!
# Tests for the gradings of `U_h(𝔤)` and `U_q(𝔤)` by the root lattice

The triple `rootGrading k C t L q` has the members `.1`, the parts of `U_h(𝔤)`; `.2.1`, the
elements of a given degree of a subset of `U_h(𝔤)`; and `.2.2`, the parts of `U_q(𝔤)`.

For the `h`-adic algebra `U_h(𝔤)`:

* the generators are homogeneous: `E i` of degree `α_i`, `F i` of degree `-α_i`, `H i` and the
  scalars of degree `0`; the parts are closed, degrees add under products, and every element is
  a limit of sums of homogeneous elements;
* the series `K_i = e^{d_i t h H_i}` and its inverse are homogeneous of degree `0`, and so is
  the class of every power series with homogeneous coefficients;
* the grading does not depend on the normalisation of the Cartan generators;
* a homogeneous element `x` of degree `μ` is a weight vector for the adjoint action,
  `H_i x - x H_i = ⟨α_i^∨, μ⟩ x`, and satisfies the source's formula
  `K_i x = v_i^{⟨α_i^∨, μ⟩} x K_i`; the root vectors `E_γ`, `F_γ` have the degrees `γ`, `-γ`;
* when the Cartan matrix is nondegenerate, as in finite type, the homogeneous elements of
  degree `μ` are exactly the weight vectors of weight `μ` for the adjoint action, parts of
  different degrees meet in `0`, and the parts are independent;
* in rank one `E` is not of degree `0`, `-α` or `2α`, `F` is not of degree `α`, and `1` is of
  degree `0` only.

For the elements of degree `μ` of a subset `A` of `U_h(𝔤)`: they belong to `A`, the whole
algebra gives the part of degree `μ`, in a subalgebra degrees add under products, and the set
`{1, E, F}` in rank one has `E`, `1`, `F` and nothing in the degrees `α`, `0`, `-α` and `2α`.

For `U_q(𝔤)` on the root lattice: `E i`, `F i`, `K γ` have the degrees `α_i`, `-α_i`, `0`; the
parts make `U_q(𝔤)` a graded algebra, in particular over `ℂ(v)` at the parameter `v`; a
homogeneous element `x` of degree `μ` satisfies `K_γ x = q^{(γ, μ)} x K_γ`; in rank one `E` is
not of degree `0` or `-α`.
-/

namespace QuantumGroup

namespace RootGradingSanity

open PowerSeries UhB

section Hadic

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)
  (L : Type*) [Field L] (q : Lˣ)

/-! ### The generators of `U_h(𝔤)` are homogeneous -/

/-- `E i` is homogeneous of degree `α_i`. -/
theorem E_mem (i : I) : E k C t i ∈ (rootGrading k C t L q).1 (Finsupp.single i 1) :=
  RootGradingParts.E_mem k C t i

/-- `F i` is homogeneous of degree `-α_i`. -/
theorem F_mem (i : I) : F k C t i ∈ (rootGrading k C t L q).1 (-Finsupp.single i 1) :=
  RootGradingParts.F_mem k C t i

/-- `H i` is homogeneous of degree `0`. -/
theorem H_mem (i : I) : H k C t i ∈ (rootGrading k C t L q).1 0 :=
  RootGradingParts.H_mem k C t i

/-- The unit is homogeneous of degree `0`. -/
theorem one_mem : (1 : UhB k C t) ∈ (rootGrading k C t L q).1 0 :=
  RootGradingParts.one_mem k C t

/-- The scalars are homogeneous of degree `0`. -/
theorem algebraMap_mem (r : k⟦X⟧) :
    algebraMap k⟦X⟧ (UhB k C t) r ∈ (rootGrading k C t L q).1 0 :=
  RootGradingParts.algebraMap_mem k C t r

/-! ### The parts are closed and multiply -/

/-- The part of degree `μ` is closed in the `h`-adic topology. -/
theorem closure_gradedPart (μ : I →₀ ℤ) :
    Hadic.closure k ((rootGrading k C t L q).1 μ) = (rootGrading k C t L q).1 μ :=
  RootGradingParts.closure_gradedPart k C t μ

variable {k C t L q} in
/-- The product of homogeneous elements of degrees `μ` and `ν` is homogeneous of degree
`μ + ν`. -/
theorem mul_mem {μ ν : I →₀ ℤ} {x y : UhB k C t} (hx : x ∈ (rootGrading k C t L q).1 μ)
    (hy : y ∈ (rootGrading k C t L q).1 ν) : x * y ∈ (rootGrading k C t L q).1 (μ + ν) :=
  RootGradingParts.mul_mem hx hy

/-- The parts of `U_h(𝔤)` form a grading by the root lattice: `1` has degree `0` and degrees
add under products. -/
theorem gradedMonoid : SetLike.GradedMonoid (rootGrading k C t L q).1 :=
  RootGradingParts.gradedPart_gradedMonoid k C t

/-- The commutator `E i * F i - F i * E i` is homogeneous of degree `0`. -/
theorem E_mul_F_sub_mem (i : I) :
    E k C t i * F k C t i - F k C t i * E k C t i ∈ (rootGrading k C t L q).1 0 :=
  RootGradingParts.E_mul_F_sub_mem k C t i

/-- The twisted commutators `E i * E j - c • (E j * E i)`, such as the root vector
`E_i E_j - v⁻¹ E_j E_i` of the root `α_i + α_j` in type `A₂`, are homogeneous of degree
`α_i + α_j`. -/
theorem E_mul_E_sub_mem (i j : I) (c : k⟦X⟧) :
    E k C t i * E k C t j - c • (E k C t j * E k C t i) ∈
      (rootGrading k C t L q).1 (Finsupp.single i 1 + Finsupp.single j 1) :=
  RootGradingParts.E_mul_E_sub_mem k C t i j c

/-! ### Convergent series: the elements `K_i` -/

variable {k C t} in
/-- The class of a power series over the free algebra whose coefficients are all homogeneous of
degree `μ` is homogeneous of degree `μ`. -/
theorem mk_mem {μ : I →₀ ℤ} {p : Pre k I}
    (hp : ∀ m, genHom k (E k C t) (F k C t) (H k C t) (coeff m p) ∈
      (rootGrading k C t L q).1 μ) :
    mk k C t p ∈ (rootGrading k C t L q).1 μ :=
  RootGradingParts.mk_mem hp

/-- The element `K_i = e^{d_i t h H_i}`, a series in `H i`, is homogeneous of degree `0`. -/
theorem K_mem (i : I) : (K k C t i : UhB k C t) ∈ (rootGrading k C t L q).1 0 :=
  RootGradingParts.K_mem k C t i

/-- The inverse of `K_i` is homogeneous of degree `0`. -/
theorem K_inv_mem (i : I) :
    (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) ∈ (rootGrading k C t L q).1 0 :=
  RootGradingParts.K_inv_mem k C t i

/-- Every element of `U_h(𝔤)` is a limit, in the `h`-adic topology, of sums of homogeneous
elements: the sum of the parts is dense. -/
theorem closure_iSup_gradedPart :
    Hadic.closure k (⨆ μ, (rootGrading k C t L q).1 μ) = ⊤ :=
  RootGradingParts.closure_iSup_gradedPart k C t

/-- The grading does not depend on the normalisation of the Cartan generators: the part of
degree `μ` is also the closure of the span of the products, of degrees adding up to `μ`, of
the `E i`, the `F i` and the source's Cartan generators `H_α = d_i • H i`, `α = α_i`. -/
theorem gradedPart_eq_closure_span_smul_H (μ : I →₀ ℤ) :
    (rootGrading k C t L q).1 μ =
      Hadic.closure k (Submodule.span k⟦X⟧ {x | ∃ l : List (I ⊕ I ⊕ I),
        (l.map symbolDegree).sum = μ ∧ x = (l.map (Sum.elim (E k C t)
          (Sum.elim (F k C t) fun i => (C.d i : k⟦X⟧) • H k C t i))).prod}) :=
  RootGradingParts.gradedPart_eq_closure_span_smul_H k C t μ

/-! ### Homogeneous elements are weight vectors for the adjoint action -/

variable {k C t L q} in
/-- A homogeneous element `x` of degree `μ` is a weight vector of weight `μ` for the adjoint
action of the Cartan generators: `H_i x - x H_i = ⟨α_i^∨, μ⟩ x`, where
`⟨α_i^∨, μ⟩ = ∑_j μ_j a i j`. -/
theorem H_mul_sub_of_mem (i : I) {μ : I →₀ ℤ} {x : UhB k C t}
    (hx : x ∈ (rootGrading k C t L q).1 μ) :
    H k C t i * x - x * H k C t i = (μ.sum fun j n => n * C.cartan i j) • x :=
  RootGradingParts.H_mul_sub_of_mem i hx

variable {k C t L q} in
/-- The source's formula for homogeneous elements: `K_i x = v_i^{⟨α_i^∨, μ⟩} x K_i` for `x` of
degree `μ`, with `v_i = v^{d_i}` and `v = e^{t h}`; the exponent `d_i ⟨α_i^∨, μ⟩` is the value
`(α_i, μ)` of the invariant form. -/
theorem K_mul_of_mem (i : I) {μ : I →₀ ℤ} {x : UhB k C t}
    (hx : x ∈ (rootGrading k C t L q).1 μ) :
    (K k C t i : UhB k C t) * x =
      (((UhB.q k t ^ C.d i) ^ (μ.sum fun j n => n * C.cartan i j) : (k⟦X⟧)ˣ) : k⟦X⟧) •
        (x * K k C t i) :=
  RootGradingParts.K_mul_of_mem i hx

/-- The root vector `E_γ` at a position `r` of a word is homogeneous of the degree `γ_r`, the
root of that position: the source's `|E_γ| = γ`. -/
theorem posRootVector_mem [DecidableEq I] (w : List I) (r : Fin w.length) :
    posRootVector k C t w r ∈ (rootGrading k C t L q).1 (C.wordRoot w r) :=
  RootGradingParts.posRootVector_mem k C t w r

/-- The root vector `F_γ` at a position `r` of a word is homogeneous of degree `-γ_r`: the
source's `|F_γ| = -γ`. -/
theorem negRootVector_mem [DecidableEq I] (w : List I) (r : Fin w.length) :
    negRootVector k C t w r ∈ (rootGrading k C t L q).1 (-C.wordRoot w r) :=
  RootGradingParts.negRootVector_mem k C t w r

/-! ### Nondegenerate Cartan matrices: the adjoint representation -/

variable {k C t} in
/-- When the Cartan matrix is nondegenerate, as in finite type, the homogeneous elements of
degree `μ` are the weight vectors of weight `μ` for the adjoint action of the Cartan generators:
the source's description of the grading through the adjoint representation. -/
theorem mem_gradedPart_iff [Fintype I] [DecidableEq I] (hC : C.cartan.det ≠ 0) {μ : I →₀ ℤ}
    {x : UhB k C t} :
    x ∈ (rootGrading k C t L q).1 μ ↔
      ∀ i, H k C t i * x - x * H k C t i = (μ.sum fun j n => n * C.cartan i j) • x :=
  RootGradingParts.mem_gradedPart_iff hC

variable {k C t} in
/-- For a Cartan datum of finite type the homogeneous elements of degree `μ` are the weight
vectors of weight `μ` for the adjoint action of the Cartan generators. -/
theorem mem_gradedPart_iff_of_isFiniteType [Fintype I] [DecidableEq I] (hC : C.IsFiniteType)
    {μ : I →₀ ℤ} {x : UhB k C t} :
    x ∈ (rootGrading k C t L q).1 μ ↔
      ∀ i, H k C t i * x - x * H k C t i = (μ.sum fun j n => n * C.cartan i j) • x :=
  RootGradingParts.mem_gradedPart_iff_of_isFiniteType hC

/-- The source's own case: in the algebra `U_h(𝔤)` over `ℂ⟦h⟧` at `v = e^{h/2}`, for a Cartan
datum of finite type, the homogeneous elements of degree `μ` are the weight vectors of weight
`μ` for the adjoint action of the Cartan generators. -/
theorem mem_gradedPart_complex_iff [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (hC : C.IsFiniteType) {μ : I →₀ ℤ} {x : UhB ℂ C (PowerSeries.C (1 / 2 : ℂ))} :
    x ∈ (rootGrading ℂ C (PowerSeries.C (1 / 2 : ℂ)) L q).1 μ ↔
      ∀ i, H ℂ C (PowerSeries.C (1 / 2 : ℂ)) i * x - x * H ℂ C (PowerSeries.C (1 / 2 : ℂ)) i =
        (μ.sum fun j n => n * C.cartan i j) • x :=
  RootGradingParts.mem_gradedPart_complex_iff C hC

variable {k C t L q} in
/-- When the Cartan matrix is nondegenerate, as in finite type, an element that is homogeneous
of two different degrees is zero. -/
theorem eq_zero_of_mem_of_mem_of_ne [Fintype I] [DecidableEq I] (hC : C.cartan.det ≠ 0)
    {μ ν : I →₀ ℤ} (h : μ ≠ ν) {x : UhB k C t} (hμ : x ∈ (rootGrading k C t L q).1 μ)
    (hν : x ∈ (rootGrading k C t L q).1 ν) : x = 0 :=
  RootGradingParts.eq_zero_of_mem_of_mem_of_ne hC h hμ hν

/-- When the Cartan matrix is nondegenerate, as in finite type, the homogeneous parts are
independent: each meets the sum of the others in `0`. -/
theorem iSupIndep_gradedPart [Fintype I] [DecidableEq I] (hC : C.cartan.det ≠ 0) :
    iSupIndep (rootGrading k C t L q).1 :=
  RootGradingParts.iSupIndep_gradedPart k C t hC

end Hadic

/-! ### Rank one: elements that are not homogeneous of a given degree -/

section RankOne

variable {I : Type*} [Unique I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  [Nontrivial k] (C : CartanDatum I) (t : k⟦X⟧) (L : Type*) [Field L] (q : Lˣ)

/-- In rank one the generator `E` is not homogeneous of degree `0`. -/
theorem E_notMem_gradedPart_zero (i : I) : E k C t i ∉ (rootGrading k C t L q).1 0 :=
  RootGradingParts.E_notMem_gradedPart_zero k C t i

/-- In rank one the generator `E` is not homogeneous of the degree `-α` of `F`. -/
theorem E_notMem_gradedPart_neg (i : I) :
    E k C t i ∉ (rootGrading k C t L q).1 (-Finsupp.single i 1) :=
  RootGradingParts.E_notMem_gradedPart_neg k C t i

/-- In rank one the generator `E` is not homogeneous of degree `2α`. -/
theorem E_notMem_gradedPart_two (i : I) :
    E k C t i ∉ (rootGrading k C t L q).1 (Finsupp.single i 2) :=
  RootGradingParts.E_notMem_gradedPart_two k C t i

/-- In rank one the generator `F` is not homogeneous of the degree `α` of `E`. -/
theorem F_notMem_gradedPart_pos (i : I) :
    F k C t i ∉ (rootGrading k C t L q).1 (Finsupp.single i 1) :=
  RootGradingParts.F_notMem_gradedPart_pos k C t i

/-- In rank one the unit is homogeneous of degree `0` only. -/
theorem one_notMem_gradedPart {μ : I →₀ ℤ} (hμ : μ ≠ 0) :
    (1 : UhB k C t) ∉ (rootGrading k C t L q).1 μ :=
  RootGradingParts.one_notMem_gradedPart k C t hμ

end RankOne

/-! ### The homogeneous elements of a subset of `U_h(𝔤)` -/

section HomogeneousPart

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)
  (L : Type*) [Field L] (q : Lˣ)

/-- The elements of degree `μ` of the whole algebra form the part of degree `μ`. -/
theorem homogeneousPart_univ (μ : I →₀ ℤ) :
    (rootGrading k C t L q).2.1 Set.univ μ = (rootGrading k C t L q).1 μ :=
  Set.univ_inter _

variable {k C t} in
/-- The elements of degree `μ` of a subset belong to the subset. -/
theorem homogeneousPart_subset (A : Set (UhB k C t)) (μ : I →₀ ℤ) :
    (rootGrading k C t L q).2.1 A μ ⊆ A :=
  Set.inter_subset_left

variable {k C t} in
/-- The elements of degree `μ` of a subset are among those of a larger subset. -/
theorem homogeneousPart_mono {A B : Set (UhB k C t)} (h : A ⊆ B) (μ : I →₀ ℤ) :
    (rootGrading k C t L q).2.1 A μ ⊆ (rootGrading k C t L q).2.1 B μ :=
  Set.inter_subset_inter_left _ h

variable {k C t L q} in
/-- An element of degree `μ` of a subset is a weight vector of weight `μ` for the adjoint
action of the Cartan generators. -/
theorem H_mul_sub_of_mem_homogeneousPart (i : I) {A : Set (UhB k C t)} {μ : I →₀ ℤ}
    {x : UhB k C t} (hx : x ∈ (rootGrading k C t L q).2.1 A μ) :
    H k C t i * x - x * H k C t i = (μ.sum fun j n => n * C.cartan i j) • x :=
  RootGradingParts.H_mul_sub_of_mem i hx.2

variable {k C t L q} in
/-- In a subalgebra the product of elements of degrees `μ` and `ν` is an element of degree
`μ + ν`. -/
theorem mul_mem_homogeneousPart (A : Subalgebra k⟦X⟧ (UhB k C t)) {μ ν : I →₀ ℤ}
    {x y : UhB k C t} (hx : x ∈ (rootGrading k C t L q).2.1 A μ)
    (hy : y ∈ (rootGrading k C t L q).2.1 A ν) :
    x * y ∈ (rootGrading k C t L q).2.1 A (μ + ν) :=
  ⟨A.mul_mem hx.1 hy.1, RootGradingParts.mul_mem hx.2 hy.2⟩

variable {k C t} in
/-- The elements of degree `μ` of a submodule form a submodule. -/
theorem homogeneousPart_submodule (A : Submodule k⟦X⟧ (UhB k C t)) (μ : I →₀ ℤ) :
    ∃ B : Submodule k⟦X⟧ (UhB k C t),
      (B : Set (UhB k C t)) = (rootGrading k C t L q).2.1 A μ :=
  ⟨A ⊓ (rootGrading k C t L q).1 μ, rfl⟩

/-- The generator `E i` is an element of degree `α_i` of any subset that contains it. -/
theorem E_mem_homogeneousPart (i : I) {A : Set (UhB k C t)} (hA : E k C t i ∈ A) :
    E k C t i ∈ (rootGrading k C t L q).2.1 A (Finsupp.single i 1) :=
  ⟨hA, RootGradingParts.E_mem k C t i⟩

/-- In rank one the set `{1, E, F}` has the element `E` in degree `α`, the element `1` in degree
`0`, the element `F` in degree `-α`, and no element in degree `2α`. -/
theorem homogeneousPart_triple {I : Type*} [Unique I] [DecidableEq I] (k : Type*) [CommRing k]
    [Algebra ℚ k] [Nontrivial k] (C : CartanDatum I) (t : k⟦X⟧) (L : Type*) [Field L] (q : Lˣ)
    (i : I) :
    (rootGrading k C t L q).2.1 {1, E k C t i, F k C t i} (Finsupp.single i 1) = {E k C t i} ∧
      (rootGrading k C t L q).2.1 {1, E k C t i, F k C t i} 0 = {1} ∧
      (rootGrading k C t L q).2.1 {1, E k C t i, F k C t i} (-Finsupp.single i 1) =
        {F k C t i} ∧
      (rootGrading k C t L q).2.1 {1, E k C t i, F k C t i} (Finsupp.single i 2) = ∅ := by
  have hdet := RootGradingParts.det_cartan_ne_zero C
  have h1 : (Finsupp.single i 1 : I →₀ ℤ) ≠ 0 := by simp
  have h2 : (Finsupp.single i 1 : I →₀ ℤ) ≠ -Finsupp.single i 1 := fun h' => by
    simpa using DFunLike.congr_fun h' i
  have h3 : (Finsupp.single i 2 : I →₀ ℤ) ≠ 0 := by simp
  have h4 : (Finsupp.single i 2 : I →₀ ℤ) ≠ Finsupp.single i 1 := fun h' => by
    simpa using DFunLike.congr_fun h' i
  have h5 : (Finsupp.single i 2 : I →₀ ℤ) ≠ -Finsupp.single i 1 := fun h' => by
    simpa using DFunLike.congr_fun h' i
  have key : ∀ {μ ν : I →₀ ℤ} {x : UhB k C t}, μ ≠ ν → x ≠ 0 → x ∈ gradedPart k C t ν →
      x ∉ gradedPart k C t μ := fun hne hx hν hμ =>
    hx (RootGradingParts.eq_zero_of_mem_of_mem_of_ne hdet hne hμ hν)
  have hE := RootGradingParts.E_mem k C t i
  have hF := RootGradingParts.F_mem k C t i
  have h0 := RootGradingParts.one_mem k C t
  have hE0 := RootGradingParts.E_ne_zero k C t i
  have hF0 := RootGradingParts.F_ne_zero k C t i
  have h10 := RootGradingParts.one_ne_zero k C t
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x
    simp only [rootGrading, homogeneousPart, Set.mem_inter_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, SetLike.mem_coe]
    constructor
    · rintro ⟨rfl | rfl | rfl, hx⟩
      · exact absurd hx (key h1 h10 h0)
      · rfl
      · exact absurd hx (key h2 hF0 hF)
    · rintro rfl
      exact ⟨Or.inr (Or.inl rfl), hE⟩
  · ext x
    simp only [rootGrading, homogeneousPart, Set.mem_inter_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, SetLike.mem_coe]
    constructor
    · rintro ⟨rfl | rfl | rfl, hx⟩
      · rfl
      · exact absurd hx (key h1.symm hE0 hE)
      · exact absurd hx (key (neg_ne_zero.2 h1).symm hF0 hF)
    · rintro rfl
      exact ⟨Or.inl rfl, h0⟩
  · ext x
    simp only [rootGrading, homogeneousPart, Set.mem_inter_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, SetLike.mem_coe]
    constructor
    · rintro ⟨rfl | rfl | rfl, hx⟩
      · exact absurd hx (key (neg_ne_zero.2 h1) h10 h0)
      · exact absurd hx (key h2.symm hE0 hE)
      · rfl
    · rintro rfl
      exact ⟨Or.inr (Or.inr rfl), hF⟩
  · ext x
    simp only [rootGrading, homogeneousPart, Set.mem_inter_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, SetLike.mem_coe, Set.mem_empty_iff_false, iff_false]
    rintro ⟨rfl | rfl | rfl, hx⟩
    · exact key h3 h10 h0 hx
    · exact key h4 hE0 hE hx
    · exact key h5 hF0 hF hx

end HomogeneousPart

/-! ### The grading of `U_q(𝔤)` -/

section Uq

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)
  (L : Type*) [Field L] (q : Lˣ)

/-- `E i` is homogeneous of degree `α_i`. -/
theorem uq_E_mem (i : I) :
    Uq.E L q (RootDatum.rootLattice C) i ∈ (rootGrading k C t L q).2.2 (Finsupp.single i 1) :=
  GradingSanity.E_mem i

/-- `F i` is homogeneous of degree `-α_i`. -/
theorem uq_F_mem (i : I) :
    Uq.F L q (RootDatum.rootLattice C) i ∈ (rootGrading k C t L q).2.2 (-Finsupp.single i 1) :=
  GradingSanity.F_mem i

/-- `K γ` is homogeneous of degree `0` for every `γ` in the root lattice; in particular the
source's `K_α^{±1} = K (±α_i)` are. -/
theorem uq_K_mem (γ : I →₀ ℤ) :
    Uq.K L q (RootDatum.rootLattice C) γ ∈ (rootGrading k C t L q).2.2 0 :=
  GradingSanity.K_mem γ

/-- The unit is homogeneous of degree `0`. -/
theorem uq_one_mem : (1 : Uq L q (RootDatum.rootLattice C)) ∈ (rootGrading k C t L q).2.2 0 :=
  GradingSanity.one_mem

variable {k C t L q} in
/-- The product of homogeneous elements of degrees `μ` and `ν` is homogeneous of degree
`μ + ν`. -/
theorem uq_mul_mem {μ ν : I →₀ ℤ} {x y : Uq L q (RootDatum.rootLattice C)}
    (hx : x ∈ (rootGrading k C t L q).2.2 μ) (hy : y ∈ (rootGrading k C t L q).2.2 ν) :
    x * y ∈ (rootGrading k C t L q).2.2 (μ + ν) :=
  GradingSanity.mul_mem hx hy

/-- The parts make `U_q(𝔤)` an algebra graded by the root lattice: every element is a sum of
homogeneous elements in exactly one way. -/
theorem uq_nonempty_gradedAlgebra [DecidableEq I] :
    Nonempty (GradedAlgebra (rootGrading k C t L q).2.2) :=
  GradingSanity.nonempty_gradedAlgebra

variable {k C t L q} in
/-- The source's formula for homogeneous elements: `K_γ x = q^{(γ, μ)} x K_γ` for `x` of degree
`μ` and every `γ` in the root lattice, where `(γ, μ) = ∑ i, μ_i (α_i, γ)` is the value of the
invariant form. -/
theorem uq_K_mul_of_mem (γ : I →₀ ℤ) {μ : I →₀ ℤ} {x : Uq L q (RootDatum.rootLattice C)}
    (hx : x ∈ (rootGrading k C t L q).2.2 μ) :
    Uq.K L q (RootDatum.rootLattice C) γ * x =
      ((q ^ (μ.sum fun i n => n * (RootDatum.rootLattice C).pairing i γ) : Lˣ) : L) •
        (x * Uq.K L q (RootDatum.rootLattice C) γ) :=
  GradingSanity.K_mul_of_mem_rootLattice γ hx

/-- The source's own case: over the field `ℂ(v)` of rational functions, at the parameter `v`,
the parts form a grading of `U_q(𝔤)` by the root lattice in which the generators `E_α`, `F_α`
and `K_α^{±1}`, `α = α_i`, have the degrees `α`, `-α` and `0`. -/
theorem uq_complex_gradedAlgebra [DecidableEq I] :
    Nonempty (GradedAlgebra
        (rootGrading k C t (RatFunc ℂ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)).2.2) ∧
      ∀ i, Uq.E (RatFunc ℂ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (RootDatum.rootLattice C) i ∈
          (rootGrading k C t (RatFunc ℂ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)).2.2
            (Finsupp.single i 1) ∧
        Uq.F (RatFunc ℂ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (RootDatum.rootLattice C) i ∈
          (rootGrading k C t (RatFunc ℂ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)).2.2
            (-Finsupp.single i 1) ∧
        Uq.K (RatFunc ℂ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (RootDatum.rootLattice C)
            (Finsupp.single i 1) ∈
          (rootGrading k C t (RatFunc ℂ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)).2.2 0 ∧
        Uq.K (RatFunc ℂ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero) (RootDatum.rootLattice C)
            (-Finsupp.single i 1) ∈
          (rootGrading k C t (RatFunc ℂ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)).2.2 0 :=
  ⟨uq_nonempty_gradedAlgebra k C t _ _, fun i =>
    ⟨uq_E_mem k C t _ _ i, uq_F_mem k C t _ _ i, uq_K_mem k C t _ _ _, uq_K_mem k C t _ _ _⟩⟩

/-- In rank one, for `q_i⁴ ≠ 1`, the generator `E` is not homogeneous of degree `0`. -/
theorem uq_E_notMem_zero [Unique I] (hq : (q ^ C.d default) ^ 4 ≠ 1) (i : I) :
    Uq.E L q (RootDatum.rootLattice C) i ∉ (rootGrading k C t L q).2.2 0 :=
  GradingSanity.E_notMem_gradedPart_zero q hq i

/-- In rank one, for `q_i⁴ ≠ 1`, the generator `E` is not homogeneous of the degree `-α` of
`F`. -/
theorem uq_E_notMem_neg [Unique I] (hq : (q ^ C.d default) ^ 4 ≠ 1) (i : I) :
    Uq.E L q (RootDatum.rootLattice C) i ∉ (rootGrading k C t L q).2.2 (-Finsupp.single i 1) :=
  GradingSanity.E_notMem_gradedPart_neg_root q hq i

end Uq

end RootGradingSanity

end QuantumGroup
