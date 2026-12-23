import Canon.Algebra.Module.GradedModule.GradedCompletion.Operations
import Canon.RingTheory.GradedCompletion
import Canon.Lemmas.RingTheory.GradedCompletion
import Canon.Lemmas.RingTheory.FreeAlgebraWords
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.TensorAlgebra.Basis
import Mathlib.RingTheory.Coalgebra.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Algebra.Order.Antidiag.Finsupp

/-!
# Tests for graded completions

The completion is the product of the graded pieces with the product that collects terms of
equal degree; for polynomials in finitely many variables, graded by degree, it is the space of
formal power series; the completion of the integer polynomials in one variable contains the
geometric series, which inverts `1 - X` and which the substitution `X ↦ 2 * X` sends to the
series with terms `2 ^ d * X ^ d`. The series with no term of degree below `n` form a decreasing
filtration, multiplicative and with zero intersection; among the finite sums they are the sums of
homogeneous elements of degree at least `n`. The map induced by a linear map that respects the
degrees is its only extension to the completions that respects this filtration.

The completion of a graded space is the product of its pieces and contains the finite sums,
which need not fill it; the completion of a graded algebra is the completion of its underlying
space with the product that collects terms of equal degree, the only bilinear product on it that
multiplies homogeneous elements as the algebra does and under which degrees add. For the
polynomials as a space it is the space of formal power series, some of which have a non-zero term
in every degree; for the finitely supported sequences graded by the index, a graded space without
a product, it is the space of all sequences. A linear map that respects the pieces extends to the
completions term by term, and this is its only extension that keeps homogeneous elements
homogeneous and does not lower degrees; in this way the coproduct of a graded coalgebra extends
to the completion, with values in the completion of the tensor square, and the substitution
`X ↦ X_0 + X_1` sends the geometric series to the series with terms `(X_0 + X_1) ^ d`.

The noncommutative polynomials are the direct sum of their homogeneous parts; the part of
degree `d` has the monomials of degree `d` as a basis, so that it is free of rank `n ^ d` for `n`
variables, and it corresponds to the tensors of degree `d` in the tensor algebra. The completion
of the noncommutative polynomials in two variables is not commutative, and its map to the
commutative power series kills the commutator of the variables.
-/

namespace GradedCompletion.Sanity

open MvPolynomial (homogeneousSubmodule)

section General

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
variable (𝒜 : ℕ → Submodule R A) [SetLike.GradedMonoid 𝒜]

/-- The completion is the product of the graded pieces: an element is the same thing as the
family of its terms. -/
theorem exists_linearEquiv_pi :
    ∃ e : GradedCompletion 𝒜 ≃ₗ[R] (∀ d, 𝒜 d), ∀ x d, (e x d : A) = component 𝒜 d x :=
  ⟨equivPi 𝒜, fun _ _ => rfl⟩

/-- Every family of homogeneous elements, one in each degree, is the family of terms of an
element of the completion. -/
theorem exists_component_eq (f : ∀ d, 𝒜 d) :
    ∃ x : GradedCompletion 𝒜, ∀ d, component 𝒜 d x = f d :=
  ⟨mk 𝒜 f, component_mk f⟩

/-- The term of degree `d` is homogeneous of degree `d`. -/
theorem component_mem_piece (d : ℕ) (x : GradedCompletion 𝒜) : component 𝒜 d x ∈ 𝒜 d :=
  component_mem d x

/-- An element is determined by its terms. -/
theorem eq_of_component_eq (x y : GradedCompletion 𝒜)
    (h : ∀ d, component 𝒜 d x = component 𝒜 d y) : x = y :=
  GradedCompletion.ext h

/-- The product extends the product of homogeneous elements: the term of degree `d` of `x * y`
is the sum of the products of a term of `x` and a term of `y` whose degrees add up to `d`. -/
theorem component_mul_eq_sum (d : ℕ) (x y : GradedCompletion 𝒜) :
    component 𝒜 d (x * y) =
      ∑ p ∈ Finset.antidiagonal d, component 𝒜 p.1 x * component 𝒜 p.2 y :=
  component_mul d x y

/-- The unit of the completion is `1` in degree `0`. -/
theorem component_zero_one_eq : component 𝒜 0 (1 : GradedCompletion 𝒜) = 1 :=
  component_zero_one

/-- The unit of the completion has no term of positive degree. -/
theorem component_succ_one_eq (d : ℕ) : component 𝒜 (d + 1) (1 : GradedCompletion 𝒜) = 0 := by
  rw [component_one, if_neg (Nat.succ_ne_zero d)]

/-- A homogeneous element of degree `d` is an element of the completion, whose only term is
itself, in degree `d`. -/
theorem exists_homogeneous (d : ℕ) (a : A) (ha : a ∈ 𝒜 d) :
    ∃ x : GradedCompletion 𝒜, component 𝒜 d x = a ∧ ∀ e, e ≠ d → component 𝒜 e x = 0 :=
  ⟨ofHomogeneous 𝒜 d ⟨a, ha⟩, component_ofHomogeneous_self d _, fun e he => by
    rw [component_ofHomogeneous, if_neg he]⟩

/-- Every element has all its terms in degrees at least `0`. -/
theorem degreeGE_zero_eq_top : degreeGE 𝒜 0 = ⊤ :=
  degreeGE_zero 𝒜

/-- The elements with terms in degrees at least `1` are those without constant term. -/
theorem mem_degreeGE_one_iff (x : GradedCompletion 𝒜) :
    x ∈ degreeGE 𝒜 1 ↔ component 𝒜 0 x = 0 := by
  rw [mem_degreeGE]
  exact ⟨fun h => h 0 Nat.one_pos, fun h d hd => by rwa [Nat.lt_one_iff.mp hd]⟩

/-- The unit is not of degree at least `1`. -/
theorem one_notMem_degreeGE_one [Nontrivial A] : (1 : GradedCompletion 𝒜) ∉ degreeGE 𝒜 1 := by
  rw [mem_degreeGE_one_iff, component_zero_one]
  exact one_ne_zero

/-- A non-zero homogeneous element of degree `d`, as an element of the completion, has all its
terms in degrees at least `n` exactly when `n ≤ d`. -/
theorem exists_mem_degreeGE_iff_le (d : ℕ) (a : A) (ha : a ∈ 𝒜 d) (h0 : a ≠ 0) :
    ∃ x : GradedCompletion 𝒜, component 𝒜 d x = a ∧ ∀ n, x ∈ degreeGE 𝒜 n ↔ n ≤ d := by
  refine ⟨ofHomogeneous 𝒜 d ⟨a, ha⟩, component_ofHomogeneous_self d _, fun n => ?_⟩
  rw [mem_degreeGE]
  refine ⟨fun h => ?_, fun h e he => ?_⟩
  · by_contra hn
    exact h0 ((component_ofHomogeneous_self d (⟨a, ha⟩ : 𝒜 d)).symm.trans (h d (by omega)))
  · rw [component_ofHomogeneous, if_neg (by omega)]

/-- An element of the completion with a single term, in degree `d`, has all its terms in
degrees at least `n` exactly when `n ≤ d` or it is zero. -/
theorem mem_degreeGE_iff_of_homogeneous (d n : ℕ) (x : GradedCompletion 𝒜)
    (hx : ∀ e, e ≠ d → component 𝒜 e x = 0) : x ∈ degreeGE 𝒜 n ↔ n ≤ d ∨ x = 0 := by
  constructor
  · intro h
    by_cases hnd : n ≤ d
    · exact Or.inl hnd
    · right
      refine GradedCompletion.ext fun e => ?_
      rw [map_zero]
      by_cases he : e = d
      · subst he
        exact mem_degreeGE.mp h e (Nat.lt_of_not_ge hnd)
      · exact hx e he
  · rintro (h | h)
    · exact mem_degreeGE.mpr fun e he => hx e (by omega)
    · rw [h]
      exact zero_mem _

/-- The parts of degree at least `n` decrease with `n`. -/
theorem degreeGE_succ_le (n : ℕ) : degreeGE 𝒜 (n + 1) ≤ degreeGE 𝒜 n :=
  degreeGE_antitone 𝒜 (Nat.le_succ n)

/-- Degrees add under multiplication. -/
theorem mul_mem_degreeGE_add (m n : ℕ) (x y : GradedCompletion 𝒜) (hx : x ∈ degreeGE 𝒜 m)
    (hy : y ∈ degreeGE 𝒜 n) : x * y ∈ degreeGE 𝒜 (m + n) :=
  mul_mem_degreeGE hx hy

/-- Only zero has all its terms in arbitrarily high degrees. -/
theorem iInf_degreeGE_eq_bot : ⨅ n, degreeGE 𝒜 n = ⊥ :=
  iInf_degreeGE

/-- On the finite sums the filtration is the canonical decreasing filtration of the graded space
`⊕ 𝒜 i`: a finitely supported family of homogeneous elements, seen in the completion, has all
its terms in degree at least `n` exactly when it lies in the sum `⊕_{i ≥ n} 𝒜 i` of the pieces of
degree at least `n`. -/
theorem mk_mem_degreeGE_iff_mem_iSup (n : ℕ) (a : DirectSum ℕ fun i => 𝒜 i) :
    mk 𝒜 (fun d => a d) ∈ degreeGE 𝒜 n ↔
      a ∈ ⨆ i ∈ Set.Ici n, LinearMap.range (DirectSum.lof R ℕ (fun i => 𝒜 i) i) := by
  classical
  constructor
  · intro ha
    rw [mem_degreeGE] at ha
    rw [← DirectSum.sum_support_of a]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hin : n ≤ i
    · exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hin ⟨a i, rfl⟩)
    · have h0 := ha i (Nat.lt_of_not_ge hin)
      rw [component_mk] at h0
      have h1 : a i = 0 := Subtype.ext h0
      rw [h1, map_zero]
      exact Submodule.zero_mem _
  · intro ha
    rw [mem_degreeGE]
    intro d hd
    rw [component_mk]
    have hle : (⨆ i ∈ Set.Ici n, LinearMap.range (DirectSum.lof R ℕ (fun i => 𝒜 i) i))
        ≤ LinearMap.ker (DirectSum.component R ℕ (fun i => 𝒜 i) d) := by
      refine iSup₂_le fun i hi => ?_
      rintro _ ⟨b, rfl⟩
      rw [LinearMap.mem_ker, DirectSum.component.of, dif_neg]
      exact fun h => absurd (h ▸ hi : n ≤ d) (Nat.not_le.mpr hd)
    have h0 : a d = 0 := hle ha
    rw [h0]
    rfl

/-- The product of the algebra extends uniquely to the completion: a bilinear product on the
completion that multiplies homogeneous elements as the algebra does, and under which a product
of an element with no term of degree below `p` and one with no term of degree below `q` has no
term of degree below `p + q`, is the product of the completion. -/
theorem eq_mul_of_forall_ofHomogeneous
    (m : GradedCompletion 𝒜 →ₗ[R] GradedCompletion 𝒜 →ₗ[R] GradedCompletion 𝒜)
    (hm : ∀ i j (a : 𝒜 i) (b : 𝒜 j) d,
      component 𝒜 d (m (ofHomogeneous 𝒜 i a) (ofHomogeneous 𝒜 j b)) =
        if d = i + j then (a : A) * b else 0)
    (hc : ∀ p q x y, x ∈ degreeGE 𝒜 p → y ∈ degreeGE 𝒜 q → m x y ∈ degreeGE 𝒜 (p + q))
    (x y : GradedCompletion 𝒜) : m x y = x * y := by
  refine GradedCompletion.ext fun d => ?_
  have htop : ∀ z : GradedCompletion 𝒜, z ∈ degreeGE 𝒜 0 := fun z => by
    rw [degreeGE_zero]; exact Submodule.mem_top
  -- the terms of degree at most `d`, and the rest
  let lo : GradedCompletion 𝒜 → GradedCompletion 𝒜 := fun z =>
    ∑ i ∈ Finset.range (d + 1), ofHomogeneous 𝒜 i ⟨component 𝒜 i z, component_mem i z⟩
  let hi : GradedCompletion 𝒜 → GradedCompletion 𝒜 := fun z =>
    mk 𝒜 fun e => if e < d + 1 then 0 else ⟨component 𝒜 e z, component_mem e z⟩
  have hsplit : ∀ z, z = lo z + hi z := fun z => GradedCompletion.ext fun e => by
    simp only [lo, hi, map_add, map_sum, component_ofHomogeneous, component_mk,
      Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with he
    · rw [Submodule.coe_zero, add_zero]
    · rw [zero_add]
  have hhi : ∀ z, hi z ∈ degreeGE 𝒜 (d + 1) := fun z => mem_degreeGE.mpr fun e he => by
    simp only [hi, component_mk, if_pos he, Submodule.coe_zero]
  have h1 : component 𝒜 d (m (lo x) (hi y)) = 0 :=
    mem_degreeGE.mp (hc 0 (d + 1) _ _ (htop _) (hhi y)) d (by omega)
  have h2 : component 𝒜 d (m (hi x) y) = 0 :=
    mem_degreeGE.mp (hc (d + 1) 0 _ _ (hhi x) (htop _)) d (by omega)
  have h3 : component 𝒜 d (m (lo x) (lo y)) =
      ∑ p ∈ Finset.antidiagonal d, component 𝒜 p.1 x * component 𝒜 p.2 y := by
    simp only [lo, map_sum, LinearMap.sum_apply, hm]
    rw [Finset.sum_comm, ← Finset.sum_product', ← Finset.sum_filter]
    refine Finset.sum_congr (Finset.ext fun p => ?_) fun _ _ => rfl
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range,
      Finset.mem_antidiagonal]
    omega
  calc component 𝒜 d (m x y)
      = component 𝒜 d (m (lo x) (lo y)) + component 𝒜 d (m (lo x) (hi y)) +
          component 𝒜 d (m (hi x) y) := by
        conv_lhs => rw [hsplit x, map_add, LinearMap.add_apply, map_add]
        conv_lhs => enter [1, 2, 2]; rw [hsplit y]
        rw [map_add, map_add]
    _ = component 𝒜 d (x * y) := by rw [h1, h2, add_zero, add_zero, h3, component_mul]

/-- The product of a graded algebra extends uniquely to its completion: there is exactly one
bilinear product on the completion that multiplies homogeneous elements as the algebra does and
under which degrees below which no term occurs add up. -/
theorem existsUnique_bilinear_forall_ofHomogeneous :
    ∃! m : GradedCompletion 𝒜 →ₗ[R] GradedCompletion 𝒜 →ₗ[R] GradedCompletion 𝒜,
      (∀ i j (a : 𝒜 i) (b : 𝒜 j) d,
        component 𝒜 d (m (ofHomogeneous 𝒜 i a) (ofHomogeneous 𝒜 j b)) =
          if d = i + j then (a : A) * b else 0) ∧
        ∀ p q x y, x ∈ degreeGE 𝒜 p → y ∈ degreeGE 𝒜 q → m x y ∈ degreeGE 𝒜 (p + q) := by
  refine ⟨LinearMap.mul R _, ⟨fun i j a b d => ?_, fun p q x y hx hy => mul_mem_degreeGE hx hy⟩,
    fun m hm => LinearMap.ext₂ fun x y => eq_mul_of_forall_ofHomogeneous 𝒜 m hm.1 hm.2 x y⟩
  have h : ((ofHomogeneous 𝒜 i a * ofHomogeneous 𝒜 j b : GradedCompletion 𝒜) : PowerSeries A) =
      PowerSeries.monomial (i + j) ((a : A) * b) :=
    PowerSeries.monomial_mul_monomial i j (a : A) b
  rw [LinearMap.mul_apply', component_apply, h, PowerSeries.coeff_monomial]

/-- The map induced by the identity linear map is the identity. -/
theorem mapL_id (h : ∀ d, ∀ a ∈ 𝒜 d, (LinearMap.id : A →ₗ[R] A) a ∈ 𝒜 d)
    (x : GradedCompletion 𝒜) : mapL LinearMap.id h x = x := by
  ext d
  rw [component_mapL]
  rfl

/-- The map induced by the identity algebra map is the identity. -/
theorem map_id (h : ∀ d, ∀ a ∈ 𝒜 d, AlgHom.id R A a ∈ 𝒜 d) (x : GradedCompletion 𝒜) :
    map (AlgHom.id R A) h x = x := by
  ext d
  rw [component_map]
  rfl

end General

section Maps

variable {R A B : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B] [Algebra R B]
variable (𝒜 : ℕ → Submodule R A) [SetLike.GradedMonoid 𝒜]
variable (ℬ : ℕ → Submodule R B) [SetLike.GradedMonoid ℬ]

/-- The induced linear map sends a homogeneous element `a` of degree `d` to `f a`, in the same
degree. -/
theorem mapL_ofHomogeneous (f : A →ₗ[R] B) (hf : ∀ d, ∀ a ∈ 𝒜 d, f a ∈ ℬ d) (d : ℕ) (a : 𝒜 d) :
    mapL f hf (ofHomogeneous 𝒜 d a) = ofHomogeneous ℬ d ⟨f a, hf d a a.2⟩ := by
  ext e
  rw [component_mapL, component_ofHomogeneous, component_ofHomogeneous]
  split_ifs <;> simp

/-- The induced algebra map sends a homogeneous element `a` of degree `d` to `φ a`, in the same
degree. -/
theorem map_ofHomogeneous (φ : A →ₐ[R] B) (hφ : ∀ d, ∀ a ∈ 𝒜 d, φ a ∈ ℬ d) (d : ℕ) (a : 𝒜 d) :
    map φ hφ (ofHomogeneous 𝒜 d a) = ofHomogeneous ℬ d ⟨φ a, hφ d a a.2⟩ := by
  ext e
  rw [component_map, component_ofHomogeneous, component_ofHomogeneous]
  split_ifs <;> simp

/-- The term of degree `d` of the image under the induced linear map is the image of the term
of degree `d`. -/
theorem component_mapL_eq (f : A →ₗ[R] B) (hf : ∀ d, ∀ a ∈ 𝒜 d, f a ∈ ℬ d) (d : ℕ)
    (x : GradedCompletion 𝒜) : component ℬ d (mapL f hf x) = f (component 𝒜 d x) :=
  component_mapL f hf d x

/-- The term of degree `d` of the image under the induced algebra map is the image of the term
of degree `d`. -/
theorem component_map_eq (φ : A →ₐ[R] B) (hφ : ∀ d, ∀ a ∈ 𝒜 d, φ a ∈ ℬ d) (d : ℕ)
    (x : GradedCompletion 𝒜) : component ℬ d (map φ hφ x) = φ (component 𝒜 d x) :=
  component_map φ hφ d x

/-- The algebra map induced by an algebra homomorphism agrees with the linear map induced by
its underlying linear map. -/
theorem map_eq_mapL_toLinearMap (φ : A →ₐ[R] B) (hφ : ∀ d, ∀ a ∈ 𝒜 d, φ a ∈ ℬ d)
    (x : GradedCompletion 𝒜) :
    map φ hφ x = mapL φ.toLinearMap (fun d a ha => hφ d a ha) x :=
  map_eq_mapL φ hφ x

/-- The induced algebra maps compose. -/
theorem map_comp_apply {C : Type*} [Semiring C] [Algebra R C] (𝒞 : ℕ → Submodule R C)
    [SetLike.GradedMonoid 𝒞] (φ : A →ₐ[R] B) (hφ : ∀ d, ∀ a ∈ 𝒜 d, φ a ∈ ℬ d) (ψ : B →ₐ[R] C)
    (hψ : ∀ d, ∀ b ∈ ℬ d, ψ b ∈ 𝒞 d) (h : ∀ d, ∀ a ∈ 𝒜 d, ψ.comp φ a ∈ 𝒞 d)
    (x : GradedCompletion 𝒜) : map (ψ.comp φ) h x = map ψ hψ (map φ hφ x) := by
  ext d
  rw [component_map, component_map, component_map]
  rfl

/-- The induced linear maps compose. -/
theorem mapL_comp_apply {C : Type*} [Semiring C] [Algebra R C] (𝒞 : ℕ → Submodule R C)
    [SetLike.GradedMonoid 𝒞] (f : A →ₗ[R] B) (hf : ∀ d, ∀ a ∈ 𝒜 d, f a ∈ ℬ d) (g : B →ₗ[R] C)
    (hg : ∀ d, ∀ b ∈ ℬ d, g b ∈ 𝒞 d) (h : ∀ d, ∀ a ∈ 𝒜 d, (g ∘ₗ f) a ∈ 𝒞 d)
    (x : GradedCompletion 𝒜) : mapL (g ∘ₗ f) h x = mapL g hg (mapL f hf x) := by
  ext d
  rw [component_mapL, component_mapL, component_mapL]
  rfl

/-- The map induced by an injective linear map is injective: a series is determined by the
images of its terms. -/
theorem mapL_injective (f : A →ₗ[R] B) (hf : ∀ d, ∀ a ∈ 𝒜 d, f a ∈ ℬ d)
    (hinj : Function.Injective f) : Function.Injective (mapL f hf) := by
  intro x y hxy
  ext d
  apply hinj
  rw [← component_mapL f hf, ← component_mapL f hf, hxy]

/-- The induced maps do not lower degrees. -/
theorem mapL_mem_degreeGE (f : A →ₗ[R] B) (hf : ∀ d, ∀ a ∈ 𝒜 d, f a ∈ ℬ d) (n : ℕ)
    (x : GradedCompletion 𝒜) (hx : x ∈ degreeGE 𝒜 n) : mapL f hf x ∈ degreeGE ℬ n := by
  rw [mem_degreeGE] at hx ⊢
  intro d hd
  rw [component_mapL, hx d hd, map_zero]

/-- The induced map is the only extension of `f` to the completions: a linear map between the
completions that takes every homogeneous element `a` to `f a`, in the same degree, and an element
with no term of degree below `n` to such an element, is the induced map. -/
theorem eq_mapL_of_forall_ofHomogeneous (f : A →ₗ[R] B) (hf : ∀ d, ∀ a ∈ 𝒜 d, f a ∈ ℬ d)
    (g : GradedCompletion 𝒜 →ₗ[R] GradedCompletion ℬ)
    (hg : ∀ d (a : 𝒜 d), g (ofHomogeneous 𝒜 d a) = ofHomogeneous ℬ d ⟨f a, hf d a a.2⟩)
    (hc : ∀ n x, x ∈ degreeGE 𝒜 n → g x ∈ degreeGE ℬ n) (x : GradedCompletion 𝒜) :
    g x = mapL f hf x := by
  refine GradedCompletion.ext fun d => ?_
  -- the terms of degree at most `d`, and the rest
  let lo : GradedCompletion 𝒜 :=
    ∑ i ∈ Finset.range (d + 1), ofHomogeneous 𝒜 i ⟨component 𝒜 i x, component_mem i x⟩
  let hi : GradedCompletion 𝒜 :=
    mk 𝒜 fun e => if e < d + 1 then 0 else ⟨component 𝒜 e x, component_mem e x⟩
  have hsplit : x = lo + hi := GradedCompletion.ext fun e => by
    simp only [lo, hi, map_add, map_sum, component_ofHomogeneous, component_mk,
      Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with he
    · rw [Submodule.coe_zero, add_zero]
    · rw [zero_add]
  have hhi : hi ∈ degreeGE 𝒜 (d + 1) := mem_degreeGE.mpr fun e he => by
    simp only [hi, component_mk, if_pos he, Submodule.coe_zero]
  have h1 : component ℬ d (g hi) = 0 := mem_degreeGE.mp (hc (d + 1) _ hhi) d (by omega)
  have h2 : component ℬ d (g lo) = f (component 𝒜 d x) := by
    simp only [lo, map_sum, hg, component_ofHomogeneous, Finset.sum_ite_eq, Finset.mem_range]
    rw [if_pos (by omega)]
  conv_lhs => rw [hsplit, map_add, map_add, h1, add_zero, h2]
  rw [component_mapL]

end Maps

section Field

/-- Over a field the completion is `DirectSum.GradedCompletion`, term by term, and its product is
`DirectSum.GradedCompletion.mul`. -/
theorem exists_linearEquiv_directSum_gradedCompletion (K A : Type*) [Field K] [Ring A]
    [Algebra K A] (𝒜 : ℕ → Submodule K A) [SetLike.GradedMonoid 𝒜] :
    ∃ e : GradedCompletion 𝒜 ≃ₗ[K] DirectSum.GradedCompletion 𝒜,
      (∀ x d, (e x d : A) = component 𝒜 d x) ∧
        ∀ x y, e (x * y) = DirectSum.GradedCompletion.mul 𝒜 (e x) (e y) :=
  ⟨equivPi 𝒜, fun _ _ => rfl, fun x y => funext fun n => Subtype.ext <| by
    rw [DirectSum.GradedCompletion.coe_mul_apply]
    exact component_mul n x y⟩

end Field

section Polynomials

variable (σ R : Type*) [Fintype σ] [CommSemiring R]

/-- The completion of the polynomials in finitely many variables, graded by degree, is the
space of formal power series in the same variables: the coefficient of a monomial in the
series is its coefficient in the term of the degree of that monomial. -/
theorem exists_linearEquiv_mvPowerSeries :
    ∃ e : GradedCompletion (homogeneousSubmodule σ R) ≃ₗ[R] MvPowerSeries σ R,
      ∀ x m, MvPowerSeries.coeff m (e x) =
        MvPolynomial.coeff m (component (homogeneousSubmodule σ R) (Finsupp.degree m) x) := by
  classical
  let toFun : GradedCompletion (homogeneousSubmodule σ R) → MvPowerSeries σ R := fun x m =>
    MvPolynomial.coeff m (component (homogeneousSubmodule σ R) (Finsupp.degree m) x)
  have htoFun : ∀ x m, MvPowerSeries.coeff m (toFun x) =
      MvPolynomial.coeff m (component (homogeneousSubmodule σ R) (Finsupp.degree m) x) :=
    fun _ _ => rfl
  refine ⟨
    { toFun := toFun
      invFun := fun f => mk (homogeneousSubmodule σ R) fun d =>
        ⟨∑ m ∈ Finset.finsuppAntidiag Finset.univ d,
            MvPolynomial.monomial m (MvPowerSeries.coeff m f),
          MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm =>
            MvPolynomial.isHomogeneous_monomial _ (by
              rw [Finset.mem_finsuppAntidiag] at hm
              rw [Finsupp.degree_eq_sum, hm.1])⟩
      map_add' := fun x y => MvPowerSeries.ext fun m => by
        rw [htoFun, map_add, MvPolynomial.coeff_add, map_add, htoFun, htoFun]
      map_smul' := fun r x => MvPowerSeries.ext fun m => by
        rw [htoFun, map_smul, MvPolynomial.coeff_smul, RingHom.id_apply, map_smul, htoFun]
      left_inv := fun x => ?_
      right_inv := fun f => ?_ }, htoFun⟩
  · ext d : 1
    rw [component_mk]
    have hx : (component (homogeneousSubmodule σ R) d x).IsHomogeneous d := component_mem d x
    have hsub : (component (homogeneousSubmodule σ R) d x).support ⊆
        Finset.finsuppAntidiag Finset.univ d := fun m hm => by
      rw [Finset.mem_finsuppAntidiag]
      refine ⟨?_, Finset.subset_univ _⟩
      rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
      exact hx (MvPolynomial.mem_support_iff.mp hm)
    have hco : ∀ m ∈ Finset.finsuppAntidiag Finset.univ d, MvPowerSeries.coeff m (toFun x) =
        MvPolynomial.coeff m (component (homogeneousSubmodule σ R) d x) := fun m hm => by
      rw [Finset.mem_finsuppAntidiag] at hm
      rw [htoFun, Finsupp.degree_eq_sum, hm.1]
    conv_rhs => rw [(component (homogeneousSubmodule σ R) d x).as_sum]
    refine (Finset.sum_subset hsub fun m hm hm' => ?_).symm.trans ?_
    · rw [hco m hm, MvPolynomial.notMem_support_iff.mp hm', map_zero]
    · exact Finset.sum_congr rfl fun m hm => by rw [hco m (hsub hm)]
  · refine MvPowerSeries.ext fun m => ?_
    rw [htoFun, component_mk]
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    refine if_pos ?_
    rw [Finset.mem_finsuppAntidiag]
    exact ⟨(Finsupp.degree_eq_sum m).symm, Finset.subset_univ _⟩

end Polynomials

section IntegerPolynomials

/-- The completion is larger than the algebra: for the integer polynomials in one variable
some element of the completion has a non-zero term in every degree. -/
theorem exists_forall_component_ne_zero :
    ∃ x : GradedCompletion (homogeneousSubmodule Unit ℤ),
      ∀ d, component (homogeneousSubmodule Unit ℤ) d x ≠ 0 :=
  ⟨mk _ fun d => ⟨MvPolynomial.X () ^ d, MvPolynomial.isHomogeneous_X_pow () d⟩, fun d => by
    rw [component_mk]
    exact pow_ne_zero d (MvPolynomial.X_ne_zero ())⟩

/-- In the completion of the integer polynomials in one variable, `1 - X` is invertible, and
its inverse is the geometric series `1 + X + X ^ 2 + ⋯`. -/
theorem exists_geometric_series :
    ∃ x g : GradedCompletion (homogeneousSubmodule Unit ℤ),
      (∀ d, component (homogeneousSubmodule Unit ℤ) d x =
        if d = 1 then MvPolynomial.X () else 0) ∧
      (∀ d, component (homogeneousSubmodule Unit ℤ) d g = MvPolynomial.X () ^ d) ∧
      (1 - x) * g = 1 := by
  refine ⟨ofHomogeneous _ 1 ⟨MvPolynomial.X (), MvPolynomial.isHomogeneous_X ℤ ()⟩,
    mk _ fun d => ⟨MvPolynomial.X () ^ d, MvPolynomial.isHomogeneous_X_pow () d⟩,
    fun d => component_ofHomogeneous _ _ _, fun d => component_mk _ d, ?_⟩
  ext d
  rw [sub_mul, one_mul, map_sub, component_mul, component_one, component_mk]
  simp only [component_ofHomogeneous, component_mk]
  rcases d with _ | d
  · simp
  · rw [Finset.sum_eq_single (1, d)]
    · simp [pow_succ']
    · rintro ⟨i, j⟩ hij hne
      rw [Finset.mem_antidiagonal] at hij
      have : i ≠ 1 := fun h => hne (by subst h; congr 1; omega)
      simp [this]
    · intro h
      exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h

/-- The substitution `X ↦ 2 * X` in the integer polynomials in one variable respects the degree,
and the map that it induces on the completions sends the geometric series `1 + X + X ^ 2 + ⋯`
to the series `1 + 2 * X + 4 * X ^ 2 + ⋯`. -/
theorem exists_mapL_geometric_series :
    ∃ (hf : ∀ d, ∀ a ∈ homogeneousSubmodule Unit ℤ d,
        (MvPolynomial.aeval fun _ : Unit =>
          (2 * MvPolynomial.X () : MvPolynomial Unit ℤ)).toLinearMap a ∈
            homogeneousSubmodule Unit ℤ d)
      (g : GradedCompletion (homogeneousSubmodule Unit ℤ)),
      (∀ d, component (homogeneousSubmodule Unit ℤ) d g = MvPolynomial.X () ^ d) ∧
      ∀ d, component (homogeneousSubmodule Unit ℤ) d (mapL _ hf g) =
        2 ^ d * MvPolynomial.X () ^ d := by
  have hf : ∀ d, ∀ a ∈ homogeneousSubmodule Unit ℤ d,
      (MvPolynomial.aeval fun _ : Unit =>
        (2 * MvPolynomial.X () : MvPolynomial Unit ℤ)).toLinearMap a ∈
          homogeneousSubmodule Unit ℤ d := by
    intro d a ha
    have h := MvPolynomial.IsHomogeneous.aeval (S := ℤ) (n := 1) ha
      (fun _ : Unit => (2 * MvPolynomial.X () : MvPolynomial Unit ℤ))
      (fun _ => by
        have h2 := (MvPolynomial.isHomogeneous_X ℤ ()).C_mul (2 : ℤ)
        rwa [show (MvPolynomial.C (2 : ℤ) : MvPolynomial Unit ℤ) = 2 from rfl] at h2)
    rwa [one_mul] at h
  refine ⟨hf, mk _ fun d => ⟨MvPolynomial.X () ^ d, MvPolynomial.isHomogeneous_X_pow () d⟩,
    fun d => component_mk _ d, fun d => ?_⟩
  rw [component_mapL, component_mk, AlgHom.toLinearMap_apply, map_pow, MvPolynomial.aeval_X,
    mul_pow]

end IntegerPolynomials

section FreeAlgebra

variable (R X : Type*) [CommSemiring R]

/-- The scalars are the noncommutative polynomials of degree `0`. -/
theorem gradedPart_zero : FreeAlgebra.gradedPart R X 0 = 1 :=
  pow_zero _

/-- The variables are homogeneous of degree `1`. -/
theorem ι_mem_gradedPart_one (x : X) : FreeAlgebra.ι R x ∈ FreeAlgebra.gradedPart R X 1 := by
  rw [FreeAlgebra.gradedPart, pow_one]
  exact Submodule.subset_span ⟨x, rfl⟩

/-- A product of `d` variables is homogeneous of degree `d`. -/
theorem prod_ι_mem_gradedPart (w : List X) :
    (w.map (FreeAlgebra.ι R)).prod ∈ FreeAlgebra.gradedPart R X w.length := by
  induction w with
  | nil => exact SetLike.GradedOne.one_mem
  | cons x w ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.add_comm]
    exact SetLike.mul_mem_graded (ι_mem_gradedPart_one R X x) ih

/-- The unit is not homogeneous of degree `1`. -/
theorem one_notMem_gradedPart_one [Nontrivial R] :
    (1 : FreeAlgebra R X) ∉ FreeAlgebra.gradedPart R X 1 := by
  intro h
  rw [FreeAlgebra.gradedPart, pow_one] at h
  have hle : Submodule.span R (Set.range (FreeAlgebra.ι R (X := X))) ≤
      LinearMap.ker (FreeAlgebra.algebraMapInv (R := R) (X := X)).toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    simp [FreeAlgebra.algebraMapInv]
  have h1 := hle h
  rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_one] at h1
  exact one_ne_zero h1

/-- The product of homogeneous noncommutative polynomials of degrees `p` and `q` is homogeneous
of degree `p + q`. -/
theorem mul_mem_gradedPart_add (p q : ℕ) (a b : FreeAlgebra R X)
    (ha : a ∈ FreeAlgebra.gradedPart R X p) (hb : b ∈ FreeAlgebra.gradedPart R X q) :
    a * b ∈ FreeAlgebra.gradedPart R X (p + q) :=
  SetLike.mul_mem_graded ha hb

/-- A noncommutative polynomial is homogeneous of degree `d` exactly when all the words that
occur in it have length `d`. -/
theorem mem_gradedPart_iff_length_eq (d : ℕ) (a : FreeAlgebra R X) :
    a ∈ FreeAlgebra.gradedPart R X d ↔
      ∀ w : FreeMonoid X, (FreeAlgebra.basisFreeMonoid R X).repr a w ≠ 0 → w.length = d :=
  FreeAlgebra.mem_gradedPart_iff R X

/-- The monomial of a word, as a member of the basis of the free algebra by the words. -/
theorem prod_map_ι_eq_basisFreeMonoid (w : List X) :
    (w.map (FreeAlgebra.ι R)).prod = FreeAlgebra.basisFreeMonoid R X (FreeMonoid.ofList w) := by
  rw [FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_apply, FreeMonoid.toList_ofList]

/-- The monomials of degree `d` form a basis of the homogeneous part of degree `d`. -/
theorem exists_basis_gradedPart (d : ℕ) :
    ∃ b : Module.Basis (List.Vector X d) R (FreeAlgebra.gradedPart R X d),
      ∀ w, (b w : FreeAlgebra R X) = (w.toList.map (FreeAlgebra.ι R)).prod := by
  have hli : LinearIndependent R fun w : List.Vector X d =>
      (w.toList.map (FreeAlgebra.ι R)).prod := by
    have h := (FreeAlgebra.basisFreeMonoid R X).linearIndependent.comp
      (fun w : List.Vector X d => FreeMonoid.ofList w.toList)
      (fun v w h => List.Vector.toList_injective (FreeMonoid.ofList.injective h))
    have e : (fun w : List.Vector X d => (w.toList.map (FreeAlgebra.ι R)).prod) =
        FreeAlgebra.basisFreeMonoid R X ∘ fun w : List.Vector X d => FreeMonoid.ofList w.toList :=
      funext fun w => prod_map_ι_eq_basisFreeMonoid R X w.toList
    rw [e]
    exact h
  have hspan : FreeAlgebra.gradedPart R X d = Submodule.span R
      (Set.range fun w : List.Vector X d => (w.toList.map (FreeAlgebra.ι R)).prod) := by
    rw [FreeAlgebra.gradedPart_eq_span_basis]
    congr 1
    ext a
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨FreeMonoid.toList w, hw⟩, prod_map_ι_eq_basisFreeMonoid R X _⟩
    · rintro ⟨w, rfl⟩
      exact ⟨FreeMonoid.ofList w.toList, w.2, (prod_map_ι_eq_basisFreeMonoid R X _).symm⟩
  refine ⟨(Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hspan.symm), fun w => ?_⟩
  rw [Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply, Module.Basis.coe_span_apply]

/-- Under the identification of the tensor algebra of a free module with the free algebra on a
basis, the tensors of degree `d`, in the grading of the tensor algebra in Mathlib, are the
noncommutative polynomials that are homogeneous of degree `d`. -/
theorem map_equivFreeAlgebra_range_ι_pow {M : Type*} [AddCommMonoid M] [Module R M]
    (b : Module.Basis X R M) (d : ℕ) :
    (LinearMap.range (TensorAlgebra.ι R : M →ₗ[R] TensorAlgebra R M) ^ d).map
        (TensorAlgebra.equivFreeAlgebra b).toLinearMap = FreeAlgebra.gradedPart R X d := by
  have h : (LinearMap.range (TensorAlgebra.ι R : M →ₗ[R] TensorAlgebra R M)).map
      (TensorAlgebra.equivFreeAlgebra b).toLinearMap =
        Submodule.span R (Set.range (FreeAlgebra.ι R)) := by
    rw [LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span, Submodule.map_span,
      ← Set.range_comp, ← Set.range_comp]
    congr 2
    funext x
    exact TensorAlgebra.equivFreeAlgebra_ι_apply b x
  rw [FreeAlgebra.gradedPart, ← h]
  exact Submodule.map_pow _ (TensorAlgebra.equivFreeAlgebra b).toAlgHom d

end FreeAlgebra

section FreeAlgebraRing

variable (R X : Type*) [CommRing R]

/-- The homogeneous part of degree `d` of the noncommutative polynomials in `n` variables is
free of rank `n ^ d`. -/
theorem finrank_gradedPart [Nontrivial R] [Fintype X] (d : ℕ) :
    Module.finrank R (FreeAlgebra.gradedPart R X d) = Fintype.card X ^ d := by
  obtain ⟨b, -⟩ := exists_basis_gradedPart R X d
  rw [Module.finrank_eq_card_basis b, card_vector]

open PowerSeries in
/-- The Poincaré series of the noncommutative polynomials in `n` variables, the generating
series of the ranks of the homogeneous parts, is `1 / (1 - n t)`. -/
theorem poincareSeries_gradedPart [Nontrivial R] [Fintype X] :
    (PowerSeries.mk fun d => (Module.finrank R (FreeAlgebra.gradedPart R X d) : ℤ)) *
      (1 - PowerSeries.C (Fintype.card X : ℤ) * PowerSeries.X) = 1 := by
  simp only [finrank_gradedPart]
  ext d
  rw [mul_sub, mul_one, map_sub, ← mul_assoc]
  rcases d with _ | d
  · rw [coeff_zero_mul_X, coeff_mk, sub_zero, coeff_zero_one]
    simp
  · rw [coeff_succ_mul_X, coeff_mul_C, coeff_mk, coeff_mk, coeff_one, if_neg (Nat.succ_ne_zero d)]
    push_cast
    ring

/-- The noncommutative polynomials are graded by the degree: the free algebra is the direct sum
of its homogeneous parts. -/
theorem isInternal_gradedPart : DirectSum.IsInternal (FreeAlgebra.gradedPart R X) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun d => ?_) ?_
  · rw [Submodule.disjoint_def]
    intro a ha ha'
    have h : ⨆ e, ⨆ (_ : e ≠ d), FreeAlgebra.gradedPart R X e ≤
        ⨅ w : {w : FreeMonoid X // w.length = d},
          LinearMap.ker ((FreeAlgebra.basisFreeMonoid R X).coord w.1) := by
      refine iSup₂_le fun e he => le_iInf fun w b hb => ?_
      exact FreeAlgebra.repr_eq_zero_of_mem_gradedPart hb (w.2.trans_ne he.symm)
    apply (FreeAlgebra.basisFreeMonoid R X).repr.injective
    ext w
    rw [map_zero, Finsupp.zero_apply]
    by_cases hw : w.length = d
    · exact (Submodule.mem_iInf _).mp (h ha') ⟨w, hw⟩
    · exact FreeAlgebra.repr_eq_zero_of_mem_gradedPart ha hw
  · rw [eq_top_iff, ← (FreeAlgebra.basisFreeMonoid R X).span_eq, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    exact Submodule.mem_iSup_of_mem w.length (FreeAlgebra.basisFreeMonoid_mem_gradedPart w)

/-- A variable of the noncommutative polynomials, as an element of the completion, has all its
terms in degrees at least `1`, and not in degrees at least `2`. -/
theorem exists_mem_degreeGE_one_notMem_two [Nontrivial R] (x : X) :
    ∃ y : GradedCompletion (FreeAlgebra.gradedPart R X),
      (∀ e, component (FreeAlgebra.gradedPart R X) e y =
        if e = 1 then FreeAlgebra.ι R x else 0) ∧
      y ∈ degreeGE (FreeAlgebra.gradedPart R X) 1 ∧
      y ∉ degreeGE (FreeAlgebra.gradedPart R X) 2 := by
  refine ⟨ofHomogeneous _ 1 ⟨FreeAlgebra.ι R x, ι_mem_gradedPart_one R X x⟩,
    fun e => component_ofHomogeneous _ _ _, ?_⟩
  have hx : ∀ e, e ≠ 1 → component (FreeAlgebra.gradedPart R X) e
      (ofHomogeneous _ 1 ⟨FreeAlgebra.ι R x, ι_mem_gradedPart_one R X x⟩) = 0 := fun e he => by
    rw [component_ofHomogeneous, if_neg he]
  rw [mem_degreeGE_iff_of_homogeneous _ 1 1 _ hx, mem_degreeGE_iff_of_homogeneous _ 1 2 _ hx]
  refine ⟨Or.inl le_rfl, ?_⟩
  rintro (h | h)
  · omega
  · have h1 := congrArg (component (FreeAlgebra.gradedPart R X) 1) h
    rw [component_ofHomogeneous_self, map_zero] at h1
    exact FreeAlgebra.ι_ne_zero (R := R) x h1

/-- The completion of the noncommutative polynomials in two variables, the algebra of formal
power series in two variables that do not commute, is not commutative: `x₀ * x₁ ≠ x₁ * x₀`. -/
theorem exists_mul_ne_mul :
    ∃ a b : GradedCompletion (FreeAlgebra.gradedPart ℤ (Fin 2)),
      (∀ d, component (FreeAlgebra.gradedPart ℤ (Fin 2)) d a =
        if d = 1 then FreeAlgebra.ι ℤ 0 else 0) ∧
      (∀ d, component (FreeAlgebra.gradedPart ℤ (Fin 2)) d b =
        if d = 1 then FreeAlgebra.ι ℤ 1 else 0) ∧
      a * b ≠ b * a := by
  refine ⟨ofHomogeneous _ 1 ⟨FreeAlgebra.ι ℤ 0, ι_mem_gradedPart_one ℤ (Fin 2) 0⟩,
    ofHomogeneous _ 1 ⟨FreeAlgebra.ι ℤ 1, ι_mem_gradedPart_one ℤ (Fin 2) 1⟩,
    fun d => component_ofHomogeneous _ _ _, fun d => component_ofHomogeneous _ _ _, fun h => ?_⟩
  have h2 := congrArg (component (FreeAlgebra.gradedPart ℤ (Fin 2)) 2) h
  rw [component_mul, component_mul] at h2
  simp only [component_ofHomogeneous, Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_cons, Finset.sum_map, Finset.sum_singleton, zero_ne_one, ↓reduceIte,
    Nat.reduceAdd, OfNat.ofNat_ne_one, mul_zero, zero_add, Function.Embedding.coe_prodMap,
    Function.Embedding.coeFn_mk, Prod.map_apply, Nat.succ_eq_add_one,
    Function.Embedding.refl_apply, add_zero] at h2
  have e : ∀ x y : Fin 2, FreeAlgebra.ι ℤ x * FreeAlgebra.ι ℤ y =
      FreeAlgebra.basisFreeMonoid ℤ (Fin 2) (FreeMonoid.ofList [x, y]) := fun x y => by
    rw [← prod_map_ι_eq_basisFreeMonoid, List.map_cons, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_cons, List.prod_nil, mul_one]
  rw [e, e] at h2
  exact absurd (FreeMonoid.ofList.injective
    ((FreeAlgebra.basisFreeMonoid ℤ (Fin 2)).injective h2)) (by decide)

/-- The map from the noncommutative to the commutative integer polynomials in two variables
that sends variables to variables respects the degree, and the map that it induces from the
noncommutative to the commutative formal power series is not injective: it sends the
commutator `x₀ * x₁ - x₁ * x₀`, which is not zero, to zero. -/
theorem exists_mapL_eq_zero :
    ∃ (hf : ∀ d, ∀ a ∈ FreeAlgebra.gradedPart ℤ (Fin 2) d,
        (FreeAlgebra.lift ℤ (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) ℤ)).toLinearMap a ∈
          homogeneousSubmodule (Fin 2) ℤ d)
      (x : GradedCompletion (FreeAlgebra.gradedPart ℤ (Fin 2))),
      (∀ d, component (FreeAlgebra.gradedPart ℤ (Fin 2)) d x =
        if d = 2 then FreeAlgebra.ι ℤ 0 * FreeAlgebra.ι ℤ 1 - FreeAlgebra.ι ℤ 1 * FreeAlgebra.ι ℤ 0
        else 0) ∧
      x ≠ 0 ∧ mapL _ hf x = 0 := by
  have hf : ∀ d, ∀ a ∈ FreeAlgebra.gradedPart ℤ (Fin 2) d,
      (FreeAlgebra.lift ℤ (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) ℤ)).toLinearMap a ∈
        homogeneousSubmodule (Fin 2) ℤ d := by
    intro d a ha
    have h1 : Submodule.map
        (FreeAlgebra.lift ℤ (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) ℤ)).toLinearMap
        (Submodule.span ℤ (Set.range (FreeAlgebra.ι ℤ))) ≤ homogeneousSubmodule (Fin 2) ℤ 1 := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      rw [AlgHom.toLinearMap_apply, FreeAlgebra.lift_ι_apply]
      exact MvPolynomial.isHomogeneous_X ℤ i
    have h2 := pow_le_pow_left' h1 d
    rw [← Submodule.map_pow, MvPolynomial.homogeneousSubmodule_one_pow] at h2
    exact h2 (Submodule.mem_map_of_mem ha)
  have hc : FreeAlgebra.ι ℤ (0 : Fin 2) * FreeAlgebra.ι ℤ 1 -
      FreeAlgebra.ι ℤ 1 * FreeAlgebra.ι ℤ 0 ∈ FreeAlgebra.gradedPart ℤ (Fin 2) 2 :=
    Submodule.sub_mem _
      (SetLike.mul_mem_graded (ι_mem_gradedPart_one ℤ (Fin 2) 0) (ι_mem_gradedPart_one ℤ (Fin 2) 1))
      (SetLike.mul_mem_graded (ι_mem_gradedPart_one ℤ (Fin 2) 1) (ι_mem_gradedPart_one ℤ (Fin 2) 0))
  refine ⟨hf, ofHomogeneous _ 2 ⟨_, hc⟩, fun d => component_ofHomogeneous _ _ _, fun h => ?_, ?_⟩
  · have h2 := congrArg (component (FreeAlgebra.gradedPart ℤ (Fin 2)) 2) h
    rw [component_ofHomogeneous_self, map_zero, sub_eq_zero] at h2
    have e : ∀ x y : Fin 2, FreeAlgebra.ι ℤ x * FreeAlgebra.ι ℤ y =
        FreeAlgebra.basisFreeMonoid ℤ (Fin 2) (FreeMonoid.ofList [x, y]) := fun x y => by
      rw [← prod_map_ι_eq_basisFreeMonoid, List.map_cons, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_cons, List.prod_nil, mul_one]
    rw [e, e] at h2
    exact absurd (FreeMonoid.ofList.injective
      ((FreeAlgebra.basisFreeMonoid ℤ (Fin 2)).injective h2)) (by decide)
  · refine GradedCompletion.ext fun d => ?_
    rw [component_mapL, component_ofHomogeneous, map_zero]
    split_ifs with hd
    · rw [AlgHom.toLinearMap_apply, map_sub, map_mul, map_mul, FreeAlgebra.lift_ι_apply,
        FreeAlgebra.lift_ι_apply, mul_comm, sub_self]
    · exact map_zero _

end FreeAlgebraRing

section Space

variable {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V] (ℳ : ℕ → Submodule K V)

/-- The completion of a graded space is Mathlib's product of the family of its pieces, taken
over all degrees. -/
theorem space_eq_pi : space ℳ = Submodule.pi Set.univ ℳ :=
  Submodule.ext fun v => by
    rw [Submodule.mem_pi]
    exact ⟨fun h d _ => h d, fun h d => h d (Set.mem_univ d)⟩

/-- The completion of a graded space is the product of its pieces: an element is the same thing
as a family of elements of the pieces, one in each degree. -/
theorem exists_linearEquiv_space_pi :
    ∃ e : space ℳ ≃ₗ[K] (∀ d, ℳ d), ∀ x d, (e x d : V) = (x : ℕ → V) d :=
  ⟨{ toFun := fun x d => ⟨(x : ℕ → V) d, x.2 d⟩
     invFun := fun f => ⟨fun d => f d, fun d => (f d).2⟩
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }, fun _ _ => rfl⟩

/-- The graded space lies in its completion as the finite sums: the finitely supported families
of elements of the pieces go injectively to the completion, term by term. -/
theorem exists_injective_directSum_space :
    ∃ ι : (DirectSum ℕ fun d => ℳ d) →ₗ[K] space ℳ,
      Function.Injective ι ∧ ∀ a d, (ι a : ℕ → V) d = a d :=
  ⟨{ toFun := fun a => ⟨fun d => a d, fun d => (a d).2⟩
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl },
    fun _ _ h => DFinsupp.ext fun d => Subtype.ext (congrFun (congrArg Subtype.val h) d),
    fun _ _ => rfl⟩

end Space

section SpaceMaps

variable {K V W : Type*} [Semiring K] [AddCommMonoid V] [Module K V] [AddCommMonoid W]
  [Module K W] (ℳ : ℕ → Submodule K V) (𝒩 : ℕ → Submodule K W)

/-- A linear map `f` between graded spaces that carries each piece into the piece of the same
degree extends uniquely to the completions. The extension applies `f` to every term, and it is
the only linear map of the completions that takes a homogeneous element `a`, a sequence with a
single term, to `f a` in the same degree and a sequence with no term of degree below `n` to
such a sequence. -/
theorem exists_linearMap_space_forall_eq (f : V →ₗ[K] W) (hf : ∀ d, ∀ v ∈ ℳ d, f v ∈ 𝒩 d) :
    ∃ F : space ℳ →ₗ[K] space 𝒩,
      (∀ (v : space ℳ) (d : ℕ), (F v : ℕ → W) d = f ((v : ℕ → V) d)) ∧
      ∀ G : space ℳ →ₗ[K] space 𝒩,
        (∀ (v : space ℳ) (d : ℕ), (∀ e, e ≠ d → (v : ℕ → V) e = 0) →
          (G v : ℕ → W) d = f ((v : ℕ → V) d) ∧ ∀ e, e ≠ d → (G v : ℕ → W) e = 0) →
        (∀ (v : space ℳ) (n : ℕ), (∀ e, e < n → (v : ℕ → V) e = 0) →
          ∀ e, e < n → (G v : ℕ → W) e = 0) →
        G = F := by
  refine ⟨{ toFun := fun v => ⟨fun d => f ((v : ℕ → V) d), fun d => hf d _ (v.2 d)⟩
            map_add' := fun v w => Subtype.ext (funext fun d => map_add f _ _)
            map_smul' := fun r v => Subtype.ext (funext fun d => map_smul f r _) },
    fun _ _ => rfl, fun G hG hc => LinearMap.ext fun v => Subtype.ext (funext fun d => ?_)⟩
  change (G v : ℕ → W) d = f ((v : ℕ → V) d)
  -- the terms of degree at most `d`, each as a sequence with a single term, and the rest
  let h : ℕ → space ℳ := fun i => ⟨Pi.single i ((v : ℕ → V) i), fun e => by
    by_cases he : e = i
    · subst he
      rw [Pi.single_eq_same]
      exact v.2 e
    · rw [Pi.single_eq_of_ne he]
      exact Submodule.zero_mem _⟩
  let hi : space ℳ := ⟨fun e => if e < d + 1 then 0 else (v : ℕ → V) e, fun e => by
    change (if e < d + 1 then (0 : V) else (v : ℕ → V) e) ∈ ℳ e
    split_ifs
    · exact Submodule.zero_mem _
    · exact v.2 e⟩
  have hsplit : v = ∑ i ∈ Finset.range (d + 1), h i + hi := Subtype.ext (funext fun e => by
    rw [Submodule.coe_add, Pi.add_apply, Submodule.coe_sum, Finset.sum_apply]
    change (v : ℕ → V) e = ∑ i ∈ Finset.range (d + 1), (Pi.single i ((v : ℕ → V) i) : ℕ → V) e +
      if e < d + 1 then 0 else (v : ℕ → V) e
    simp only [Pi.single_apply, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with he
    · rw [add_zero]
    · rw [zero_add])
  have h1 : (G hi : ℕ → W) d = 0 :=
    hc hi (d + 1) (fun e he => if_pos he) d (by omega)
  have h2 : ∀ i ∈ Finset.range (d + 1), (G (h i) : ℕ → W) d =
      if i = d then f ((v : ℕ → V) d) else 0 := by
    intro i _
    have hs : ∀ e, e ≠ i → (h i : ℕ → V) e = 0 := fun e he => Pi.single_eq_of_ne he _
    obtain ⟨ha, hb⟩ := hG (h i) i hs
    split_ifs with hid
    · subst hid
      rw [ha]
      change f ((Pi.single i ((v : ℕ → V) i) : ℕ → V) i) = _
      rw [Pi.single_eq_same]
    · exact hb d (Ne.symm hid)
  conv_lhs => rw [hsplit]
  rw [map_add, Submodule.coe_add, Pi.add_apply, h1, add_zero, map_sum, Submodule.coe_sum,
    Finset.sum_apply, Finset.sum_congr rfl h2, Finset.sum_ite_eq' , if_pos (by simp)]

end SpaceMaps

section SpaceOfCoalgebra

open scoped TensorProduct

variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] [Coalgebra R A]
  (𝒜 : ℕ → Submodule R A)

/-- The coproduct of a graded coalgebra extends to its completion: if the coproduct carries the
piece of degree `d` into the piece of degree `d` of `A ⊗ A`, the sum of the `𝒜 i ⊗ 𝒜 j` with
`i + j = d`, then a linear map from the completion of `A` to the completion of `A ⊗ A` applies
the coproduct to every term. -/
theorem exists_comul_space
    (h : ∀ d, ∀ a ∈ 𝒜 d, Coalgebra.comul (R := R) a ∈ ⨆ p ∈ Finset.antidiagonal d,
      Submodule.map₂ (TensorProduct.mk R A A) (𝒜 p.1) (𝒜 p.2)) :
    ∃ F : space 𝒜 →ₗ[R] space fun d => ⨆ p ∈ Finset.antidiagonal d,
        Submodule.map₂ (TensorProduct.mk R A A) (𝒜 p.1) (𝒜 p.2),
      ∀ (v : space 𝒜) (d : ℕ),
        (F v : ℕ → A ⊗[R] A) d = Coalgebra.comul (R := R) ((v : ℕ → A) d) := by
  obtain ⟨F, hF, -⟩ := exists_linearMap_space_forall_eq 𝒜 _ Coalgebra.comul h
  exact ⟨F, hF⟩

end SpaceOfCoalgebra

section SpaceOfAlgebra

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
variable (𝒜 : ℕ → Submodule R A) [SetLike.GradedMonoid 𝒜]

/-- The completion of a graded algebra is the completion of its underlying graded space, with
the product that the algebra gives it: an element goes to the sequence of its terms, and the
term of degree `d` of a product is the sum of the products of the terms whose degrees add up
to `d`. -/
theorem exists_linearEquiv_space :
    ∃ e : GradedCompletion 𝒜 ≃ₗ[R] space 𝒜,
      (∀ x d, (e x : ℕ → A) d = component 𝒜 d x) ∧
        ∀ x y d, (e (x * y) : ℕ → A) d =
          ∑ p ∈ Finset.antidiagonal d, (e x : ℕ → A) p.1 * (e y : ℕ → A) p.2 :=
  ⟨{ toFun := fun x => ⟨fun d => component 𝒜 d x, fun d => component_mem d x⟩
     invFun := fun v => mk 𝒜 fun d => ⟨(v : ℕ → A) d, v.2 d⟩
     map_add' := fun x y => Subtype.ext (funext fun d => map_add (component 𝒜 d) x y)
     map_smul' := fun r x => Subtype.ext (funext fun d => map_smul (component 𝒜 d) r x)
     left_inv := fun _ => GradedCompletion.ext fun d => component_mk _ d
     right_inv := fun _ => Subtype.ext (funext fun d => component_mk _ d) },
    fun _ _ => rfl, fun x y d => component_mul d x y⟩

end SpaceOfAlgebra

section SpaceExamples

/-- The source's example: the completion of the space of polynomials in finitely many variables,
graded by the degree, is the space of formal power series in the same variables: the
coefficient of a monomial in the series is its coefficient in the term of the degree of that
monomial. -/
theorem exists_linearEquiv_space_mvPowerSeries (σ R : Type*) [Fintype σ] [CommSemiring R] :
    ∃ e : space (homogeneousSubmodule σ R) ≃ₗ[R] MvPowerSeries σ R,
      ∀ x m, MvPowerSeries.coeff m (e x) =
        MvPolynomial.coeff m ((x : ℕ → MvPolynomial σ R) (Finsupp.degree m)) := by
  obtain ⟨e₁, he₁, -⟩ := exists_linearEquiv_space (homogeneousSubmodule σ R)
  obtain ⟨e₂, he₂⟩ := exists_linearEquiv_mvPowerSeries σ R
  refine ⟨e₁.symm.trans e₂, fun x m => ?_⟩
  rw [LinearEquiv.trans_apply, he₂, ← he₁, LinearEquiv.apply_symm_apply]

/-- The completion is larger than the space: for the integer polynomials in one variable some
element of the completion has a non-zero term in every degree, so it is no finite sum. -/
theorem exists_space_forall_term_ne_zero :
    ∃ x : space (homogeneousSubmodule Unit ℤ),
      ∀ d, (x : ℕ → MvPolynomial Unit ℤ) d ≠ 0 :=
  ⟨⟨fun d => MvPolynomial.X () ^ d, fun d => MvPolynomial.isHomogeneous_X_pow () d⟩,
    fun d => pow_ne_zero d (MvPolynomial.X_ne_zero ())⟩

/-- The finite sums do not fill the completion: for the integer polynomials in one variable no
linear map from the finitely supported families of homogeneous polynomials to the completion
that keeps the terms is onto. -/
theorem not_surjective_directSum_space
    (ι : (DirectSum ℕ fun d => homogeneousSubmodule Unit ℤ d) →ₗ[ℤ]
      space (homogeneousSubmodule Unit ℤ))
    (hι : ∀ a d, (ι a : ℕ → MvPolynomial Unit ℤ) d = a d) : ¬ Function.Surjective ι := by
  classical
  intro h
  obtain ⟨x, hx⟩ := exists_space_forall_term_ne_zero
  obtain ⟨a, rfl⟩ := h x
  obtain ⟨d, hd⟩ := Infinite.exists_notMem_finset a.support
  refine hx d ?_
  rw [hι, DFinsupp.notMem_support_iff.mp hd]
  rfl

/-- A graded space without a product: the completion of the space of finitely supported
sequences, graded by the index (the piece of degree `d` is the line of the sequences supported
at `d`), is the space of all sequences. The sequence of an element has as its `d`-th entry the
`d`-th entry of the term of degree `d`. -/
theorem exists_linearEquiv_space_sequences (R : Type*) [Semiring R] :
    ∃ e : space (fun d => LinearMap.range (Finsupp.lsingle d : R →ₗ[R] ℕ →₀ R)) ≃ₗ[R] (ℕ → R),
      ∀ x d, e x d = ((x : ℕ → ℕ →₀ R) d) d := by
  refine ⟨{ toFun := fun x d => ((x : ℕ → ℕ →₀ R) d) d
            invFun := fun f => ⟨fun d => Finsupp.single d (f d), fun d => ⟨f d, rfl⟩⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            left_inv := fun x => Subtype.ext (funext fun d => ?_)
            right_inv := fun f => funext fun d => Finsupp.single_eq_same }, fun _ _ => rfl⟩
  obtain ⟨r, hr⟩ := x.2 d
  change Finsupp.single d (((x : ℕ → ℕ →₀ R) d) d) = (x : ℕ → ℕ →₀ R) d
  rw [← hr]
  change Finsupp.single d ((Finsupp.single d r : ℕ →₀ R) d) = Finsupp.single d r
  rw [Finsupp.single_eq_same]

/-- A sequence with a term outside the piece of its degree is not in the completion: for the
integer sequences graded by the index, the constant sequence of the sequence supported at `0`
has its term of degree `1` outside the piece of degree `1`. -/
theorem const_notMem_space :
    (fun _ => Finsupp.single 0 1 : ℕ → ℕ →₀ ℤ) ∉
      space (fun d => LinearMap.range (Finsupp.lsingle d : ℤ →ₗ[ℤ] ℕ →₀ ℤ)) := by
  intro h
  obtain ⟨r, hr⟩ := h 1
  have h1 := DFunLike.congr_fun hr 0
  change (Finsupp.single 1 r : ℕ →₀ ℤ) 0 = (Finsupp.single 0 1 : ℕ →₀ ℤ) 0 at h1
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide)] at h1
  exact zero_ne_one h1

/-- The substitution `X ↦ X_0 + X_1`, from the integer polynomials in one variable to those in
two, respects the degree, and its extension to the completions of the two graded spaces sends
the geometric series `1 + X + X ^ 2 + ⋯` to the series with terms `(X_0 + X_1) ^ d`. -/
theorem exists_linearMap_space_geometric_series :
    ∃ F : space (homogeneousSubmodule Unit ℤ) →ₗ[ℤ] space (homogeneousSubmodule (Fin 2) ℤ),
      (∀ (v : space (homogeneousSubmodule Unit ℤ)) (d : ℕ),
        (F v : ℕ → MvPolynomial (Fin 2) ℤ) d =
          MvPolynomial.aeval (fun _ : Unit =>
            (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ))
              ((v : ℕ → MvPolynomial Unit ℤ) d)) ∧
      ∃ g : space (homogeneousSubmodule Unit ℤ),
        (∀ d, (g : ℕ → MvPolynomial Unit ℤ) d = MvPolynomial.X () ^ d) ∧
        ∀ d, (F g : ℕ → MvPolynomial (Fin 2) ℤ) d =
          (MvPolynomial.X 0 + MvPolynomial.X 1) ^ d := by
  have hf : ∀ d, ∀ a ∈ homogeneousSubmodule Unit ℤ d,
      (MvPolynomial.aeval fun _ : Unit =>
        (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ)).toLinearMap a ∈
          homogeneousSubmodule (Fin 2) ℤ d := by
    intro d a ha
    have h := MvPolynomial.IsHomogeneous.aeval (S := ℤ) (n := 1) ha
      (fun _ : Unit => (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ))
      (fun _ => (MvPolynomial.isHomogeneous_X ℤ 0).add (MvPolynomial.isHomogeneous_X ℤ 1))
    rwa [one_mul] at h
  obtain ⟨F, hF, -⟩ := exists_linearMap_space_forall_eq _ _ _ hf
  refine ⟨F, fun v d => hF v d,
    ⟨fun d => MvPolynomial.X () ^ d, fun d => MvPolynomial.isHomogeneous_X_pow () d⟩,
    fun _ => rfl, fun d => ?_⟩
  rw [hF, AlgHom.toLinearMap_apply, map_pow, MvPolynomial.aeval_X]

end SpaceExamples

end GradedCompletion.Sanity
