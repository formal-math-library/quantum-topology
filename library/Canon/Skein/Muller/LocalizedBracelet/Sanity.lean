/-
Tests for the quantum bracelets of the localized skein algebra.
-/
import Canon.Skein.Muller.LocalizedBracelet
import Canon.Cluster.BarInvolution.Sanity
import Canon.Cluster.Scattering.BrokenLine.Sanity
import Canon.Lemmas.Cluster.SquareSeed
import Canon.Lemmas.Cluster.ToricFrame
import Canon.Lemmas.RingTheory.OreDomain
import Canon.Lemmas.Skein.MullerBaseChangeRing
import Canon.Lemmas.Skein.MullerMirror
import Canon.Skein.Muller.Cluster.Sanity
import Canon.Skein.Muller.QuantumBracelet.Sanity

/-!
# Tests for the bracelets of the localized skein algebra

The tests of the weights on the boundary arcs are statements about every ideal triangulation,
with the square cut by a diagonal as an example.  The tests of the normalised product and of
the normalised monomial are statements about every skew field that holds a quantum seed over
the Laurent polynomials, with examples in the seed of type `A₁`.  The tests of the quantum
bracelets are statements about every triangulated marked surface with a skew field of fractions
of its skein algebra, and for the values about every one that has a seed in that skew field;
that every such surface has both is Muller's Theorem 9.8.  The disc with three marked points,
triangulated by one triangle, is a real triangulated marked surface: there the examples hold
for every skew field of fractions of its skein algebra.

* Weights on the boundary arcs: a single edge with a non-zero weight, of either sign, is one
  exactly when the edge is a boundary edge; they form a group; in the square cut by a diagonal
  they are the vectors that vanish at the diagonal, so a side with the weight `-1` is one and
  the diagonal with the weight `1` is not.
* The normalised product: it does not depend on the order of the two factors; there is at most
  one; if `x * m = v ^ (2 * c) • (m * x)` it is `v ^ (-c) • (x * m)`, so for commuting factors it
  is the product, and with the factor `1` it is the other factor; that of the monomials `M a`
  and `M n` of a seed is the monomial `M (a + n)`; a power of `v` in a factor comes out; the sum
  of two monomials that do not commute with `M n` up to the same power of `v` has none.  In the
  seed of type `A₁`, where `X₀ * X₁ = q • (X₁ * X₀)`, the normalised product of `X₀` and `X₁`
  is `q ^ (-1 / 2) • (X₀ * X₁)` and not `X₀ * X₁`, and `1 + X₀` has no normalised product with
  `X₁`.
* The normalised monomial: it depends on the elements only where the exponent is not zero; the
  exponent `n` in some elements is the exponent `-n` in their inverses; in the cluster
  variables of a quantum seed it is the monomial `M n` of the toric frame and nothing else,
  whatever the list of the indices, so with the exponent `0` it is `1` and with one non-zero
  exponent it is a power, of either sign, of a cluster variable.  In the seed of type `A₁` the
  normalised monomial of exponent `(1, 1)` is `q ^ (-1 / 2) • (X₀ * X₁)` and not `X₀ * X₁`.
* The localized skein algebra: the normalised monomials in images of classes of the boundary
  edges, with exponents supported on the boundary edges, lie in it, so the clause that a
  quantum bracelet lies in it follows from the others; it is the only subalgebra of which an
  element is a quantum bracelet; the surface has a marked point and a boundary.
* The seed of the triangulation: there the quantum bracelets are the normalised products of the
  images of the classes of Muller of the bracelets of the integer laminations with the
  monomials `M n` of the toric frame whose exponents are supported on the boundary edges.
* The notion given back: the image of the class of Muller of the bracelet of every integer
  lamination is a quantum bracelet of the localized skein algebra, and with no weight on the
  boundary arcs there is nothing else.
* Values: the empty lamination with the weights `n` on the boundary edges gives the monomial
  `Sd.M n` of the seed; in particular `1` and all the powers, of either sign, of the class of a
  boundary edge are quantum bracelets.  A class of a bracelet whose image quasi-commutes with
  the monomial of the boundary weights gives the multiple of the product by the power of `v` of
  the formula above; one whose image is the monomial `M a`, as for a lamination by edges of
  the triangulation, gives the monomial `M (a + n)`.
* Loops: the Chebyshev polynomial `T_a` of the image of an element is a quantum bracelet when
  `T_a` of the element is the class of the bracelet of an integer lamination, and for `a = 2`
  this is `z ^ 2 - 2`; times a monomial in boundary classes that commutes with the image of the
  element it is again a quantum bracelet.
* The bar involution: every skew field of fractions of the skein algebra has a bar map, which
  inverts `T`, reverses products and extends the mirror map of the skein algebra; it fixes the
  images of the classes of Muller of the bracelets of all integer laminations, hence every
  quantum bracelet of the localized skein algebra when it fixes the classes of the boundary
  edges, as it does when each edge has one class only; so in a surface with the seed of the
  triangulation a non-zero quantum bracelet has no other multiple by a power of `v` that is a
  quantum bracelet, and `v • 1` is none.  Nothing is assumed on the classes of the bracelets.
* Theta functions: for an exponent supported on the boundary edges and an end point in the
  interior of the positive chamber, the theta function of every scattering diagram of the seed
  is a monomial of the seed and a quantum bracelet.
* The class of Muller and the two normalisations: in the half-plane with three marked points,
  the image, under a homomorphism into a skew field, of the class of Muller of two arcs that
  end at one marked point, with any positive weights, is the normalised monomial in the images
  of the classes of the two arcs and the normalised product of the images of their powers.
* The triangulated disc with three marked points, for every skew field of fractions of its
  skein algebra: the powers, of either sign, of the class of a boundary arc are quantum
  bracelets; the boundary arcs `0` and `1`, which end at one marked point, give
  `v • (x₀ * x₁)` with the weights `1, 1` and `v⁻¹ • (x₀⁻¹ * x₁)` with the weights `-1, 1`; the
  product `x₀ * x₁` is none, in any skew field and with no hypothesis.  That the skein algebra
  of a triangulated marked surface has a skew field of fractions is the first clause of Muller's
  Theorem 9.8, stated and proved in the library as
  `Skein.MullerSkein.clusterAlgebra_eq_localizedAlgebra_eq_upperClusterAlgebra`; that clause,
  read on this disc, is the hypothesis under which the examples exist.
* Things that fail: an element outside the localized skein algebra; any element when `v` is not
  the variable `T`; and the examples above of elements that are no normalised products or
  monomials.
-/

namespace Skein.LocalizedBraceletSanity

open scoped Manifold ContDiff LaurentPolynomial Matrix

open Skein.MullerSkein Cluster Cluster.QuantumSeed

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} [Fintype F] [Fintype E] [DecidableEq E] {ex : Finset E}
  {K : Type*} [DivisionRing K] [Algebra ℤ[T;T⁻¹] K]
  {o : Manifold.Orientation (𝓡∂ 2) S} {v : ℤ[T;T⁻¹]ˣ} {U : TopologicalSpace.Opens S}
  {Δ : Surface.IdealTriangulation U F E}
  {φ : MullerSkein o ((U : Set S)ᶜ) ℤ[T;T⁻¹] (v ^ 2) →ₐ[ℤ[T;T⁻¹]] K}
  {Sd : Cluster.QuantumSeed v K ex} {L : Subalgebra ℤ[T;T⁻¹] K} {y : K}

/-! ### Weights on the boundary arcs -/

omit [Fintype F] [Fintype E] in
/-- A single edge with a non-zero weight, of either sign, is a weight on the boundary arcs
exactly when the edge is a boundary edge. -/
theorem isBoundaryWeight_single_iff {X : Type*} [TopologicalSpace X]
    (Δ : Surface.IdealTriangulation X F E) (e : E) {k : ℤ} (hk : k ≠ 0) :
    IsLocalizedBracelet.IsBoundaryWeight Δ (Pi.single e k) ↔ Δ.IsBoundaryEdge e := by
  constructor
  · intro h
    by_contra he
    exact hk (by simpa using h e he)
  · intro he e' he'
    rw [Pi.single_apply, if_neg]
    rintro rfl
    exact he' he

omit [Fintype F] [Fintype E] [DecidableEq E] in
/-- The weights on the boundary arcs form a group: the zero vector is one, and so are the sum
and the difference of two of them. -/
theorem isBoundaryWeight_zero_add_sub {X : Type*} [TopologicalSpace X]
    (Δ : Surface.IdealTriangulation X F E) :
    IsLocalizedBracelet.IsBoundaryWeight Δ 0 ∧
      ∀ n n' : E → ℤ, IsLocalizedBracelet.IsBoundaryWeight Δ n →
        IsLocalizedBracelet.IsBoundaryWeight Δ n' →
        IsLocalizedBracelet.IsBoundaryWeight Δ (n + n') ∧
          IsLocalizedBracelet.IsBoundaryWeight Δ (n - n') :=
  ⟨fun _ _ => rfl, fun n n' h h' =>
    ⟨fun e he => by rw [Pi.add_apply, h e he, h' e he, add_zero],
      fun e he => by rw [Pi.sub_apply, h e he, h' e he, sub_zero]⟩⟩

/-- In the square cut by its diagonal `0`, the weights on the boundary arcs are the vectors
that vanish at the diagonal: the four sides carry integers of any sign. -/
theorem isBoundaryWeight_square_iff (n : Fin 5 → ℤ) :
    IsLocalizedBracelet.IsBoundaryWeight SquareSeed.square n ↔ n 0 = 0 := by
  constructor
  · intro h
    exact h 0 (by rw [SquareSeed.square_isBoundaryEdge_iff]; exact fun h0 => h0 rfl)
  · intro h e he
    rw [SquareSeed.square_isBoundaryEdge_iff, not_not] at he
    rw [he, h]

/-- In the square cut by its diagonal `0`, the side `1` with the weight `-1` is a weight on the
boundary arcs, and the diagonal with the weight `1` is not. -/
theorem isBoundaryWeight_square_neg_single :
    IsLocalizedBracelet.IsBoundaryWeight SquareSeed.square (-Pi.single 1 1) ∧
      ¬ IsLocalizedBracelet.IsBoundaryWeight SquareSeed.square (Pi.single 0 1) := by
  rw [isBoundaryWeight_square_iff, isBoundaryWeight_square_iff]
  decide

/-! ### The normalised product -/

/-- A skew field that holds a quantum seed over the Laurent polynomials, with `v` the variable
`T`, has no torsion: two powers of `v` that act in the same way on a non-zero element are
equal. -/
theorem zpow_eq_of_smul_eq (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (Sd : Cluster.QuantumSeed v K ex) {z : K} (hz : z ≠ 0) {a b : ℤ}
    (h : ((v ^ a : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • z = ((v ^ b : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • z) :
    a = b := by
  rw [BarInvolutionSanity.val_zpow_eq_T hv, BarInvolutionSanity.val_zpow_eq_T hv] at h
  have h0 : ((LaurentPolynomial.T a : ℤ[T;T⁻¹]) - LaurentPolynomial.T b) • z = 0 := by
    rw [sub_smul, h, sub_self]
  exact LaurentPolynomial.T_injective (R := ℤ) (sub_eq_zero.1 ((Sd.smul_eq_zero_iff _ hz).1 h0))

/-- The normalised product does not depend on the order of the two factors. -/
theorem isNormalizedProduct_comm (v : ℤ[T;T⁻¹]ˣ) (x m y : K) :
    IsLocalizedBracelet.IsNormalizedProduct v x m y ↔
      IsLocalizedBracelet.IsNormalizedProduct v m x y :=
  ⟨fun ⟨j, h1, h2⟩ => ⟨-j, h2, by rwa [neg_neg]⟩, fun ⟨j, h1, h2⟩ => ⟨-j, h2, by rwa [neg_neg]⟩⟩

/-- Two elements that have a normalised product commute up to an even power of `v`: if
`y = v ^ j • (x * m) = v ^ (-j) • (m * x)` then `m * x = v ^ (2 * j) • (x * m)`. -/
theorem mul_eq_of_eq_zpow_smul {v : ℤ[T;T⁻¹]ˣ} {x m y : K} {j : ℤ}
    (h1 : y = ((v ^ j : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • (x * m))
    (h2 : y = ((v ^ (-j) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • (m * x)) :
    m * x = ((v ^ (2 * j) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • (x * m) := by
  have h3 : ((v ^ j : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • y = m * x := by
    rw [h2, smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
      one_smul]
  rw [← h3, h1, smul_smul, ← Units.val_mul, ← zpow_add, two_mul]

/-- If `x * m = v ^ (2 * c) • (m * x)`, the multiple `v ^ (-c) • (x * m)` is a normalised
product of `x` and `m`. -/
theorem isNormalizedProduct_zpow_smul_mul (v : ℤ[T;T⁻¹]ˣ) {x m : K} {c : ℤ}
    (h : x * m = ((v ^ (2 * c) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • (m * x)) :
    IsLocalizedBracelet.IsNormalizedProduct v x m
      (((v ^ (-c) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • (x * m)) := by
  refine ⟨-c, rfl, ?_⟩
  rw [neg_neg]
  nth_rewrite 1 [h]
  rw [smul_smul, ← Units.val_mul, ← zpow_add]
  congr 3
  ring

/-- Two elements have at most one normalised product: the two expressions fix the power of
`v`. -/
theorem isNormalizedProduct_unique (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (Sd : Cluster.QuantumSeed v K ex) {x m y y' : K}
    (h : IsLocalizedBracelet.IsNormalizedProduct v x m y)
    (h' : IsLocalizedBracelet.IsNormalizedProduct v x m y') : y = y' := by
  obtain ⟨j, h1, h2⟩ := h
  obtain ⟨j', h1', h2'⟩ := h'
  by_cases hx : x * m = 0
  · rw [h1, h1', hx, smul_zero, smul_zero]
  · have e := (mul_eq_of_eq_zpow_smul h1 h2).symm.trans (mul_eq_of_eq_zpow_smul h1' h2')
    have hj : j = j' := by
      have := zpow_eq_of_smul_eq hv Sd hx e
      omega
    rw [h1, h1', hj]

/-- The formula for the normalised product: if `x * m = v ^ (2 * c) • (m * x)`, the normalised
product of `x` and `m` is `v ^ (-c) • (x * m)`, and nothing else. -/
theorem isNormalizedProduct_iff_of_mul_eq (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (Sd : Cluster.QuantumSeed v K ex) {x m : K} {c : ℤ}
    (h : x * m = ((v ^ (2 * c) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • (m * x)) (y : K) :
    IsLocalizedBracelet.IsNormalizedProduct v x m y ↔
      y = ((v ^ (-c) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • (x * m) :=
  ⟨fun hy => isNormalizedProduct_unique hv Sd hy (isNormalizedProduct_zpow_smul_mul v h),
    fun hy => hy ▸ isNormalizedProduct_zpow_smul_mul v h⟩

/-- The normalised product of two commuting elements is their product. -/
theorem isNormalizedProduct_iff_of_commute (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (Sd : Cluster.QuantumSeed v K ex) {x m : K} (h : Commute x m) (y : K) :
    IsLocalizedBracelet.IsNormalizedProduct v x m y ↔ y = x * m := by
  have h0 : x * m = ((v ^ (2 * (0 : ℤ)) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • (m * x) := by
    rw [mul_zero, zpow_zero, Units.val_one, one_smul, h.eq]
  rw [isNormalizedProduct_iff_of_mul_eq hv Sd h0, neg_zero, zpow_zero, Units.val_one, one_smul]

/-- The normalised product of an element with `1` is the element, and no other multiple of it
by a power of `v`. -/
theorem isNormalizedProduct_one_iff (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (Sd : Cluster.QuantumSeed v K ex) (x y : K) :
    IsLocalizedBracelet.IsNormalizedProduct v x 1 y ↔ y = x := by
  rw [isNormalizedProduct_iff_of_commute hv Sd (Commute.one_right x), mul_one]

/-- The normalised product of the monomials `M a` and `M n` of a seed is the monomial
`M (a + n)`: the power of `v` is the one that cancels the power of `v` in the product of the
two monomials. -/
theorem isNormalizedProduct_M_iff (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (Sd : Cluster.QuantumSeed v K ex) (a n : E → ℤ) (y : K) :
    IsLocalizedBracelet.IsNormalizedProduct v (Sd.M a) (Sd.M n) y ↔ y = Sd.M (a + n) := by
  have h0 : Sd.M a * Sd.M n =
      ((v ^ (2 * (a ⬝ᵥ Sd.Λ *ᵥ n)) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • (Sd.M n * Sd.M a) := by
    rw [← Units.smul_def]
    exact QuantumSeedSanity.M_mul_comm Sd a n
  rw [isNormalizedProduct_iff_of_mul_eq hv Sd h0, Sd.M_mul, Units.smul_def, smul_smul,
    ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul]

/-- A power of `v` in the first factor comes out of the normalised product: the normalised
product of `v ^ i • x` and `m` is `v ^ i` times that of `x` and `m`.  So the normalised
product is right only for a first factor that carries the right power of `v` itself. -/
theorem isNormalizedProduct_zpow_smul_iff (v : ℤ[T;T⁻¹]ˣ) (i : ℤ) (x m y : K) :
    IsLocalizedBracelet.IsNormalizedProduct v (((v ^ i : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • x) m
        (((v ^ i : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • y) ↔
      IsLocalizedBracelet.IsNormalizedProduct v x m y := by
  have hinj : ∀ z z' : K, ((v ^ i : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • z =
      ((v ^ i : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • z' ↔ z = z' := fun z z' => by
    rw [← Units.smul_def, ← Units.smul_def]
    exact smul_left_cancel_iff (v ^ i)
  constructor
  · rintro ⟨j, h1, h2⟩
    refine ⟨j, ?_, ?_⟩
    · rwa [smul_mul_assoc, smul_comm, hinj] at h1
    · rwa [mul_smul_comm, smul_comm, hinj] at h2
  · rintro ⟨j, h1, h2⟩
    refine ⟨j, ?_, ?_⟩
    · rw [smul_mul_assoc, smul_comm, hinj]
      exact h1
    · rw [mul_smul_comm, smul_comm, hinj]
      exact h2

/-- The sum of two monomials whose products with the monomial `M n` carry different powers of
`v` has no normalised product with `M n`: no multiple of the product by a power of `v` is the
same for the two orders of the factors. -/
theorem not_isNormalizedProduct_M_add_M (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (Sd : Cluster.QuantumSeed v K ex) {a a' n : E → ℤ}
    (h : a ⬝ᵥ Sd.Λ *ᵥ n ≠ a' ⬝ᵥ Sd.Λ *ᵥ n) (y : K) :
    ¬ IsLocalizedBracelet.IsNormalizedProduct v (Sd.M a + Sd.M a') (Sd.M n) y := by
  rintro ⟨j, h1, h2⟩
  have hne : a + n ≠ a' + n := fun h0 => h (by rw [add_right_cancel h0])
  have e1 : ((v ^ j : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • ((Sd.M a + Sd.M a') * Sd.M n) =
      (LaurentPolynomial.T (j + a ⬝ᵥ Sd.Λ *ᵥ n) : ℤ[T;T⁻¹]) • Sd.M (a + n) +
        (LaurentPolynomial.T (j + a' ⬝ᵥ Sd.Λ *ᵥ n) : ℤ[T;T⁻¹]) • Sd.M (a' + n) := by
    rw [add_mul, Sd.M_mul, Sd.M_mul, smul_add, Units.smul_def, Units.smul_def, smul_smul,
      smul_smul, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add,
      BarInvolutionSanity.val_zpow_eq_T hv, BarInvolutionSanity.val_zpow_eq_T hv]
  have e2 : ((v ^ (-j) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • (Sd.M n * (Sd.M a + Sd.M a')) =
      (LaurentPolynomial.T (-j + -(a ⬝ᵥ Sd.Λ *ᵥ n)) : ℤ[T;T⁻¹]) • Sd.M (a + n) +
        (LaurentPolynomial.T (-j + -(a' ⬝ᵥ Sd.Λ *ᵥ n)) : ℤ[T;T⁻¹]) • Sd.M (a' + n) := by
    rw [mul_add, Sd.M_mul, Sd.M_mul, smul_add, Units.smul_def, Units.smul_def, smul_smul,
      smul_smul, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add,
      BarInvolutionSanity.val_zpow_eq_T hv, BarInvolutionSanity.val_zpow_eq_T hv,
      BarInvolutionSanity.dotProduct_Λ_mulVec_comm Sd a n,
      BarInvolutionSanity.dotProduct_Λ_mulVec_comm Sd a' n, add_comm n a, add_comm n a']
  have h0 := QuantumSeedSanity.pair_eq_zero Sd hne
    (c₁ := LaurentPolynomial.T (j + a ⬝ᵥ Sd.Λ *ᵥ n) -
      LaurentPolynomial.T (-j + -(a ⬝ᵥ Sd.Λ *ᵥ n)))
    (c₂ := LaurentPolynomial.T (j + a' ⬝ᵥ Sd.Λ *ᵥ n) -
      LaurentPolynomial.T (-j + -(a' ⬝ᵥ Sd.Λ *ᵥ n))) (by
      rw [sub_smul, sub_smul, sub_add_sub_comm, ← e1, ← e2, ← h1, ← h2, sub_self])
  have k1 := LaurentPolynomial.T_injective (R := ℤ) (sub_eq_zero.1 h0.1)
  have k2 := LaurentPolynomial.T_injective (R := ℤ) (sub_eq_zero.1 h0.2)
  exact h (by omega)

open LaurentPolynomial in
/-- In the seed of type `A₁` over `ℤ[q ^ (± 1 / 2)]`, with `X₀ * X₁ = q • (X₁ * X₀)`: the
normalised product of `X₀` and `X₁` is `q ^ (-1 / 2) • (X₀ * X₁)`. -/
theorem seedA₁_isNormalizedProduct_iff
    (y : Skein.QuantumTorus.FractionField ℤ[T;T⁻¹] QuantumSeedSanity.qHalf
      (TorusModel.form QuantumSeedSanity.Λ₂)) :
    IsLocalizedBracelet.IsNormalizedProduct QuantumSeedSanity.qHalf
        (QuantumSeedSanity.seedA₁.M (Pi.single 0 1))
        (QuantumSeedSanity.seedA₁.M (Pi.single 1 1)) y ↔
      y = (T (-1) : ℤ[T;T⁻¹]) • (QuantumSeedSanity.seedA₁.M (Pi.single 0 1) *
        QuantumSeedSanity.seedA₁.M (Pi.single 1 1)) := by
  rw [isNormalizedProduct_M_iff (v := QuantumSeedSanity.qHalf) rfl,
    QuantumSeedSanity.seedA₁_M_mul, Units.smul_def, smul_smul]
  have h : (T (-1) : ℤ[T;T⁻¹]) * ((QuantumSeedSanity.qHalf : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = 1 :=
    QuantumSeedSanity.qHalf.inv_val
  rw [h, one_smul]

/-- In the seed of type `A₁` the product `X₀ * X₁` is not the normalised product of `X₀` and
`X₁`, which do not commute. -/
theorem seedA₁_not_isNormalizedProduct_mul :
    ¬ IsLocalizedBracelet.IsNormalizedProduct QuantumSeedSanity.qHalf
      (QuantumSeedSanity.seedA₁.M (Pi.single 0 1)) (QuantumSeedSanity.seedA₁.M (Pi.single 1 1))
      (QuantumSeedSanity.seedA₁.M (Pi.single 0 1) *
        QuantumSeedSanity.seedA₁.M (Pi.single 1 1)) := by
  intro h
  have h1 := (isNormalizedProduct_M_iff (v := QuantumSeedSanity.qHalf) rfl
    QuantumSeedSanity.seedA₁ _ _ _).1 h
  rw [QuantumSeedSanity.seedA₁_M_mul] at h1
  have h2 : QuantumSeedSanity.qHalf ^ (1 : ℤ) •
      QuantumSeedSanity.seedA₁.M (Pi.single 0 1 + Pi.single 1 1) =
      QuantumSeedSanity.qHalf ^ (0 : ℤ) •
        QuantumSeedSanity.seedA₁.M (Pi.single 0 1 + Pi.single 1 1) := by
    rw [zpow_one, zpow_zero, one_smul]
    exact h1
  exact one_ne_zero (QuantumSeedSanity.zpow_eq_of_smul_M_eq QuantumSeedSanity.qHalf_zpow_eq_one
    QuantumSeedSanity.seedA₁ h2)

/-- In the seed of type `A₁` the element `1 + X₀` has no normalised product with `X₁`, which
commutes with `1` and not with `X₀`. -/
theorem seedA₁_not_isNormalizedProduct_one_add
    (y : Skein.QuantumTorus.FractionField ℤ[T;T⁻¹] QuantumSeedSanity.qHalf
      (TorusModel.form QuantumSeedSanity.Λ₂)) :
    ¬ IsLocalizedBracelet.IsNormalizedProduct QuantumSeedSanity.qHalf
      (1 + QuantumSeedSanity.seedA₁.M (Pi.single 0 1))
      (QuantumSeedSanity.seedA₁.M (Pi.single 1 1)) y := by
  rw [← QuantumSeedSanity.seedA₁.M_zero]
  refine not_isNormalizedProduct_M_add_M (v := QuantumSeedSanity.qHalf) rfl _ ?_ y
  rw [QuantumSeedSanity.seedA₁_Λ]
  decide

/-! ### The normalised monomial -/

omit [Fintype E] [DecidableEq E] in
/-- A normalised monomial depends on the elements only where the exponent is not zero. -/
theorem isNormalizedMonomial_congr (v : ℤ[T;T⁻¹]ˣ) {c c' : E → K} {n : E → ℤ}
    (h : ∀ e, n e ≠ 0 → c e = c' e) (m : K) :
    IsLocalizedBracelet.IsNormalizedMonomial v c n m ↔
      IsLocalizedBracelet.IsNormalizedMonomial v c' n m := by
  have hf : (fun e => c e ^ n e) = fun e => c' e ^ n e := funext fun e => by
    by_cases he : n e = 0
    · rw [he, zpow_zero, zpow_zero]
    · rw [h e he]
  unfold IsLocalizedBracelet.IsNormalizedMonomial
  rw [hf]

omit [Fintype E] [DecidableEq E] in
/-- A normalised monomial of exponent `n` in the elements `c e` is one of exponent `-n` in
their inverses. -/
theorem isNormalizedMonomial_inv_neg_iff (v : ℤ[T;T⁻¹]ˣ) (c : E → K) (n : E → ℤ) (m : K) :
    IsLocalizedBracelet.IsNormalizedMonomial v (fun e => (c e)⁻¹) (-n) m ↔
      IsLocalizedBracelet.IsNormalizedMonomial v c n m := by
  have hf : (fun e => (c e)⁻¹ ^ (-n) e) = fun e => c e ^ n e := funext fun e => by
    rw [Pi.neg_apply, inv_zpow, zpow_neg, inv_inv]
  unfold IsLocalizedBracelet.IsNormalizedMonomial
  rw [hf]

/-- In a quantum seed, the product of the powers `n e` of the cluster variables along a list
`l` of indices is a multiple, by a power of `v`, of the monomial of the toric frame whose
exponent is the sum of the vectors `n e • e` over the list, and the product in the reverse
order is the multiple of the same monomial by the inverse power. -/
theorem exists_prod_map_M_zpow (Sd : Cluster.QuantumSeed v K ex) (n : E → ℤ) (l : List E) :
    ∃ c : ℤ,
      (l.map fun e => Sd.M (Pi.single e 1) ^ n e).prod =
          ((v ^ c : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • Sd.M (l.map fun e => Pi.single e (n e)).sum ∧
        (l.reverse.map fun e => Sd.M (Pi.single e 1) ^ n e).prod =
          ((v ^ (-c) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • Sd.M (l.map fun e => Pi.single e (n e)).sum := by
  induction l with
  | nil => exact ⟨0, by simp [Sd.M_zero], by simp [Sd.M_zero]⟩
  | cons a l ih =>
    obtain ⟨c, h1, h2⟩ := ih
    have ha : Sd.M (Pi.single a 1) ^ n a = Sd.M (Pi.single a (n a)) := by
      rw [Sd.M_zpow]
      congr 1
      funext e
      by_cases hea : e = a
      · subst hea
        simp
      · simp [hea]
    refine ⟨c + Pi.single a (n a) ⬝ᵥ Sd.Λ *ᵥ (l.map fun e => Pi.single e (n e)).sum, ?_, ?_⟩
    · rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, h1, ha, mul_smul_comm,
        Sd.M_mul, Units.smul_def, smul_smul, ← Units.val_mul, ← zpow_add]
    · rw [List.reverse_cons, List.map_append, List.prod_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.sum_cons, h2, ha,
        smul_mul_assoc, Sd.M_mul, Units.smul_def, smul_smul, ← Units.val_mul, ← zpow_add,
        BarInvolutionSanity.dotProduct_Λ_mulVec_comm Sd _ (Pi.single a (n a)), neg_add, neg_neg,
        add_comm (Pi.single a (n a) : E → ℤ)]

/-- The vectors `n e • e` over a list of all the indices, each once, add up to `n`. -/
theorem sum_map_single_eq {l : List E} (hl : l.Nodup) (hall : ∀ e, e ∈ l) (n : E → ℤ) :
    (l.map fun e => Pi.single e (n e)).sum = n := by
  have h1 : l.toFinset = Finset.univ := Finset.eq_univ_iff_forall.2 fun e =>
    List.mem_toFinset.2 (hall e)
  rw [← List.sum_toFinset _ hl, h1, Finset.univ_sum_single]

/-- In the cluster variables of a quantum seed over the Laurent polynomials, with `v` the
variable `T`, the normalised monomial of exponent `n` is the monomial `M n` of the toric frame,
and nothing else: the list of the indices does not matter. -/
theorem isNormalizedMonomial_M_iff (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (Sd : Cluster.QuantumSeed v K ex) (n : E → ℤ) (m : K) :
    IsLocalizedBracelet.IsNormalizedMonomial v (fun e => Sd.M (Pi.single e 1)) n m ↔
      m = Sd.M n := by
  constructor
  · rintro ⟨l, i, hl, hall, h1, h2⟩
    obtain ⟨c, hc1, hc2⟩ := exists_prod_map_M_zpow Sd n l
    rw [sum_map_single_eq hl hall] at hc1 hc2
    rw [hc1, smul_smul, ← Units.val_mul, ← zpow_add] at h1
    rw [hc2, smul_smul, ← Units.val_mul, ← zpow_add] at h2
    have hi : i + c = -i + -c := zpow_eq_of_smul_eq hv Sd (Sd.M_ne_zero n) (h1.symm.trans h2)
    have hic : i + c = 0 := by omega
    rw [h1, hic, zpow_zero, Units.val_one, one_smul]
  · rintro rfl
    obtain ⟨c, hc1, hc2⟩ := exists_prod_map_M_zpow Sd n Finset.univ.toList
    rw [sum_map_single_eq (Finset.nodup_toList _) fun e => Finset.mem_toList.2
      (Finset.mem_univ e)] at hc1 hc2
    refine ⟨Finset.univ.toList, -c, Finset.nodup_toList _,
      fun e => Finset.mem_toList.2 (Finset.mem_univ e), ?_, ?_⟩
    · rw [hc1, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
        one_smul]
    · rw [hc2, neg_neg, smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
        Units.val_one, one_smul]

/-- In a quantum seed the normalised monomial of exponent `0` is `1`, whatever the elements
are. -/
theorem isNormalizedMonomial_zero_iff (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (Sd : Cluster.QuantumSeed v K ex) (c : E → K) (m : K) :
    IsLocalizedBracelet.IsNormalizedMonomial v c 0 m ↔ m = 1 := by
  rw [isNormalizedMonomial_congr v (n := 0) (c' := fun e => Sd.M (Pi.single e 1))
    (fun e he => absurd (Pi.zero_apply e) he), isNormalizedMonomial_M_iff hv Sd, Sd.M_zero]

/-- In a quantum seed the normalised monomial in the cluster variables with the exponent `k` at
one index and `0` at the others is the power `k`, of either sign, of that cluster variable. -/
theorem isNormalizedMonomial_single_iff (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (Sd : Cluster.QuantumSeed v K ex) (e : E) (k : ℤ) (m : K) :
    IsLocalizedBracelet.IsNormalizedMonomial v (fun e => Sd.M (Pi.single e 1))
        (Pi.single e k) m ↔ m = Sd.M (Pi.single e 1) ^ k := by
  rw [isNormalizedMonomial_M_iff hv Sd, Sd.M_zpow]
  have h : k • (Pi.single e 1 : E → ℤ) = Pi.single e k := by
    funext e'
    by_cases hee : e' = e
    · subst hee
      simp
    · simp [hee]
  rw [h]

open LaurentPolynomial in
/-- In the seed of type `A₁` over `ℤ[q ^ (± 1 / 2)]`, with `X₀ * X₁ = q • (X₁ * X₀)`: the
normalised monomial of exponent `(1, 1)` in `X₀` and `X₁` is `q ^ (-1 / 2) • (X₀ * X₁)`, and
the product `X₀ * X₁` is not a normalised monomial of that exponent. -/
theorem seedA₁_isNormalizedMonomial_iff
    (m : Skein.QuantumTorus.FractionField ℤ[T;T⁻¹] QuantumSeedSanity.qHalf
      (TorusModel.form QuantumSeedSanity.Λ₂)) :
    (IsLocalizedBracelet.IsNormalizedMonomial QuantumSeedSanity.qHalf
        (fun e => QuantumSeedSanity.seedA₁.M (Pi.single e 1)) (fun _ => 1) m ↔
      m = (T (-1) : ℤ[T;T⁻¹]) • (QuantumSeedSanity.seedA₁.M (Pi.single 0 1) *
        QuantumSeedSanity.seedA₁.M (Pi.single 1 1))) ∧
      ¬ IsLocalizedBracelet.IsNormalizedMonomial QuantumSeedSanity.qHalf
        (fun e => QuantumSeedSanity.seedA₁.M (Pi.single e 1)) (fun _ => 1)
        (QuantumSeedSanity.seedA₁.M (Pi.single 0 1) *
          QuantumSeedSanity.seedA₁.M (Pi.single 1 1)) := by
  have hn : (fun _ : Fin 2 => (1 : ℤ)) = Pi.single 0 1 + Pi.single 1 1 := by
    funext e
    fin_cases e <;> simp
  have hT : (T (-1) : ℤ[T;T⁻¹]) * ((QuantumSeedSanity.qHalf : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = 1 :=
    QuantumSeedSanity.qHalf.inv_val
  constructor
  · rw [isNormalizedMonomial_M_iff (v := QuantumSeedSanity.qHalf) rfl, hn,
      QuantumSeedSanity.seedA₁_M_mul, Units.smul_def, smul_smul, hT, one_smul]
  · rw [isNormalizedMonomial_M_iff (v := QuantumSeedSanity.qHalf) rfl, hn,
      QuantumSeedSanity.seedA₁_M_mul]
    intro h1
    have h2 : QuantumSeedSanity.qHalf ^ (1 : ℤ) •
        QuantumSeedSanity.seedA₁.M (Pi.single 0 1 + Pi.single 1 1) =
        QuantumSeedSanity.qHalf ^ (0 : ℤ) •
          QuantumSeedSanity.seedA₁.M (Pi.single 0 1 + Pi.single 1 1) := by
      rw [zpow_one, zpow_zero, one_smul]
      exact h1
    exact one_ne_zero (QuantumSeedSanity.zpow_eq_of_smul_M_eq QuantumSeedSanity.qHalf_zpow_eq_one
      QuantumSeedSanity.seedA₁ h2)

/-! ### The localized skein algebra -/

/-- The monomials of the seed of a triangulation with exponents supported on the boundary edges
lie in the localized skein algebra. -/
theorem M_mem_of_isLocalizedAlgebra (hS : IsTriangulationSeed o v Δ φ Sd)
    (hL : IsLocalizedAlgebra o v Δ φ L) {n : E → ℤ}
    (hn : IsLocalizedBracelet.IsBoundaryWeight Δ n) : Sd.M n ∈ L := by
  classical
  have key : ∀ s : Finset E, ∀ n : E → ℤ, (∀ e, e ∉ s → n e = 0) →
      (∀ e, ¬ Δ.IsBoundaryEdge e → n e = 0) → Sd.M n ∈ L := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro n h0 _
      have : n = 0 := funext fun e => h0 e (Finset.notMem_empty e)
      rw [this, Sd.M_zero]
      exact L.one_mem
    | insert a s ha ih =>
      intro n h0 hn
      have hsplit : n = Function.update n a 0 + n a • Pi.single a (1 : ℤ) := by
        funext e
        by_cases hea : e = a
        · subst hea
          simp
        · simp [hea]
      have h1 : Sd.M (Function.update n a 0) ∈ L := by
        refine ih _ (fun e he => ?_) (fun e he => ?_)
        · by_cases hea : e = a
          · subst hea
            simp
          · rw [Function.update_of_ne hea]
            exact h0 e fun h => (Finset.mem_insert.1 h).elim hea he
        · by_cases hea : e = a
          · subst hea
            simp
          · rw [Function.update_of_ne hea]
            exact hn e he
      have h2 : Sd.M (n a • Pi.single a (1 : ℤ)) ∈ L := by
        rw [← Sd.M_zpow]
        by_cases hna : n a = 0
        · rw [hna, zpow_zero]
          exact L.one_mem
        · have hb : Δ.IsBoundaryEdge a := by
            by_contra hb
            exact hna (hn a hb)
          obtain ⟨x, hx, hM⟩ := MullerClusterSanity.exists_isEdgeClass_M_single hS a
          rw [hM]
          have hpos : φ x ∈ L := MullerClusterSanity.range_le_of_isLocalizedAlgebra hL ⟨x, rfl⟩
          have hinv : (φ x)⁻¹ ∈ L := MullerClusterSanity.inv_mem_of_isLocalizedAlgebra hL hb hx
          obtain ⟨m, hm | hm⟩ := (n a).eq_nat_or_neg
          · rw [hm, zpow_natCast]
            exact L.pow_mem hpos m
          · rw [hm, zpow_neg, zpow_natCast, ← inv_pow]
            exact L.pow_mem hinv m
      rw [hsplit, Sd.M_add, Units.smul_def]
      exact L.smul_mem (L.mul_mem h1 h2) _
  exact key Finset.univ n (fun e he => absurd (Finset.mem_univ e) he) hn

omit [Fintype F] [Fintype E] [DecidableEq E] in
/-- A normalised monomial in images of classes of the boundary edges of a triangulated marked
surface, with exponents of any sign that vanish at the other edges, lies in the localized skein
algebra, which contains the images of the classes of the boundary edges and their inverses. -/
theorem mem_of_isNormalizedMonomial (hL : IsLocalizedAlgebra o v Δ φ L) {n : E → ℤ}
    (hn : IsLocalizedBracelet.IsBoundaryWeight Δ n)
    {x : E → MullerSkein o ((U : Set S)ᶜ) ℤ[T;T⁻¹] (v ^ 2)}
    (hx : ∀ e, Δ.IsBoundaryEdge e → IsEdgeClass o v Δ e (x e)) {m : K}
    (hm : IsLocalizedBracelet.IsNormalizedMonomial v (fun e => φ (x e)) n m) : m ∈ L := by
  obtain ⟨l, i, -, -, h1, -⟩ := hm
  rw [h1]
  refine L.smul_mem (Subalgebra.list_prod_mem L fun z hz => ?_) _
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hz
  by_cases he : Δ.IsBoundaryEdge e
  · have hpos : φ (x e) ∈ L := MullerClusterSanity.range_le_of_isLocalizedAlgebra hL ⟨x e, rfl⟩
    have hinv : (φ (x e))⁻¹ ∈ L :=
      MullerClusterSanity.inv_mem_of_isLocalizedAlgebra hL he (hx e he)
    obtain ⟨k, hk | hk⟩ := (n e).eq_nat_or_neg
    · rw [hk, zpow_natCast]
      exact L.pow_mem hpos k
    · rw [hk, zpow_neg, zpow_natCast, ← inv_pow]
      exact L.pow_mem hinv k
  · rw [hn e he, zpow_zero]
    exact L.one_mem

omit [Fintype F] [Fintype E] [DecidableEq E] in
/-- The clause that a quantum bracelet lies in the localized skein algebra follows from the
others: an element is a quantum bracelet of the localized skein algebra `L` exactly when `v` is
the variable `T`, `L` is the localized skein algebra and the element is a normalised product of
the image of the class of the bracelet of an integer lamination with a normalised monomial in
images of classes of the boundary edges. -/
theorem isLocalizedBracelet_iff :
    IsLocalizedBracelet o v Δ φ L y ↔
      (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1 ∧ IsLocalizedAlgebra o v Δ φ L ∧
        ∃ (μ : Set S →₀ ℕ) (b : MullerSkein o ((U : Set S)ᶜ) ℤ[T;T⁻¹] (v ^ 2)) (n : E → ℤ)
          (x : E → MullerSkein o ((U : Set S)ᶜ) ℤ[T;T⁻¹] (v ^ 2)) (m : K),
          IsBraceletClass o ((U : Set S)ᶜ) ℤ[T;T⁻¹] v μ b ∧
          (∀ e, ¬ Δ.IsBoundaryEdge e → n e = 0) ∧
          (∀ e, Δ.IsBoundaryEdge e → IsEdgeClass o v Δ e (x e)) ∧
          IsLocalizedBracelet.IsNormalizedMonomial v (fun e => φ (x e)) n m ∧
          IsLocalizedBracelet.IsNormalizedProduct v (φ b) m y := by
  constructor
  · rintro ⟨hv, hL, -, h⟩
    exact ⟨hv, hL, h⟩
  · rintro ⟨hv, hL, μ, b, n, x, m, hb, hn, hx, hm, j, h1, h2⟩
    refine ⟨hv, hL, ?_, μ, b, n, x, m, hb, hn, hx, hm, j, h1, h2⟩
    rw [h1]
    exact L.smul_mem (L.mul_mem (MullerClusterSanity.range_le_of_isLocalizedAlgebra hL ⟨b, rfl⟩)
      (mem_of_isNormalizedMonomial hL hn hx hm)) _

omit [Fintype F] [Fintype E] [DecidableEq E] in
/-- A quantum bracelet of the localized skein algebra lies in it. -/
theorem mem_of_isLocalizedBracelet (h : IsLocalizedBracelet o v Δ φ L y) : y ∈ L :=
  h.2.2.1

omit [Fintype F] [Fintype E] [DecidableEq E] in
/-- An element is a quantum bracelet of one subalgebra only: the localized skein algebra of the
triangulated marked surface. -/
theorem eq_of_isLocalizedBracelet {L' : Subalgebra ℤ[T;T⁻¹] K} {y' : K}
    (h : IsLocalizedBracelet o v Δ φ L y) (h' : IsLocalizedBracelet o v Δ φ L' y') :
    L = L' :=
  MullerClusterSanity.eq_of_isLocalizedAlgebra h.2.1 h'.2.1

omit [Fintype F] [Fintype E] [DecidableEq E] in
/-- Quantum bracelets of a localized skein algebra exist only on a triangulated marked surface:
the surface has a marked point and its boundary is not empty. -/
theorem nonempty_boundary_of_isLocalizedBracelet (h : IsLocalizedBracelet o v Δ φ L y) :
    ((U : Set S)ᶜ).Nonempty ∧ ((𝓡∂ 2).boundary S).Nonempty :=
  MullerClusterSanity.nonempty_boundary_of_isTriangulation h.2.1.1

/-! ### The seed of the triangulation -/

/-- In the quantum seed of the triangulation, the normalised monomial of exponent `n` in images
of classes of the boundary edges is the monomial `M n` of the toric frame: the cluster
variables of the boundary edges are the images of their classes, and the exponent vanishes at
the other edges. -/
theorem isNormalizedMonomial_apply_iff (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (hS : IsTriangulationSeed o v Δ φ Sd) {n : E → ℤ}
    (hn : IsLocalizedBracelet.IsBoundaryWeight Δ n)
    {x : E → MullerSkein o ((U : Set S)ᶜ) ℤ[T;T⁻¹] (v ^ 2)}
    (hx : ∀ e, Δ.IsBoundaryEdge e → IsEdgeClass o v Δ e (x e)) (m : K) :
    IsLocalizedBracelet.IsNormalizedMonomial v (fun e => φ (x e)) n m ↔ m = Sd.M n := by
  rw [isNormalizedMonomial_congr v (c' := fun e => Sd.M (Pi.single e 1)) (fun e he => ?_),
    isNormalizedMonomial_M_iff hv Sd]
  have hb : Δ.IsBoundaryEdge e := by
    by_contra hb
    exact he (hn e hb)
  exact (MullerClusterSanity.M_single_eq_of_isEdgeClass hS (hx e hb)).symm

/-- The quantum bracelets in the quantum seed of the triangulation.  When `Sd` is the seed of
the triangulation, an element is a quantum bracelet of the localized skein algebra exactly when
it is the normalised product of the image of the class of the bracelet of an integer lamination
with a monomial of the toric frame whose exponent is supported on the boundary edges:

`y = v ^ j • (φ b * Sd.M n) = v ^ (-j) • (Sd.M n * φ b)`.

The classes of the boundary edges and the order of the factors of the monomial in them do not
matter. -/
theorem isLocalizedBracelet_iff_of_isTriangulationSeed (hS : IsTriangulationSeed o v Δ φ Sd) :
    IsLocalizedBracelet o v Δ φ L y ↔
      (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1 ∧ IsLocalizedAlgebra o v Δ φ L ∧
        ∃ (μ : Set S →₀ ℕ) (b : MullerSkein o ((U : Set S)ᶜ) ℤ[T;T⁻¹] (v ^ 2)) (n : E → ℤ),
          IsBraceletClass o ((U : Set S)ᶜ) ℤ[T;T⁻¹] v μ b ∧
          IsLocalizedBracelet.IsBoundaryWeight Δ n ∧
          IsLocalizedBracelet.IsNormalizedProduct v (φ b) (Sd.M n) y := by
  rw [isLocalizedBracelet_iff]
  constructor
  · rintro ⟨hv, hL, μ, b, n, x, m, hb, hn, hx, hm, hy⟩
    rw [isNormalizedMonomial_apply_iff hv hS hn hx] at hm
    subst hm
    exact ⟨hv, hL, μ, b, n, hb, hn, hy⟩
  · rintro ⟨hv, hL, μ, b, n, hb, hn, hy⟩
    choose x hx using hS.2.2.1
    exact ⟨hv, hL, μ, b, n, x, Sd.M n, hb, hn, fun e _ => hx e,
      (isNormalizedMonomial_apply_iff hv hS hn (fun e _ => hx e) _).2 rfl, hy⟩

/-! ### The notion given back -/

omit [Fintype F] [DecidableEq E] in
/-- The image of the class of Muller of the bracelet of an integer lamination is a quantum
bracelet of the localized skein algebra: the bracelets of the skein algebra are those with no
weight on the boundary arcs. -/
theorem isLocalizedBracelet_apply (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (hL : IsLocalizedAlgebra o v Δ φ L)
    {μ : Set S →₀ ℕ} {b : MullerSkein o ((U : Set S)ᶜ) ℤ[T;T⁻¹] (v ^ 2)}
    (hb : IsBraceletClass o ((U : Set S)ᶜ) ℤ[T;T⁻¹] v μ b) :
    IsLocalizedBracelet o v Δ φ L (φ b) := by
  choose x hx using
    MullerClusterSanity.exists_isEdgeClass_of_isTriangulation (R := ℤ[T;T⁻¹]) v hL.1
  refine ⟨hv, hL, MullerClusterSanity.range_le_of_isLocalizedAlgebra hL ⟨b, rfl⟩, μ, b, 0, x, 1,
    hb, fun _ _ => rfl, fun e _ => hx e, ⟨Finset.univ.toList, 0, Finset.nodup_toList _,
      fun e => Finset.mem_toList.2 (Finset.mem_univ e), ?_, ?_⟩, 0, by simp, by simp⟩
  · simp
  · simp

/-- With no weight on the boundary arcs there is nothing else: the normalised product of an
element with the monomial of the zero vector is the element. -/
theorem isNormalizedProduct_M_zero_iff (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (Sd : Cluster.QuantumSeed v K ex) (x y : K) :
    IsLocalizedBracelet.IsNormalizedProduct v x (Sd.M 0) y ↔ y = x := by
  rw [Sd.M_zero, isNormalizedProduct_one_iff hv Sd]

/-! ### Values -/

/-- The general value: if the image of the class `b` of the bracelet of an integer lamination
and the monomial of a weight `n` on the boundary arcs satisfy
`φ b * M n = v ^ (2 * c) • (M n * φ b)`, the element `v ^ (-c) • (φ b * M n)` is a quantum
bracelet of the localized skein algebra. -/
theorem isLocalizedBracelet_zpow_smul_mul (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (hS : IsTriangulationSeed o v Δ φ Sd) (hL : IsLocalizedAlgebra o v Δ φ L)
    {μ : Set S →₀ ℕ} {b : MullerSkein o ((U : Set S)ᶜ) ℤ[T;T⁻¹] (v ^ 2)}
    (hb : IsBraceletClass o ((U : Set S)ᶜ) ℤ[T;T⁻¹] v μ b) {n : E → ℤ}
    (hn : IsLocalizedBracelet.IsBoundaryWeight Δ n) {c : ℤ}
    (hc : φ b * Sd.M n = ((v ^ (2 * c) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • (Sd.M n * φ b)) :
    IsLocalizedBracelet o v Δ φ L (((v ^ (-c) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • (φ b * Sd.M n)) :=
  (isLocalizedBracelet_iff_of_isTriangulationSeed hS).2
    ⟨hv, hL, μ, b, n, hb, hn, isNormalizedProduct_zpow_smul_mul v hc⟩

/-- If the image of the class of the bracelet of an integer lamination commutes with the monomial
of a weight on the boundary arcs, as the class of a loop does, their product is a quantum
bracelet of the localized skein algebra. -/
theorem isLocalizedBracelet_mul_M_of_commute (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (hS : IsTriangulationSeed o v Δ φ Sd) (hL : IsLocalizedAlgebra o v Δ φ L)
    {μ : Set S →₀ ℕ} {b : MullerSkein o ((U : Set S)ᶜ) ℤ[T;T⁻¹] (v ^ 2)}
    (hb : IsBraceletClass o ((U : Set S)ᶜ) ℤ[T;T⁻¹] v μ b) {n : E → ℤ}
    (hn : IsLocalizedBracelet.IsBoundaryWeight Δ n) (hc : Commute (φ b) (Sd.M n)) :
    IsLocalizedBracelet o v Δ φ L (φ b * Sd.M n) := by
  have h := isLocalizedBracelet_zpow_smul_mul hv hS hL hb hn (c := 0)
    (by rw [mul_zero, zpow_zero, Units.val_one, one_smul, hc.eq])
  rwa [neg_zero, zpow_zero, Units.val_one, one_smul] at h

/-- The monomials of the seed with exponents supported on the boundary edges, of any sign, are
quantum bracelets of the localized skein algebra: those of the empty lamination. -/
theorem isLocalizedBracelet_M (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (hS : IsTriangulationSeed o v Δ φ Sd) (hL : IsLocalizedAlgebra o v Δ φ L) {n : E → ℤ}
    (hn : IsLocalizedBracelet.IsBoundaryWeight Δ n) (hU : ((U : Set S)ᶜ).Finite) :
    IsLocalizedBracelet o v Δ φ L (Sd.M n) := by
  have h := isLocalizedBracelet_mul_M_of_commute hv hS hL
    ((QuantumBraceletSanity.isBraceletClass_zero_iff o ((U : Set S)ᶜ) ℤ[T;T⁻¹] v
      ⟨by simp, hU, hL.1.2.1⟩ 1).2 rfl) hn
    (by rw [map_one]; exact Commute.one_left _)
  rwa [map_one, one_mul] at h

/-- The unit is a quantum bracelet of the localized skein algebra. -/
theorem isLocalizedBracelet_one (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (hS : IsTriangulationSeed o v Δ φ Sd) (hL : IsLocalizedAlgebra o v Δ φ L)
    (hU : ((U : Set S)ᶜ).Finite) :
    IsLocalizedBracelet o v Δ φ L 1 := by
  have h := isLocalizedBracelet_M hv hS hL (n := 0) (fun _ _ => rfl) hU
  rwa [Sd.M_zero] at h

/-- The powers of the class of a boundary edge, with exponents of either sign, are quantum
bracelets of the localized skein algebra: the boundary arc with the weight `k`.  In particular
the class of a boundary edge and its inverse are quantum bracelets. -/
theorem isLocalizedBracelet_zpow_edge (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (hS : IsTriangulationSeed o v Δ φ Sd) (hL : IsLocalizedAlgebra o v Δ φ L) {e : E}
    (he : Δ.IsBoundaryEdge e) {x : MullerSkein o ((U : Set S)ᶜ) ℤ[T;T⁻¹] (v ^ 2)}
    (hx : IsEdgeClass o v Δ e x) (k : ℤ) (hU : ((U : Set S)ᶜ).Finite) :
    IsLocalizedBracelet o v Δ φ L (φ x ^ k) := by
  have h := isLocalizedBracelet_M hv hS hL (n := k • Pi.single e 1) (fun e' he' => by
    rw [Pi.smul_apply, Pi.single_apply, if_neg, smul_zero]
    rintro rfl
    exact he' he) hU
  rwa [← Sd.M_zpow, MullerClusterSanity.M_single_eq_of_isEdgeClass hS hx] at h

/-- The inverse of the class of a boundary edge is a quantum bracelet of the localized skein
algebra: the boundary arc with the weight `-1`. -/
theorem isLocalizedBracelet_inv_edge (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (hS : IsTriangulationSeed o v Δ φ Sd) (hL : IsLocalizedAlgebra o v Δ φ L) {e : E}
    (he : Δ.IsBoundaryEdge e) {x : MullerSkein o ((U : Set S)ᶜ) ℤ[T;T⁻¹] (v ^ 2)}
    (hx : IsEdgeClass o v Δ e x) (hU : ((U : Set S)ᶜ).Finite) :
    IsLocalizedBracelet o v Δ φ L (φ x)⁻¹ := by
  have h := isLocalizedBracelet_zpow_edge hv hS hL he hx (-1) hU
  rwa [zpow_neg_one] at h

/-- If the image of the class of the bracelet of an integer lamination is the monomial `M a` of
the seed, as it is for a lamination whose curves are edges of the triangulation, with the
weights `a`, then with the weights `n` on the boundary arcs it gives the monomial `M (a + n)`,
which is a quantum bracelet of the localized skein algebra. -/
theorem isLocalizedBracelet_M_add (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (hS : IsTriangulationSeed o v Δ φ Sd) (hL : IsLocalizedAlgebra o v Δ φ L)
    {μ : Set S →₀ ℕ} {b : MullerSkein o ((U : Set S)ᶜ) ℤ[T;T⁻¹] (v ^ 2)}
    (hb : IsBraceletClass o ((U : Set S)ᶜ) ℤ[T;T⁻¹] v μ b) {a : E → ℤ}
    (hφ : φ b = Sd.M a) {n : E → ℤ} (hn : IsLocalizedBracelet.IsBoundaryWeight Δ n) :
    IsLocalizedBracelet o v Δ φ L (Sd.M (a + n)) := by
  have h0 : φ b * Sd.M n =
      ((v ^ (2 * (a ⬝ᵥ Sd.Λ *ᵥ n)) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • (Sd.M n * φ b) := by
    rw [hφ, ← Units.smul_def]
    exact QuantumSeedSanity.M_mul_comm Sd a n
  have h := isLocalizedBracelet_zpow_smul_mul hv hS hL hb hn h0
  rwa [hφ, Sd.M_mul, Units.smul_def, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel,
    zpow_zero, Units.val_one, one_smul] at h

/-- The class of an edge of the triangulation, interior or not, is a quantum bracelet of the
localized skein algebra as soon as it is the class of the bracelet of an integer lamination,
the lamination of the arc of the edge with the weight `1`: it is the cluster variable of the
edge. -/
theorem isLocalizedBracelet_edge_of_isBraceletClass (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (hS : IsTriangulationSeed o v Δ φ Sd) (hL : IsLocalizedAlgebra o v Δ φ L) {e : E}
    {x : MullerSkein o ((U : Set S)ᶜ) ℤ[T;T⁻¹] (v ^ 2)} (hx : IsEdgeClass o v Δ e x)
    {μ : Set S →₀ ℕ} (hb : IsBraceletClass o ((U : Set S)ᶜ) ℤ[T;T⁻¹] v μ x) :
    IsLocalizedBracelet o v Δ φ L (Sd.M (Pi.single e 1)) := by
  rw [MullerClusterSanity.M_single_eq_of_isEdgeClass hS hx]
  exact isLocalizedBracelet_apply hv hL hb

/-! ### Loops -/

omit [Fintype F] [DecidableEq E] in
/-- The Chebyshev polynomial `T_a` of the image of an element is a quantum bracelet of the
localized skein algebra as soon as `T_a` of the element is the class of the bracelet of an
integer lamination: this is the bracelet `Brac_a` of a loop with the weight `a`. -/
theorem isLocalizedBracelet_aeval_chebyshev (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (hL : IsLocalizedAlgebra o v Δ φ L)
    {x : MullerSkein o ((U : Set S)ᶜ) ℤ[T;T⁻¹] (v ^ 2)} {μ : Set S →₀ ℕ} {a : ℕ}
    (hb : IsBraceletClass o ((U : Set S)ᶜ) ℤ[T;T⁻¹] v μ
      (Polynomial.aeval x (Polynomial.Chebyshev.C ℤ[T;T⁻¹] a))) :
    IsLocalizedBracelet o v Δ φ L
      (Polynomial.aeval (φ x) (Polynomial.Chebyshev.C ℤ[T;T⁻¹] a)) := by
  have h := isLocalizedBracelet_apply hv hL hb
  rwa [← Polynomial.aeval_algHom_apply] at h

omit [Fintype F] [DecidableEq E] in
/-- For the weight `2` the quantum bracelet of a loop is `z ^ 2 - 2`, for the image `z` of the
class of the loop, and not the square `z ^ 2`. -/
theorem isLocalizedBracelet_sq_sub_two (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (hL : IsLocalizedAlgebra o v Δ φ L)
    {x : MullerSkein o ((U : Set S)ᶜ) ℤ[T;T⁻¹] (v ^ 2)} {μ : Set S →₀ ℕ}
    (hb : IsBraceletClass o ((U : Set S)ᶜ) ℤ[T;T⁻¹] v μ (x ^ 2 - 2)) :
    IsLocalizedBracelet o v Δ φ L (φ x ^ 2 - 2) := by
  have h := isLocalizedBracelet_apply hv hL hb
  rwa [map_sub, map_pow, map_ofNat] at h

/-- The Chebyshev polynomial `T_a` of the image of an element that commutes with the monomial of
a weight on the boundary arcs, times that monomial, is a quantum bracelet of the localized
skein algebra as soon as `T_a` of the element is the class of the bracelet of an integer
lamination: a loop with the weight `a` together with boundary arcs, which it does not meet. -/
theorem isLocalizedBracelet_aeval_chebyshev_mul_M
    (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1) (hS : IsTriangulationSeed o v Δ φ Sd)
    (hL : IsLocalizedAlgebra o v Δ φ L) {x : MullerSkein o ((U : Set S)ᶜ) ℤ[T;T⁻¹] (v ^ 2)}
    {μ : Set S →₀ ℕ} {a : ℕ}
    (hb : IsBraceletClass o ((U : Set S)ᶜ) ℤ[T;T⁻¹] v μ
      (Polynomial.aeval x (Polynomial.Chebyshev.C ℤ[T;T⁻¹] a))) {n : E → ℤ}
    (hn : IsLocalizedBracelet.IsBoundaryWeight Δ n) (hc : Commute (φ x) (Sd.M n)) :
    IsLocalizedBracelet o v Δ φ L
      (Polynomial.aeval (φ x) (Polynomial.Chebyshev.C ℤ[T;T⁻¹] a) * Sd.M n) := by
  have hc' : Commute (φ (Polynomial.aeval x (Polynomial.Chebyshev.C ℤ[T;T⁻¹] a))) (Sd.M n) := by
    rw [← Polynomial.aeval_algHom_apply, Polynomial.aeval_eq_sum_range]
    exact Commute.sum_left _ _ _ fun i _ => (hc.pow_left i).smul_left _
  have h := isLocalizedBracelet_mul_M_of_commute hv hS hL hb hn hc'
  rwa [← Polynomial.aeval_algHom_apply] at h

/-! ### The mirror map and the bar involution -/

/-- A map `β` of the skew field `K` is a *bar map along* `φ`: it is additive, it sends the image
of the class of a tangle to the image of the class of its mirror image, it inverts the variable
`T` in scalars and it reverses products. -/
def IsBarMap {P : Set S}
    (φ : MullerSkein o P ℤ[T;T⁻¹] (v ^ 2) →ₐ[ℤ[T;T⁻¹]] K) (β : K →+ K) : Prop :=
  (∀ A : MarkedTangle (𝓡∂ 2) P,
      β (φ (mk o P ℤ[T;T⁻¹] (v ^ 2) A)) = φ (mk o P ℤ[T;T⁻¹] (v ^ 2) A.reflect)) ∧
    (∀ (r : ℤ[T;T⁻¹]) (z : K), β (r • z) = LaurentPolynomial.invert r • β z) ∧
    (∀ z w, β (z * w) = β w * β z) ∧ β 1 = 1

/-- Inverting the variable sends a power of `v` to the inverse power, when `v` is the variable. -/
theorem invert_val_zpow (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1) (n : ℤ) :
    LaurentPolynomial.invert ((v ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      ((v ^ (-n) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) := by
  rw [BarInvolutionSanity.val_zpow_eq_T hv, LaurentPolynomial.invert_T,
    BarInvolutionSanity.val_zpow_eq_T hv]

/-- **The bar involution exists**, with no hypothesis on the surface: every skew field of
fractions of the skein algebra has a bar map.  The mirror map of the skein algebra is an
involutive anti-automorphism, semilinear for `T ↦ T⁻¹`, and it extends to the fractions. -/
theorem exists_isBarMap {P : Set S}
    {φ : MullerSkein o P ℤ[T;T⁻¹] (v ^ 2) →ₐ[ℤ[T;T⁻¹]] K}
    (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1) (hφ : IsSkewFieldOfFractions φ.toRingHom) :
    ∃ β : K →+ K, IsBarMap φ β := by
  set σ : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹] :=
    (LaurentPolynomial.invert (R := ℤ)).toRingEquiv.toRingHom with hσ
  have hσv : σ ((v ^ 2 : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = (((v ^ 2)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) := by
    rw [← zpow_natCast, ← zpow_neg]
    exact invert_val_zpow hv _
  obtain ⟨F, hFmk, hFsmul, hFmul, hFone⟩ := exists_mirror o P σ hσv
  have hinv : Function.Involutive F :=
    mirror_involutive hFmk hFsmul LaurentPolynomial.involutive_invert
  let f : MullerSkein o P ℤ[T;T⁻¹] (v ^ 2) →+* Kᵐᵒᵖ :=
    { toFun := fun x => MulOpposite.op (φ (F x))
      map_one' := by rw [hFone, map_one, MulOpposite.op_one]
      map_mul' := fun x y => by rw [hFmul, map_mul, MulOpposite.op_mul]
      map_zero' := by rw [map_zero, map_zero, MulOpposite.op_zero]
      map_add' := fun x y => by rw [map_add, map_add, MulOpposite.op_add] }
  obtain ⟨G, hG, -⟩ := hφ.exists_unique_ringHom f fun x y hxy =>
    hinv.injective (hφ.injective (MulOpposite.op_injective hxy))
  refine ⟨(MulOpposite.opAddEquiv.symm.toAddMonoidHom).comp G.toAddMonoidHom, fun A => ?_,
    fun r z => ?_, fun z w => ?_, ?_⟩
  · change (G (φ.toRingHom _)).unop = _
    rw [hG]
    exact congrArg φ (hFmk A)
  · change (G (r • z)).unop = LaurentPolynomial.invert r • (G z).unop
    have hr : algebraMap ℤ[T;T⁻¹] K r = φ.toRingHom (r • 1) := by
      rw [← Algebra.algebraMap_eq_smul_one]
      exact (φ.commutes r).symm
    have hGr : (G (algebraMap ℤ[T;T⁻¹] K r)).unop =
        algebraMap ℤ[T;T⁻¹] K (LaurentPolynomial.invert r) := by
      rw [hr, hG]
      change φ (F (r • 1)) = _
      rw [hFsmul, hFone, map_smul, map_one, ← Algebra.algebraMap_eq_smul_one]
      rfl
    rw [Algebra.smul_def, map_mul, MulOpposite.unop_mul, hGr, Algebra.smul_def,
      Algebra.commutes]
  · change (G (z * w)).unop = (G w).unop * (G z).unop
    rw [map_mul, MulOpposite.unop_mul]
  · change (G 1).unop = 1
    rw [map_one, MulOpposite.unop_one]

variable {β : K →+ K}

omit [Fintype F] [Fintype E] [DecidableEq E] in
/-- A bar map turns `v ^ n • z` into `v ^ (-n)` times the image of `z`. -/
theorem bar_zpow_smul {P : Set S} {φ : MullerSkein o P ℤ[T;T⁻¹] (v ^ 2) →ₐ[ℤ[T;T⁻¹]] K}
    (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1) (hβ : IsBarMap φ β)
    (n : ℤ) (z : K) :
    β (((v ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • z) =
      ((v ^ (-n) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • β z := by
  rw [hβ.2.1, invert_val_zpow hv]

omit [Fintype F] [Fintype E] [DecidableEq E] in
/-- A bar map sends the product of a list to the product of the images in the reverse order. -/
theorem bar_list_prod {P : Set S} {φ : MullerSkein o P ℤ[T;T⁻¹] (v ^ 2) →ₐ[ℤ[T;T⁻¹]] K}
    (hβ : IsBarMap φ β) (l : List K) :
    β l.prod = (l.reverse.map β).prod := by
  induction l with
  | nil => exact hβ.2.2.2
  | cons a l ih =>
    rw [List.prod_cons, hβ.2.2.1, ih, List.reverse_cons, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton]

omit [Fintype F] [Fintype E] [DecidableEq E] in
/-- A bar map commutes with powers, of either sign. -/
theorem bar_zpow {P : Set S} {φ : MullerSkein o P ℤ[T;T⁻¹] (v ^ 2) →ₐ[ℤ[T;T⁻¹]] K}
    (hβ : IsBarMap φ β) (z : K) (n : ℤ) : β (z ^ n) = β z ^ n := by
  let g : K →+* Kᵐᵒᵖ :=
    { toFun := fun z => MulOpposite.op (β z)
      map_one' := by rw [hβ.2.2.2, MulOpposite.op_one]
      map_mul' := fun x y => by rw [hβ.2.2.1, MulOpposite.op_mul]
      map_zero' := by rw [map_zero, MulOpposite.op_zero]
      map_add' := fun x y => by rw [map_add, MulOpposite.op_add] }
  have h := congrArg MulOpposite.unop (map_zpow₀ g z n)
  rwa [MulOpposite.unop_zpow] at h

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  [Fintype F] [Fintype E] [DecidableEq E] [DivisionRing K] in
/-- The list of the values of a function in the reverse order. -/
theorem reverse_ofFn_eq {α : Type*} {k : ℕ} (f : Fin k → α) :
    (List.ofFn f).reverse = List.ofFn fun i => f (Fin.rev i) := by
  refine List.ext_getElem (by simp) fun i h h' => ?_
  simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn, Fin.rev]
  congr 1
  ext
  simp
  omega

omit [Fintype F] [Fintype E] [DecidableEq E] in
/-- The two orders of a pair of ends at a marked point have opposite exponents, for the bands of
a tangle with marked points on the boundary. -/
theorem endPairExponent_endGerm_swap {P : Set S} (hP : P ⊆ (𝓡∂ 2).boundary S)
    {A A' : MarkedTangle (𝓡∂ 2) P} {γ γ' : ℝ → S} {η η' : ℝ → ℝ} {r r' : ℝ}
    (hA : IsQuantumBracelet.IsBandOver A γ η r) (hA' : IsQuantumBracelet.IsBandOver A' γ' η' r')
    {b b' : Bool} (hb : IsQuantumBracelet.endGerm γ b 0 ∈ P)
    (he : IsQuantumBracelet.endGerm γ b 0 = IsQuantumBracelet.endGerm γ' b' 0) :
    IsQuantumBracelet.endPairExponent o (IsQuantumBracelet.endGerm γ b 0)
        (IsQuantumBracelet.endGerm γ' b') (IsQuantumBracelet.endGerm γ b) =
      -IsQuantumBracelet.endPairExponent o (IsQuantumBracelet.endGerm γ b 0)
        (IsQuantumBracelet.endGerm γ b) (IsQuantumBracelet.endGerm γ' b') := by
  have hmem : ∀ {δ : ℝ → S} {c : Bool}, IsQuantumBracelet.endGerm δ c 0 ∈ P →
      δ 0 ∈ P ∨ δ 1 ∈ P := by
    intro δ c h
    cases c
    · exact Or.inl (by rwa [QuantumBraceletSanity.endGerm_false] at h)
    · exact Or.inr (by rwa [QuantumBraceletSanity.endGerm_true, sub_zero] at h)
  have hcont : ∀ {A : MarkedTangle (𝓡∂ 2) P} {δ : ℝ → S} {η : ℝ → ℝ} {r : ℝ},
      IsQuantumBracelet.IsBandOver A δ η r → ∀ {c : Bool},
      IsQuantumBracelet.endGerm δ c 0 ∈ P →
      ContinuousOn (IsQuantumBracelet.endGerm δ c) (Set.Icc 0 (1 / 2)) ∧
        ∀ s ∈ Set.Ioc (0 : ℝ) (1 / 2),
          IsQuantumBracelet.endGerm δ c s ≠ IsQuantumBracelet.endGerm δ c 0 := by
    intro A δ η r hA c hc
    refine ⟨(QuantumBraceletSanity.continuousOn_endGerm
      (QuantumBraceletSanity.mem_and_continuousOn_of_isBandOver hA (hmem hc) hP).2.2 c).mono
        (Set.Icc_subset_Icc le_rfl (by norm_num)), fun s hs h => ?_⟩
    exact (QuantumBraceletSanity.endGerm_mem_of_isBandOver hP hA c
      ⟨hs.1, lt_of_le_of_lt hs.2 (by norm_num)⟩).2 (h ▸ hc)
  obtain ⟨h1, h2⟩ := hcont hA hb
  obtain ⟨h1', h2'⟩ := hcont hA' (c := b') (he ▸ hb)
  exact QuantumBraceletSanity.endPairExponent_swap o (by norm_num : (0 : ℝ) < 1 / 2) h1 h1' rfl
    he.symm h2 (he ▸ h2')

omit [Fintype F] [Fintype E] [DecidableEq E] in
/-- The exponent of the ends of a curve against those of another is the opposite of the exponent
in the other order, for the bands of tangles with marked points on the boundary. -/
theorem crossExponent_swap {P : Set S} (hP : P ⊆ (𝓡∂ 2).boundary S)
    {A A' : MarkedTangle (𝓡∂ 2) P} {γ γ' : ℝ → S} {η η' : ℝ → ℝ} {r r' : ℝ}
    (hA : IsQuantumBracelet.IsBandOver A γ η r)
    (hA' : IsQuantumBracelet.IsBandOver A' γ' η' r') :
    IsQuantumBracelet.crossExponent o P γ' γ = -IsQuantumBracelet.crossExponent o P γ γ' := by
  classical
  rw [IsQuantumBracelet.crossExponent, IsQuantumBracelet.crossExponent, Finset.sum_comm,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b' _ => ?_
  by_cases h : IsQuantumBracelet.endGerm γ b 0 ∈ P ∧
      IsQuantumBracelet.endGerm γ b 0 = IsQuantumBracelet.endGerm γ' b' 0
  · rw [if_pos h, if_pos ⟨h.2 ▸ h.1, h.2.symm⟩, ← h.2]
    exact endPairExponent_endGerm_swap hP hA hA' h.1 h.2
  · rw [if_neg h, if_neg, neg_zero]
    rintro ⟨h1, h2⟩
    exact h ⟨h2 ▸ h1, h2.symm⟩

omit [Fintype F] [Fintype E] [DecidableEq E] in
/-- Reflected in the height, an arc that returns to its marked point has the opposite exponent
of its two ends, as its higher end becomes the lower. -/
theorem selfExponent_neg {P : Set S} (hP : P ⊆ (𝓡∂ 2).boundary S)
    {A : MarkedTangle (𝓡∂ 2) P} {γ : ℝ → S} {η : ℝ → ℝ} {r : ℝ}
    (hA : IsQuantumBracelet.IsBandOver A γ η r) :
    IsQuantumBracelet.selfExponent o P γ (fun t => -η t) =
      -IsQuantumBracelet.selfExponent o P γ η := by
  classical
  rw [IsQuantumBracelet.selfExponent, IsQuantumBracelet.selfExponent]
  by_cases h : γ 0 ∈ P ∧ γ 1 = γ 0
  · rw [if_pos h, if_pos h]
    have hne : η 0 ≠ η 1 := by
      intro he
      obtain ⟨-, -, -, hloop | harc⟩ := hA
      · exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
          (VerticalBandFamily.isInteriorPoint_curve hloop.1.1 0) (hP h.1)
      · have h0 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, by norm_num⟩
        have h1 : ((1 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨⟨zero_le_one, le_rfl⟩, by norm_num⟩
        have := (harc.1.2.2.2.1 0 0 _ h0 _ h1 (by simp [h.2, he])).2
        simp at this
    have hsw := endPairExponent_endGerm_swap (o := o) hP hA hA (b := false) (b' := true)
      (by rw [QuantumBraceletSanity.endGerm_false]; exact h.1)
      (by rw [QuantumBraceletSanity.endGerm_false, QuantumBraceletSanity.endGerm_true, sub_zero,
        h.2])
    rw [QuantumBraceletSanity.endGerm_false] at hsw
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [if_pos (neg_lt_neg hlt), if_neg (not_lt.2 hlt.le), hsw, neg_neg]
    · rw [if_neg (not_lt.2 (neg_le_neg hlt.le)), if_pos hlt, hsw]
  · rw [if_neg h, if_neg h, neg_zero]

omit [Fintype F] [Fintype E] [DecidableEq E] in
/-- The mirror image of a vertical band is the vertical band at the opposite heights. -/
theorem isBandOver_reflect {P : Set S} {A : MarkedTangle (𝓡∂ 2) P} {γ : ℝ → S} {η : ℝ → ℝ}
    {r : ℝ} (hA : IsQuantumBracelet.IsBandOver A γ η r) :
    IsQuantumBracelet.IsBandOver A.reflect γ (fun t => -η t) r := by
  obtain ⟨hr, hinj, hset, hpar⟩ := hA
  have hb : mirroredBand (verticalBand γ η r) = verticalBand γ (fun t => -η t) r :=
    funext fun p => by
      simp [mirroredBand, heightMirror_apply, acrossReversal_apply, verticalBand_apply]
      ring
  refine ⟨hr, hinj, ?_, ?_⟩
  · rw [StatedTangle.reflect_fst, hset, ← hb, image_mirroredBand_bandRect]
  · rcases hpar with h | h
    · refine Or.inl ?_
      have h' := isTangleParam_mirroredBand h
      rw [← hb]
      convert h' using 2
    · refine Or.inr ?_
      have h' := isTangleParam_mirroredBand h
      rw [← hb]
      convert h' using 2

omit [Fintype F] [Fintype E] [DecidableEq E] in
/-- **The classes of Muller of the bracelets are bar-invariant.**  On every marked surface with
marked points on its boundary a bar map fixes the image of the class of Muller of the bracelet of
every integer lamination: the mirror image of an ordered product of bands is the product in the
other order, whose exponent is the opposite one. -/
theorem bar_apply_of_isBraceletClass {P : Set S}
    {φ : MullerSkein o P ℤ[T;T⁻¹] (v ^ 2) →ₐ[ℤ[T;T⁻¹]] K}
    (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1) (hP : P ⊆ (𝓡∂ 2).boundary S)
    (hβ : IsBarMap φ β) {μ : Set S →₀ ℕ} {b : MullerSkein o P ℤ[T;T⁻¹] (v ^ 2)}
    (hb : IsBraceletClass o P ℤ[T;T⁻¹] v μ b) : β (φ b) = φ b := by
  classical
  obtain ⟨hsmul, hmul, hone⟩ := hβ.2
  obtain ⟨-, -, ⟨n, y, k, C, γ, η, r, A, hl, hA, rfl, rfl⟩, huniq⟩ := hb
  -- the product of the mirror images in the other order
  have hprod : IsQuantumBracelet.IsProduct o P ℤ[T;T⁻¹] (v ^ 2) μ
      (-IsQuantumBracelet.exponent o P (fun i => (μ (C i) : ℤ)) γ η)
      (List.ofFn fun i =>
        if C (Fin.rev i) ∩ P = ∅ then
          Polynomial.aeval (mk o P ℤ[T;T⁻¹] (v ^ 2) (A (Fin.rev i)).reflect)
            (Polynomial.Chebyshev.C ℤ[T;T⁻¹] (μ (C (Fin.rev i))))
        else mk o P ℤ[T;T⁻¹] (v ^ 2) (A (Fin.rev i)).reflect ^ μ (C (Fin.rev i))).prod := by
    refine ⟨k, fun i => C (Fin.rev i), fun i => γ (Fin.rev i), fun i t => -η (Fin.rev i) t,
      fun i => r (Fin.rev i), fun i => (A (Fin.rev i)).reflect, ?_,
      fun i => ⟨(hA _).1, isBandOver_reflect (hA _).2⟩, ?_, rfl⟩
    · refine (List.Perm.trans ?_ hl)
      rw [← reverse_ofFn_eq]
      exact List.reverse_perm _
    · unfold IsQuantumBracelet.exponent
      rw [← Finset.sum_neg_distrib]
      simp only [fun i => selfExponent_neg (o := o) hP (hA i).2, mul_neg, neg_add,
        ← Finset.sum_neg_distrib]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 1
      · exact (Equiv.sum_comp Fin.revPerm
          (fun i => -((μ (C i) : ℤ) * IsQuantumBracelet.selfExponent o P (γ i) (η i)))).symm
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_nbij' (fun p => ⟨Fin.rev p.2, Fin.rev p.1⟩)
        (fun p => ⟨Fin.rev p.2, Fin.rev p.1⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨i, j⟩ hp
        simpa using hp
      · rintro ⟨i, j⟩ hp
        simpa using hp
      · rintro ⟨i, j⟩ -
        simp
      · rintro ⟨i, j⟩ -
        simp
      · rintro ⟨i, j⟩ -
        simp only [Fin.rev_rev]
        rw [crossExponent_swap (o := o) hP (hA i).2 (hA j).2]
        ring
  have hy := huniq _ _ hprod
  have hx := huniq _ _ ⟨k, C, γ, η, r, A, hl, hA, rfl, rfl⟩
  conv_lhs => rw [hx]
  rw [hy, map_smul φ, map_smul φ, hsmul, invert_val_zpow hv]
  congr 1
  rw [map_list_prod φ, bar_list_prod hβ, map_list_prod φ, List.map_reverse, List.map_ofFn,
    List.map_ofFn, List.map_ofFn]
  congr 1
  rw [reverse_ofFn_eq]
  congr 1
  funext i
  simp only [Function.comp_apply]
  have hpow : ∀ (z : K) (m : ℕ), β (z ^ m) = β z ^ m := fun z m => by
    induction m with
    | zero => rw [pow_zero, pow_zero, hone]
    | succ m ih => rw [pow_succ, hmul, ih, ← pow_succ']
  have hpoly : ∀ (z : K) (p : Polynomial ℤ[T;T⁻¹]), β (Polynomial.aeval z p) =
      Polynomial.aeval (β z) (p.map (LaurentPolynomial.invert (R := ℤ) : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹])) :=
    fun z p => by
    induction p using Polynomial.induction_on' with
    | add p p' hp hp' => rw [map_add, map_add, Polynomial.map_add, map_add, hp, hp']
    | monomial m a =>
      rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
        ← Algebra.smul_def, ← Algebra.smul_def, hsmul, hpow]
      rfl
  split_ifs
  · rw [← Polynomial.aeval_algHom_apply φ, hpoly, hβ.1, Polynomial.Chebyshev.map_C,
      ← Polynomial.aeval_algHom_apply φ]
  · rw [map_pow φ, hpow, hβ.1, map_pow φ]

omit [Fintype F] [Fintype E] [DecidableEq E] in
/-- **The defining property of the powers of `v`: every quantum bracelet of the localized skein
algebra is fixed by the bar map**, when the bar map fixes the classes of the boundary edges.
Nothing is assumed on the classes of the bracelets. -/
theorem bar_eq_of_isLocalizedBracelet (hβ : IsBarMap φ β) (h : IsLocalizedBracelet o v Δ φ L y)
    (hedge : ∀ e x, Δ.IsBoundaryEdge e → IsEdgeClass o v Δ e x → β (φ x) = φ x) : β y = y := by
  obtain ⟨hv, hL, -, μ, b, n, x, m, hb, hn, hx, ⟨l, i, -, -, hm1, hm2⟩, j, hy1, hy2⟩ := h
  have hfac : ∀ e, β (φ (x e) ^ n e) = φ (x e) ^ n e := by
    intro e
    by_cases he : Δ.IsBoundaryEdge e
    · rw [bar_zpow hβ, hedge e _ he (hx e he)]
    · rw [hn e he, zpow_zero, hβ.2.2.2]
  have hm : β m = m := by
    conv_lhs => rw [hm1]
    rw [bar_zpow_smul hv hβ, bar_list_prod hβ, ← List.map_reverse, List.map_map,
      List.map_congr_left (f := β ∘ fun e => φ (x e) ^ n e) fun e _ => hfac e, ← hm2]
  conv_lhs => rw [hy1]
  rw [bar_zpow_smul hv hβ, hβ.2.2.1, hm,
    bar_apply_of_isBraceletClass hv hL.1.2.1 hβ hb, ← hy2]

omit [Fintype F] [Fintype E] [DecidableEq E] in
/-- The mirror image of the class of an edge is a class of that edge: the arc is the same, its
heights and Muller's exponent change their signs. -/
theorem exists_isEdgeClass_bar (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (hβ : IsBarMap φ β) {e : E} {x : MullerSkein o ((U : Set S)ᶜ) ℤ[T;T⁻¹] (v ^ 2)}
    (hx : IsEdgeClass o v Δ e x) :
    ∃ x', IsEdgeClass o v Δ e x' ∧ φ x' = β (φ x) := by
  obtain ⟨hU, f, k, A, a, n, he, hside, hA, rfl, hn⟩ := hx
  refine ⟨((v ^ (-n) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) •
      mk o ((U : Set S)ᶜ) ℤ[T;T⁻¹] (v ^ 2) A.reflect,
    ⟨hU, f, k, A.reflect, mirroredBand a, -n, he, ?_, ?_, rfl, ?_⟩, ?_⟩
  · obtain ⟨c, hpar, hc, h1, h2, h3⟩ := hside
    refine ⟨c, ?_, fun t ht => ⟨(hc t ht).1, fun s hs => ?_⟩, h1, h2, h3⟩
    · convert isTangleParam_mirroredBand hpar using 2
    · rw [mirroredBand_apply]
      exact (hc t ht).2 (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · rw [StatedTangle.reflect_fst, hA, ← bandSystemSet_mirroredBand]
    congr 1
    funext i
    exact Fin.elim0 i
  · simp only [mirroredBand_apply, neg_zero]
    have key : ∀ {h₀ h₁ : ℝ} {m : ℤ}, IsEdgeClass.IsEndExponent Δ.side f k h₀ h₁ m →
        IsEdgeClass.IsEndExponent Δ.side f k (-h₀) (-h₁) (-m) := by
      rintro h₀ h₁ m ⟨e1, e2, e3⟩
      refine ⟨fun h => ⟨fun hh => ?_, fun hh => ?_⟩, fun h => ⟨fun hh => ?_, fun hh => ?_⟩,
        fun h h' => by rw [e3 h h', neg_zero]⟩
      · rw [(e1 h).2 (neg_lt_neg_iff.1 hh)]
      · rw [(e1 h).1 (neg_lt_neg_iff.1 hh), neg_neg]
      · rw [(e2 h).2 (neg_lt_neg_iff.1 hh)]
      · rw [(e2 h).1 (neg_lt_neg_iff.1 hh), neg_neg]
    rcases hn with ⟨h, h0⟩ | ⟨hne, o', ho', h⟩
    · exact Or.inl ⟨h.imp_right (congrArg Neg.neg), by rw [h0, neg_zero]⟩
    · exact Or.inr ⟨fun h' => hne (neg_inj.1 h'), o', ho',
        h.imp (fun h => ⟨h.1, key h.2⟩) fun h => ⟨h.1, key h.2⟩⟩
  · rw [map_smul, map_smul, bar_zpow_smul hv hβ, hβ.1]

/-- In a surface with the seed of the triangulation the bar map fixes every quantum bracelet of
the localized skein algebra, with no further hypothesis: each edge has only one class. -/
theorem bar_eq_of_isTriangulationSeed (hS : IsTriangulationSeed o v Δ φ Sd) (hβ : IsBarMap φ β)
    (h : IsLocalizedBracelet o v Δ φ L y) : β y = y :=
  bar_eq_of_isLocalizedBracelet hβ h fun _ _ _ hx => by
    obtain ⟨x', hx', he⟩ := exists_isEdgeClass_bar h.1 hβ hx
    rw [← he, MullerClusterSanity.eq_of_isEdgeClass_of_isTriangulationSeed hS hx' hx]

/-- A non-zero quantum bracelet of the localized skein algebra has no other multiple by a power
of `v` that is a quantum bracelet, in a surface with the seed of the triangulation: the power of
`q ^ (1 / 2)` is forced, for the bracelets of loops and arcs as for the boundary weights. -/
theorem eq_zero_of_isLocalizedBracelet_zpow_smul (hS : IsTriangulationSeed o v Δ φ Sd)
    (h : IsLocalizedBracelet o v Δ φ L y) (hy : y ≠ 0) {j : ℤ}
    (h' : IsLocalizedBracelet o v Δ φ L (((v ^ j : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • y)) : j = 0 := by
  obtain ⟨β, hβ⟩ := exists_isBarMap h.1 hS.2.1
  have h1 := bar_eq_of_isTriangulationSeed hS hβ h'
  rw [bar_zpow_smul h.1 hβ, bar_eq_of_isTriangulationSeed hS hβ h] at h1
  have := zpow_eq_of_smul_eq h.1 Sd hy h1
  omega

/-- The element `v • 1` is not a quantum bracelet of the localized skein algebra of a surface
with the seed of the triangulation, while `1` is one. -/
theorem not_isLocalizedBracelet_smul_one (hS : IsTriangulationSeed o v Δ φ Sd) :
    ¬ IsLocalizedBracelet o v Δ φ L ((v : ℤ[T;T⁻¹]) • (1 : K)) := by
  intro h
  obtain ⟨μ, b, n, x, m, hb, -⟩ := h.2.2.2
  have h1 := eq_zero_of_isLocalizedBracelet_zpow_smul hS
    (isLocalizedBracelet_one h.1 hS h.2.1 hb.1.2.1) one_ne_zero (j := 1) (by rwa [zpow_one])
  exact one_ne_zero h1

/-! ### Theta functions -/

omit [Fintype E] in
/-- A point of the interior of the positive chamber has positive coordinates at the exchangeable
indices. -/
theorem pos_of_mem_interior_positiveChamber {Q : E → ℝ}
    (hQ : Q ∈ interior (Cluster.positiveChamber ex)) (j : ex) : 0 < Q j := by
  have hcont : Continuous fun t : ℝ => Q - t • Pi.single (j : E) (1 : ℝ) := by fun_prop
  have h0 : (0 : ℝ) ∈ (fun t : ℝ => Q - t • Pi.single (j : E) (1 : ℝ)) ⁻¹'
      interior (Cluster.positiveChamber ex) := by
    simpa using hQ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_interior.preimage hcont) 0 h0
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have h := interior_subset (hball hmem) j j.2
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h
  linarith [half_pos hε]

/-- The theta functions of the exponents supported on the boundary edges are quantum bracelets
of the localized skein algebra.  For an exponent `m` that vanishes at the edges that are not
boundary edges, an end point `Q` in the interior of the positive chamber of the seed, every
scattering diagram `𝔇` of the seed and every parameter `q`, the theta function `ϑ_{Q, m}` is
the monomial `M m` of the seed, which is the quantum bracelet of the boundary arcs with the
weights `m`. -/
theorem isLocalizedBracelet_finsum_quantumTheta (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (hS : IsTriangulationSeed o v Δ φ Sd) (hL : IsLocalizedAlgebra o v Δ φ L)
    (𝔇 : Cluster.ScatteringDiagram Sd.B ℤ[T;T⁻¹]) (q : ℤ[T;T⁻¹]ˣ) {Q : E → ℝ}
    (hQ : Q ∈ interior (Cluster.positiveChamber ex)) {m : E → ℤ}
    (hm : IsLocalizedBracelet.IsBoundaryWeight Δ m) (hU : ((U : Set S)ᶜ).Finite) :
    IsLocalizedBracelet o v Δ φ L (∑ᶠ a : E → ℤ, 𝔇.quantumTheta q Q m a • Sd.M a) := by
  have hθ : ∀ a, 𝔇.quantumTheta q Q m a = if a = m then 1 else 0 := by
    intro a
    by_cases hm0 : m = 0
    · subst hm0
      exact BrokenLineSanity.quantumTheta_zero 𝔇 q Q a
    · refine BrokenLineSanity.quantumTheta_of_mem_positiveChamber Sd.principal_skew 𝔇 q hm0
        (fun j hj => ?_) (fun j => ?_) a
      · have h0 : m j = 0 := hm j fun hb =>
          ((MullerClusterSanity.not_mem_ex_iff_isBoundaryEdge hS j).2 hb) hj
        simp [h0]
      · rw [WallSanity.intPairing_wallNormal_single]
        exact pos_of_mem_interior_positiveChamber hQ j
  have hsum : ∑ᶠ a : E → ℤ, 𝔇.quantumTheta q Q m a • Sd.M a = Sd.M m := by
    rw [finsum_eq_single _ m fun a ha => by rw [hθ, if_neg ha, zero_smul], hθ, if_pos rfl,
      one_smul]
  rw [hsum]
  exact isLocalizedBracelet_M hv hS hL hm hU

/-! ### The class of Muller of two arcs -/

section TwoArcs

open HalfPlaneBand HalfPlaneCrossing MullerBraceletSanity

variable {K : Type*} [DivisionRing K] [Algebra ℤ[T;T⁻¹] K] (v : ℤ[T;T⁻¹]ˣ)
  (φ : MullerSkein HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks ℤ[T;T⁻¹] (v ^ 2)
    →ₐ[ℤ[T;T⁻¹]] K)

/-- **The class of Muller is the normalised monomial.**  In the half-plane with the three marked
points, the near arc and the far arc end at one marked point, and their classes `a` and `b` do
not commute.  For every homomorphism `φ` of the skein algebra into a skew field, the image of
the class of Muller of the near arc with weight `j` and the far arc with weight `k`, in which
all the ends at the marked point are simultaneous, is the normalised monomial of exponent
`(j, k)` in `φ a` and `φ b`: the power of `v` of the signed count of the pairs of ends is the
power for which the product is the same in the reverse order. -/
theorem isNormalizedMonomial_of_isBraceletClass_nearCurve_add_farCurve {j k : ℕ} (hj : j ≠ 0)
    (hk : k ≠ 0)
    {x : MullerSkein HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks ℤ[T;T⁻¹] (v ^ 2)}
    (hx : IsBraceletClass HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks ℤ[T;T⁻¹] v
      (Finsupp.single nearCurve j + Finsupp.single farCurve k) x) :
    IsLocalizedBracelet.IsNormalizedMonomial v
      ![φ (mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks ℤ[T;T⁻¹] (v ^ 2)
          (nearArc pt_mem_threeMarks)),
        φ (mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks ℤ[T;T⁻¹] (v ^ 2)
          (farArc pt_mem_threeMarks))]
      ![(j : ℤ), (k : ℤ)] (φ x) := by
  refine ⟨[1, 0], ((j * k : ℕ) : ℤ), by decide, fun e => by fin_cases e <;> simp, ?_, ?_⟩
  · rw [(QuantumBraceletSanity.isBraceletClass_nearCurve_add_farCurve_iff _ v hj hk x).1 hx,
      zpow_natCast, map_smul, map_mul, map_pow, map_pow]
    simp
  · rw [(QuantumBraceletSanity.isBraceletClass_nearCurve_add_farCurve_iff' _ v hj hk x).1 hx,
      zpow_neg, zpow_natCast, map_smul, map_mul, map_pow, map_pow]
    simp

/-- **The class of Muller of two arcs is the normalised product of their classes.**  In the
half-plane with the three marked points, for every homomorphism `φ` of the skein algebra into a
skew field, the image of the class of Muller of the near arc with weight `j` and the far arc
with weight `k` is the normalised product of the images of the `j`-th power of the class of the
near arc and of the `k`-th power of the class of the far arc. -/
theorem isNormalizedProduct_of_isBraceletClass_nearCurve_add_farCurve {j k : ℕ} (hj : j ≠ 0)
    (hk : k ≠ 0)
    {x : MullerSkein HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks ℤ[T;T⁻¹] (v ^ 2)}
    (hx : IsBraceletClass HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks ℤ[T;T⁻¹] v
      (Finsupp.single nearCurve j + Finsupp.single farCurve k) x) :
    IsLocalizedBracelet.IsNormalizedProduct v
      (φ (mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks ℤ[T;T⁻¹] (v ^ 2)
        (nearArc pt_mem_threeMarks) ^ j))
      (φ (mk HalfPlaneBand.halfPlaneOrientation MullerSanity.threeMarks ℤ[T;T⁻¹] (v ^ 2)
        (farArc pt_mem_threeMarks) ^ k)) (φ x) := by
  refine ⟨-((j * k : ℕ) : ℤ), ?_, ?_⟩
  · rw [(QuantumBraceletSanity.isBraceletClass_nearCurve_add_farCurve_iff' _ v hj hk x).1 hx,
      zpow_neg, zpow_natCast, map_smul, map_mul]
  · rw [(QuantumBraceletSanity.isBraceletClass_nearCurve_add_farCurve_iff _ v hj hk x).1 hx,
      neg_neg, zpow_natCast, map_smul, map_mul]

end TwoArcs

/-! ### The triangulated disc -/

section Disc

open Manifold Surface.MarkedDisc Skein.MarkedDisc

variable {K : Type*} [DivisionRing K] [Algebra ℤ[T;T⁻¹] K] {v : ℤ[T;T⁻¹]ˣ}
  {φ : MullerSkein (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (v ^ 2)
    →ₐ[ℤ[T;T⁻¹]] K} {L : Subalgebra ℤ[T;T⁻¹] K}

/-- **A real example: the powers of a boundary arc of the disc.**  The disc with three marked
points on its boundary circle is triangulated by one ideal triangle, whose three edges are
boundary arcs.  In its localized skein algebra, for every skew field of fractions of the skein
algebra, all the powers, with exponents of either sign, of the class of the chord from the
marked point `k` to the marked point `k + 1` are quantum bracelets: the boundary arc `k` with
the weight `n`. -/
theorem isLocalizedBracelet_disc_zpow (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (hL : IsLocalizedAlgebra (ClosedBall.orientation 2) v triangulation φ L) (k : Fin 3) (n : ℤ) :
    IsLocalizedBracelet (ClosedBall.orientation 2) v triangulation φ L
      (φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (v ^ 2)
        (arcTangleOpens k)) ^ n) := by
  refine isLocalizedBracelet_iff.2 ⟨hv, hL, 0, 1, Pi.single k n,
    fun e => mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (v ^ 2)
      (arcTangleOpens e),
    φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (v ^ 2)
      (arcTangleOpens k)) ^ n,
    (QuantumBraceletSanity.isBraceletClass_zero_iff _ _ _ v
      ⟨by simp, MullerSkeinSanity.finite_compl_disc, hL.1.2.1⟩ 1).2 rfl,
    fun e he => absurd (MullerClusterSanity.disc_isBoundaryEdge e) he,
    fun e _ => MullerSkeinSanity.isEdgeClass_arc v e,
    ⟨[0, 1, 2], 0, by decide, fun e => by fin_cases e <;> simp, ?_, ?_⟩, 0, ?_, ?_⟩
  · fin_cases k <;> simp
  · fin_cases k <;> simp
  · simp
  · simp

/-- The two chords of the disc that end at the marked point `1` quasi-commute in every skew
field of fractions: `x₁ * x₀ = v ^ 2 • (x₀ * x₁)` for the images `x₀` and `x₁` of their
classes. -/
theorem map_arc_one_mul_map_arc_zero :
    φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (v ^ 2)
        (arcTangleOpens 1)) *
      φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (v ^ 2)
        (arcTangleOpens 0)) =
    ((v ^ (2 : ℤ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) •
      (φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (v ^ 2)
        (arcTangleOpens 0)) *
      φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (v ^ 2)
        (arcTangleOpens 1))) := by
  rw [← map_mul, mk_arc_one_mul_mk_arc_zero ℤ[T;T⁻¹] (v ^ 2), map_smul, map_mul]
  rfl

/-- **A real example with a power of `v`: two boundary arcs that end at one marked point.**  On
the triangulated disc with three marked points, the boundary arcs `0` and `1`, each with the
weight `1`, give the quantum bracelet `v • (x₀ * x₁) = v⁻¹ • (x₁ * x₀)` of the localized skein
algebra, for the images `x₀` and `x₁` of the classes of the two chords: the class of Muller of
the two arcs with simultaneous ends at the marked point `1`. -/
theorem isLocalizedBracelet_disc_smul_mul (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (hL : IsLocalizedAlgebra (ClosedBall.orientation 2) v triangulation φ L) :
    IsLocalizedBracelet (ClosedBall.orientation 2) v triangulation φ L
      ((v : ℤ[T;T⁻¹]) •
        (φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (v ^ 2)
          (arcTangleOpens 0)) *
        φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (v ^ 2)
          (arcTangleOpens 1)))) := by
  refine isLocalizedBracelet_iff.2 ⟨hv, hL, 0, 1, ![1, 1, 0],
    fun e => mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (v ^ 2)
      (arcTangleOpens e),
    (v : ℤ[T;T⁻¹]) •
      (φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (v ^ 2)
        (arcTangleOpens 0)) *
      φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (v ^ 2)
        (arcTangleOpens 1))),
    (QuantumBraceletSanity.isBraceletClass_zero_iff _ _ _ v
      ⟨by simp, MullerSkeinSanity.finite_compl_disc, hL.1.2.1⟩ 1).2 rfl,
    fun e he => absurd (MullerClusterSanity.disc_isBoundaryEdge e) he,
    fun e _ => MullerSkeinSanity.isEdgeClass_arc v e,
    ⟨[0, 1, 2], 1, by decide, fun e => by fin_cases e <;> simp, ?_, ?_⟩, 0, ?_, ?_⟩
  · simp
  · have h : ((v ^ (-1 : ℤ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • ((v ^ (2 : ℤ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) •
        (φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (v ^ 2)
          (arcTangleOpens 0)) *
        φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (v ^ 2)
          (arcTangleOpens 1))) = (v : ℤ[T;T⁻¹]) •
        (φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (v ^ 2)
          (arcTangleOpens 0)) *
        φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (v ^ 2)
          (arcTangleOpens 1))) := by
      rw [smul_smul, ← Units.val_mul, ← zpow_add]
      norm_num
    rw [← h, ← map_arc_one_mul_map_arc_zero]
    simp
  · simp
  · simp

/-- **A real example with a negative weight.**  On the triangulated disc with three marked
points, the boundary arc `0` with the weight `-1` and the boundary arc `1` with the weight `1`
give the quantum bracelet `v⁻¹ • (x₀⁻¹ * x₁) = v • (x₁ * x₀⁻¹)` of the localized skein algebra,
for the images `x₀` and `x₁` of the classes of the two chords. -/
theorem isLocalizedBracelet_disc_smul_inv_mul (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (hL : IsLocalizedAlgebra (ClosedBall.orientation 2) v triangulation φ L) :
    IsLocalizedBracelet (ClosedBall.orientation 2) v triangulation φ L
      (((v⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) •
        ((φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (v ^ 2)
          (arcTangleOpens 0)))⁻¹ *
        φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (v ^ 2)
          (arcTangleOpens 1)))) := by
  have hinv : (φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹]
        (v ^ 2) (arcTangleOpens 0)))⁻¹ *
      φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (v ^ 2)
        (arcTangleOpens 1)) =
      ((v ^ (2 : ℤ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) •
        (φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (v ^ 2)
          (arcTangleOpens 1)) *
        (φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (v ^ 2)
          (arcTangleOpens 0)))⁻¹) := by
    have h := map_arc_one_mul_map_arc_zero (φ := φ)
    generalize φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (v ^ 2)
      (arcTangleOpens 0)) = x₀ at h ⊢
    generalize φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (v ^ 2)
      (arcTangleOpens 1)) = x₁ at h ⊢
    by_cases h0 : x₀ = 0
    · simp [h0]
    · have h' := congrArg (fun z => x₀⁻¹ * z * x₀⁻¹) h
      simp only [mul_smul_comm, smul_mul_assoc] at h'
      rw [mul_assoc x₀⁻¹, mul_assoc x₁, mul_inv_cancel₀ h0, mul_one, inv_mul_cancel_left₀ h0] at h'
      exact h'
  refine isLocalizedBracelet_iff.2 ⟨hv, hL, 0, 1, ![-1, 1, 0],
    fun e => mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (v ^ 2)
      (arcTangleOpens e),
    ((v⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) •
      ((φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (v ^ 2)
        (arcTangleOpens 0)))⁻¹ *
      φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (v ^ 2)
        (arcTangleOpens 1))),
    (QuantumBraceletSanity.isBraceletClass_zero_iff _ _ _ v
      ⟨by simp, MullerSkeinSanity.finite_compl_disc, hL.1.2.1⟩ 1).2 rfl,
    fun e he => absurd (MullerClusterSanity.disc_isBoundaryEdge e) he,
    fun e _ => MullerSkeinSanity.isEdgeClass_arc v e,
    ⟨[0, 1, 2], -1, by decide, fun e => by fin_cases e <;> simp, ?_, ?_⟩, 0, ?_, ?_⟩
  · simp
  · rw [hinv, smul_smul, ← Units.val_mul, ← zpow_neg_one, ← zpow_add]
    simp
  · simp
  · simp

/-- The bar map fixes the image of the class of each chord of the triangulated disc. -/
theorem bar_apply_disc_arc {β : K →+ K} (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (hβ : IsBarMap φ β) (k : Fin 3)
    {x : MullerSkein (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (v ^ 2)}
    (hx : IsEdgeClass (ClosedBall.orientation 2) v triangulation k x) : β (φ x) = φ x := by
  obtain ⟨x', hx', he⟩ := exists_isEdgeClass_bar hv hβ hx
  rw [← he, (MullerSkeinSanity.isEdgeClass_disc_iff v k x').1 hx',
    (MullerSkeinSanity.isEdgeClass_disc_iff v k x).1 hx]

/-- **The chords `0` and `1` of the disc do not commute** in the skein algebra over the Laurent
polynomials at `q = v ^ 2`: with the coefficients in `(ℤ/3)[i]`, where `q = -1`, the pairing
functional tells the two stacks apart. -/
theorem mk_arc_one_mul_mk_arc_zero_ne (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1) :
    mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (v ^ 2)
        (arcTangleOpens 1) *
      mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (v ^ 2)
        (arcTangleOpens 0) ≠
    mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (v ^ 2)
        (arcTangleOpens 0) *
      mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (v ^ 2)
        (arcTangleOpens 1) := by
  intro h
  let f : ℤ[T;T⁻¹] →+* QuadraticAlgebra (ZMod 3) (-1) 0 :=
    LaurentPolynomial.eval₂ (Int.castRingHom _) QuantumBraceletSanity.gaussUnit
  have hf : f (v : ℤ[T;T⁻¹]) =
      (QuantumBraceletSanity.gaussUnit : QuadraticAlgebra (ZMod 3) (-1) 0) := by
    rw [hv]
    simp [f, LaurentPolynomial.eval₂_T]
  have h' := congrArg (baseChange (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) f
    (map_val_sq f hf)) h
  rw [baseChange_mul, baseChange_mul, baseChange_mk, baseChange_mk] at h'
  have hisl : ∀ y ∈ ((opens : Set (ClosedBall 2))ᶜ),
      connectedComponentIn ((opens : Set (ClosedBall 2))ᶜ) y = {y} := by
    rw [compl_opens]
    intro y hy
    refine Set.Subset.antisymm (fun z hz => ?_) ?_
    · exact (eq_of_connectedComponentIn_marks_eq hy (connectedComponentIn_subset _ _ hz)
        (connectedComponentIn_eq hz)).symm
    · exact Set.singleton_subset_iff.2 (mem_connectedComponentIn hy)
  have hrev := isTangleParam_reverse (isTangleParam_arc 1)
  have hmem : ∀ k, arc k 0 ∈ ((opens : Set (ClosedBall 2))ᶜ) ∧
      arc k 1 ∈ ((opens : Set (ClosedBall 2))ᶜ) := fun k => by
    rw [compl_opens]
    exact ⟨mem_marks_of_val_eq_vert k (arc_zero_val k),
      mem_marks_of_val_eq_vert (k + 1) (arc_one_val k)⟩
  have hne : ∀ {a b : Fin 3}, a ≠ b → vert a ≠ vert b := by
    intro a b hab e
    have e0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) e
    have e1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) e
    fin_cases a <;> fin_cases b <;> first
      | exact absurd rfl hab | (norm_num [vert] at e0; done) | (norm_num [vert] at e1)
  have hval : ∀ {x y : ClosedBall 2} {a b : Fin 3}, x.val = vert a → y.val = vert b → a ≠ b →
      x ≠ y := fun hx hy hab e => hne hab (hx ▸ hy ▸ congrArg ClosedBall.val e)
  have h01 : arc 0 1 = arc 1 0 := ClosedBall.ext ((arc_one_val 0).trans (arc_zero_val 1).symm)
  refine mk_stack_ne_mk_stack_swap (ClosedBall.orientation 2)
    (A := arcTangleOpens 0) (B := arcTangle hrev () ())
    (x₁ := arc 0 0) (x₂ := arc 1 1) (x₃ := arc 0 1)
    (isTangleParam_arc 0) rfl hrev rfl rfl rfl ?_ ?_
    (hisl _ (hmem 0).1) (hisl _ (hmem 1).2) (hisl _ (hmem 0).2)
    (hval (arc_zero_val 0) (arc_one_val 1) (by decide))
    (hval (arc_zero_val 0) (arc_one_val 0) (by decide))
    (hval (arc_one_val 1) (arc_one_val 0) (by decide))
    (q := QuantumBraceletSanity.gaussUnit ^ 2) (by decide) (by decide) ?_
  · simp [verticalBand]
  · simp [verticalBand, h01]
  · rw [← mk_mul_mk, ← mk_mul_mk, arcTangle_reverse (isTangleParam_arc 1) () ()]
    exact h'.symm

/-- **Something that fails on the disc, with no hypothesis at all**: in no skew field is the
product `x₀ * x₁` of the images of the classes of the boundary arcs `0` and `1` a quantum
bracelet of the localized skein algebra.  The bar map fixes every bracelet and sends the product
to `x₁ * x₀ = v ^ 2 • (x₀ * x₁)`, another element. -/
theorem not_isLocalizedBracelet_disc_mul :
    ¬ IsLocalizedBracelet (ClosedBall.orientation 2) v triangulation φ L
      (φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (v ^ 2)
          (arcTangleOpens 0)) *
        φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (v ^ 2)
          (arcTangleOpens 1))) := by
  intro h
  obtain ⟨β, hβ⟩ := exists_isBarMap h.1 h.2.1.2.1
  have hb := bar_eq_of_isLocalizedBracelet hβ h fun k _ _ hx => bar_apply_disc_arc h.1 hβ k hx
  rw [hβ.2.2.1, bar_apply_disc_arc h.1 hβ 1 (MullerSkeinSanity.isEdgeClass_arc v 1),
    bar_apply_disc_arc h.1 hβ 0 (MullerSkeinSanity.isEdgeClass_arc v 0), ← map_mul, ← map_mul]
    at hb
  exact mk_arc_one_mul_mk_arc_zero_ne h.1 (h.2.1.2.1.injective hb)

/-- The disc has its examples in every skew field of fractions of its skein algebra: the
localized skein algebra exists inside it, the class of the boundary arc `0` and its inverse are
quantum bracelets of it, so is `v • (x₀ * x₁)`, and `x₀ * x₁` is none. -/
theorem exists_isLocalizedBracelet_disc (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (hφ : IsSkewFieldOfFractions φ.toRingHom) :
    ∃ L : Subalgebra ℤ[T;T⁻¹] K,
      IsLocalizedAlgebra (ClosedBall.orientation 2) v triangulation φ L ∧
      (∀ n : ℤ, IsLocalizedBracelet (ClosedBall.orientation 2) v triangulation φ L
        (φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (v ^ 2)
          (arcTangleOpens 0)) ^ n)) ∧
      IsLocalizedBracelet (ClosedBall.orientation 2) v triangulation φ L
        ((v : ℤ[T;T⁻¹]) •
          (φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (v ^ 2)
            (arcTangleOpens 0)) *
          φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (v ^ 2)
            (arcTangleOpens 1)))) ∧
      ¬ IsLocalizedBracelet (ClosedBall.orientation 2) v triangulation φ L
        (φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (v ^ 2)
            (arcTangleOpens 0)) *
          φ (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (v ^ 2)
            (arcTangleOpens 1))) := by
  refine ⟨_, (MullerClusterSanity.isLocalizedAlgebra_disc_iff_range v φ _).2 ⟨hφ, rfl⟩,
    fun n => ?_, ?_, not_isLocalizedBracelet_disc_mul⟩
  · exact isLocalizedBracelet_disc_zpow hv
      ((MullerClusterSanity.isLocalizedAlgebra_disc_iff_range v φ _).2 ⟨hφ, rfl⟩) 0 n
  · exact isLocalizedBracelet_disc_smul_mul hv
      ((MullerClusterSanity.isLocalizedAlgebra_disc_iff_range v φ _).2 ⟨hφ, rfl⟩)

/-- **The disc has quantum bracelets as soon as its skein algebra has a skew field of
fractions**, which is the first clause of Muller's Theorem 9.8
(`Skein.MullerSkein.clusterAlgebra_eq_localizedAlgebra_eq_upperClusterAlgebra`), proved in the
library: in such a field there is a localized skein algebra in which the class of the boundary
arc `0` and its inverse, and `v • (x₀ * x₁)`, are quantum bracelets and `x₀ * x₁` is none. -/
theorem exists_isLocalizedBracelet_disc_of_exists_isSkewFieldOfFractions
    (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (h : ∃ (K' : Type) (_ : DivisionRing K') (_ : Algebra ℤ[T;T⁻¹] K')
      (φ' : MullerSkein (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (v ^ 2)
        →ₐ[ℤ[T;T⁻¹]] K'), IsSkewFieldOfFractions φ'.toRingHom) :
    ∃ (K' : Type) (_ : DivisionRing K') (_ : Algebra ℤ[T;T⁻¹] K')
      (φ' : MullerSkein (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (v ^ 2)
        →ₐ[ℤ[T;T⁻¹]] K') (L' : Subalgebra ℤ[T;T⁻¹] K') (x₀ x₁ : K'),
      x₀ = φ' (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (v ^ 2)
            (arcTangleOpens 0)) ∧
        x₁ = φ' (mk (ClosedBall.orientation 2) ((opens : Set (ClosedBall 2))ᶜ) ℤ[T;T⁻¹] (v ^ 2)
            (arcTangleOpens 1)) ∧
        (∀ n : ℤ, IsLocalizedBracelet (ClosedBall.orientation 2) v triangulation φ' L' (x₀ ^ n)) ∧
        IsLocalizedBracelet (ClosedBall.orientation 2) v triangulation φ' L'
          ((v : ℤ[T;T⁻¹]) • (x₀ * x₁)) ∧
        ¬ IsLocalizedBracelet (ClosedBall.orientation 2) v triangulation φ' L' (x₀ * x₁) := by
  obtain ⟨K', hK, hA, φ', hφ'⟩ := h
  obtain ⟨L', -, hn, hy, hz⟩ := exists_isLocalizedBracelet_disc (φ := φ') hv hφ'
  exact ⟨K', hK, hA, φ', L', _, _, rfl, rfl, hn, hy, hz⟩

end Disc

/-! ### Things that fail -/

omit [Fintype F] [Fintype E] [DecidableEq E] in
/-- An element outside the localized skein algebra is not a quantum bracelet of it. -/
theorem not_isLocalizedBracelet_of_notMem (hy : y ∉ L) : ¬ IsLocalizedBracelet o v Δ φ L y :=
  fun h => hy (mem_of_isLocalizedBracelet h)

omit [Fintype F] [Fintype E] [DecidableEq E] in
/-- Quantum bracelets are taken over the Laurent polynomials with `v` the variable `T`: for
another unit, such as `T⁻¹` or `-T`, nothing is a quantum bracelet. -/
theorem not_isLocalizedBracelet_of_ne (hv : (v : ℤ[T;T⁻¹]) ≠ LaurentPolynomial.T 1) :
    ¬ IsLocalizedBracelet o v Δ φ L y :=
  fun h => hv h.1

end Skein.LocalizedBraceletSanity
