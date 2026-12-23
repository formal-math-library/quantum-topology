/-
Properties and values of the twisted Alexander polynomials of groups.
-/
import Canon.Lemmas.TwistedAlexander.Group
import Canon.Algebra.LaurentBreadth.Sanity
import Canon.TwistedAlexander.Divisibility.Sanity
import Canon.Lemmas.Alexander.Homology
import Canon.Lemmas.Alexander.TorusBundle
import Canon.Lemmas.GroupHomology.LowDegree
import Canon.Lemmas.GroupHomology.OneRelator
import Canon.Lemmas.LaurentPolynomial.OrderCharpoly
import Canon.Lemmas.TwistedAlexander.Laurent
import Canon.Lemmas.TwistedAlexander.Regular
import Canon.Lemmas.RingTheory.ModuleOrderEndomorphism
import Canon.Lemmas.RingTheory.ModuleOrderTransport
import Canon.Lemmas.RingTheory.ModuleOrderLaurent
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Canon.Lemmas.GroupHomology.InfiniteCyclic
import Canon.Lemmas.TwistedAlexander.Rational
import Canon.Lemmas.TwistedAlexander.RankOne
import Canon.Lemmas.TwistedAlexander.Coset
import Canon.Lemmas.TwistedAlexander.Shapiro
import Canon.Lemmas.Alexander.CyclicCover
import Canon.Lemmas.TwistedAlexander.Torus
import Canon.Lemmas.TwistedAlexander.DirectSum
import Mathlib.GroupTheory.Perm.Sign

/-!
# Twisted Alexander polynomials of groups: properties and values

The statements of this file are about the homology of a group `π` with coefficients in
`V[t^{±1}]` (`TwistedAlexanderB.groupModule`) and its orders
(`TwistedAlexanderB.IsGroupPolynomial`), the twisted Alexander polynomials of the group `π`.
The tests of `Canon.TwistedAlexander.Basic.Sanity` carry them to the spaces whose twisted
homology is that of their fundamental group.

Throughout, `α : π → G` is a homomorphism of groups; it enters through the regular
representation of `G` on `R[G]` composed with `α`.

* The action of `π` on `V[t^{±1}]` is given on pure tensors by the stated formula; for the
  regular representation composed with `α` the twisted Alexander polynomials are the orders of
  the homology of `π` with coefficients in the free `R[t^{±1}]`-module with basis `G`, on which
  `g` sends the basis vector `h` to `t^{φ(g)}` times the basis vector `α(g) h`, and for the
  trivial representation they are the orders of the homology with coefficients in `R[t^{±1}]`,
  on which `g` acts as multiplication by `t^{φ(g)}`.
* Over a domain the twisted Alexander polynomials of `(π, φ, ρ)` in a given degree are the unit
  multiples of any one of them, and they depend only on the isomorphism class of `(π, φ, ρ)`.
  When the twisted Alexander module has no finite presentation, the only one is zero. When it
  has a presentation matrix, they are the greatest common divisors of the maximal minors of that
  matrix, which is the definition in the form of the source; over a unique factorisation domain
  they exist.
* Twisted Alexander polynomials over `ℤ` exist for every `(π, φ, ρ)` in every degree and are
  unique up to factors `± t^k`; so their breadth and their being monic are well defined. They
  are non-zero only if the twisted Alexander module is a torsion module.
* The degree is the rank: a non-zero twisted Alexander polynomial over `ℤ` has breadth the rank
  of the twisted Alexander module as an abelian group, which is then finite; for a finitely
  presented module it is non-zero exactly when this rank is finite. For the trefoil group the
  rank is `2`, for the Baumslag–Solitar group below it is `1`.
* Rational coefficients: for a representation on a rational vector space that is the
  rationalisation of an integral one, such as `ℚ[X]` for `ℤ[X]` with `X` a `π`-set, the image of
  a non-zero twisted Alexander polynomial is a twisted Alexander polynomial over `ℚ`, the
  integral module is a torsion module if and only if the rational one is, and the breadth is the
  dimension of the rational module over `ℚ`; for the trefoil group this dimension is `2`.
* For a surjective `α` the twisted Alexander polynomial of degree zero is `t^d - 1`, where `d`
  is the divisibility of the restriction of `φ` to the kernel of `α`; for the trivial
  representation it is `t^d - 1` with `d` the divisibility of `φ`.
* For a normal subgroup `K` of `π`, the representation on the cosets `R[π/K]` has the twisted
  Alexander polynomials of the projection `π → π/K`.
* For an infinite cyclic group `π` (the group of a solid torus, or of the unknot) and a
  non-trivial `φ`, the twisted Alexander polynomials of degree one are the units, for every `α`,
  over the integers and over every finite field `𝔽_p`.
* For `ℤ²` (the group of a thickened torus) with `φ(a, b) = a` and the trivial representation,
  they are the unit multiples of `t - 1`, over the integers and over `𝔽_p`.
* For `ℤ²` with `φ(a, b) = a` and `α(a, b) = a mod n` they are the unit multiples of
  `t ^ n - 1`.
* For the trefoil group `⟨a, b | a b a = b a b⟩` with `φ(a) = φ(b) = 1` and the trivial
  representation, they are the unit multiples of `t² - t + 1`, a monic polynomial of breadth `2`;
  over `𝔽_p` the polynomial `t² - t + 1` is one as well.
* For the trefoil group with the same `φ` and `α` onto the group with two elements, they are the
  unit multiples of `t⁴ + t² + 1`, a monic polynomial of breadth `4 = 2 (2 · 1 - 1) + 2`, where
  the last `2` is the divisibility of `φ` on the kernel of `α`.
* For the group `⟨a, b | w a = b w⟩`, `w = a b a⁻¹ b⁻¹ a b`, of the knot `5_2`, which is not
  fibred, with `φ(a) = φ(b) = 1` and the trivial representation, they are the unit multiples of
  `2 t² - 3 t + 2`: none of them is monic.
* For the Baumslag–Solitar group `⟨a, s | s a s⁻¹ = a²⟩` with `φ(a) = 0`, `φ(s) = 1` and the
  trivial representation, they are the unit multiples of `2 t - 1`, and `t - 2` is not one of
  them: the direction of the variable `t` is fixed.
* For a surjective `φ` and the trivial representation, the twisted Alexander module of degree
  one is the abelianised kernel of `φ`, and the twisted Alexander polynomials are the Alexander
  polynomials of `(π, φ)`, with the convention `t ↦ t⁻¹` made explicit; so
  `Alexander.IsAlexanderPolynomial` of a space is the untwisted case for its fundamental group.
* For the torus bundle over the circle with monodromy `!![0, -1; 1, 1]`, a closed fibred
  3-manifold, they are the unit multiples of `t² - t + 1`.
* In degree zero, a representation of the infinite cyclic group on `R` in which the generator
  acts as multiplication by `a`, with `φ` the identity, has the twisted Alexander polynomial
  `a t - 1`: `t + 1` for the sign representation over `ℤ`, and `2 t - 1`, not `t - 2`, over the
  field with five elements.
* For the infinite cyclic group the twisted Alexander polynomials of degree at least two are the
  units, for every representation over every commutative ring; for the trivial group they are
  the units in every positive degree.
* For `ℤ³`, the group of the 3-torus, a closed aspherical 3-manifold, with `φ(a, b, c) = d a`,
  `d ≠ 0`, and the trivial representation over a domain, the twisted Alexander polynomials of
  degree two are the unit multiples of `t^d - 1`, which is not a unit, and those of degree at
  least three are the units. With `α(a, b, c) = a mod n` in place of the trivial representation,
  `t^{n d} - 1` is one of degree two, and those of degree at least three are again the units.
* For a subgroup `π̃` of `π`, normal or not, the twisted Alexander polynomial of degree zero for
  `R[π/π̃]` is `t^d - 1`, where `d` is the divisibility of the restriction of `φ` to `π̃`. For
  the trefoil group and the subgroup of index three of the elements whose permutation of three
  points fixes one of them, it is `t - 1`, while the regular representation of the permutations
  of three points gives `t² - 1`.
* The covering formula: for a subgroup `π̃` of `π` the twisted Alexander polynomials for
  `R[π/π̃]` are, in every degree, the untwisted ones of `π̃` with the restriction of `φ`. So
  for a surjective `α : π → G` the twisted Alexander polynomials for `R[G]` are the untwisted
  ones of the kernel of `α`.
* Direct sums: over a unique factorisation domain the product of twisted Alexander polynomials
  of two representations is a twisted Alexander polynomial of their direct sum. If `α` has its
  image in a subgroup `H` of `G` of finite index `k`, the `k`-th power of a twisted Alexander
  polynomial for `R[H]` is one for `R[G]`; for the trivial homomorphism to a group with `n`
  elements it is the `n`-th power of an untwisted one. For the trefoil group and the trivial
  homomorphism to the group with two elements the twisted Alexander polynomial of degree one is
  `(t² - t + 1)²`, of breadth `4`, while the degree formula for fibred classes and surjective
  homomorphisms would give `3`.
* On a space: for a covering map `q : Y → X` and a homomorphism `α` of the fundamental group of
  `X` onto a group `G` whose kernel is the image of the fundamental group of `Y`, the twisted
  Alexander polynomials of the fundamental group of `X` for `R[G]` are the untwisted ones of the
  fundamental group of `Y` with the class pulled back; and for a covering `p : E → X` that is the
  quotient by an action of the integers on a path connected space `E`, the twisted Alexander
  module of degree one of the fundamental group of `X`, for the trivial representation, is the
  first singular homology of `E`, on which `t` acts through the covering transformations.
-/

namespace TwistedAlexanderB

open scoped LaurentPolynomial TensorProduct

open LaurentPolynomial

variable {π G : Type} [Group π] [Group G] (φ : π →* Multiplicative ℤ) (α : π →* G)

section General

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] (ρ : Representation R π V)

/-- **The definition in the form of the source.**  If the twisted Alexander module of degree `i`
has a presentation `R[t^{±1}]^r → R[t^{±1}]^s → H_i → 0`, then the `i`-th twisted Alexander
polynomials of `(π, φ, ρ)` are the greatest common divisors of the `s × s` minors of the matrix
`S`, whichever presentation is taken. -/
theorem isGroupPolynomial_iff_of_isPresentationMatrix (i : ℕ) {s r : ℕ}
    (S : Matrix (Fin s) (Fin r) R[T;T⁻¹])
    (hS : Module.IsPresentationMatrix R[T;T⁻¹] (TwistedAlexanderB.groupModule φ ρ i) S)
    (Δ : R[T;T⁻¹]) :
    TwistedAlexanderB.IsGroupPolynomial φ ρ i Δ ↔ (∀ c : Fin s ↪ Fin r, Δ ∣ (S.submatrix id c).det) ∧
      ∀ e : R[T;T⁻¹], (∀ c : Fin s ↪ Fin r, e ∣ (S.submatrix id c).det) → e ∣ Δ :=
  Module.isOrder_iff_of_isPresentationMatrix S hS Δ

/-- **Existence in the setting of the source.**  Over a unique factorisation domain `R`, such as
the integers or a field, every `(π, φ, ρ)` has a twisted Alexander polynomial in every degree:
the ring `R[t^{±1}]` is again a unique factorisation domain, so greatest common divisors exist
in it. -/
theorem exists_isGroupPolynomial_of_uniqueFactorizationMonoid [IsDomain R]
    [UniqueFactorizationMonoid R] (i : ℕ) :
    ∃ Δ : R[T;T⁻¹], TwistedAlexanderB.IsGroupPolynomial φ ρ i Δ := by
  have := LaurentPolynomial.uniqueFactorizationMonoid R
  exact Module.exists_isOrder

/-- Outside the setting of the source: when the twisted Alexander module has no finite
presentation, zero is its only twisted Alexander polynomial. -/
theorem isGroupPolynomial_iff_eq_zero_of_not_finitePresentation (i : ℕ)
    (h : ¬ Module.FinitePresentation R[T;T⁻¹] (TwistedAlexanderB.groupModule φ ρ i)) (Δ : R[T;T⁻¹]) :
    TwistedAlexanderB.IsGroupPolynomial φ ρ i Δ ↔ Δ = 0 := by
  have h0 : Module.IsOrderB R[T;T⁻¹] (TwistedAlexanderB.groupModule φ ρ i) 0 :=
    Module.isOrder_zero_of_not_finitePresentation h
  exact ⟨fun hΔ => zero_dvd_iff.mp (hΔ.2 0 h0.1), fun hΔ => hΔ ▸ h0⟩

/-- Over a domain `R`, two `i`-th twisted Alexander polynomials of `(π, φ, ρ)` differ by a unit
of `R[t^{±1}]`. -/
theorem associated_of_isGroupPolynomial [IsDomain R] (i : ℕ) {Δ Δ' : R[T;T⁻¹]}
    (h : TwistedAlexanderB.IsGroupPolynomial φ ρ i Δ) (h' : TwistedAlexanderB.IsGroupPolynomial φ ρ i Δ') :
    Associated Δ Δ' :=
  Module.IsOrderB.associated h h'

/-- A unit multiple of a twisted Alexander polynomial is a twisted Alexander polynomial. -/
theorem isGroupPolynomial_of_associated (i : ℕ) {Δ Δ' : R[T;T⁻¹]}
    (hΔ : Associated Δ Δ') (h : TwistedAlexanderB.IsGroupPolynomial φ ρ i Δ) :
    TwistedAlexanderB.IsGroupPolynomial φ ρ i Δ' :=
  Module.IsOrderB.of_associated h hΔ

/-- Over a domain `R`, the `i`-th twisted Alexander polynomials of `(π, φ, ρ)` are the unit
multiples of any one of them. -/
theorem isGroupPolynomial_iff_associated [IsDomain R] (i : ℕ) {Δ₀ : R[T;T⁻¹]}
    (h₀ : TwistedAlexanderB.IsGroupPolynomial φ ρ i Δ₀) (Δ : R[T;T⁻¹]) :
    TwistedAlexanderB.IsGroupPolynomial φ ρ i Δ ↔ Associated Δ Δ₀ :=
  ⟨fun h => associated_of_isGroupPolynomial φ ρ i h h₀,
    fun h => isGroupPolynomial_of_associated φ ρ i h.symm h₀⟩

/-- Over a domain `R`, a twisted Alexander polynomial is well defined up to a factor `r t^k` with
`r` a unit of `R`: the `i`-th twisted Alexander polynomials of `(π, φ, ρ)` are the multiples of
any one of them by such factors. -/
theorem isGroupPolynomial_iff_exists_C_mul_T_mul [IsDomain R] (i : ℕ)
    {Δ₀ : R[T;T⁻¹]} (h₀ : TwistedAlexanderB.IsGroupPolynomial φ ρ i Δ₀) (Δ : R[T;T⁻¹]) :
    TwistedAlexanderB.IsGroupPolynomial φ ρ i Δ ↔
      ∃ (k : ℤ) (r : R), IsUnit r ∧ Δ = C r * T k * Δ₀ := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := associated_of_isGroupPolynomial φ ρ i h₀ h
    obtain ⟨k, r, hr, hkr⟩ := LaurentPolynomial.isUnit_iff_exists_C_mul_T.mp u.isUnit
    exact ⟨k, r, hr, by rw [← hu, hkr, mul_comm]⟩
  · rintro ⟨k, r, hr, rfl⟩
    exact Module.IsOrderB.unit_mul h₀ ((hr.map C).mul (isUnit_T k))

/-- **Invariance.**  The twisted Alexander polynomials depend only on the isomorphism class of
`(π, φ, ρ)`: if `e : π ≃ π'` is an isomorphism of groups and `f : V ≃ V'` a linear isomorphism
with `f (ρ(g) v) = ρ'(e(g)) f(v)`, then `(π, φ' ∘ e, ρ)` and `(π', φ', ρ')` have the same twisted
Alexander polynomials in every degree. In particular conjugate representations have the same
twisted Alexander polynomials. -/
theorem isGroupPolynomial_congr {π' V' : Type} [Group π'] [AddCommGroup V']
    [Module R V'] (e : π ≃* π') (f : V ≃ₗ[R] V') (φ' : π' →* Multiplicative ℤ)
    (ρ' : Representation R π' V') (hf : ∀ (g : π) (v : V), f (ρ g v) = ρ' (e g) (f v)) (i : ℕ)
    (Δ : R[T;T⁻¹]) :
    TwistedAlexanderB.IsGroupPolynomial (φ'.comp e.toMonoidHom) ρ i Δ ↔
      TwistedAlexanderB.IsGroupPolynomial φ' ρ' i Δ := by
  have e2 : groupHomology (Rep.of (coefficientRep (φ'.comp e.toMonoidHom) ρ)) i
      ≃ₗ[R[T;T⁻¹]] groupHomology (Rep.of (coefficientRep φ' ρ')) i :=
    (groupHomology.mapIso (A := Rep.of (coefficientRep (φ'.comp e.toMonoidHom) ρ))
      (B := Rep.of (coefficientRep φ' ρ')) e
      (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R[T;T⁻¹] R[T;T⁻¹]) f)
      (fun g => by
        refine LinearMap.ext fun x => ?_
        induction x using TensorProduct.induction_on with
        | zero => rw [map_zero, map_zero]
        | add a b ha hb => rw [map_add, map_add, ha, hb]
        | tmul p v =>
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
          change TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R[T;T⁻¹] R[T;T⁻¹]) f
              (coefficientRep (φ'.comp e.toMonoidHom) ρ g (p ⊗ₜ[R] v))
            = coefficientRep φ' ρ' (e g) (TensorProduct.AlgebraTensorModule.congr
              (LinearEquiv.refl R[T;T⁻¹] R[T;T⁻¹]) f (p ⊗ₜ[R] v))
          rw [coefficientRep_apply_tmul, TensorProduct.AlgebraTensorModule.congr_tmul,
            TensorProduct.AlgebraTensorModule.congr_tmul, coefficientRep_apply_tmul, hf]
          rfl) i).toLinearEquiv
  exact ⟨fun h => Module.IsOrderB.map_linearEquiv e2 h,
    fun h => Module.IsOrderB.map_linearEquiv e2.symm h⟩

end General

/-- For the trivial representation on `R`, every `g` acts on `R[t^{±1}] ⊗_R R` as multiplication
by `t^{φ(g)}`. -/
theorem coefficientRep_trivial_apply {R : Type} [CommRing R] (g : π) (x : R[T;T⁻¹] ⊗[R] R) :
    coefficientRep φ (Representation.trivial R π R) g x = (T (φ g).toAdd : R[T;T⁻¹]) • x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, smul_zero]
  | add a b ha hb => rw [map_add, ha, hb, smul_add]
  | tmul p r =>
    rw [coefficientRep_apply_tmul, Representation.trivial_apply, TensorProduct.smul_tmul', smul_eq_mul]

/-- **The case of a homomorphism to a group.**  For `α : π → G` and a commutative ring `R`, the
twisted Alexander polynomials of the regular representation of `G` on `R[G]` composed with `α`
are the orders of the homology of `π` with coefficients in the free `R[t^{±1}]`-module with basis
`G`, on which `g` sends the basis vector `h` with coefficient `p` to the basis vector `α(g) h`
with coefficient `t^{φ(g)} p`. -/
theorem isGroupPolynomial_leftRegular_iff {R : Type} [CommRing R]
    (σ : Representation R[T;T⁻¹] π (G →₀ R[T;T⁻¹]))
    (hσ : ∀ (g : π) (h : G) (p : R[T;T⁻¹]), σ g (Finsupp.single h p) =
      Finsupp.single (α g * h) (T (φ g).toAdd * p)) (i : ℕ) (Δ : R[T;T⁻¹]) :
    TwistedAlexanderB.IsGroupPolynomial φ ((Representation.leftRegular R G).comp α) i Δ ↔
      Module.IsOrderB R[T;T⁻¹] (groupHomology (Rep.of σ) i) Δ := by
  have hσ' : σ = regularRep R φ α := by
    refine MonoidHom.ext fun g => ?_
    refine Finsupp.lhom_ext' fun h => LinearMap.ext_ring ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, hσ, regularRep_single]
  subst hσ'
  have e := homologyEquivRegular φ α (coefficientRep φ ((Representation.leftRegular R G).comp α))
    (fun g p v => coefficientRep_apply_tmul φ _ g p v) i
  exact ⟨fun h => Module.IsOrderB.map_linearEquiv e h,
    fun h => Module.IsOrderB.map_linearEquiv e.symm h⟩

/-- **The untwisted case.**  For a commutative ring `R`, the twisted Alexander polynomials of the
trivial representation on `R` are the orders of the homology of `π` with coefficients in any free
`R[t^{±1}]`-module of rank one on which every `g` acts as multiplication by `t^{φ(g)}`. -/
theorem isGroupPolynomial_trivial_iff {R : Type} [CommRing R] (A : Rep R[T;T⁻¹] π)
    (hA : ∀ (g : π) (a : A), A.ρ g a = (T (φ g).toAdd : R[T;T⁻¹]) • a)
    (e : A ≃ₗ[R[T;T⁻¹]] R[T;T⁻¹]) (i : ℕ) (Δ : R[T;T⁻¹]) :
    TwistedAlexanderB.IsGroupPolynomial φ (Representation.trivial R π R) i Δ ↔
      Module.IsOrderB R[T;T⁻¹] (groupHomology A i) Δ := by
  have e2 : groupHomology (Rep.of (coefficientRep φ (Representation.trivial R π R))) i
      ≃ₗ[R[T;T⁻¹]] groupHomology A i :=
    (groupHomology.mapIso (A := Rep.of (coefficientRep φ (Representation.trivial R π R)))
      (B := A) (MulEquiv.refl π)
      ((TensorProduct.AlgebraTensorModule.rid R R[T;T⁻¹] R[T;T⁻¹]).trans e.symm)
      (fun g => by
        refine LinearMap.ext fun x => ?_
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, MulEquiv.refl_apply]
        change _ = A.ρ g _
        rw [hA]
        change ((TensorProduct.AlgebraTensorModule.rid R R[T;T⁻¹] R[T;T⁻¹]).trans e.symm)
          (coefficientRep φ (Representation.trivial R π R) g x) = _
        rw [coefficientRep_trivial_apply, map_smul]) i).toLinearEquiv
  exact ⟨fun h => Module.IsOrderB.map_linearEquiv e2 h,
    fun h => Module.IsOrderB.map_linearEquiv e2.symm h⟩

section Order

variable {V : Type} [AddCommGroup V] [Module ℤ V] (ρ : Representation ℤ π V) (i : ℕ)

/-- Every `(π, φ, ρ)` has a twisted Alexander polynomial: greatest common divisors exist in
`ℤ[t^{±1}]`. -/
theorem exists_isGroupPolynomial :
    ∃ Δ : ℤ[T;T⁻¹], TwistedAlexanderB.IsGroupPolynomial φ ρ i Δ :=
  Module.exists_isOrder_laurent_int _

/-- The degree of the twisted Alexander polynomial is well defined: all twisted Alexander
polynomials of `(π, φ, ρ)` have the same breadth. -/
theorem breadth_eq_of_isGroupPolynomial {Δ Δ' : ℤ[T;T⁻¹]}
    (h : TwistedAlexanderB.IsGroupPolynomial φ ρ i Δ) (h' : TwistedAlexanderB.IsGroupPolynomial φ ρ i Δ') :
    Δ.breadth = Δ'.breadth :=
  LaurentPolynomial.breadth_eq_of_associated
    (associated_of_isGroupPolynomial φ ρ i h h')

/-- Being monic is well defined: if one twisted Alexander polynomial of `(π, φ, ρ)` is monic,
then all are. -/
theorem isMonic_iff_of_isGroupPolynomial {Δ Δ' : ℤ[T;T⁻¹]}
    (h : TwistedAlexanderB.IsGroupPolynomial φ ρ i Δ) (h' : TwistedAlexanderB.IsGroupPolynomial φ ρ i Δ') :
    Δ.IsMonic ↔ Δ'.IsMonic :=
  LaurentPolynomial.isMonic_iff_of_associated
    (associated_of_isGroupPolynomial φ ρ i h h')

/-- If a twisted Alexander polynomial is non-zero, then the twisted Alexander module is a
torsion module over `ℤ[t^{±1}]`. -/
theorem isTorsion_module_of_isGroupPolynomial {Δ : ℤ[T;T⁻¹]}
    (h : TwistedAlexanderB.IsGroupPolynomial φ ρ i Δ) (h0 : Δ ≠ 0) :
    Module.IsTorsion ℤ[T;T⁻¹] (TwistedAlexanderB.groupModule φ ρ i) := by
  by_cases hfp : Module.FinitePresentation ℤ[T;T⁻¹] (TwistedAlexanderB.groupModule φ ρ i)
  · exact (Module.IsOrderB.ne_zero_iff_isTorsion_of_finitePresentation h).mp h0
  · have h2 := associated_of_isGroupPolynomial φ ρ i h
      (Module.isOrder_zero_of_not_finitePresentation hfp)
    exact absurd (associated_zero_iff_eq_zero Δ |>.mp h2) h0

/-- For a finitely presented twisted Alexander module (as for the group of a compact manifold
and a finite group `G`), the twisted Alexander polynomial is non-zero exactly when the module is
a torsion module over `ℤ[t^{±1}]`. -/
theorem isGroupPolynomial_ne_zero_iff_isTorsion
    [Module.FinitePresentation ℤ[T;T⁻¹] (TwistedAlexanderB.groupModule φ ρ i)] {Δ : ℤ[T;T⁻¹]}
    (h : TwistedAlexanderB.IsGroupPolynomial φ ρ i Δ) :
    Δ ≠ 0 ↔ Module.IsTorsion ℤ[T;T⁻¹] (TwistedAlexanderB.groupModule φ ρ i) :=
  Module.IsOrderB.ne_zero_iff_isTorsion_of_finitePresentation h

/-- **The degree is the rank** (Friedl–Vidussi, Lemma 2.9).  If a twisted Alexander polynomial
`Δ` of `(π, φ, ρ)` is non-zero, then the twisted Alexander module has finite rank as an abelian
group, and this rank is the degree of `Δ`, that is, its breadth. -/
theorem breadth_eq_finrank_module_of_isGroupPolynomial {Δ : ℤ[T;T⁻¹]}
    (h : TwistedAlexanderB.IsGroupPolynomial φ ρ i Δ) (h0 : Δ ≠ 0) :
    Module.rank ℤ (TwistedAlexanderB.groupModule φ ρ i) < Cardinal.aleph0 ∧
      Δ.breadth = (Module.finrank ℤ (TwistedAlexanderB.groupModule φ ρ i) : ℕ) := by
  obtain ⟨hrank, p, hp0, hdeg, hassoc⟩ :=
    LaurentPolynomial.rank_lt_aleph0_and_exists_associated_toLaurent h h0
  refine ⟨hrank, ?_⟩
  rw [← LaurentPolynomial.breadth_mapRingHom_of_injective (Int.castRingHom ℚ) Int.cast_injective
    Δ, LaurentPolynomial.breadth_eq_of_associated hassoc,
    LaurentPolynomial.breadth_toLaurent_of_coeff_zero_ne_zero hp0, hdeg]

/-- For a finitely presented twisted Alexander module (as for the group of a compact manifold
and a finite group `G`), the twisted Alexander polynomial is non-zero exactly when the module has
finite rank as an abelian group (Friedl–Vidussi, Lemma 2.9). -/
theorem isGroupPolynomial_ne_zero_iff_rank_lt_aleph0
    [Module.FinitePresentation ℤ[T;T⁻¹] (TwistedAlexanderB.groupModule φ ρ i)] {Δ : ℤ[T;T⁻¹]}
    (h : TwistedAlexanderB.IsGroupPolynomial φ ρ i Δ) :
    Δ ≠ 0 ↔ Module.rank ℤ (TwistedAlexanderB.groupModule φ ρ i) < Cardinal.aleph0 := by
  refine ⟨fun h0 => (breadth_eq_finrank_module_of_isGroupPolynomial φ ρ i h h0).1,
    fun hr => ?_⟩
  rw [isGroupPolynomial_ne_zero_iff_isTorsion φ ρ i h]
  by_contra hnt
  exact absurd (LaurentPolynomial.aleph0_le_rank_of_not_isTorsion hnt) (not_le.mpr hr)

end Order

section Rational

variable {V V' : Type} [AddCommGroup V] [Module ℤ V] [AddCommGroup V'] [Module ℚ V']
  (ρ : Representation ℤ π V) (ρ' : Representation ℚ π V') (f : V →+ V') (i : ℕ)

/-- **Rational coefficients** (Friedl–Vidussi, Lemma 2.9).  Let `ρ'` be a representation of `π`
on a rational vector space `V'` that is the rationalisation of `(V, ρ)`: an additive map
`f : V → V'` commutes with the actions, every element of `V'` is a rational multiple of a value
of `f`, and the kernel of `f` is torsion.  Then the image in `ℚ[t^{±1}]` of a non-zero twisted
Alexander polynomial of `(π, φ, ρ)` is a twisted Alexander polynomial of `(π, φ, ρ')`. -/
theorem isGroupPolynomial_mapRingHom_intCast
    (hf : ∀ (g : π) (v : V), f (ρ g v) = ρ' g (f v))
    (hs : ∀ b : V', ∃ n : ℤ, n ≠ 0 ∧ ∃ a : V, (n : ℚ) • b = f a)
    (hk : ∀ a : V, f a = 0 → IsOfFinAddOrder a) {Δ : ℤ[T;T⁻¹]}
    (h : TwistedAlexanderB.IsGroupPolynomial φ ρ i Δ) (h0 : Δ ≠ 0) :
    TwistedAlexanderB.IsGroupPolynomial φ ρ' i (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ) := by
  obtain ⟨j, hjs, hjk⟩ := exists_semilinearMap_module φ ρ ρ' f hf hs hk i
  exact LaurentPolynomial.isOrder_mapRingHom_of_semilinearMap j hjs hjk h h0

/-- With `(V', ρ')` the rationalisation of `(V, ρ)` as above, the twisted Alexander module of
`(π, φ, ρ)` is a torsion module over `ℤ[t^{±1}]` if and only if that of `(π, φ, ρ')` is a torsion
module over `ℚ[t^{±1}]` (Friedl–Vidussi, Lemma 2.9). -/
theorem isTorsion_module_iff_isTorsion_module_rat
    (hf : ∀ (g : π) (v : V), f (ρ g v) = ρ' g (f v))
    (hs : ∀ b : V', ∃ n : ℤ, n ≠ 0 ∧ ∃ a : V, (n : ℚ) • b = f a)
    (hk : ∀ a : V, f a = 0 → IsOfFinAddOrder a) :
    Module.IsTorsion ℤ[T;T⁻¹] (TwistedAlexanderB.groupModule φ ρ i) ↔
      Module.IsTorsion ℚ[T;T⁻¹] (TwistedAlexanderB.groupModule φ ρ' i) := by
  obtain ⟨j, hjs, hjk⟩ := exists_semilinearMap_module φ ρ ρ' f hf hs hk i
  exact LaurentPolynomial.isTorsion_iff_of_semilinearMap j hjs hjk

open scoped ModuleCat in
/-- **The degree is the dimension over `ℚ`** (Friedl–Vidussi, Lemma 2.9).  With `(V', ρ')` the
rationalisation of `(V, ρ)` as above, if a twisted Alexander polynomial `Δ` of `(π, φ, ρ)` is
non-zero, then the twisted Alexander module of `(π, φ, ρ')` is a rational vector space of finite
dimension, and this dimension is the degree of `Δ`, that is, its breadth. -/
theorem breadth_eq_finrank_module_rat
    (hf : ∀ (g : π) (v : V), f (ρ g v) = ρ' g (f v))
    (hs : ∀ b : V', ∃ n : ℤ, n ≠ 0 ∧ ∃ a : V, (n : ℚ) • b = f a)
    (hk : ∀ a : V, f a = 0 → IsOfFinAddOrder a) {Δ : ℤ[T;T⁻¹]}
    (h : TwistedAlexanderB.IsGroupPolynomial φ ρ i Δ) (h0 : Δ ≠ 0) :
    Module.Finite ℚ (TwistedAlexanderB.groupModule φ ρ' i) ∧
      Δ.breadth = (Module.finrank ℚ (TwistedAlexanderB.groupModule φ ρ' i) : ℕ) := by
  obtain ⟨j, hjs, hjk⟩ := exists_semilinearMap_module φ ρ ρ' f hf hs hk i
  obtain ⟨hfin, p, hp0, hdeg, hassoc⟩ :=
    LaurentPolynomial.exists_natDegree_eq_finrank_of_semilinearMap j hjs hjk h h0
  refine ⟨hfin, ?_⟩
  rw [← LaurentPolynomial.breadth_mapRingHom_of_injective (Int.castRingHom ℚ) Int.cast_injective
    Δ, LaurentPolynomial.breadth_eq_of_associated hassoc,
    LaurentPolynomial.breadth_toLaurent_of_coeff_zero_ne_zero hp0, hdeg]

open scoped ModuleCat in
/-- **Lemma 2.9 with coefficients `ℚ[π/π̃]`.**  Let `X` be a `π`-set, for instance `π/π̃` for a
subgroup `π̃`.  If a twisted Alexander polynomial `Δ` of `π` for the representation on `ℤ[X]` is
non-zero, then its image is a twisted Alexander polynomial for the representation on `ℚ[X]`, the
module `H_i(π; ℚ[X][t^{±1}])` is a torsion module over `ℚ[t^{±1}]`, and its dimension over `ℚ`
is the degree of `Δ`. -/
theorem isTorsion_and_breadth_eq_finrank_module_ofMulAction_rat (X : Type) [MulAction π X]
    {Δ : ℤ[T;T⁻¹]} (h : TwistedAlexanderB.IsGroupPolynomial φ (Representation.ofMulAction ℤ π X) i Δ)
    (h0 : Δ ≠ 0) :
    TwistedAlexanderB.IsGroupPolynomial φ (Representation.ofMulAction ℚ π X) i
        (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ) ∧
      Module.IsTorsion ℚ[T;T⁻¹]
        (TwistedAlexanderB.groupModule φ (Representation.ofMulAction ℚ π X) i) ∧
      Δ.breadth =
        (Module.finrank ℚ
          (TwistedAlexanderB.groupModule φ (Representation.ofMulAction ℚ π X) i) : ℕ) := by
  obtain ⟨j, hjs, hjk⟩ := exists_semilinearMap_module_ofMulAction φ X i
  obtain ⟨hfin, p, hp0, hdeg, hassoc⟩ :=
    LaurentPolynomial.exists_natDegree_eq_finrank_of_semilinearMap j hjs hjk h h0
  refine ⟨LaurentPolynomial.isOrder_mapRingHom_of_semilinearMap j hjs hjk h h0,
    (LaurentPolynomial.isTorsion_iff_of_semilinearMap j hjs hjk).mp
      (isTorsion_module_of_isGroupPolynomial φ _ i h h0), ?_⟩
  rw [← LaurentPolynomial.breadth_mapRingHom_of_injective (Int.castRingHom ℚ) Int.cast_injective
    Δ, LaurentPolynomial.breadth_eq_of_associated hassoc,
    LaurentPolynomial.breadth_toLaurent_of_coeff_zero_ne_zero hp0, hdeg]

/-- **Lemma 2.9, torsion with integral and with rational coefficients.**  For a `π`-set `X`, for
instance `π/π̃`, the module `H_i(π; ℤ[X][t^{±1}])` is a torsion module over `ℤ[t^{±1}]` if and
only if `H_i(π; ℚ[X][t^{±1}])` is a torsion module over `ℚ[t^{±1}]`. -/
theorem isTorsion_module_ofMulAction_iff_rat (X : Type) [MulAction π X] :
    Module.IsTorsion ℤ[T;T⁻¹]
        (TwistedAlexanderB.groupModule φ (Representation.ofMulAction ℤ π X) i) ↔
      Module.IsTorsion ℚ[T;T⁻¹]
        (TwistedAlexanderB.groupModule φ (Representation.ofMulAction ℚ π X) i) := by
  obtain ⟨j, hjs, hjk⟩ := exists_semilinearMap_module_ofMulAction φ X i
  exact LaurentPolynomial.isTorsion_iff_of_semilinearMap j hjs hjk

end Rational

/-- Friedl–Vidussi, Lemma 2.8 (1), for a subgroup `π̃` of `π` that need not be normal, over any
commutative ring `R`: the twisted Alexander polynomial of degree zero for `R[π/π̃]` is `t^d - 1`,
where `d` is the divisibility of the restriction of `φ` to `π̃`. -/
theorem isGroupPolynomial_zero_ofMulAction {π R : Type} [Group π] [CommRing R]
    (φ : π →* Multiplicative ℤ) (H : Subgroup π) :
    TwistedAlexanderB.IsGroupPolynomial φ (Representation.ofMulAction R π (π ⧸ H)) 0
      (T ((φ.comp H.subtype).divisibility : ℤ) - 1) := by
  refine isGroupPolynomial_zero_ofMulAction_quotient (fun h hh => ?_) ?_
  · exact MonoidHom.divisibility_dvd_intVal (φ.comp H.subtype) ⟨h, hh⟩
  · obtain ⟨k, hk⟩ := MonoidHom.exists_intVal_eq_divisibility (φ.comp H.subtype)
    exact ⟨k, k.2, hk⟩

/-- **The covering formula** (Friedl–Vidussi, Lemma 2.8, last part; Shapiro's lemma).  For a
subgroup `π̃` of `π`, of any index and normal or not, the twisted Alexander polynomials of
`(π, φ)` for the representation on `R[π/π̃]` are, in every degree, the twisted Alexander
polynomials of `π̃` with the restriction of `φ` and the trivial representation: the untwisted
polynomials of the covering that belongs to `π̃`. -/
theorem isGroupPolynomial_ofMulAction_iff_subgroup {R : Type} [CommRing R]
    (H : Subgroup π) (i : ℕ) (Δ : R[T;T⁻¹]) :
    TwistedAlexanderB.IsGroupPolynomial φ (Representation.ofMulAction R π (π ⧸ H)) i Δ ↔
      TwistedAlexanderB.IsGroupPolynomial (φ.comp H.subtype) (Representation.trivial R H R) i Δ := by
  rw [isGroupPolynomial_trivial_iff (φ.comp H.subtype)
    (Rep.of (weightRep (R := R) (φ.comp H.subtype))) (fun g a => rfl) (LinearEquiv.refl _ _) i Δ]
  have e := cosetHomologyEquiv φ H (coefficientRep φ (Representation.ofMulAction R π (π ⧸ H)))
    (coefficientRep_ofMulAction_tmul_single φ H) i
  exact ⟨fun h => Module.IsOrderB.map_linearEquiv e h,
    fun h => Module.IsOrderB.map_linearEquiv e.symm h⟩

/-- **The twisted polynomial of a surjection is the untwisted polynomial of its kernel.**  For a
surjective homomorphism `α : π → G`, the twisted Alexander polynomials of `(π, φ)` for the
representation on `R[G]` through `α` are, in every degree, the twisted Alexander polynomials of
the kernel of `α` with the restriction of `φ` and the trivial representation. For a finite group
`G` and the fundamental group of a manifold these are the Alexander polynomials of the finite
covering that belongs to `α`. -/
theorem isGroupPolynomial_leftRegular_iff_ker {R : Type} [CommRing R]
    (hα : Function.Surjective α) (i : ℕ) (Δ : R[T;T⁻¹]) :
    TwistedAlexanderB.IsGroupPolynomial φ ((Representation.leftRegular R G).comp α) i Δ ↔
      TwistedAlexanderB.IsGroupPolynomial (φ.comp α.ker.subtype)
        (Representation.trivial R α.ker R) i Δ := by
  rw [← isGroupPolynomial_ofMulAction_iff_subgroup φ α.ker i Δ]
  have h := isGroupPolynomial_congr (Representation.ofMulAction R π (π ⧸ α.ker))
    (MulEquiv.refl π) (MonoidAlgebra.mapDomainLinearEquiv R R
      (QuotientGroup.quotientKerEquivOfSurjective α hα).toEquiv) φ
    ((Representation.leftRegular R G).comp α) (fun g v => by
      induction v using MonoidAlgebra.induction_linear with
      | zero => rw [map_zero, map_zero, map_zero]
      | add v w hv hw => rw [map_add, map_add, hv, hw, map_add, map_add]
      | single x r =>
        induction x using QuotientGroup.induction_on with
        | H y =>
          rw [Representation.ofMulAction_single, MonoidAlgebra.mapDomainLinearEquiv_single,
            MonoidAlgebra.mapDomainLinearEquiv_single, MonoidHom.comp_apply,
            Representation.ofMulAction_single]
          simp [QuotientGroup.quotientKerEquivOfSurjective]) i Δ
  exact h.symm

/-- Friedl–Vidussi, Lemma 2.8 (1), for the trivial cover: the order of the zeroth homology
`H₀(π; R[t^{±1}])` with the trivial representation on a commutative ring `R` is `t^d - 1`, where
`d` is the divisibility of `φ`. -/
theorem isGroupPolynomial_zero_trivial {R : Type} [CommRing R] :
    TwistedAlexanderB.IsGroupPolynomial φ (Representation.trivial R π R) 0
      (T (φ.divisibility : ℤ) - 1) := by
  have h1 := (isGroupPolynomial_ofMulAction_iff_subgroup φ (⊤ : Subgroup π) 0 _).mp
    (isGroupPolynomial_zero_ofMulAction (R := R) φ ⊤)
  rw [MonoidHom.divisibility_comp_of_surjective φ (⊤ : Subgroup π).subtype
    (fun x => ⟨⟨x, Subgroup.mem_top x⟩, rfl⟩)] at h1
  exact (isGroupPolynomial_congr (Representation.trivial R (⊤ : Subgroup π) R)
    Subgroup.topEquiv (LinearEquiv.refl R R) φ (Representation.trivial R π R)
    (fun g v => rfl) 0 _).mp h1

/-- Friedl–Vidussi, Lemma 2.8 (1): for a surjective `α` the order of the zeroth twisted homology
`H₀(π; R[G][t^{±1}])` is `t^d - 1`, where `d` is the divisibility of the restriction of `φ` to the
kernel of `α`. -/
theorem isGroupPolynomial_zero {R : Type} [CommRing R] (hα : Function.Surjective α) :
    TwistedAlexanderB.IsGroupPolynomial φ ((Representation.leftRegular R G).comp α) 0
      (T ((φ.comp α.ker.subtype).divisibility : ℤ) - 1) :=
  (isGroupPolynomial_leftRegular_iff_ker φ α hα 0 _).mpr
    (isGroupPolynomial_zero_trivial (φ.comp α.ker.subtype))

/-- **The coset representation of a normal subgroup.**  For a normal subgroup `K` of `π` and a
commutative ring `R`, the representation of `π` on `R[π/K]` by left multiplication on the cosets
is the regular representation of the quotient group composed with the projection, so the two
have the same twisted Alexander polynomials in every degree: `Δ^{π/K}` is `Δ^α` for the
projection `α : π → π/K`. -/
theorem isGroupPolynomial_ofMulAction_quotient_iff {R : Type} [CommRing R]
    (K : Subgroup π) [K.Normal] (i : ℕ) (Δ : R[T;T⁻¹]) :
    TwistedAlexanderB.IsGroupPolynomial φ (Representation.ofMulAction R π (π ⧸ K)) i Δ ↔
      TwistedAlexanderB.IsGroupPolynomial φ
        ((Representation.leftRegular R (π ⧸ K)).comp (QuotientGroup.mk' K)) i Δ := by
  have h : Representation.ofMulAction R π (π ⧸ K)
      = (Representation.leftRegular R (π ⧸ K)).comp (QuotientGroup.mk' K) := by
    ext g x : 3
    induction x using QuotientGroup.induction_on with
    | H y => simp
  rw [h]

/-- For a cyclic group `π` generated by `g` with `φ(g) ≠ 0` and a domain `R`, the twisted
Alexander polynomials of degree one of the representation on `R[G]` are exactly the units of
`R[t^{±1}]`, whatever `α` is: the twisted Alexander module is zero. -/
theorem isGroupPolynomial_iff_isUnit_of_zpowers {R : Type} [CommRing R] [IsDomain R]
    (g : π) (hgen : ∀ x : π, x ∈ Subgroup.zpowers g) (hg : φ g ≠ 1) (Δ : R[T;T⁻¹]) :
    TwistedAlexanderB.IsGroupPolynomial φ ((Representation.leftRegular R _).comp α) 1 Δ ↔ IsUnit Δ := by
  rw [isGroupPolynomial_leftRegular_iff φ α _ (regularRep_single R φ α)]
  have : Subsingleton (groupHomology (Rep.of (regularRep R φ α)) 1) :=
    groupHomology.H1_subsingleton_of_zpowers (Rep.of (regularRep R φ α)) g hgen
      (eq_zero_of_regularRep_eq_self φ α g hg)
  exact Module.isOrder_iff_isUnit_of_subsingleton

/-- The infinite cyclic group with the identity class: `1` is a twisted Alexander polynomial for
every homomorphism `α`. -/
theorem isGroupPolynomial_int_one (α : Multiplicative ℤ →* G) :
    TwistedAlexanderB.IsGroupPolynomial (MonoidHom.id (Multiplicative ℤ))
      ((Representation.leftRegular ℤ G).comp α) 1 1 := by
  refine (isGroupPolynomial_iff_isUnit_of_zpowers _ α (Multiplicative.ofAdd 1) ?_ ?_
    1).mpr isUnit_one
  · exact mem_zpowers_ofAdd_one
  · simp

/-- Coefficients in a finite field: for the infinite cyclic group with the identity class, a
prime `p` and any `α : ℤ → G`, the twisted Alexander polynomials of degree one of the
representation on `𝔽_p[G]` are the units of `𝔽_p[t^{±1}]`. -/
theorem isGroupPolynomial_int_zmod_prime_iff_isUnit (p : ℕ) [Fact p.Prime]
    (α : Multiplicative ℤ →* G) (Δ : (ZMod p)[T;T⁻¹]) :
    TwistedAlexanderB.IsGroupPolynomial (MonoidHom.id (Multiplicative ℤ))
      ((Representation.leftRegular (ZMod p) G).comp α) 1 Δ ↔ IsUnit Δ :=
  isGroupPolynomial_iff_isUnit_of_zpowers _ α (Multiplicative.ofAdd 1)
    mem_zpowers_ofAdd_one (by simp) Δ

/-- The infinite cyclic group with the identity class: `t - 1` is not a twisted Alexander
polynomial, for any `α`. -/
theorem not_isGroupPolynomial_int_T_sub_one (α : Multiplicative ℤ →* G) :
    ¬ TwistedAlexanderB.IsGroupPolynomial (MonoidHom.id (Multiplicative ℤ))
      ((Representation.leftRegular ℤ G).comp α) 1 (T 1 - 1) := by
  rw [isGroupPolynomial_iff_isUnit_of_zpowers _ α (Multiplicative.ofAdd 1)]
  · intro hu
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    have h1 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)) hv
    simp [LaurentPolynomial.eval₂_T] at h1
  · exact mem_zpowers_ofAdd_one
  · simp

/-- The first twisted Alexander module of `ℤ²` with the class `φ(a, b) = a` and the trivial
representation on a domain `R` is `R[t^{±1}] / (t - 1)`, written with the free module of rank
one. -/
noncomputable def moduleIntProdIntEquiv (R : Type) [CommRing R] [IsDomain R] :
    (R[T;T⁻¹] ⧸ Ideal.span {(T 1 - 1 : R[T;T⁻¹])}) ≃ₗ[R[T;T⁻¹]]
      groupHomology (Rep.of (regularRep R (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))
        (1 : Multiplicative ℤ × Multiplicative ℤ →* Unit))) 1 := by
  have hfix : ∀ c : Unit →₀ R[T;T⁻¹],
      regularRep R (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))
        (1 : Multiplicative ℤ × Multiplicative ℤ →* Unit) (Multiplicative.ofAdd 1, 1) c = c →
        c = 0 :=
    eq_zero_of_regularRep_eq_self _ _ _ (by simp)
  have hb : ∀ c : Unit →₀ R[T;T⁻¹],
      regularRep R (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))
        (1 : Multiplicative ℤ × Multiplicative ℤ →* Unit) (1, Multiplicative.ofAdd 1) c = c := by
    intro c
    rw [regularRep_of_mem_ker _ _ _ rfl]
    simp
  have hrange : (groupHomology.shiftRange
      (Rep.of (regularRep R (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))
        (1 : Multiplicative ℤ × Multiplicative ℤ →* Unit))) (Multiplicative.ofAdd 1, 1)).map
        (Finsupp.uniqueLinearEquiv R[T;T⁻¹] R[T;T⁻¹] ()).toLinearMap
      = Ideal.span {(T 1 - 1 : R[T;T⁻¹])} := by
    ext r
    rw [Submodule.mem_map, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨x, ⟨y, rfl⟩, rfl⟩
      refine ⟨y (), ?_⟩
      change _ = (regularRep R _ _ _ y - y) ()
      rw [regularRep_of_mem_ker _ _ _ rfl]
      simp only [MonoidHom.coe_fst, toAdd_ofAdd, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    · rintro ⟨q, rfl⟩
      refine ⟨_, ⟨Finsupp.single () q, rfl⟩, ?_⟩
      change (regularRep R _ _ _ (Finsupp.single () q) - Finsupp.single () q) () = _
      rw [regularRep_of_mem_ker _ _ _ rfl]
      simp only [MonoidHom.coe_fst, toAdd_ofAdd, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Finsupp.single_eq_same]
      ring
  exact (Submodule.Quotient.equiv _ _ (Finsupp.uniqueLinearEquiv R[T;T⁻¹] R[T;T⁻¹] ())
      hrange).symm.trans
    (groupHomology.coinvariantsEquivH1 (Rep.of (regularRep R
      (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))
      (1 : Multiplicative ℤ × Multiplicative ℤ →* Unit))) (Multiplicative.ofAdd 1, 1)
      (1, Multiplicative.ofAdd 1) closure_pair_int_prod_int (by ext <;> simp)
      (MonoidHom.snd (Multiplicative ℤ) (Multiplicative ℤ)) rfl hb hfix)

/-- The group `ℤ²` with the class `φ(a, b) = a` and the trivial representation on a domain `R`:
the twisted Alexander polynomial of degree one is `t - 1`, over the integers as over every
field. -/
theorem isGroupPolynomial_int_prod_int_of_isDomain (R : Type) [CommRing R]
    [IsDomain R] :
    TwistedAlexanderB.IsGroupPolynomial (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))
      (Representation.trivial R _ R) 1 (T 1 - 1) :=
  (isGroupPolynomial_trivial_iff _ (Rep.of (regularRep R _ (1 : _ →* Unit)))
    (fun g a => regularRep_of_mem_ker _ 1 g rfl a)
    (Finsupp.uniqueLinearEquiv R[T;T⁻¹] R[T;T⁻¹] ()) 1 _).mpr
    (Module.IsOrderB.map_linearEquiv (moduleIntProdIntEquiv R)
      (Module.isOrder_quotient_span_singleton _))

/-- Coefficients in a finite field: for `ℤ²` with the class `φ(a, b) = a` and the trivial
representation on `𝔽_p`, the twisted Alexander polynomial of degree one in `𝔽_p[t^{±1}]` is
`t - 1`. -/
theorem isGroupPolynomial_int_prod_int_zmod_prime (p : ℕ) [Fact p.Prime] :
    TwistedAlexanderB.IsGroupPolynomial (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))
      (Representation.trivial (ZMod p) _ (ZMod p)) 1 (T 1 - 1) :=
  isGroupPolynomial_int_prod_int_of_isDomain (ZMod p)

/-- The twisted Alexander polynomials of `ℤ²` with the class `φ(a, b) = a` and the trivial
representation are the unit multiples of `t - 1`. -/
theorem isGroupPolynomial_int_prod_int_iff (Δ : ℤ[T;T⁻¹]) :
    TwistedAlexanderB.IsGroupPolynomial (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))
      (Representation.trivial ℤ _ ℤ) 1 Δ ↔ Associated Δ (T 1 - 1) :=
  isGroupPolynomial_iff_associated _ _ _
    (isGroupPolynomial_int_prod_int_of_isDomain ℤ) Δ

/-- For `ℤ²` with the class `φ(a, b) = a` and the trivial representation, the constant `1` is not a
twisted Alexander polynomial. -/
theorem not_isGroupPolynomial_int_prod_int_one :
    ¬ TwistedAlexanderB.IsGroupPolynomial (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))
      (Representation.trivial ℤ _ ℤ) 1 1 := by
  rw [isGroupPolynomial_int_prod_int_iff]
  intro h
  exact not_isUnit_T_one_sub_one (h.isUnit_iff.mp isUnit_one)

/-- A genuinely twisted example. The twisted Alexander module of `ℤ²` with the class
`φ(a, b) = a` and the homomorphism `α(a, b) = a mod n` onto `ℤ/n` is
`ℤ[t^{±1}] / (t ^ n - 1)`. -/
noncomputable def moduleIntProdIntZModEquiv (n : ℕ) [NeZero n] :
    (ℤ[T;T⁻¹] ⧸ Ideal.span {(T (n : ℤ) - 1 : ℤ[T;T⁻¹])}) ≃ₗ[ℤ[T;T⁻¹]]
      TwistedAlexanderB.regularModule (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))
        ((AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod n))).comp
          (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))) := by
  have hfix : ∀ c : Multiplicative (ZMod n) →₀ ℤ[T;T⁻¹],
      regularRep ℤ (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))
        ((AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod n))).comp
          (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))) (Multiplicative.ofAdd 1, 1) c = c →
        c = 0 :=
    eq_zero_of_regularRep_eq_self _ _ _ (by simp)
  have hb : ∀ c : Multiplicative (ZMod n) →₀ ℤ[T;T⁻¹],
      regularRep ℤ (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))
        ((AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod n))).comp
          (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))) (1, Multiplicative.ofAdd 1) c
        = c := by
    intro c
    rw [regularRep_of_mem_ker _ _ _ (by simp)]
    simp
  have hshift : regularRep ℤ (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))
      ((AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod n))).comp
        (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))) (Multiplicative.ofAdd 1, 1)
      = cyclicShift n := by
    ext j : 2
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, regularRep_single,
      cyclicShift_single]
    simp
  have hrange : LinearMap.range (cyclicShift n - LinearMap.id)
      = groupHomology.shiftRange
        (Rep.of (regularRep ℤ (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))
          ((AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod n))).comp
            (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ)))))
          (Multiplicative.ofAdd 1, 1) := by
    rw [← hshift]
    rfl
  exact ((cyclicShiftQuotientEquiv n).trans (Submodule.quotEquivOfEq _ _ hrange)).trans
    (groupHomology.coinvariantsEquivH1 (Rep.of (regularRep ℤ
      (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))
      ((AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod n))).comp
        (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))))) (Multiplicative.ofAdd 1, 1)
      (1, Multiplicative.ofAdd 1) closure_pair_int_prod_int (by ext <;> simp)
      (MonoidHom.snd (Multiplicative ℤ) (Multiplicative ℤ)) rfl hb hfix)

/-- The group `ℤ²` with the class `φ(a, b) = a` and the homomorphism `α(a, b) = a mod n` onto
`ℤ/n`: the twisted Alexander polynomial is `t ^ n - 1`. Its breadth `n` is the divisibility of the
restriction of `φ` to the kernel `nℤ × ℤ` of `α`. -/
theorem isGroupPolynomial_int_prod_int_zmod (n : ℕ) [NeZero n] :
    TwistedAlexanderB.IsGroupPolynomial (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))
      ((Representation.leftRegular ℤ (Multiplicative (ZMod n))).comp
        ((AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod n))).comp
          (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ)))) 1 (T (n : ℤ) - 1) :=
  (isGroupPolynomial_leftRegular_iff _ _ _ (regularRep_single ℤ _ _) 1 _).mpr
    (Module.IsOrderB.map_linearEquiv (moduleIntProdIntZModEquiv n)
      (Module.isOrder_quotient_span_singleton _))

/-- The degree formula in the twisted example: for `ℤ²` (the group of the thickened torus, which
fibres with fibre an annulus, of Thurston norm `0`), the class `φ(a, b) = a` and
`α(a, b) = a mod n`, there is a monic twisted Alexander polynomial whose breadth is the
divisibility of the restriction of `φ` to the kernel of `α`. -/
theorem exists_isMonic_breadth_int_prod_int_zmod (n : ℕ) [NeZero n] :
    ∃ Δ : ℤ[T;T⁻¹],
      TwistedAlexanderB.IsGroupPolynomial (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))
        ((Representation.leftRegular ℤ (Multiplicative (ZMod n))).comp
          ((AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod n))).comp
            (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ)))) 1 Δ ∧ Δ.IsMonic ∧
      Δ.breadth = (((MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ)).comp
        ((AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod n))).comp
          (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))).ker.subtype).divisibility :
            ℕ) := by
  have hn : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne n)
  refine ⟨T (n : ℤ) - 1, isGroupPolynomial_int_prod_int_zmod n, ?_, ?_⟩
  · rw [LaurentPolynomial.isMonic_iff_of_coeff (s := (n : ℤ))
      (by rw [coeff_T_natCast_sub_one]; simp)
      (fun k hk => by rw [coeff_T_natCast_sub_one] at hk; split_ifs at hk <;> omega)]
    rw [coeff_T_natCast_sub_one]
    simp
  · rw [MonoidHom.divisibility_fst_restrict_ker_zmod]
    have h := LaurentPolynomial.breadth_eq_of_coeff (f := (T (n : ℤ) - 1 : ℤ[T;T⁻¹])) (r := 0)
      (s := (n : ℤ)) (by rw [coeff_T_natCast_sub_one]; simp [hn.symm])
      (by rw [coeff_T_natCast_sub_one]; simp)
      (fun k hk => by rw [coeff_T_natCast_sub_one] at hk; split_ifs at hk <;> omega)
    simpa using h

/-- For `n = 2` the twisted polynomial `t² - 1` is not the square `(t - 1)²` of the untwisted
one: the action of `ℤ²` on the basis `ℤ/2` matters. -/
theorem not_isGroupPolynomial_int_prod_int_zmod_two :
    ¬ TwistedAlexanderB.IsGroupPolynomial (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))
      ((Representation.leftRegular ℤ (Multiplicative (ZMod 2))).comp
        ((AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 2))).comp
          (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ)))) 1 ((T 1 - 1) * (T 1 - 1)) := by
  intro h
  have h2 := Module.IsOrderB.associated (isGroupPolynomial_int_prod_int_zmod 2) h
  exact not_T_two_sub_one_dvd_sq h2.dvd

/-- The Alexander module of the trefoil group `⟨a, b | a b a = b a b⟩` over a domain `R`, for the
class that sends both generators to `1`, is `R[t^{±1}] / (1 - t⁻¹ + t⁻²)`. -/
noncomputable def trefoilModuleEquiv (R : Type) [CommRing R] [IsDomain R]
    (φ : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →* Multiplicative ℤ)
    (hφ : ∀ i, φ (PresentedGroup.of i) = Multiplicative.ofAdd 1) :
    (R[T;T⁻¹] ⧸ Ideal.span {(1 - T (-1) + T (-1) ^ 2 : R[T;T⁻¹])}) ≃ₗ[R[T;T⁻¹]]
      groupHomology (Rep.of (regularRep R φ (1 : _ →* Unit))) 1 :=
  FoxHomology.trefoilQuotientEquivH1 (Rep.of (regularRep R φ (1 : _ →* Unit)))
    PresentedGroup.of (FoxHomology.lift_of_surjective _) (FoxHomology.ker_lift_of _)
    (t := T 1) (s := T (-1)) (by rw [← T_add]; simp)
    (fun i a => by
      change regularRep R φ (1 : _ →* Unit) (PresentedGroup.of i) a = _
      rw [regularRep_of_mem_ker _ _ _ rfl, hφ, toAdd_ofAdd])
    (fun a ha => by
      refine eq_zero_of_apply_mul_eq_T_mul a (1 : Unit) (n := -1) (by norm_num) fun b => ?_
      have h := congrArg (fun f : Unit →₀ R[T;T⁻¹] => f b) ha
      simpa using h.symm)
    (Finsupp.uniqueLinearEquiv R[T;T⁻¹] R[T;T⁻¹] ())

/-- The trefoil group `⟨a, b | a b a = b a b⟩` with the class that sends both generators to `1`
and the trivial representation on a domain `R`: the twisted Alexander polynomial of degree one is
`t² - t + 1`, over the integers as over every field. -/
theorem isGroupPolynomial_trefoil_of_isDomain (R : Type) [CommRing R] [IsDomain R]
    (φ : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →* Multiplicative ℤ)
    (hφ : ∀ i, φ (PresentedGroup.of i) = Multiplicative.ofAdd 1) :
    TwistedAlexanderB.IsGroupPolynomial φ (Representation.trivial R _ R) 1 (T 2 - T 1 + 1) := by
  rw [isGroupPolynomial_trivial_iff φ (Rep.of (regularRep R φ (1 : _ →* Unit)))
    (fun g a => regularRep_of_mem_ker φ 1 g rfl a)
    (Finsupp.uniqueLinearEquiv R[T;T⁻¹] R[T;T⁻¹] ())]
  have h := Module.IsOrderB.map_linearEquiv (trefoilModuleEquiv R φ hφ)
    (Module.isOrder_quotient_span_singleton (1 - T (-1) + T (-1) ^ 2 : R[T;T⁻¹]))
  refine Module.IsOrderB.of_associated h ⟨(isUnit_T 2).unit, ?_⟩
  simp only [IsUnit.unit_spec]
  rw [T_pow, add_mul, sub_mul, one_mul, ← T_add, ← T_add]
  norm_num

/-- The trefoil group `⟨a, b | a b a = b a b⟩` with the class that sends both generators to `1`
and the trivial representation: the Alexander polynomial `t² - t + 1` of the trefoil knot. -/
theorem isGroupPolynomial_trefoil
    (φ : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →* Multiplicative ℤ)
    (hφ : ∀ i, φ (PresentedGroup.of i) = Multiplicative.ofAdd 1) :
    TwistedAlexanderB.IsGroupPolynomial φ (Representation.trivial ℤ _ ℤ) 1 (T 2 - T 1 + 1) :=
  isGroupPolynomial_trefoil_of_isDomain ℤ φ hφ

/-- Coefficients in a finite field: for the trefoil group with the class that sends both
generators to `1` and the trivial representation on `𝔽_p`, the twisted Alexander polynomial of
degree one in `𝔽_p[t^{±1}]` is `t² - t + 1`. -/
theorem isGroupPolynomial_trefoil_zmod_prime (p : ℕ) [Fact p.Prime]
    (φ : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →* Multiplicative ℤ)
    (hφ : ∀ i, φ (PresentedGroup.of i) = Multiplicative.ofAdd 1) :
    TwistedAlexanderB.IsGroupPolynomial φ (Representation.trivial (ZMod p) _ (ZMod p)) 1
      (T 2 - T 1 + 1) :=
  isGroupPolynomial_trefoil_of_isDomain (ZMod p) φ hφ

/-- The twisted Alexander polynomials of the trefoil group, for the class that sends both
generators to `1` and the trivial representation, are the unit multiples of `t² - t + 1`. -/
theorem isGroupPolynomial_trefoil_iff
    (φ : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →* Multiplicative ℤ)
    (hφ : ∀ i, φ (PresentedGroup.of i) = Multiplicative.ofAdd 1) (Δ : ℤ[T;T⁻¹]) :
    TwistedAlexanderB.IsGroupPolynomial φ (Representation.trivial ℤ _ ℤ) 1 Δ ↔
      Associated Δ (T 2 - T 1 + 1) :=
  isGroupPolynomial_iff_associated _ _ _ (isGroupPolynomial_trefoil φ hφ) Δ

/-- The trefoil group has a monic twisted Alexander polynomial of breadth `2`; the trefoil is a
fibred knot of genus `1`, and `2 = (2 · 1 - 1) + 1`. -/
theorem exists_isMonic_breadth_trefoil
    (φ : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →* Multiplicative ℤ)
    (hφ : ∀ i, φ (PresentedGroup.of i) = Multiplicative.ofAdd 1) :
    ∃ Δ : ℤ[T;T⁻¹], TwistedAlexanderB.IsGroupPolynomial φ (Representation.trivial ℤ _ ℤ) 1 Δ ∧ Δ.IsMonic ∧
      Δ.breadth = 2 :=
  ⟨T 2 - T 1 + 1, isGroupPolynomial_trefoil φ hφ, LaurentPolynomial.isMonic_trefoil,
    LaurentPolynomial.breadth_trefoil⟩

/-- The degree as a rank (Lemma 2.9) on the trefoil group: its twisted Alexander module of degree
one, the first homology of the infinite cyclic covering of the trefoil complement, is an abelian
group of rank `2`, the degree of `t² - t + 1`; the fibre is a torus with one hole. -/
theorem finrank_module_trefoil
    (φ : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →* Multiplicative ℤ)
    (hφ : ∀ i, φ (PresentedGroup.of i) = Multiplicative.ofAdd 1) :
    Module.finrank ℤ (TwistedAlexanderB.groupModule φ (Representation.trivial ℤ _ ℤ) 1) = 2 := by
  have hb := LaurentPolynomial.breadth_trefoil
  have h0 : (T 2 - T 1 + 1 : ℤ[T;T⁻¹]) ≠ 0 := fun h0 => by
    rw [h0, LaurentPolynomial.breadth_zero] at hb
    exact absurd hb (by decide)
  have h := (breadth_eq_finrank_module_of_isGroupPolynomial φ _ 1
    (isGroupPolynomial_trefoil φ hφ) h0).2
  rw [hb] at h
  exact_mod_cast h.symm

open scoped ModuleCat in
/-- The degree as a dimension (Lemma 2.9) on the trefoil group: with rational coefficients its
twisted Alexander module of degree one, the first rational homology of the infinite cyclic
covering of the trefoil complement, has dimension `2`, the degree of `t² - t + 1`. -/
theorem finrank_module_trefoil_rat
    (φ : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →* Multiplicative ℤ)
    (hφ : ∀ i, φ (PresentedGroup.of i) = Multiplicative.ofAdd 1) :
    Module.finrank ℚ (TwistedAlexanderB.groupModule φ (Representation.trivial ℚ _ ℚ) 1) = 2 := by
  have hb := LaurentPolynomial.breadth_trefoil
  have h0 : (T 2 - T 1 + 1 : ℤ[T;T⁻¹]) ≠ 0 := fun h0 => by
    rw [h0, LaurentPolynomial.breadth_zero] at hb
    exact absurd hb (by decide)
  have h := (breadth_eq_finrank_module_rat φ (Representation.trivial ℤ _ ℤ)
    (Representation.trivial ℚ _ ℚ) (Int.castAddHom ℚ) 1 (fun g v => rfl)
    (fun q => ⟨q.den, Int.natCast_ne_zero.mpr q.den_ne_zero, q.num, by
      rw [Int.coe_castAddHom, Int.cast_natCast, smul_eq_mul, mul_comm, Rat.mul_den_eq_num]⟩)
    (fun a ha => by
      rw [Int.coe_castAddHom, Int.cast_eq_zero] at ha
      rw [ha]
      exact IsOfFinAddOrder.zero)
    (isGroupPolynomial_trefoil φ hφ) h0).2
  rw [hb] at h
  exact_mod_cast h.symm

/-- The constant `1` is not a twisted Alexander polynomial of the trefoil group: the Alexander
module of the trefoil is not zero. -/
theorem not_isGroupPolynomial_trefoil_one
    (φ : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →* Multiplicative ℤ)
    (hφ : ∀ i, φ (PresentedGroup.of i) = Multiplicative.ofAdd 1) :
    ¬ TwistedAlexanderB.IsGroupPolynomial φ (Representation.trivial ℤ _ ℤ) 1 1 := by
  rw [isGroupPolynomial_trefoil_iff φ hφ]
  intro h
  have h2 := (h.isUnit_iff.mp isUnit_one).map evalNegOne
  rw [map_add, map_sub, map_one, evalNegOne_T_two, evalNegOne_T_one, Int.isUnit_iff] at h2
  omega

/-- The polynomial `2 t² - 3 t + 2`, the Alexander polynomial of the knot `5_2`, is not a twisted
Alexander polynomial of the trefoil group. -/
theorem not_isGroupPolynomial_trefoil_fiveTwo
    (φ : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →* Multiplicative ℤ)
    (hφ : ∀ i, φ (PresentedGroup.of i) = Multiplicative.ofAdd 1) :
    ¬ TwistedAlexanderB.IsGroupPolynomial φ (Representation.trivial ℤ _ ℤ) 1
      (C 2 * T 2 - C 3 * T 1 + C 2) := by
  rw [isGroupPolynomial_trefoil_iff φ hφ]
  intro h
  have h2 := h.map evalNegOne
  rw [map_add, map_sub, map_mul, map_mul, map_add, map_sub, map_one, evalNegOne_T_two,
    evalNegOne_T_one, evalNegOne_C, evalNegOne_C, Int.associated_iff] at h2
  omega

/-- The twisted Alexander module of the trefoil group `⟨a, b | a b a = b a b⟩`, for the class
`φ` that sends both generators to `1` and the homomorphism `α` onto the group with two elements
that sends both generators to the non-trivial element, is the cokernel of `1 - V + V²`, where
`V` is the action of `a⁻¹` on `ℤ[G][t^{±1}]`. -/
noncomputable def trefoilTwistedModuleEquiv
    (φ : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →* Multiplicative ℤ)
    (hφ : ∀ i, φ (PresentedGroup.of i) = Multiplicative.ofAdd 1)
    (α : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →*
        Multiplicative (ZMod 2))
    (hα : ∀ i, α (PresentedGroup.of i) = Multiplicative.ofAdd 1) :
    ((Multiplicative (ZMod 2) →₀ ℤ[T;T⁻¹]) ⧸ LinearMap.range
      (LinearMap.id - regularRep ℤ φ α (PresentedGroup.of 0)⁻¹ +
        regularRep ℤ φ α (PresentedGroup.of 0)⁻¹ ∘ₗ regularRep ℤ φ α (PresentedGroup.of 0)⁻¹))
      ≃ₗ[ℤ[T;T⁻¹]] TwistedAlexanderB.regularModule φ α :=
  FoxHomology.trefoilQuotientRangeEquivH1 (Rep.of (regularRep ℤ φ α))
    PresentedGroup.of (FoxHomology.lift_of_surjective _) (FoxHomology.ker_lift_of _)
    (by
      change regularRep ℤ φ α (PresentedGroup.of 0) = regularRep ℤ φ α (PresentedGroup.of 1)
      ext h : 2
      simp [regularRep_single, hφ, hα])
    (fun a ha => eq_zero_of_regularRep_eq_self φ α (PresentedGroup.of 0)⁻¹
      (by rw [map_inv φ, hφ]; decide) a ha)

/-- A genuinely twisted example.  The trefoil group `⟨a, b | a b a = b a b⟩` with the class `φ`
that sends both generators to `1` and the homomorphism `α` onto the group with two elements that
sends both generators to the non-trivial element: `t⁴ + t² + 1` is a twisted Alexander
polynomial. -/
theorem isGroupPolynomial_trefoil_zmodTwo
    (φ : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →* Multiplicative ℤ)
    (hφ : ∀ i, φ (PresentedGroup.of i) = Multiplicative.ofAdd 1)
    (α : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →*
        Multiplicative (ZMod 2))
    (hα : ∀ i, α (PresentedGroup.of i) = Multiplicative.ofAdd 1) :
    TwistedAlexanderB.IsGroupPolynomial φ ((Representation.leftRegular ℤ _).comp α) 1 (T 4 + T 2 + 1) := by
  rw [isGroupPolynomial_leftRegular_iff φ α _ (regularRep_single ℤ φ α) 1]
  have h := Module.IsOrderB.map_linearEquiv (trefoilTwistedModuleEquiv φ hφ α hα)
    (Module.isOrder_det_quotient_range _ zmodTwoCoordinates _
      (zmodTwoCoordinates_trefoil φ hφ α hα))
  refine Module.IsOrderB.of_associated h ⟨(isUnit_T 4).unit, ?_⟩
  simp only [IsUnit.unit_spec]
  rw [Matrix.det_fin_two_of]
  have e1 : (T (-2) : ℤ[T;T⁻¹]) * T 4 = T 2 := by rw [← T_add]; norm_num
  have e2 : (T (-2) : ℤ[T;T⁻¹]) * T 2 = 1 := by rw [← T_add]; norm_num
  have e3 : (T (-1) : ℤ[T;T⁻¹]) * T (-1) = T (-2) := by rw [← T_add]; norm_num
  linear_combination (1 + T (-2)) * e1 + e2 - T 4 * e3

/-- The twisted Alexander polynomials of the trefoil group, for the class that sends both
generators to `1` and `α` onto the group with two elements, are the unit multiples of
`t⁴ + t² + 1`. -/
theorem isGroupPolynomial_trefoil_zmodTwo_iff
    (φ : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →* Multiplicative ℤ)
    (hφ : ∀ i, φ (PresentedGroup.of i) = Multiplicative.ofAdd 1)
    (α : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →*
        Multiplicative (ZMod 2))
    (hα : ∀ i, α (PresentedGroup.of i) = Multiplicative.ofAdd 1) (Δ : ℤ[T;T⁻¹]) :
    TwistedAlexanderB.IsGroupPolynomial φ ((Representation.leftRegular ℤ _).comp α) 1 Δ ↔
      Associated Δ (T 4 + T 2 + 1) :=
  isGroupPolynomial_iff_associated _ _ _
    (isGroupPolynomial_trefoil_zmodTwo φ hφ α hα) Δ

/-- Twisting matters: the Alexander polynomial `t² - t + 1` of the trefoil is not a twisted
Alexander polynomial for the homomorphism `α` onto the group with two elements. -/
theorem not_isGroupPolynomial_trefoil_zmodTwo_untwisted
    (φ : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →* Multiplicative ℤ)
    (hφ : ∀ i, φ (PresentedGroup.of i) = Multiplicative.ofAdd 1)
    (α : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →*
        Multiplicative (ZMod 2))
    (hα : ∀ i, α (PresentedGroup.of i) = Multiplicative.ofAdd 1) :
    ¬ TwistedAlexanderB.IsGroupPolynomial φ ((Representation.leftRegular ℤ _).comp α) 1
      (T 2 - T 1 + 1) := by
  rw [isGroupPolynomial_trefoil_zmodTwo_iff φ hφ α hα]
  intro h
  have h2 := h.map evalOne
  rw [map_add, map_sub, map_add, map_add, map_one, evalOne_T, evalOne_T, evalOne_T,
    Int.associated_iff] at h2
  omega

/-- The degree formula of the fibred knot criterion, checked on a twisted example.  For the
trefoil group, a knot group of genus `1`, the class `φ` that sends both generators to `1` and
the homomorphism `α` onto the group `G` with two elements, there is a twisted Alexander
polynomial that is monic and whose breadth is `|G| (2 · 1 - 1) + div φ_α = 2 + 2 = 4`. -/
theorem exists_isMonic_breadth_trefoil_zmodTwo
    (φ : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →* Multiplicative ℤ)
    (hφ : ∀ i, φ (PresentedGroup.of i) = Multiplicative.ofAdd 1)
    (α : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →*
        Multiplicative (ZMod 2))
    (hα : ∀ i, α (PresentedGroup.of i) = Multiplicative.ofAdd 1) :
    ∃ Δ : ℤ[T;T⁻¹],
      TwistedAlexanderB.IsGroupPolynomial φ ((Representation.leftRegular ℤ _).comp α) 1 Δ ∧ Δ.IsMonic ∧
      WithBot.map (Nat.cast : ℕ → ℤ) Δ.breadth =
        ((Nat.card (Multiplicative (ZMod 2)) * (2 * 1 - 1) +
          (φ.comp α.ker.subtype).divisibility : ℤ) : WithBot ℤ) := by
  refine ⟨T 4 + T 2 + 1, isGroupPolynomial_trefoil_zmodTwo φ hφ α hα, ?_, ?_⟩
  · rw [LaurentPolynomial.isMonic_iff_of_coeff (s := 4)
      (by rw [coeff_T_four_add_T_two_add_one]; norm_num)
      (fun n hn => by rw [coeff_T_four_add_T_two_add_one] at hn; split_ifs at hn <;> omega)]
    rw [coeff_T_four_add_T_two_add_one]
    norm_num
  · have h := LaurentPolynomial.breadth_eq_of_coeff (f := (T 4 + T 2 + 1 : ℤ[T;T⁻¹])) (r := 0)
      (s := 4) (by rw [coeff_T_four_add_T_two_add_one]; norm_num)
      (by rw [coeff_T_four_add_T_two_add_one]; norm_num)
      (fun n hn => by rw [coeff_T_four_add_T_two_add_one] at hn; split_ifs at hn <;> omega)
    rw [h, MonoidHom.divisibility_trefoil_zmodTwo φ hφ α hα]
    have hc : Nat.card (Multiplicative (ZMod 2)) = 2 := by
      rw [Nat.card_eq_fintype_card]
      rfl
    rw [hc]
    rfl

/-- Friedl–Vidussi, Lemma 2.8 (1), on an example: for the trefoil group, the class `φ` that sends
both generators to `1` and the homomorphism `α` onto the group with two elements, the zeroth
twisted homology has order `t² - 1`; the exponent is the divisibility `2` of `φ` on the kernel of
`α`. -/
theorem isGroupPolynomial_zero_trefoil_zmodTwo
    (φ : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →* Multiplicative ℤ)
    (hφ : ∀ i, φ (PresentedGroup.of i) = Multiplicative.ofAdd 1)
    (α : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →*
        Multiplicative (ZMod 2))
    (hα : ∀ i, α (PresentedGroup.of i) = Multiplicative.ofAdd 1) :
    TwistedAlexanderB.IsGroupPolynomial φ ((Representation.leftRegular ℤ _).comp α) 0 (T 2 - 1) := by
  have hsurj : Function.Surjective α := by
    intro x
    have hx : x = 1 ∨ x = Multiplicative.ofAdd 1 := by
      revert x
      decide
    rcases hx with rfl | rfl
    · exact ⟨1, map_one α⟩
    · exact ⟨PresentedGroup.of 0, hα 0⟩
  have h := isGroupPolynomial_zero (R := ℤ) φ α hsurj
  rwa [MonoidHom.divisibility_trefoil_zmodTwo φ hφ α hα] at h

/-- The Alexander module of the group `⟨a, b | w a = b w⟩`, `w = a b a⁻¹ b⁻¹ a b`, of the knot
`5_2`, for the class that sends both generators to `1`, is
`ℤ[t^{±1}] / (2 - 3 t⁻¹ + 2 t⁻²)`. -/
noncomputable def fiveTwoModuleEquiv
    (φ : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ *
      (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →* Multiplicative ℤ)
    (hφ : ∀ i, φ (PresentedGroup.of i) = Multiplicative.ofAdd 1) :
    (ℤ[T;T⁻¹] ⧸ Ideal.span {(2 - 3 * T (-1) + 2 * T (-1) ^ 2 : ℤ[T;T⁻¹])}) ≃ₗ[ℤ[T;T⁻¹]]
      TwistedAlexanderB.regularModule φ (1 : _ →* Unit) :=
  FoxHomology.fiveTwoQuotientEquivH1 (Rep.of (regularRep ℤ φ (1 : _ →* Unit)))
    PresentedGroup.of (FoxHomology.lift_of_surjective _) (FoxHomology.ker_lift_of _)
    (t := T 1) (s := T (-1)) (by rw [← T_add]; simp)
    (fun i a => by
      change regularRep ℤ φ (1 : _ →* Unit) (PresentedGroup.of i) a = _
      rw [regularRep_of_mem_ker _ _ _ rfl, hφ, toAdd_ofAdd])
    (fun a ha => by
      refine eq_zero_of_apply_mul_eq_T_mul a (1 : Unit) (n := -1) (by norm_num) fun b => ?_
      have h := congrArg (fun f : Unit →₀ ℤ[T;T⁻¹] => f b) ha
      simpa using h.symm)
    (Finsupp.uniqueLinearEquiv ℤ[T;T⁻¹] ℤ[T;T⁻¹] ())

/-- The group `⟨a, b | w a = b w⟩`, `w = a b a⁻¹ b⁻¹ a b`, of the knot `5_2`, which is not fibred,
with the class that sends both generators to `1` and the trivial representation: the Alexander
polynomial `2 t² - 3 t + 2` of `5_2`. -/
theorem isGroupPolynomial_fiveTwo
    (φ : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ *
      (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →* Multiplicative ℤ)
    (hφ : ∀ i, φ (PresentedGroup.of i) = Multiplicative.ofAdd 1) :
    TwistedAlexanderB.IsGroupPolynomial φ (Representation.trivial ℤ _ ℤ) 1
      (C 2 * T 2 - C 3 * T 1 + C 2) := by
  rw [isGroupPolynomial_trivial_iff φ (Rep.of (regularRep ℤ φ (1 : _ →* Unit)))
    (fun g a => regularRep_of_mem_ker φ 1 g rfl a)
    (Finsupp.uniqueLinearEquiv ℤ[T;T⁻¹] ℤ[T;T⁻¹] ()) 1]
  have h := Module.IsOrderB.map_linearEquiv (fiveTwoModuleEquiv φ hφ)
    (Module.isOrder_quotient_span_singleton (2 - 3 * T (-1) + 2 * T (-1) ^ 2 : ℤ[T;T⁻¹]))
  refine Module.IsOrderB.of_associated h ⟨(isUnit_T 2).unit, ?_⟩
  simp only [IsUnit.unit_spec]
  have e1 : (T (-1) : ℤ[T;T⁻¹]) * T 2 = T 1 := by rw [← T_add]; norm_num
  have e2 : (T (-1) : ℤ[T;T⁻¹]) * T 1 = 1 := by rw [← T_add]; norm_num
  have c2 : (C 2 : ℤ[T;T⁻¹]) = 2 := by simp
  have c3 : (C 3 : ℤ[T;T⁻¹]) = 3 := by simp
  rw [c2, c3]
  linear_combination (-3 + 2 * T (-1)) * e1 + 2 * e2

/-- The twisted Alexander polynomials of the group of the knot `5_2`, for the class that sends both
generators to `1` and the trivial representation, are the unit multiples of `2 t² - 3 t + 2`. -/
theorem isGroupPolynomial_fiveTwo_iff
    (φ : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ *
      (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →* Multiplicative ℤ)
    (hφ : ∀ i, φ (PresentedGroup.of i) = Multiplicative.ofAdd 1) (Δ : ℤ[T;T⁻¹]) :
    TwistedAlexanderB.IsGroupPolynomial φ (Representation.trivial ℤ _ ℤ) 1 Δ ↔
      Associated Δ (C 2 * T 2 - C 3 * T 1 + C 2) :=
  isGroupPolynomial_iff_associated _ _ _ (isGroupPolynomial_fiveTwo φ hφ) Δ

/-- A knot group that fails the criterion.  No twisted Alexander polynomial of the group of the knot
`5_2`, for the class that sends both generators to `1` and the trivial representation, is monic,
although they have breadth `2 = (2 · 1 - 1) + 1` as for a fibred knot of genus `1`. -/
theorem not_isMonic_of_isGroupPolynomial_fiveTwo
    (φ : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ *
      (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →* Multiplicative ℤ)
    (hφ : ∀ i, φ (PresentedGroup.of i) = Multiplicative.ofAdd 1) (Δ : ℤ[T;T⁻¹])
    (hΔ : TwistedAlexanderB.IsGroupPolynomial φ (Representation.trivial ℤ _ ℤ) 1 Δ) :
    ¬ Δ.IsMonic ∧ Δ.breadth = 2 := by
  have h := (isGroupPolynomial_fiveTwo_iff φ hφ Δ).mp hΔ
  rw [LaurentPolynomial.isMonic_iff_of_associated h, LaurentPolynomial.breadth_eq_of_associated h]
  exact ⟨LaurentPolynomial.not_isMonic_fiveTwo, LaurentPolynomial.breadth_fiveTwo⟩

/-! ### Representations of rank one, in degree zero -/

/-- Degree zero with a representation of rank one over any commutative ring `R`: for a
representation of the infinite cyclic group on `R` in which the generator acts as multiplication
by `a`, and `φ` the identity, `a t - 1` is a twisted Alexander polynomial of degree zero. -/
theorem isGroupPolynomial_zero_int_of_apply {R : Type} [CommRing R]
    (α : Representation R (Multiplicative ℤ) R) (a : R)
    (hα : ∀ v : R, α (Multiplicative.ofAdd 1) v = a * v) :
    TwistedAlexanderB.IsGroupPolynomial (MonoidHom.id (Multiplicative ℤ)) α 0 (C a * T 1 - 1) :=
  isGroupPolynomial_zero_int_rankOne α a hα

/-- The twisting is seen in degree zero: the sign representation of the infinite cyclic group on
`ℤ`, in which the generator acts as `-1`, has the twisted Alexander polynomial `t + 1` of degree
zero, and the untwisted value `t - 1` is not one. -/
theorem isGroupPolynomial_zero_int_sign (α : Representation ℤ (Multiplicative ℤ) ℤ)
    (hα : ∀ v : ℤ, α (Multiplicative.ofAdd 1) v = -v) :
    TwistedAlexanderB.IsGroupPolynomial (MonoidHom.id (Multiplicative ℤ)) α 0 (T 1 + 1) ∧
      ¬ TwistedAlexanderB.IsGroupPolynomial (MonoidHom.id (Multiplicative ℤ)) α 0 (T 1 - 1) := by
  have h := isGroupPolynomial_zero_int_rankOne α (-1) (fun v => by rw [hα, neg_one_mul])
  have h' : TwistedAlexanderB.IsGroupPolynomial (MonoidHom.id (Multiplicative ℤ)) α 0 (T 1 + 1) := by
    refine Module.IsOrderB.of_associated h ⟨-1, ?_⟩
    simp only [Units.val_neg, Units.val_one, map_neg, map_one]
    ring
  refine ⟨h', fun h'' => ?_⟩
  obtain ⟨c, hc⟩ := (Module.IsOrderB.dvd_dvd h'' h').1
  have h1 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)) hc
  simp [LaurentPolynomial.eval₂_T] at h1

/-- The direction of `t` is seen in degree zero, over a finite field: for a representation of
the infinite cyclic group on the field with five elements in which the generator acts as
multiplication by `2`, the twisted Alexander polynomial of degree zero is `2 t - 1`, and
`t - 2`, which is `2 t⁻¹ - 1` up to a unit, is not one. -/
theorem isGroupPolynomial_zero_int_zmod_five
    (α : Representation (ZMod 5) (Multiplicative ℤ) (ZMod 5))
    (hα : ∀ v : ZMod 5, α (Multiplicative.ofAdd 1) v = 2 * v) :
    TwistedAlexanderB.IsGroupPolynomial (MonoidHom.id (Multiplicative ℤ)) α 0 (C 2 * T 1 - 1) ∧
      ¬ TwistedAlexanderB.IsGroupPolynomial (MonoidHom.id (Multiplicative ℤ)) α 0 (T 1 - C 2) := by
  have h := isGroupPolynomial_zero_int_rankOne α 2 hα
  refine ⟨h, fun h' => ?_⟩
  obtain ⟨c, hc⟩ := (Module.IsOrderB.dvd_dvd h' h).1
  have h1 := congrArg (LaurentPolynomial.eval₂ (RingHom.id (ZMod 5))
    (Units.mkOfMulEqOne (2 : ZMod 5) 3 (by decide))) hc
  simp only [map_sub, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, zpow_one,
    Units.val_mkOfMulEqOne, RingHom.id_apply, map_one, sub_self, zero_mul] at h1
  revert h1
  decide

/-- The representations of the last two tests exist. -/
theorem exists_representation_int_sign_and_zmod_five :
    (∃ α : Representation ℤ (Multiplicative ℤ) ℤ,
      ∀ v : ℤ, α (Multiplicative.ofAdd 1) v = -v) ∧
    ∃ α : Representation (ZMod 5) (Multiplicative ℤ) (ZMod 5),
      ∀ v : ZMod 5, α (Multiplicative.ofAdd 1) v = 2 * v := by
  constructor
  · obtain ⟨α, hα⟩ := exists_representation_int_rankOne (R := ℤ) (-1)
    exact ⟨α, fun v => by rw [hα]; simp⟩
  · obtain ⟨α, hα⟩ := exists_representation_int_rankOne (R := ZMod 5)
      (Units.mkOfMulEqOne (2 : ZMod 5) 3 (by decide))
    exact ⟨α, fun v => by rw [hα]; simp⟩

/-! ### Degrees at least two -/

/-- Degrees at least two for the infinite cyclic group, the group of the solid torus `S¹ × D²`,
an aspherical 3-manifold with `b₃ = 0`: for every commutative ring `R`, every representation and
every `φ`, the twisted Alexander polynomials of degree `i ≥ 2` are exactly the units of
`R[t^{±1}]` (Friedl–Vidussi, Lemma 2.8 (2) and (3)). -/
theorem isGroupPolynomial_int_iff_isUnit_of_two_le {R V : Type} [CommRing R]
    [AddCommGroup V] [Module R V] (φ : Multiplicative ℤ →* Multiplicative ℤ)
    (ρ : Representation R (Multiplicative ℤ) V) (i : ℕ) (hi : 2 ≤ i) (Δ : R[T;T⁻¹]) :
    TwistedAlexanderB.IsGroupPolynomial φ ρ i Δ ↔ IsUnit Δ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have hz := groupHomology.isZero_of_two_le_int (Rep.of (coefficientRep φ ρ)) n
  have : Subsingleton (TwistedAlexanderB.groupModule φ ρ (n + 2)) :=
    ModuleCat.subsingleton_of_isZero hz
  exact Module.isOrder_iff_isUnit_of_subsingleton

/-- For the trivial group the twisted Alexander polynomials of positive degree are exactly the
units, for every representation. -/
theorem isGroupPolynomial_iff_isUnit_of_subsingleton {π R V : Type} [Group π]
    [Subsingleton π] [CommRing R] [AddCommGroup V] [Module R V] (φ : π →* Multiplicative ℤ)
    (ρ : Representation R π V) (i : ℕ) (hi : 1 ≤ i) (Δ : R[T;T⁻¹]) :
    TwistedAlexanderB.IsGroupPolynomial φ ρ i Δ ↔ IsUnit Δ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have hz := isZero_groupHomology_succ_of_subsingleton (Rep.of (coefficientRep φ ρ)) n
  have : Subsingleton (TwistedAlexanderB.groupModule φ ρ (n + 1)) :=
    ModuleCat.subsingleton_of_isZero hz
  exact Module.isOrder_iff_isUnit_of_subsingleton

/-! ### The 3-torus: degrees two and three -/

/-- **Degree two for the 3-torus.**  The group `ℤ³` is the fundamental group of the 3-torus, a
closed aspherical 3-manifold, so `b₃ = 1`. For the class `φ(a, b, c) = d a` with `d ≠ 0`, of
divisibility `|d|`, and the trivial representation over a domain `R`, the polynomial
`t^d - 1`, which is `1 - t^{div φ}` up to a unit, is a twisted Alexander polynomial of degree two
(Friedl–Vidussi, Lemma 2.8 (2)). -/
theorem isGroupPolynomial_int_cube_two {R : Type} [CommRing R] [IsDomain R] (d : ℤ)
    (hd : d ≠ 0) :
    TwistedAlexanderB.IsGroupPolynomial ((zpowGroupHom d).comp
        (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ × Multiplicative ℤ)))
      (Representation.trivial R (Multiplicative ℤ × Multiplicative ℤ × Multiplicative ℤ) R) 2
      (T d - 1) := by
  have hne : (1 - T d : R[T;T⁻¹]) ≠ 0 := fun h =>
    hd (T_injective (R := R) ((sub_eq_zero.1 h).symm.trans T_zero.symm))
  obtain ⟨⟨e⟩, -⟩ := homology_int_cube R d fun a ha => (mul_eq_zero.1 ha).resolve_left hne
  refine isGroupPolynomial_of_associated _ _ 2 (Δ := 1 - T d)
    ⟨-1, by rw [Units.val_neg, Units.val_one]; ring⟩ ?_
  rw [isGroupPolynomial_trivial_iff _ (Rep.of (weightRep (R := R) _))
    (fun g a => rfl) (LinearEquiv.refl _ _) 2]
  exact Module.IsOrderB.map_linearEquiv e.symm (Module.isOrder_quotient_span_singleton _)

/-- The twisted Alexander polynomials of degree two of the 3-torus group `ℤ³`, for the class
`φ(a, b, c) = d a` with `d ≠ 0` and the trivial representation over a domain, are the unit
multiples of `t^d - 1`. -/
theorem isGroupPolynomial_int_cube_two_iff {R : Type} [CommRing R] [IsDomain R]
    (d : ℤ) (hd : d ≠ 0) (Δ : R[T;T⁻¹]) :
    TwistedAlexanderB.IsGroupPolynomial ((zpowGroupHom d).comp
        (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ × Multiplicative ℤ)))
      (Representation.trivial R (Multiplicative ℤ × Multiplicative ℤ × Multiplicative ℤ) R) 2
      Δ ↔ Associated Δ (T d - 1) :=
  isGroupPolynomial_iff_associated _ _ 2
    (isGroupPolynomial_int_cube_two d hd) Δ

/-- In degree two the 3-torus group has a twisted Alexander polynomial that is not a unit: `1` is
not a twisted Alexander polynomial of degree two of `ℤ³` for the class `φ(a, b, c) = d a`,
`d ≠ 0`, and the trivial representation over `ℤ`. -/
theorem not_isGroupPolynomial_int_cube_two_one (d : ℤ) (hd : d ≠ 0) :
    ¬ TwistedAlexanderB.IsGroupPolynomial ((zpowGroupHom d).comp
        (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ × Multiplicative ℤ)))
      (Representation.trivial ℤ (Multiplicative ℤ × Multiplicative ℤ × Multiplicative ℤ) ℤ) 2
      1 := by
  rw [isGroupPolynomial_int_cube_two_iff d hd]
  intro h
  have hu : IsUnit (T d - 1 : ℤ[T;T⁻¹]) := h.isUnit_iff.1 isUnit_one
  have h0 : IsUnit (evalOne (T d - 1)) := hu.map evalOne
  rw [map_sub, evalOne_T, map_one, sub_self] at h0
  exact not_isUnit_zero h0

/-- **Degrees at least three for the 3-torus.**  For the 3-torus group `ℤ³`, the class
`φ(a, b, c) = d a` with `d ≠ 0` and the trivial representation over a domain, the twisted
Alexander polynomials of degree `i ≥ 3` are exactly the units (Friedl–Vidussi, Lemma 2.8 (3)). -/
theorem isGroupPolynomial_int_cube_iff_isUnit_of_three_le {R : Type} [CommRing R]
    [IsDomain R] (d : ℤ) (hd : d ≠ 0) (i : ℕ) (hi : 3 ≤ i) (Δ : R[T;T⁻¹]) :
    TwistedAlexanderB.IsGroupPolynomial ((zpowGroupHom d).comp
        (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ × Multiplicative ℤ)))
      (Representation.trivial R (Multiplicative ℤ × Multiplicative ℤ × Multiplicative ℤ) R) i
      Δ ↔ IsUnit Δ := by
  have hne : (1 - T d : R[T;T⁻¹]) ≠ 0 := fun h =>
    hd (T_injective (R := R) ((sub_eq_zero.1 h).symm.trans T_zero.symm))
  obtain ⟨-, hv⟩ := homology_int_cube R d fun a ha => (mul_eq_zero.1 ha).resolve_left hne
  rw [isGroupPolynomial_trivial_iff _ (Rep.of (weightRep (R := R) _))
    (fun g a => rfl) (LinearEquiv.refl _ _) i]
  have := hv i (by omega)
  exact Module.isOrder_iff_isUnit_of_subsingleton

/-- **The 3-torus, twisted.**  For `ℤ³`, the class `φ(a, b, c) = d a` and the surjection
`α(a, b, c) = a mod n` onto `ℤ/n`, the twisted Alexander polynomials for `R[ℤ/n]` are, in every
degree, the untwisted ones of `ℤ³` for the class `(a, b, c) ↦ n d a`: the kernel `nℤ × ℤ × ℤ` of
`α` is again `ℤ³`, and `φ` restricts to it as this class. -/
theorem isGroupPolynomial_int_cube_zmod_iff {R : Type} [CommRing R] (n : ℕ) [NeZero n]
    (d : ℤ) (i : ℕ) (Δ : R[T;T⁻¹]) :
    TwistedAlexanderB.IsGroupPolynomial ((zpowGroupHom d).comp
        (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ × Multiplicative ℤ)))
      ((Representation.leftRegular R (Multiplicative (ZMod n))).comp
        ((AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod n))).comp
          (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ × Multiplicative ℤ)))) i Δ ↔
      TwistedAlexanderB.IsGroupPolynomial ((zpowGroupHom ((n : ℤ) * d)).comp
          (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ × Multiplicative ℤ)))
        (Representation.trivial R (Multiplicative ℤ × Multiplicative ℤ × Multiplicative ℤ) R)
        i Δ := by
  have hα : Function.Surjective ((AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod n))).comp
      (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ × Multiplicative ℤ))) := by
    intro y
    obtain ⟨m, hm⟩ := ZMod.intCast_surjective (Multiplicative.toAdd y)
    exact ⟨(Multiplicative.ofAdd m, 1), by simp [hm]⟩
  rw [isGroupPolynomial_leftRegular_iff_ker _ _ hα i,
    ← isGroupPolynomial_congr
      (Representation.trivial R (Multiplicative ℤ × Multiplicative ℤ × Multiplicative ℤ) R)
      (intCubeKerEquiv n) (LinearEquiv.refl R R) _ (Representation.trivial R _ R)
      (fun g v => rfl) i]
  have hφ : (((zpowGroupHom d).comp
      (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ × Multiplicative ℤ))).comp
      (Subgroup.subtype _)).comp (intCubeKerEquiv n).toMonoidHom
      = (zpowGroupHom ((n : ℤ) * d)).comp
        (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ × Multiplicative ℤ)) := by
    ext x
    change (((intCubeKerEquiv n x : Multiplicative ℤ × Multiplicative ℤ × Multiplicative ℤ).1)
      ^ d).toAdd = (x.1 ^ ((n : ℤ) * d)).toAdd
    rw [coe_intCubeKerEquiv_apply, zpow_mul]
  rw [hφ]

/-- **Degree two for the 3-torus, twisted.**  For `ℤ³`, the class `φ(a, b, c) = d a` with
`d ≠ 0` and the surjection `α(a, b, c) = a mod n` onto `ℤ/n`, the polynomial `t^{n d} - 1` is a
twisted Alexander polynomial of degree two over every domain: the divisibility of `φ` on the
kernel of `α` is `n |d|`, and `b₃ = 1` (Friedl–Vidussi, Lemma 2.8 (2)). -/
theorem isGroupPolynomial_int_cube_zmod_two {R : Type} [CommRing R] [IsDomain R]
    (n : ℕ) [NeZero n] (d : ℤ) (hd : d ≠ 0) :
    TwistedAlexanderB.IsGroupPolynomial ((zpowGroupHom d).comp
        (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ × Multiplicative ℤ)))
      ((Representation.leftRegular R (Multiplicative (ZMod n))).comp
        ((AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod n))).comp
          (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ × Multiplicative ℤ)))) 2
      (T (n * d) - 1) :=
  (isGroupPolynomial_int_cube_zmod_iff n d 2 _).2
    (isGroupPolynomial_int_cube_two _
      (mul_ne_zero (Int.natCast_ne_zero.2 (NeZero.ne n)) hd))

/-- **Degrees at least three for the 3-torus, twisted.**  For `ℤ³`, the class
`φ(a, b, c) = d a` with `d ≠ 0` and the surjection `α(a, b, c) = a mod n` onto `ℤ/n`, the twisted
Alexander polynomials of degree `i ≥ 3` over a domain are exactly the units (Friedl–Vidussi,
Lemma 2.8 (3)). -/
theorem isGroupPolynomial_int_cube_zmod_iff_isUnit_of_three_le {R : Type} [CommRing R]
    [IsDomain R] (n : ℕ) [NeZero n] (d : ℤ) (hd : d ≠ 0) (i : ℕ) (hi : 3 ≤ i) (Δ : R[T;T⁻¹]) :
    TwistedAlexanderB.IsGroupPolynomial ((zpowGroupHom d).comp
        (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ × Multiplicative ℤ)))
      ((Representation.leftRegular R (Multiplicative (ZMod n))).comp
        ((AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod n))).comp
          (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ × Multiplicative ℤ)))) i Δ ↔
      IsUnit Δ :=
  (isGroupPolynomial_int_cube_zmod_iff n d i Δ).trans
    (isGroupPolynomial_int_cube_iff_isUnit_of_three_le _
      (mul_ne_zero (Int.natCast_ne_zero.2 (NeZero.ne n)) hd) i hi Δ)

/-! ### The cosets of a subgroup that need not be normal -/

/-- A subgroup of index three that is not normal. For the trefoil group
`⟨a, b | a b a = b a b⟩` and the homomorphism `α` to the permutations of three points with
`α(a) = (1 2)` and `α(b) = (0 1)`, the subgroup `π̃` of the elements whose permutation fixes the
point `0` is not normal. -/
theorem not_normal_comap_stabilizer_trefoil
    (α : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →*
        Equiv.Perm (Fin 3))
    (hα₀ : α (PresentedGroup.of 0) = Equiv.swap 1 2)
    (hα₁ : α (PresentedGroup.of 1) = Equiv.swap 0 1) :
    ¬ ((MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)).comap α).Normal := by
  have h0 : PresentedGroup.of 0 ∈
      (MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)).comap α := by
    rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, hα₀]
    decide
  intro h
  have h1 := h.conj_mem _ h0 (PresentedGroup.of 1)
  rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, map_mul, map_mul, map_inv, hα₀,
    hα₁] at h1
  revert h1
  decide

/-- The cosets of that subgroup. For the trefoil group `⟨a, b | a b a = b a b⟩`, the class `φ`
with `φ(a) = φ(b) = 1` and a homomorphism `α` to the permutations of three points with
`α(a) = (1 2)`, let `π̃` be the subgroup of the elements whose permutation fixes the point `0`.
The twisted Alexander polynomial of degree zero for `ℤ[π/π̃]` is `t - 1`. -/
theorem isGroupPolynomial_zero_trefoil_stabilizer
    (φ : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →* Multiplicative ℤ)
    (hφ : ∀ i, φ (PresentedGroup.of i) = Multiplicative.ofAdd 1)
    (α : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →*
        Equiv.Perm (Fin 3))
    (hα₀ : α (PresentedGroup.of 0) = Equiv.swap 1 2) :
    TwistedAlexanderB.IsGroupPolynomial φ
      (Representation.ofMulAction ℤ _
        (_ ⧸ (MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)).comap α)) 0 (T 1 - 1) := by
  have h0 : PresentedGroup.of 0 ∈
      (MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)).comap α := by
    rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, hα₀]
    decide
  exact isGroupPolynomial_zero_ofMulAction_quotient (fun h _ => one_dvd _)
    ⟨PresentedGroup.of 0, h0, by rw [hφ, toAdd_ofAdd]⟩

/-- The subgroup matters, not its normal core: for the same `φ` and `α`, which is onto, the
regular representation of the group of permutations of three points composed with `α` has the
twisted Alexander polynomial `t² - 1` of degree zero, and `t - 1`, the value for the cosets of
the subgroup that fixes a point, is not one. -/
theorem isGroupPolynomial_zero_trefoil_perm
    (φ : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →* Multiplicative ℤ)
    (hφ : ∀ i, φ (PresentedGroup.of i) = Multiplicative.ofAdd 1)
    (α : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →*
        Equiv.Perm (Fin 3))
    (hα₀ : α (PresentedGroup.of 0) = Equiv.swap 1 2)
    (hα₁ : α (PresentedGroup.of 1) = Equiv.swap 0 1) :
    Function.Surjective α ∧
      TwistedAlexanderB.IsGroupPolynomial φ
        ((Representation.leftRegular ℤ (Equiv.Perm (Fin 3))).comp α) 0 (T 2 - 1) ∧
      ¬ TwistedAlexanderB.IsGroupPolynomial φ
        ((Representation.leftRegular ℤ (Equiv.Perm (Fin 3))).comp α) 0 (T 1 - 1) := by
  have hsurj : Function.Surjective α := by
    have hall : ∀ σ : Equiv.Perm (Fin 3), σ = 1 ∨ σ = Equiv.swap 1 2 ∨ σ = Equiv.swap 0 1 ∨
        σ = Equiv.swap 1 2 * Equiv.swap 0 1 ∨ σ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨
        σ = Equiv.swap 1 2 * Equiv.swap 0 1 * Equiv.swap 1 2 := by
      decide
    intro σ
    rcases hall σ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, map_one α⟩
    · exact ⟨PresentedGroup.of 0, hα₀⟩
    · exact ⟨PresentedGroup.of 1, hα₁⟩
    · exact ⟨PresentedGroup.of 0 * PresentedGroup.of 1, by rw [map_mul, hα₀, hα₁]⟩
    · exact ⟨PresentedGroup.of 1 * PresentedGroup.of 0, by rw [map_mul, hα₀, hα₁]⟩
    · exact ⟨PresentedGroup.of 0 * PresentedGroup.of 1 * PresentedGroup.of 0, by
        rw [map_mul, map_mul, hα₀, hα₁]⟩
  have hdiv : (φ.comp α.ker.subtype).divisibility = 2 := by
    have hsign : Equiv.Perm.sign.comp α = (zpowersHom ℤˣ (-1)).comp φ := by
      have hsw : ∀ i : Fin 2, Equiv.Perm.sign (α (PresentedGroup.of i)) = -1 := by
        rw [Fin.forall_fin_two, hα₀, hα₁]
        exact ⟨by decide, by decide⟩
      refine PresentedGroup.ext fun i => ?_
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hφ, hsw]
      decide
    rw [MonoidHom.divisibility_eq_iff]
    constructor
    · rintro ⟨x, hx⟩
      have h1 : α x = 1 := hx
      have h2 := DFunLike.congr_fun hsign x
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, h1, map_one, zpowersHom_apply,
        neg_one_zpow_eq_ite] at h2
      have h3 : Even (Multiplicative.toAdd (φ x)) := by
        by_contra hne
        rw [if_neg hne] at h2
        exact absurd h2 (by decide)
      exact even_iff_two_dvd.mp h3
    · intro m hm
      have hmem : (PresentedGroup.of 0 * PresentedGroup.of 0 : PresentedGroup _) ∈ α.ker := by
        rw [MonoidHom.mem_ker, map_mul, hα₀, Equiv.swap_mul_self]
      have h := hm ⟨_, hmem⟩
      have h3 : intVal (φ.comp α.ker.subtype) ⟨_, hmem⟩ = 2 := by
        simp [intVal, hφ]
      rw [h3] at h
      exact_mod_cast h
  have h := isGroupPolynomial_zero (R := ℤ) φ α hsurj
  rw [hdiv] at h
  refine ⟨hsurj, h, fun h' => ?_⟩
  obtain ⟨c, hc⟩ := (Module.IsOrderB.dvd_dvd h h').1
  have h1 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)) hc
  simp [LaurentPolynomial.eval₂_T] at h1
/-- The twisted Alexander module of degree one of the Baumslag–Solitar group
`⟨a, s | s a s⁻¹ = a²⟩`, for the class with `φ(a) = 0` and `φ(s) = 1` and the trivial
representation, is `ℤ[t^{±1}] / (t⁻¹ - 2)`. -/
noncomputable def baumslagSolitarModuleEquiv
    (φ : PresentedGroup ({FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 0)⁻¹} : Set (FreeGroup (Fin 2))) →* Multiplicative ℤ)
    (h0 : φ (PresentedGroup.of 0) = 1) (h1 : φ (PresentedGroup.of 1) = Multiplicative.ofAdd 1) :
    (ℤ[T;T⁻¹] ⧸ Ideal.span {(T (-1) - 2 : ℤ[T;T⁻¹])}) ≃ₗ[ℤ[T;T⁻¹]]
      TwistedAlexanderB.regularModule φ (1 : _ →* Unit) :=
  FoxHomology.baumslagSolitarQuotientEquivH1 (Rep.of (regularRep ℤ φ (1 : _ →* Unit)))
    PresentedGroup.of (FoxHomology.lift_of_surjective _) (FoxHomology.ker_lift_of _)
    (t := T 1) (s := T (-1)) (by rw [← T_add]; simp)
    (fun a => by
      change regularRep ℤ φ (1 : _ →* Unit) (PresentedGroup.of 0) a = _
      rw [regularRep_of_mem_ker _ _ _ rfl, h0, toAdd_one, T_zero, one_smul])
    (fun a => by
      change regularRep ℤ φ (1 : _ →* Unit) (PresentedGroup.of 1) a = _
      rw [regularRep_of_mem_ker _ _ _ rfl, h1, toAdd_ofAdd])
    (fun a ha => by
      refine eq_zero_of_apply_mul_eq_T_mul a (1 : Unit) (n := -1) (by norm_num) fun b => ?_
      have h := congrArg (fun f : Unit →₀ ℤ[T;T⁻¹] => f b) ha
      simpa using h.symm)
    (Finsupp.uniqueLinearEquiv ℤ[T;T⁻¹] ℤ[T;T⁻¹] ())

/-- **A value that is not symmetric in `t` and `t⁻¹`.**  For the Baumslag–Solitar group
`⟨a, s | s a s⁻¹ = a²⟩`, the class with `φ(a) = 0` and `φ(s) = 1` and the trivial representation,
`2 t - 1` is a twisted Alexander polynomial: the kernel of `φ` has abelianisation `ℤ[1/2]`, on
which `t` acts through conjugation by `s⁻¹`, that is, as division by `2`. -/
theorem isGroupPolynomial_baumslagSolitar
    (φ : PresentedGroup ({FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 0)⁻¹} : Set (FreeGroup (Fin 2))) →* Multiplicative ℤ)
    (h0 : φ (PresentedGroup.of 0) = 1) (h1 : φ (PresentedGroup.of 1) = Multiplicative.ofAdd 1) :
    TwistedAlexanderB.IsGroupPolynomial φ (Representation.trivial ℤ _ ℤ) 1 (2 * T 1 - 1) := by
  rw [isGroupPolynomial_trivial_iff φ (Rep.of (regularRep ℤ φ (1 : _ →* Unit)))
    (fun g a => regularRep_of_mem_ker φ 1 g rfl a)
    (Finsupp.uniqueLinearEquiv ℤ[T;T⁻¹] ℤ[T;T⁻¹] ()) 1]
  have h := Module.IsOrderB.map_linearEquiv (baumslagSolitarModuleEquiv φ h0 h1)
    (Module.isOrder_quotient_span_singleton (T (-1) - 2 : ℤ[T;T⁻¹]))
  refine Module.IsOrderB.of_associated h ⟨(isUnit_T (R := ℤ) 1).neg.unit, ?_⟩
  simp only [IsUnit.unit_spec]
  rw [mul_neg, sub_mul, ← T_add]
  norm_num

/-- The twisted Alexander polynomials of the Baumslag–Solitar group `⟨a, s | s a s⁻¹ = a²⟩`, for
the class with `φ(a) = 0` and `φ(s) = 1` and the trivial representation, are the unit multiples
of `2 t - 1`. -/
theorem isGroupPolynomial_baumslagSolitar_iff
    (φ : PresentedGroup ({FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 0)⁻¹} : Set (FreeGroup (Fin 2))) →* Multiplicative ℤ)
    (h0 : φ (PresentedGroup.of 0) = 1) (h1 : φ (PresentedGroup.of 1) = Multiplicative.ofAdd 1)
    (Δ : ℤ[T;T⁻¹]) :
    TwistedAlexanderB.IsGroupPolynomial φ (Representation.trivial ℤ _ ℤ) 1 Δ ↔
      Associated Δ (2 * T 1 - 1) :=
  isGroupPolynomial_iff_associated _ _ _
    (isGroupPolynomial_baumslagSolitar φ h0 h1) Δ

/-- The direction of the variable matters: the image `t - 2` of `2 t - 1` under `t ↦ t⁻¹`, up to
a unit, is not a twisted Alexander polynomial of the Baumslag–Solitar group. -/
theorem not_isGroupPolynomial_baumslagSolitar_reversed
    (φ : PresentedGroup ({FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 0)⁻¹} : Set (FreeGroup (Fin 2))) →* Multiplicative ℤ)
    (h0 : φ (PresentedGroup.of 0) = 1) (h1 : φ (PresentedGroup.of 1) = Multiplicative.ofAdd 1) :
    ¬ TwistedAlexanderB.IsGroupPolynomial φ (Representation.trivial ℤ _ ℤ) 1 (T 1 - 2) := by
  rw [isGroupPolynomial_baumslagSolitar_iff φ h0 h1]
  exact not_associated_T_one_sub_two

/-- The degree as a rank (Lemma 2.9) on the Baumslag–Solitar group `⟨a, s | s a s⁻¹ = a²⟩`: its
twisted Alexander module of degree one, the abelianisation `ℤ[1/2]` of the kernel of `φ`, is an
abelian group of rank `1`, the degree of `2 t - 1`. -/
theorem finrank_module_baumslagSolitar
    (φ : PresentedGroup ({FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 0)⁻¹} : Set (FreeGroup (Fin 2))) →* Multiplicative ℤ)
    (h0 : φ (PresentedGroup.of 0) = 1) (h1 : φ (PresentedGroup.of 1) = Multiplicative.ofAdd 1) :
    Module.finrank ℤ (TwistedAlexanderB.groupModule φ (Representation.trivial ℤ _ ℤ) 1) = 1 := by
  have hc : ∀ n : ℤ, (2 * T 1 - 1 : ℤ[T;T⁻¹]).coeff n =
      if n = 1 then 2 else if n = 0 then -1 else 0 := by
    intro n
    have h2 : (2 * T 1 - 1 : ℤ[T;T⁻¹]) = C 2 * T 1 - C 1 * T 0 := by
      rw [T_zero, mul_one, map_one, map_ofNat]
    rw [h2, AddMonoidAlgebra.coeff_sub, ← single_eq_C_mul_T, ← single_eq_C_mul_T]
    change (Finsupp.single (1 : ℤ) (2 : ℤ)) n - (Finsupp.single (0 : ℤ) (1 : ℤ)) n = _
    rw [Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have hb : (2 * T 1 - 1 : ℤ[T;T⁻¹]).breadth = 1 := by
    rw [LaurentPolynomial.breadth_eq_of_coeff (r := 0) (s := 1) (by rw [hc]; decide)
      (by rw [hc]; decide) fun n hn => ?_]
    · rfl
    · rw [hc] at hn
      split_ifs at hn <;> omega
  have hne : (2 * T 1 - 1 : ℤ[T;T⁻¹]) ≠ 0 := fun h => by
    rw [h, LaurentPolynomial.breadth_zero] at hb
    exact absurd hb (by decide)
  have h := (breadth_eq_finrank_module_of_isGroupPolynomial φ _ 1
    (isGroupPolynomial_baumslagSolitar φ h0 h1) hne).2
  rw [hb] at h
  exact_mod_cast h.symm

/-- The covering formula in the form of Friedl–Vidussi, Lemma 2.8: for subgroups
`π̃ ⊂ π' ⊂ π`, the twisted Alexander polynomials of `(π, φ)` for `R[π/π̃]` are, in every degree,
those of `π'` with the restriction of `φ` for `R[π'/π̃]`. -/
theorem isGroupPolynomial_ofMulAction_iff_of_le {R : Type} [CommRing R]
    (H K : Subgroup π) (hHK : H ≤ K) (i : ℕ) (Δ : R[T;T⁻¹]) :
    TwistedAlexanderB.IsGroupPolynomial φ (Representation.ofMulAction R π (π ⧸ H)) i Δ ↔
      TwistedAlexanderB.IsGroupPolynomial (φ.comp K.subtype)
        (Representation.ofMulAction R K (K ⧸ H.subgroupOf K)) i Δ := by
  rw [isGroupPolynomial_ofMulAction_iff_subgroup,
    isGroupPolynomial_ofMulAction_iff_subgroup]
  have h := isGroupPolynomial_congr (Representation.trivial R (H.subgroupOf K) R)
    (Subgroup.subgroupOfEquivOfLe hHK) (LinearEquiv.refl R R) (φ.comp H.subtype)
    (Representation.trivial R H R) (fun g v => rfl) i Δ
  exact h.symm

/-! ### Direct sums -/

/-- **Direct sums.**  Over a unique factorisation domain `R`, the product of twisted Alexander
polynomials of two representations of `π` is a twisted Alexander polynomial of their direct sum,
in every degree: the twisted Alexander module of `ρ ⊕ σ` is the direct sum of those of `ρ` and
of `σ`. -/
theorem isGroupPolynomial_prod {R V W : Type} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (ρ : Representation R π V) (σ : Representation R π W) (i : ℕ) {Δ Δ' : R[T;T⁻¹]}
    (h : TwistedAlexanderB.IsGroupPolynomial φ ρ i Δ) (h' : TwistedAlexanderB.IsGroupPolynomial φ σ i Δ') :
    TwistedAlexanderB.IsGroupPolynomial φ (ρ.prod σ) i (Δ * Δ') := by
  have := LaurentPolynomial.uniqueFactorizationMonoid R
  exact isGroupPolynomial_prod_of_isGCDMonoid φ ρ σ i h h'

/-- **A homomorphism that is not surjective.**  Let `α : π → G` have its image in a subgroup `H`
of `G` of finite index `k`, and let `R` be a unique factorisation domain. As a representation of
`π`, the group ring `R[G]` is the direct sum of `k` copies of `R[H]`, one for each right coset of
`H`; so the `k`-th power of a twisted Alexander polynomial of `α`, regarded as a homomorphism to
`H`, is a twisted Alexander polynomial of `α`, in every degree. -/
theorem isGroupPolynomial_leftRegular_pow_index {R : Type} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] (H : Subgroup G) [H.FiniteIndex] (hH : ∀ g, α g ∈ H) (i : ℕ)
    {Δ : R[T;T⁻¹]}
    (h : TwistedAlexanderB.IsGroupPolynomial φ
      ((Representation.leftRegular R H).comp (α.codRestrict H hH)) i Δ) :
    TwistedAlexanderB.IsGroupPolynomial φ ((Representation.leftRegular R G).comp α) i (Δ ^ H.index) := by
  have := LaurentPolynomial.uniqueFactorizationMonoid R
  rw [isGroupPolynomial_leftRegular_iff φ _ (regularRep R φ _)
    (fun g h p => regularRep_single R φ _ g h p)] at h ⊢
  exact isOrder_regularRep_pow_index H φ α hH i h

/-- **The trivial homomorphism to a finite group.**  For the trivial homomorphism of `π` to a
group `G` with `n` elements, the group ring `R[G]` is the direct sum of `n` copies of the trivial
representation on `R`, and the `n`-th power of an untwisted Alexander polynomial of `(π, φ)` is a
twisted Alexander polynomial for `R[G]`, in every degree. -/
theorem isGroupPolynomial_leftRegular_one_pow_card {R : Type} [CommRing R]
    [IsDomain R] [UniqueFactorizationMonoid R] [Finite G] (i : ℕ) {Δ : R[T;T⁻¹]}
    (h : TwistedAlexanderB.IsGroupPolynomial φ (Representation.trivial R π R) i Δ) :
    TwistedAlexanderB.IsGroupPolynomial φ ((Representation.leftRegular R G).comp (1 : π →* G)) i
      (Δ ^ Nat.card G) := by
  have h1 : ∀ g : π, (1 : π →* G) g ∈ (⊥ : Subgroup G) := fun g => Subgroup.mem_bot.2 rfl
  rw [← Subgroup.index_bot]
  refine isGroupPolynomial_leftRegular_pow_index φ (1 : π →* G) ⊥ h1 i ?_
  rw [isGroupPolynomial_leftRegular_iff φ _ (regularRep R φ _)
    (fun g h p => regularRep_single R φ _ g h p)]
  rwa [isGroupPolynomial_trivial_iff φ
    (Rep.of (regularRep R φ ((1 : π →* G).codRestrict ⊥ h1)))
    (fun g a => regularRep_of_mem_ker φ _ g (Subsingleton.elim _ _) a)
    (Finsupp.uniqueLinearEquiv R[T;T⁻¹] R[T;T⁻¹] (1 : (⊥ : Subgroup G)))] at h

/-- For the trefoil group `⟨a, b | a b a = b a b⟩` with the class that sends both generators to
`1` and the trivial homomorphism to the group with two elements, the twisted Alexander polynomial
of degree one is the square `(t² - t + 1)²` of the Alexander polynomial of the trefoil knot. -/
theorem isGroupPolynomial_trefoil_one_zmodTwo
    (φ : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →* Multiplicative ℤ)
    (hφ : ∀ i, φ (PresentedGroup.of i) = Multiplicative.ofAdd 1) :
    TwistedAlexanderB.IsGroupPolynomial φ
      ((Representation.leftRegular ℤ (Multiplicative (ZMod 2))).comp 1) 1
      ((T 2 - T 1 + 1) ^ 2) := by
  have h := isGroupPolynomial_leftRegular_one_pow_card φ
    (G := Multiplicative (ZMod 2)) 1 (isGroupPolynomial_trefoil φ hφ)
  rwa [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card] at h

/-- **The degree formula needs a surjective homomorphism.**  For the trefoil group with the class
that sends both generators to `1` and the trivial homomorphism `α` to the group with two
elements, every twisted Alexander polynomial of degree one has breadth `4`. The trefoil knot is
fibred of genus one, so `‖φ‖_T = 1`, and `b₃ = 0`, `div φ_α = 1`: the value
`|G| ‖φ‖_T + (1 + b₃) div φ_α` of the fibred case, which is the breadth for every surjective `α`,
would be `3` here. -/
theorem breadth_trefoil_one_zmodTwo
    (φ : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →* Multiplicative ℤ)
    (hφ : ∀ i, φ (PresentedGroup.of i) = Multiplicative.ofAdd 1) {Δ : ℤ[T;T⁻¹]}
    (h : TwistedAlexanderB.IsGroupPolynomial φ
      ((Representation.leftRegular ℤ (Multiplicative (ZMod 2))).comp 1) 1 Δ) :
    Δ.breadth = 4 := by
  rw [breadth_eq_of_isGroupPolynomial φ _ 1 h
    (isGroupPolynomial_trefoil_one_zmodTwo φ hφ)]
  have e : ((T 2 - T 1 + 1 : ℤ[T;T⁻¹]) ^ 2)
      = T 4 - (T 3 + T 3) + (T 2 + T 2 + T 2) - (T 1 + T 1) + T 0 := by
    have h2 : (T 2 : ℤ[T;T⁻¹]) = T 1 ^ 2 := by rw [T_pow]; norm_num
    have h3 : (T 3 : ℤ[T;T⁻¹]) = T 1 ^ 3 := by rw [T_pow]; norm_num
    have h4 : (T 4 : ℤ[T;T⁻¹]) = T 1 ^ 4 := by rw [T_pow]; norm_num
    rw [h2, h3, h4, T_zero]
    ring
  have hc : ∀ n : ℤ, ((T 2 - T 1 + 1 : ℤ[T;T⁻¹]) ^ 2).coeff n =
      if n = 4 then 1 else if n = 3 then -2 else if n = 2 then 3 else if n = 1 then -2
      else if n = 0 then 1 else 0 := by
    intro n
    rw [e]
    simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.add_apply,
      Finsupp.sub_apply, T_apply]
    split_ifs <;> omega
  have hb := LaurentPolynomial.breadth_eq_of_coeff (f := ((T 2 - T 1 + 1 : ℤ[T;T⁻¹]) ^ 2))
    (r := 0) (s := 4) (by rw [hc]; norm_num) (by rw [hc]; norm_num)
    (fun n hn => by rw [hc] at hn; split_ifs at hn <;> omega)
  simpa using hb

/-! ### The examples with nothing assumed -/

/-- The example of the trefoil knot with nothing assumed: the trefoil group
`⟨a, b | a b a = b a b⟩` has a class `φ` that sends both generators to `1`, and its twisted
Alexander polynomial of degree one for the trivial representation is `t² - t + 1`. -/
theorem exists_isGroupPolynomial_trefoil :
    ∃ φ : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →* Multiplicative ℤ,
      (∀ i, φ (PresentedGroup.of i) = Multiplicative.ofAdd 1) ∧
      TwistedAlexanderB.IsGroupPolynomial φ (Representation.trivial ℤ _ ℤ) 1 (T 2 - T 1 + 1) :=
  ⟨FoxHomology.trefoilClass, FoxHomology.trefoilClass_of,
    isGroupPolynomial_trefoil _ FoxHomology.trefoilClass_of⟩

/-- The twisted example of the trefoil knot with nothing assumed: the trefoil group has a class
`φ` that sends both generators to `1` and a homomorphism `α` onto the group with two elements
that sends both generators to the non-trivial element, and the twisted Alexander polynomial of
degree one for the regular representation through `α` is `t⁴ + t² + 1`. -/
theorem exists_isGroupPolynomial_trefoil_zmodTwo :
    ∃ (φ : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →* Multiplicative ℤ)
      (α : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →*
        Multiplicative (ZMod 2)),
      (∀ i, φ (PresentedGroup.of i) = Multiplicative.ofAdd 1) ∧ Function.Surjective α ∧
      (∀ i, α (PresentedGroup.of i) = Multiplicative.ofAdd 1) ∧
      TwistedAlexanderB.IsGroupPolynomial φ ((Representation.leftRegular ℤ _).comp α) 1
        (T 4 + T 2 + 1) :=
  ⟨FoxHomology.trefoilClass, FoxHomology.trefoilModTwo, FoxHomology.trefoilClass_of,
    FoxHomology.trefoilModTwo_surjective, FoxHomology.trefoilModTwo_of,
    isGroupPolynomial_trefoil_zmodTwo _ FoxHomology.trefoilClass_of _
      FoxHomology.trefoilModTwo_of⟩

/-- The example of the permutations of three points with nothing assumed: the trefoil group has
a class `φ` that sends both generators to `1` and a homomorphism `α` to the permutations of three
points with `α(a) = (1 2)` and `α(b) = (0 1)`, and the twisted Alexander polynomial of degree
zero for the regular representation through `α` is `t² - 1`. -/
theorem exists_isGroupPolynomial_zero_trefoil_perm :
    ∃ (φ : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →* Multiplicative ℤ)
      (α : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →*
        Equiv.Perm (Fin 3)),
      (∀ i, φ (PresentedGroup.of i) = Multiplicative.ofAdd 1) ∧
      α (PresentedGroup.of 0) = Equiv.swap 1 2 ∧ α (PresentedGroup.of 1) = Equiv.swap 0 1 ∧
      TwistedAlexanderB.IsGroupPolynomial φ
        ((Representation.leftRegular ℤ (Equiv.Perm (Fin 3))).comp α) 0 (T 2 - 1) := by
  have hα : ∃ α : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 *
      (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →*
        Equiv.Perm (Fin 3),
      α (PresentedGroup.of 0) = Equiv.swap 1 2 ∧ α (PresentedGroup.of 1) = Equiv.swap 0 1 := by
    refine ⟨PresentedGroup.toGroup (f := ![Equiv.swap 1 2, Equiv.swap 0 1]) ?_, ?_, ?_⟩
    · intro r hr
      rw [Set.mem_singleton_iff] at hr
      subst hr
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      decide
    · simp
    · simp
  obtain ⟨α, h0, h1⟩ := hα
  exact ⟨FoxHomology.trefoilClass, α, FoxHomology.trefoilClass_of, h0, h1,
    (isGroupPolynomial_zero_trefoil_perm _ FoxHomology.trefoilClass_of α h0 h1).2.1⟩

/-- The example of the knot `5_2` with nothing assumed: its group has a class `φ` that sends
both generators to `1`, and its twisted Alexander polynomial of degree one for the trivial
representation is `2 t² - 3 t + 2`. -/
theorem exists_isGroupPolynomial_fiveTwo :
    ∃ φ : PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ *
      (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))) →* Multiplicative ℤ,
      (∀ i, φ (PresentedGroup.of i) = Multiplicative.ofAdd 1) ∧
      TwistedAlexanderB.IsGroupPolynomial φ (Representation.trivial ℤ _ ℤ) 1
        (C 2 * T 2 - C 3 * T 1 + C 2) :=
  ⟨FoxHomology.fiveTwoClass, FoxHomology.fiveTwoClass_of,
    isGroupPolynomial_fiveTwo _ FoxHomology.fiveTwoClass_of⟩

/-- The example of the Baumslag–Solitar group `⟨a, s | s a s⁻¹ = a²⟩` with nothing assumed: it
has a class `φ` with `φ(a) = 0` and `φ(s) = 1`, and its twisted Alexander polynomial of degree
one for the trivial representation is `2 t - 1`. -/
theorem exists_isGroupPolynomial_baumslagSolitar :
    ∃ φ : PresentedGroup ({FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 0)⁻¹} : Set (FreeGroup (Fin 2))) →* Multiplicative ℤ,
      φ (PresentedGroup.of 0) = 1 ∧ φ (PresentedGroup.of 1) = Multiplicative.ofAdd 1 ∧
      TwistedAlexanderB.IsGroupPolynomial φ (Representation.trivial ℤ _ ℤ) 1 (2 * T 1 - 1) :=
  ⟨FoxHomology.baumslagSolitarClass, FoxHomology.baumslagSolitarClass_of_zero,
    FoxHomology.baumslagSolitarClass_of_one,
    isGroupPolynomial_baumslagSolitar _ FoxHomology.baumslagSolitarClass_of_zero
      FoxHomology.baumslagSolitarClass_of_one⟩

/-! ### The notion on a space -/

/-- **The notion on a space: the finite covering.**  Let `q : Y → X` be a covering map, `y` a
point of `Y`, and `α` a homomorphism of the fundamental group of `X` at `q y` onto a group `G`
whose kernel is the image of the fundamental group of `Y`. Then the twisted Alexander
polynomials of the fundamental group of `X` for the representation on `R[G]` through `α` are, in
every degree, the untwisted ones of the fundamental group of `Y` with the class pulled back along
`q`: `Δ^α_{N,φ}` is the Alexander polynomial of the covering of `N` that belongs to `α`. -/
theorem isGroupPolynomial_leftRegular_iff_covering {X Y G R : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [Group G] [CommRing R] {q : Y → X}
    (hq : IsCoveringMap q) (y : Y) (φ : FundamentalGroup X (q y) →* Multiplicative ℤ)
    (α : FundamentalGroup X (q y) →* G) (hα : Function.Surjective α)
    (hker : (FundamentalGroup.map ⟨q, hq.continuous⟩ y).range = α.ker) (i : ℕ)
    (Δ : R[T;T⁻¹]) :
    TwistedAlexanderB.IsGroupPolynomial φ ((Representation.leftRegular R G).comp α) i Δ ↔
      TwistedAlexanderB.IsGroupPolynomial (φ.comp (FundamentalGroup.map ⟨q, hq.continuous⟩ y))
        (Representation.trivial R (FundamentalGroup Y y) R) i Δ := by
  rw [isGroupPolynomial_leftRegular_iff_ker φ α hα i Δ]
  have hinj : Function.Injective (FundamentalGroup.map ⟨q, hq.continuous⟩ y) :=
    hq.injective_path_homotopic_map y y
  exact (isGroupPolynomial_congr (Representation.trivial R (FundamentalGroup Y y) R)
    ((MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hker)) (LinearEquiv.refl R R)
    (φ.comp α.ker.subtype) (Representation.trivial R α.ker R) (fun g v => rfl) i Δ).symm

/-- **The notion on a space: the homology of the infinite cyclic covering.**  Let `p : E → X` be
a covering map that is the quotient by an action of the group of integers on a path connected
space `E`, let `e` be a point of `E`, and let `μ` be the monodromy character of the fundamental
group of `X` at `p e`, which sends a loop whose lift starting at `e` ends at `k +ᵥ e` to `k`.
The homology of degree one of the fundamental group with coefficients in `ℤ[t^{±1}]`, on which
`g` acts as `t^{μ(g)}`, is isomorphic to the first singular homology of `E` with integer
coefficients, by an isomorphism of abelian groups under which multiplication by `t` is the map
induced by the deck transformation `y ↦ 1 +ᵥ y`. -/
theorem exists_addEquiv_singularHomology_covering {E X : Type} [TopologicalSpace E]
    [TopologicalSpace X] [AddAction ℤ E] {p : E → X} (hp : IsAddQuotientCoveringMap p ℤ)
    [PathConnectedSpace E] (e : E) :
    ∃ Φ : TwistedAlexanderB.groupModule (Hurewicz.monodromyInt hp e)
          (Representation.trivial ℤ (FundamentalGroup X (p e)) ℤ) 1 ≃+
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj
          (ModuleCat.of ℤ ℤ)).obj (TopCat.of E)),
      ∀ m, Φ ((T 1 : ℤ[T;T⁻¹]) • m) =
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj
          (ModuleCat.of ℤ ℤ)).map
            (TopCat.ofHom ⟨fun y : E => (1 : ℤ) +ᵥ y, hp.continuous_const_vadd 1⟩)).hom
          (Φ m) := by
  obtain ⟨Φ, hΦ⟩ := Alexander.exists_addEquiv_homology_vadd hp e
  have hψ := Hurewicz.monodromyInt_surjective hp e
  have hA : ∀ (g : FundamentalGroup X (p e))
      (a : Rep.of (coefficientRep (Hurewicz.monodromyInt hp e)
        (Representation.trivial ℤ (FundamentalGroup X (p e)) ℤ))),
      (Rep.of (coefficientRep (Hurewicz.monodromyInt hp e)
        (Representation.trivial ℤ (FundamentalGroup X (p e)) ℤ))).ρ g a
        = (T ((Hurewicz.monodromyInt hp e g).toAdd) : ℤ[T;T⁻¹]) • a :=
    fun g a => coefficientRep_trivial_apply _ g a
  let f := Alexander.moduleAddEquivH1 _ hψ _ hA
    (TensorProduct.AlgebraTensorModule.rid ℤ ℤ[T;T⁻¹] ℤ[T;T⁻¹])
  -- `f` and the passage from the class `μ` to `μ⁻¹` both invert `t`
  let u := Alexander.Module.addEquivOfKerEq (Hurewicz.monodromyInt hp e) hψ
    (Alexander.surjective_inv hψ) (Alexander.ker_inv _)
  refine ⟨(f.symm.trans u.symm).trans Φ, fun m => ?_⟩
  have h1 : f.symm ((T 1 : ℤ[T;T⁻¹]) • m) = (T (-1) : ℤ[T;T⁻¹]) • f.symm m := by
    apply f.injective
    refine (f.apply_symm_apply _).trans ?_
    refine Eq.trans ?_ (Alexander.moduleAddEquivH1_smul _ hψ _ hA _ (T (-1)) (f.symm m)).symm
    rw [invert_T, neg_neg]
    exact congrArg _ (f.apply_symm_apply m).symm
  have h2 : u.symm ((T (-1) : ℤ[T;T⁻¹]) • f.symm m) = (T 1 : ℤ[T;T⁻¹]) • u.symm (f.symm m) := by
    apply u.injective
    refine (u.apply_symm_apply _).trans ?_
    refine Eq.trans ?_ (Alexander.Module.addEquivOfKerEq_inv_smul _ hψ _ (T 1) _).symm
    rw [invert_T]
    exact congrArg _ (u.apply_symm_apply _).symm
  exact (congrArg (fun x => Φ (u.symm x)) h1).trans ((congrArg Φ h2).trans (hΦ _))

section Alexander

variable {π : Type} [Group π]

/-- **The untwisted case is the Alexander polynomial.**  For a surjective `φ` and the trivial
`α`, the twisted Alexander module `H₁(π; ℤ[t^{±1}])` is the abelianised kernel of `φ`, the
Alexander module of `(π, φ)`, on which `t` acts as conjugation `k ↦ g⁻¹ k g` by an element with
`φ(g) = 1`. With the convention of `Alexander.Module`, for which `t` acts as `k ↦ g k g⁻¹`, the
twisted Alexander polynomials are therefore the orders of the Alexander module with `t` replaced
by `t⁻¹`. -/
theorem isGroupPolynomial_one_iff_isOrder_alexanderModule
    (φ : π →* Multiplicative ℤ) (hφ : Function.Surjective φ) (Δ : ℤ[T;T⁻¹]) :
    TwistedAlexanderB.IsGroupPolynomial φ (Representation.trivial ℤ _ ℤ) 1 Δ ↔
      Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ) (invert Δ) :=
  (isGroupPolynomial_trivial_iff φ (Rep.of (regularRep ℤ φ (1 : π →* Unit)))
    (fun g a => regularRep_of_mem_ker φ 1 g rfl a)
    (Finsupp.uniqueLinearEquiv ℤ[T;T⁻¹] ℤ[T;T⁻¹] ()) 1 Δ).trans
    (Alexander.isOrder_H1_iff φ hφ (Rep.of (regularRep ℤ φ (1 : π →* Unit)))
      (fun g a => regularRep_of_mem_ker φ 1 g rfl a)
      (Finsupp.uniqueLinearEquiv ℤ[T;T⁻¹] ℤ[T;T⁻¹] ()) Δ)

/-- For a surjective `φ` and the trivial representation, the twisted Alexander polynomials of
`(π, φ)` are the orders of the Alexander module of `(π, φ⁻¹)`. -/
theorem isGroupPolynomial_one_iff_isOrder_alexanderModule_inv
    (φ : π →* Multiplicative ℤ) (hφ : Function.Surjective φ) (Δ : ℤ[T;T⁻¹]) :
    TwistedAlexanderB.IsGroupPolynomial φ (Representation.trivial ℤ _ ℤ) 1 Δ ↔
      Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ⁻¹ (Alexander.surjective_inv hφ)) Δ :=
  (isGroupPolynomial_one_iff_isOrder_alexanderModule φ hφ Δ).trans
    (Alexander.isOrder_inv_iff φ hφ _ Δ)

/-- **Link with the Alexander polynomials of a space.**  A Laurent polynomial `Δ` is an Alexander
polynomial of a space `C` with infinite cyclic first homology exactly when `Δ(t⁻¹)` is a twisted
Alexander polynomial of the fundamental group of `C`, for the trivial representation and a class `φ`
that identifies the first homology with `ℤ`. -/
theorem isAlexanderPolynomial_iff_exists_isGroupPolynomial (C : Type)
    [TopologicalSpace C] (Δ : ℤ[T;T⁻¹]) :
    Alexander.IsAlexanderPolynomial C Δ ↔ PathConnectedSpace C ∧
      ∃ (x : C) (φ : FundamentalGroup C x →* Multiplicative ℤ), Function.Surjective φ ∧
        φ.ker = commutator (FundamentalGroup C x) ∧
          TwistedAlexanderB.IsGroupPolynomial φ (Representation.trivial ℤ _ ℤ) 1 (invert Δ) := by
  constructor
  · rintro ⟨hC, x, φ, hφ, hker, hΔ⟩
    refine ⟨hC, x, φ, hφ, hker, ?_⟩
    rw [isGroupPolynomial_one_iff_isOrder_alexanderModule φ hφ, involutive_invert]
    exact hΔ
  · rintro ⟨hC, x, φ, hφ, hker, hΔ⟩
    refine ⟨hC, x, φ, hφ, hker, ?_⟩
    rw [isGroupPolynomial_one_iff_isOrder_alexanderModule φ hφ,
      involutive_invert] at hΔ
    exact hΔ

/-- **A closed fibred 3-manifold.**  For the torus bundle over the circle with monodromy
`!![0, -1; 1, 1]` and a class `φ` that identifies its first homology with `ℤ`, the twisted
Alexander polynomials of the fundamental group for the trivial representation are the unit
multiples of `t² - t + 1`. -/
theorem exists_isGroupPolynomial_torusBundle_iff :
    ∃ (x : Alexander.TorusBundle.Space)
      (φ : FundamentalGroup Alexander.TorusBundle.Space x →* Multiplicative ℤ),
      Function.Surjective φ ∧
        φ.ker = commutator (FundamentalGroup Alexander.TorusBundle.Space x) ∧
          ∀ Δ : ℤ[T;T⁻¹], TwistedAlexanderB.IsGroupPolynomial φ
            (Representation.trivial ℤ _ ℤ) 1 Δ ↔
              Associated Δ (T 2 - T 1 + 1) := by
  obtain ⟨-, x, φ, hφ, hker, hΔ⟩ := Alexander.TorusBundle.isAlexanderPolynomial_space
  refine ⟨x, φ, hφ, hker, fun Δ => ?_⟩
  rw [isGroupPolynomial_one_iff_isOrder_alexanderModule φ hφ, hΔ.iff_associated]
  constructor
  · intro h
    have h2 := h.map (invert : ℤ[T;T⁻¹] ≃ₐ[ℤ] ℤ[T;T⁻¹])
    rw [involutive_invert] at h2
    exact h2.symm.trans Alexander.TorusBundle.associated_invert.symm
  · intro h
    exact Alexander.TorusBundle.associated_invert.trans
      (h.map (invert : ℤ[T;T⁻¹] ≃ₐ[ℤ] ℤ[T;T⁻¹])).symm

/-- The degree formula of Friedl and Vidussi on a closed fibred 3-manifold: the torus bundle over
the circle with monodromy `!![0, -1; 1, 1]` has, for the trivial representation, a twisted Alexander
polynomial that is monic of breadth `2`. This is what the formula predicts for a closed manifold
fibred by tori and a primitive class: `|G| · 0 + (1 + 1) · 1 = 2`. -/
theorem exists_isMonic_breadth_torusBundle :
    ∃ (x : Alexander.TorusBundle.Space)
      (φ : FundamentalGroup Alexander.TorusBundle.Space x →* Multiplicative ℤ)
      (Δ : ℤ[T;T⁻¹]), Function.Surjective φ ∧
        TwistedAlexanderB.IsGroupPolynomial φ
          (Representation.trivial ℤ _ ℤ) 1 Δ ∧
        Δ.IsMonic ∧ Δ.breadth = 2 := by
  obtain ⟨x, φ, hφ, -, h⟩ := exists_isGroupPolynomial_torusBundle_iff
  exact ⟨x, φ, T 2 - T 1 + 1, hφ, (h _).mpr (Associated.refl _),
    LaurentPolynomial.isMonic_trefoil, LaurentPolynomial.breadth_trefoil⟩

end Alexander

end TwistedAlexanderB
