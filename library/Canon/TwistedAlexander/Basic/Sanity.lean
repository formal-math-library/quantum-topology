/-
Tests for the twisted Alexander polynomials of a space.
-/
import Canon.TwistedAlexander.Basic
import Canon.Topology.ThreeManifold.TwistedAlexander
import Canon.TwistedAlexander.Basic.Witnesses.Circle
import Canon.TwistedAlexander.Basic.Witnesses.CyclicCovering
import Canon.TwistedAlexander.Basic.Witnesses.Group
import Canon.TwistedAlexander.Basic.Witnesses.Homotopy
import Canon.TwistedAlexander.Basic.Witnesses.Invariance
import Canon.TwistedAlexander.Basic.Witnesses.Rational
import Canon.TwistedAlexander.Basic.Witnesses.SphereBundle
import Canon.TwistedAlexander.Basic.Witnesses.SolidTorus
import Canon.TwistedAlexander.Basic.Witnesses.ThickenedTorus
import Canon.TwistedAlexander.Basic.Witnesses.TopDegree
import Canon.TwistedAlexander.Basic.Witnesses.Torus
import Canon.Lemmas.TwistedAlexander.Group
import Canon.Lemmas.TwistedAlexander.Space
import Canon.Lemmas.TwistedAlexander.Circle
import Canon.Lemmas.TwistedAlexander.CoveringChains
import Canon.Lemmas.TwistedAlexander.CoveringShapiro
import Canon.Lemmas.TwistedAlexander.Coefficients
import Canon.Lemmas.TwistedAlexander.SimplyConnected
import Canon.Lemmas.TwistedAlexander.InvertClass
import Canon.Lemmas.TwistedAlexander.OppositeClass
import Canon.Lemmas.RefinedNotions.TwistedAlexander.UniversalCover
import Canon.Lemmas.RefinedNotions.TwistedAlexander.UniversalCovering
import Canon.Lemmas.SingularHomology.MonodromyLift
import Canon.Lemmas.RingTheory.ModuleOrder
import Canon.Lemmas.RingTheory.ModuleOrderTransport
import Canon.Lemmas.RingTheory.ModuleOrderLaurent
import Canon.Lemmas.LaurentPolynomial.OrderCharpoly
import Canon.Algebra.LaurentBreadth.Sanity
import Canon.TwistedAlexander.Divisibility.Sanity

/-!
# Tests for twisted Alexander polynomials

Throughout, `N` is a space with base point `x₀`, `φ : π₁(N, x₀) → ℤ` a homomorphism and `ρ` a
representation of `π₁(N, x₀)`.

* The action `α ⊗ φ` of a group on `V[t^{±1}]` is given on pure tensors by the formula of the
  source: an element `g` acts as `t^{φ(g)} ⊗ α(g)`.
* When the twisted Alexander module has a presentation matrix, the twisted Alexander polynomials
  are the greatest common divisors of the maximal minors of that matrix, which is the definition
  in the form of the source; over a unique factorisation domain they exist; over a domain they
  are the multiples of any one of them by the units `r t^k`; when the module has no finite
  presentation, the only one is zero.  Reversing the class `φ` replaces `t` by `t⁻¹`.
* Over `ℤ` they exist for every `(N, φ, ρ)` in every degree, so their breadth and their being
  monic are well defined; they are non-zero only if the twisted Alexander module is a torsion
  module, and then the breadth is the rank of the module as an abelian group.
* Isomorphic representations have the same twisted Alexander polynomials.
* A simply connected space has the singular homology with coefficients in `V[t^{±1}]` as its
  twisted Alexander modules.  For the sphere `S^d`, `d ≥ 2`, the twisted Alexander polynomial
  of degree `d` for the trivial representation on `R` is zero, and those of the degrees other
  than `0` and `d` are the units.  The fundamental group of the sphere is trivial and has no
  homology in degree `d`: the polynomial of degree `d` of the space is not that of its group.
* In the degrees `0` and `1` the twisted Alexander polynomials of a space are the orders of the
  homology of Mathlib's fundamental group with the coefficients `t^{φ(g)} ⊗ ρ(g)`, and in every
  degree when the space is covered by a contractible space.  For a space with a universal covering
  `E → N` the twisted Alexander modules are the homology of the coinvariants of the deck group on
  the singular chains of `E` with coefficients in `V[t^{±1}]`, on which the deck transformation
  of a loop `γ`, which carries the base point to the end point of the lift of `γ`, acts as
  `t^{φ(γ)} ⊗ ρ(γ⁻¹)`: the complex of the source.
* For the group with the concatenation product, with the class that has the same values on loops
  and the representation carried along `g ↦ g⁻¹`, they are those of `TwistedAlexander.IsPolynomial`.
  This is the group `π` that acts on the left on a universal covering `E` by deck transformations,
  and for a class `φ` and a representation `β` of `π` they are the orders of the homology of
  `C_*(E) ⊗_{ℤ[π]} V[t^{±1}]`, where `g` acts on `V[t^{±1}]` as `t^{φ(g)} ⊗ β(g)`: the definition of
  the source in its own notation.
* Lemma 2.8 of Friedl and Vidussi: the polynomial of degree zero is `t^d - 1` with `d` the
  divisibility of the restriction of `φ`; the twisted polynomial of a covering is the untwisted
  polynomial of the covering space, and for subgroups `π̃ ⊂ π' ⊂ π` the polynomials for
  `R[π/π̃]` are those of the covering space of `π'` for `R[π'/π̃]`, in every degree; for the
  regular representation on `R[π]` they are the orders of the singular homology of the universal
  cover.  A homomorphism `α` whose image has index `k` gives a `k`-th power.
* The circle: the polynomial of degree zero is `a t^{φ(g)} - 1` when the class `g` of the positive
  loop acts on `R` as multiplication by `a`, which separates the twisted from the untwisted case and
  `t` from `t⁻¹`; the polynomials of the higher degrees are the units.
* Spaces with the group of the trefoil knot, of the knot `5_2` and the Baumslag–Solitar group
  `BS(1, 2)` have the polynomials `t² - t + 1`, `2 t² - 3 t + 2` (not monic) and `2 t - 1` (not
  `t - 2`).
* The untwisted polynomials of degree one for a class onto `ℤ` are the orders of the Alexander
  module of the opposite class, so they are the Alexander polynomials of the space; for a torus bundle over the circle
  the polynomial is `t² - t + 1`, monic of the breadth that the degree formula of Friedl and
  Vidussi predicts; and for the class `ψ` of an infinite cyclic covering, whose value on a loop is
  `k` when the lift of the loop ends at the `k`-th translate of its starting point, the twisted
  Alexander module of degree one is the first homology of the covering space, on which `t` acts as
  the translation by `1`.
* The twisted Alexander polynomials do not depend on the base point and are invariant under
  homeomorphisms.
* The closed 3-manifold `S¹ × S²`: the polynomial of degree two is `t^d - 1`, those of the
  degrees one and three are the units, so the degree formula fails in degree one; and the
  polynomial of degree two of the space is not that of its fundamental group.
* Lemma 2.9 with rational coefficients in the degrees zero and one, and then in every degree.
* The 3-torus, a closed 3-manifold with `b₃ = 1`: the polynomials are `t^d - 1`, `(t^d - 1)²`,
  `t^d - 1` and the units in the degrees `0`, `1`, `2` and `≥ 3` (Lemma 2.8); twisting by the
  reduction of the winding number modulo `n` replaces `d` by `n d` in every degree (the covering
  formula), and the polynomial of degree one is monic of the breadth that the degree formula
  predicts.  The torus: `t^d - 1` in degree one, `t^n - 1` for the twist by `ℤ/n`.
* The solid torus `S¹ × D²`, a 3-manifold with boundary: the polynomials of every positive
  degree are the units; on `S¹ × F` with `F` simply connected no polynomial of degree one has
  the breadth of the degree formula, which is why `S¹ × S²` and `S¹ × D²` are excluded from it.
* The twisted Alexander polynomials of every degree are invariant under homotopy equivalences,
  and a product with a contractible space has the polynomials of the other factor.
* The thickened torus `[0, 1] × T²`, a 3-manifold with two boundary tori, fibred with `b₃ = 0`:
  the polynomial of degree one is `t^d - 1`, not the `(t^d - 1)²` of the closed 3-torus, and its
  breadth is the divisibility, the value of the degree formula; those of the higher degrees are
  the units.
* Lemma 2.8 (3) for every manifold: on a connected Hausdorff manifold of dimension `n`, with or
  without boundary and compact or not, with a non-trivial class, the polynomials of every degree
  `i ≥ n` are the units, for the trivial representation, for `R[π/π̃]` with `π̃` normal of
  finite index or the group of a connected covering space on which the class is not trivial,
  and for `R[G]` with `G` a finite quotient of `π`.
-/

namespace TwistedAlexanderB

open scoped LaurentPolynomial TensorProduct

open LaurentPolynomial

/-- The action `ρ ⊗ φ` of a group on a pure tensor: `g • (p ⊗ v) = t^{φ(g)} p ⊗ ρ(g) v`. -/
theorem coefficientRep_tmul {π R V : Type} [Group π] [CommRing R] [AddCommGroup V] [Module R V]
    (φ : π →* Multiplicative ℤ) (ρ : Representation R π V) (g : π) (p : R[T;T⁻¹]) (v : V) :
    coefficientRep φ ρ g (p ⊗ₜ[R] v) = (T (φ g).toAdd * p) ⊗ₜ[R] ρ g v :=
  coefficientRep_apply_tmul φ ρ g p v

variable {N : Type} [TopologicalSpace N] {x₀ : N} (φ : FundamentalGroup N x₀ →* Multiplicative ℤ)

section General

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
  (ρ : Representation R (FundamentalGroup N x₀) V)

/-- **The definition in the form of the source.**  If the twisted Alexander module of degree `i`
has a presentation `R[t^{±1}]^r → R[t^{±1}]^s → H_i(N; V[t^{±1}]) → 0` with the matrix `S`, then the
`i`-th twisted Alexander polynomials of `(N, φ, ρ)` are the greatest common divisors of the `s × s`
minors of `S`, whichever presentation is taken. -/
theorem isTwistedAlexanderPolynomial_iff_of_isPresentationMatrix (i : ℕ) {s r : ℕ}
    (S : Matrix (Fin s) (Fin r) R[T;T⁻¹])
    (hS : Module.IsPresentationMatrix R[T;T⁻¹] (TwistedAlexanderB.module φ ρ i) S)
    (Δ : R[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial φ ρ i Δ ↔ (∀ c : Fin s ↪ Fin r, Δ ∣ (S.submatrix id c).det) ∧
      ∀ e : R[T;T⁻¹], (∀ c : Fin s ↪ Fin r, e ∣ (S.submatrix id c).det) → e ∣ Δ :=
  Module.isOrder_iff_of_isPresentationMatrix S hS Δ

/-- **Existence in the setting of the source.**  Over a unique factorisation domain `R`, such as
the integers or a field, every `(N, φ, ρ)` has a twisted Alexander polynomial in every degree:
the ring `R[t^{±1}]` is again a unique factorisation domain, so greatest common divisors exist
in it. -/
theorem exists_isTwistedAlexanderPolynomial_of_uniqueFactorizationMonoid [IsDomain R]
    [UniqueFactorizationMonoid R] (i : ℕ) :
    ∃ Δ : R[T;T⁻¹], IsTwistedAlexanderPolynomial φ ρ i Δ := by
  have := LaurentPolynomial.uniqueFactorizationMonoid R
  exact Module.exists_isOrder

/-- Outside the setting of the source: when the twisted Alexander module has no finite
presentation, zero is its only twisted Alexander polynomial. -/
theorem isTwistedAlexanderPolynomial_iff_eq_zero_of_not_finitePresentation (i : ℕ)
    (h : ¬ Module.FinitePresentation R[T;T⁻¹] (TwistedAlexanderB.module φ ρ i))
    (Δ : R[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial φ ρ i Δ ↔ Δ = 0 := by
  have h0 : Module.IsOrderB R[T;T⁻¹] (TwistedAlexanderB.module φ ρ i) 0 :=
    Module.isOrder_zero_of_not_finitePresentation h
  exact ⟨fun hΔ => zero_dvd_iff.mp (hΔ.2 0 h0.1), fun hΔ => hΔ ▸ h0⟩

/-- Over a domain `R`, two `i`-th twisted Alexander polynomials of `(N, φ, ρ)` differ by a unit
of `R[t^{±1}]`. -/
theorem associated_of_isTwistedAlexanderPolynomial [IsDomain R] (i : ℕ) {Δ Δ' : R[T;T⁻¹]}
    (h : IsTwistedAlexanderPolynomial φ ρ i Δ) (h' : IsTwistedAlexanderPolynomial φ ρ i Δ') :
    Associated Δ Δ' :=
  Module.IsOrderB.associated h h'

/-- A unit multiple of a twisted Alexander polynomial is a twisted Alexander polynomial. -/
theorem isTwistedAlexanderPolynomial_of_associated (i : ℕ) {Δ Δ' : R[T;T⁻¹]}
    (hΔ : Associated Δ Δ') (h : IsTwistedAlexanderPolynomial φ ρ i Δ) :
    IsTwistedAlexanderPolynomial φ ρ i Δ' :=
  Module.IsOrderB.of_associated h hΔ

/-- Over a domain `R`, a twisted Alexander polynomial is well defined up to a factor `r t^k` with
`r` a unit of `R`: the `i`-th twisted Alexander polynomials of `(N, φ, ρ)` are the multiples of
any one of them by such factors. -/
theorem isTwistedAlexanderPolynomial_iff_exists_C_mul_T_mul [IsDomain R] (i : ℕ)
    {Δ₀ : R[T;T⁻¹]} (h₀ : IsTwistedAlexanderPolynomial φ ρ i Δ₀) (Δ : R[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial φ ρ i Δ ↔
      ∃ (k : ℤ) (r : R), IsUnit r ∧ Δ = C r * T k * Δ₀ := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := associated_of_isTwistedAlexanderPolynomial φ ρ i h₀ h
    obtain ⟨k, r, hr, hkr⟩ := LaurentPolynomial.isUnit_iff_exists_C_mul_T.mp u.isUnit
    exact ⟨k, r, hr, by rw [← hu, hkr, mul_comm]⟩
  · rintro ⟨k, r, hr, rfl⟩
    exact Module.IsOrderB.unit_mul h₀ ((hr.map C).mul (isUnit_T k))

/-- **Isomorphic representations.**  If `f : V ≃ V'` is a linear isomorphism with
`f (ρ(g) v) = ρ'(g) f(v)`, then `(N, φ, ρ)` and `(N, φ, ρ')` have the same twisted Alexander
polynomials in every degree.  In particular conjugate representations have the same twisted
Alexander polynomials. -/
theorem isTwistedAlexanderPolynomial_congr {V' : Type} [AddCommGroup V'] [Module R V']
    (f : V ≃ₗ[R] V') (ρ' : Representation R (FundamentalGroup N x₀) V')
    (hf : ∀ (g : FundamentalGroup N x₀) (v : V), f (ρ g v) = ρ' g (f v)) (i : ℕ)
    (Δ : R[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial φ ρ i Δ ↔ IsTwistedAlexanderPolynomial φ ρ' i Δ :=
  isModuleOrder_iff_of_linearEquiv φ f hf i Δ

/-- **Reversing the class reverses `t`.**  The twisted Alexander polynomials of `(N, -φ, ρ)` are
the polynomials `Δ(t⁻¹)` for `Δ` a twisted Alexander polynomial of `(N, φ, ρ)`, in every
degree. -/
theorem isTwistedAlexanderPolynomial_inv_iff_invert (i : ℕ) (Δ : R[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial φ⁻¹ ρ i Δ ↔ IsTwistedAlexanderPolynomial φ ρ i (invert Δ) :=
  isModuleOrder_inv_iff φ ρ i Δ

end General

section Order

variable {V : Type} [AddCommGroup V] [Module ℤ V]
  (ρ : Representation ℤ (FundamentalGroup N x₀) V) (i : ℕ)

/-- Every `(N, φ, ρ)` has a twisted Alexander polynomial over the integers: greatest common
divisors exist in `ℤ[t^{±1}]`. -/
theorem exists_isTwistedAlexanderPolynomial :
    ∃ Δ : ℤ[T;T⁻¹], IsTwistedAlexanderPolynomial φ ρ i Δ :=
  Module.exists_isOrder_laurent_int _

/-- The degree of the twisted Alexander polynomial is well defined: all twisted Alexander
polynomials of `(N, φ, ρ)` have the same breadth. -/
theorem breadth_eq_of_isTwistedAlexanderPolynomial {Δ Δ' : ℤ[T;T⁻¹]}
    (h : IsTwistedAlexanderPolynomial φ ρ i Δ) (h' : IsTwistedAlexanderPolynomial φ ρ i Δ') :
    Δ.breadth = Δ'.breadth :=
  LaurentPolynomial.breadth_eq_of_associated
    (associated_of_isTwistedAlexanderPolynomial φ ρ i h h')

/-- Being monic is well defined: if one twisted Alexander polynomial of `(N, φ, ρ)` is monic,
then all are. -/
theorem isMonic_iff_of_isTwistedAlexanderPolynomial {Δ Δ' : ℤ[T;T⁻¹]}
    (h : IsTwistedAlexanderPolynomial φ ρ i Δ) (h' : IsTwistedAlexanderPolynomial φ ρ i Δ') :
    Δ.IsMonic ↔ Δ'.IsMonic :=
  LaurentPolynomial.isMonic_iff_of_associated
    (associated_of_isTwistedAlexanderPolynomial φ ρ i h h')

/-- If a twisted Alexander polynomial is non-zero, then the twisted Alexander module is a
torsion module over `ℤ[t^{±1}]`. -/
theorem isTorsion_module_of_isTwistedAlexanderPolynomial {Δ : ℤ[T;T⁻¹]}
    (h : IsTwistedAlexanderPolynomial φ ρ i Δ) (h0 : Δ ≠ 0) :
    Module.IsTorsion ℤ[T;T⁻¹] (TwistedAlexanderB.module φ ρ i) := by
  by_cases hfp : Module.FinitePresentation ℤ[T;T⁻¹] (TwistedAlexanderB.module φ ρ i)
  · exact (Module.IsOrderB.ne_zero_iff_isTorsion_of_finitePresentation h).mp h0
  · have h2 := associated_of_isTwistedAlexanderPolynomial φ ρ i h
      (Module.isOrder_zero_of_not_finitePresentation hfp)
    exact absurd (associated_zero_iff_eq_zero Δ |>.mp h2) h0

/-- For a finitely presented twisted Alexander module (as for a compact manifold and a
representation on a finitely generated free module), the twisted Alexander polynomial is
non-zero exactly when the module is a torsion module over `ℤ[t^{±1}]` (Friedl–Vidussi,
Lemma 2.9). -/
theorem isTwistedAlexanderPolynomial_ne_zero_iff_isTorsion
    [Module.FinitePresentation ℤ[T;T⁻¹] (TwistedAlexanderB.module φ ρ i)] {Δ : ℤ[T;T⁻¹]}
    (h : IsTwistedAlexanderPolynomial φ ρ i Δ) :
    Δ ≠ 0 ↔ Module.IsTorsion ℤ[T;T⁻¹] (TwistedAlexanderB.module φ ρ i) :=
  Module.IsOrderB.ne_zero_iff_isTorsion_of_finitePresentation h

/-- **The degree is the rank** (Friedl–Vidussi, Lemma 2.9).  If a twisted Alexander polynomial
`Δ` of `(N, φ, ρ)` is non-zero, then the twisted Alexander module has finite rank as an abelian
group, and this rank is the degree of `Δ`, that is, its breadth. -/
theorem breadth_eq_finrank_module_of_isTwistedAlexanderPolynomial {Δ : ℤ[T;T⁻¹]}
    (h : IsTwistedAlexanderPolynomial φ ρ i Δ) (h0 : Δ ≠ 0) :
    Module.rank ℤ (TwistedAlexanderB.module φ ρ i) < Cardinal.aleph0 ∧
      Δ.breadth = (Module.finrank ℤ (TwistedAlexanderB.module φ ρ i) : ℕ) := by
  obtain ⟨hrank, p, hp0, hdeg, hassoc⟩ :=
    LaurentPolynomial.rank_lt_aleph0_and_exists_associated_toLaurent h h0
  refine ⟨hrank, ?_⟩
  rw [← LaurentPolynomial.breadth_mapRingHom_of_injective (Int.castRingHom ℚ) Int.cast_injective
    Δ, LaurentPolynomial.breadth_eq_of_associated hassoc,
    LaurentPolynomial.breadth_toLaurent_of_coeff_zero_ne_zero hp0, hdeg]

/-- For a finitely presented twisted Alexander module, the twisted Alexander polynomial is
non-zero exactly when the module has finite rank as an abelian group (Friedl–Vidussi,
Lemma 2.9). -/
theorem isTwistedAlexanderPolynomial_ne_zero_iff_rank_lt_aleph0
    [Module.FinitePresentation ℤ[T;T⁻¹] (TwistedAlexanderB.module φ ρ i)] {Δ : ℤ[T;T⁻¹]}
    (h : IsTwistedAlexanderPolynomial φ ρ i Δ) :
    Δ ≠ 0 ↔ Module.rank ℤ (TwistedAlexanderB.module φ ρ i) < Cardinal.aleph0 := by
  refine ⟨fun h0 => (breadth_eq_finrank_module_of_isTwistedAlexanderPolynomial φ ρ i h h0).1,
    fun hr => ?_⟩
  rw [isTwistedAlexanderPolynomial_ne_zero_iff_isTorsion φ ρ i h]
  by_contra hnt
  exact absurd (LaurentPolynomial.aleph0_le_rank_of_not_isTorsion hnt) (not_le.mpr hr)

end Order

section SimplyConnected

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

/-- **Simply connected spaces.**  The twisted Alexander modules of a simply connected space are
its singular homology modules with coefficients in `V[t^{±1}]`: the universal cover is the space
itself. -/
theorem nonempty_module_linearEquiv_singularHomology [SimplyConnectedSpace N]
    (ρ : Representation R (FundamentalGroup N x₀) V) (i : ℕ) :
    Nonempty (TwistedAlexanderB.module φ ρ i ≃ₗ[R[T;T⁻¹]]
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R[T;T⁻¹]) i).obj
        (ModuleCat.of R[T;T⁻¹] (R[T;T⁻¹] ⊗[R] V))).obj (TopCat.of N)) :=
  ⟨(AlgebraicTopology.twistedHomologyIsoSingularHomology x₀ R[T;T⁻¹]
    (Rep.of (coefficientRep φ ρ)) i).toLinearEquiv⟩

/-- **Simply connected spaces, in terms of polynomials.**  The twisted Alexander polynomials of a
simply connected space are the orders of its singular homology modules, in Mathlib's singular
homology, with coefficients in `V[t^{±1}]`. -/
theorem isTwistedAlexanderPolynomial_iff_isOrderB_singularHomology [SimplyConnectedSpace N]
    (ρ : Representation R (FundamentalGroup N x₀) V) (i : ℕ) (Δ : R[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial φ ρ i Δ ↔ Module.IsOrderB R[T;T⁻¹]
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R[T;T⁻¹]) i).obj
        (ModuleCat.of R[T;T⁻¹] (R[T;T⁻¹] ⊗[R] V))).obj (TopCat.of N)) Δ := by
  obtain ⟨e⟩ := nonempty_module_linearEquiv_singularHomology φ ρ i
  exact ⟨fun h => Module.IsOrderB.map_linearEquiv e h,
    fun h => Module.IsOrderB.map_linearEquiv e.symm h⟩

/-- **The spheres.**  For `d ≥ 2` the twisted Alexander polynomials of degree `d` of the sphere
`S^d` are the orders of the coefficient module `V[t^{±1}]`. -/
theorem isTwistedAlexanderPolynomial_sphere_iff {d : ℕ} (hd : 2 ≤ d)
    {x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    (φ : FundamentalGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) x₀ →*
      Multiplicative ℤ)
    (ρ : Representation R (FundamentalGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
      x₀) V) (Δ : R[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial φ ρ d Δ ↔ Module.IsOrderB R[T;T⁻¹] (R[T;T⁻¹] ⊗[R] V) Δ := by
  obtain ⟨e⟩ := AlgebraicTopology.nonempty_twistedHomology_sphere_linearEquiv R[T;T⁻¹] hd x₀
    (Rep.of (coefficientRep φ ρ))
  exact ⟨fun h => Module.IsOrderB.map_linearEquiv e h,
    fun h => Module.IsOrderB.map_linearEquiv e.symm h⟩

/-- For `d ≥ 2` and a non-zero ring `R`, the twisted Alexander polynomial of degree `d` of the
sphere `S^d` for the trivial representation on `R` is zero: the module `H_d(S^d; R[t^{±1}])` is
free of rank one.  For the trivial group, which is the fundamental group of the sphere, the
homology of degree `d` vanishes, and its order is `1`. -/
theorem isTwistedAlexanderPolynomial_sphere_trivial_iff {R : Type} [CommRing R] [Nontrivial R]
    {d : ℕ} (hd : 2 ≤ d) {x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    (φ : FundamentalGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) x₀ →*
      Multiplicative ℤ) (Δ : R[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial φ (Representation.trivial R _ R) d Δ ↔ Δ = 0 := by
  rw [isTwistedAlexanderPolynomial_sphere_iff hd]
  have h0 : Module.IsOrderB R[T;T⁻¹] (R[T;T⁻¹] ⊗[R] R) 0 :=
    Module.IsOrderB.map_linearEquiv
      (TensorProduct.AlgebraTensorModule.rid R R[T;T⁻¹] R[T;T⁻¹]).symm
      Module.isOrder_zero_of_faithfulSMul
  exact ⟨fun h => zero_dvd_iff.mp (h.2 0 h0.1), fun h => h ▸ h0⟩

/-- The constant `1` is not a twisted Alexander polynomial of degree two of the sphere `S^2`. -/
theorem not_isTwistedAlexanderPolynomial_sphere_two_one
    {x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (φ : FundamentalGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x₀ →*
      Multiplicative ℤ) :
    ¬ IsTwistedAlexanderPolynomial φ (Representation.trivial ℤ _ ℤ) 2 1 := by
  rw [isTwistedAlexanderPolynomial_sphere_trivial_iff le_rfl]
  exact one_ne_zero

/-- For `d ≥ 2` the twisted Alexander polynomials of the sphere `S^d` in the degrees other than
`0` and `d` are the units. -/
theorem isTwistedAlexanderPolynomial_sphere_iff_isUnit {d : ℕ} (hd : 2 ≤ d) {n : ℕ} (hn : n ≠ 0)
    (hnd : n ≠ d) {x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    (φ : FundamentalGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) x₀ →*
      Multiplicative ℤ)
    (ρ : Representation R (FundamentalGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
      x₀) V) (Δ : R[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial φ ρ n Δ ↔ IsUnit Δ := by
  have : Subsingleton (TwistedAlexanderB.module φ ρ n) :=
    AlgebraicTopology.subsingleton_twistedHomology_sphere R[T;T⁻¹] hd hn hnd x₀
      (Rep.of (coefficientRep φ ρ))
  exact Module.isOrder_iff_isUnit_of_subsingleton

end SimplyConnected

section Group

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

/-- **Degrees zero and one: the homology of the fundamental group.**  For every pointed space the
twisted Alexander polynomials of the degrees `0` and `1` are the orders of the homology of the
group `π₁(N, x₀)`, in the bar complex of Mathlib, with coefficients in `V[t^{±1}]`, on which an
element `g` acts as `t^{φ(g)} ⊗ ρ(g)`. -/
theorem isTwistedAlexanderPolynomial_iff_isOrderB_groupHomology
    (ρ : Representation R (FundamentalGroup N x₀) V) {i : ℕ} (hi : i ≤ 1) (Δ : R[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial φ ρ i Δ ↔
      Module.IsOrderB R[T;T⁻¹] (groupHomology (Rep.of (coefficientRep φ ρ)) i) Δ :=
  isModuleOrder_iff_isGroupPolynomial φ ρ hi Δ

/-- **Aspherical spaces.**  If `N` is covered by a contractible space, its twisted Alexander
polynomials of every degree are the orders of the homology of the group `π₁(N, x₀)`: the space
is a `K(π, 1)`, and the twisted homology of a group is that of its `K(π, 1)`. -/
theorem isTwistedAlexanderPolynomial_iff_isOrderB_groupHomology_of_isCoveringMap {E : Type}
    [TopologicalSpace E] [ContractibleSpace E] {p : E → N} (cov : IsCoveringMap p) (e₀ : E)
    (he : p e₀ = x₀) (ρ : Representation R (FundamentalGroup N x₀) V) (i : ℕ) (Δ : R[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial φ ρ i Δ ↔
      Module.IsOrderB R[T;T⁻¹] (groupHomology (Rep.of (coefficientRep φ ρ)) i) Δ :=
  isModuleOrder_iff_isGroupPolynomial_of_isCoveringMap φ ρ cov e₀ he i Δ

/-- **Only the fundamental group matters in the degrees zero and one.**  If `e` is an
isomorphism of `π₁(N, x₀)` with a group `G`, the twisted Alexander polynomials of the degrees `0`
and `1` of `N`, for a class `ψ` and a representation `σ` that come from `G`, are the orders of the
homology of `G` with coefficients in `V[t^{±1}]`, on which `g` acts as `t^{ψ(g)} ⊗ σ(g)`. -/
theorem isTwistedAlexanderPolynomial_iff_isOrderB_groupHomology_of_mulEquiv {G : Type} [Group G]
    (e : FundamentalGroup N x₀ ≃* G) (ψ : G →* Multiplicative ℤ) (σ : Representation R G V)
    {i : ℕ} (hi : i ≤ 1) (Δ : R[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial (ψ.comp e.toMonoidHom) (σ.comp e.toMonoidHom) i Δ ↔
      Module.IsOrderB R[T;T⁻¹] (groupHomology (Rep.of (coefficientRep ψ σ)) i) Δ :=
  (isModuleOrder_iff_isGroupPolynomial (ψ.comp e.toMonoidHom) _ hi Δ).trans
    (isGroupPolynomial_congr (σ.comp e.toMonoidHom) e (LinearEquiv.refl R V) ψ σ
      (fun _ _ => rfl) i Δ)

/-- **The universal covering.**  Let `p : E → N` be the quotient of a simply connected space `E`
by an action of a group `G`, that is, a universal covering of `N` with its group of deck
transformations, which is the fundamental group of `N`.  Then the twisted Alexander modules of
`N` are the homology modules of the complex `(V[t^{±1}] ⊗ C_*(E))_G` of the coinvariants of `G`
on the singular chains of `E` with coefficients in `V[t^{±1}]`. -/
theorem nonempty_linearEquiv_module_of_isQuotientCoveringMap {E G : Type} [TopologicalSpace E]
    [Group G] [MulAction G E] [ContinuousConstSMul G E] [SimplyConnectedSpace E] {p : E → N}
    (hq : IsQuotientCoveringMap p G) (e₀ : E)
    (φ : FundamentalGroup N (p e₀) →* Multiplicative ℤ)
    (ρ : Representation R (FundamentalGroup N (p e₀)) V) (i : ℕ) :
    Nonempty ((Rep.twistedChains
        (Rep.res (AlgebraicTopology.deckEquiv hq e₀).toMonoidHom
          (Rep.of (coefficientRep φ ρ)))
        (AlgebraicTopology.singularAction G E)).homology i ≃ₗ[R[T;T⁻¹]]
      TwistedAlexanderB.module φ ρ i) :=
  ⟨(AlgebraicTopology.coveringTwistedHomologyIso R[T;T⁻¹] hq e₀
    (Rep.of (coefficientRep φ ρ)) i).toLinearEquiv⟩

/-- **The universal covering, in terms of polynomials.**  Let `p : E → N` be the quotient of a
simply connected space `E` by an action of a group `G`: a universal covering of `N`, with `G`
its group of deck transformations.  Mathlib identifies `π₁(N, p e₀)` with the opposite group of
`G`, hence with `G` after inversion.  The twisted Alexander polynomials of `N` are the orders
of the homology modules of the complex `(V[t^{±1}] ⊗ C_*(E))_G` of the coinvariants of `G` on
the singular chains of `E` with coefficients in `V[t^{±1}]`, which is the complex
`C_*(Ñ) ⊗_{ℤ[π₁(N)]} V[t^{±1}]` of the source. -/
theorem isTwistedAlexanderPolynomial_iff_isOrderB_of_isQuotientCoveringMap {E G : Type}
    [TopologicalSpace E] [Group G] [MulAction G E] [ContinuousConstSMul G E]
    [SimplyConnectedSpace E] {p : E → N} (hq : IsQuotientCoveringMap p G) (e₀ : E)
    (φ : FundamentalGroup N (p e₀) →* Multiplicative ℤ)
    (ρ : Representation R (FundamentalGroup N (p e₀)) V) (i : ℕ) (Δ : R[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial φ ρ i Δ ↔ Module.IsOrderB R[T;T⁻¹]
      ((HomologicalComplex.coinvariantsTensorObj
        (Rep.res ((MulEquiv.inv' G).trans (hq.fundamentalGroupEquiv ⟨e₀, rfl⟩).symm).toMonoidHom
          (Rep.of (coefficientRep φ ρ)))
        ((AlgebraicTopology.alternatingFaceMapComplex (Rep R[T;T⁻¹] G)).obj
          ((AlgebraicTopology.singularAction G E).comp
            (Rep.linearization R[T;T⁻¹] G)))).homology i)
      Δ := by
  obtain ⟨e⟩ := nonempty_linearEquiv_module_of_isQuotientCoveringMap hq e₀ φ ρ i
  exact ⟨fun h => Module.IsOrderB.map_linearEquiv e.symm h,
    fun h => Module.IsOrderB.map_linearEquiv e h⟩

/-- **The action of the deck transformations.**  Let `p : E → N` be the quotient of a simply
connected space `E` by an action of a group `G`: a universal covering of `N`, with `G` its group
of deck transformations.  The left action of `π₁(N)` on `E` by deck transformations lets an element
`γ` act by the `d` that carries the end point of the lift of `γ` from `e₀` to `e₀`, since in
Mathlib's group `g * h` is `h` followed by `g`.  Let `G` act on `V[t^{±1}]` so that this `d` acts as
`t^{φ(γ)} ⊗ ρ(γ)`.  Then the twisted Alexander polynomials of `(N, φ, ρ)` are the orders of the
homology modules of the complex `(V[t^{±1}] ⊗ C_*(E))_G` of the coinvariants of `G` on the singular
chains of `E` with coefficients in `V[t^{±1}]`: the complex `C_*(Ñ) ⊗_{ℤ[π₁(N)]} V[t^{±1}]` of the
source. -/
theorem isTwistedAlexanderPolynomial_iff_isOrderB_of_deckAction {E G : Type}
    [TopologicalSpace E] [Group G] [MulAction G E] [ContinuousConstSMul G E]
    [SimplyConnectedSpace E] {p : E → N} (hq : IsQuotientCoveringMap p G) (e₀ : E)
    (φ : FundamentalGroup N (p e₀) →* Multiplicative ℤ)
    (ρ : Representation R (FundamentalGroup N (p e₀)) V)
    (τ : Representation R[T;T⁻¹] G (R[T;T⁻¹] ⊗[R] V))
    (hτ : ∀ (γ : FundamentalGroup N (p e₀)) (d : G),
      d • (hq.isCoveringMap.monodromy (FundamentalGroup.toPath γ) ⟨e₀, rfl⟩ : E) = e₀ →
        ∀ (a : R[T;T⁻¹]) (v : V), τ d (a ⊗ₜ[R] v) = (T (φ γ).toAdd * a) ⊗ₜ[R] ρ γ v)
    (i : ℕ) (Δ : R[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial φ ρ i Δ ↔ Module.IsOrderB R[T;T⁻¹]
      ((HomologicalComplex.coinvariantsTensorObj (Rep.of τ)
        ((AlgebraicTopology.alternatingFaceMapComplex (Rep R[T;T⁻¹] G)).obj
          ((AlgebraicTopology.singularAction G E).comp
            (Rep.linearization R[T;T⁻¹] G)))).homology i) Δ := by
  have key : τ = (coefficientRep φ ρ).comp
      ((MulEquiv.inv' G).trans (hq.fundamentalGroupEquiv ⟨e₀, rfl⟩).symm).toMonoidHom := by
    refine MonoidHom.ext fun d => ?_
    refine TensorProduct.AlgebraTensorModule.ext fun a v => ?_
    have h1 : hq.fundamentalGroupToMulOpposite ⟨e₀, rfl⟩
        ((hq.fundamentalGroupEquiv ⟨e₀, rfl⟩).symm (MulOpposite.op d⁻¹)) = MulOpposite.op d⁻¹ :=
      (hq.fundamentalGroupEquiv ⟨e₀, rfl⟩).apply_symm_apply (MulOpposite.op d⁻¹)
    refine (hτ _ d ?_ a v).trans (coefficientRep_tmul φ ρ _ a v).symm
    exact (congrArg (d • ·) (hq.fundamentalGroupToMulOpposite_apply_eq_Iff.mp h1).symm).trans
      (smul_inv_smul d e₀)
  subst key
  exact isTwistedAlexanderPolynomial_iff_isOrderB_of_isQuotientCoveringMap hq e₀ φ ρ i Δ

/-- The action of the last test exists: the group `G` of deck transformations of a universal
covering acts on `V[t^{±1}]` so that the deck transformation that carries the end point of the lift
from `e₀` of the loop `γ` to `e₀` acts as `t^{φ(γ)} ⊗ ρ(γ)`. -/
theorem exists_representation_deckAction {E G : Type} [TopologicalSpace E] [Group G]
    [MulAction G E] [ContinuousConstSMul G E] [SimplyConnectedSpace E] {p : E → N}
    (hq : IsQuotientCoveringMap p G) (e₀ : E)
    (φ : FundamentalGroup N (p e₀) →* Multiplicative ℤ)
    (ρ : Representation R (FundamentalGroup N (p e₀)) V) :
    ∃ τ : Representation R[T;T⁻¹] G (R[T;T⁻¹] ⊗[R] V),
      ∀ (γ : FundamentalGroup N (p e₀)) (d : G),
        d • (hq.isCoveringMap.monodromy (FundamentalGroup.toPath γ) ⟨e₀, rfl⟩ : E) = e₀ →
          ∀ (a : R[T;T⁻¹]) (v : V), τ d (a ⊗ₜ[R] v) = (T (φ γ).toAdd * a) ⊗ₜ[R] ρ γ v := by
  refine ⟨(coefficientRep φ ρ).comp
    ((MulEquiv.inv' G).trans (hq.fundamentalGroupEquiv ⟨e₀, rfl⟩).symm).toMonoidHom,
    fun γ d hd a v => ?_⟩
  have h0 : hq.fundamentalGroupEquiv ⟨e₀, rfl⟩ γ = MulOpposite.op d⁻¹ :=
    hq.fundamentalGroupToMulOpposite_apply_eq_Iff.mpr (inv_smul_eq_iff.2 hd.symm)
  change coefficientRep φ ρ ((hq.fundamentalGroupEquiv ⟨e₀, rfl⟩).symm (MulOpposite.op d⁻¹))
    (a ⊗ₜ[R] v) = _
  rw [← h0, MulEquiv.symm_apply_apply, coefficientRep_tmul]

/-- **The group with the concatenation product.**  Let `ψ` and `σ` be the class and the
representation on the group of loops with the product "first one loop, then the other" that
correspond to `φ` and `ρ` under the isomorphism `g ↦ g⁻¹`.  The twisted Alexander polynomials of
`(N, φ, ρ)` are the polynomials `TwistedAlexander.IsPolynomial` of that group for `σ` and `ψ`. -/
theorem isTwistedAlexanderPolynomial_iff_isPolynomial_concat
    (ρ : Representation R (FundamentalGroup N x₀) V)
    (ψ : FundamentalGroup.Concat N x₀ →* Multiplicative ℤ)
    (hψ : ∀ γ, ψ (MulOpposite.op γ) = φ γ⁻¹)
    (σ : Representation R (FundamentalGroup.Concat N x₀) V)
    (hσ : ∀ γ, σ (MulOpposite.op γ) = ρ γ⁻¹) (i : ℕ) (Δ : R[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial φ ρ i Δ ↔ TwistedAlexander.IsPolynomial N x₀ σ ψ i Δ := by
  have h1 : ψ.comp (TwistedAlexander.concatEquiv N x₀).toMonoidHom = φ :=
    MonoidHom.ext fun g => (hψ g⁻¹).trans (congrArg φ (inv_inv g))
  have h2 : σ.comp (TwistedAlexander.concatEquiv N x₀).toMonoidHom = ρ :=
    MonoidHom.ext fun g => (hσ g⁻¹).trans (congrArg ρ (inv_inv g))
  change Module.IsOrderB R[T;T⁻¹] (TwistedAlexanderB.module φ ρ i) Δ ↔
    Module.IsOrderB R[T;T⁻¹] (TwistedAlexanderB.module
      (ψ.comp (TwistedAlexander.concatEquiv N x₀).toMonoidHom)
      (σ.comp (TwistedAlexander.concatEquiv N x₀).toMonoidHom) i) Δ
  rw [h1, h2]

/-- **One isomorphism carries the whole action.**  Let `φ` and `β` be a class and a representation
of the group of loops with the product "first one loop, then the other", and let `ψ` have the same
values on loops as `φ`.  The isomorphism `g ↦ g⁻¹` from Mathlib's fundamental group to this group
carries the representation on `V[t^{±1}]` in which `g` acts as `t^{φ(g)} ⊗ β(g)` to the one from
which the twisted Alexander polynomials for `ψ` and the representation `g ↦ β(g⁻¹)` are made. -/
theorem coefficientRep_inv_eq_comp_concatEquiv
    (φ : FundamentalGroup.Concat N x₀ →* Multiplicative ℤ)
    (β : Representation R (FundamentalGroup.Concat N x₀) V)
    (ψ : FundamentalGroup N x₀ →* Multiplicative ℤ) (hψ : ∀ γ, ψ γ = φ (MulOpposite.op γ)) :
    coefficientRep ψ⁻¹ (β.comp (TwistedAlexander.concatEquiv N x₀).toMonoidHom) =
      (coefficientRep φ β).comp (TwistedAlexander.concatEquiv N x₀).toMonoidHom := by
  have h : ψ⁻¹ = φ.comp (TwistedAlexander.concatEquiv N x₀).toMonoidHom :=
    MonoidHom.ext fun g => ((hψ g⁻¹).symm.trans (map_inv ψ g)).symm
  rw [h]
  rfl

/-- **The definition of the source, in its own notation.**  Let `π` be the group of loops at the
base point of `N`, in which the product `γ δ` is `γ` followed by `δ`.  Let `p : E → N` be a
universal covering, on which `π` acts on the left by deck transformations: `γ` carries `e₀` to the
end point of the lift of `γ` from `e₀`.  For a class `φ : π → ℤ` and a representation
`β : π → Aut_R(V)` let `π` act on `V[t^{±1}]` by `(β ⊗ φ)(g) (a ⊗ v) = t^{φ(g)} a ⊗ β(g) v`.  Then
the twisted Alexander polynomials of `(N, φ, β)` are the orders of the homology modules of the
complex `C_*(E) ⊗_{ℤ[π]} V[t^{±1}]`, the coinvariants of `π` on the singular chains of `E` with
coefficients in `V[t^{±1}]`.

In Mathlib's fundamental group the product is `δ` followed by `γ`.  The class `φ` is given there by
the same values on loops, as `ψ`, and `β` by the representation `ρ` with `ρ(γ⁻¹) = β(γ)`. -/
theorem isTwistedAlexanderPolynomial_iff_isOrderB_universalCovering {E : Type}
    [TopologicalSpace E] [SimplyConnectedSpace E] {p : E → N} (e₀ : E)
    [MulAction (FundamentalGroup.Concat N (p e₀)) E]
    [ContinuousConstSMul (FundamentalGroup.Concat N (p e₀)) E]
    (hp : IsQuotientCoveringMap p (FundamentalGroup.Concat N (p e₀)))
    (hdeck : ∀ γ : FundamentalGroup N (p e₀), MulOpposite.op γ • e₀ =
      (hp.isCoveringMap.monodromy (FundamentalGroup.toPath γ) ⟨e₀, rfl⟩ : E))
    (φ : FundamentalGroup.Concat N (p e₀) →* Multiplicative ℤ)
    (β : Representation R (FundamentalGroup.Concat N (p e₀)) V)
    (ψ : FundamentalGroup N (p e₀) →* Multiplicative ℤ) (hψ : ∀ γ, ψ γ⁻¹ = φ (MulOpposite.op γ))
    (ρ : Representation R (FundamentalGroup N (p e₀)) V)
    (hρ : ∀ γ, ρ γ⁻¹ = β (MulOpposite.op γ)) (i : ℕ) (Δ : R[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial ψ ρ i Δ ↔ Module.IsOrderB R[T;T⁻¹]
      ((HomologicalComplex.coinvariantsTensorObj (Rep.of (coefficientRep φ β))
        ((AlgebraicTopology.alternatingFaceMapComplex
            (Rep R[T;T⁻¹] (FundamentalGroup.Concat N (p e₀)))).obj
          ((AlgebraicTopology.singularAction (FundamentalGroup.Concat N (p e₀)) E).comp
            (Rep.linearization R[T;T⁻¹] (FundamentalGroup.Concat N (p e₀)))))).homology i) Δ := by
  refine isTwistedAlexanderPolynomial_iff_isOrderB_of_deckAction hp e₀ ψ ρ (coefficientRep φ β)
    (fun γ d hd a v => ?_) i Δ
  have hd' : MulOpposite.op γ = d⁻¹ :=
    hp.isCancelSMul.right_cancel _ _ e₀ ((hdeck γ).trans (eq_inv_smul_iff.mpr hd))
  obtain rfl : d = MulOpposite.op γ⁻¹ := by rw [MulOpposite.op_inv, hd', inv_inv]
  rw [coefficientRep_tmul, ← hψ, ← hρ, inv_inv]

/-- The action of the last test exists on every universal covering by a locally path-connected
space: the loops, with the product "first one loop, then the other", act on `E` by deck
transformations, `N` is the quotient, and a loop `γ` carries `e₀` to the end point of the lift of
`γ` from `e₀`. -/
theorem exists_mulAction_concat {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E]
    [LocallyPathConnectedSpace E] {p : E → N} (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (e₀ : E) :
    ∃ (_ : MulAction (FundamentalGroup.Concat N (p e₀)) E)
      (hq : IsQuotientCoveringMap p (FundamentalGroup.Concat N (p e₀))),
      ∀ γ : FundamentalGroup N (p e₀), MulOpposite.op γ • e₀ =
        (hq.isCoveringMap.monodromy (FundamentalGroup.toPath γ) ⟨e₀, rfl⟩ : E) :=
  RefinedNotions.exists_mulAction_concat_of_isCoveringMap hp hs e₀

/-- **The universal cover of a manifold.**  Let `N` be a connected manifold, with or without
boundary, and `Ñ` its universal cover by the classes of paths from `x₀`, on which a loop acts by
being put in front of a path.  The twisted Alexander polynomials of `N` for a class `φ` and a
representation `β` of the loops, with the product "first one loop, then the other", are the orders
of the homology modules of the complex `C_*(Ñ) ⊗_{ℤ[π]} V[t^{±1}]` of the source. -/
theorem isTwistedAlexanderPolynomial_iff_isOrderB_universalCover {F H : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [LocallyPathConnectedSpace H]
    (I : ModelWithCorners ℝ F H) [ChartedSpace H N] [ConnectedSpace N]
    (φ : FundamentalGroup.Concat N x₀ →* Multiplicative ℤ)
    (β : Representation R (FundamentalGroup.Concat N x₀) V)
    (ψ : FundamentalGroup N x₀ →* Multiplicative ℤ) (hψ : ∀ γ, ψ γ⁻¹ = φ (MulOpposite.op γ))
    (ρ : Representation R (FundamentalGroup N x₀) V)
    (hρ : ∀ γ, ρ γ⁻¹ = β (MulOpposite.op γ)) (i : ℕ) (Δ : R[T;T⁻¹]) :
    let _ := UniversalCover.mulAction x₀
    ∃ _ : ContinuousConstSMul (FundamentalGroup.Concat N x₀) (UniversalCover N x₀),
      (IsTwistedAlexanderPolynomial ψ ρ i Δ ↔ Module.IsOrderB R[T;T⁻¹]
        ((HomologicalComplex.coinvariantsTensorObj (Rep.of (coefficientRep φ β))
          ((AlgebraicTopology.alternatingFaceMapComplex
              (Rep R[T;T⁻¹] (FundamentalGroup.Concat N x₀))).obj
            ((AlgebraicTopology.singularAction (FundamentalGroup.Concat N x₀)
              (UniversalCover N x₀)).comp
              (Rep.linearization R[T;T⁻¹] (FundamentalGroup.Concat N x₀))))).homology i) Δ) := by
  intro act
  obtain ⟨hE, hp, hdeck⟩ := RefinedNotions.TwistedAlexander.universalCover_deckAction I x₀
  exact ⟨hp.toContinuousConstSMul,
    @isTwistedAlexanderPolynomial_iff_isOrderB_universalCovering N _ R V _ _ _
      (UniversalCover N x₀) _ hE UniversalCover.proj (UniversalCover.basepoint x₀) act
      hp.toContinuousConstSMul hp hdeck φ β ψ hψ ρ hρ i Δ⟩

end Group

section Properties

variable {R : Type} [CommRing R]

/-- **Degree zero** (Friedl–Vidussi, Lemma 2.8 (1)).  For a subgroup `π̃` of `π = π₁(N, x₀)`, of
any index, the twisted Alexander polynomial of degree zero for the representation on `R[π/π̃]` is
`t^d - 1`, where `d` is the divisibility of the restriction of `φ` to `π̃`. -/
theorem isTwistedAlexanderPolynomial_zero_ofMulAction (H : Subgroup (FundamentalGroup N x₀)) :
    IsTwistedAlexanderPolynomial φ
      (Representation.ofMulAction R (FundamentalGroup N x₀) (FundamentalGroup N x₀ ⧸ H)) 0
      (T ((φ.comp H.subtype).divisibility : ℤ) - 1) :=
  (isModuleOrder_iff_isGroupPolynomial φ _ (Nat.zero_le 1) _).mpr
    (isGroupPolynomial_zero_ofMulAction φ H)

/-- **Degree zero for a homomorphism onto a group** (Friedl–Vidussi, Lemma 2.8 (1)).  For a
surjective homomorphism `α : π₁(N, x₀) → G` the twisted Alexander polynomial of degree zero for
the representation on `R[G]` is `t^d - 1`, where `d` is the divisibility of the restriction of
`φ` to the kernel of `α`. -/
theorem isTwistedAlexanderPolynomial_zero_leftRegular {G : Type} [Group G]
    (α : FundamentalGroup N x₀ →* G) (hα : Function.Surjective α) :
    IsTwistedAlexanderPolynomial φ ((Representation.leftRegular R G).comp α) 0
      (T ((φ.comp α.ker.subtype).divisibility : ℤ) - 1) :=
  (isModuleOrder_iff_isGroupPolynomial φ _ (Nat.zero_le 1) _).mpr
    (isGroupPolynomial_zero φ α hα)

/-- **The trivial class.**  For `φ = 0` and the trivial representation the twisted Alexander
polynomial of degree zero is `0`: the module `H₀(N; R[t^{±1}])` is free of rank one.  The source
takes `φ` non-trivial. -/
theorem isTwistedAlexanderPolynomial_zero_one_iff [Nontrivial R] (Δ : R[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial (1 : FundamentalGroup N x₀ →* Multiplicative ℤ)
      (Representation.trivial R (FundamentalGroup N x₀) R) 0 Δ ↔ Δ = 0 := by
  have h0 : IsTwistedAlexanderPolynomial (1 : FundamentalGroup N x₀ →* Multiplicative ℤ)
      (Representation.trivial R (FundamentalGroup N x₀) R) 0 0 := by
    have h := isGroupPolynomial_zero_trivial (R := R)
      (1 : FundamentalGroup N x₀ →* Multiplicative ℤ)
    rw [MonoidHom.divisibility_one, Nat.cast_zero, T_zero, sub_self] at h
    exact (isModuleOrder_iff_isGroupPolynomial (1 : FundamentalGroup N x₀ →* Multiplicative ℤ)
      (Representation.trivial R (FundamentalGroup N x₀) R) (Nat.zero_le 1) _).mpr h
  exact ⟨fun h => zero_dvd_iff.mp (h.2 0 h0.1), fun h => h ▸ h0⟩

/-- **The covering formula** (Friedl–Vidussi, Lemma 2.8, last part), in the degrees `0` and `1`.
Let `q : Y → X` be a covering map and `α` a surjective homomorphism from `π₁(X)` to a group `G`
whose kernel is the image of `π₁(Y)`.  The twisted Alexander polynomials of `X` for the
representation on `R[G]` are the untwisted Alexander polynomials of the covering space `Y`, for
the restriction of the class `φ` to `π₁(Y)`. -/
theorem isTwistedAlexanderPolynomial_leftRegular_iff_covering {X Y G : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [Group G] {q : Y → X} (hq : IsCoveringMap q)
    (y : Y) (φ : FundamentalGroup X (q y) →* Multiplicative ℤ)
    (α : FundamentalGroup X (q y) →* G) (hα : Function.Surjective α)
    (hker : (FundamentalGroup.map ⟨q, hq.continuous⟩ y).range = α.ker) {i : ℕ} (hi : i ≤ 1)
    (Δ : R[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial φ ((Representation.leftRegular R G).comp α) i Δ ↔
      IsTwistedAlexanderPolynomial (φ.comp (FundamentalGroup.map ⟨q, hq.continuous⟩ y))
        (Representation.trivial R (FundamentalGroup Y y) R) i Δ :=
  (isModuleOrder_iff_isGroupPolynomial φ _ hi Δ).trans
    ((isGroupPolynomial_leftRegular_iff_covering hq y φ α hα hker i Δ).trans
      (isModuleOrder_iff_isGroupPolynomial _ _ hi Δ).symm)

/-- **The covering formula in every degree** (Friedl–Vidussi, Lemma 2.8, last part).  Let
`q : Y → X` be a covering map, so that `π' = π₁(Y)` is a subgroup of `π = π₁(X)`, and let `π̃` be
a subgroup of `π'`.  For every `i`, the twisted Alexander polynomials of `X` for the
representation on `R[π/π̃]` are those of the covering space `Y` for the representation on
`R[π'/π̃]` and the restriction of the class `φ`: `Δ^{π/π̃}_{X,φ,i} = Δ^{π'/π̃}_{Y,φ',i}`. -/
theorem isTwistedAlexanderPolynomial_ofMulAction_iff_covering {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {q : Y → X} (hq : IsCoveringMap q) (y : Y)
    (φ : FundamentalGroup X (q y) →* Multiplicative ℤ) (H : Subgroup (FundamentalGroup Y y))
    (i : ℕ) (Δ : R[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial φ (Representation.ofMulAction R (FundamentalGroup X (q y))
        (FundamentalGroup X (q y) ⧸ H.map (FundamentalGroup.map ⟨q, hq.continuous⟩ y))) i Δ ↔
      IsTwistedAlexanderPolynomial (φ.comp (FundamentalGroup.map ⟨q, hq.continuous⟩ y))
        (Representation.ofMulAction R (FundamentalGroup Y y) (FundamentalGroup Y y ⧸ H)) i Δ :=
  isModuleOrder_ofMulAction_iff_of_isCoveringMap hq y φ H i Δ

/-- **The covering formula for a regular covering, in every degree.**  Let `q : Y → X` be a
covering map and `α` a surjective homomorphism from `π₁(X)` to a group `G` whose kernel is the
image of `π₁(Y)`.  For every `i`, the twisted Alexander polynomials of `X` for the
representation on `R[G]` are the untwisted Alexander polynomials of the covering space `Y`, for
the restriction of the class `φ` to `π₁(Y)`. -/
theorem isTwistedAlexanderPolynomial_leftRegular_iff_trivial_covering {X Y G : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [Group G] {q : Y → X} (hq : IsCoveringMap q)
    (y : Y) (φ : FundamentalGroup X (q y) →* Multiplicative ℤ)
    (α : FundamentalGroup X (q y) →* G) (hα : Function.Surjective α)
    (hker : (FundamentalGroup.map ⟨q, hq.continuous⟩ y).range = α.ker) (i : ℕ)
    (Δ : R[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial φ ((Representation.leftRegular R G).comp α) i Δ ↔
      IsTwistedAlexanderPolynomial (φ.comp (FundamentalGroup.map ⟨q, hq.continuous⟩ y))
        (Representation.trivial R (FundamentalGroup Y y) R) i Δ :=
  isModuleOrder_leftRegular_iff_trivial_of_isCoveringMap hq y φ α hα hker i Δ

/-- **The regular representation and the universal cover.**  Let `p : E → N` be a covering map
with `E` simply connected.  For every `i`, the twisted Alexander polynomials of `N` for the
regular representation of `π₁(N)` on its group ring `R[π₁(N)]` are the orders of the singular
homology, in Mathlib's sense, of the universal cover `E` with coefficients in `R[t^{±1}]`: the
covering formula for `π̃ = π' = 1`. -/
theorem isTwistedAlexanderPolynomial_leftRegular_iff_isOrderB_singularHomology {N E : Type}
    [TopologicalSpace N] [TopologicalSpace E] [SimplyConnectedSpace E] {p : E → N}
    (hp : IsCoveringMap p) (e₀ : E) (φ : FundamentalGroup N (p e₀) →* Multiplicative ℤ) (i : ℕ)
    (Δ : R[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial φ (Representation.leftRegular R (FundamentalGroup N (p e₀))) i
        Δ ↔
      Module.IsOrderB R[T;T⁻¹]
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R[T;T⁻¹]) i).obj
          (ModuleCat.of R[T;T⁻¹] (R[T;T⁻¹] ⊗[R] R))).obj (TopCat.of E)) Δ := by
  have hker : (FundamentalGroup.map ⟨p, hp.continuous⟩ e₀).range =
      (MonoidHom.id (FundamentalGroup N (p e₀))).ker := by
    rw [MonoidHom.ker_id, MonoidHom.range_eq_bot_iff]
    exact MonoidHom.ext fun g => by rw [Subsingleton.elim g 1, map_one, MonoidHom.one_apply]
  exact (isTwistedAlexanderPolynomial_leftRegular_iff_trivial_covering hp e₀ φ
    (MonoidHom.id _) Function.surjective_id hker i Δ).trans
      (isTwistedAlexanderPolynomial_iff_isOrderB_singularHomology _ _ i Δ)

/-- **A homomorphism that is not surjective**, in the degrees `0` and `1`.  Let
`α : π₁(N, x₀) → G` have its image in a subgroup `H` of `G` of finite index `k`, and let `R` be a
unique factorisation domain.  The `k`-th power of a twisted Alexander polynomial of `α`, regarded
as a homomorphism to `H`, is a twisted Alexander polynomial of `α`: the group ring `R[G]` is the
direct sum of `k` copies of `R[H]`. -/
theorem isTwistedAlexanderPolynomial_leftRegular_pow_index [IsDomain R]
    [UniqueFactorizationMonoid R] {G : Type} [Group G] (α : FundamentalGroup N x₀ →* G)
    (H : Subgroup G) [H.FiniteIndex] (hH : ∀ g, α g ∈ H) {i : ℕ} (hi : i ≤ 1) {Δ : R[T;T⁻¹]}
    (h : IsTwistedAlexanderPolynomial φ
      ((Representation.leftRegular R H).comp (α.codRestrict H hH)) i Δ) :
    IsTwistedAlexanderPolynomial φ ((Representation.leftRegular R G).comp α) i (Δ ^ H.index) :=
  (isModuleOrder_iff_isGroupPolynomial φ _ hi _).mpr
    (isGroupPolynomial_leftRegular_pow_index φ α H hH i
      ((isModuleOrder_iff_isGroupPolynomial φ _ hi _).mp h))

end Properties

section Circle

/-- **The circle, degree zero.**  Let `g` be the class of the loop that runs once around the
circle in the positive direction, the element that the isomorphism `π₁(S¹) ≃ ℤ` sends to `1`.  For a
representation on `R` in which `g` acts as multiplication by `a`, the twisted Alexander polynomial
of degree zero of the circle is `a t^{φ(g)} - 1`: the module `H₀` is the module of coinvariants, in
which `a t^{φ(g)}` is identified with the identity. -/
theorem isTwistedAlexanderPolynomial_circle_zero {R : Type} [CommRing R] (z : Circle)
    (φ : FundamentalGroup Circle z →* Multiplicative ℤ)
    (ρ : Representation R (FundamentalGroup Circle z) R) (g : FundamentalGroup Circle z)
    (hg : Circle.fundamentalGroupEquiv z g = Multiplicative.ofAdd 1) (a : R)
    (hρ : ∀ v : R, ρ g v = a * v) :
    IsTwistedAlexanderPolynomial φ ρ 0 (C a * T (φ g).toAdd - 1) :=
  isModuleOrder_circle_zero z φ ρ g hg a hρ

/-- **The twisting is seen on the circle.**  For the sign representation on `ℤ`, in which the
positive loop acts as `-1`, and the class `φ` that is the isomorphism `π₁(S¹) ≃ ℤ`, the twisted
Alexander polynomial of degree zero is `t + 1`, and the untwisted value `t - 1` is not one. -/
theorem isTwistedAlexanderPolynomial_circle_zero_sign (z : Circle)
    (ρ : Representation ℤ (FundamentalGroup Circle z) ℤ)
    (hρ : ∀ g, Circle.fundamentalGroupEquiv z g = Multiplicative.ofAdd 1 → ∀ v : ℤ, ρ g v = -v) :
    IsTwistedAlexanderPolynomial (Circle.fundamentalGroupEquiv z).toMonoidHom ρ 0 (T 1 + 1) ∧
      ¬ IsTwistedAlexanderPolynomial (Circle.fundamentalGroupEquiv z).toMonoidHom ρ 0
        (T 1 - 1) := by
  have hg := Circle.fundamentalGroupEquiv_positiveGenerator z
  have h := isTwistedAlexanderPolynomial_circle_zero z
    (Circle.fundamentalGroupEquiv z).toMonoidHom ρ (Circle.positiveGenerator z) hg (-1)
    (fun v => by rw [hρ _ hg, neg_one_mul])
  simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, hg, toAdd_ofAdd, map_neg, map_one,
    neg_one_mul] at h
  have h' : IsTwistedAlexanderPolynomial (Circle.fundamentalGroupEquiv z).toMonoidHom ρ 0
      (T 1 + 1) :=
    Module.IsOrderB.of_associated h ⟨-1, by rw [Units.val_neg, Units.val_one]; ring⟩
  refine ⟨h', fun h'' => ?_⟩
  obtain ⟨c, hc⟩ := (Module.IsOrderB.dvd_dvd h'' h').1
  have h1 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)) hc
  simp [LaurentPolynomial.eval₂_T] at h1

/-- **The direction of `t` is seen on the circle.**  For the representation on the field with
five elements in which the positive loop acts as multiplication by `2`, and the class `φ` that is
the isomorphism `π₁(S¹) ≃ ℤ`, the twisted Alexander polynomial of degree zero is `2 t - 1`, and
`t - 2`, which is `2 t⁻¹ - 1` up to a unit, is not one. -/
theorem isTwistedAlexanderPolynomial_circle_zero_zmod_five (z : Circle)
    (ρ : Representation (ZMod 5) (FundamentalGroup Circle z) (ZMod 5))
    (hρ : ∀ g, Circle.fundamentalGroupEquiv z g = Multiplicative.ofAdd 1 →
      ∀ v : ZMod 5, ρ g v = 2 * v) :
    IsTwistedAlexanderPolynomial (Circle.fundamentalGroupEquiv z).toMonoidHom ρ 0
        (C 2 * T 1 - 1) ∧
      ¬ IsTwistedAlexanderPolynomial (Circle.fundamentalGroupEquiv z).toMonoidHom ρ 0
        (T 1 - C 2) := by
  have hg := Circle.fundamentalGroupEquiv_positiveGenerator z
  have h := isTwistedAlexanderPolynomial_circle_zero z
    (Circle.fundamentalGroupEquiv z).toMonoidHom ρ (Circle.positiveGenerator z) hg 2 (hρ _ hg)
  simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, hg, toAdd_ofAdd] at h
  refine ⟨h, fun h' => ?_⟩
  obtain ⟨c, hc⟩ := (Module.IsOrderB.dvd_dvd h' h).1
  have h1 := congrArg (LaurentPolynomial.eval₂ (RingHom.id (ZMod 5))
    (Units.mkOfMulEqOne (2 : ZMod 5) 3 (by decide))) hc
  simp only [map_sub, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, zpow_one,
    Units.val_mkOfMulEqOne, RingHom.id_apply, map_one, sub_self, zero_mul] at h1
  revert h1
  decide

/-- **A representation that doubles along the positive loop.**  Let `π` be the group of loops of
the circle in which the product `γ δ` is `γ` followed by `δ`, and `a` its positive generator.  Let
`φ(a) = 1` and let `a` act on the rational numbers as multiplication by `2`.  Then `β ⊗ φ` sends `a`
to `2 t`, and the twisted Alexander polynomials of degree zero are the unit multiples of `2 t - 1`;
`t - 2` is not one. -/
theorem isTwistedAlexanderPolynomial_circle_zero_doubling (z : Circle)
    (a : FundamentalGroup.Concat Circle z)
    (ha : Circle.fundamentalGroupEquiv z a.unop = Multiplicative.ofAdd 1)
    (φ : FundamentalGroup.Concat Circle z →* Multiplicative ℤ) (hφ : φ a = Multiplicative.ofAdd 1)
    (β : Representation ℚ (FundamentalGroup.Concat Circle z) ℚ) (hβ : ∀ v : ℚ, β a v = 2 * v)
    (ψ : FundamentalGroup Circle z →* Multiplicative ℤ) (hψ : ∀ γ, ψ γ⁻¹ = φ (MulOpposite.op γ))
    (ρ : Representation ℚ (FundamentalGroup Circle z) ℚ)
    (hρ : ∀ γ, ρ γ⁻¹ = β (MulOpposite.op γ)) (Δ : ℚ[T;T⁻¹]) :
    (IsTwistedAlexanderPolynomial ψ ρ 0 Δ ↔ Associated Δ (2 * T 1 - 1)) ∧
      ¬ IsTwistedAlexanderPolynomial ψ ρ 0 (T 1 - 2) := by
  have hv : ∀ v : ℚ, ρ a.unop v = 1 / 2 * v := fun v => by
    have h1 := map_mul ρ a.unop a.unop⁻¹
    rw [mul_inv_cancel a.unop, map_one] at h1
    have h2 : 1 / 2 * v = ρ a.unop (ρ a.unop⁻¹ (1 / 2 * v)) :=
      LinearMap.congr_fun h1 (1 / 2 * v)
    have h3 : (2 : ℚ) * (1 / 2 * v) = v := by ring
    rw [hρ, MulOpposite.op_unop, hβ, h3] at h2
    exact h2.symm
  have hψa : ψ a.unop = (Multiplicative.ofAdd 1)⁻¹ := by
    have h1 := hψ a.unop
    rw [MulOpposite.op_unop, hφ, map_inv] at h1
    exact inv_eq_iff_eq_inv.mp h1
  have h0 := isTwistedAlexanderPolynomial_circle_zero z ψ ρ a.unop ha (1 / 2) hv
  rw [hψa, toAdd_inv, toAdd_ofAdd] at h0
  have hT : (T (-1) * T 1 : ℚ[T;T⁻¹]) = 1 := by
    rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
  have hC2 : (C (2 : ℚ) : ℚ[T;T⁻¹]) = 2 := by rw [map_ofNat]
  have hC : (C (1 / 2 : ℚ) * C (2 : ℚ) : ℚ[T;T⁻¹]) = 1 := by
    rw [← map_mul, show (1 / 2 * 2 : ℚ) = 1 by norm_num, map_one]
  rw [hC2] at hC
  have hu : (C (1 / 2 : ℚ) * T (-1) * (2 * T 1) : ℚ[T;T⁻¹]) = 1 := by
    rw [mul_mul_mul_comm, hC, hT, one_mul]
  have hA : Associated (C (1 / 2 : ℚ) * T (-1) - 1 : ℚ[T;T⁻¹]) (2 * T 1 - 1) :=
    ⟨Units.mkOfMulEqOne (-(2 * T 1)) (-(C (1 / 2 : ℚ) * T (-1))) (by linear_combination hu), by
      rw [Units.val_mkOfMulEqOne]
      linear_combination (-1) * hu⟩
  have h := isTwistedAlexanderPolynomial_of_associated ψ ρ 0 hA h0
  refine ⟨⟨fun h' => associated_of_isTwistedAlexanderPolynomial ψ ρ 0 h' h,
    fun h' => isTwistedAlexanderPolynomial_of_associated ψ ρ 0 h'.symm h⟩, fun h' => ?_⟩
  obtain ⟨c, hc⟩ := (Module.IsOrderB.dvd_dvd h' h).2
  have h1 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℚ)
    (Units.mk0 (1 / 2 : ℚ) (by norm_num))) hc
  simp only [map_sub, map_mul, map_ofNat, map_one, LaurentPolynomial.eval₂_T, zpow_one,
    Units.val_mk0] at h1
  norm_num at h1

/-- The representations of the last two tests exist: every unit `a` of `R` is the action of the
positive loop in a representation of `π₁(S¹)` on `R`, and then `a t - 1` is the twisted Alexander
polynomial of degree zero for the class `φ` that is the isomorphism `π₁(S¹) ≃ ℤ`. -/
theorem exists_representation_circle {R : Type} [CommRing R] (z : Circle) (a : Rˣ) :
    ∃ ρ : Representation R (FundamentalGroup Circle z) R,
      (∀ g, Circle.fundamentalGroupEquiv z g = Multiplicative.ofAdd 1 →
        ∀ v : R, ρ g v = (a : R) * v) ∧
      IsTwistedAlexanderPolynomial (Circle.fundamentalGroupEquiv z).toMonoidHom ρ 0
        (C (a : R) * T 1 - 1) := by
  obtain ⟨σ, hσ⟩ := exists_representation_int_rankOne a
  have hv : ∀ g, Circle.fundamentalGroupEquiv z g = Multiplicative.ofAdd 1 → ∀ w : R,
      (σ.comp (Circle.fundamentalGroupEquiv z).toMonoidHom) g w = (a : R) * w :=
    fun g hg w => by
      change σ (Circle.fundamentalGroupEquiv z g) w = _
      rw [hg, hσ]
  refine ⟨σ.comp (Circle.fundamentalGroupEquiv z).toMonoidHom, hv, ?_⟩
  have hg := Circle.fundamentalGroupEquiv_positiveGenerator z
  have h := isTwistedAlexanderPolynomial_circle_zero z
    (Circle.fundamentalGroupEquiv z).toMonoidHom
    (σ.comp (Circle.fundamentalGroupEquiv z).toMonoidHom) (Circle.positiveGenerator z) hg (a : R)
    (hv _ hg)
  simpa only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, hg, toAdd_ofAdd] using h

/-- **The circle, degree one.**  For a non-trivial class `φ`, a homomorphism `α` from `π₁(S¹)`
to a group `G` and a domain `R`, the twisted Alexander polynomials of degree one of the circle
for the representation on `R[G]` are the units of `R[t^{±1}]`: the twisted Alexander module is
zero. -/
theorem isTwistedAlexanderPolynomial_circle_one_iff_isUnit {R G : Type} [CommRing R] [IsDomain R]
    [Group G] (z : Circle) (φ : FundamentalGroup Circle z →* Multiplicative ℤ) (hφ : φ ≠ 1)
    (α : FundamentalGroup Circle z →* G) (Δ : R[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial φ ((Representation.leftRegular R G).comp α) 1 Δ ↔ IsUnit Δ := by
  refine (isModuleOrder_iff_isGroupPolynomial φ _ le_rfl Δ).trans
    (isGroupPolynomial_iff_isUnit_of_zpowers φ α (Circle.positiveGenerator z)
      (Circle.mem_zpowers_positiveGenerator z) (fun h => hφ ?_) Δ)
  refine MonoidHom.ext fun x => ?_
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (Circle.mem_zpowers_positiveGenerator z x)
  rw [map_zpow, h, one_zpow, MonoidHom.one_apply]

/-- The polynomial `t - 1` is not a twisted Alexander polynomial of degree one of the circle,
for the class `φ` that is the isomorphism `π₁(S¹) ≃ ℤ` and any homomorphism `α`. -/
theorem not_isTwistedAlexanderPolynomial_circle_one_T_sub_one {G : Type} [Group G] (z : Circle)
    (α : FundamentalGroup Circle z →* G) :
    ¬ IsTwistedAlexanderPolynomial (Circle.fundamentalGroupEquiv z).toMonoidHom
      ((Representation.leftRegular ℤ G).comp α) 1 (T 1 - 1) := by
  rw [isTwistedAlexanderPolynomial_circle_one_iff_isUnit z _ (fun h => ?_) α]
  · exact not_isUnit_T_one_sub_one
  · have h1 := congrArg (fun f : FundamentalGroup Circle z →* Multiplicative ℤ =>
      f (Circle.positiveGenerator z)) h
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
      Circle.fundamentalGroupEquiv_positiveGenerator, MonoidHom.one_apply] at h1
    exact absurd (congrArg Multiplicative.toAdd h1) (by simp)

/-- **The circle, degrees at least two.**  For every commutative ring `R`, every representation
and every class `φ`, the twisted Alexander polynomials of degree `i ≥ 2` of the circle are the
units of `R[t^{±1}]`: the universal cover of the circle is the real line. -/
theorem isTwistedAlexanderPolynomial_circle_iff_isUnit_of_two_le {R V : Type} [CommRing R]
    [AddCommGroup V] [Module R V] (z : Circle) (φ : FundamentalGroup Circle z →* Multiplicative ℤ)
    (ρ : Representation R (FundamentalGroup Circle z) V) (i : ℕ) (hi : 2 ≤ i) (Δ : R[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial φ ρ i Δ ↔ IsUnit Δ := by
  have : Subsingleton (TwistedAlexanderB.module φ ρ i) :=
    AlgebraicTopology.subsingleton_circleTwistedHomology_of_two_le z
      (Rep.of (coefficientRep φ ρ)) i hi
  exact Module.isOrder_iff_isUnit_of_subsingleton

end Circle

section KnotGroups

/-- **A space with the group of the trefoil knot.**  Let `e` be an isomorphism of `π₁(N, x₀)`
with the group `⟨a, b | a b a = b a b⟩`, and let `φ` send both generators to `1`.  The twisted
Alexander polynomials of degree one of `N` for the trivial representation are the unit multiples
of `t² - t + 1`, the Alexander polynomial of the trefoil knot; it is monic of breadth `2`. -/
theorem isTwistedAlexanderPolynomial_trefoil_iff
    (e : FundamentalGroup N x₀ ≃* PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 *
      FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} :
        Set (FreeGroup (Fin 2))))
    (hφ : ∀ i, φ (e.symm (PresentedGroup.of i)) = Multiplicative.ofAdd 1) (Δ : ℤ[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial φ (Representation.trivial ℤ _ ℤ) 1 Δ ↔
      Associated Δ (T 2 - T 1 + 1) := by
  have hφ' : (φ.comp e.symm.toMonoidHom).comp e.toMonoidHom = φ :=
    MonoidHom.ext fun x => by simp
  have h := isGroupPolynomial_congr (Representation.trivial ℤ (FundamentalGroup N x₀) ℤ) e
    (LinearEquiv.refl ℤ ℤ) (φ.comp e.symm.toMonoidHom) (Representation.trivial ℤ _ ℤ)
    (fun _ _ => rfl) 1 Δ
  rw [hφ'] at h
  exact ((isModuleOrder_iff_isGroupPolynomial φ _ le_rfl Δ).trans h).trans
    (isGroupPolynomial_trefoil_iff _ (fun i => by simpa using hφ i) _)

/-- **A space with the group of the knot `5_2`**, which is not fibred.  Let `e` be an isomorphism
of `π₁(N, x₀)` with the group `⟨a, b | w a = b w⟩`, `w = a b a⁻¹ b⁻¹ a b`, and let `φ` send both
generators to `1`.  The twisted Alexander polynomials of degree one of `N` for the trivial
representation are the unit multiples of `2 t² - 3 t + 2`, and none of them is monic. -/
theorem isTwistedAlexanderPolynomial_fiveTwo_iff
    (e : FundamentalGroup N x₀ ≃* PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 *
      (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0 *
      (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))))
    (hφ : ∀ i, φ (e.symm (PresentedGroup.of i)) = Multiplicative.ofAdd 1) (Δ : ℤ[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial φ (Representation.trivial ℤ _ ℤ) 1 Δ ↔
      Associated Δ (C 2 * T 2 - C 3 * T 1 + C 2) := by
  have hφ' : (φ.comp e.symm.toMonoidHom).comp e.toMonoidHom = φ :=
    MonoidHom.ext fun x => by simp
  have h := isGroupPolynomial_congr (Representation.trivial ℤ (FundamentalGroup N x₀) ℤ) e
    (LinearEquiv.refl ℤ ℤ) (φ.comp e.symm.toMonoidHom) (Representation.trivial ℤ _ ℤ)
    (fun _ _ => rfl) 1 Δ
  rw [hφ'] at h
  exact ((isModuleOrder_iff_isGroupPolynomial φ _ le_rfl Δ).trans h).trans
    (isGroupPolynomial_fiveTwo_iff _ (fun i => by simpa using hφ i) _)

/-- No twisted Alexander polynomial of degree one of a space with the group of the knot `5_2`,
for the class that sends both generators to `1` and the trivial representation, is monic. -/
theorem not_isMonic_of_isTwistedAlexanderPolynomial_fiveTwo
    (e : FundamentalGroup N x₀ ≃* PresentedGroup ({FreeGroup.of 0 * FreeGroup.of 1 *
      (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 *
      (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0 *
      (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹} : Set (FreeGroup (Fin 2))))
    (hφ : ∀ i, φ (e.symm (PresentedGroup.of i)) = Multiplicative.ofAdd 1) (Δ : ℤ[T;T⁻¹])
    (hΔ : IsTwistedAlexanderPolynomial φ (Representation.trivial ℤ _ ℤ) 1 Δ) : ¬ Δ.IsMonic := by
  have h := (isTwistedAlexanderPolynomial_fiveTwo_iff φ e hφ Δ).mp hΔ
  rw [LaurentPolynomial.isMonic_iff_of_associated h]
  exact LaurentPolynomial.not_isMonic_fiveTwo

/-- **A value that is not symmetric in `t` and `t⁻¹`.**  Let `e` be an isomorphism of `π₁(N, x₀)`
with the Baumslag–Solitar group `⟨a, s | s a s⁻¹ = a²⟩`, and let `φ(a) = 0` and `φ(s) = 1`.  The
twisted Alexander polynomials of degree one of `N` for the trivial representation are the unit
multiples of `2 t - 1`, and `t - 2` is not one. -/
theorem isTwistedAlexanderPolynomial_baumslagSolitar_iff
    (e : FundamentalGroup N x₀ ≃* PresentedGroup ({FreeGroup.of 1 * FreeGroup.of 0 *
      (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 0)⁻¹} : Set (FreeGroup (Fin 2))))
    (h0 : φ (e.symm (PresentedGroup.of 0)) = 1)
    (h1 : φ (e.symm (PresentedGroup.of 1)) = Multiplicative.ofAdd 1) (Δ : ℤ[T;T⁻¹]) :
    (IsTwistedAlexanderPolynomial φ (Representation.trivial ℤ _ ℤ) 1 Δ ↔
      Associated Δ (2 * T 1 - 1)) ∧
      ¬ IsTwistedAlexanderPolynomial φ (Representation.trivial ℤ _ ℤ) 1 (T 1 - 2) := by
  have hφ' : (φ.comp e.symm.toMonoidHom).comp e.toMonoidHom = φ :=
    MonoidHom.ext fun x => by simp
  have h : ∀ Δ : ℤ[T;T⁻¹], IsTwistedAlexanderPolynomial φ (Representation.trivial ℤ _ ℤ) 1 Δ ↔
      Associated Δ (2 * T 1 - 1) := fun Δ => by
    have h := isGroupPolynomial_congr (Representation.trivial ℤ (FundamentalGroup N x₀) ℤ) e
      (LinearEquiv.refl ℤ ℤ) (φ.comp e.symm.toMonoidHom) (Representation.trivial ℤ _ ℤ)
      (fun _ _ => rfl) 1 Δ
    rw [hφ'] at h
    exact ((isModuleOrder_iff_isGroupPolynomial φ _ le_rfl Δ).trans h).trans
      (isGroupPolynomial_baumslagSolitar_iff _ h0 h1 _)
  exact ⟨h Δ, fun h' => not_associated_T_one_sub_two ((h _).mp h')⟩

end KnotGroups

section Alexander

/-- **The Alexander module.**  For a class `φ` onto the integers and the trivial representation, the
twisted Alexander polynomials of degree one of `N` are the orders of the kernel of `φ` made abelian,
on which `t` acts as the conjugation `k ↦ g⁻¹ k g` by an element `g` of Mathlib's group with
`φ(g) = 1`: the Alexander module of the class `-φ`. -/
theorem isTwistedAlexanderPolynomial_one_iff_isOrderB_alexanderModule (hφ : Function.Surjective φ)
    (Δ : ℤ[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial φ (Representation.trivial ℤ _ ℤ) 1 Δ ↔
      Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ⁻¹ (Alexander.surjective_inv hφ)) Δ :=
  (isModuleOrder_iff_isGroupPolynomial φ _ le_rfl Δ).trans
    (isGroupPolynomial_one_iff_isOrder_alexanderModule_inv φ hφ Δ)

/-- **The untwisted polynomial of degree one is the Alexander polynomial.**  A Laurent polynomial
`Δ` is an Alexander polynomial of a space `C` with infinite cyclic first homology exactly when
it is a twisted Alexander polynomial of degree one of `C`, for the trivial representation and a
class `φ` that identifies the first homology with `ℤ`. -/
theorem isAlexanderPolynomial_iff_exists_isTwistedAlexanderPolynomial (C : Type)
    [TopologicalSpace C] (Δ : ℤ[T;T⁻¹]) :
    Alexander.IsAlexanderPolynomial C Δ ↔ PathConnectedSpace C ∧
      ∃ (x : C) (φ : FundamentalGroup C x →* Multiplicative ℤ), Function.Surjective φ ∧
        φ.ker = commutator (FundamentalGroup C x) ∧
          IsTwistedAlexanderPolynomial φ (Representation.trivial ℤ _ ℤ) 1 Δ := by
  refine ⟨fun ⟨hC, x, φ, hφ, hker, hΔ⟩ => ⟨hC, x, φ⁻¹, Alexander.surjective_inv hφ,
      (Alexander.ker_inv φ).trans hker, ?_⟩, fun ⟨hC, x, φ, hφ, hker, hΔ⟩ => ⟨hC, x, φ⁻¹,
      Alexander.surjective_inv hφ, (Alexander.ker_inv φ).trans hker,
      (isTwistedAlexanderPolynomial_one_iff_isOrderB_alexanderModule φ hφ Δ).1 hΔ⟩⟩
  refine (isTwistedAlexanderPolynomial_one_iff_isOrderB_alexanderModule φ⁻¹
    (Alexander.surjective_inv hφ) Δ).2 ?_
  exact (Alexander.isOrder_congr φ hφ φ⁻¹⁻¹ _ (MulEquiv.refl _)
    (MonoidHom.ext fun g => inv_inv (φ g)) Δ).1 hΔ

/-- **A closed fibred 3-manifold.**  For the torus bundle over the circle with monodromy
`!![0, -1; 1, 1]` and a class `φ` that identifies its first homology with `ℤ`, the twisted
Alexander polynomials of degree one for the trivial representation are the unit multiples of
`t² - t + 1`, which is monic of breadth `2`: the value `|G| ‖φ‖_T + (1 + b₃) div φ = 0 + 2 · 1`
of the degree formula for a closed manifold fibred by tori and a primitive class. -/
theorem exists_isTwistedAlexanderPolynomial_torusBundle_iff :
    ∃ (x : Alexander.TorusBundle.Space)
      (φ : FundamentalGroup Alexander.TorusBundle.Space x →* Multiplicative ℤ),
      Function.Surjective φ ∧
        φ.ker = commutator (FundamentalGroup Alexander.TorusBundle.Space x) ∧
          (∀ Δ : ℤ[T;T⁻¹], IsTwistedAlexanderPolynomial φ (Representation.trivial ℤ _ ℤ) 1 Δ ↔
              Associated Δ (T 2 - T 1 + 1)) ∧
          (T 2 - T 1 + 1 : ℤ[T;T⁻¹]).IsMonic ∧ (T 2 - T 1 + 1 : ℤ[T;T⁻¹]).breadth = 2 := by
  obtain ⟨x, φ, hφ, hker, h⟩ := exists_isGroupPolynomial_torusBundle_iff
  exact ⟨x, φ, hφ, hker,
    fun Δ => (isModuleOrder_iff_isGroupPolynomial φ _ le_rfl Δ).trans (h Δ),
    LaurentPolynomial.isMonic_trefoil, LaurentPolynomial.breadth_trefoil⟩

/-- **The homology of the infinite cyclic covering.**  Let `p : E → X` be a covering map that is
the quotient by an action of the group of integers on a path connected space `E`, and let `e` be
a point of `E`.  Then the fundamental group of `X` at `p e` has a surjective homomorphism `ψ`
onto the integers whose kernel is the image of the fundamental group of `E` and whose value on a
loop `γ` is `k` when the lift of `γ` that starts at `e` ends at `k +ᵥ e`; the twisted
Alexander module of degree one of `(X, ψ)` for the trivial representation is isomorphic to the
first singular homology of `E` with integer coefficients, by an isomorphism of abelian groups
under which multiplication by `t` is the map induced by `y ↦ 1 +ᵥ y`; and the degree of a non-zero
twisted Alexander polynomial of degree one of `(X, ψ)` is the rank of the first homology of `E`. -/
theorem exists_addEquiv_module_singularHomology_covering {E X : Type} [TopologicalSpace E]
    [TopologicalSpace X] [AddAction ℤ E] {p : E → X} (hp : IsAddQuotientCoveringMap p ℤ)
    [PathConnectedSpace E] (e : E) :
    ∃ ψ : FundamentalGroup X (p e) →* Multiplicative ℤ, Function.Surjective ψ ∧
      ψ.ker = (FundamentalGroup.map ⟨p, hp.continuous⟩ e).range ∧
      (∀ (γ : Path (p e) (p e)) (k : ℤ) (c : Path e (k +ᵥ e)), (∀ t, p (c t) = γ t) →
        ψ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = Multiplicative.ofAdd k) ∧
      (∃ Φ : TwistedAlexanderB.module ψ
            (Representation.trivial ℤ (FundamentalGroup X (p e)) ℤ) 1 ≃+
          (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj
            (ModuleCat.of ℤ ℤ)).obj (TopCat.of E)),
        ∀ m, Φ ((T 1 : ℤ[T;T⁻¹]) • m) =
          (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj
            (ModuleCat.of ℤ ℤ)).map
              (TopCat.ofHom ⟨fun y : E => (1 : ℤ) +ᵥ y, hp.continuous_const_vadd 1⟩)).hom
            (Φ m)) ∧
      ∀ Δ : ℤ[T;T⁻¹], IsTwistedAlexanderPolynomial ψ (Representation.trivial ℤ _ ℤ) 1 Δ →
        Δ ≠ 0 → Δ.breadth = (Module.finrank ℤ
          (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj
            (ModuleCat.of ℤ ℤ)).obj (TopCat.of E)) : ℕ) := by
  obtain ⟨Φ, hΦ⟩ := exists_addEquiv_singularHomology_covering hp e
  let f := moduleLinearEquivGroupModule (Hurewicz.monodromyInt hp e)
    (Representation.trivial ℤ (FundamentalGroup X (p e)) ℤ) 1 le_rfl
  refine ⟨Hurewicz.monodromyInt hp e, Hurewicz.monodromyInt_surjective hp e,
    Hurewicz.ker_monodromyInt hp e, Hurewicz.monodromyInt_fromPath_of_lift hp e,
    ⟨f.toAddEquiv.trans Φ, fun m => (congrArg Φ (f.map_smul _ _)).trans (hΦ _)⟩,
    fun Δ hΔ h0 => ?_⟩
  rw [(breadth_eq_finrank_module_of_isTwistedAlexanderPolynomial _ _ 1 hΔ h0).2]
  exact congrArg _ (LinearEquiv.finrank_eq (f.toAddEquiv.trans Φ).toIntLinearEquiv)

end Alexander

section Invariance

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

/-- **Independence of the base point.**  Let `p` be a path from `x₀` to `x₁` and let `φ`, `ρ` be
a class and a representation of the fundamental group at `x₁`.  The twisted Alexander
polynomials at the base point `x₀`, for `φ` and `ρ` pulled back along the isomorphism
`g ↦ p⁻¹ · g · p` of the fundamental groups, are the twisted Alexander polynomials at `x₁`. -/
theorem isTwistedAlexanderPolynomial_comp_mulEquivOfPath_iff {x₀ x₁ : N} (p : Path x₀ x₁)
    (φ : FundamentalGroup N x₁ →* Multiplicative ℤ)
    (ρ : Representation R (FundamentalGroup N x₁) V) (i : ℕ) (Δ : R[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial
        (φ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom)
        (ρ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom) i Δ ↔
      IsTwistedAlexanderPolynomial φ ρ i Δ :=
  isModuleOrder_basePoint_iff p φ ρ i Δ

/-- **Invariance under homeomorphisms.**  For a homeomorphism `h : N ≃ₜ N'` and a class `φ` and
a representation `ρ` of the fundamental group of `N'` at `h x₀`, the twisted Alexander
polynomials of `N` for the pull-backs of `φ` and `ρ` along `h` are those of `N'`. -/
theorem isTwistedAlexanderPolynomial_comp_map_homeomorph_iff {N' : Type} [TopologicalSpace N']
    (h : N ≃ₜ N') (x₀ : N) (φ : FundamentalGroup N' (h x₀) →* Multiplicative ℤ)
    (ρ : Representation R (FundamentalGroup N' (h x₀)) V) (i : ℕ) (Δ : R[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial (φ.comp (FundamentalGroup.map (h : C(N, N')) x₀))
        (ρ.comp (FundamentalGroup.map (h : C(N, N')) x₀)) i Δ ↔
      IsTwistedAlexanderPolynomial φ ρ i Δ :=
  isModuleOrder_homeomorph_iff h x₀ φ ρ i Δ

end Invariance

section SphereBundle

variable {x₀ : Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
  (φ : FundamentalGroup (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x₀ →*
    Multiplicative ℤ)
  {z : FundamentalGroup (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x₀}

/-- **The closed 3-manifold `S¹ × S²`, degree two** (Friedl–Vidussi, Lemma 2.8 (2), with
`b₃ = 1`).  For a generator `z` of the fundamental group, a class `φ` with `d = φ(z) ≠ 0` and
the trivial representation on `ℤ`, the twisted Alexander polynomials of degree two of `S¹ × S²`
are the unit multiples of `t^d - 1`. -/
theorem isTwistedAlexanderPolynomial_circle_prod_sphere_two_iff
    (hz : ∀ g, g ∈ Subgroup.zpowers z) (hd : φ z ≠ 1) (Δ : ℤ[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial φ (Representation.trivial ℤ _ ℤ) 2 Δ ↔
      Associated Δ (T (φ z).toAdd - 1) :=
  isModuleOrder_circle_prod_sphere_iff φ le_rfl hz hd Δ

/-- **`S¹ × S²`, the other positive degrees** (Friedl–Vidussi, Lemma 2.8 (3) for `j ≥ 3`).  The
twisted Alexander polynomials of `S¹ × S²` of the degrees `j ≠ 0, 2` are the units. -/
theorem isTwistedAlexanderPolynomial_circle_prod_sphere_two_iff_isUnit
    (hz : ∀ g, g ∈ Subgroup.zpowers z) (hd : φ z ≠ 1) {j : ℕ} (hj : j ≠ 0) (hj2 : j ≠ 2)
    (Δ : ℤ[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial φ (Representation.trivial ℤ _ ℤ) j Δ ↔ IsUnit Δ :=
  isModuleOrder_circle_prod_sphere_iff_isUnit φ le_rfl hz hd hj hj2 Δ

/-- **Why `S¹ × S²` is excluded from the degree formula.**  Every twisted Alexander polynomial
of degree one of `S¹ × S²`, for a non-zero class and the trivial representation, has breadth
`0`; the degree formula for fibred classes would give `(1 + b₃) div φ = 2 |d|`. -/
theorem breadth_eq_zero_of_isTwistedAlexanderPolynomial_circle_prod_sphere_two
    (hz : ∀ g, g ∈ Subgroup.zpowers z) (hd : φ z ≠ 1) {Δ : ℤ[T;T⁻¹]}
    (hΔ : IsTwistedAlexanderPolynomial φ (Representation.trivial ℤ _ ℤ) 1 Δ) :
    Δ.breadth = 0 := by
  have hu := (isTwistedAlexanderPolynomial_circle_prod_sphere_two_iff_isUnit φ hz hd
    one_ne_zero (by decide) Δ).mp hΔ
  rw [LaurentPolynomial.breadth_eq_of_associated (associated_one_iff_isUnit.mpr hu),
    ← T_zero, LaurentPolynomial.breadth_T]

/-- **The space is not its fundamental group in degree two.**  For `S¹ × S²` the polynomial
`t^d - 1`, which is a twisted Alexander polynomial of degree two of the space, is not an order
of the second homology of the fundamental group, which is infinite cyclic and has no homology
in degree two. -/
theorem not_isOrderB_groupHomology_circle_prod_sphere_two
    (hz : ∀ g, g ∈ Subgroup.zpowers z) (hd : φ z ≠ 1) :
    IsTwistedAlexanderPolynomial φ (Representation.trivial ℤ _ ℤ) 2 (T (φ z).toAdd - 1) ∧
      ¬ Module.IsOrderB ℤ[T;T⁻¹]
        (groupHomology (Rep.of (coefficientRep φ (Representation.trivial ℤ _ ℤ))) 2)
        (T (φ z).toAdd - 1) :=
  isModuleOrder_and_not_isGroupPolynomial_circle_prod_sphere_two φ hz hd

/-- The last four tests are not vacuous: `S¹ × S²` has a surjective class `φ` for which, with
the trivial representation on `ℤ`, `t - 1` is a twisted Alexander polynomial of degree two and
`1` is one of degree one and one of degree three. -/
theorem exists_surjective_isTwistedAlexanderPolynomial_circle_prod_sphere_two
    (x₀ : Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ φ : FundamentalGroup (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x₀ →*
        Multiplicative ℤ,
      Function.Surjective φ ∧
      IsTwistedAlexanderPolynomial φ (Representation.trivial ℤ _ ℤ) 2 (T 1 - 1) ∧
      IsTwistedAlexanderPolynomial φ (Representation.trivial ℤ _ ℤ) 1 1 ∧
      IsTwistedAlexanderPolynomial φ (Representation.trivial ℤ _ ℤ) 3 1 :=
  exists_isModuleOrder_circle_prod_sphere_two x₀

end SphereBundle

section Rational

open scoped ModuleCat

/-- **Lemma 2.9 with rational coefficients**, in the degrees `0` and `1`.  Let `X` be a set with
an action of `π = π₁(N, x₀)`, for instance `π/π̃` for a subgroup `π̃`.  If a twisted Alexander
polynomial `Δ` of `N` for the representation on `ℤ[X]` is non-zero, then its image is a twisted
Alexander polynomial for the representation on `ℚ[X]`, the module `H_i(N; ℚ[X][t^{±1}])` is a
torsion module over `ℚ[t^{±1}]`, and its dimension over `ℚ` is the degree of `Δ`. -/
theorem isTorsion_and_breadth_eq_finrank_module_ofMulAction_rat' (X : Type)
    [MulAction (FundamentalGroup N x₀) X] {i : ℕ} (hi : i ≤ 1) {Δ : ℤ[T;T⁻¹]}
    (h : IsTwistedAlexanderPolynomial φ (Representation.ofMulAction ℤ _ X) i Δ) (h0 : Δ ≠ 0) :
    IsTwistedAlexanderPolynomial φ (Representation.ofMulAction ℚ _ X) i
        (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ) ∧
      Module.IsTorsion ℚ[T;T⁻¹]
        (TwistedAlexanderB.module φ (Representation.ofMulAction ℚ _ X) i) ∧
      Δ.breadth =
        (Module.finrank ℚ (TwistedAlexanderB.module φ (Representation.ofMulAction ℚ _ X) i) :
          ℕ) := by
  obtain ⟨h1, h2, h3⟩ := isTorsion_and_breadth_eq_finrank_module_ofMulAction_rat φ i X
    ((isModuleOrder_iff_isGroupPolynomial φ _ hi Δ).mp h) h0
  let e := moduleLinearEquivGroupModule φ (Representation.ofMulAction ℚ _ X) i hi
  refine ⟨(isModuleOrder_iff_isGroupPolynomial φ _ hi _).mpr h1, fun x => ?_, ?_⟩
  · obtain ⟨a, ha⟩ := @h2 (e x)
    refine ⟨a, e.injective ?_⟩
    rw [map_zero, ← ha]
    exact map_smul e (a : ℚ[T;T⁻¹]) x
  · rw [h3]
    exact congrArg _ (LinearEquiv.finrank_eq (e.restrictScalars ℚ)).symm

end Rational

section ThreeTorus

variable {R : Type} [CommRing R] [IsDomain R]
  (φ : FundamentalGroup (Circle × Circle × Circle) (1, 1, 1) →* Multiplicative ℤ) {d : ℤ}

omit [IsDomain R] in
/-- **The 3-torus is aspherical.**  The twisted Alexander polynomials of every degree of the
3-torus `S¹ × S¹ × S¹`, a closed 3-manifold covered by the 3-space, are the orders of the
homology of its fundamental group. -/
theorem isTwistedAlexanderPolynomial_threeTorus_iff_isOrderB_groupHomology {V : Type}
    [AddCommGroup V] [Module R V]
    (ρ : Representation R (FundamentalGroup (Circle × Circle × Circle) (1, 1, 1)) V) (i : ℕ)
    (Δ : R[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial φ ρ i Δ ↔
      Module.IsOrderB R[T;T⁻¹] (groupHomology (Rep.of (coefficientRep φ ρ)) i) Δ :=
  isModuleOrder_torusThree_iff_isGroupPolynomial φ ρ i Δ

/-- **The 3-torus, degree zero** (Friedl–Vidussi, Lemma 2.8 (1)).  Let `φ` be `d ≠ 0` times the
winding number of the first coordinate, a class of divisibility `|d|`.  The twisted Alexander
polynomials of degree zero of the 3-torus for the trivial representation over a domain are the
unit multiples of `t^d - 1`. -/
theorem isTwistedAlexanderPolynomial_threeTorus_zero_iff (hd : d ≠ 0)
    (hφ : ∀ g, φ g = Circle.fundamentalGroupEquiv 1
      (FundamentalGroup.map ContinuousMap.fst (1, 1, 1) g) ^ d) (Δ : R[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial φ (Representation.trivial R _ R) 0 Δ ↔
      Associated Δ (T d - 1) := by
  obtain rfl : φ = torusThreeClass d := MonoidHom.ext hφ
  exact isModuleOrder_torusThree_zero_iff hd Δ

/-- **The 3-torus, degree one.**  For the class `φ` that is `d ≠ 0` times the winding number of
the first coordinate and the trivial representation over a domain, the twisted Alexander
polynomials of degree one of the 3-torus are the unit multiples of `(t^d - 1)²`; the polynomial
`t^d - 1` of the degrees zero and two is not one of them. -/
theorem isTwistedAlexanderPolynomial_threeTorus_one_iff (hd : d ≠ 0)
    (hφ : ∀ g, φ g = Circle.fundamentalGroupEquiv 1
      (FundamentalGroup.map ContinuousMap.fst (1, 1, 1) g) ^ d) (Δ : R[T;T⁻¹]) :
    (IsTwistedAlexanderPolynomial φ (Representation.trivial R _ R) 1 Δ ↔
      Associated Δ ((T d - 1) ^ 2)) ∧
      ¬ IsTwistedAlexanderPolynomial φ (Representation.trivial R _ R) 1 (T d - 1) := by
  obtain rfl : φ = torusThreeClass d := MonoidHom.ext hφ
  exact ⟨isModuleOrder_torusThree_one_iff hd Δ, not_isModuleOrder_torusThree_one hd⟩

/-- **The 3-torus, degree two** (Friedl–Vidussi, Lemma 2.8 (2), with `b₃ = 1`).  For the class
`φ` that is `d ≠ 0` times the winding number of the first coordinate and the trivial
representation over a domain, the twisted Alexander polynomials of degree two of the 3-torus
are the unit multiples of `t^d - 1`, and `1` is not one of them. -/
theorem isTwistedAlexanderPolynomial_threeTorus_two_iff (hd : d ≠ 0)
    (hφ : ∀ g, φ g = Circle.fundamentalGroupEquiv 1
      (FundamentalGroup.map ContinuousMap.fst (1, 1, 1) g) ^ d) (Δ : R[T;T⁻¹]) :
    (IsTwistedAlexanderPolynomial φ (Representation.trivial R _ R) 2 Δ ↔
      Associated Δ (T d - 1)) ∧
      ¬ IsTwistedAlexanderPolynomial φ (Representation.trivial R _ R) 2 1 := by
  obtain rfl : φ = torusThreeClass d := MonoidHom.ext hφ
  exact ⟨isModuleOrder_torusThree_two_iff hd Δ, not_isModuleOrder_torusThree_two_one hd⟩

/-- **The 3-torus, degrees at least three** (Friedl–Vidussi, Lemma 2.8 (3)).  For the class `φ`
that is `d ≠ 0` times the winding number of the first coordinate and the trivial representation
over a domain, the twisted Alexander polynomials of the degrees `i ≥ 3` of the 3-torus are the
units. -/
theorem isTwistedAlexanderPolynomial_threeTorus_iff_isUnit (hd : d ≠ 0)
    (hφ : ∀ g, φ g = Circle.fundamentalGroupEquiv 1
      (FundamentalGroup.map ContinuousMap.fst (1, 1, 1) g) ^ d) {i : ℕ} (hi : 2 < i)
    (Δ : R[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial φ (Representation.trivial R _ R) i Δ ↔ IsUnit Δ := by
  obtain rfl : φ = torusThreeClass d := MonoidHom.ext hφ
  exact isModuleOrder_torusThree_iff_isUnit hd hi Δ

omit [IsDomain R] in
/-- **The covering formula on the 3-torus, in every degree** (Friedl–Vidussi, Lemma 2.8, last
part).  Let `φ` be `d` times the winding number of the first coordinate, `α` the reduction of
that winding number modulo `n`, a homomorphism onto `ℤ/n`, and `ψ` the class `n φ`, which is
`n d` times the winding number.  The twisted Alexander polynomials of `(T³, φ)` for the
representation on `R[ℤ/n]` are the untwisted Alexander polynomials of `(T³, ψ)`: the covering
of the 3-torus that belongs to the kernel of `α` is a 3-torus, on which `φ` restricts to `ψ`. -/
theorem isTwistedAlexanderPolynomial_threeTorus_zmod_iff (n : ℕ) [NeZero n]
    (α : FundamentalGroup (Circle × Circle × Circle) (1, 1, 1) →* Multiplicative (ZMod n))
    (ψ : FundamentalGroup (Circle × Circle × Circle) (1, 1, 1) →* Multiplicative ℤ)
    (hφ : ∀ g, φ g = Circle.fundamentalGroupEquiv 1
      (FundamentalGroup.map ContinuousMap.fst (1, 1, 1) g) ^ d)
    (hα : ∀ g, α g = Multiplicative.ofAdd (((Circle.fundamentalGroupEquiv 1
      (FundamentalGroup.map ContinuousMap.fst (1, 1, 1) g)).toAdd : ℤ) : ZMod n))
    (hψ : ∀ g, ψ g = φ g ^ n) (i : ℕ) (Δ : R[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial φ
        ((Representation.leftRegular R (Multiplicative (ZMod n))).comp α) i Δ ↔
      IsTwistedAlexanderPolynomial ψ (Representation.trivial R _ R) i Δ := by
  obtain rfl : φ = torusThreeClass d := MonoidHom.ext hφ
  obtain rfl : α = torusThreeReduction n := MonoidHom.ext hα
  obtain rfl : ψ = torusThreeClass ((n : ℤ) * d) := MonoidHom.ext fun g => (hψ g).trans (by
    change (Circle.fundamentalGroupEquiv 1
      (FundamentalGroup.map ContinuousMap.fst (1, 1, 1) g) ^ d) ^ n = _ ^ ((n : ℤ) * d)
    rw [← zpow_natCast, ← zpow_mul, mul_comm]
    rfl)
  exact isModuleOrder_torusThree_zmod_iff n d i Δ

/-- **The degree formula on the 3-torus.**  For `d ≥ 1`, the class `φ` that is `d` times the
winding number of the first coordinate and its reduction `α` modulo `n`, a homomorphism onto the
finite group `ℤ/n`, the 3-torus has a monic twisted Alexander polynomial of degree one whose
breadth is twice the divisibility of the restriction of `φ` to the kernel of `α`: the value
`|G| ‖φ‖_T + (1 + b₃) div φ_α` of the degree formula of Friedl and Vidussi for a fibred class,
the Thurston norm of the 3-torus being zero and `b₃` being `1`. -/
theorem exists_isMonic_breadth_threeTorus_zmod (n : ℕ) [NeZero n] (d : ℕ) [NeZero d]
    (φ : FundamentalGroup (Circle × Circle × Circle) (1, 1, 1) →* Multiplicative ℤ)
    (α : FundamentalGroup (Circle × Circle × Circle) (1, 1, 1) →* Multiplicative (ZMod n))
    (hφ : ∀ g, φ g = Circle.fundamentalGroupEquiv 1
      (FundamentalGroup.map ContinuousMap.fst (1, 1, 1) g) ^ (d : ℤ))
    (hα : ∀ g, α g = Multiplicative.ofAdd (((Circle.fundamentalGroupEquiv 1
      (FundamentalGroup.map ContinuousMap.fst (1, 1, 1) g)).toAdd : ℤ) : ZMod n)) :
    ∃ Δ : ℤ[T;T⁻¹],
      IsTwistedAlexanderPolynomial φ
        ((Representation.leftRegular ℤ (Multiplicative (ZMod n))).comp α) 1 Δ ∧ Δ.IsMonic ∧
      Δ.breadth = ((2 * (φ.comp α.ker.subtype).divisibility : ℕ) : WithBot ℕ) := by
  obtain rfl : φ = torusThreeClass d := MonoidHom.ext hφ
  obtain rfl : α = torusThreeReduction n := MonoidHom.ext hα
  exact exists_isMonic_breadth_torusThree_zmod n d

/-- **The representation matters on the 3-torus.**  For the winding number `φ` of the first
coordinate and its reduction `α` modulo `2`, the polynomial `(t - 1)⁴`, which belongs to two
copies of the trivial representation, is not a twisted Alexander polynomial of degree one of
the 3-torus for the representation on `ℤ[ℤ/2]`; the twisted one is `(t² - 1)²`. -/
theorem not_isTwistedAlexanderPolynomial_threeTorus_zmod_two
    (φ : FundamentalGroup (Circle × Circle × Circle) (1, 1, 1) →* Multiplicative ℤ)
    (α : FundamentalGroup (Circle × Circle × Circle) (1, 1, 1) →* Multiplicative (ZMod 2))
    (hφ : ∀ g, φ g = Circle.fundamentalGroupEquiv 1
      (FundamentalGroup.map ContinuousMap.fst (1, 1, 1) g) ^ (1 : ℤ))
    (hα : ∀ g, α g = Multiplicative.ofAdd (((Circle.fundamentalGroupEquiv 1
      (FundamentalGroup.map ContinuousMap.fst (1, 1, 1) g)).toAdd : ℤ) : ZMod 2)) :
    IsTwistedAlexanderPolynomial φ
        ((Representation.leftRegular ℤ (Multiplicative (ZMod 2))).comp α) 1 ((T 2 - 1) ^ 2) ∧
      ¬ IsTwistedAlexanderPolynomial φ
        ((Representation.leftRegular ℤ (Multiplicative (ZMod 2))).comp α) 1 ((T 1 - 1) ^ 4) := by
  obtain rfl : φ = torusThreeClass 1 := MonoidHom.ext hφ
  obtain rfl : α = torusThreeReduction 2 := MonoidHom.ext hα
  have h := isModuleOrder_torusThree_zmod_one (R := ℤ) 2 (d := 1) one_ne_zero
  rw [mul_one, Nat.cast_ofNat] at h
  exact ⟨h, not_isModuleOrder_torusThree_zmod_two⟩

end ThreeTorus

section Torus

variable {R : Type} [CommRing R] [IsDomain R]
  (φ : FundamentalGroup (Circle × Circle) (1, 1) →* Multiplicative ℤ) {d : ℤ}

/-- **The torus.**  For the class `φ` that is `d ≠ 0` times the winding number of the first
coordinate and the trivial representation over a domain, the twisted Alexander polynomials of
the torus `S¹ × S¹` are the unit multiples of `t^d - 1` in degree one, and the units in the
degrees `i ≥ 2`. -/
theorem isTwistedAlexanderPolynomial_torus_one_iff_associated (hd : d ≠ 0)
    (hφ : ∀ g, φ g = Circle.fundamentalGroupEquiv 1
      (FundamentalGroup.map ContinuousMap.fst (1, 1) g) ^ d) (Δ : R[T;T⁻¹]) :
    (IsTwistedAlexanderPolynomial φ (Representation.trivial R _ R) 1 Δ ↔
      Associated Δ (T d - 1)) ∧
      ∀ i, 1 < i → (IsTwistedAlexanderPolynomial φ (Representation.trivial R _ R) i Δ ↔
        IsUnit Δ) := by
  obtain rfl : φ = torusClass d := MonoidHom.ext hφ
  exact ⟨isModuleOrder_torus_one_iff hd Δ, fun i hi => isModuleOrder_torus_iff_isUnit hd hi Δ⟩

/-- **The torus, twisted.**  For the winding number `φ` of the first coordinate and its
reduction `α` modulo `n`, the polynomial `t^n - 1` is a twisted Alexander polynomial of degree
one of the torus for the representation on `ℤ[ℤ/n]`. -/
theorem isTwistedAlexanderPolynomial_torus_zmod_T_sub_one (n : ℕ) [NeZero n]
    (φ : FundamentalGroup (Circle × Circle) (1, 1) →* Multiplicative ℤ)
    (α : FundamentalGroup (Circle × Circle) (1, 1) →* Multiplicative (ZMod n))
    (hφ : ∀ g, φ g = Circle.fundamentalGroupEquiv 1
      (FundamentalGroup.map ContinuousMap.fst (1, 1) g) ^ (1 : ℤ))
    (hα : ∀ g, α g = Multiplicative.ofAdd (((Circle.fundamentalGroupEquiv 1
      (FundamentalGroup.map ContinuousMap.fst (1, 1) g)).toAdd : ℤ) : ZMod n)) :
    IsTwistedAlexanderPolynomial φ
      ((Representation.leftRegular ℤ (Multiplicative (ZMod n))).comp α) 1 (T (n : ℤ) - 1) := by
  obtain rfl : φ = torusClass 1 := MonoidHom.ext hφ
  obtain rfl : α = torusReduction n := MonoidHom.ext hα
  exact isModuleOrder_torus_zmod n

end Torus

section SolidTorus

/-- **The solid torus `S¹ × D²`**, a 3-manifold with toroidal boundary (Friedl–Vidussi,
Lemma 2.8 (2) with `b₃ = 0`, and (3)).  For a non-zero class `φ` and a homomorphism `α` to a
group `G`, the twisted Alexander polynomials over `ℤ` of every degree `i ≥ 1` are the units. -/
theorem isTwistedAlexanderPolynomial_circle_prod_closedBall_iff_isUnit
    {x₀ : Circle × Metric.closedBall (0 : ℂ) 1}
    (φ : FundamentalGroup (Circle × Metric.closedBall (0 : ℂ) 1) x₀ →* Multiplicative ℤ)
    (hφ : φ ≠ 1) {G : Type} [Group G]
    (α : FundamentalGroup (Circle × Metric.closedBall (0 : ℂ) 1) x₀ →* G) {i : ℕ} (hi : 1 ≤ i)
    (Δ : ℤ[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial φ ((Representation.leftRegular ℤ G).comp α) i Δ ↔ IsUnit Δ :=
  isModuleOrder_solidTorus_iff_isUnit φ hφ α i hi Δ

/-- **`S¹ × D` with `D` contractible, the degrees at least two.**  For every class and every
representation, over every ring, the twisted Alexander polynomials of degree `i ≥ 2` are the
units: the space is covered by the contractible space `ℝ × D`. -/
theorem isTwistedAlexanderPolynomial_circle_prod_contractible_iff_isUnit {R V : Type}
    [CommRing R] [AddCommGroup V] [Module R V] {D : Type} [TopologicalSpace D]
    [ContractibleSpace D] {x₀ : Circle × D}
    (φ : FundamentalGroup (Circle × D) x₀ →* Multiplicative ℤ)
    (ρ : Representation R (FundamentalGroup (Circle × D) x₀) V) {i : ℕ} (hi : 2 ≤ i)
    (Δ : R[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial φ ρ i Δ ↔ IsUnit Δ :=
  isModuleOrder_circle_prod_iff_isUnit_of_two_le φ ρ i hi Δ

/-- **Why `S¹ × S²` and `S¹ × D²` are excluded from the degree formula.**  Let `F` be simply
connected, `φ` a non-zero class on `S¹ × F` and `α` a homomorphism to a finite group `G`.
Whatever `n` and `b` are, no twisted Alexander polynomial of degree one over `ℤ` is monic of
breadth `|G| n + (1 + b) div φ_α`, the value that the theorem of Friedl and Vidussi gives for a
fibred class with Thurston norm `n` on a 3-manifold with third Betti number `b`: every such
polynomial has breadth `0`. -/
theorem not_exists_isMonic_breadth_circle_prod_simplyConnected {F : Type} [TopologicalSpace F]
    [SimplyConnectedSpace F] {x₀ : Circle × F}
    (φ : FundamentalGroup (Circle × F) x₀ →* Multiplicative ℤ) (hφ : φ ≠ 1) (G : Type) [Group G]
    [Finite G] (α : FundamentalGroup (Circle × F) x₀ →* G) (n : ℕ∞) (b : ℕ) :
    ¬ ∃ Δ : ℤ[T;T⁻¹],
      IsTwistedAlexanderPolynomial φ ((Representation.leftRegular ℤ G).comp α) 1 Δ ∧ Δ.IsMonic ∧
      WithBot.map (Nat.cast : ℕ → ℕ∞) Δ.breadth =
        ((Nat.card G * n + ((1 + b) * (φ.comp α.ker.subtype).divisibility : ℕ) : ℕ∞) :
          WithBot ℕ∞) :=
  not_exists_isMonic_breadth_circle_prod φ hφ G α n b

end SolidTorus

section HomotopyInvariance

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

/-- **Invariance under homotopy equivalences.**  Let `e` be a homotopy equivalence from `N` to
`N'` and let `φ`, `ρ` be a class and a representation of the fundamental group of `N'` at
`e x₀`.  The twisted Alexander polynomials of `N` of every degree, for the pull-backs of `φ` and
`ρ` along the homomorphism that `e` induces on fundamental groups, are those of `N'`: the
polynomials are invariants of the homotopy type of the space with its class and
representation. -/
theorem isTwistedAlexanderPolynomial_comp_map_homotopyEquiv_iff {N' : Type}
    [TopologicalSpace N'] (e : ContinuousMap.HomotopyEquiv N N') (x₀ : N)
    (φ : FundamentalGroup N' (e.toFun x₀) →* Multiplicative ℤ)
    (ρ : Representation R (FundamentalGroup N' (e.toFun x₀)) V) (i : ℕ) (Δ : R[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial (φ.comp (FundamentalGroup.map e.toFun x₀))
        (ρ.comp (FundamentalGroup.map e.toFun x₀)) i Δ ↔
      IsTwistedAlexanderPolynomial φ ρ i Δ :=
  isModuleOrder_homotopyEquiv_iff e x₀ φ ρ i Δ

/-- **Products with a contractible space.**  For a contractible space `W`, the twisted
Alexander polynomials of `W × N` of every degree, for a class and a representation pulled back
along the projection to `N`, are those of `N`. -/
theorem isTwistedAlexanderPolynomial_comp_map_snd_iff {W : Type} [TopologicalSpace W]
    [ContractibleSpace W] (w : W) (x₀ : N) (φ : FundamentalGroup N x₀ →* Multiplicative ℤ)
    (ρ : Representation R (FundamentalGroup N x₀) V) (i : ℕ) (Δ : R[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial
        (φ.comp (FundamentalGroup.map (ContinuousMap.snd : C(W × N, N)) (w, x₀)))
        (ρ.comp (FundamentalGroup.map (ContinuousMap.snd : C(W × N, N)) (w, x₀))) i Δ ↔
      IsTwistedAlexanderPolynomial φ ρ i Δ :=
  isModuleOrder_prod_contractible_iff w x₀ φ ρ i Δ

end HomotopyInvariance

section ThickenedTorus

variable (φ : FundamentalGroup (unitInterval × (Circle × Circle)) (0, (1, 1)) →*
  Multiplicative ℤ)

/-- **The thickened torus `[0, 1] × T²`**, a compact 3-manifold with two boundary tori.  For the
class `φ` that is `d ≠ 0` times the winding number of the first circle and the trivial
representation over a domain, the twisted Alexander polynomials are the unit multiples of
`t^d - 1` in degree one, so `(t^d - 1)²`, the polynomial of the closed 3-torus, is not one of
them; and they are the units in the degrees `i ≥ 2`. -/
theorem isTwistedAlexanderPolynomial_thickenedTorus_one_iff_associated {R : Type} [CommRing R]
    [IsDomain R] {d : ℤ} (hd : d ≠ 0)
    (hφ : ∀ g, φ g = Circle.fundamentalGroupEquiv 1 (FundamentalGroup.map ContinuousMap.fst (1, 1)
      (FundamentalGroup.map ContinuousMap.snd (0, (1, 1)) g)) ^ d) (Δ : R[T;T⁻¹]) :
    (IsTwistedAlexanderPolynomial φ (Representation.trivial R _ R) 1 Δ ↔
      Associated Δ (T d - 1)) ∧
      ¬ IsTwistedAlexanderPolynomial φ (Representation.trivial R _ R) 1 ((T d - 1) ^ 2) ∧
      ∀ i, 1 < i → (IsTwistedAlexanderPolynomial φ (Representation.trivial R _ R) i Δ ↔
        IsUnit Δ) := by
  obtain rfl : φ = thickenedTorusClass d := MonoidHom.ext hφ
  exact ⟨isModuleOrder_thickenedTorus_one_iff hd Δ, not_isModuleOrder_thickenedTorus_one_sq hd,
    fun i hi => isModuleOrder_thickenedTorus_iff_isUnit hd hi Δ⟩

/-- **The degree formula on the thickened torus.**  For `d ≥ 1` and the class `φ` that is `d`
times the winding number of the first circle, every twisted Alexander polynomial of degree one
of `[0, 1] × T²` for the trivial representation on `ℤ` has breadth `div φ = d`: the value
`‖φ‖_T + (1 + b₃) div φ` of the theorem of Friedl and Vidussi for a fibred class, the fibre
being an annulus and `b₃` being `0`.  On the closed 3-torus the breadth is `2 d`. -/
theorem breadth_eq_divisibility_of_isTwistedAlexanderPolynomial_thickenedTorus (d : ℕ)
    [NeZero d]
    (hφ : ∀ g, φ g = Circle.fundamentalGroupEquiv 1 (FundamentalGroup.map ContinuousMap.fst (1, 1)
      (FundamentalGroup.map ContinuousMap.snd (0, (1, 1)) g)) ^ (d : ℤ)) {Δ : ℤ[T;T⁻¹]}
    (h : IsTwistedAlexanderPolynomial φ (Representation.trivial ℤ _ ℤ) 1 Δ) :
    φ.divisibility = d ∧ Δ.breadth = ((φ.divisibility : ℕ) : WithBot ℕ) := by
  obtain rfl : φ = thickenedTorusClass d := MonoidHom.ext hφ
  refine ⟨by rw [divisibility_thickenedTorusClass, Int.natAbs_natCast], ?_⟩
  exact breadth_eq_divisibility_thickenedTorus d h

/-- **The degree formula on the thickened torus, twisted.**  For the winding number `φ` of the
first circle and its reduction `α` modulo `n`, the thickened torus has a monic twisted Alexander
polynomial of degree one, for the representation on `ℤ[ℤ/n]`, whose breadth is the divisibility
`n` of the restriction of `φ` to the kernel of `α`. -/
theorem exists_isMonic_breadth_thickenedTorus_zmod_of_eq (n : ℕ) [NeZero n]
    (α : FundamentalGroup (unitInterval × (Circle × Circle)) (0, (1, 1)) →*
      Multiplicative (ZMod n))
    (hφ : ∀ g, φ g = Circle.fundamentalGroupEquiv 1 (FundamentalGroup.map ContinuousMap.fst (1, 1)
      (FundamentalGroup.map ContinuousMap.snd (0, (1, 1)) g)) ^ (1 : ℤ))
    (hα : ∀ g, α g = Multiplicative.ofAdd (((Circle.fundamentalGroupEquiv 1
      (FundamentalGroup.map ContinuousMap.fst (1, 1)
        (FundamentalGroup.map ContinuousMap.snd (0, (1, 1)) g))).toAdd : ℤ) : ZMod n)) :
    (φ.comp α.ker.subtype).divisibility = n ∧
    ∃ Δ : ℤ[T;T⁻¹],
      IsTwistedAlexanderPolynomial φ
        ((Representation.leftRegular ℤ (Multiplicative (ZMod n))).comp α) 1 Δ ∧ Δ.IsMonic ∧
      Δ.breadth = (((φ.comp α.ker.subtype).divisibility : ℕ) : WithBot ℕ) := by
  obtain rfl : φ = thickenedTorusClass 1 := MonoidHom.ext hφ
  obtain rfl : α = thickenedTorusReduction n := MonoidHom.ext hα
  exact ⟨divisibility_thickenedTorusClass_restrict_ker n, exists_isMonic_breadth_thickenedTorus_zmod n⟩

end ThickenedTorus

section RationalEveryDegree

open scoped ModuleCat

/-- **Lemma 2.9 with rational coefficients, in every degree.**  Let `X` be a set with an action
of `π = π₁(N, x₀)`, for instance `π/π̃` for a subgroup `π̃`, and let `i` be any degree.  If a
twisted Alexander polynomial `Δ` of degree `i` of `N` for the representation on `ℤ[X]` is
non-zero, then its image is a twisted Alexander polynomial for the representation on `ℚ[X]`,
the module `H_i(N; ℚ[X][t^{±1}])` is a torsion module over `ℚ[t^{±1}]`, and its dimension over
`ℚ` is the degree of `Δ`. -/
theorem isTorsion_and_breadth_eq_finrank_module_ofMulAction_rat_of_ne_zero (X : Type)
    [MulAction (FundamentalGroup N x₀) X] (i : ℕ) {Δ : ℤ[T;T⁻¹]}
    (h : IsTwistedAlexanderPolynomial φ (Representation.ofMulAction ℤ _ X) i Δ) (h0 : Δ ≠ 0) :
    IsTwistedAlexanderPolynomial φ (Representation.ofMulAction ℚ _ X) i
        (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ) ∧
      Module.IsTorsion ℚ[T;T⁻¹]
        (TwistedAlexanderB.module φ (Representation.ofMulAction ℚ _ X) i) ∧
      Δ.breadth =
        (Module.finrank ℚ (TwistedAlexanderB.module φ (Representation.ofMulAction ℚ _ X) i) :
          ℕ) :=
  isModuleOrder_ofMulAction_rat φ i X h h0

end RationalEveryDegree

section TopDegree

open scoped Manifold

variable [T2Space N] [ConnectedSpace N] {n : ℕ} [NeZero n] [ChartedSpace (EuclideanHalfSpace n) N]
  {R : Type} [CommRing R]

/-- **Lemma 2.8 (3) for every manifold, untwisted.**  Let `N` be a connected Hausdorff manifold
of dimension `n ≥ 1`, with or without boundary and compact or not, and `φ` a non-trivial
homomorphism from its fundamental group to the integers.  In every degree `i ≥ n` the Alexander
polynomial of `(N, φ)` is `1`: the twisted Alexander polynomials of degree `i` for the trivial
representation on `R` are the units of `R[t^{±1}]`. -/
theorem isTwistedAlexanderPolynomial_trivial_iff_isUnit_of_dimension_le (hφ : φ ≠ 1) {i : ℕ}
    (hi : n ≤ i) (Δ : R[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial φ (Representation.trivial R (FundamentalGroup N x₀) R) i Δ ↔
      IsUnit Δ :=
  isModuleOrder_trivial_iff_isUnit_of_le φ hφ hi Δ

/-- **Lemma 2.8 (3) for every manifold** (Friedl–Vidussi: `Δ^{π/π̃}_{N,φ,i} = 1` for `i ≥ 3`).
Let `N` be a connected Hausdorff manifold of dimension `n ≥ 1`, with or without boundary, with
fundamental group `π`, let `φ` be a non-trivial homomorphism from `π` to the integers and `π̃` a
normal subgroup of finite index.  In every degree `i ≥ n` the twisted Alexander polynomials for
the representation on `R[π/π̃]` are the units of `R[t^{±1}]`. -/
theorem isTwistedAlexanderPolynomial_ofMulAction_iff_isUnit_of_dimension_le (hφ : φ ≠ 1)
    (S : Subgroup (FundamentalGroup N x₀)) [S.Normal] [S.FiniteIndex] {i : ℕ} (hi : n ≤ i)
    (Δ : R[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial φ (Representation.ofMulAction R (FundamentalGroup N x₀)
      (FundamentalGroup N x₀ ⧸ S)) i Δ ↔ IsUnit Δ :=
  isModuleOrder_ofMulAction_iff_isUnit_of_finiteIndex φ hφ S hi Δ

/-- **Lemma 2.8 (3) for every manifold and a homomorphism onto a finite group.**  Let `N` be a
connected Hausdorff manifold of dimension `n ≥ 1`, with or without boundary, `φ` a non-trivial
homomorphism from its fundamental group `π` to the integers and `α : π → G` a surjective
homomorphism to a finite group.  In every degree `i ≥ n` the twisted Alexander polynomials for
the representation on `R[G]` through `α` are the units of `R[t^{±1}]`. -/
theorem isTwistedAlexanderPolynomial_leftRegular_iff_isUnit_of_dimension_le {G : Type} [Group G]
    [Finite G] (α : FundamentalGroup N x₀ →* G) (hφ : φ ≠ 1) (hα : Function.Surjective α) {i : ℕ}
    (hi : n ≤ i) (Δ : R[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial φ ((Representation.leftRegular R G).comp α) i Δ ↔ IsUnit Δ :=
  isModuleOrder_leftRegular_iff_isUnit_of_finite φ α hφ hα hi Δ

end TopDegree

section TopDegreeCovering

open scoped Manifold

/-- **Lemma 2.8 (3) for the subgroup of a covering space, normal or not.**  Let `N` be a
Hausdorff manifold of dimension `n ≥ 1`, with or without boundary, `q : Y → N` a covering by a
connected space `Y`, and `π̃` the image of the fundamental group of `Y` in `π = π₁(N, q y)`.  If
the homomorphism `φ` from `π` to the integers is not trivial on `π̃`, then in every degree
`i ≥ n` the twisted Alexander polynomials for the representation on `R[π/π̃]` are the units of
`R[t^{±1}]`. -/
theorem isTwistedAlexanderPolynomial_ofMulAction_iff_isUnit_of_covering_of_dimension_le
    {N Y : Type} [TopologicalSpace N] [TopologicalSpace Y] [ConnectedSpace Y] [T2Space N] {n : ℕ}
    [NeZero n] [ChartedSpace (EuclideanHalfSpace n) N] {R : Type} [CommRing R] {q : Y → N}
    (cov : IsCoveringMap q) (y : Y) (φ : FundamentalGroup N (q y) →* Multiplicative ℤ)
    (S : Subgroup (FundamentalGroup N (q y)))
    (hS : (FundamentalGroup.map ⟨q, cov.continuous⟩ y).range = S) (hφ : ∃ g ∈ S, φ g ≠ 1)
    {i : ℕ} (hi : n ≤ i) (Δ : R[T;T⁻¹]) :
    IsTwistedAlexanderPolynomial φ (Representation.ofMulAction R (FundamentalGroup N (q y))
      (FundamentalGroup N (q y) ⧸ S)) i Δ ↔ IsUnit Δ :=
  isModuleOrder_ofMulAction_iff_isUnit_of_isCoveringMap cov y φ S hS hφ hi Δ

end TopDegreeCovering

end TwistedAlexanderB
