/-
Tests for twisted homology, twisted Alexander modules and twisted Alexander polynomials of a
pointed space, for representations of the fundamental group with the concatenation product.
-/
import Canon.Topology.ThreeManifold.TwistedAlexander
import Canon.Lemmas.TwistedAlexander.Space
import Canon.Lemmas.TwistedAlexander.Circle
import Canon.Lemmas.TwistedAlexander.CircleOpposite
import Canon.Lemmas.TwistedAlexander.SimplyConnected
import Canon.Lemmas.TwistedAlexander.CircleProduct
import Canon.Lemmas.TwistedAlexander.CoveringChains
import Canon.TwistedAlexander.Basic.Witnesses.SphereBundle
import Canon.TwistedAlexander.Basic.Witnesses.SolidTorus
import Canon.TwistedAlexander.Basic.Witnesses.Invariance
import Canon.Lemmas.RingTheory.ModuleOrder
import Canon.Lemmas.RingTheory.ModuleOrderTransport
import Canon.Lemmas.RingTheory.ModuleOrderLaurent

/-!
# Tests for twisted homology, twisted Alexander modules and twisted Alexander polynomials

Throughout, `X` is a space with base point `x₀` and its fundamental group is
`FundamentalGroup.Concat X x₀`, in which the product of two loop classes is the class of the
first loop followed by the second.

## Conventions

* The class of a loop `γ` acts on a simplex `(σ, c)` of the universal cover, `c` being a class
  of paths from `x₀` to the vertex `0` of `σ`, by `(σ, c) ↦ (σ, γ · c)`: the loop first
  (`concatEquiv_symm_mk_smul_lift`, `concatEquiv_symm_mk_smul_simplex`).
* In the terms of the complex `C_*(X̃) ⊗_{ℤ[π]} M`, a loop class `a` identifies
  `a m ⊗ a σ̃` with `m ⊗ σ̃` (`coinvariantsTensorMk_smul_single`).
* `α ⊗ φ` sends `p ⊗ v` to `t^{φ(g)} p ⊗ α(g) v` (`tensorRep_tmul`).

## Twisted homology

* For a space `X` with a universal covering `p : E → X`, the quotient of the simply connected
  space `E` by its group `G` of deck transformations, the deck transformation `g` is the class
  of the loop `p ∘ γ`, for a path `γ` from `e₀` to `g e₀` (`concatEquiv_deckEquiv`), and the
  twisted homology is the homology of the complex `(M ⊗ C_*(E))_G` of the coinvariants of `G`
  on the singular chains of `E` with coefficients in `M`
  (`nonempty_twistedChains_homology_iso_twistedHomology`).
* For a simply connected space it is the singular homology with coefficients in the module
  (`nonempty_twistedHomology_iso_singularHomology`); for the sphere `S^d`, `d ≥ 2`, it is the
  module in degree `d` and zero in the degrees other than `0` and `d`.
* In the degrees `0` and `1` it is the homology of the fundamental group
  (`nonempty_twistedHomology_iso_groupHomology`), and in degree `0` the module of coinvariants.
* For the circle and a module of rank one on which the positive loop acts as multiplication by
  `u`, it is `k / (u - 1)` in degree `0`, and it vanishes in the degrees at least two.

## Twisted Alexander modules

* `TwistedAlexander.module` is the module `TwistedAlexanderB.module` of the representations
  carried to Mathlib's fundamental group (`module_eq_module_comp_concatEquiv`).
* For `S¹ × S^m`, `m ≥ 2`, a generator `a` of the fundamental group, `d = φ(a) ≠ 0` and the
  trivial representation on `R`: the module of degree `m` is `R[t^{±1}] / (t^d - 1)`, and the
  modules of the degrees other than `0` and `m` are zero.
* For the circle and a representation on `R` in which the positive loop `a` acts as
  multiplication by `c`: the module of degree `0` is `R[t^{±1}] / (c t^{φ(a)} - 1)`.

## Twisted Alexander polynomials

* They are the greatest common divisors of the maximal minors of a presentation matrix of the
  twisted Alexander module (`isPolynomial_iff_of_isPresentationMatrix`); they exist over a
  unique factorisation domain, are determined up to the units `r t^n` over a domain, and the
  only one is `0` when the module has no finite presentation.
* `TwistedAlexander.IsPolynomial` and `IsTwistedAlexanderPolynomial` determine each other
  (`isPolynomial_iff_isTwistedAlexanderPolynomial`,
  `isTwistedAlexanderPolynomial_iff_isPolynomial`).
* The closed 3-manifold `S¹ × S²`: `t^d - 1` in degree two, not `1`; the units in the degrees
  one and three.  The solid torus `S¹ × D²`: the units in every positive degree.
* The circle: `c t^{φ(a)} - 1` in degree zero.  For the sign representation this is `t + 1` and
  not `t - 1`, so the representation is seen; over the field with five elements and `c = 2` it
  is `2 t - 1` and not `t - 2`, so the direction of `t` relative to `α` is seen.

## The base point and homeomorphisms

* A path from `x₀` to `x₁` carries `α` and `φ` from `x₁` to `x₀` along
  `FundamentalGroup.Concat.basepointChange`, and the twisted Alexander modules and polynomials
  at the two base points are the same (`nonempty_module_linearEquiv_of_path`,
  `isPolynomial_basePoint_iff`).
* A homeomorphism carries `α` and `φ` along `FundamentalGroup.Concat.map`, and the twisted
  Alexander modules and polynomials of the two spaces are the same
  (`nonempty_module_linearEquiv_of_homeomorph`, `isPolynomial_homeomorph_iff`).
-/

namespace TwistedAlexander

open scoped LaurentPolynomial TensorProduct

open LaurentPolynomial CategoryTheory AlgebraicTopology

/-! ### Conventions -/

section Convention

variable (X : Type) [TopologicalSpace X] (x₀ : X)

/-- **The deck transformation of a loop class.**  The class of a loop `γ` in the group with the
concatenation product sends the lifted simplex `(σ, c)` to a lifted simplex whose path class is
`γ` followed by `c`. -/
theorem concatEquiv_symm_mk_smul_lift {n : SimplexCategoryᵒᵖ} (γ : Path x₀ x₀)
    (s : LiftedSimplex X x₀ n) :
    ((concatEquiv X x₀).symm (FundamentalGroup.Concat.mk γ) • s).lift =
      (Path.Homotopic.Quotient.mk γ).trans s.lift := by
  rw [LiftedSimplex.smul_lift]
  change ((Path.Homotopic.Quotient.mk γ).symm).symm.trans s.lift = _
  rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]

/-- The deck transformation of a loop class does not change the simplex of `X` under a lifted
simplex. -/
theorem concatEquiv_symm_mk_smul_simplex {n : SimplexCategoryᵒᵖ} (γ : Path x₀ x₀)
    (s : LiftedSimplex X x₀ n) :
    ((concatEquiv X x₀).symm (FundamentalGroup.Concat.mk γ) • s).simplex = s.simplex :=
  rfl

/-- **The tensor product over the group ring.**  In degree `n` of the complex
`C_*(X̃) ⊗_{ℤ[π]} M`, whose homology is the twisted homology, a loop class `a` identifies
`a m ⊗ a σ̃` with `m ⊗ σ̃`, where `a` acts on the lifted simplex `σ̃` by its deck
transformation.  This is the tensor product for the right action `σ̃ · a = a⁻¹ σ̃`. -/
theorem coinvariantsTensorMk_smul_single {k : Type} [CommRing k]
    (M : Rep.{0} k (FundamentalGroup.Concat X x₀)) (n : ℕ) (a : FundamentalGroup.Concat X x₀)
    (m : M.V) (s : LiftedSimplex X x₀ (Opposite.op (SimplexCategory.mk n))) (r : k) :
    Rep.coinvariantsTensorMk (Rep.res (concatEquiv X x₀).toMonoidHom M)
        ((universalCoverChains k X x₀).X n) (M.ρ a m)
        (MonoidAlgebra.single ((concatEquiv X x₀).symm a • s) r) =
      Rep.coinvariantsTensorMk (Rep.res (concatEquiv X x₀).toMonoidHom M)
        ((universalCoverChains k X x₀).X n) m (MonoidAlgebra.single s r) := by
  have h := Representation.Coinvariants.mk_self_apply
    ((Rep.res (concatEquiv X x₀).toMonoidHom M).ρ.tprod ((universalCoverChains k X x₀).X n).ρ)
    ((concatEquiv X x₀).symm a) (m ⊗ₜ[k] MonoidAlgebra.single s r)
  have h2 : ((Rep.res (concatEquiv X x₀).toMonoidHom M).ρ.tprod
      ((universalCoverChains k X x₀).X n).ρ) ((concatEquiv X x₀).symm a)
        (m ⊗ₜ[k] MonoidAlgebra.single s r) =
      (M.ρ a m) ⊗ₜ[k] (MonoidAlgebra.single ((concatEquiv X x₀).symm a • s) r) := by
    change ((Rep.res (concatEquiv X x₀).toMonoidHom M).ρ ((concatEquiv X x₀).symm a) m) ⊗ₜ[k]
      (((universalCoverChains k X x₀).X n).ρ ((concatEquiv X x₀).symm a)
        (MonoidAlgebra.single s r)) = _
    rw [universalCoverChains_ρ_single]
    change (M.ρ (concatEquiv X x₀ ((concatEquiv X x₀).symm a)) m) ⊗ₜ[k] _ = _
    rw [MulEquiv.apply_symm_apply]
    rfl
  rw [h2] at h
  exact h

end Convention

section Rep

variable {R G V : Type} [CommRing R] [Group G] [AddCommGroup V] [Module R V]

/-- **The representation `α ⊗ φ`.**  On a pure tensor: `g • (p ⊗ v) = t^{φ(g)} p ⊗ α(g) v`. -/
theorem tensorRep_tmul (ρ : Representation R G V) (ψ : G →* Multiplicative ℤ) (g : G)
    (p : R[T;T⁻¹]) (v : V) :
    tensorRep ρ ψ g (p ⊗ₜ[R] v) = (T (ψ g).toAdd * p) ⊗ₜ[R] ρ g v :=
  TwistedAlexanderB.coefficientRep_apply_tmul ψ ρ g p v

end Rep

/-! ### Twisted homology -/

section Covering

variable {X E G : Type} [TopologicalSpace X] [TopologicalSpace E] [Group G] [MulAction G E]
  [ContinuousConstSMul G E] [SimplyConnectedSpace E] {p : E → X}
  (hq : IsQuotientCoveringMap p G) (e₀ : E)

omit [ContinuousConstSMul G E] in
/-- **Deck transformations and loop classes.**  Let `p : E → X` be the quotient of the simply
connected space `E` by the action of a group `G`, a universal covering of `X` with its group of
deck transformations.  Under the isomorphism of `G` with the fundamental group of `X` at
`p e₀`, a deck transformation `g` is the class of the loop `p ∘ γ`, for any path `γ` of `E`
from `e₀` to `g e₀`. -/
theorem concatEquiv_deckEquiv (g : G) (γ : Path e₀ (g • e₀)) :
    concatEquiv X (p e₀) (deckEquiv hq e₀ g) =
      FundamentalGroup.Concat.mk ((γ.map hq.continuous).cast rfl (hq.map_smul g).symm) := by
  change MulOpposite.op (deckEquiv hq e₀ g)⁻¹ = _
  rw [deckEquiv_apply, fibreClass_inv, imageClass_eq hq.continuous (Path.Homotopic.Quotient.mk γ)]
  rfl

/-- **The universal covering.**  Let `p : E → X` be the quotient of the simply connected space
`E` by the action of a group `G`, a universal covering of `X` with its group of deck
transformations, and let `M` be a representation of the fundamental group of `X` at `p e₀`.
The twisted homology of `X` with coefficients in `M` is the homology of the complex
`(M ⊗ C_*(E))_G` of the coinvariants of `G` on the singular chains of `E` with coefficients in
`M`, on which `G` acts through its isomorphism with the fundamental group. -/
theorem nonempty_twistedChains_homology_iso_twistedHomology {k : Type} [CommRing k]
    (M : Rep.{0} k (FundamentalGroup.Concat X (p e₀))) (i : ℕ) :
    Nonempty ((Rep.twistedChains
        (Rep.res ((deckEquiv hq e₀).trans (concatEquiv X (p e₀))).toMonoidHom M)
        (singularAction G E)).homology i ≅ twistedHomology k X (p e₀) M i) :=
  ⟨coveringTwistedHomologyIso k hq e₀ (Rep.res (concatEquiv X (p e₀)).toMonoidHom M) i⟩

end Covering

section TwistedHomology

variable {k : Type} [CommRing k] (X : Type) [TopologicalSpace X] (x₀ : X)
  (M : Rep.{0} k (FundamentalGroup.Concat X x₀))

/-- **Simply connected spaces.**  The twisted homology of a simply connected space is its
singular homology with coefficients in the module of the representation. -/
theorem nonempty_twistedHomology_iso_singularHomology [SimplyConnectedSpace X] (i : ℕ) :
    Nonempty (twistedHomology k X x₀ M i ≅
      ((singularHomologyFunctor (ModuleCat.{0} k) i).obj (ModuleCat.of k M.V)).obj
        (TopCat.of X)) :=
  ⟨twistedHomologyIsoSingularHomology x₀ k (Rep.res (concatEquiv X x₀).toMonoidHom M) i⟩

/-- **The degrees `0` and `1`.**  In the degrees `0` and `1` the twisted homology of a pointed
space is the homology of its fundamental group with the same coefficients. -/
theorem nonempty_twistedHomology_iso_groupHomology (i : ℕ) (hi : i ≤ 1) :
    Nonempty (twistedHomology k X x₀ M i ≅ groupHomology M i) :=
  ⟨(groupHomologyIsoUniversalCoverHomology k (Rep.res (concatEquiv X x₀).toMonoidHom M) i
      hi).symm ≪≫
    groupHomology.mapIso (A := Rep.res (concatEquiv X x₀).toMonoidHom M) (B := M)
      (concatEquiv X x₀) (LinearEquiv.refl k M.V) (fun _ => rfl) i⟩

/-- **Degree `0`.**  The twisted homology of degree `0` is the module of coinvariants of the
representation: the quotient of the module by the elements `g m - m`. -/
theorem nonempty_twistedHomology_zero_linearEquiv_coinvariants :
    Nonempty (twistedHomology k X x₀ M 0 ≃ₗ[k] Representation.Coinvariants M.ρ) := by
  obtain ⟨e⟩ := nonempty_twistedHomology_iso_groupHomology X x₀ M 0 zero_le_one
  exact ⟨(e ≪≫ groupHomology.H0Iso M).toLinearEquiv⟩

end TwistedHomology

section Sphere

variable {k : Type} [CommRing k] {d : ℕ}
  (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
  (M : Rep.{0} k
    (FundamentalGroup.Concat (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) x₀))

/-- **Spheres, the top degree.**  For `d ≥ 2` the twisted homology of the sphere `S^d` in degree
`d` is the module of the representation. -/
theorem nonempty_twistedHomology_sphere_top_linearEquiv (hd : 2 ≤ d) :
    Nonempty (twistedHomology k (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) x₀ M d
      ≃ₗ[k] M.V) :=
  AlgebraicTopology.nonempty_twistedHomology_sphere_linearEquiv k hd x₀
    (Rep.res (concatEquiv _ x₀).toMonoidHom M)

/-- **Spheres, the other degrees.**  For `d ≥ 2` the twisted homology of the sphere `S^d`
vanishes in every degree other than `0` and `d`. -/
theorem subsingleton_twistedHomology_sphere_of_ne (hd : 2 ≤ d) {n : ℕ} (hn : n ≠ 0)
    (hnd : n ≠ d) :
    Subsingleton
      (twistedHomology k (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) x₀ M n) :=
  AlgebraicTopology.subsingleton_twistedHomology_sphere k hd hn hnd x₀
    (Rep.res (concatEquiv _ x₀).toMonoidHom M)

end Sphere

section Circle

variable {k : Type} [CommRing k] (z : Circle) (M : Rep.{0} k (FundamentalGroup.Concat Circle z))

/-- **The circle, degree `0`.**  Let `a` be the class of the loop that runs once around the
circle in the positive direction, the class of winding number `1`.  If the module of the
representation is free of rank one and `a` acts as multiplication by `u`, the twisted homology
of the circle in degree `0` is `k / (u - 1)`. -/
theorem nonempty_quotient_span_linearEquiv_twistedHomology_circle_zero
    (a : FundamentalGroup.Concat Circle z)
    (ha : Circle.fundamentalGroupEquiv z a.unop = Multiplicative.ofAdd 1)
    (e : M.V ≃ₗ[k] k) (u : k) (h : ∀ x : M.V, e (M.ρ a x) = u * e x) :
    Nonempty ((k ⧸ Ideal.span {u - 1}) ≃ₗ[k] twistedHomology k Circle z M 0) :=
  nonempty_quotientSpan_linearEquiv_circleTwistedHomologyZero_op z M a ha e u h

/-- **The circle, degrees at least two.**  The twisted homology of the circle vanishes in the
degrees at least two: the universal cover of the circle is the real line. -/
theorem subsingleton_twistedHomology_circle_of_two_le (i : ℕ) (hi : 2 ≤ i) :
    Subsingleton (twistedHomology k Circle z M i) :=
  subsingleton_circleTwistedHomology_of_two_le z
    (Rep.res (concatEquiv Circle z).toMonoidHom M) i hi

end Circle

/-! ### Twisted Alexander modules -/

section Module

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] (X : Type) [TopologicalSpace X]
  (x₀ : X) (α : Representation R (FundamentalGroup.Concat X x₀) V)
  (φ : FundamentalGroup.Concat X x₀ →* Multiplicative ℤ) (i : ℕ)

/-- **The two forms of the twisted Alexander module.**  The twisted Alexander module of
`(X, α, φ)`, for `α` and `φ` on the fundamental group with the concatenation product, is the
twisted Alexander module `TwistedAlexanderB.module` of the same `φ` and `α` carried to Mathlib's
fundamental group along `concatEquiv`. -/
theorem module_eq_module_comp_concatEquiv :
    TwistedAlexander.module X x₀ α φ i =
      TwistedAlexanderB.module (φ.comp (concatEquiv X x₀).toMonoidHom)
        (α.comp (concatEquiv X x₀).toMonoidHom) i :=
  rfl

/-- **The degrees `0` and `1`.**  In the degrees `0` and `1` the twisted Alexander module of
`(X, α, φ)` is the homology of the fundamental group with coefficients in `V[t^{±1}]`, on which
it acts through `α ⊗ φ`. -/
theorem nonempty_module_linearEquiv_groupHomology (hi : i ≤ 1) :
    Nonempty (TwistedAlexander.module X x₀ α φ i ≃ₗ[R[T;T⁻¹]]
      groupHomology (Rep.of (tensorRep α φ)) i) := by
  obtain ⟨e⟩ := nonempty_twistedHomology_iso_groupHomology X x₀ (Rep.of (tensorRep α φ)) i hi
  exact ⟨e.toLinearEquiv⟩

end Module

section SphereBundleModule

variable {R : Type} [CommRing R] {m : ℕ}
  {x₀ : Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1}
  (φ : FundamentalGroup.Concat (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    x₀ →* Multiplicative ℤ)
  {a : FundamentalGroup.Concat (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    x₀}

/-- **The twisted Alexander module of `S¹ × S^m` in degree `m`.**  For `m ≥ 2`, a generator `a`
of the fundamental group, a homomorphism `φ` with `d = φ(a) ≠ 0` and the trivial representation
on `R`, the twisted Alexander module of degree `m` is `R[t^{±1}] / (t^d - 1)`.  For `m = 2` the
space is the closed 3-manifold `S¹ × S²`. -/
theorem nonempty_module_circle_prod_sphere_linearEquiv (hm : 2 ≤ m)
    (ha : ∀ g, g ∈ Subgroup.zpowers a) (hd : φ a ≠ 1) :
    Nonempty (TwistedAlexander.module
      (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) x₀
      (Representation.trivial R _ R) φ m ≃ₗ[R[T;T⁻¹]]
        R[T;T⁻¹] ⧸ Ideal.span {(T (φ a).toAdd - 1 : R[T;T⁻¹])}) := by
  have hz : ∀ g, g ∈ Subgroup.zpowers ((concatEquiv _ x₀).symm a) :=
    (concatEquiv _ x₀).forall_mem_zpowers_symm ha
  have hφ : (φ.comp (concatEquiv _ x₀).toMonoidHom) ((concatEquiv _ x₀).symm a) = φ a :=
    congrArg φ ((concatEquiv _ x₀).apply_symm_apply a)
  have h := TwistedAlexanderB.nonempty_module_circle_prod_sphere_linearEquiv (R := R)
    (φ.comp (concatEquiv _ x₀).toMonoidHom) hm hz (by rw [hφ]; exact hd)
  rw [hφ] at h
  exact h

/-- **The twisted Alexander modules of `S¹ × S^m` in the other degrees.**  For `m ≥ 2`, a
generator `a` of the fundamental group, a homomorphism `φ` with `φ(a) ≠ 0` and the trivial
representation on `R`, the twisted Alexander modules of the degrees other than `0` and `m` are
zero. -/
theorem subsingleton_module_circle_prod_sphere (hm : 2 ≤ m)
    (ha : ∀ g, g ∈ Subgroup.zpowers a) (hd : φ a ≠ 1) {j : ℕ} (hj : j ≠ 0) (hjm : j ≠ m) :
    Subsingleton (TwistedAlexander.module
      (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) x₀
      (Representation.trivial R _ R) φ j) := by
  have hz : ∀ g, g ∈ Subgroup.zpowers ((concatEquiv _ x₀).symm a) :=
    (concatEquiv _ x₀).forall_mem_zpowers_symm ha
  have hφ : (φ.comp (concatEquiv _ x₀).toMonoidHom) ((concatEquiv _ x₀).symm a) = φ a :=
    congrArg φ ((concatEquiv _ x₀).apply_symm_apply a)
  exact AlgebraicTopology.subsingleton_twistedHomology_circle_prod_sphere
    (Rep.of (TwistedAlexanderB.coefficientRep (φ.comp (concatEquiv _ x₀).toMonoidHom)
      (Representation.trivial R _ R))) (φ.comp (concatEquiv _ x₀).toMonoidHom)
    (fun g x => TwistedAlexanderB.coefficientRep_trivial_apply _ g x)
    (TensorProduct.AlgebraTensorModule.rid R R[T;T⁻¹] R[T;T⁻¹]) hz (by rw [hφ]; exact hd) hm hj
    hjm

end SphereBundleModule

section CircleModule

variable {R : Type} [CommRing R] (z : Circle)
  (α : Representation R (FundamentalGroup.Concat Circle z) R)
  (φ : FundamentalGroup.Concat Circle z →* Multiplicative ℤ)

/-- **The twisted Alexander module of the circle in degree `0`.**  Let `a` be the class of the
loop that runs once around the circle in the positive direction.  For a representation on `R`
in which `a` acts as multiplication by `c`, the twisted Alexander module of degree `0` is
`R[t^{±1}] / (c t^{φ(a)} - 1)`. -/
theorem nonempty_quotient_span_linearEquiv_module_circle_zero
    (a : FundamentalGroup.Concat Circle z)
    (ha : Circle.fundamentalGroupEquiv z a.unop = Multiplicative.ofAdd 1) (c : R)
    (hα : ∀ v : R, α a v = c * v) :
    Nonempty ((R[T;T⁻¹] ⧸ Ideal.span {(C c * T (φ a).toAdd - 1 : R[T;T⁻¹])}) ≃ₗ[R[T;T⁻¹]]
      TwistedAlexander.module Circle z α φ 0) :=
  nonempty_quotient_span_linearEquiv_twistedHomology_circle_zero z (Rep.of (tensorRep α φ)) a ha
    (TensorProduct.AlgebraTensorModule.rid R R[T;T⁻¹] R[T;T⁻¹]) (C c * T (φ a).toAdd)
    (TwistedAlexanderB.rid_coefficientRep_apply_of_apply φ α a c hα)

end CircleModule

/-! ### Twisted Alexander polynomials -/

section General

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] (X : Type) [TopologicalSpace X]
  (x₀ : X) (α : Representation R (FundamentalGroup.Concat X x₀) V)
  (φ : FundamentalGroup.Concat X x₀ →* Multiplicative ℤ) (i : ℕ) (Δ : R[T;T⁻¹])

/-- **The definition by a presentation matrix.**  If the twisted Alexander module of degree `i`
has a presentation `R[t^{±1}]^r → R[t^{±1}]^s → H_i(X; V[t^{±1}]) → 0` with the matrix `S`, the
`i`-th twisted Alexander polynomials of `(X, α, φ)` are the greatest common divisors of the `s × s`
minors of `S`. -/
theorem isPolynomial_iff_of_isPresentationMatrix {s r : ℕ}
    (S : Matrix (Fin s) (Fin r) R[T;T⁻¹])
    (hS : Module.IsPresentationMatrix R[T;T⁻¹] (TwistedAlexander.module X x₀ α φ i) S) :
    IsPolynomial X x₀ α φ i Δ ↔ (∀ c : Fin s ↪ Fin r, Δ ∣ (S.submatrix id c).det) ∧
      ∀ e : R[T;T⁻¹], (∀ c : Fin s ↪ Fin r, e ∣ (S.submatrix id c).det) → e ∣ Δ :=
  Module.isOrder_iff_of_isPresentationMatrix S hS Δ

/-- **Existence.**  Over a unique factorisation domain `R`, such as the integers or a finite
field, every `(X, α, φ)` has a twisted Alexander polynomial in every degree: `R[t^{±1}]` is a
unique factorisation domain, in which greatest common divisors exist. -/
theorem exists_isPolynomial_of_uniqueFactorizationMonoid [IsDomain R]
    [UniqueFactorizationMonoid R] : ∃ Δ : R[T;T⁻¹], IsPolynomial X x₀ α φ i Δ := by
  have := LaurentPolynomial.uniqueFactorizationMonoid R
  exact Module.exists_isOrder

/-- **Outside the setting of the source.**  When the twisted Alexander module has no finite
presentation, `0` is its only twisted Alexander polynomial. -/
theorem isPolynomial_iff_eq_zero_of_not_finitePresentation
    (h : ¬ Module.FinitePresentation R[T;T⁻¹] (TwistedAlexander.module X x₀ α φ i)) :
    IsPolynomial X x₀ α φ i Δ ↔ Δ = 0 := by
  have h0 : Module.IsOrderB R[T;T⁻¹] (TwistedAlexander.module X x₀ α φ i) 0 :=
    Module.isOrder_zero_of_not_finitePresentation h
  exact ⟨fun hΔ => zero_dvd_iff.mp (hΔ.2 0 h0.1), fun hΔ => hΔ ▸ h0⟩

/-- **Determined up to a unit.**  Over a domain `R`, the `i`-th twisted Alexander polynomials
of `(X, α, φ)` are the multiples of any one of them by the units `r t^n` of `R[t^{±1}]`, with
`r` a unit of `R` and `n` an integer. -/
theorem isPolynomial_iff_exists_C_mul_T_mul [IsDomain R] {Δ₀ : R[T;T⁻¹]}
    (h₀ : IsPolynomial X x₀ α φ i Δ₀) :
    IsPolynomial X x₀ α φ i Δ ↔ ∃ (n : ℤ) (r : R), IsUnit r ∧ Δ = C r * T n * Δ₀ := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := Module.IsOrderB.associated h₀ h
    obtain ⟨n, r, hr, hnr⟩ := LaurentPolynomial.isUnit_iff_exists_C_mul_T.mp u.isUnit
    exact ⟨n, r, hr, by rw [← hu, hnr, mul_comm]⟩
  · rintro ⟨n, r, hr, rfl⟩
    exact Module.IsOrderB.unit_mul h₀ ((hr.map C).mul (isUnit_T n))

/-- **The two forms of the twisted Alexander polynomial, one way.**  A twisted Alexander
polynomial of `(X, α, φ)`, for `α` and `φ` on the fundamental group with the concatenation
product, is a twisted Alexander polynomial in the sense of `IsTwistedAlexanderPolynomial` for
`φ` and `α` both carried to Mathlib's fundamental group along the isomorphism `concatEquiv`,
which inverts a loop class. -/
theorem isPolynomial_iff_isTwistedAlexanderPolynomial :
    IsPolynomial X x₀ α φ i Δ ↔
      IsTwistedAlexanderPolynomial (φ.comp (concatEquiv X x₀).toMonoidHom)
        (α.comp (concatEquiv X x₀).toMonoidHom) i Δ := by
  change Module.IsOrderB R[T;T⁻¹] (TwistedAlexanderB.module
      (φ.comp (concatEquiv X x₀).toMonoidHom) (α.comp (concatEquiv X x₀).toMonoidHom) i) Δ ↔ _
  exact Iff.rfl

/-- **The two forms of the twisted Alexander polynomial, the other way.**  A twisted Alexander
polynomial in the sense of `IsTwistedAlexanderPolynomial`, for a homomorphism `ψ` and a
representation `ρ` of Mathlib's fundamental group, is a twisted Alexander polynomial of
`(X, ρ', ψ')` for `ρ'` and `ψ'` the same representation and the same homomorphism carried along
the inverse of `concatEquiv` to the fundamental group with the concatenation product. -/
theorem isTwistedAlexanderPolynomial_iff_isPolynomial
    (ψ : FundamentalGroup X x₀ →* Multiplicative ℤ)
    (ρ : Representation R (FundamentalGroup X x₀) V) :
    IsTwistedAlexanderPolynomial ψ ρ i Δ ↔
      IsPolynomial X x₀ (ρ.comp (concatEquiv X x₀).symm.toMonoidHom)
        (ψ.comp (concatEquiv X x₀).symm.toMonoidHom) i Δ := by
  have h : (ρ.comp (concatEquiv X x₀).symm.toMonoidHom).comp
      (concatEquiv X x₀).toMonoidHom = ρ :=
    MonoidHom.ext fun g => congrArg ρ ((concatEquiv X x₀).symm_apply_apply g)
  have hψ : (ψ.comp (concatEquiv X x₀).symm.toMonoidHom).comp
      (concatEquiv X x₀).toMonoidHom = ψ :=
    MonoidHom.ext fun g => congrArg ψ ((concatEquiv X x₀).symm_apply_apply g)
  rw [isPolynomial_iff_isTwistedAlexanderPolynomial, h, hψ]

end General

section SphereBundle

variable {R : Type} [CommRing R] {m : ℕ}
  {x₀ : Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1}
  (φ : FundamentalGroup.Concat (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    x₀ →* Multiplicative ℤ)
  {a : FundamentalGroup.Concat (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    x₀}

/-- **The twisted Alexander polynomial of `S¹ × S^m` in degree `m`.**  For `m ≥ 2`, a generator
`a` of the fundamental group, a homomorphism `φ` with `d = φ(a) ≠ 0` and the trivial
representation on `R`, the polynomial `t^d - 1` is a twisted Alexander polynomial of degree
`m`. -/
theorem isPolynomial_circle_prod_sphere (hm : 2 ≤ m) (ha : ∀ g, g ∈ Subgroup.zpowers a)
    (hd : φ a ≠ 1) :
    IsPolynomial (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) x₀
      (Representation.trivial R _ R) φ m (T (φ a).toAdd - 1) := by
  obtain ⟨e⟩ := nonempty_module_circle_prod_sphere_linearEquiv (R := R) φ hm ha hd
  exact Module.IsOrderB.map_linearEquiv e.symm (Module.isOrder_quotient_span_singleton _)

/-- Over a domain, the twisted Alexander polynomials of degree `m` of `S¹ × S^m`, `m ≥ 2`, for
the trivial representation are the unit multiples of `t^d - 1`, where `d ≠ 0` is the value of
`φ` on a generator of the fundamental group. -/
theorem isPolynomial_circle_prod_sphere_iff [IsDomain R] (hm : 2 ≤ m)
    (ha : ∀ g, g ∈ Subgroup.zpowers a) (hd : φ a ≠ 1) (Δ : R[T;T⁻¹]) :
    IsPolynomial (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) x₀
      (Representation.trivial R _ R) φ m Δ ↔ Associated Δ (T (φ a).toAdd - 1) :=
  ⟨fun h => Module.IsOrderB.associated h (isPolynomial_circle_prod_sphere φ hm ha hd),
    fun h => Module.IsOrderB.of_associated (isPolynomial_circle_prod_sphere φ hm ha hd) h.symm⟩

/-- **The other degrees.**  For `m ≥ 2`, a generator `a` of the fundamental group, a
homomorphism `φ` with `φ(a) ≠ 0` and the trivial representation on `R`, the twisted Alexander
polynomials of `S¹ × S^m` in the degrees other than `0` and `m` are the units. -/
theorem isPolynomial_circle_prod_sphere_iff_isUnit (hm : 2 ≤ m)
    (ha : ∀ g, g ∈ Subgroup.zpowers a) (hd : φ a ≠ 1) {j : ℕ} (hj : j ≠ 0) (hjm : j ≠ m)
    (Δ : R[T;T⁻¹]) :
    IsPolynomial (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) x₀
      (Representation.trivial R _ R) φ j Δ ↔ IsUnit Δ := by
  have := subsingleton_module_circle_prod_sphere (R := R) φ hm ha hd hj hjm
  exact Module.isOrder_iff_isUnit_of_subsingleton
    (M := TwistedAlexander.module (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
      x₀ (Representation.trivial R _ R) φ j)

end SphereBundle

section ThreeManifold

variable {x₀ : Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
  (φ : FundamentalGroup.Concat (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x₀ →*
    Multiplicative ℤ)
  {a : FundamentalGroup.Concat (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x₀}

/-- **Not every polynomial is one.**  The constant `1` is not a twisted Alexander polynomial of
degree two of the closed 3-manifold `S¹ × S²` for the trivial representation on `ℤ` and a
non-zero class `φ`. -/
theorem not_isPolynomial_circle_prod_sphere_two_one (ha : ∀ g, g ∈ Subgroup.zpowers a)
    (hd : φ a ≠ 1) :
    ¬ IsPolynomial (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x₀
      (Representation.trivial ℤ _ ℤ) φ 2 1 := by
  rw [isPolynomial_circle_prod_sphere_iff φ le_rfl ha hd]
  intro h
  have hu : IsUnit (T (φ a).toAdd - 1 : ℤ[T;T⁻¹]) := h.isUnit_iff.1 isUnit_one
  have h0 : IsUnit (TwistedAlexanderB.evalOne (T (φ a).toAdd - 1)) :=
    hu.map TwistedAlexanderB.evalOne
  rw [map_sub, TwistedAlexanderB.evalOne_T, map_one, sub_self] at h0
  exact not_isUnit_zero h0

/-- **The closed 3-manifold `S¹ × S²`.**  It has a surjective homomorphism `φ` of its
fundamental group to the integers for which, with the trivial representation on `ℤ`, `t - 1` is
a twisted Alexander polynomial of degree two and `1` is one of degree one and one of degree
three. -/
theorem exists_isPolynomial_circle_prod_sphere_two
    (x₀ : Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ φ : FundamentalGroup.Concat (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x₀ →*
        Multiplicative ℤ,
      Function.Surjective φ ∧
      IsPolynomial (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x₀
        (Representation.trivial ℤ _ ℤ) φ 2 (T 1 - 1) ∧
      IsPolynomial (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x₀
        (Representation.trivial ℤ _ ℤ) φ 1 1 ∧
      IsPolynomial (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x₀
        (Representation.trivial ℤ _ ℤ) φ 3 1 := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  obtain ⟨a, φ, ha, hφ⟩ :=
    AlgebraicTopology.exists_op_generator_and_hom_fundamentalGroup_circle_prod
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x₀
  have hd : φ a ≠ 1 := by
    rw [hφ]
    intro h
    have h1 := congrArg Multiplicative.toAdd h
    simp at h1
  have h2 := isPolynomial_circle_prod_sphere (R := ℤ) φ le_rfl ha hd
  rw [hφ, toAdd_ofAdd] at h2
  refine ⟨φ, fun n => ⟨a ^ Multiplicative.toAdd n, ?_⟩, h2,
    (isPolynomial_circle_prod_sphere_iff_isUnit φ le_rfl ha hd one_ne_zero (by decide) 1).2
      isUnit_one,
    (isPolynomial_circle_prod_sphere_iff_isUnit φ le_rfl ha hd (by decide) (by decide) 1).2
      isUnit_one⟩
  rw [map_zpow, hφ, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  rfl

/-- **The solid torus.**  Let `φ` be a non-trivial homomorphism of the fundamental group of the
solid torus `S¹ × D²` to the integers and `α` a homomorphism of it to a group `G`.  The twisted
Alexander polynomials of `(S¹ × D², α, φ)` over `ℤ`, for the action on `ℤ[G]` through `α`, are
the units of `ℤ[t^{±1}]` in every degree `i ≥ 1`. -/
theorem isPolynomial_solidTorus_iff_isUnit {x₀ : Circle × Metric.closedBall (0 : ℂ) 1}
    (φ : FundamentalGroup.Concat (Circle × Metric.closedBall (0 : ℂ) 1) x₀ →* Multiplicative ℤ)
    (hφ : φ ≠ 1) {G : Type} [Group G]
    (α : FundamentalGroup.Concat (Circle × Metric.closedBall (0 : ℂ) 1) x₀ →* G) (i : ℕ)
    (hi : 1 ≤ i) (Δ : ℤ[T;T⁻¹]) :
    IsPolynomial (Circle × Metric.closedBall (0 : ℂ) 1) x₀
      ((Representation.leftRegular ℤ G).comp α) φ i Δ ↔ IsUnit Δ := by
  have hφ' : φ.comp (concatEquiv _ x₀).toMonoidHom ≠ 1 := fun h => hφ (MonoidHom.ext fun g => by
    have h1 := congrArg (fun f : FundamentalGroup (Circle × Metric.closedBall (0 : ℂ) 1) x₀ →*
      Multiplicative ℤ => f ((concatEquiv _ x₀).symm g)) h
    simpa using h1)
  exact TwistedAlexanderB.isModuleOrder_solidTorus_iff_isUnit
    (φ.comp (concatEquiv _ x₀).toMonoidHom) hφ' (α.comp (concatEquiv _ x₀).toMonoidHom) i hi Δ

end ThreeManifold

section CircleValues

variable {R : Type} [CommRing R] (z : Circle)

/-- **The circle, degree zero.**  Let `a` be the class of the loop that runs once around the
circle in the positive direction.  For a representation on `R` in which `a` acts as
multiplication by `c`, the polynomial `c t^{φ(a)} - 1` is a twisted Alexander polynomial of
degree zero of the circle. -/
theorem isPolynomial_circle_zero (α : Representation R (FundamentalGroup.Concat Circle z) R)
    (φ : FundamentalGroup.Concat Circle z →* Multiplicative ℤ)
    (a : FundamentalGroup.Concat Circle z)
    (ha : Circle.fundamentalGroupEquiv z a.unop = Multiplicative.ofAdd 1) (c : R)
    (hα : ∀ v : R, α a v = c * v) :
    IsPolynomial Circle z α φ 0 (C c * T (φ a).toAdd - 1) := by
  obtain ⟨e⟩ := nonempty_quotient_span_linearEquiv_module_circle_zero z α φ a ha c hα
  exact Module.IsOrderB.map_linearEquiv e (Module.isOrder_quotient_span_singleton _)

/-- **The representation is seen.**  For the sign representation on `ℤ`, in which the positive
loop `a` acts as `-1`, and a class `φ` with `φ(a) = 1`, the twisted Alexander polynomial of
degree zero of the circle is `t + 1`, and the untwisted value `t - 1` is not one. -/
theorem isPolynomial_circle_zero_sign
    (α : Representation ℤ (FundamentalGroup.Concat Circle z) ℤ)
    (φ : FundamentalGroup.Concat Circle z →* Multiplicative ℤ)
    (a : FundamentalGroup.Concat Circle z)
    (ha : Circle.fundamentalGroupEquiv z a.unop = Multiplicative.ofAdd 1)
    (hφ : φ a = Multiplicative.ofAdd 1) (hα : ∀ v : ℤ, α a v = -v) :
    IsPolynomial Circle z α φ 0 (T 1 + 1) ∧ ¬ IsPolynomial Circle z α φ 0 (T 1 - 1) := by
  have h := isPolynomial_circle_zero z α φ a ha (-1) (fun v => by rw [hα, neg_one_mul])
  rw [hφ, toAdd_ofAdd] at h
  have h' : IsPolynomial Circle z α φ 0 (T 1 + 1) := by
    refine Module.IsOrderB.of_associated h ⟨-1, ?_⟩
    simp only [Units.val_neg, Units.val_one, map_neg, map_one]
    ring
  refine ⟨h', fun h'' => ?_⟩
  obtain ⟨c, hc⟩ := (Module.IsOrderB.dvd_dvd h'' h').1
  have h1 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)) hc
  simp [LaurentPolynomial.eval₂_T] at h1

/-- **The direction of `t` is seen.**  For a representation on the field with five elements in
which the positive loop `a` acts as multiplication by `2`, and a class `φ` with `φ(a) = 1`, the
twisted Alexander polynomial of degree zero of the circle is `2 t - 1`, and `t - 2`, which is
`2 t⁻¹ - 1` up to a unit, is not one. -/
theorem isPolynomial_circle_zero_zmod_five
    (α : Representation (ZMod 5) (FundamentalGroup.Concat Circle z) (ZMod 5))
    (φ : FundamentalGroup.Concat Circle z →* Multiplicative ℤ)
    (a : FundamentalGroup.Concat Circle z)
    (ha : Circle.fundamentalGroupEquiv z a.unop = Multiplicative.ofAdd 1)
    (hφ : φ a = Multiplicative.ofAdd 1) (hα : ∀ v : ZMod 5, α a v = 2 * v) :
    IsPolynomial Circle z α φ 0 (C 2 * T 1 - 1) ∧ ¬ IsPolynomial Circle z α φ 0 (T 1 - C 2) := by
  have h := isPolynomial_circle_zero z α φ a ha 2 hα
  rw [hφ, toAdd_ofAdd] at h
  refine ⟨h, fun h' => ?_⟩
  obtain ⟨c, hc⟩ := (Module.IsOrderB.dvd_dvd h' h).1
  have h1 := congrArg (LaurentPolynomial.eval₂ (RingHom.id (ZMod 5))
    (Units.mkOfMulEqOne (2 : ZMod 5) 3 (by decide))) hc
  simp only [map_sub, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, zpow_one,
    Units.val_mkOfMulEqOne, RingHom.id_apply, map_one, sub_self, zero_mul] at h1
  revert h1
  decide

/-- **The data of the last tests exist.**  For every unit `c` of `R` there are a class `a` of
winding number `1`, a homomorphism `φ` with `φ(a) = 1` and a representation `α` on `R` in which
`a` acts as multiplication by `c`; and then `c t - 1` is a twisted Alexander polynomial of
degree zero of the circle. -/
theorem exists_isPolynomial_circle_zero (c : Rˣ) :
    ∃ (a : FundamentalGroup.Concat Circle z)
      (φ : FundamentalGroup.Concat Circle z →* Multiplicative ℤ)
      (α : Representation R (FundamentalGroup.Concat Circle z) R),
      Circle.fundamentalGroupEquiv z a.unop = Multiplicative.ofAdd 1 ∧
      φ a = Multiplicative.ofAdd 1 ∧ (∀ v : R, α a v = (c : R) * v) ∧
      IsPolynomial Circle z α φ 0 (C (c : R) * T 1 - 1) := by
  obtain ⟨a, φ, α, ha, hφ, hα⟩ := Circle.exists_op_windingClass_hom_representation (R := R) z c
  have h := isPolynomial_circle_zero z α φ a ha (c : R) hα
  rw [hφ, toAdd_ofAdd] at h
  exact ⟨a, φ, α, ha, hφ, hα, h⟩

/-- **The circle, degrees at least two.**  For every commutative ring `R`, every representation
and every class `φ`, the twisted Alexander polynomials of degree `i ≥ 2` of the circle are the
units of `R[t^{±1}]`. -/
theorem isPolynomial_circle_iff_isUnit_of_two_le {V : Type} [AddCommGroup V] [Module R V]
    (α : Representation R (FundamentalGroup.Concat Circle z) V)
    (φ : FundamentalGroup.Concat Circle z →* Multiplicative ℤ) (i : ℕ) (hi : 2 ≤ i)
    (Δ : R[T;T⁻¹]) :
    IsPolynomial Circle z α φ i Δ ↔ IsUnit Δ := by
  have : Subsingleton (TwistedAlexander.module Circle z α φ i) :=
    subsingleton_twistedHomology_circle_of_two_le z (Rep.of (tensorRep α φ)) i hi
  exact Module.isOrder_iff_isUnit_of_subsingleton (M := TwistedAlexander.module Circle z α φ i)

end CircleValues

/-! ### The base point and homeomorphisms -/

section BasePoint

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] (X : Type) [TopologicalSpace X]
  {x₀ x₁ : X} (p : Path x₀ x₁) (α : Representation R (FundamentalGroup.Concat X x₁) V)
  (φ : FundamentalGroup.Concat X x₁ →* Multiplicative ℤ) (i : ℕ)

/-- **Independence of the base point, for the modules.**  Let `p` be a path from `x₀` to `x₁`
and let `α`, `φ` be a representation and a class of the fundamental group at `x₁`.  The twisted
Alexander module at the base point `x₀`, for `α` and `φ` carried to `x₀` along the isomorphism
`g ↦ p⁻¹ · g · p` of the fundamental groups, is isomorphic to the twisted Alexander module at
`x₁` for `α` and `φ`. -/
theorem nonempty_module_linearEquiv_of_path :
    Nonempty (TwistedAlexander.module X x₀
        (α.comp (FundamentalGroup.Concat.basepointChange p).toMonoidHom)
        (φ.comp (FundamentalGroup.Concat.basepointChange p).toMonoidHom) i ≃ₗ[R[T;T⁻¹]]
      TwistedAlexander.module X x₁ α φ i) := by
  have hφ : (φ.comp (FundamentalGroup.Concat.basepointChange p).toMonoidHom).comp
      (concatEquiv X x₀).toMonoidHom =
      (φ.comp (concatEquiv X x₁).toMonoidHom).comp
        (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom :=
    MonoidHom.ext fun g => congrArg φ (congrArg MulOpposite.op
      (map_inv (FundamentalGroup.fundamentalGroupMulEquivOfPath p) g))
  have hα : (α.comp (FundamentalGroup.Concat.basepointChange p).toMonoidHom).comp
      (concatEquiv X x₀).toMonoidHom =
      (α.comp (concatEquiv X x₁).toMonoidHom).comp
        (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom :=
    MonoidHom.ext fun g => congrArg α (congrArg MulOpposite.op
      (map_inv (FundamentalGroup.fundamentalGroupMulEquivOfPath p) g))
  have h := TwistedAlexanderB.nonempty_module_linearEquiv_of_path p
    (φ.comp (concatEquiv X x₁).toMonoidHom) (α.comp (concatEquiv X x₁).toMonoidHom) i
  rw [← hφ, ← hα] at h
  exact h

/-- **Independence of the base point.**  Let `p` be a path from `x₀` to `x₁` and let `α`, `φ`
be a representation and a class of the fundamental group at `x₁`.  The twisted Alexander
polynomials at the base point `x₀`, for `α` and `φ` carried to `x₀` along the isomorphism
`g ↦ p⁻¹ · g · p` of the fundamental groups, are the twisted Alexander polynomials at `x₁` for
`α` and `φ`. -/
theorem isPolynomial_basePoint_iff (Δ : R[T;T⁻¹]) :
    IsPolynomial X x₀ (α.comp (FundamentalGroup.Concat.basepointChange p).toMonoidHom)
        (φ.comp (FundamentalGroup.Concat.basepointChange p).toMonoidHom) i Δ ↔
      IsPolynomial X x₁ α φ i Δ := by
  obtain ⟨e⟩ := nonempty_module_linearEquiv_of_path X p α φ i
  exact ⟨fun h => Module.IsOrderB.map_linearEquiv e h,
    fun h => Module.IsOrderB.map_linearEquiv e.symm h⟩

end BasePoint

section Homeomorph

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] {X Y : Type}
  [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y) (x₀ : X)
  (α : Representation R (FundamentalGroup.Concat Y (h x₀)) V)
  (φ : FundamentalGroup.Concat Y (h x₀) →* Multiplicative ℤ) (i : ℕ)

/-- The homomorphism of fundamental groups induced by a homeomorphism commutes with the passage
from Mathlib's fundamental group to the group with the concatenation product. -/
theorem concat_map_concatEquiv (g : FundamentalGroup X x₀) :
    FundamentalGroup.Concat.map (h : C(X, Y)) rfl (concatEquiv X x₀ g) =
      concatEquiv Y (h x₀) (FundamentalGroup.map (h : C(X, Y)) x₀ g) := by
  change MulOpposite.op (FundamentalGroup.mapOfEq (h : C(X, Y)) rfl g⁻¹) =
    MulOpposite.op (FundamentalGroup.map (h : C(X, Y)) x₀ g)⁻¹
  rw [map_inv]
  congr 2
  simp [FundamentalGroup.mapOfEq]

/-- **Invariance under homeomorphisms, for the modules.**  Let `h : X ≃ₜ Y` be a homeomorphism
and `α`, `φ` a representation and a class of the fundamental group of `Y` at `h x₀`.  The
twisted Alexander module of `X` at `x₀`, for `α` and `φ` carried to `X` along the homomorphism
of fundamental groups induced by `h`, is isomorphic to the twisted Alexander module of `Y` at
`h x₀` for `α` and `φ`. -/
theorem nonempty_module_linearEquiv_of_homeomorph :
    Nonempty (TwistedAlexander.module X x₀
        (α.comp (FundamentalGroup.Concat.map (h : C(X, Y)) rfl))
        (φ.comp (FundamentalGroup.Concat.map (h : C(X, Y)) rfl)) i ≃ₗ[R[T;T⁻¹]]
      TwistedAlexander.module Y (h x₀) α φ i) := by
  have hφ : (φ.comp (FundamentalGroup.Concat.map (h : C(X, Y)) rfl)).comp
      (concatEquiv X x₀).toMonoidHom =
      (φ.comp (concatEquiv Y (h x₀)).toMonoidHom).comp
        (FundamentalGroup.map (h : C(X, Y)) x₀) :=
    MonoidHom.ext fun g => congrArg φ (concat_map_concatEquiv h x₀ g)
  have hα : (α.comp (FundamentalGroup.Concat.map (h : C(X, Y)) rfl)).comp
      (concatEquiv X x₀).toMonoidHom =
      (α.comp (concatEquiv Y (h x₀)).toMonoidHom).comp
        (FundamentalGroup.map (h : C(X, Y)) x₀) :=
    MonoidHom.ext fun g => congrArg α (concat_map_concatEquiv h x₀ g)
  have h' := TwistedAlexanderB.nonempty_module_linearEquiv_of_homeomorph h x₀
    (φ.comp (concatEquiv Y (h x₀)).toMonoidHom) (α.comp (concatEquiv Y (h x₀)).toMonoidHom) i
  rw [← hφ, ← hα] at h'
  exact h'

/-- **Invariance under homeomorphisms.**  Let `h : X ≃ₜ Y` be a homeomorphism and `α`, `φ` a
representation and a class of the fundamental group of `Y` at `h x₀`.  The twisted Alexander
polynomials of `X` at `x₀`, for `α` and `φ` carried to `X` along the homomorphism of fundamental
groups induced by `h`, are the twisted Alexander polynomials of `Y` at `h x₀` for `α` and
`φ`. -/
theorem isPolynomial_homeomorph_iff (Δ : R[T;T⁻¹]) :
    IsPolynomial X x₀ (α.comp (FundamentalGroup.Concat.map (h : C(X, Y)) rfl))
        (φ.comp (FundamentalGroup.Concat.map (h : C(X, Y)) rfl)) i Δ ↔
      IsPolynomial Y (h x₀) α φ i Δ := by
  obtain ⟨e⟩ := nonempty_module_linearEquiv_of_homeomorph h x₀ α φ i
  exact ⟨fun h' => Module.IsOrderB.map_linearEquiv e h',
    fun h' => Module.IsOrderB.map_linearEquiv e.symm h'⟩

end Homeomorph

end TwistedAlexander
