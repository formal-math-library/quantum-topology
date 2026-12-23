import Canon.RingTheory.FilteredRing.AssociatedGraded
import Canon.RingTheory.WeylAlgebra.Basic
import Canon.RingTheory.WeylAlgebra.Holonomic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

noncomputable section

open MvPolynomial

universe u v w

namespace WeylAlgebra

variable {R : Type u} [CommRing R] {ι : Type v} {A : Type w} [Ring A] [Algebra R A]

/-- The presentation of `D(n)`: `x_i, d_i` in an `R`-algebra with `[x_i, x_j] = [d_i, d_j] = 0`,
`[d_i, x_j] = δ_{ij}` give the algebra map `X_i ↦ x_i`, `∂_i ↦ d_i`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 23, prose.
Catalogue: rt-con-fourier-automorphism-weyl-algebra. -/
def lift (x d : ι → A) (hx : ∀ i j, x i * x j = x j * x i) (hd : ∀ i j, d i * d j = d j * d i)
    (hdx : ∀ i j, i ≠ j → d i * x j = x j * d i) (hdxs : ∀ i, d i * x i = x i * d i + 1) :
    WeylAlgebra R ι →ₐ[R] A :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (Sum.elim x d), by
    rintro _ _ (⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j, h⟩ | ⟨i⟩) <;>
      simp only [map_mul, map_add, map_one, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr]
    exacts [hx i j, hd i j, hdx i j h, hdxs i]⟩

variable (R ι)

/-- The action of `D(n)` on `R(X) = R[X_i]` (`X = 𝔸ⁿ`): `X_i` by multiplication, `∂_i` by
`∂/∂X_i`; the source's `D_X` is the image (an isomorphism in characteristic zero).
See more: Miličić, *Lectures on algebraic theory of D-modules*, §10, unnumbered, p. 44, prose.
Catalogue: rt-con-extension-automorphism-x-automorphism-d-x. -/
def polynomialAction : WeylAlgebra R ι →ₐ[R] Module.End R (MvPolynomial ι R) :=
  have hc (a b : ι) (f : MvPolynomial ι R) : pderiv a (pderiv b f) = pderiv b (pderiv a f) :=
    sub_eq_zero.1 <| by rw [← Derivation.commutator_apply, show ⁅pderiv a, pderiv b⁆ = 0 from
      derivation_ext fun c => by
        classical simp only [Derivation.commutator_apply, pderiv_X, Pi.single_apply, apply_ite,
          Derivation.map_one_eq_zero, map_zero, ite_self, sub_self, Derivation.coe_zero,
          Pi.zero_apply]]; rfl
  lift (fun i => LinearMap.mulLeft R (MvPolynomial.X i)) (fun i => (pderiv i).toLinearMap)
    (fun _ _ => LinearMap.ext fun f => mul_left_comm _ _ f) (fun _ _ => LinearMap.ext (hc _ _))
    (fun i j h => LinearMap.ext fun f => by
      classical simp only [Module.End.mul_apply, LinearMap.mulLeft_apply, Derivation.coeFn_coe,
        Derivation.leibniz, smul_eq_mul, pderiv_X, ne_eq, h, not_false_eq_true,
        Pi.single_eq_of_ne', mul_zero, add_zero])
    (fun i => LinearMap.ext fun f => by
      simp only [Module.End.mul_apply, LinearMap.mulLeft_apply, Derivation.coeFn_coe,
        Derivation.leibniz, smul_eq_mul, pderiv_X_self, mul_one, add_comm, LinearMap.add_apply,
        Module.End.one_apply])

/-- The Bernstein filtration `D_p(n)` (`WeylAlgebra.bernsteinFiltration`, `D_p(n) = 0` for `p < 0`)
is a ring filtration of `D(n)`, with `F_lt p = D_{p-1}(n)`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 23-24, prose.
Catalogue: rt-con-bernstein-filtration. -/
instance isRingFiltration_bernsteinFiltration :
    IsRingFiltration (fun p => (bernsteinFiltration R ι p).toAddSubgroup)
      (fun p => if p = 0 then ⊥ else (bernsteinFiltration R ι (p - 1)).toAddSubgroup) :=
  have h1 : 1 ≤ Submodule.span R (insert 1 (Set.range X ∪ Set.range D)) :=
    Submodule.one_le.2 (Submodule.subset_span (Set.mem_insert _ _))
  have hm {i j : ℕ} (h : i ≤ j) : bernsteinFiltration R ι i ≤ bernsteinFiltration R ι j :=
    pow_le_pow_right' h1 h
  { mono := fun _ _ h _ hx => hm h hx
    is_le := fun {i j} h x hx => by rw [if_neg (by omega)]; exact hm (by omega) hx
    is_sup := fun B j hB => by split_ifs with hj; exacts [bot_le, hB (j - 1) (by omega)]
    one_mem := Submodule.one_le.1 (pow_zero _).ge
    mul_mem := fun {i j _ _} ha hb => by
      change _ ∈ bernsteinFiltration R ι (i + j); rw [bernsteinFiltration, pow_add]
      exact Submodule.mul_mem_mul ha hb }

/-- The filtration `F^(s)` of `D(n)`: `F^(s)_m D(n)` is the span of `X^I ∂^J`, `|I| + s|J| ≤ m`.
`F^(1)` is the Bernstein filtration; `s = 0` (allowed) gives the `X`-degree filtration.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §7, unnumbered, p. 28.
Catalogue: rt-con-f-filtration-weyl-algebra-d. -/
def fFiltration (s m : ℕ) : Submodule R (WeylAlgebra R ι) :=
  ⨆ (a : ℕ) (b : ℕ) (_ : a + s * b ≤ m),
    Submodule.span R (Set.range X) ^ a * Submodule.span R (Set.range D) ^ b

/-- The action of `D(n)` on `A = R[X_i, ξ_i]` (`X_i = X (inl i)`, `ξ_i = X (inr i)`) by
`X_i ↦ X_i ·`, `∂_i ↦ ξ_i · + ∂/∂X_i`; it sends `X^I ∂^J` to `f ↦ X^I ξ^J f + …`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §7, unnumbered, p. 30.
Catalogue: rt-not-symbol-projections-p-p. -/
def symbolAction : WeylAlgebra R ι →ₐ[R] Module.End R (MvPolynomial (ι ⊕ ι) R) :=
  have hc (a b : ι ⊕ ι) (f : MvPolynomial (ι ⊕ ι) R) :
      pderiv a (pderiv b f) = pderiv b (pderiv a f) := sub_eq_zero.1 <| by
    rw [← Derivation.commutator_apply, show ⁅pderiv a, pderiv b⁆ = 0 from derivation_ext
      fun c => by
        classical simp only [Derivation.commutator_apply, pderiv_X, Pi.single_apply, apply_ite,
          Derivation.map_one_eq_zero, map_zero, ite_self, sub_self, Derivation.coe_zero,
          Pi.zero_apply]]; rfl
  lift (fun i => LinearMap.mulLeft R (MvPolynomial.X (.inl i)))
    (fun i => LinearMap.mulLeft R (MvPolynomial.X (.inr i)) + (pderiv (.inl i)).toLinearMap)
    (fun _ _ => LinearMap.ext fun f => mul_left_comm _ _ f)
    (fun i j => LinearMap.ext fun f => by
      classical simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.mulLeft_apply,
        Derivation.coeFn_coe, map_add, Derivation.leibniz, smul_eq_mul, pderiv_X, ne_eq,
        reduceCtorEq, not_false_eq_true, Pi.single_eq_of_ne, mul_zero, add_zero,
        hc (.inl i) (.inl j)]; ring)
    (fun i j h => LinearMap.ext fun f => by
      classical simp only [Module.End.mul_apply, LinearMap.mulLeft_apply, LinearMap.add_apply,
        Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul, pderiv_X, ne_eq, Sum.inl.injEq, h,
        not_false_eq_true, Pi.single_eq_of_ne', mul_zero, add_zero]; ring)
    (fun i => LinearMap.ext fun f => by
      classical simp only [Module.End.mul_apply, LinearMap.mulLeft_apply, LinearMap.add_apply,
        Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_eq_same,
        mul_one, Module.End.one_apply]; ring)

/-- The symbol `Symb(T) = T · 1 ∈ A = R[X, ξ]`: `Symb(Σ a_{IJ} X^I ∂^J) = Σ a_{IJ} X^I ξ^J`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §7, unnumbered, p. 30.
Catalogue: rt-not-symbol-projections-p-p. -/
def symbol : WeylAlgebra R ι →ₗ[R] MvPolynomial (ι ⊕ ι) R :=
  LinearMap.applyₗ 1 ∘ₗ (symbolAction R ι).toLinearMap

/-- `σ_p^(s)(T)`: the weight-`p` component of `Symb(T)` (weights `X_i ↦ 1`, `ξ_i ↦ s`), the image
of `T ∈ F^(s)_p D(n)` in `Gr^(s)_p D(n) = A_p`; `σ_p` is `MvPolynomial.homogeneousComponent p`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §7, unnumbered, p. 30.
Catalogue: rt-not-symbol-projections-p-p. -/
def symbolProjection (s p : ℕ) : WeylAlgebra R ι →ₗ[R] MvPolynomial (ι ⊕ ι) R :=
  weightedHomogeneousComponent (Sum.elim (fun _ => 1) fun _ => s) p ∘ₗ symbol R ι

/-- The Fourier automorphism `F` of `D(n)`: `F(X_i) = ∂_i`, `F(∂_i) = -X_i`; its inverse sends
`X_i ↦ -∂_i`, `∂_i ↦ X_i`, and `ι = F²` is `X_i ↦ -X_i`, `∂_i ↦ -∂_i`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, p. 23, prose.
Catalogue: rt-con-fourier-automorphism-weyl-algebra. -/
def fourier : WeylAlgebra R ι ≃ₐ[R] WeylAlgebra R ι :=
  have hXX (i j : ι) : (X i * X j : WeylAlgebra R ι) = X j * X i := by
    simpa only [map_mul, X] using RingQuot.mkAlgHom_rel R (Rel.XX i j)
  have hDD (i j : ι) : (D i * D j : WeylAlgebra R ι) = D j * D i := by
    simpa only [map_mul, D] using RingQuot.mkAlgHom_rel R (Rel.DD i j)
  have hDX (i j : ι) (h : i ≠ j) : (D i * X j : WeylAlgebra R ι) = X j * D i := by
    simpa only [map_mul, X, D] using RingQuot.mkAlgHom_rel R (Rel.DX i j h)
  have hDXs (i : ι) : (D i * X i : WeylAlgebra R ι) = X i * D i + 1 := by
    simpa only [map_mul, map_add, map_one, X, D] using RingQuot.mkAlgHom_rel R (Rel.DXSelf i)
  have hext (f : WeylAlgebra R ι →ₐ[R] WeylAlgebra R ι) (hx : ∀ i, f (X i) = X i)
      (hd : ∀ i, f (D i) = D i) : f = AlgHom.id R _ := RingQuot.ringQuot_ext' _ _ _ <|
    FreeAlgebra.hom_ext <| funext fun a => by rcases a with i | i; exacts [hx i, hd i]
  have hmm {a b : WeylAlgebra R ι} (h : a * b = b * a) : -a * -b = -b * -a :=
    (neg_mul_neg a b).trans (h.trans (neg_mul_neg b a).symm)
  have hnc {a b : WeylAlgebra R ι} (h : a * b = b * a) : -a * b = b * -a :=
    (neg_mul a b).trans ((congrArg Neg.neg h).trans (mul_neg b a).symm)
  have hns {a b : WeylAlgebra R ι} (h : b * a = a * b + 1) : -a * b = b * -a + 1 :=
    ((neg_mul a b).trans (by abel : -(a * b) = -(a * b + 1) + 1)).trans <|
      (congrArg (fun t => -t + 1) h.symm).trans (congrArg (· + 1) (mul_neg b a).symm)
  have hns' {a b : WeylAlgebra R ι} (h : a * b = b * a + 1) : b * -a = -a * b + 1 :=
    ((mul_neg b a).trans (by abel : -(b * a) = -(b * a + 1) + 1)).trans <|
      (congrArg (fun t => -t + 1) h.symm).trans (congrArg (· + 1) (neg_mul a b).symm)
  let F : WeylAlgebra R ι →ₐ[R] WeylAlgebra R ι := lift D (fun i => -X i) hDD
    (fun i j => hmm (hXX i j)) (fun i j h => hnc (hDX j i (Ne.symm h)).symm) (hns <| hDXs ·)
  let G : WeylAlgebra R ι →ₐ[R] WeylAlgebra R ι := lift (fun i => -D i) X (hmm <| hDD · ·)
    hXX (fun i j h => (hnc (hDX j i (Ne.symm h))).symm) (hns' <| hDXs ·)
  have h (i : ι) : F (X i) = D i ∧ F (D i) = -X i ∧ G (X i) = -D i ∧ G (D i) = X i := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      exact (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
  AlgEquiv.ofAlgHom F G
    (hext _ (fun i => (congrArg F (h i).2.2.1).trans <| (map_neg F _).trans <|
        (congrArg Neg.neg (h i).2.1).trans (neg_neg _))
      fun i => (congrArg F (h i).2.2.2).trans (h i).1)
    (hext _ (fun i => (congrArg G (h i).1).trans (h i).2.2.2)
      fun i => (congrArg G (h i).2.1).trans <| (map_neg G _).trans <|
        (congrArg Neg.neg (h i).2.2.1).trans (neg_neg _))

/-- The extension of an automorphism `α` of `R(X) = R[X_i]` to differential operators: `T` goes to
`α ∘ T ∘ α⁻¹`, so that multiplication by `f` goes to multiplication by `α f`. The values are given
as operators on `R(X)`; for finitely many variables they are the operators of `D_X`, so this is the
automorphism of `D_X` that extends `α`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §10, unnumbered, p. 44, prose.
Catalogue: rt-con-extension-automorphism-x-automorphism-d-x. -/
def extendAut (α : MvPolynomial ι R ≃ₐ[R] MvPolynomial ι R) :
    WeylAlgebra R ι →ₐ[R] Module.End R (MvPolynomial ι R) :=
  (α.toLinearEquiv.conjAlgEquiv R).toAlgHom.comp (polynomialAction R ι)

/-- The Fourier transform `F(M)` of `D(n)`-modules: `M` with `T` acting by `F(T)`, the twist
`F̃` by the Fourier automorphism; an autoequivalence of `ModuleCat D(n)`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §6, unnumbered, p. 25.
Catalogue: rt-con-fourier-transform-d-module-affine-space. -/
def fourierTransform : ModuleCat.{w} (WeylAlgebra R ι) ≌ ModuleCat.{w} (WeylAlgebra R ι) :=
  ModuleCat.restrictScalarsEquivalenceOfRingEquiv (fourier R ι).toRingEquiv

end WeylAlgebra

/-- The additive function `λ = dim_k` on finitely generated `k`-vector spaces.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §6, p. 24, prose.
Catalogue: rt-def-bernstein-dimension-multiplicity. -/
def Module.AdditiveFunction.finrank (k : Type u) [Field k] : Module.AdditiveFunction.{u, w} k where
  toFun N _ _ := Module.finrank k N
  map_exact f g hf hg hfg := by
    rw [← LinearMap.finrank_range_add_finrank_ker g, LinearMap.range_eq_top.2 hg, finrank_top,
      LinearMap.exact_iff.1 hfg, LinearMap.finrank_range_of_inj hf, add_comm]

namespace WeylAlgebra

variable (k : Type u) [Field k] (ι : Type v) {M : Type w} [AddCommGroup M] [Module k M]
  [Module (WeylAlgebra k ι) M]

/-- The good filtration `F_p M = D_p(n) · S` (`k`-span) of a `D(n)`-module generated by `S`, with
`F_p M = 0` for `p < 0`; the `k`-structure of `M` is the one it inherits from `D(n)` (the
`IsScalarTower k D(n) M` argument).
See more: Miličić, *Lectures on algebraic theory of D-modules*, §6, p. 24, prose.
Catalogue: rt-def-bernstein-dimension-multiplicity. -/
def goodFiltration [IsScalarTower k (WeylAlgebra k ι) M] (S : Set M) (p : ℤ) : Submodule k M :=
  if p < 0 then ⊥ else Submodule.span k
    (Set.image2 (· • ·) (bernsteinFiltration k ι p.toNat : Set (WeylAlgebra k ι)) S)

variable (M) [Module.Finite (WeylAlgebra k ι) M]

/-- The Bernstein dimension `d(M)` of a finitely generated `D(n)`-module: the degree of the
Hilbert polynomial of `p ↦ dim_k (D_p(n) · S)` for a (chosen) finite generating set `S`, the
`k`-structure of `M` being the one it inherits from `D(n)`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §6, p. 24, prose.
Catalogue: rt-def-bernstein-dimension-multiplicity. -/
def bernsteinDimension [IsScalarTower k (WeylAlgebra k ι) M] : WithBot ℕ :=
  FilteredModule.dimension (Module.AdditiveFunction.finrank k) (goodFiltration k ι
    ((Module.Finite.fg_top (R := WeylAlgebra k ι) (M := M)).choose : Set M))

/-- The Bernstein multiplicity `e(M) = d! · (leading coefficient)` of the Hilbert polynomial of
`p ↦ dim_k (D_p(n) · S)` for a (chosen) finite generating set `S`, the `k`-structure of `M`
being the one it inherits from `D(n)`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §6, p. 24, prose.
Catalogue: rt-def-bernstein-dimension-multiplicity. -/
def bernsteinMultiplicity [IsScalarTower k (WeylAlgebra k ι) M] : ℚ :=
  FilteredModule.multiplicity (Module.AdditiveFunction.finrank k) (goodFiltration k ι
    ((Module.Finite.fg_top (R := WeylAlgebra k ι) (M := M)).choose : Set M))

end WeylAlgebra
