import Canon.Other.Proofs.Lemmas.Skein.FlatLift
import Canon.Other.Proofs.Lemmas.Skein.StackComm
import Canon.Other.Proofs.Skein.ThreadedDiagram
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# The skein of a threaded diagram depends only on its isotopy class

Disjoint simple closed curves commute in the skein algebra, so the order of the factors in the
skein of a threaded diagram is immaterial, and isotopic threaded diagrams have the same skein.
-/

noncomputable section

open scoped Manifold ContDiff IsMulCommutative
open Set

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F]

omit [FiniteDimensional ℝ E] in
/-- The flat lift of a curve projects onto the curve. -/
theorem SimpleClosedCurve.fst_image_flatLift (γ : SimpleClosedCurve I F) :
    Prod.fst '' γ.flatLift.image = γ.range := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hp
    exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨(γ t, middleHeight), FramedLink.mem_image.2 ⟨(⟨0, Nat.zero_lt_one⟩ : Fin 1), t, rfl⟩,
      rfl⟩

variable (o : ManifoldOrientation I F) (R : Type*) [CommRing R] (A : Rˣ)

/-- Disjoint simple closed curves commute in the skein algebra. -/
theorem commute_mk_flatLift {γ δ : SimpleClosedCurve I F} (h : Disjoint γ.range δ.range) :
    Commute (SkeinAlgebra.mk o R A γ.flatLift) (SkeinAlgebra.mk o R A δ.flatLift) := by
  show _ * _ = _ * _
  rw [SkeinAlgebra.mk_mul_mk, SkeinAlgebra.mk_mul_mk]
  exact SkeinAlgebra.mk_eq_of_isIsotopic o R A (FramedLink.stack_comm_of_disjoint _ _ (by
    rwa [SimpleClosedCurve.fst_image_flatLift, SimpleClosedCurve.fst_image_flatLift]))

/-- The classes of the components of a diagram are the values of the variables under a
homomorphism from the polynomials in as many variables, as they commute. -/
theorem SimpleDiagram.exists_componentHom (D : SimpleDiagram I F) :
    ∃ φ : MvPolynomial (Fin D.numComponents) R →ₐ[R] SkeinAlgebra o R A,
      ∀ i, φ (MvPolynomial.X i) = SkeinAlgebra.mk o R A (D.component i).flatLift := by
  set x := fun i => SkeinAlgebra.mk o R A (D.component i).flatLift
  have hc : ∀ a ∈ Set.range x, ∀ b ∈ Set.range x, a * b = b * a := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rcases eq_or_ne i j with rfl | hij
    exacts [rfl, commute_mk_flatLift o R A (D.disjoint hij)]
  have := Algebra.isMulCommutative_adjoin R hc
  let y : Fin D.numComponents → Algebra.adjoin R (Set.range x) :=
    fun i => ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  exact ⟨(Algebra.adjoin R (Set.range x)).val.comp (MvPolynomial.aeval y), fun i => by simp [y, x]⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- An algebra homomorphism from a commutative algebra carries products to ordered products. -/
theorem list_prod_ofFn_apply {S B : Type*} [CommSemiring S] [Semiring B] [Algebra R S]
    [Algebra R B] (φ : S →ₐ[R] B) {n : ℕ} (f : Fin n → S) :
    (List.ofFn fun i => φ (f i)).prod = φ (∏ i, f i) := by
  rw [← List.prod_ofFn, map_list_prod, List.map_ofFn]
  rfl

namespace ThreadedDiagram

/-- The product over the components of the polynomials of their integers at their classes. -/
def polynomialProduct (p : ℕ → Polynomial R) (D : ThreadedDiagram I F) : SkeinAlgebra o R A :=
  (List.ofFn fun i =>
    Polynomial.aeval (SkeinAlgebra.mk o R A (D.diagram.component i).flatLift) (p (D.degree i))).prod

/-- The skein of a threaded diagram is its product of Chebyshev polynomials. -/
theorem skein_eq_polynomialProduct (D : ThreadedDiagram I F) :
    D.skein o R A = D.polynomialProduct o R A fun k => Polynomial.Chebyshev.C R k := rfl

/-- A polynomial product is the value of a product of polynomials in the components. -/
theorem polynomialProduct_eq_apply (p : ℕ → Polynomial R) (D : ThreadedDiagram I F)
    {φ : MvPolynomial (Fin D.diagram.numComponents) R →ₐ[R] SkeinAlgebra o R A}
    (hφ : ∀ i, φ (MvPolynomial.X i) = SkeinAlgebra.mk o R A (D.diagram.component i).flatLift) :
    D.polynomialProduct o R A p =
      φ (∏ i, Polynomial.aeval (MvPolynomial.X i) (p (D.degree i))) := by
  rw [← list_prod_ofFn_apply R φ]
  simp only [← Polynomial.aeval_algHom_apply, hφ]
  rfl

variable [T2Space F]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] in
/-- An isotopy of threaded diagrams matches the components with their integers. -/
theorem exists_equiv_of_isIsotopic {D D' : ThreadedDiagram I F} (h : D.IsIsotopic D') :
    ∃ σ : Fin D.diagram.numComponents ≃ Fin D'.diagram.numComponents, ∀ i,
      (D.diagram.component i).IsIsotopic (D'.diagram.component (σ i)) ∧
        D.degree i = D'.degree (σ i) := by
  obtain ⟨Φ, hΦ, hd, h0, h1, hdeg⟩ := h
  choose σ hσ using hdeg
  have hinj : Function.Injective σ := fun i j e => by
    by_contra hij
    have hmem : (Φ i 1).toFun 0 ∈ (Φ j 1).range := by
      rw [(hσ j).1, ← e, ← (hσ i).1]
      exact ⟨0, rfl⟩
    exact Set.disjoint_left.1 (hd 1 hij) ⟨0, rfl⟩ hmem
  have hsurj : Function.Surjective σ := fun j => by
    have hx : (D'.diagram.component j).toFun 0 ∈ D'.diagram.support := mem_iUnion.2 ⟨j, 0, rfl⟩
    rw [← h1] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rw [(hσ i).1] at hi
    by_contra hne
    exact Set.disjoint_left.1 (D'.diagram.disjoint fun e => hne ⟨i, e⟩) hi ⟨0, rfl⟩
  exact ⟨.ofBijective σ ⟨hinj, hsurj⟩, fun i => ⟨⟨Φ i, hΦ i, h0 i, (hσ i).1⟩, (hσ i).2⟩⟩

/-- Isotopic threaded diagrams have the same polynomial products. -/
theorem polynomialProduct_eq_of_isIsotopic (p : ℕ → Polynomial R) {D D' : ThreadedDiagram I F}
    (h : D.IsIsotopic D') : D.polynomialProduct o R A p = D'.polynomialProduct o R A p := by
  obtain ⟨σ, hσ⟩ := exists_equiv_of_isIsotopic h
  obtain ⟨φ, hφ⟩ := D'.diagram.exists_componentHom o R A
  rw [polynomialProduct_eq_apply o R A p D' hφ, ← σ.prod_comp, ← list_prod_ofFn_apply R φ,
    polynomialProduct]
  refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
  rw [← Polynomial.aeval_algHom_apply, hφ, (hσ i).2,
    SkeinAlgebra.mk_eq_of_isIsotopic o R A (hσ i).1.flatLift]

/-- Isotopic threaded diagrams have the same skein. -/
theorem skein_eq_of_isIsotopic {D D' : ThreadedDiagram I F} (h : D.IsIsotopic D') :
    D.skein o R A = D'.skein o R A :=
  polynomialProduct_eq_of_isIsotopic o R A (fun k => Polynomial.Chebyshev.C R k) h

end ThreadedDiagram

end Canon
