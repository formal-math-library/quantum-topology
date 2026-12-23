import Mathlib.Algebra.Polynomial.Laurent
import Canon.Other.Proofs.Lemmas.Skein.Coefficients.Change
import Canon.Other.Proofs.Lemmas.Skein.Torus.Independence
import Canon.Other.Proofs.Lemmas.Skein.SymmetricQuantumTorus.Basis

/-!
# The threaded basis and the symmetric quantum torus

If the threaded curves span the skein algebra of the torus at every parameter and a space form
exists over the Laurent polynomials, they form a basis at every parameter, and sending each
threaded curve to its symmetric monomial is an isomorphism with the symmetric quantum torus.
-/

noncomputable section

open LaurentPolynomial
open scoped Manifold ContDiff

namespace Canon.Skein.Torus

open Vacuum (Half)

variable {R S : Type*} [CommRing R] [CommRing S] {A : Rˣ} {B : Sˣ}

/-- The change of coefficients keeps the threaded curves. -/
lemma coeffMap_threaded (f : R →+* S) (h : Units.map (f : R →* S) A = B) (p q : ℤ) :
    SkeinAlgebra.coeffMap f h (threaded A p q) = threaded B p q := by
  rw [threaded, threaded]
  split_ifs with h0
  · exact map_ofNat (SkeinAlgebra.coeffRingHom f h) 2
  · rw [SkeinAlgebra.coeffMap_aeval, SkeinAlgebra.coeffMap_mk, Polynomial.Chebyshev.map_C]

/-- The change of coefficients keeps the threaded family. -/
lemma coeffMap_threadedFamily (f : R →+* S) (h : Units.map (f : R →* S) A = B)
    (o : Option Half) :
    SkeinAlgebra.coeffMap f h (threadedFamily A o) = threadedFamily B o := by
  rcases o with _ | v
  · exact SkeinAlgebra.coeffMap_one f h
  · exact coeffMap_threaded f h _ _

/-- Independence descends along a homomorphism of coefficient rings when the threaded curves span
over the first ring. -/
theorem linearIndependent_threadedFamily_map (f : R →+* S) (h : Units.map (f : R →* S) A = B)
    (hli : LinearIndependent R (threadedFamily A))
    (hsp : ⊤ ≤ Submodule.span R (Set.range (threadedFamily A))) :
    LinearIndependent S (threadedFamily B) := by
  classical
  let b := Module.Basis.mk hli hsp
  let coord : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (Torus × openUnitInterval) →
      Option Half →₀ S := fun L =>
    (b.repr (SkeinAlgebra.mk orientation R A L)).mapRange f (map_zero f)
  have hlin : ∀ (r : R) (l : Option Half →₀ R),
      (r • l).mapRange f (map_zero f) = f r • l.mapRange f (map_zero f) := fun r l =>
    Finsupp.ext fun o => by simp
  have hA : f (A : R) = B := congrArg Units.val h
  have hAi : f (↑A⁻¹ : R) = (↑B⁻¹ : S) := by rw [← h, ← map_inv]; rfl
  let g : SkeinAlgebra orientation S B →ₗ[S] Option Half →₀ S :=
    SkeinModule.lift coord
      (fun L L' hL => by
        simp only [coord]
        rw [SkeinAlgebra.mk_eq_of_isIsotopic _ R A (.rel _ _ hL)])
      (fun L LA LB hL => by
        have e : SkeinAlgebra.mk orientation R A L =
            (A : R) • SkeinAlgebra.mk orientation R A LA +
              (↑A⁻¹ : R) • SkeinAlgebra.mk orientation R A LB :=
          SkeinModule.mk_kauffmanTriple hL
        simp only [coord]
        rw [e, map_add, map_smul, map_smul, Finsupp.mapRange_add (map_add f), hlin, hlin, hA, hAi])
      (fun L L' hL => by
        have e : SkeinAlgebra.mk orientation R A L' =
            -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • SkeinAlgebra.mk orientation R A L :=
          SkeinModule.mk_trivialCircleExtension hL
        simp only [coord]
        rw [e, map_smul, hlin, map_neg, map_add, map_pow, map_pow, hA, hAi])
  have hg : ∀ x, g (SkeinAlgebra.coeffMap f h x) = (b.repr x).mapRange f (map_zero f) := by
    intro x
    induction x using SkeinAlgebra.induction_on with
    | h0 => simp
    | hadd a c ha hc => rw [map_add, map_add, map_add, Finsupp.mapRange_add (map_add f), ha, hc]
    | hmk r L =>
      rw [map_smulₛₗ, SkeinAlgebra.coeffMap_mk, map_smul, map_smul, hlin]
      exact congrArg (f r • ·) (SkeinModule.lift_mk _ _ _ _ L)
  refine LinearIndependent.of_comp g ?_
  have hgb : g ∘ threadedFamily B = fun o => Finsupp.single o (1 : S) := funext fun o => by
    rw [Function.comp_apply, ← coeffMap_threadedFamily f h o, hg, ← Module.Basis.mk_apply hli hsp,
      Module.Basis.repr_self, Finsupp.mapRange_single, map_one]
  rw [hgb]
  exact Finsupp.linearIndependent_single_one S _

/-- The variable of the Laurent polynomials as a unit. -/
def laurentVariable : ℤ[T;T⁻¹]ˣ := (isUnit_T 1).unit

/-- The variable is the monomial of degree one. -/
@[simp] lemma coe_laurentVariable : (laurentVariable : ℤ[T;T⁻¹]) = T 1 := rfl

/-- The variable has infinite order. -/
lemma laurentVariable_pow_ne_one (n : ℕ) (hn : 0 < n) : laurentVariable ^ n ≠ 1 := fun h => by
  have h' : (T (n : ℤ) : ℤ[T;T⁻¹]) = T 0 := by
    simpa [Units.ext_iff, T_pow] using h
  have e := congrArg LaurentPolynomial.degree h'
  rw [degree_T, degree_T, WithBot.coe_inj] at e
  omega

/-- Spanning over the Laurent polynomials and a space form there give independence of the
threaded curves over every ring at every parameter. -/
theorem linearIndependent_threadedFamily
    (hsp : ⊤ ≤ Submodule.span ℤ[T;T⁻¹] (Set.range (threadedFamily laurentVariable)))
    {φ : SkeinAlgebra orientation ℤ[T;T⁻¹] laurentVariable →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹]}
    (hφ : IsSpaceForm φ) (B : Sˣ) : LinearIndependent S (threadedFamily B) :=
  linearIndependent_threadedFamily_map (LaurentPolynomial.eval₂ (Int.castRingHom S) B)
    (Units.ext (by simp)) (hφ.linearIndependent laurentVariable_pow_ne_one) hsp

/-- The index of a threaded curve as an exponent of the closed upper half plane. -/
def halfIndex : Option Half ≃ QuantumTorus.UpperExponent where
  toFun o := o.elim .zero fun v => ⟨v.1, v.2.imp_right fun h => ⟨h.1, h.2.le⟩⟩
  invFun x := if h : 0 < x.1.1 ∨ x.1.1 = 0 ∧ 0 < x.1.2 then some ⟨x.1, h⟩ else none
  left_inv o := by
    rcases o with _ | v
    · exact dif_neg (by simp [QuantumTorus.UpperExponent.zero])
    · exact dif_pos v.2
  right_inv x := by
    simp only
    split_ifs with h
    · rfl
    · refine Subtype.ext (Prod.ext ?_ ?_) <;>
        (simp only [Option.elim_none, QuantumTorus.UpperExponent.zero, Prod.fst_zero,
          Prod.snd_zero]; have := x.2; omega)

/-- The basis vector at the index of a threaded curve. -/
lemma symmetricBasis_halfIndex (v : Half) :
    QuantumTorus.symmetricBasis A (halfIndex (some v)) =
      QuantumTorus.symmetricElement A v.1 := by
  refine (QuantumTorus.symmetricElement_upper A (x := halfIndex (some v)) fun e => ?_).symm
  simpa using halfIndex.injective (e.trans (show QuantumTorus.UpperExponent.zero = halfIndex none
    from rfl))

/-- A spanning, independent threaded family gives the isomorphism with the symmetric quantum
torus that sends every threaded curve to its symmetric monomial. -/
theorem exists_algEquiv_symmetricSubalgebra (hli : LinearIndependent R (threadedFamily A))
    (hsp : ⊤ ≤ Submodule.span R (Set.range (threadedFamily A))) :
    ∃ Υ : SkeinAlgebra orientation R A ≃ₐ[R] QuantumTorus.symmetricSubalgebra (A ^ 2),
      ∀ p q : ℤ, (Υ (threaded A p q) : QuantumTorus R (A ^ 2)) =
        QuantumTorus.symmetricMonomial A p q := by
  classical
  let b := Module.Basis.mk hli hsp
  let e : SkeinAlgebra orientation R A ≃ₗ[R] QuantumTorus.symmetricSubalgebra (A ^ 2) :=
    b.equiv (QuantumTorus.symmetricBasis A) halfIndex
  let U : SkeinAlgebra orientation R A →ₗ[R] QuantumTorus R (A ^ 2) :=
    (QuantumTorus.symmetricSubalgebra (A ^ 2)).val.toLinearMap ∘ₗ e.toLinearMap
  have hfam : ∀ o, U (threadedFamily A o) =
      (QuantumTorus.symmetricBasis A (halfIndex o) : QuantumTorus R (A ^ 2)) := fun o => by
    have h1 : e (b o) = QuantumTorus.symmetricBasis A (halfIndex o) := Module.Basis.equiv_apply ..
    rw [Module.Basis.mk_apply] at h1
    exact congrArg Subtype.val h1
  have hsome : ∀ v : Half, U (threaded A v.1.1 v.1.2) =
      QuantumTorus.symmetricMonomial A v.1.1 v.1.2 := fun v =>
    (hfam (some v)).trans (congrArg Subtype.val (symmetricBasis_halfIndex v))
  have hU : ∀ v : ℤ × ℤ, U (threaded A v.1 v.2) =
      QuantumTorus.symmetricMonomial A v.1 v.2 := by
    intro v
    by_cases h0 : v = 0
    · subst h0
      rw [Prod.fst_zero, Prod.snd_zero, threaded_zero_zero,
        show (2 : SkeinAlgebra orientation R A) = 1 + 1 from one_add_one_eq_two.symm, map_add,
        show (1 : SkeinAlgebra orientation R A) = threadedFamily A none from rfl, hfam,
        show halfIndex none = QuantumTorus.UpperExponent.zero from rfl,
        QuantumTorus.symmetricBasis_zero, QuantumTorus.symmetricMonomial, neg_zero,
        QuantumTorus.weylMonomial_zero]
      rfl
    · by_cases h : 0 < v.1 ∨ v.1 = 0 ∧ 0 < v.2
      · exact hsome ⟨v, h⟩
      · have hv : 0 < (-v).1 ∨ (-v).1 = 0 ∧ 0 < (-v).2 := by
          have : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
            by_contra e
            simp only [not_or, not_not] at e
            exact h0 (Prod.ext e.1 e.2)
          simp only [Prod.fst_neg, Prod.snd_neg]
          omega
        have e := hsome ⟨-v, hv⟩
        simp only [Prod.fst_neg, Prod.snd_neg, threaded_neg] at e
        rw [e, QuantumTorus.symmetricMonomial, QuantumTorus.symmetricMonomial, neg_neg, neg_neg,
          add_comm]
  have hone : U 1 = 1 :=
    (hfam none).trans (congrArg Subtype.val (QuantumTorus.symmetricBasis_zero A))
  have hmul : ∀ x y, U (x * y) = U x * U y := by
    have key : ∀ i j, U (b i * b j) = U (b i) * U (b j) := by
      intro i j
      rw [Module.Basis.mk_apply, Module.Basis.mk_apply]
      rcases i with _ | v
      · rw [show threadedFamily A none = 1 from rfl, one_mul, hone, one_mul]
      rcases j with _ | w
      · rw [show threadedFamily A none = 1 from rfl, mul_one, hone, mul_one]
      show U (threaded A v.1.1 v.1.2 * threaded A w.1.1 w.1.2) =
        U (threaded A v.1.1 v.1.2) * U (threaded A w.1.1 w.1.2)
      rw [threaded_mul_threaded_pair, map_add, map_smul, map_smul, hU, hU, hU, hU,
        QuantumTorus.symmetricMonomial_mul]
      rfl
    have h : (LinearMap.mul R _).compr₂ U = (LinearMap.mul R _).compl₁₂ U U :=
      b.ext fun i => b.ext fun j => key i j
    exact fun x y => LinearMap.congr_fun (LinearMap.congr_fun h x) y
  refine ⟨AlgEquiv.ofLinearEquiv e (Subtype.ext hone) fun x y => Subtype.ext (hmul x y),
    fun p q => hU (p, q)⟩

end Canon.Skein.Torus

end
