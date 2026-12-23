import Canon.Lemmas.ComplementaryLemmas.HeisenbergDouble.Jacobi
import Canon.Skein.Stated.RepresentationVariety
import Canon.Skein.Stated.Bigon
import Canon.NumberTheory.ModularForms.RankinCohen
import Canon.RingTheory.Poisson.DeformationQuantization
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Quotient.Bilinear

noncomputable section

open MvPolynomial Finset
open scoped Kronecker TensorProduct MatrixGroups

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.SpecialLinear

variable (R : Type*) [CommRing R]

/-- The Chevalley generator `E = [[0, 0], [1, 0]] ∈ sl₂` (`E v₊ = v₋` on `V = R²`).
See more: korinman-stated-skein-survey, §4.2, unnumbered.
Catalogue: qt-not-standard-representation-of-sl2-and-its-chevalley-generators. -/
def slTwoE : sl (Fin 2) R :=
  ⟨!![0, 0; 1, 0], (by simp only [Matrix.trace_fin_two_of, add_zero] :
    Matrix.trace !![(0 : R), 0; 1, 0] = 0)⟩

/-- The Chevalley generator `F = [[0, 1], [0, 0]] ∈ sl₂` (`F v₋ = v₊` on `V = R²`).
See more: korinman-stated-skein-survey, §4.2, unnumbered.
Catalogue: qt-not-standard-representation-of-sl2-and-its-chevalley-generators. -/
def slTwoF : sl (Fin 2) R :=
  ⟨!![0, 1; 0, 0], (by simp only [Matrix.trace_fin_two_of, add_zero] :
    Matrix.trace !![(0 : R), 1; 0, 0] = 0)⟩

/-- The Cartan generator `H = [[1, 0], [0, -1]] ∈ sl₂`.
See more: korinman-stated-skein-survey, §4.2, unnumbered.
Catalogue: qt-not-standard-representation-of-sl2-and-its-chevalley-generators. -/
def slTwoH : sl (Fin 2) R :=
  ⟨!![1, 0; 0, -1], (by simp only [Matrix.trace_fin_two_of, add_neg_cancel] :
    Matrix.trace !![(1 : R), 0; 0, -1] = 0)⟩

/-- The action of `sl₂ ⊗ sl₂` on `V ⊗ V`: `x ⊗ y ↦ x ⊗ₖ y` (basis `v_i ⊗ v_k`, index `(i, k)`).
See more: korinman-stated-skein-survey, §4.2, unnumbered.
Catalogue: qt-def-classical-r-matrix. -/
def tensorToMatrix :
    sl (Fin 2) R ⊗[R] sl (Fin 2) R →ₗ[R] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R :=
  TensorProduct.lift <| LinearMap.mk₂ R (fun x y => x.1 ⊗ₖ y.1)
    (fun _ _ _ => Matrix.add_kronecker _ _ _) (fun c _ _ => Matrix.smul_kronecker c _ _)
    (fun _ _ _ => Matrix.kronecker_add _ _ _) (fun c _ _ => Matrix.kronecker_smul c _ _)

variable [Invertible (2 : R)]

/-- The classical r-matrix `r₊ = ½ H ⊗ H + 2 E ⊗ F ∈ sl₂ ⊗ sl₂`.
See more: korinman-stated-skein-survey, §4.2, unnumbered.
Catalogue: qt-def-classical-r-matrix. -/
def classicalRPlus : sl (Fin 2) R ⊗[R] sl (Fin 2) R :=
  (⅟2 : R) • (slTwoH R ⊗ₜ slTwoH R) + (2 : R) • (slTwoE R ⊗ₜ slTwoF R)

/-- The classical r-matrix `r₋ = ½ H ⊗ H + 2 F ⊗ E ∈ sl₂ ⊗ sl₂`.
See more: korinman-stated-skein-survey, §4.2, unnumbered.
Catalogue: qt-def-classical-r-matrix. -/
def classicalRMinus : sl (Fin 2) R ⊗[R] sl (Fin 2) R :=
  (⅟2 : R) • (slTwoH R ⊗ₜ slTwoH R) + (2 : R) • (slTwoF R ⊗ₜ slTwoE R)

end LieAlgebra.SpecialLinear

namespace Ideal.Quotient

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- A biderivation `B` of `A` of which every element of `s` is a Casimir induces a bracket on
`A ⧸ (s)`, `{f̄, ḡ} = \overline{B(f, g)}` (every `B(f, ·)`, `B(·, g)` then maps `(s)` into `(s)`).
See more: korinman-stated-skein-survey, §4.2, unnumbered (bigon).
Catalogue: qt-def-drinfel-d-poisson-lie-group-structure-on-sl2. -/
def liftBiderivation (B : A →ₗ[R] A →ₗ[R] A) (s : Set A)
    (mul_left : ∀ a b c, B (a * b) c = a * B b c + b * B a c)
    (mul_right : ∀ a b c, B a (b * c) = b * B a c + c * B a b)
    (casimir_left : ∀ p ∈ s, ∀ g, B p g = 0) (casimir_right : ∀ p ∈ s, ∀ f, B f p = 0) :
    A ⧸ Ideal.span s →ₗ[R] A ⧸ Ideal.span s →ₗ[R] A ⧸ Ideal.span s :=
  let e := Submodule.Quotient.restrictScalarsEquiv R (Ideal.span s)
  (LinearMap.liftQ₂ ((Ideal.span s).restrictScalars R) ((Ideal.span s).restrictScalars R)
    (B.compr₂ (Ideal.Quotient.mkₐ R (Ideal.span s)).toLinearMap)
    (fun f hf => LinearMap.ext fun g => by
      simp only [LinearMap.compr₂_apply, LinearMap.zero_apply, AlgHom.toLinearMap_apply,
        Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      induction hf using Submodule.span_induction with
      | mem p hp => rw [casimir_left p hp g]; exact zero_mem _
      | zero => rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
      | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply]; exact add_mem hx hy
      | smul a x hx' hx =>
        rw [smul_eq_mul, mul_left]
        exact add_mem (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_right _ _ hx'))
    (fun g hg => LinearMap.ext fun f => by
      simp only [LinearMap.flip_apply, LinearMap.compr₂_apply, LinearMap.zero_apply,
        AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      induction hg using Submodule.span_induction with
      | mem p hp => rw [casimir_right p hp f]; exact zero_mem _
      | zero => rw [map_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul a x hx' hx =>
        rw [smul_eq_mul, mul_right]
        exact add_mem (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_right _ _ hx'))).compl₁₂
    e.symm.toLinearMap e.symm.toLinearMap

/-- `{f̄, ḡ} = \overline{B(f, g)}`.
See more: korinman-stated-skein-survey, §4.2, unnumbered (bigon).
Catalogue: qt-def-drinfel-d-poisson-lie-group-structure-on-sl2. -/
theorem liftBiderivation_mk (B : A →ₗ[R] A →ₗ[R] A) (s : Set A) (h₁ h₂ h₃ h₄) (f g : A) :
    liftBiderivation B s h₁ h₂ h₃ h₄ (Ideal.Quotient.mk _ f) (Ideal.Quotient.mk _ g) =
      Ideal.Quotient.mk _ (B f g) :=
  rfl

/-- The descended bracket is alternating if `B` is.
See more: korinman-stated-skein-survey, §4.2, unnumbered (bigon).
Catalogue: qt-def-drinfel-d-poisson-lie-group-structure-on-sl2. -/
theorem liftBiderivation_self (B : A →ₗ[R] A →ₗ[R] A) (s : Set A) (h₁ h₂ h₃ h₄)
    (hB : ∀ f, B f f = 0) (x : A ⧸ Ideal.span s) : liftBiderivation B s h₁ h₂ h₃ h₄ x x = 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [liftBiderivation_mk, hB, map_zero]

/-- The descended bracket satisfies the Jacobi identity if `B` does.
See more: korinman-stated-skein-survey, §4.2, unnumbered (bigon).
Catalogue: qt-def-drinfel-d-poisson-lie-group-structure-on-sl2. -/
theorem liftBiderivation_jacobi (B : A →ₗ[R] A →ₗ[R] A) (s : Set A) (h₁ h₂ h₃ h₄)
    (hB : ∀ f g k, B f (B g k) = B (B f g) k + B g (B f k)) (x y z : A ⧸ Ideal.span s) :
    liftBiderivation B s h₁ h₂ h₃ h₄ x (liftBiderivation B s h₁ h₂ h₃ h₄ y z) =
      liftBiderivation B s h₁ h₂ h₃ h₄ (liftBiderivation B s h₁ h₂ h₃ h₄ x y) z +
        liftBiderivation B s h₁ h₂ h₃ h₄ y (liftBiderivation B s h₁ h₂ h₃ h₄ x z) := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨k, rfl⟩ := Ideal.Quotient.mk_surjective z
  simp only [liftBiderivation_mk]
  rw [hB, map_add]

/-- The descended bracket is a derivation in its second argument.
See more: korinman-stated-skein-survey, §4.2, unnumbered (bigon).
Catalogue: qt-def-drinfel-d-poisson-lie-group-structure-on-sl2. -/
theorem liftBiderivation_leibniz (B : A →ₗ[R] A →ₗ[R] A) (s : Set A) (h₁ h₂ h₃ h₄)
    (x y z : A ⧸ Ideal.span s) :
    liftBiderivation B s h₁ h₂ h₃ h₄ x (y * z) =
      liftBiderivation B s h₁ h₂ h₃ h₄ x y * z + y * liftBiderivation B s h₁ h₂ h₃ h₄ x z := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨k, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← map_mul, liftBiderivation_mk, liftBiderivation_mk, liftBiderivation_mk, h₂, map_add,
    map_mul, map_mul, add_comm, mul_comm (Ideal.Quotient.mk _ k)]

end Ideal.Quotient

namespace MvPolynomial

variable {σ R : Type*} [CommRing R] [Fintype σ]

/-- The biderivation of a bivector `π`: `{f, g} = Σ_{x, y} π(x, y) ∂ₓf ∂ᵧg`, so
`{X x, X y} = π(x, y)`.
See more: korinman-stated-skein-survey, §4.2, unnumbered (bigon).
Catalogue: qt-def-drinfel-d-poisson-lie-group-structure-on-sl2. -/
def bivectorBracket (π : σ → σ → MvPolynomial σ R) :
    MvPolynomial σ R →ₗ[R] MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  LinearMap.mk₂ R (fun f g => ∑ x, ∑ y, π x y * pderiv x f * pderiv y g)
    (fun f f' g => by simp only [map_add, mul_add, add_mul, sum_add_distrib])
    (fun c f g => by simp only [Derivation.map_smul, mul_smul_comm, smul_mul_assoc, smul_sum])
    (fun f g g' => by simp only [map_add, mul_add, sum_add_distrib])
    (fun c f g => by simp only [Derivation.map_smul, mul_smul_comm, smul_sum])

/-- Leibniz rule in the first argument.
See more: korinman-stated-skein-survey, §4.2, unnumbered (bigon).
Catalogue: qt-def-drinfel-d-poisson-lie-group-structure-on-sl2. -/
theorem bivectorBracket_mul_left (π : σ → σ → MvPolynomial σ R) (f f' g : MvPolynomial σ R) :
    bivectorBracket π (f * f') g = f * bivectorBracket π f' g + f' * bivectorBracket π f g := by
  simp only [bivectorBracket, LinearMap.mk₂_apply, Derivation.leibniz, smul_eq_mul, mul_sum,
    ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Leibniz rule in the second argument.
See more: korinman-stated-skein-survey, §4.2, unnumbered (bigon).
Catalogue: qt-def-drinfel-d-poisson-lie-group-structure-on-sl2. -/
theorem bivectorBracket_mul_right (π : σ → σ → MvPolynomial σ R) (f g g' : MvPolynomial σ R) :
    bivectorBracket π f (g * g') = g * bivectorBracket π f g' + g' * bivectorBracket π f g := by
  simp only [bivectorBracket, LinearMap.mk₂_apply, Derivation.leibniz, smul_eq_mul, mul_sum,
    ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- `{c, g} = 0` for a constant `c`.
See more: korinman-stated-skein-survey, §4.2, unnumbered (bigon).
Catalogue: qt-def-drinfel-d-poisson-lie-group-structure-on-sl2. -/
theorem bivectorBracket_C_left (π : σ → σ → MvPolynomial σ R) (a : R) (g : MvPolynomial σ R) :
    bivectorBracket π (C a) g = 0 := by
  simp only [bivectorBracket, LinearMap.mk₂_apply, pderiv_C, mul_zero, zero_mul, sum_const_zero]

/-- `{f, c} = 0` for a constant `c`.
See more: korinman-stated-skein-survey, §4.2, unnumbered (bigon).
Catalogue: qt-def-drinfel-d-poisson-lie-group-structure-on-sl2. -/
theorem bivectorBracket_C_right (π : σ → σ → MvPolynomial σ R) (f : MvPolynomial σ R) (a : R) :
    bivectorBracket π f (C a) = 0 := by
  simp only [bivectorBracket, LinearMap.mk₂_apply, pderiv_C, mul_zero, sum_const_zero]

/-- The bracket of an antisymmetric bivector is antisymmetric.
See more: korinman-stated-skein-survey, §4.2, unnumbered (bigon).
Catalogue: qt-def-drinfel-d-poisson-lie-group-structure-on-sl2. -/
theorem bivectorBracket_swap {π : σ → σ → MvPolynomial σ R} (h : ∀ x y, π y x = -π x y)
    (f g : MvPolynomial σ R) : bivectorBracket π g f = -bivectorBracket π f g := by
  simp only [bivectorBracket, LinearMap.mk₂_apply]
  rw [sum_comm, ← sum_neg_distrib]
  exact sum_congr rfl fun y _ => by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun x _ => by rw [h y x]; ring

/-- The bracket of an antisymmetric bivector is alternating (`⅟2` makes antisymmetric
alternating).
See more: korinman-stated-skein-survey, §4.2, unnumbered (bigon).
Catalogue: qt-def-drinfel-d-poisson-lie-group-structure-on-sl2. -/
theorem bivectorBracket_self [Invertible (2 : R)] {π : σ → σ → MvPolynomial σ R}
    (h : ∀ x y, π y x = -π x y) (f : MvPolynomial σ R) : bivectorBracket π f f = 0 := by
  have h₁ := bivectorBracket_swap h f f
  have h₂ : (C ⅟2 : MvPolynomial σ R) * 2 = 1 := by
    rw [← map_ofNat C 2, ← map_mul, invOf_mul_self, map_one]
  calc bivectorBracket π f f = C ⅟2 * 2 * bivectorBracket π f f := by rw [h₂, one_mul]
    _ = 0 := by linear_combination (C ⅟2 : MvPolynomial σ R) * h₁

omit [Fintype σ] in
/-- A bilinear map on `MvPolynomial σ R` that is a derivation in each argument, kills constants
and is antisymmetric satisfies the Jacobi identity once its cyclic sum vanishes on increasing
triples of generators.
See more: korinman-stated-skein-survey, §4.2, unnumbered (bigon).
Catalogue: qt-def-drinfel-d-poisson-lie-group-structure-on-sl2. -/
theorem jacobi_of_generators (B : MvPolynomial σ R →ₗ[R] MvPolynomial σ R →ₗ[R] MvPolynomial σ R)
    (mulL : ∀ f f' g, B (f * f') g = f * B f' g + f' * B f g)
    (mulR : ∀ f g g', B f (g * g') = g * B f g' + g' * B f g)
    (CL : ∀ a g, B (C a) g = 0) (CR : ∀ f a, B f (C a) = 0)
    (swap : ∀ f g, B g f = -B f g) (self : ∀ f, B f f = 0) (e : σ → ℕ)
    (he : Function.Injective e)
    (hgen : ∀ x y z, e x < e y → e y < e z →
      B (X x) (B (X y) (X z)) + B (X y) (B (X z) (X x)) + B (X z) (B (X x) (X y)) = 0)
    (f g k : MvPolynomial σ R) : B f (B g k) = B (B f g) k + B g (B f k) := by
  have sorted : ∀ c : σ → σ → σ → MvPolynomial σ R, (∀ x y z, c x y z = c y z x) →
      (∀ x y z, c y x z = -c x y z) → (∀ x z, c x x z = 0) →
      (∀ x y z, e x < e y → e y < e z → c x y z = 0) → ∀ x y z, c x y z = 0 := by
    intro c rot anti diag h x y z
    have r₁ : ∀ x y z, c y z x = 0 → c x y z = 0 := fun x y z h => by rw [rot]; exact h
    have r₂ : ∀ x y z, c z x y = 0 → c x y z = 0 := fun x y z h => by rw [rot, rot]; exact h
    have r₃ : ∀ x y z, c y x z = 0 → c x y z = 0 := fun x y z h => by
      rw [← neg_eq_zero, ← anti]; exact h
    have r₄ : ∀ x y z, c x z y = 0 → c x y z = 0 := fun x y z h => r₂ _ _ _ (r₃ _ _ _ h)
    have r₅ : ∀ x y z, c z y x = 0 → c x y z = 0 := fun x y z h => r₁ _ _ _ (r₃ _ _ _ h)
    rcases lt_trichotomy (e x) (e y) with hxy | hxy | hxy <;>
    rcases lt_trichotomy (e y) (e z) with hyz | hyz | hyz <;>
    rcases lt_trichotomy (e x) (e z) with hxz | hxz | hxz
    all_goals first
      | (exfalso; omega)
      | exact h x y z ‹_› ‹_›
      | exact r₁ x y z (h y z x ‹_› ‹_›)
      | exact r₂ x y z (h z x y ‹_› ‹_›)
      | exact r₃ x y z (h y x z ‹_› ‹_›)
      | exact r₄ x y z (h x z y ‹_› ‹_›)
      | exact r₅ x y z (h z y x ‹_› ‹_›)
      | (obtain rfl := he hxy; exact diag _ _)
      | (obtain rfl := he hyz; exact r₁ _ _ _ (diag _ _))
      | (obtain rfl := he hxz; exact r₂ _ _ _ (diag _ _))
  have cyc : ∀ x y z, B (X x) (B (X y) (X z)) + B (X y) (B (X z) (X x)) +
      B (X z) (B (X x) (X y)) = 0 := by
    refine sorted (fun x y z => B (X x) (B (X y) (X z)) + B (X y) (B (X z) (X x)) +
      B (X z) (B (X x) (X y))) (fun x y z => ?_) (fun x y z => ?_) (fun x z => ?_) hgen
    · ring
    · rw [swap (X z) (X x), swap (X y) (X z), swap (X x) (X y), map_neg, map_neg, map_neg]; ring
    · rw [self, map_zero, swap (X x) (X z), map_neg]; ring
  have gen : ∀ x y z, B (X x) (B (X y) (X z)) =
      B (B (X x) (X y)) (X z) + B (X y) (B (X x) (X z)) := fun x y z => by
    rw [swap (X z) (B (X x) (X y)), swap (X z) (X x), map_neg]
    linear_combination cyc x y z
  have key : ∀ D : MvPolynomial σ R → MvPolynomial σ R, (∀ a, D (C a) = 0) →
      (∀ p q, D (p + q) = D p + D q) → (∀ p q, D (p * q) = p * D q + q * D p) →
      (∀ i, D (X i) = 0) → ∀ p, D p = 0 := fun D hC hadd hmul hX p => by
    induction p using MvPolynomial.induction_on with
    | C a => exact hC a
    | add p q hp hq => rw [hadd, hp, hq, add_zero]
    | mul_X p i hp => rw [hmul, hp, hX, mul_zero, mul_zero, add_zero]
  have step₃ : ∀ x y k, B (X x) (B (X y) k) - B (B (X x) (X y)) k - B (X y) (B (X x) k) = 0 :=
    fun x y => key (fun k => B (X x) (B (X y) k) - B (B (X x) (X y)) k - B (X y) (B (X x) k))
      (fun a => by simp only [CR, map_zero, sub_zero])
      (fun p q => by simp only [map_add]; ring)
      (fun p q => by simp only [mulR, map_add]; ring)
      (fun z => by rw [gen]; ring)
  have step₂ : ∀ x g k, B (X x) (B g k) - B (B (X x) g) k - B g (B (X x) k) = 0 :=
    fun x g k => key (fun g => B (X x) (B g k) - B (B (X x) g) k - B g (B (X x) k))
      (fun a => by simp only [CL, CR, map_zero, LinearMap.zero_apply, sub_zero])
      (fun p q => by simp only [map_add, LinearMap.add_apply]; ring)
      (fun p q => by simp only [mulR, mulL, map_add, LinearMap.add_apply]; ring)
      (fun y => step₃ x y k) g
  have step₁ : ∀ f g k, B f (B g k) - B (B f g) k - B g (B f k) = 0 :=
    fun f g k => key (fun f => B f (B g k) - B (B f g) k - B g (B f k))
      (fun a => by simp only [CL, map_zero, LinearMap.zero_apply, sub_zero])
      (fun p q => by simp only [map_add, LinearMap.add_apply]; ring)
      (fun p q => by
        simp only [mulR, mulL, map_add, LinearMap.add_apply]
        rw [swap p g, swap q g]; ring)
      (fun x => step₂ x g k) f
  linear_combination step₁ f g k

/-- The bracket of an antisymmetric bivector satisfies the Jacobi identity once its cyclic sum
vanishes on increasing triples of generators (`e` orders the generators).
See more: korinman-stated-skein-survey, §4.2, unnumbered (bigon).
Catalogue: qt-def-drinfel-d-poisson-lie-group-structure-on-sl2. -/
theorem bivectorBracket_jacobi [Invertible (2 : R)] {π : σ → σ → MvPolynomial σ R}
    (h : ∀ x y, π y x = -π x y) (e : σ → ℕ) (he : Function.Injective e)
    (hgen : ∀ x y z, e x < e y → e y < e z →
      bivectorBracket π (X x) (bivectorBracket π (X y) (X z)) +
        bivectorBracket π (X y) (bivectorBracket π (X z) (X x)) +
          bivectorBracket π (X z) (bivectorBracket π (X x) (X y)) = 0)
    (f g k : MvPolynomial σ R) :
    bivectorBracket π f (bivectorBracket π g k) =
      bivectorBracket π (bivectorBracket π f g) k + bivectorBracket π g (bivectorBracket π f k) :=
  jacobi_of_generators _ (bivectorBracket_mul_left π) (bivectorBracket_mul_right π)
    (bivectorBracket_C_left π) (bivectorBracket_C_right π) (bivectorBracket_swap h)
    (bivectorBracket_self h) e he hgen f g k

variable [DecidableEq σ]

/-- `{f, X y} = Σₓ π(x, y) ∂ₓf`.
See more: korinman-stated-skein-survey, §4.2, unnumbered (bigon).
Catalogue: qt-def-drinfel-d-poisson-lie-group-structure-on-sl2. -/
theorem bivectorBracket_X_right (π : σ → σ → MvPolynomial σ R) (f : MvPolynomial σ R) (y : σ) :
    bivectorBracket π f (X y) = ∑ x, π x y * pderiv x f := by
  simp only [bivectorBracket, LinearMap.mk₂_apply, pderiv_X, Pi.single_apply, mul_ite, mul_one,
    mul_zero, sum_ite_eq, mem_univ, if_true]

/-- `{X x, g} = Σᵧ π(x, y) ∂ᵧg`.
See more: korinman-stated-skein-survey, §4.2, unnumbered (bigon).
Catalogue: qt-def-drinfel-d-poisson-lie-group-structure-on-sl2. -/
theorem bivectorBracket_X_left (π : σ → σ → MvPolynomial σ R) (x : σ) (g : MvPolynomial σ R) :
    bivectorBracket π (X x) g = ∑ y, π x y * pderiv y g := by
  simp only [bivectorBracket, LinearMap.mk₂_apply, pderiv_X, Pi.single_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, if_true]

/-- `{X x, X y} = π(x, y)`.
See more: korinman-stated-skein-survey, §4.2, unnumbered (bigon).
Catalogue: qt-def-drinfel-d-poisson-lie-group-structure-on-sl2. -/
theorem bivectorBracket_X_X (π : σ → σ → MvPolynomial σ R) (x y : σ) :
    bivectorBracket π (X x) (X y) = π x y := by
  simp only [bivectorBracket_X_left, pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero,
    sum_ite_eq, mem_univ, if_true]

/-- `f` Poisson-commutes with everything once it does with every generator.
See more: korinman-stated-skein-survey, §4.2, unnumbered (bigon).
Catalogue: qt-def-drinfel-d-poisson-lie-group-structure-on-sl2. -/
theorem bivectorBracket_eq_zero_of_X_right {π : σ → σ → MvPolynomial σ R} {f : MvPolynomial σ R}
    (h : ∀ y, bivectorBracket π f (X y) = 0) (g : MvPolynomial σ R) :
    bivectorBracket π f g = 0 := by
  simp only [bivectorBracket_X_right] at h
  simp only [bivectorBracket, LinearMap.mk₂_apply]
  rw [sum_comm]
  exact sum_eq_zero fun y _ => by rw [← sum_mul, h y, zero_mul]

/-- `g` Poisson-commutes with everything once every generator does with it.
See more: korinman-stated-skein-survey, §4.2, unnumbered (bigon).
Catalogue: qt-def-drinfel-d-poisson-lie-group-structure-on-sl2. -/
theorem bivectorBracket_eq_zero_of_X_left {π : σ → σ → MvPolynomial σ R} {g : MvPolynomial σ R}
    (h : ∀ x, bivectorBracket π (X x) g = 0) (f : MvPolynomial σ R) :
    bivectorBracket π f g = 0 := by
  simp only [bivectorBracket_X_left] at h
  simp only [bivectorBracket, LinearMap.mk₂_apply]
  refine sum_eq_zero fun x _ => ?_
  rw [show ∑ y, π x y * pderiv x f * pderiv y g = pderiv x f * ∑ y, π x y * pderiv y g by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring, h x, mul_zero]

end MvPolynomial

namespace Matrix.SpecialLinearGroup

open LieAlgebra.SpecialLinear

variable (ι R : Type*) [CommRing R]

/-- The matrix `N(a) = [[x^a_{++}, x^a_{+-}], [x^a_{-+}, x^a_{--}]]` of coordinates on the `a`-th
factor.
See more: korinman-stated-skein-survey, §4.2, unnumbered (bigon).
Catalogue: qt-def-drinfel-d-poisson-lie-group-structure-on-sl2. -/
def coordMatrix (a : ι) : Matrix (Fin 2) (Fin 2) (MvPolynomial (ι × Fin 2 × Fin 2) R) :=
  Matrix.of fun i j => X (a, i, j)

/-- The ideal `(det N(a) − 1)_a` of `SL₂^ι` in `Mat₂^ι`.
See more: korinman-stated-skein-survey, §4.2, unnumbered (bigon).
Catalogue: qt-def-drinfel-d-poisson-lie-group-structure-on-sl2. -/
def detIdeal : Ideal (MvPolynomial (ι × Fin 2 × Fin 2) R) :=
  Ideal.span (Set.range fun a => (coordMatrix ι R a).det - 1)

/-- The coordinate ring `O[SL₂^ι]`; for `ι = Unit` it is
`O[SL₂] = R[a, b, c, d] / (ad − bc − 1)`.
See more: korinman-stated-skein-survey, §4.2, unnumbered (bigon).
Catalogue: qt-def-drinfel-d-poisson-lie-group-structure-on-sl2. -/
abbrev CoordinateRing : Type _ := MvPolynomial (ι × Fin 2 × Fin 2) R ⧸ detIdeal ι R

/-- The bivector `{N(a) ⊗ N(b)} = r (N(a) ⊗ N(b)) − (N(a) ⊗ N(b)) r` for `a ≤ b`,
antisymmetric.
See more: korinman-stated-skein-survey, §4.2, unnumbered (bigon).
Catalogue: qt-def-drinfel-d-poisson-lie-group-structure-on-sl2. -/
def sklyaninBivector [LinearOrder ι] (r : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R)
    (x y : ι × Fin 2 × Fin 2) : MvPolynomial (ι × Fin 2 × Fin 2) R :=
  let M : ι → ι →
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (MvPolynomial (ι × Fin 2 × Fin 2) R) :=
    fun a b => r.map C * (coordMatrix ι R a ⊗ₖ coordMatrix ι R b) -
    (coordMatrix ι R a ⊗ₖ coordMatrix ι R b) * r.map C
  if x.1 ≤ y.1 then M x.1 y.1 (x.2.1, y.2.1) (x.2.2, y.2.2)
  else -M y.1 x.1 (y.2.1, x.2.1) (y.2.2, x.2.2)

variable [Invertible (2 : R)]

/-- Drinfel'd's bracket on `O[Mat₂]`, `{N ⊗ N}_D = r₊ (N ⊗ N) − (N ⊗ N) r₊` (Eq. 19), i.e.
`{a, b} = −ab`, `{a, c} = −ac`, `{b, c} = 0`, `{d, b} = db`, `{d, c} = dc`, `{a, d} = −2bc`;
`det N` is a Casimir and it descends to `O[SL₂]` as `drinfeldBracketSL`.
See more: korinman-stated-skein-survey, §4.2, unnumbered (bigon).
Catalogue: qt-def-drinfel-d-poisson-lie-group-structure-on-sl2. -/
def drinfeldBracket : MvPolynomial (Unit × Fin 2 × Fin 2) R →ₗ[R]
    MvPolynomial (Unit × Fin 2 × Fin 2) R →ₗ[R] MvPolynomial (Unit × Fin 2 × Fin 2) R :=
  bivectorBracket (sklyaninBivector Unit R (tensorToMatrix R (classicalRPlus R)))

/-- The STS bivector `(1 ⊗ N) r₊ (N ⊗ 1) − (N ⊗ N) r₊ + r₋ (N ⊗ N) − (N ⊗ 1) r₋ (1 ⊗ N)` on
`Mat₂`.
See more: korinman-stated-skein-survey, §4.2, unnumbered (once-punctured monogon).
Catalogue: qt-def-semenov-tian-shansky-poisson-structure. -/
def stsBivector (x y : Unit × Fin 2 × Fin 2) : MvPolynomial (Unit × Fin 2 × Fin 2) R :=
  let N := coordMatrix Unit R ()
  let one : Matrix (Fin 2) (Fin 2) (MvPolynomial (Unit × Fin 2 × Fin 2) R) := 1
  let rp := (tensorToMatrix R (classicalRPlus R)).map C
  let rm := (tensorToMatrix R (classicalRMinus R)).map C
  let M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (MvPolynomial (Unit × Fin 2 × Fin 2) R) :=
    (one ⊗ₖ N) * rp * (N ⊗ₖ one) - (N ⊗ₖ N) * rp + rm * (N ⊗ₖ N) -
      (N ⊗ₖ one) * rm * (one ⊗ₖ N)
  M (x.2.1, y.2.1) (x.2.2, y.2.2)

/-- The bracket of `SL₂^STS` on `O[Mat₂]` (`N = C⁻¹ M(α)`): `{c, d} = 2ac`, `{d, b} = 2ab`,
`{d, a} = 0`, `{b, a} = 2ab`, `{a, c} = 2ac`, `{c, b} = 2a(a − d)`; not a Poisson–Lie group.
`det N` is a Casimir and it descends to `O[SL₂]` as `stsBracketSL`.
See more: korinman-stated-skein-survey, §4.2, unnumbered (once-punctured monogon).
Catalogue: qt-def-semenov-tian-shansky-poisson-structure. -/
def stsBracket : MvPolynomial (Unit × Fin 2 × Fin 2) R →ₗ[R]
    MvPolynomial (Unit × Fin 2 × Fin 2) R →ₗ[R] MvPolynomial (Unit × Fin 2 × Fin 2) R :=
  bivectorBracket (stsBivector R)

/-- The bivector of the Heisenberg double on pairs of `2 × 2` matrices, with the matrices of
coordinates `N(0)` and `N(1)`: `r₊ (N(a) ⊗ N(a)) − (N(a) ⊗ N(a)) r₊` for each of the two matrices
and `r₊ (N(0) ⊗ N(1)) + (N(0) ⊗ N(1)) r₋` between them, antisymmetric. -/
def _root_.ComplementaryLemmas.heisenbergDoubleBivector (x y : Fin 2 × Fin 2 × Fin 2) :
    MvPolynomial (Fin 2 × Fin 2 × Fin 2) R :=
  let N : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (MvPolynomial (Fin 2 × Fin 2 × Fin 2) R) :=
    coordMatrix (Fin 2) R 0 ⊗ₖ coordMatrix (Fin 2) R 1
  let M := (tensorToMatrix R (classicalRPlus R)).map C * N +
    N * (tensorToMatrix R (classicalRMinus R)).map C
  if x.1 = y.1 then sklyaninBivector (Fin 2) R (tensorToMatrix R (classicalRPlus R)) x y
  else if x.1 = 0 then M (x.2.1, y.2.1) (x.2.2, y.2.2) else -M (y.2.1, x.2.1) (y.2.2, x.2.2)

/-- The bracket of the Heisenberg double of `SL₂` on the functions `O[Mat₂²]` of two matrices `N(0)`
and `N(1)`:

* `{N(a) ⊗ N(a)} = r₊ (N(a) ⊗ N(a)) − (N(a) ⊗ N(a)) r₊` for each of the two matrices;
* `{N(0) ⊗ N(1)} = r₊ (N(0) ⊗ N(1)) + (N(0) ⊗ N(1)) r₋`.

It descends to `O[SL₂²]` as `heisenbergDoubleBracketSL`, and there it is symplectic at almost every
point.

The source calls two Poisson structures on `SL₂ × SL₂` Heisenberg doubles. This is the one on
`D⁺(SL₂) = X(D₁⁺)`, with `N(0) = N(α)` and `N(1) = N(β)`; the other one, on `D(SL₂) = X(D₁)`, is the
Poisson-Lie group `ComplementaryLemmas.drinfeldDoublePoissonAlgebra`. In the second formula the source has
`r₊` in both terms. With these signs the Jacobi identity would fail; `r₋` in the second term is the
classical limit of the relation `N(α) ⊙ N(β) = R (N(β) ⊙ N(α)) R` (`Kauffman.arcExchangeRelation`,
case `iv`).
See more: korinman-stated-skein-survey, §4.2, unnumbered.
Catalogue: qt-def-heisenberg-double-2. -/
def heisenbergDoubleBracket : MvPolynomial (Fin 2 × Fin 2 × Fin 2) R →ₗ[R]
    MvPolynomial (Fin 2 × Fin 2 × Fin 2) R →ₗ[R] MvPolynomial (Fin 2 × Fin 2 × Fin 2) R :=
  bivectorBracket (ComplementaryLemmas.heisenbergDoubleBivector R)

namespace Aux

/-- `r₊` acting on `V ⊗ V`: `½` on the diagonal (`-½` where the two indices differ) and `2` at
`(v₋ ⊗ v₊, v₊ ⊗ v₋)`.
See more: korinman-stated-skein-survey, §4.2, unnumbered (bigon).
Catalogue: qt-def-classical-r-matrix. -/
theorem tensorToMatrix_classicalRPlus_eq : tensorToMatrix R (classicalRPlus R) =
    Matrix.of fun ik jl =>
      if ik = jl then (if ik.1 = ik.2 then ⅟2 else -⅟2)
      else if ik = (1, 0) ∧ jl = (0, 1) then 2 else 0 := by
  ext ⟨i, k⟩ ⟨j, l⟩
  fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
    simp only [tensorToMatrix, classicalRPlus, slTwoH, slTwoE, slTwoF, Fin.zero_eta, Fin.isValue,
      map_add, map_smul, TensorProduct.lift.tmul, LinearMap.mk₂_apply, add_apply, smul_apply,
      kroneckerMap_apply, of_apply, cons_val', cons_val_zero, cons_val_fin_one, mul_one,
      smul_eq_mul, mul_zero, add_zero, ↓reduceIte, Fin.mk_one, cons_val_one, Prod.mk.injEq,
      zero_ne_one, and_false, and_true, one_ne_zero, and_self, mul_neg, neg_zero, zero_add, neg_neg]

/-- `r₋` acting on `V ⊗ V`: as `r₊`, with the `2` at `(v₊ ⊗ v₋, v₋ ⊗ v₊)`.
See more: korinman-stated-skein-survey, §4.2, unnumbered (once-punctured monogon).
Catalogue: qt-def-classical-r-matrix. -/
theorem tensorToMatrix_classicalRMinus_eq : tensorToMatrix R (classicalRMinus R) =
    Matrix.of fun ik jl =>
      if ik = jl then (if ik.1 = ik.2 then ⅟2 else -⅟2)
      else if ik = (0, 1) ∧ jl = (1, 0) then 2 else 0 := by
  ext ⟨i, k⟩ ⟨j, l⟩
  fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
    simp only [tensorToMatrix, classicalRMinus, slTwoH, slTwoF, slTwoE, Fin.zero_eta, Fin.isValue,
      map_add, map_smul, TensorProduct.lift.tmul, LinearMap.mk₂_apply, add_apply, smul_apply,
      kroneckerMap_apply, of_apply, cons_val', cons_val_zero, cons_val_fin_one, mul_one,
      smul_eq_mul, mul_zero, add_zero, ↓reduceIte, Fin.mk_one, cons_val_one, Prod.mk.injEq,
      zero_ne_one, and_false, one_ne_zero, and_self, and_true, mul_neg, zero_add, neg_zero, neg_neg]

/-- `(A r₊ B)_{rc} = ½ (A_{r,++} B_{++,c} − A_{r,+-} B_{+-,c} − A_{r,-+} B_{-+,c}
+ A_{r,--} B_{--,c}) + 2 A_{r,-+} B_{+-,c}` (indices `v_i ⊗ v_k`).
See more: korinman-stated-skein-survey, §4.2, unnumbered (bigon).
Catalogue: qt-def-classical-r-matrix. -/
theorem mul_classicalRPlus_mul_apply {σ : Type*}
    (A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (MvPolynomial σ R)) (r c : Fin 2 × Fin 2) :
    (A * (tensorToMatrix R (classicalRPlus R)).map C * B :
        Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (MvPolynomial σ R)) r c =
      C ⅟2 * (A r (0, 0) * B (0, 0) c - A r (0, 1) * B (0, 1) c - A r (1, 0) * B (1, 0) c +
        A r (1, 1) * B (1, 1) c) + 2 * (A r (1, 0) * B (0, 1) c) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.map_apply,
    tensorToMatrix_classicalRPlus_eq, Matrix.of_apply, Prod.mk.injEq, Fin.isValue, zero_ne_one,
    one_ne_zero, and_true, and_false, false_and, and_self, ↓reduceIte, map_neg, map_zero,
    map_ofNat, mul_zero, add_zero, zero_add]
  ring

/-- `(A r₋ B)_{rc}`: as for `r₊`, with `2 A_{r,+-} B_{-+,c}`.
See more: korinman-stated-skein-survey, §4.2, unnumbered (once-punctured monogon).
Catalogue: qt-def-classical-r-matrix. -/
theorem mul_classicalRMinus_mul_apply {σ : Type*}
    (A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (MvPolynomial σ R)) (r c : Fin 2 × Fin 2) :
    (A * (tensorToMatrix R (classicalRMinus R)).map C * B :
        Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (MvPolynomial σ R)) r c =
      C ⅟2 * (A r (0, 0) * B (0, 0) c - A r (0, 1) * B (0, 1) c - A r (1, 0) * B (1, 0) c +
        A r (1, 1) * B (1, 1) c) + 2 * (A r (0, 1) * B (1, 0) c) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.map_apply,
    tensorToMatrix_classicalRMinus_eq, Matrix.of_apply, Prod.mk.injEq, Fin.isValue, zero_ne_one,
    one_ne_zero, and_true, and_false, false_and, and_self, ↓reduceIte, map_neg, map_zero,
    map_ofNat, mul_zero, add_zero, zero_add]
  ring

/-- `(A r₊)_{rc} = (A r₊ 1)_{rc}`, for `mul_classicalRPlus_mul_apply`.
See more: korinman-stated-skein-survey, §4.2, unnumbered (bigon).
Catalogue: qt-def-classical-r-matrix. -/
theorem mul_classicalRPlus_apply {σ : Type*}
    (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (MvPolynomial σ R)) (r c : Fin 2 × Fin 2) :
    (A * (tensorToMatrix R (classicalRPlus R)).map C :
        Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (MvPolynomial σ R)) r c =
      (A * (tensorToMatrix R (classicalRPlus R)).map C * 1 :
          Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (MvPolynomial σ R)) r c := by
  rw [Matrix.mul_one]

/-- `(r₊ B)_{rc} = (1 r₊ B)_{rc}`, for `mul_classicalRPlus_mul_apply`.
See more: korinman-stated-skein-survey, §4.2, unnumbered (bigon).
Catalogue: qt-def-classical-r-matrix. -/
theorem classicalRPlus_mul_apply {σ : Type*}
    (B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (MvPolynomial σ R)) (r c : Fin 2 × Fin 2) :
    ((tensorToMatrix R (classicalRPlus R)).map C * B :
        Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (MvPolynomial σ R)) r c =
      (1 * (tensorToMatrix R (classicalRPlus R)).map C * B :
          Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (MvPolynomial σ R)) r c := by
  rw [Matrix.one_mul]

/-- `(r₋ B)_{rc} = (1 r₋ B)_{rc}`, for `mul_classicalRMinus_mul_apply`.
See more: korinman-stated-skein-survey, §4.2, unnumbered (once-punctured monogon).
Catalogue: qt-def-classical-r-matrix. -/
theorem classicalRMinus_mul_apply {σ : Type*}
    (B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (MvPolynomial σ R)) (r c : Fin 2 × Fin 2) :
    ((tensorToMatrix R (classicalRMinus R)).map C * B :
        Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (MvPolynomial σ R)) r c =
      (1 * (tensorToMatrix R (classicalRMinus R)).map C * B :
          Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (MvPolynomial σ R)) r c := by
  rw [Matrix.one_mul]

/-- The entries of `r₊ (N(a) ⊗ N(b)) − (N(a) ⊗ N(b)) r₊` in the rows `(v₊, ·)`.
See more: korinman-stated-skein-survey, §4.2, unnumbered (bigon).
Catalogue: qt-def-drinfel-d-poisson-lie-group-structure-on-sl2. -/
theorem sklyaninEntry_zero {ι : Type*} (a b : ι) (j k l : Fin 2) :
    (((tensorToMatrix R (classicalRPlus R)).map C * (coordMatrix ι R a ⊗ₖ coordMatrix ι R b) -
      (coordMatrix ι R a ⊗ₖ coordMatrix ι R b) * (tensorToMatrix R (classicalRPlus R)).map C :
        Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (MvPolynomial (ι × Fin 2 × Fin 2) R))
        (0, k) (j, l)) =
      (if 0 = k then (if j = l then 0 else X (a, 0, j) * X (b, k, l))
        else (if j = l then -(X (a, 0, j) * X (b, k, l)) else 0)) +
        (if (0 : Fin 2) = 1 ∧ k = 0 then 2 * (X (a, 0, j) * X (b, 1, l)) else 0) -
        (if j = 0 ∧ l = 1 then 2 * (X (a, 0, 1) * X (b, k, 0)) else 0) := by
  have h₂ : (C ⅟2 : MvPolynomial (ι × Fin 2 × Fin 2) R) * 2 = 1 := by
    rw [← map_ofNat C 2, ← map_mul, invOf_mul_self, map_one]
  have key : (((tensorToMatrix R (classicalRPlus R)).map C * (coordMatrix ι R a ⊗ₖ coordMatrix ι R
      b) -
      (coordMatrix ι R a ⊗ₖ coordMatrix ι R b) * (tensorToMatrix R (classicalRPlus R)).map C :
        Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (MvPolynomial (ι × Fin 2 × Fin 2) R))
        (0, k) (j, l)) =
      (if 0 = k then (if j = l then 0 else X (a, 0, j) * X (b, k, l))
        else (if j = l then -(X (a, 0, j) * X (b, k, l)) else 0)) +
        (if (0 : Fin 2) = 1 ∧ k = 0 then 2 * (X (a, 0, j) * X (b, 1, l)) else 0) -
        (if j = 0 ∧ l = 1 then 2 * (X (a, 0, 1) * X (b, k, 0)) else 0) + (C ⅟2 * 2 - 1) *
        (if 0 = k then (if j = l then 0 else X (a, 0, j) * X (b, k, l))
        else (if j = l then -(X (a, 0, j) * X (b, k, l)) else 0)) := by
    simp only [Matrix.sub_apply, classicalRPlus_mul_apply, mul_classicalRPlus_apply,
      mul_classicalRPlus_mul_apply]
    fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp only [coordMatrix, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
      Prod.mk.injEq, Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, and_true,
      and_false, and_self, ↓reduceIte, mul_zero, mul_one, one_mul, zero_mul, add_zero, zero_add,
      sub_zero] <;> ring
  rw [key, h₂, sub_self, zero_mul, add_zero]

/-- The entries of `r₊ (N(a) ⊗ N(b)) − (N(a) ⊗ N(b)) r₊` in the rows `(v₋, ·)`.
See more: korinman-stated-skein-survey, §4.2, unnumbered (bigon).
Catalogue: qt-def-drinfel-d-poisson-lie-group-structure-on-sl2. -/
theorem sklyaninEntry_one {ι : Type*} (a b : ι) (j k l : Fin 2) :
    (((tensorToMatrix R (classicalRPlus R)).map C * (coordMatrix ι R a ⊗ₖ coordMatrix ι R b) -
      (coordMatrix ι R a ⊗ₖ coordMatrix ι R b) * (tensorToMatrix R (classicalRPlus R)).map C :
        Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (MvPolynomial (ι × Fin 2 × Fin 2) R))
        (1, k) (j, l)) =
      (if 1 = k then (if j = l then 0 else X (a, 1, j) * X (b, k, l))
        else (if j = l then -(X (a, 1, j) * X (b, k, l)) else 0)) +
        (if (1 : Fin 2) = 1 ∧ k = 0 then 2 * (X (a, 0, j) * X (b, 1, l)) else 0) -
        (if j = 0 ∧ l = 1 then 2 * (X (a, 1, 1) * X (b, k, 0)) else 0) := by
  have h₂ : (C ⅟2 : MvPolynomial (ι × Fin 2 × Fin 2) R) * 2 = 1 := by
    rw [← map_ofNat C 2, ← map_mul, invOf_mul_self, map_one]
  have key : (((tensorToMatrix R (classicalRPlus R)).map C * (coordMatrix ι R a ⊗ₖ coordMatrix ι R
      b) -
      (coordMatrix ι R a ⊗ₖ coordMatrix ι R b) * (tensorToMatrix R (classicalRPlus R)).map C :
        Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (MvPolynomial (ι × Fin 2 × Fin 2) R))
        (1, k) (j, l)) =
      (if 1 = k then (if j = l then 0 else X (a, 1, j) * X (b, k, l))
        else (if j = l then -(X (a, 1, j) * X (b, k, l)) else 0)) +
        (if (1 : Fin 2) = 1 ∧ k = 0 then 2 * (X (a, 0, j) * X (b, 1, l)) else 0) -
        (if j = 0 ∧ l = 1 then 2 * (X (a, 1, 1) * X (b, k, 0)) else 0) + (C ⅟2 * 2 - 1) *
        (if 1 = k then (if j = l then 0 else X (a, 1, j) * X (b, k, l))
        else (if j = l then -(X (a, 1, j) * X (b, k, l)) else 0)) := by
    simp only [Matrix.sub_apply, classicalRPlus_mul_apply, mul_classicalRPlus_apply,
      mul_classicalRPlus_mul_apply]
    fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp only [coordMatrix, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
      Prod.mk.injEq, Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, and_true,
      and_false, and_self, ↓reduceIte, mul_zero, mul_one, one_mul, zero_mul, add_zero, zero_add,
      sub_zero] <;> ring
  rw [key, h₂, sub_self, zero_mul, add_zero]

/-- The entries of `r₊ (N(a) ⊗ N(b)) − (N(a) ⊗ N(b)) r₊`:
`ε x^a_ij x^b_kl + 2 [i > k] x^a_kj x^b_il − 2 [j < l] x^a_il x^b_kj`, `ε = 0, 1, −1, 0` as
`(i = k, j = l)` is `(yes, yes)`, `(yes, no)`, `(no, yes)`, `(no, no)`.
See more: korinman-stated-skein-survey, §4.2, unnumbered (bigon).
Catalogue: qt-def-drinfel-d-poisson-lie-group-structure-on-sl2. -/
theorem sklyaninEntry {ι : Type*} (a b : ι) (i j k l : Fin 2) :
    (((tensorToMatrix R (classicalRPlus R)).map C * (coordMatrix ι R a ⊗ₖ coordMatrix ι R b) -
      (coordMatrix ι R a ⊗ₖ coordMatrix ι R b) * (tensorToMatrix R (classicalRPlus R)).map C :
        Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (MvPolynomial (ι × Fin 2 × Fin 2) R))
        (i, k) (j, l)) =
      (if i = k then (if j = l then 0 else X (a, i, j) * X (b, k, l))
        else (if j = l then -(X (a, i, j) * X (b, k, l)) else 0)) +
        (if i = 1 ∧ k = 0 then 2 * (X (a, 0, j) * X (b, 1, l)) else 0) -
        (if j = 0 ∧ l = 1 then 2 * (X (a, i, 1) * X (b, k, 0)) else 0) := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := Fin.exists_fin_two.mp ⟨i, rfl⟩
  exacts [sklyaninEntry_zero R a b j k l, sklyaninEntry_one R a b j k l]

/-- The Sklyanin bivector of `r₊` in closed form (`sklyaninEntry` for `a ≤ b`, extended
antisymmetrically).
See more: korinman-stated-skein-survey, §4.2, unnumbered (bigon).
Catalogue: qt-def-drinfel-d-poisson-lie-group-structure-on-sl2. -/
theorem sklyaninBivector_classicalRPlus {ι : Type*} [LinearOrder ι] (a b : ι) (i j k l : Fin 2) :
    sklyaninBivector ι R (tensorToMatrix R (classicalRPlus R)) (a, i, j) (b, k, l) =
      if a ≤ b then
        (if i = k then (if j = l then 0 else X (a, i, j) * X (b, k, l))
          else (if j = l then -(X (a, i, j) * X (b, k, l)) else 0)) +
          (if i = 1 ∧ k = 0 then 2 * (X (a, 0, j) * X (b, 1, l)) else 0) -
          (if j = 0 ∧ l = 1 then 2 * (X (a, i, 1) * X (b, k, 0)) else 0)
      else
        -((if k = i then (if l = j then 0 else X (b, k, l) * X (a, i, j))
          else (if l = j then -(X (b, k, l) * X (a, i, j)) else 0)) +
          (if k = 1 ∧ i = 0 then 2 * (X (b, 0, l) * X (a, 1, j)) else 0) -
          (if l = 0 ∧ j = 1 then 2 * (X (b, k, 1) * X (a, i, 0)) else 0)) := by
  simp only [sklyaninBivector]
  by_cases h : a ≤ b
  · rw [if_pos h, if_pos h]; exact sklyaninEntry R a b i j k l
  · rw [if_neg h, if_neg h, sklyaninEntry]

/-- The Sklyanin bivector of `r₊` is antisymmetric.
See more: korinman-stated-skein-survey, §4.2, unnumbered (bigon).
Catalogue: qt-def-drinfel-d-poisson-lie-group-structure-on-sl2. -/
theorem sklyaninBivector_swap {ι : Type*} [LinearOrder ι] (x y : ι × Fin 2 × Fin 2) :
    sklyaninBivector ι R (tensorToMatrix R (classicalRPlus R)) y x =
      -sklyaninBivector ι R (tensorToMatrix R (classicalRPlus R)) x y := by
  obtain ⟨a, i, j⟩ := x
  obtain ⟨b, k, l⟩ := y
  rw [sklyaninBivector_classicalRPlus, sklyaninBivector_classicalRPlus]
  rcases lt_trichotomy a b with h | rfl | h
  · rw [if_neg (not_le.2 h), if_pos h.le]
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp (config := {decide := true}) only [le_refl, ↓reduceIte, Fin.isValue, Fin.zero_eta,
        Fin.mk_one, neg_zero,
        add_zero, zero_add, sub_zero, zero_sub, neg_neg, neg_sub, neg_add_rev] <;> ring
  · rw [if_pos h.le, if_neg (not_le.2 h), neg_neg]

omit [Invertible (2 : R)] in
/-- `Σₓ f(x) ∂ₓ(det N(a) − 1) = f(x^a_{++}) x^a_{--} + f(x^a_{--}) x^a_{++} − f(x^a_{+-}) x^a_{-+}
− f(x^a_{-+}) x^a_{+-}`.
See more: korinman-stated-skein-survey, §4.2, unnumbered (bigon).
Catalogue: qt-def-drinfel-d-poisson-lie-group-structure-on-sl2. -/
theorem sum_mul_pderiv_det_sub_one {ι : Type*} [DecidableEq ι] [Fintype ι] (a : ι)
    (f : ι × Fin 2 × Fin 2 → MvPolynomial (ι × Fin 2 × Fin 2) R) :
    ∑ x, f x * pderiv x ((coordMatrix ι R a).det - 1) =
      f (a, 0, 0) * X (a, 1, 1) + f (a, 1, 1) * X (a, 0, 0) -
        f (a, 0, 1) * X (a, 1, 0) - f (a, 1, 0) * X (a, 0, 1) := by
  simp only [coordMatrix, Matrix.det_fin_two, Matrix.of_apply, map_sub, Derivation.leibniz,
    Derivation.map_one_eq_zero, pderiv_X, smul_eq_mul, sub_zero, Pi.single_apply, mul_ite,
    mul_one, mul_zero, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, sum_ite_eq,
    mem_univ, if_true]
  ring

/-- `det N(a) − 1` Poisson-commutes with every generator for the Sklyanin bracket of `r₊`, on
either side (from the closed form `sklyaninBivector_classicalRPlus`).
See more: korinman-stated-skein-survey, §4.2, unnumbered (bigon).
Catalogue: qt-def-drinfel-d-poisson-lie-group-structure-on-sl2. -/
theorem bivectorBracket_sklyaninBivector_det_sub_one {ι : Type*} [LinearOrder ι] [Fintype ι]
    (a : ι) (y : ι × Fin 2 × Fin 2) :
    bivectorBracket (sklyaninBivector ι R (tensorToMatrix R (classicalRPlus R)))
        ((coordMatrix ι R a).det - 1) (X y) = 0 ∧
      bivectorBracket (sklyaninBivector ι R (tensorToMatrix R (classicalRPlus R))) (X y)
        ((coordMatrix ι R a).det - 1) = 0 := by
  have h : bivectorBracket (sklyaninBivector ι R (tensorToMatrix R (classicalRPlus R)))
      ((coordMatrix ι R a).det - 1) (X y) = 0 := by
    obtain ⟨b, k, l⟩ := y
    rw [bivectorBracket_X_right, sum_mul_pderiv_det_sub_one]
    simp only [sklyaninBivector_classicalRPlus]
    by_cases hab : a ≤ b
    · simp only [hab, if_true]
      fin_cases k <;> fin_cases l <;>
        simp (config := {decide := true}) only [↓reduceIte, Fin.isValue, Fin.zero_eta,
        Fin.mk_one, add_zero, zero_add, sub_zero, zero_sub] <;> ring
    · simp only [hab, if_false]
      fin_cases k <;> fin_cases l <;>
        simp (config := {decide := true}) only [↓reduceIte, Fin.isValue, Fin.zero_eta,
        Fin.mk_one, add_zero, zero_add, sub_zero, zero_sub] <;> ring
  exact ⟨h, by rw [bivectorBracket_swap (sklyaninBivector_swap R), h, neg_zero]⟩

/-- `det N − 1` Poisson-commutes with every generator for `drinfeldBracket`, on either side.
See more: korinman-stated-skein-survey, §4.2, unnumbered (bigon).
Catalogue: qt-def-drinfel-d-poisson-lie-group-structure-on-sl2. -/
theorem drinfeldBracket_det_sub_one (y : Unit × Fin 2 × Fin 2) :
    drinfeldBracket R ((coordMatrix Unit R ()).det - 1) (X y) = 0 ∧
      drinfeldBracket R (X y) ((coordMatrix Unit R ()).det - 1) = 0 :=
  bivectorBracket_sklyaninBivector_det_sub_one R () y

/-- `drinfeldBracket` on increasing triples of generators: the cyclic sum vanishes.
See more: korinman-stated-skein-survey, §4.2, unnumbered (bigon).
Catalogue: qt-def-drinfel-d-poisson-lie-group-structure-on-sl2. -/
theorem drinfeldBracket_cyc (x y z : Unit × Fin 2 × Fin 2)
    (hxy : 2 * x.2.1.val + x.2.2.val < 2 * y.2.1.val + y.2.2.val)
    (hyz : 2 * y.2.1.val + y.2.2.val < 2 * z.2.1.val + z.2.2.val) :
    drinfeldBracket R (X x) (drinfeldBracket R (X y) (X z)) +
      drinfeldBracket R (X y) (drinfeldBracket R (X z) (X x)) +
        drinfeldBracket R (X z) (drinfeldBracket R (X x) (X y)) = 0 := by
  obtain ⟨⟨⟩, i, j⟩ := x
  obtain ⟨⟨⟩, k, l⟩ := y
  obtain ⟨⟨⟩, m, n⟩ := z
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    (try (exfalso; revert hxy; decide)) <;> fin_cases m <;> fin_cases n <;>
    (try (exfalso; revert hyz; decide)) <;>
    simp (config := {decide := true}) only [drinfeldBracket, bivectorBracket_X_X,
      sklyaninBivector_classicalRPlus, bivectorBracket_mul_right, map_add, map_sub, map_neg,
      two_mul, map_zero, ↓reduceIte, Fin.isValue, Fin.zero_eta, Fin.mk_one, add_zero, zero_add,
          sub_zero,
      zero_sub] <;>
    ring

/-- The Jacobi identity for `drinfeldBracket`.
See more: korinman-stated-skein-survey, §4.2, unnumbered (bigon).
Catalogue: qt-def-drinfel-d-poisson-lie-group-structure-on-sl2. -/
theorem drinfeldBracket_jacobi (f g k : MvPolynomial (Unit × Fin 2 × Fin 2) R) :
    drinfeldBracket R f (drinfeldBracket R g k) =
      drinfeldBracket R (drinfeldBracket R f g) k + drinfeldBracket R g (drinfeldBracket R f k) :=
  bivectorBracket_jacobi (sklyaninBivector_swap R) (fun x => 2 * x.2.1.val + x.2.2.val)
    (by
      rintro ⟨⟨⟩, i, j⟩ ⟨⟨⟩, k, l⟩ h
      have := i.isLt; have := j.isLt; have := k.isLt; have := l.isLt
      simp only [Prod.mk.injEq, true_and] at h ⊢
      exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩)
    (drinfeldBracket_cyc R) f g k

/-- The STS bivector in closed form, row `(v_+ ⊗ v_+, ·)`: `stsBivector_eq` at `(i, k) = (0, 0)`.
See more: korinman-stated-skein-survey, §4.2, unnumbered (once-punctured monogon).
Catalogue: qt-def-semenov-tian-shansky-poisson-structure. -/
theorem stsBivector_eq₀₀ (j l : Fin 2) :
    stsBivector R ((), 0, j) ((), 0, l) =
      ![![0, -(2 * (X ((), 0, 0) * X ((), 0, 1)))],
        ![2 * (X ((), 0, 0) * X ((), 0, 1)), 0]] j l := by
  have h₂ : (C ⅟2 : MvPolynomial (Unit × Fin 2 × Fin 2) R) * 2 = 1 := by
    rw [← map_ofNat C 2, ← map_mul, invOf_mul_self, map_one]
  have key : stsBivector R ((), 0, j) ((), 0, l) =
      ![![0, -(2 * (X ((), 0, 0) * X ((), 0, 1)))], ![2 * (X ((), 0, 0) * X ((), 0, 1)), 0]] j l +
        (C ⅟2 * 2 - 1) * ![![0, 0], ![2 * (X ((), 0, 0) * X ((), 0, 1)), 0]] j l := by
    simp only [stsBivector, Matrix.sub_apply, Matrix.add_apply, mul_classicalRPlus_mul_apply,
      mul_classicalRMinus_mul_apply, mul_classicalRPlus_apply, classicalRMinus_mul_apply]
    fin_cases j <;> fin_cases l <;>
      simp only [coordMatrix, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
        Prod.mk.injEq, Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, and_true,
        and_false, and_self, ↓reduceIte, mul_zero, mul_one, one_mul, zero_mul, add_zero, zero_add,
        sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  rw [key, h₂, sub_self, zero_mul, add_zero]

/-- The STS bivector in closed form, row `(v_+ ⊗ v_-, ·)`: `stsBivector_eq` at `(i, k) = (0, 1)`.
See more: korinman-stated-skein-survey, §4.2, unnumbered (once-punctured monogon).
Catalogue: qt-def-semenov-tian-shansky-poisson-structure. -/
theorem stsBivector_eq₀₁ (j l : Fin 2) :
    stsBivector R ((), 0, j) ((), 1, l) =
      ![![2 * (X ((), 0, 0) * X ((), 1, 0)), 0], ![2 * (X ((), 0, 0) * X ((), 1, 1)) - 2 * (X ((),
        0, 0) * X ((), 0, 0)), -(2 * (X ((), 0, 0) * X ((), 0, 1)))]] j l := by
  have h₂ : (C ⅟2 : MvPolynomial (Unit × Fin 2 × Fin 2) R) * 2 = 1 := by
    rw [← map_ofNat C 2, ← map_mul, invOf_mul_self, map_one]
  have key : stsBivector R ((), 0, j) ((), 1, l) =
      ![![2 * (X ((), 0, 0) * X ((), 1, 0)), 0], ![2 * (X ((), 0, 0) * X ((), 1, 1)) - 2 * (X ((),
        0, 0) * X ((), 0, 0)), -(2 * (X ((), 0, 0) * X ((), 0, 1)))]] j l +
        (C ⅟2 * 2 - 1) * ![![0, 0], ![0, -2 * (X ((), 0, 1) * X ((), 1, 1))]] j l := by
    simp only [stsBivector, Matrix.sub_apply, Matrix.add_apply, mul_classicalRPlus_mul_apply,
      mul_classicalRMinus_mul_apply, mul_classicalRPlus_apply, classicalRMinus_mul_apply]
    fin_cases j <;> fin_cases l <;>
      simp only [coordMatrix, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
        Prod.mk.injEq, Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, and_true,
        and_false, and_self, ↓reduceIte, mul_zero, mul_one, one_mul, zero_mul, add_zero, zero_add,
        sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  rw [key, h₂, sub_self, zero_mul, add_zero]

/-- The STS bivector in closed form, row `(v_- ⊗ v_+, ·)`: `stsBivector_eq` at `(i, k) = (1, 0)`.
See more: korinman-stated-skein-survey, §4.2, unnumbered (once-punctured monogon).
Catalogue: qt-def-semenov-tian-shansky-poisson-structure. -/
theorem stsBivector_eq₁₀ (j l : Fin 2) :
    stsBivector R ((), 1, j) ((), 0, l) =
      ![![-(2 * (X ((), 0, 0) * X ((), 1, 0))), 2 * (X ((), 0, 0) * X ((), 0, 0)) - 2 * (X ((), 0,
        0) * X ((), 1, 1))], ![0, 2 * (X ((), 0, 0) * X ((), 0, 1))]] j l := by
  have h₂ : (C ⅟2 : MvPolynomial (Unit × Fin 2 × Fin 2) R) * 2 = 1 := by
    rw [← map_ofNat C 2, ← map_mul, invOf_mul_self, map_one]
  have key : stsBivector R ((), 1, j) ((), 0, l) =
      ![![-(2 * (X ((), 0, 0) * X ((), 1, 0))), 2 * (X ((), 0, 0) * X ((), 0, 0)) - 2 * (X ((), 0,
        0) * X ((), 1, 1))], ![0, 2 * (X ((), 0, 0) * X ((), 0, 1))]] j l +
        (C ⅟2 * 2 - 1) * ![![-2 * (X ((), 0, 0) * X ((), 1, 0)), 0], ![0, 0]] j l := by
    simp only [stsBivector, Matrix.sub_apply, Matrix.add_apply, mul_classicalRPlus_mul_apply,
      mul_classicalRMinus_mul_apply, mul_classicalRPlus_apply, classicalRMinus_mul_apply]
    fin_cases j <;> fin_cases l <;>
      simp only [coordMatrix, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
        Prod.mk.injEq, Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, and_true,
        and_false, and_self, ↓reduceIte, mul_zero, mul_one, one_mul, zero_mul, add_zero, zero_add,
        sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  rw [key, h₂, sub_self, zero_mul, add_zero]

/-- The STS bivector in closed form, row `(v_- ⊗ v_-, ·)`: `stsBivector_eq` at `(i, k) = (1, 1)`.
See more: korinman-stated-skein-survey, §4.2, unnumbered (once-punctured monogon).
Catalogue: qt-def-semenov-tian-shansky-poisson-structure. -/
theorem stsBivector_eq₁₁ (j l : Fin 2) :
    stsBivector R ((), 1, j) ((), 1, l) =
      ![![0, 2 * (X ((), 0, 0) * X ((), 1, 0))],
        ![-(2 * (X ((), 0, 0) * X ((), 1, 0))), 0]] j l := by
  have h₂ : (C ⅟2 : MvPolynomial (Unit × Fin 2 × Fin 2) R) * 2 = 1 := by
    rw [← map_ofNat C 2, ← map_mul, invOf_mul_self, map_one]
  have key : stsBivector R ((), 1, j) ((), 1, l) =
      ![![0, 2 * (X ((), 0, 0) * X ((), 1, 0))], ![-(2 * (X ((), 0, 0) * X ((), 1, 0))), 0]] j l +
        (C ⅟2 * 2 - 1) * ![![0, 2 * (X ((), 1, 0) * X ((), 1, 1))], ![0, 0]] j l := by
    simp only [stsBivector, Matrix.sub_apply, Matrix.add_apply, mul_classicalRPlus_mul_apply,
      mul_classicalRMinus_mul_apply, mul_classicalRPlus_apply, classicalRMinus_mul_apply]
    fin_cases j <;> fin_cases l <;>
      simp only [coordMatrix, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
        Prod.mk.injEq, Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, and_true,
        and_false, and_self, ↓reduceIte, mul_zero, mul_one, one_mul, zero_mul, add_zero, zero_add,
        sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  rw [key, h₂, sub_self, zero_mul, add_zero]

/-- The STS bivector in closed form: `{a, b} = −2ab`, `{a, c} = 2ac`, `{a, d} = 0`,
`{b, c} = 2a(d − a)`, `{b, d} = −2ab`, `{c, d} = 2ac`.
See more: korinman-stated-skein-survey, §4.2, unnumbered (once-punctured monogon).
Catalogue: qt-def-semenov-tian-shansky-poisson-structure. -/
theorem stsBivector_eq (i j k l : Fin 2) :
    stsBivector R ((), i, j) ((), k, l) =
      ![![![![0, -(2 * (X ((), 0, 0) * X ((), 0, 1)))], ![2 * (X ((), 0, 0) * X ((), 1, 0)), 0]],
        ![![2 * (X ((), 0, 0) * X ((), 0, 1)), 0], ![2 * (X ((), 0, 0) * X ((), 1, 1)) - 2 * (X
            ((), 0, 0) * X ((), 0, 0)), -(2 * (X ((), 0, 0) * X ((), 0, 1)))]]],
      ![![![-(2 * (X ((), 0, 0) * X ((), 1, 0))), 2 * (X ((), 0, 0) * X ((), 0, 0)) - 2 * (X ((),
          0, 0) * X ((), 1, 1))], ![0, 2 * (X ((), 0, 0) * X ((), 1, 0))]],
        ![![0, 2 * (X ((), 0, 0) * X ((), 0, 1))], ![-(2 * (X ((), 0, 0) * X ((), 1, 0))), 0]]]] i
            j k l := by
  fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, stsBivector_eq₀₀, stsBivector_eq₀₁,
      stsBivector_eq₁₀, stsBivector_eq₁₁, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The STS bivector is antisymmetric.
See more: korinman-stated-skein-survey, §4.2, unnumbered (once-punctured monogon).
Catalogue: qt-def-semenov-tian-shansky-poisson-structure. -/
theorem stsBivector_swap (x y : Unit × Fin 2 × Fin 2) :
    stsBivector R y x = -stsBivector R x y := by
  obtain ⟨⟨⟩, i, j⟩ := x
  obtain ⟨⟨⟩, k, l⟩ := y
  rw [stsBivector_eq, stsBivector_eq]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.zero_eta, cons_val',
      cons_val_zero, cons_val_fin_one, neg_zero, Fin.mk_one, cons_val_one, neg_neg, neg_sub]

/-- `det N − 1` Poisson-commutes with every generator for `stsBracket`, on either side (from the
closed form `stsBivector_eq`).
See more: korinman-stated-skein-survey, §4.2, unnumbered (once-punctured monogon).
Catalogue: qt-def-semenov-tian-shansky-poisson-structure. -/
theorem stsBracket_det_sub_one (y : Unit × Fin 2 × Fin 2) :
    stsBracket R ((coordMatrix Unit R ()).det - 1) (X y) = 0 ∧
      stsBracket R (X y) ((coordMatrix Unit R ()).det - 1) = 0 := by
  have h : stsBracket R ((coordMatrix Unit R ()).det - 1) (X y) = 0 := by
    obtain ⟨⟨⟩, k, l⟩ := y
    rw [stsBracket, bivectorBracket_X_right, sum_mul_pderiv_det_sub_one]
    fin_cases k <;> fin_cases l <;>
      simp only [stsBivector_eq, Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;>
      ring
  exact ⟨h, by rw [stsBracket, bivectorBracket_swap (stsBivector_swap R), ← stsBracket, h,
    neg_zero]⟩

/-- `stsBracket` on increasing triples of generators: the cyclic sum vanishes.
See more: korinman-stated-skein-survey, §4.2, unnumbered (once-punctured monogon).
Catalogue: qt-def-semenov-tian-shansky-poisson-structure. -/
theorem stsBracket_cyc (x y z : Unit × Fin 2 × Fin 2)
    (hxy : 2 * x.2.1.val + x.2.2.val < 2 * y.2.1.val + y.2.2.val)
    (hyz : 2 * y.2.1.val + y.2.2.val < 2 * z.2.1.val + z.2.2.val) :
    stsBracket R (X x) (stsBracket R (X y) (X z)) +
      stsBracket R (X y) (stsBracket R (X z) (X x)) +
        stsBracket R (X z) (stsBracket R (X x) (X y)) = 0 := by
  obtain ⟨⟨⟩, i, j⟩ := x
  obtain ⟨⟨⟩, k, l⟩ := y
  obtain ⟨⟨⟩, m, n⟩ := z
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    (try (exfalso; revert hxy; decide)) <;> fin_cases m <;> fin_cases n <;>
    (try (exfalso; revert hyz; decide)) <;>
    simp (config := {decide := true}) only [stsBracket, bivectorBracket_X_X, stsBivector_eq,
      bivectorBracket_mul_right, map_add, map_sub, map_neg, two_mul, map_zero, Fin.isValue,
      Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      add_zero] <;>
    ring

/-- The Jacobi identity for `stsBracket`.
See more: korinman-stated-skein-survey, §4.2, unnumbered (once-punctured monogon).
Catalogue: qt-def-semenov-tian-shansky-poisson-structure. -/
theorem stsBracket_jacobi (f g k : MvPolynomial (Unit × Fin 2 × Fin 2) R) :
    stsBracket R f (stsBracket R g k) =
      stsBracket R (stsBracket R f g) k + stsBracket R g (stsBracket R f k) :=
  bivectorBracket_jacobi (stsBivector_swap R) (fun x => 2 * x.2.1.val + x.2.2.val)
    (by
      rintro ⟨⟨⟩, i, j⟩ ⟨⟨⟩, k, l⟩ h
      have := i.isLt; have := j.isLt; have := k.isLt; have := l.isLt
      simp only [Prod.mk.injEq, true_and] at h ⊢
      exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩)
    (stsBracket_cyc R) f g k

end Aux

end Matrix.SpecialLinearGroup

namespace ComplementaryLemmas.HeisenbergDouble

open Matrix.SpecialLinearGroup LieAlgebra.SpecialLinear

variable (R : Type*) [CommRing R] [Invertible (2 : R)]

/-- The bivector between two entries of one matrix. -/
theorem bivector_same (a i j k l : Fin 2) : heisenbergDoubleBivector R (a, i, j) (a, k, l) =
    (if i = k then (if j = l then 0 else X (a, i, j) * X (a, k, l))
      else (if j = l then -(X (a, i, j) * X (a, k, l)) else 0)) +
      (if i = 1 ∧ k = 0 then 2 * (X (a, 0, j) * X (a, 1, l)) else 0) -
      (if j = 0 ∧ l = 1 then 2 * (X (a, i, 1) * X (a, k, 0)) else 0) := by
  simp only [heisenbergDoubleBivector, if_true, Aux.sklyaninBivector_classicalRPlus, le_refl]

/-- The entries of a product with first factor `r₊`. -/
theorem classicalRPlus_mul {σ n : Type*} (M : Matrix (Fin 2 × Fin 2) n (MvPolynomial σ R))
    (i k : Fin 2) (c : n) :
    ((tensorToMatrix R (classicalRPlus R)).map C * M : Matrix (Fin 2 × Fin 2) n _) (i, k) c =
      (if i = k then C ⅟2 else -C ⅟2) * M (i, k) c +
        if i = 1 ∧ k = 0 then 2 * M (0, 1) c else 0 := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.map_apply,
    Aux.tensorToMatrix_classicalRPlus_eq, Matrix.of_apply]
  have h : (C 2 : MvPolynomial σ R) = 2 := map_ofNat C 2
  fin_cases i <;> fin_cases k <;> simp [add_comm, h]

/-- The entries of a product with last factor `r₋`. -/
theorem mul_classicalRMinus {σ n : Type*} (M : Matrix n (Fin 2 × Fin 2) (MvPolynomial σ R))
    (j l : Fin 2) (c : n) :
    (M * (tensorToMatrix R (classicalRMinus R)).map C : Matrix n (Fin 2 × Fin 2) _) c (j, l) =
      (if j = l then C ⅟2 else -C ⅟2) * M c (j, l) +
        if j = 1 ∧ l = 0 then 2 * M c (0, 1) else 0 := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.map_apply,
    Aux.tensorToMatrix_classicalRMinus_eq, Matrix.of_apply]
  have h : (C 2 : MvPolynomial σ R) = 2 := map_ofNat C 2
  fin_cases j <;> fin_cases l <;> simp [add_comm, mul_comm, h]

/-- The bivector between an entry of the first and an entry of the second matrix. -/
theorem bivector_mixed (i j k l : Fin 2) : heisenbergDoubleBivector R (0, i, j) (1, k, l) =
    (if i = k then (if j = l then X (0, i, j) * X (1, k, l) else 0)
      else (if j = l then 0 else -(X (0, i, j) * X (1, k, l)))) +
      (if i = 1 ∧ k = 0 then 2 * (X (0, 0, j) * X (1, 1, l)) else 0) +
      (if j = 1 ∧ l = 0 then 2 * (X (0, i, 0) * X (1, k, 1)) else 0) := by
  have h₂ : (C ⅟2 : MvPolynomial (Fin 2 × Fin 2 × Fin 2) R) * 2 = 1 := by
    rw [← map_ofNat C 2, ← map_mul, invOf_mul_self, map_one]
  rw [heisenbergDoubleBivector, if_neg (by simp), if_pos rfl]
  simp only [Matrix.add_apply, classicalRPlus_mul, mul_classicalRMinus, Matrix.kroneckerMap_apply,
    coordMatrix, Matrix.of_apply]
  by_cases h : i = k <;> by_cases h' : j = l <;> simp only [h, h', if_true, if_false]
  · linear_combination X (0, k, l) * X (1, k, l) * h₂
  · ring
  · ring
  · linear_combination -X (0, i, j) * X (1, k, l) * h₂

/-- The bivector is antisymmetric. -/
theorem bivector_swap (x y : Fin 2 × Fin 2 × Fin 2) :
    heisenbergDoubleBivector R y x = -heisenbergDoubleBivector R x y := by
  obtain ⟨a, p⟩ := x
  obtain ⟨b, q⟩ := y
  by_cases h : a = b
  · subst h
    simp only [heisenbergDoubleBivector, if_true]
    exact Aux.sklyaninBivector_swap R _ _
  · rw [heisenbergDoubleBivector, heisenbergDoubleBivector, if_neg h, if_neg (Ne.symm h)]
    obtain rfl | rfl := Fin.exists_fin_two.mp ⟨a, rfl⟩ <;>
      obtain rfl | rfl := Fin.exists_fin_two.mp ⟨b, rfl⟩
    · exact absurd rfl h
    · rw [if_pos rfl, if_neg (by simp)]
    · rw [if_pos rfl, if_neg (by simp), neg_neg]
    · exact absurd rfl h

/-- The bracket as a biadditive map, for `ComplementaryLemmas.HeisenbergDouble.cyclic_sum`. -/
theorem exists_biadditive : ∃ B : MvPolynomial (Fin 2 × Fin 2 × Fin 2) R →+
      MvPolynomial (Fin 2 × Fin 2 × Fin 2) R →+ MvPolynomial (Fin 2 × Fin 2 × Fin 2) R,
    ∀ f g, B f g = heisenbergDoubleBracket R f g :=
  ⟨LinearMap.toAddMonoidHom'.comp (heisenbergDoubleBracket R).toAddMonoidHom, fun _ _ => rfl⟩

/-- The Jacobi identity for `heisenbergDoubleBracket`. -/
theorem bracket_jacobi (f g k : MvPolynomial (Fin 2 × Fin 2 × Fin 2) R) :
    heisenbergDoubleBracket R f (heisenbergDoubleBracket R g k) =
      heisenbergDoubleBracket R (heisenbergDoubleBracket R f g) k +
        heisenbergDoubleBracket R g (heisenbergDoubleBracket R f k) := by
  refine bivectorBracket_jacobi (bivector_swap R)
    (fun x => 4 * x.1.val + 2 * x.2.1.val + x.2.2.val) ?_ (fun x y z _ _ => ?_) f g k
  · rintro ⟨a, i, j⟩ ⟨b, k, l⟩ h
    have := a.isLt; have := i.isLt; have := j.isLt; have := b.isLt; have := k.isLt
    have := l.isLt
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩
  · obtain ⟨B, hB⟩ := exists_biadditive R
    simp only [heisenbergDoubleBracket] at hB
    simp only [← hB]
    refine cyclic_sum (x := fun a i j => X (a, i, j)) (fun f g h => ?_) (fun a i j k l => ?_)
      (fun i j k l => ?_) (fun i j k l => ?_) x.1 x.2.1 x.2.2 y.1 y.2.1 y.2.2 z.1 z.2.1 z.2.2
    · rw [hB, hB, hB, bivectorBracket_mul_right]
    · rw [hB, bivectorBracket_X_X, bivector_same]
    · rw [hB, bivectorBracket_X_X, bivector_mixed]
    · rw [hB, hB, bivectorBracket_swap (bivector_swap R)]

/-- The determinant of each matrix is a Casimir of `heisenbergDoubleBracket`. -/
theorem bracket_det_sub_one (f : MvPolynomial (Fin 2 × Fin 2 × Fin 2) R) (a : Fin 2) :
    heisenbergDoubleBracket R f ((coordMatrix (Fin 2) R a).det - 1) = 0 := by
  refine bivectorBracket_eq_zero_of_X_left (fun y => ?_) f
  obtain ⟨B, hB⟩ := exists_biadditive R
  simp only [heisenbergDoubleBracket] at hB
  rw [map_sub, ← C_1, bivectorBracket_C_right, sub_zero, Matrix.det_fin_two, ← hB]
  refine entry_det (x := fun a i j => X (a, i, j)) (fun f g h => ?_) (fun a i j k l => ?_)
      (fun i j k l => ?_) (fun i j k l => ?_) y.1 y.2.1 y.2.2 a
  · rw [hB, hB, hB, bivectorBracket_mul_right]
  · rw [hB, bivectorBracket_X_X, bivector_same]
  · rw [hB, bivectorBracket_X_X, bivector_mixed]
  · rw [hB, hB, bivectorBracket_swap (bivector_swap R)]

end ComplementaryLemmas.HeisenbergDouble

namespace Matrix.SpecialLinearGroup

open LieAlgebra.SpecialLinear

variable (R : Type*) [CommRing R] [Invertible (2 : R)]

/-- The Poisson structure `SL₂^D` on `O[SL₂] = CoordinateRing Unit R`: `drinfeldBracket`
descended along `(det N − 1)`.
See more: korinman-stated-skein-survey, §4.2, unnumbered (bigon).
Catalogue: qt-def-drinfel-d-poisson-lie-group-structure-on-sl2. -/
def drinfeldBracketSL :
    CoordinateRing Unit R →ₗ[R] CoordinateRing Unit R →ₗ[R] CoordinateRing Unit R :=
  Ideal.Quotient.liftBiderivation (drinfeldBracket R)
    (Set.range fun a => (coordMatrix Unit R a).det - 1)
    (bivectorBracket_mul_left _) (bivectorBracket_mul_right _)
    (by rintro _ ⟨⟨⟩, rfl⟩; exact bivectorBracket_eq_zero_of_X_right fun y =>
      (Aux.drinfeldBracket_det_sub_one R y).1)
    (by rintro _ ⟨⟨⟩, rfl⟩; exact bivectorBracket_eq_zero_of_X_left fun y =>
      (Aux.drinfeldBracket_det_sub_one R y).2)

/-- The Poisson structure `SL₂^STS` on `O[SL₂] = CoordinateRing Unit R`: `stsBracket` descended
along `(det N − 1)`.
See more: korinman-stated-skein-survey, §4.2, unnumbered (once-punctured monogon).
Catalogue: qt-def-semenov-tian-shansky-poisson-structure. -/
def stsBracketSL :
    CoordinateRing Unit R →ₗ[R] CoordinateRing Unit R →ₗ[R] CoordinateRing Unit R :=
  Ideal.Quotient.liftBiderivation (stsBracket R)
    (Set.range fun a => (coordMatrix Unit R a).det - 1)
    (bivectorBracket_mul_left _) (bivectorBracket_mul_right _)
    (by rintro _ ⟨⟨⟩, rfl⟩; exact bivectorBracket_eq_zero_of_X_right fun y =>
      (Aux.stsBracket_det_sub_one R y).1)
    (by rintro _ ⟨⟨⟩, rfl⟩; exact bivectorBracket_eq_zero_of_X_left fun y =>
      (Aux.stsBracket_det_sub_one R y).2)

/-- The Poisson structure of the Heisenberg double on `O[SL₂²] = CoordinateRing (Fin 2) R`:
`heisenbergDoubleBracket` descended along `(det N(0) − 1, det N(1) − 1)`.
See more: korinman-stated-skein-survey, §4.2, unnumbered.
Catalogue: qt-def-heisenberg-double-2. -/
def heisenbergDoubleBracketSL :
    CoordinateRing (Fin 2) R →ₗ[R] CoordinateRing (Fin 2) R →ₗ[R] CoordinateRing (Fin 2) R :=
  Ideal.Quotient.liftBiderivation (heisenbergDoubleBracket R)
    (Set.range fun a => (coordMatrix (Fin 2) R a).det - 1)
    (bivectorBracket_mul_left _) (bivectorBracket_mul_right _)
    (by
      rintro _ ⟨a, rfl⟩ g
      have h := bivectorBracket_swap (ComplementaryLemmas.HeisenbergDouble.bivector_swap R) g
        ((coordMatrix (Fin 2) R a).det - 1)
      exact h.trans (neg_eq_zero.2 (ComplementaryLemmas.HeisenbergDouble.bracket_det_sub_one R g a)))
    (by rintro _ ⟨a, rfl⟩ f; exact ComplementaryLemmas.HeisenbergDouble.bracket_det_sub_one R f a)

/-- `SL₂^D` as a Poisson algebra: `O[SL₂] = CoordinateRing Unit R` with `drinfeldBracketSL`
(alternating and Jacobi because the Sklyanin bivector of `r₊` is, checked on generators).
See more: korinman-stated-skein-survey, §4.2, unnumbered (bigon).
Catalogue: qt-def-drinfel-d-poisson-lie-group-structure-on-sl2. -/
def drinfeldPoissonAlgebra : PoissonAlgebra R (CoordinateRing Unit R) where
  bracket := drinfeldBracketSL R
  bracket_self := Ideal.Quotient.liftBiderivation_self _ _ _ _ _ _
    (bivectorBracket_self (Aux.sklyaninBivector_swap R))
  jacobi := Ideal.Quotient.liftBiderivation_jacobi _ _ _ _ _ _ (Aux.drinfeldBracket_jacobi R)
  leibniz := Ideal.Quotient.liftBiderivation_leibniz _ _ _ _ _ _

/-- `SL₂^STS` as a Poisson algebra: `O[SL₂] = CoordinateRing Unit R` with `stsBracketSL`.
See more: korinman-stated-skein-survey, §4.2, unnumbered (once-punctured monogon).
Catalogue: qt-def-semenov-tian-shansky-poisson-structure. -/
def stsPoissonAlgebra : PoissonAlgebra R (CoordinateRing Unit R) where
  bracket := stsBracketSL R
  bracket_self := Ideal.Quotient.liftBiderivation_self _ _ _ _ _ _
    (bivectorBracket_self (Aux.stsBivector_swap R))
  jacobi := Ideal.Quotient.liftBiderivation_jacobi _ _ _ _ _ _ (Aux.stsBracket_jacobi R)
  leibniz := Ideal.Quotient.liftBiderivation_leibniz _ _ _ _ _ _

/-- The Heisenberg double of `SL₂` as a Poisson algebra: `O[SL₂²] = CoordinateRing (Fin 2) R` with
`heisenbergDoubleBracketSL`.
See more: korinman-stated-skein-survey, §4.2, unnumbered.
Catalogue: qt-def-heisenberg-double-2. -/
def heisenbergDoublePoissonAlgebra : PoissonAlgebra R (CoordinateRing (Fin 2) R) where
  bracket := heisenbergDoubleBracketSL R
  bracket_self := Ideal.Quotient.liftBiderivation_self _ _ _ _ _ _
    (bivectorBracket_self (ComplementaryLemmas.HeisenbergDouble.bivector_swap R))
  jacobi := Ideal.Quotient.liftBiderivation_jacobi _ _ _ _ _ _
    (ComplementaryLemmas.HeisenbergDouble.bracket_jacobi R)
  leibniz := Ideal.Quotient.liftBiderivation_leibniz _ _ _ _ _ _

variable (k : Type*) [Field k]

/-- The symplectic core `SL₂⁰(c) = {g ∈ SL₂⁰ : tr g = c}` of `SL₂^STS` (`SL₂⁰ = {a ≠ 0}`).
See more: korinman-stated-skein-survey, §4.2, unnumbered.
Catalogue: qt-def-symplectic-core. -/
def symplecticCore (c : k) : Set SL(2, k) :=
  {g | g ∈ bruhatBigCell k ∧ Matrix.trace (g : Matrix (Fin 2) (Fin 2) k) = c}

end Matrix.SpecialLinearGroup

namespace ComplementaryLemmas

open Kauffman

variable {R : Type*} [CommRing R] (ω : Rˣ) {B : Type*} [Ring B] [Algebra R B]

/-- The matrix `C⁻¹ M`, for a matrix `M` with rows and columns indexed by the states and the matrix
`C` of the cap relation (`Kauffman.cMatrix`). In the product the state `+` has the index `0` and the
state `-` the index `1`. -/
def cMatrixInvMul (M : Matrix ℤˣ ℤˣ B) : Matrix (Fin 2) (Fin 2) B :=
  ((cMatrix R ω)⁻¹.map (algebraMap R B) * M).submatrix ![1, -1] ![1, -1]

/-- The entries of `C⁻¹ M`. -/
theorem cMatrixInvMul_eq (M : Matrix ℤˣ ℤˣ B) : cMatrixInvMul ω M =
    !![-((ω : R) ^ 5 • M (-1) 1), -((ω : R) ^ 5 • M (-1) (-1));
      (ω : R) • M 1 1, (ω : R) • M 1 (-1)] := by
  have h : (cMatrix R ω)⁻¹ = Matrix.of fun i j : ℤˣ =>
      if i = 1 ∧ j = -1 then -(ω : R) ^ 5 else if i = -1 ∧ j = 1 then (ω : R) else 0 := by
    apply Matrix.inv_eq_right_inv
    ext i j
    rw [Matrix.mul_apply]
    obtain rfl | rfl := Int.units_eq_one_or i <;> obtain rfl | rfl := Int.units_eq_one_or j <;>
      simp [cMatrix, UnitsInt.univ, ← mul_pow]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cMatrixInvMul, h, Matrix.mul_apply, UnitsInt.univ, Algebra.smul_def]

end ComplementaryLemmas

namespace Kauffman

open ArcMarkedSurface

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace H F']
  {F'' : Type*} [TopologicalSpace F''] [ChartedSpace H F'']
  (S : ArcMarkedSurface 𝓝 F) [FiniteDimensional ℝ E]
  [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F] [SecondCountableTopology F]
  [Fact (Module.finrank ℝ E = 2)]
  (o : ManifoldOrientation (𝓝.prod (modelWithCornersEuclideanHalfSpace 1))
    (F × Set.Icc (-1 : ℝ) 1)) (R : Type*)
  [CommRing R] (ω : Rˣ) (S' : ArcMarkedSurface 𝓝 F')
  [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F'] [SecondCountableTopology F']
  (o' : ManifoldOrientation (𝓝.prod (modelWithCornersEuclideanHalfSpace 1))
    (F' × Set.Icc (-1 : ℝ) 1))

/-- The matrix `N = C⁻¹ M(α)` of generators of `O_q[SL₂^STS] = S_A(m₁)`. Here `α` is the corner arc of
`m₁` (both ends on its edge `a`, embedded projection along the corner path, vertical framing) of type
`d`: it runs from `v` with state `i` to `w` with state `j`, with `v <_{o₊} w` and `h(v) < h(w)`, and
`M(α)` is the matrix of the stated arcs `α_{ij}`. The rows of `N` are `-ω⁵ (α₋₊, α₋₋)` and
`ω (α₊₊, α₊₋)` with `ω = A^{1/2}`, so `N = [[-α₋₊, -α₋₋], [α₊₊, α₊₋]]` for `ω = 1`.
See more: korinman-stated-skein-survey, §4.2, unnumbered (once-punctured monogon).
Catalogue: qt-def-semenov-tian-shansky-poisson-structure. -/
def stsMatrix (_h : S.IsPuncturedMonogon 1) {a : S.Edge} (α : S.Tangle)
    (_hα : α.IsCornerArc o a a ∧ α.IsOfLiftType o .d) :
    Matrix (Fin 2) (Fin 2) (StatedSkeinAlgebra S o R ω) :=
  ComplementaryLemmas.cMatrixInvMul ω (arcMatrix o R ω α)

variable {S o R ω S' o'} {eL eR : S.Edge} {eL' eR' : S'.Edge} {π : C(F ⊕ F, F')}
  {B : ArcMarkedSurface 𝓝 F''} [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F'']
  [SecondCountableTopology F'']
  {oB : ManifoldOrientation (𝓝.prod (modelWithCornersEuclideanHalfSpace 1))
    (F'' × Set.Icc (-1 : ℝ) 1)} {bL bR : B.Edge}

end Kauffman

namespace StarProduct

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- A gauge equivalence `(A⟦ħ⟧, ⋆) ≅ (A⟦ħ⟧, ⋆')`: `T = Σ ħⁿ Tₙ`, `T₀ = id`,
`T(a ⋆ b) = T a ⋆' T b`.
See more: korinman-stated-skein-survey, §4.1, unnumbered.
Catalogue: qt-def-gauge-equivalence. -/
structure GaugeEquivalence (D D' : StarProduct k A) where
  /-- The coefficient `Tₙ` of `ħⁿ`. -/
  coeff : ℕ → A →ₗ[k] A
  /-- `T` reduces to the identity modulo `ħ`: `T₀ = id`. -/
  coeff_zero : coeff 0 = LinearMap.id
  /-- `T(a ⋆ b) = T a ⋆' T b`, coefficient of `ħⁿ`, for constants `a, b`. -/
  map_mul (n : ℕ) (a b : A) : ∑ p ∈ antidiagonal n, coeff p.1 (D.coeff p.2 a b) =
    ∑ x ∈ antidiagonal n, ∑ y ∈ antidiagonal x.2, D'.coeff x.1 (coeff y.1 a) (coeff y.2 b)

end StarProduct
