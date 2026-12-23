import Canon.Other.Proofs.Lemmas.Skein.PretzelTwoThree.Reduction
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.ArcDegree
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.PolynomialAlgebra

/-!
# Finiteness from relations between elements of the skein algebra of the disc

Let a semilinear map from the skein algebra of the twice-punctured disc span a module over a local
ring, the right loop acting as a scalar `x`. Then polynomials in the left and outer loops map onto
the module, and relations whose terms meet the two arcs as the relation curves of the
`(-2, 3, 2n + 1)` pretzel knot do, with the classical values of the two trace equations, make the
module finitely generated.

## Main definitions

* `Canon.PretzelTwoThree.arcSpan`
* `Canon.PretzelTwoThree.loopPolynomial`

## Main results

* `Canon.PretzelTwoThree.loopPolynomial_mem_levelSubmodule`
* `Canon.PretzelTwoThree.finite_of_arc_relations`
-/

noncomputable section

open Canon.Skein Canon.Skein.TwicePuncturedDisc Canon.Polynomial
open Polynomial (C X)
open scoped Polynomial

namespace Canon.PretzelTwoThree

variable {R₀ : Type*} [CommRing R₀] {A : R₀ˣ} {R : Type*} [CommRing R] [Algebra R₀ R]

variable (A) in
/-- The span of the loop monomials that the arc bound allows a link meeting the ray `k₂` times and
the segment `k₀` times. -/
def arcSpan (k₂ k₀ : ℕ) : Submodule R₀ (SkeinAlgebra orientation R₀ A) :=
  Submodule.span R₀ (loopMonomial R₀ A ''
    {m | m 0 + m 2 ≤ k₂ ∧ m 0 + m 2 ≡ k₂ [MOD 2] ∧ m 0 + m 1 ≤ k₀})

/-- The left and outer loops as minus the two variables, the right loop as the scalar `x`. -/
def loopPolynomial (x : R) : MvPolynomial (Fin 3) R₀ →ₐ[R₀] R[X][X] :=
  MvPolynomial.aeval (![-C (X : R[X]), C (C x), -X] : Fin 3 → R[X][X])

theorem loopPolynomial_monomial (x : R) (m : Fin 3 → ℕ) (r : R₀) :
    loopPolynomial x (MvPolynomial.C r * MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 *
        MvPolynomial.X 2 ^ m 2) =
      (algebraMap R₀ R r * (-1) ^ (m 0 + m 2) * x ^ m 1) • monomialPair R (m 0) (m 2) := by
  simp only [loopPolynomial, map_mul, map_pow, MvPolynomial.algHom_C, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [monomialPair, Algebra.smul_def, IsScalarTower.algebraMap_apply R₀ R R[X][X],
    show algebraMap R R[X][X] = (C : R[X] →+* R[X][X]).comp C from rfl]
  simp only [RingHom.comp_apply, map_mul, map_pow, map_neg, map_one]
  ring

section Algebra

variable (e : MvPolynomial (Fin 3) R₀ ≃ₐ[R₀] SkeinAlgebra orientation R₀ A)
  (he₀ : e (MvPolynomial.X 0) = SkeinAlgebra.mk orientation R₀ A loopLeft.flatLift)
  (he₁ : e (MvPolynomial.X 1) = SkeinAlgebra.mk orientation R₀ A loopRight.flatLift)
  (he₂ : e (MvPolynomial.X 2) = SkeinAlgebra.mk orientation R₀ A loopOuter.flatLift)

include he₀ he₁ he₂

theorem symm_loopMonomial (m : Fin 3 → ℕ) :
    e.symm (loopMonomial R₀ A m) =
      MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 * MvPolynomial.X 2 ^ m 2 := by
  rw [AlgEquiv.symm_apply_eq, map_mul, map_mul, map_pow, map_pow, map_pow, he₀, he₁, he₂]
  rfl

theorem symm_loopMonomial_smul (m : Fin 3 → ℕ) (r : R₀) :
    e.symm (r • loopMonomial R₀ A m) = MvPolynomial.C r * MvPolynomial.X 0 ^ m 0 *
      MvPolynomial.X 1 ^ m 1 * MvPolynomial.X 2 ^ m 2 := by
  rw [map_smul, symm_loopMonomial e he₀ he₁ he₂, MvPolynomial.smul_eq_C_mul]
  ring

/-- What meets the segment less often than the ray has at most the level of its meetings with the
ray. -/
theorem loopPolynomial_mem_levelSubmodule {k₂ k₀ : ℕ} (hk : k₀ < k₂) (x : R)
    {F : SkeinAlgebra orientation R₀ A} (hF : F ∈ arcSpan A k₂ k₀) :
    loopPolynomial x (e.symm F) ∈ levelSubmodule level R k₂ := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨m, ⟨h₂, hpar, h₀⟩, rfl⟩ := hF
    rw [symm_loopMonomial e he₀ he₁ he₂]
    have h := loopPolynomial_monomial x m (1 : R₀)
    rw [map_one, map_one, one_mul, one_mul] at h
    rw [h]
    refine Submodule.smul_mem _ _ (monomialPair_mem ?_)
    simp only [level]
    split_ifs with h0
    · rw [h0, add_zero, Nat.ModEq] at hpar
      omega
    · exact h₂
  | zero => simp
  | add F G _ _ hF hG => simpa using add_mem hF hG
  | smul r F _ hF =>
    rw [map_smul, map_smul, ← algebraMap_smul R r]
    exact Submodule.smul_mem _ _ hF

variable {M : Type*} [AddCommGroup M] [Module R M]
  (θ₀ : SkeinAlgebra orientation R₀ A →ₛₗ[algebraMap R₀ R] M) {x : R}

omit he₀ he₂ in
/-- The map of the polynomials in two variables through which the map of the skein algebra
factors. -/
theorem exists_linearMap_loopPolynomial
    (hx : ∀ F, θ₀ (SkeinAlgebra.mk orientation R₀ A loopRight.flatLift * F) = x • θ₀ F) :
    ∃ θ : R[X][X] →ₗ[R] M, ∀ F, θ (loopPolynomial x (e.symm F)) = θ₀ F := by
  let v : ℕ → ℕ → M := fun a b =>
    ((-1 : R) ^ (a + b)) • θ₀ (e (MvPolynomial.X 0 ^ a * MvPolynomial.X 2 ^ b))
  let θ : R[X][X] →ₗ[R] M := Polynomial.lsum fun b => Polynomial.lsum fun a =>
    LinearMap.toSpanSingleton R M (v a b)
  have hθ : ∀ a b, θ (monomialPair R a b) = v a b := fun a b => by
    rw [monomialPair, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.lsum_apply]
    simp [Polynomial.sum_monomial_index, Polynomial.X_pow_eq_monomial]
  have hpow : ∀ c F, θ₀ (e (MvPolynomial.X 1 ^ c) * F) = x ^ c • θ₀ F := by
    intro c
    induction c with
    | zero => simp
    | succ c ih =>
      intro F
      rw [pow_succ', map_mul e, mul_assoc, he₁, hx, ih, smul_smul, ← pow_succ']
  refine ⟨θ, fun F => ?_⟩
  obtain ⟨p, rfl⟩ := e.surjective F
  rw [e.symm_apply_apply]
  induction p using MvPolynomial.induction_on' with
  | monomial m r =>
    have hm : MvPolynomial.monomial m r = MvPolynomial.C r * MvPolynomial.X 0 ^ m 0 *
        MvPolynomial.X 1 ^ m 1 * MvPolynomial.X 2 ^ m 2 := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
        Fin.prod_univ_three]
      ring
    rw [hm, loopPolynomial_monomial, map_smul, hθ]
    have hc : MvPolynomial.C r * MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 *
        MvPolynomial.X 2 ^ m 2 = r • (MvPolynomial.X (R := R₀) (1 : Fin 3) ^ m 1 *
          (MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 2 ^ m 2)) := by
      rw [MvPolynomial.smul_eq_C_mul]
      ring
    rw [hc, map_smul, map_mul e, θ₀.map_smulₛₗ, hpow, smul_smul, smul_smul]
    congr 1
    have h : ((-1 : R) ^ (m 0 + m 2)) * (-1) ^ (m 0 + m 2) = 1 := by rw [← mul_pow]; simp
    linear_combination algebraMap R₀ R r * x ^ m 1 * h
  | add p q hp hq => simp [hp, hq]

/-- For `n ≥ 3` a module over a local ring, spanned by the image of the skein algebra of the disc
with the right loop acting as a scalar, is finitely generated if, beside all monomials in the left
and outer loops, the curves of the two trace equations give relations within the arc bounds. -/
theorem finite_of_arc_relations [IsLocalRing R] {L : Type*} [Field L] [Algebra R L]
    (hL : Function.Surjective (algebraMap R L)) (φ : R₀ →+* ℂ) (c : ℂ →+* L)
    (hc : (algebraMap R L).comp (algebraMap R₀ R) = c.comp φ)
    (hx : ∀ F, θ₀ (SkeinAlgebra.mk orientation R₀ A loopRight.flatLift * F) = x • θ₀ F)
    (hspan : Submodule.span R (Set.range θ₀) = ⊤) {n : ℕ} (hn : 3 ≤ n)
    (hP : ∀ a b, ∃ F ∈ arcSpan A (a + b + 3) (a + 2), ∃ u : R₀, φ u = 1 ∧
      θ₀ F = x • θ₀ (u • loopMonomial R₀ A ![a, 0, b]) ∧
      MvPolynomial.map φ (e.symm F) = MvPolynomial.X 0 ^ a * MvPolynomial.X 2 ^ b *
        (MvPolynomial.X 1 +
          surfacePoly (-MvPolynomial.X 1) (-MvPolynomial.X 0) (-MvPolynomial.X 2)))
    (hQ : ∀ a b, ∃ F ∈ arcSpan A (a + b + (n - 1)) (a + (n - 3)),
      ∃ G ∈ arcSpan A (a + b + n) (a + (n - 1)), ∃ G' ∈ arcSpan A (a + b + n) (a + (n - 2)),
      ∃ u v : R₀, φ u = -1 ∧ φ v = -1 ∧ θ₀ F = x • θ₀ (u • G) + θ₀ (v • G') ∧
      MvPolynomial.map φ (e.symm F) + MvPolynomial.X 1 * MvPolynomial.map φ (e.symm G) +
          MvPolynomial.map φ (e.symm G') =
        MvPolynomial.X 0 ^ a * MvPolynomial.X 2 ^ b *
          relationPoly (n : ℤ) (-MvPolynomial.X 1) (-MvPolynomial.X 0) (-MvPolynomial.X 2)) :
    Module.Finite R M := by
  obtain ⟨θ, hθ⟩ := exists_linearMap_loopPolynomial e he₁ θ₀ hx
  have hsurj : Function.Surjective θ := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨F, rfl⟩
    exact ⟨_, hθ F⟩
  set xL : L := algebraMap R L x with hxL
  let π : R[X][X] →+* L[X][X] := Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap R L))
  let ψ : MvPolynomial (Fin 3) ℂ →+* L[X][X] :=
    MvPolynomial.eval₂Hom (((C : L[X] →+* L[X][X]).comp C).comp c)
      (![-C (X : L[X]), C (C xL), -X] : Fin 3 → L[X][X])
  have hres : ∀ F, π (loopPolynomial x (e.symm F)) = ψ (MvPolynomial.map φ (e.symm F)) := by
    intro F
    generalize e.symm F = p
    induction p using MvPolynomial.induction_on with
    | C r =>
      simp only [loopPolynomial, MvPolynomial.algHom_C, MvPolynomial.map_C, ψ,
        MvPolynomial.eval₂Hom_C, π, RingHom.comp_apply]
      rw [← RingHom.comp_apply c φ, ← hc, IsScalarTower.algebraMap_apply R₀ R R[X][X],
        show algebraMap R R[X][X] = (C : R[X] →+* R[X][X]).comp C from rfl]
      simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, map_mul, hp, MvPolynomial.map_X]
      congr 1
      simp only [loopPolynomial, MvPolynomial.aeval_X, ψ, MvPolynomial.eval₂Hom_X']
      fin_cases i <;> simp [π, hxL]
  have hsm : ∀ (r : R) (p : R[X][X]), π (r • p) = C (C (algebraMap R L r)) * π p := fun r p => by
    rw [Algebra.smul_def, map_mul]
    simp [π]
  have hu : ∀ (u : R₀) (F : SkeinAlgebra orientation R₀ A),
      π (loopPolynomial x (e.symm (u • F))) = C (C (c (φ u))) * π (loopPolynomial x (e.symm F)) :=
    fun u F => by
      rw [map_smul, map_smul, ← algebraMap_smul R u, hsm, ← RingHom.comp_apply (algebraMap R L) _,
        hc, RingHom.comp_apply]
  have hsign : ∀ a b, ((-1 : L[X][X]) ^ (a + b)) * ((-C (X : L[X])) ^ a * (-X) ^ b) =
      monomialPair L a b := fun a b => by
    rw [pow_add, mul_mul_mul_comm, ← mul_pow, ← mul_pow, monomialPair, map_pow,
      show (-1 : L[X][X]) * -C (X : L[X]) = C X by ring, show (-1 : L[X][X]) * -X = X by ring]
  refine finite_of_relation_lifts hL θ hsurj hn (-xL) (fun a b => ?_) fun a b => ?_
  · obtain ⟨F, hF, u, hφu, hrel, hval⟩ := hP a b
    refine ⟨((-1 : R) ^ (a + b)) • (loopPolynomial x (e.symm F) -
      x • loopPolynomial x (e.symm (u • loopMonomial R₀ A ![a, 0, b]))), ?_, ?_, ?_⟩
    · refine Submodule.smul_mem _ _ (sub_mem ?_ (Submodule.smul_mem _ _ ?_))
      · exact loopPolynomial_mem_levelSubmodule e he₀ he₁ he₂ (by omega) x hF
      · have h := loopPolynomial_monomial x ![a, 0, b] u
        rw [symm_loopMonomial_smul e he₀ he₁ he₂, h]
        refine Submodule.smul_mem _ _ (monomialPair_mem ?_)
        simp only [level, Matrix.cons_val_zero, Matrix.cons_val]
        rcases b with - | b <;> simp
    · rw [map_smul, map_sub, map_smul, hθ, hθ, hrel, sub_self, smul_zero]
    · change π _ = _
      rw [hsm, map_sub, hsm, hu, hφu, hres, hres, hval, symm_loopMonomial e he₀ he₁ he₂,
        map_mul ψ, map_add ψ, map_surfacePoly ψ]
      simp [ψ, ← hsign, hxL]
      ring
  · obtain ⟨F, hF, G, hG, G', hG', u, v, hφu, hφv, hrel, hval⟩ := hQ a b
    refine ⟨((-1 : R) ^ (a + b)) • (loopPolynomial x (e.symm F) -
      (x • loopPolynomial x (e.symm (u • G)) + loopPolynomial x (e.symm (v • G')))), ?_, ?_, ?_⟩
    · have hmem : ∀ {k₂ k₀ : ℕ} {H}, k₀ < k₂ → k₂ ≤ a + b + n → H ∈ arcSpan A k₂ k₀ →
          loopPolynomial x (e.symm H) ∈ levelSubmodule level R (a + b + n) := fun h₀ h hH =>
        levelSubmodule_mono h (loopPolynomial_mem_levelSubmodule e he₀ he₁ he₂ h₀ x hH)
      refine Submodule.smul_mem _ _ (sub_mem (hmem (by omega) (by omega) hF)
        (add_mem (Submodule.smul_mem _ _ ?_) ?_))
      · exact hmem (by omega) le_rfl (Submodule.smul_mem _ u hG)
      · exact hmem (by omega) le_rfl (Submodule.smul_mem _ v hG')
    · rw [map_smul, map_sub, map_add, map_smul, hθ, hθ, hθ, hrel, sub_self, smul_zero]
    · change π _ = _
      have hv := congrArg ψ hval
      rw [map_add, map_add, map_mul, map_mul, map_relationPoly ψ] at hv
      rw [hsm, map_sub, map_add, hsm, hu, hu, hφu, hφv, hres, hres, hres]
      simp [ψ, hxL] at hv ⊢
      rw [← hsign]
      linear_combination ((-1 : L[X][X]) ^ (a + b)) * hv

end Algebra

end Canon.PretzelTwoThree
