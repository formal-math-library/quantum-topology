/-
Baxter's TQ relations in the Grothendieck ring of category O.
-/
import Canon.QuantumGroup.QuantumAffineBorelClasses
import Canon.QuantumGroup.QuantumAffineQCharacter
import Mathlib.GroupTheory.OrderOfElement

/-!
# Baxter's relations

The q-character of a finite-dimensional module gives a relation between its class and those of
positive prefundamental representations in the Grothendieck ring of category `O`.
-/

namespace QuantumGroup

namespace QuantumAffine

open scoped ModuleCat

open Borel in
/-- **Baxter's relations (Frenkel–Hernandez).** Let `C` be the Cartan datum of a simple Lie
algebra, with coprime symmetrisers, and `q` not a root of unity.  In category `O` of modules over
the Borel algebra the simple objects are the `L(Ψ)`, `Ψ` rational; finite tensor products exist
and do not depend on the order as far as classes go; `[λ]` is one-dimensional, with
`[λ][μ] = [λ + μ]`; and a type 1 module `V` of finite dimension restricts to an object.  For such
`V` with q-character `∑ c_m m`, `m = ∏ Y_{i,a}^{u_{i,a}(m)}`, a set `S` of the pairs `(i, a)` that
occur and `N ≥ |u_{i,a}(m)|`, the class
`[V] ∏_S [L^+_{i,a/q_i}]^N [L^+_{i,a q_i}]^N` is
`∑_m c_m ∏_S [ω_i]^{u_{i,a}(m)} [L^+_{i,a/q_i}]^(N + u_{i,a}(m)) [L^+_{i,a q_i}]^(N - u_{i,a}(m))`.
The products are tensor products in any order, the equation is one of classes in `K_0(O)`, and
`∏ [ω_i]^{u_{i,a}}` is the class of the one weight `∑ u_{i,a} ω_i`.

Catalogue: qt-thm-w-baxter-tq-relations-in-the-grothendieck-ring-of
First proved or stated (we believe): Frenkel–Hernandez (2013), Baxter's Relations and Spectra of Quantum Integrable Models [Baxter relations]; Hernandez–Jimbo (2011), Asymptotic representations and Drinfeld rational fractions [classification of simple modules]. -/
theorem baxterRelations {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)
    (hfin : C.IsFiniteType) (hsimple : C.IsIndecomposable)
    (hcoprime : Finset.univ.gcd C.d = 1) (hq : ¬ IsOfFinOrder q) :
    (∀ Ψ : I → PowerSeries ℂ, IsRationalLWeight Ψ →
      ∃ L : ModuleCat.{0} (borel C q), IsCategoryO C q L ∧ IsSimpleOfLWeight C q L Ψ ∧
        ∀ L' : ModuleCat.{0} (borel C q), IsSimpleOfLWeight C q L' Ψ →
          Nonempty (L' ≃ₗ[borel C q] L)) ∧
    (∀ L : ModuleCat.{0} (borel C q), IsCategoryO C q L → IsSimpleModule (borel C q) L →
      ∃ Ψ, IsRationalLWeight Ψ ∧ IsSimpleOfLWeight C q L Ψ) ∧
    (∀ (n : ℕ) (M : Fin n → ModuleCat.{0} (borel C q)), (∀ r, IsCategoryO C q (M r)) →
      ∃ T, Borel.IsTensorProduct C q M T ∧ IsCategoryO C q T) ∧
    (∀ M N T T' : ModuleCat.{0} (borel C q), IsCategoryO C q M → IsCategoryO C q N →
      Borel.IsTensorProduct C q ![M, N] T → Borel.IsTensorProduct C q ![N, M] T' →
        grothendieckClass C q T = grothendieckClass C q T') ∧
    (∀ (y : I → ℤ) (M : ModuleCat.{0} (borel C q)),
      IsSimpleOfLWeight C q M (constantLWeight (weightCharacter C q y)) →
        Module.finrank ℂ M = 1) ∧
    (∀ (y z : I → ℤ) (M N T : ModuleCat.{0} (borel C q)),
      IsSimpleOfLWeight C q M (constantLWeight (weightCharacter C q y)) →
      IsSimpleOfLWeight C q N (constantLWeight (weightCharacter C q z)) →
      Borel.IsTensorProduct C q ![M, N] T →
        IsSimpleOfLWeight C q T (constantLWeight (weightCharacter C q (y + z)))) ∧
    (∀ V : TypeOneModule C q, IsCategoryO C q (Borel.restrict C q V)) ∧
    ∀ (V : TypeOneModule C q) (S : Finset (I × ℂˣ)) (N : ℕ),
      (∀ x, x ∈ S ↔ ∃ m, (qCharacter C q V).coeff m ≠ 0 ∧ m x ≠ 0) →
      (∀ m x, (qCharacter C q V).coeff m ≠ 0 → |m x| ≤ N) →
      ∀ L : I → ℂˣ → ModuleCat.{0} (borel C q),
        (∀ i a, IsSimpleOfLWeight C q (L i a) (prefundamentalLWeight i a 1)) →
      ∀ one : (I → ℤ) → ModuleCat.{0} (borel C q),
        (∀ y, IsSimpleOfLWeight C q (one y) (constantLWeight (weightCharacter C q y))) →
      ∀ (lhs : List (ModuleCat.{0} (borel C q))) (T₀ : ModuleCat.{0} (borel C q)),
        lhs.Perm (Borel.restrict C q V :: S.toList.flatMap fun x =>
          List.replicate N (L x.1 (x.2 * (q ^ C.d x.1)⁻¹)) ++
            List.replicate N (L x.1 (x.2 * q ^ C.d x.1))) →
        Borel.IsTensorProduct C q lhs.get T₀ →
      ∀ (rhs : (I × ℂˣ →₀ ℤ) → List (ModuleCat.{0} (borel C q)))
        (T : (I × ℂˣ →₀ ℤ) → ModuleCat.{0} (borel C q)),
        (∀ m, (qCharacter C q V).coeff m ≠ 0 →
          (rhs m).Perm (one (fun i => ∑ x ∈ S, if x.1 = i then m x else 0) ::
            S.toList.flatMap fun x =>
              List.replicate ((N : ℤ) + m x).toNat (L x.1 (x.2 * (q ^ C.d x.1)⁻¹)) ++
                List.replicate ((N : ℤ) - m x).toNat (L x.1 (x.2 * q ^ C.d x.1))) ∧
          Borel.IsTensorProduct C q (rhs m).get (T m)) →
      grothendieckClass C q T₀ =
        ∑ m ∈ (qCharacter C q V).coeff.support,
          ((qCharacter C q V).coeff m).toNat • grothendieckClass C q (T m) :=
  sorry

end QuantumAffine

end QuantumGroup
