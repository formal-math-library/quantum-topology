/-
Proof of Baxter's relations in category O.
-/
import Canon.GarsideBaxter.CategoryO.Proofs.Simples
import Canon.GarsideBaxter.CategoryO.Proofs.Prefundamental
import Canon.Lemmas.GarsideBaxter.Baxter.Assembly
import Canon.QuantumGroup.BaxterRelations.Statements

/-!
# Baxter's relations

## Main results

* `QuantumGroup.QuantumAffine.baxterRelations_proved`.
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

Route: Frenkel–Hernandez's, by injectivity of `χ_q`
(`GarsideBaxter.QChar.qCharacterHom_injective`, with finite multiplicities, so that multiplicities
are recovered in `GarsideBaxter.Baxter.compositionMultiplicity_eq_sum`, and these are the
coefficients of `QuantumGroup.QuantumAffine.Borel.grothendieckClass`). For their formula for
`χ_q(L^+_{i,a})` and its corollary on `Y_{i,a}`: `χ_q(L^+_{i,a}) = [Ψ_{i,a}] χ_i`
(`GarsideBaxter.Borel.qCharacter_prefundamental_proved`), so enough prefundamental factors clear
every denominator (`GarsideBaxter.Baxter.qCharacter_baxter`). For their example of
one-dimensional modules: `GarsideBaxter.Baxter.finrank_eq_one_of_constant` and
`GarsideBaxter.Baxter.qCharacter_of_finrank_eq_one`. The q-character of a restriction is
`GarsideBaxter.Baxter.qCharacter_restrict`, multiplicativity is
`GarsideBaxter.QChar.qCharacter_of_isTensorProduct`, tensor products come from the coproduct of
the Borel algebra (`GarsideBaxter.Baxter.exists_isTensorProduct_categoryO`) and the simple
objects from `GarsideBaxter.Borel.simples_of_categoryO_proved`.

Catalogue: qt-thm-w-baxter-tq-relations-in-the-grothendieck-ring-of -/
theorem baxterRelations_proved {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)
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
          ((qCharacter C q V).coeff m).toNat • grothendieckClass C q (T m) := by
  obtain ⟨hexist, huniq, hsimples⟩ :=
    GarsideBaxter.Borel.simples_of_categoryO_proved C q hfin hsimple hcoprime hq
  refine ⟨fun Ψ hΨ => ?_, fun L hL hs => ?_,
    fun n M hM => GarsideBaxter.Baxter.exists_isTensorProduct_categoryO hfin hsimple hq n M hM,
    fun M N T T' hM hN hT hT' => funext fun Φ =>
      GarsideBaxter.Baxter.compositionMultiplicity_tensor_comm hfin hsimple hq hM hN hT hT' Φ,
    fun y M hM => GarsideBaxter.Baxter.finrank_eq_one_of_constant hfin hsimple hq hM,
    fun y z M N T hM hN hT => (GarsideBaxter.Baxter.isSimpleOfLWeight_weightCharacter_add hfin
      hsimple hq y z hM hN (GarsideBaxter.Baxter.finrank_eq_one_of_constant hfin hsimple hq hM)
      (GarsideBaxter.Baxter.finrank_eq_one_of_constant hfin hsimple hq hN) hT).2,
    fun V => GarsideBaxter.Baxter.isCategoryO_restrict V,
    fun V S N hS hN L hL one hone lhs T₀ hlhs hT₀ rhs T hrhs => funext fun Φ =>
      (GarsideBaxter.Baxter.compositionMultiplicity_baxter hfin hsimple hq
        (fun i a M hM hM' => ?_) V S N hS hN L hL one hone lhs T₀ hlhs hT₀ rhs T hrhs Φ).trans
        (by simp [grothendieckClass, Finset.sum_apply])⟩
  · obtain ⟨L, hLO, hL⟩ := hexist Ψ hΨ
    exact ⟨L, hLO, hL, fun L' hL' => huniq Ψ L' L hL' hL⟩
  · obtain ⟨Ψ, hΨ, -⟩ := hsimples L hL hs
    exact ⟨Ψ, hΨ⟩
  · obtain ⟨-, -, h⟩ :=
      GarsideBaxter.Borel.qCharacter_prefundamental_proved C q hfin hsimple hcoprime hq i a
    obtain ⟨-, hchar, hindep, -⟩ := h M hM hM'
    exact ⟨hchar, hindep⟩

end QuantumAffine

end QuantumGroup
