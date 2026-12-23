import Canon.Anyon.Basic
import Canon.Lemmas.FSymbol.Braided
import Canon.Lemmas.FSymbol.Normalized
import Canon.Lemmas.FusionMat.Braiding
import Canon.Lemmas.Links3.FusionCategory.FSymbolSystem
import Canon.Published3.FusionCategory.FSymbolBraiding
import Canon.Published3.FusionCategory.FSymbolsOfBases
import Canon.Published3.FusionCategory.RSymbols.Sanity

/-!
# Tests for braidings of a system of F-symbols

* Every braided fusion category in splitting bases has such a braiding, with its own R-symbols.
* Over the complex numbers the R-symbols satisfy `Anyon.Hexagon`.
* For the group of order two the square of the R-symbol of two particles is the F-symbol of three.
* The R-symbols of the Fibonacci particle are an example.
-/

namespace Published3.FSymbolBraidingSanity

universe w v u uS

open CategoryTheory MonoidalCategory

/-- The R-symbols of a braided fusion category in splitting bases are a braiding of the system of
its F-symbols. -/
theorem exists_braiding {k : Type w} [CommRing k] [Nontrivial k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [BraidedCategory C] {S : Type uS} [Fintype S] [DecidableEq S] {N : S → S → S → Prop}
    [∀ a b c, Decidable (N a b c)] {vacuum : S} (B : SplittingBases k C N vacuum)
    (hB : ∀ a, ∃ b, Nonempty (ExactPairing (B.X a) (B.X b))) :
    ∃ β : (B.fSymbolSystem hB).Braiding, B.HasRSymbols β.R :=
  ⟨{ R := B.rSymbol
     RInv := B.rSymbolInv
     N_comm := fun _ _ _ => B.symmFusion
     R_support := fun _ _ _ h => by_contra fun hN => h (B.rSymbol_eq_zero hN)
     RInv_support := fun _ _ _ h => by_contra fun hN => h (B.rSymbolInv_eq_zero hN)
     R_mul_RInv := fun _ _ _ => B.rSymbol_mul_rSymbolInv
     hexagon := B.rSymbol_hexagon
     hexagon_clockwise := B.rSymbolInv_hexagon }, B.v_braiding⟩

section Field

variable {k : Type v} [Field k] {S : Type u} [Fintype S] [DecidableEq S] {T : FSymbolSystem k S}

/-- The clockwise exchanges are a braiding again. -/
theorem exists_clockwise (β : T.Braiding) : ∃ β' : T.Braiding, β'.R = β.RInv ∧ β'.RInv = β.R :=
  ⟨{ R := β.RInv
     RInv := β.R
     N_comm := β.N_comm
     R_support := β.RInv_support
     RInv_support := β.R_support
     R_mul_RInv := fun a b c h => by rw [mul_comm, β.R_mul_RInv b a c (β.N_comm a b c h)]
     hexagon := β.hexagon_clockwise
     hexagon_clockwise := β.hexagon }, rfl, rfl⟩

/-- The exchange with the vacuum has the R-symbol `1`. -/
theorem R_vacuum (β : T.Braiding) (a : S) : β.R T.vacuum a a = 1 ∧ β.R a T.vacuum a = 1 := by
  obtain ⟨hs, hp, hi, hn, hl, hr⟩ := T.coherent
  have key : ∀ R : S → S → S → k, (∀ a b c d e f,
      ∑ g, T.F a b c d e g * R a g d * T.F b c a d g f = R a b e * T.F b a c d e f * R a c f) →
      R a T.vacuum a ≠ 0 → R a T.vacuum a = 1 := by
    intro R hR h0
    have h := hR a T.vacuum T.vacuum a a a
    rw [Finset.sum_eq_single T.vacuum] at h
    · rw [hn _ _ _ ((hr a a).2 rfl), hn.left_unit hp hs hi hl ((hl a a).2 rfl),
        hn.left_unit hp hs hi hl ((hr a a).2 rfl), one_mul, mul_one] at h
      exact (mul_eq_left₀ h0).1 h.symm
    · intro g _ hg
      rw [hs.eq_zero fun h' => hg ((hl _ _).1 h'.2.2.1).symm, zero_mul, zero_mul]
    · exact fun h' => absurd (Finset.mem_univ _) h'
  have h1 := β.R_mul_RInv a T.vacuum a ((hr a a).2 rfl)
  have h2 := β.R_mul_RInv T.vacuum a a ((hl a a).2 rfl)
  refine ⟨?_, key β.R β.hexagon (left_ne_zero_of_mul_eq_one h1)⟩
  rwa [key β.RInv β.hexagon_clockwise (right_ne_zero_of_mul_eq_one h2), mul_one] at h2

/-- With the fusion rules of the group of order two, the F-symbol of three non-trivial particles is
the square of the R-symbol of two of them. So `±1` and `±i` are the only R-symbols. -/
theorem R_sq (T : FSymbolSystem k (Fin 2)) (β : T.Braiding) (h0 : T.vacuum = 0)
    (hN : ∀ a b c, T.N a b c ↔ c = a + b) :
    β.R 1 1 0 ^ 2 = T.F 1 1 1 1 0 0 ∧ β.R 1 1 0 ^ 4 = 1 := by
  obtain ⟨hs, hp, hi, hn, hl, hr⟩ := T.coherent
  have h1 : ∀ a b c, T.N a b c → T.F T.vacuum a b c a c = 1 := fun a b c h =>
    hn.left_unit hp hs hi hl h
  have h2 : ∀ a b c, T.N a b c → T.F a b T.vacuum c c b = 1 := fun a b c h =>
    hn.right_unit hp hs hi hr h
  have hF : T.F 1 1 1 1 0 1 = 0 := hs.eq_zero fun h => absurd ((hN _ _ _).1 h.2.2.1) (by decide)
  have hR := (R_vacuum β 1).2
  rw [h0] at h1 h2 hR
  have hpent := T.pentagon 1 1 1 1 0 0 1 0 1
  have hhex := β.hexagon 1 1 1 1 0 0
  have h3 : T.F 1 0 1 0 1 1 = 1 := by
    have := hn 1 1 0 ((hN _ _ _).2 (by decide))
    rwa [h0] at this
  rw [Fin.sum_univ_two, h1 1 1 0 ((hN _ _ _).2 (by decide)),
    h2 1 1 0 ((hN _ _ _).2 (by decide)), hF, h3] at hpent
  rw [Fin.sum_univ_two, hR, hF] at hhex
  have hsq : T.F 1 1 1 1 0 0 * T.F 1 1 1 1 0 0 = 1 := by linear_combination -hpent
  have hR2 : β.R 1 1 0 ^ 2 = T.F 1 1 1 1 0 0 := by
    linear_combination (β.R 1 1 0 ^ 2 - T.F 1 1 1 1 0 0) * -hsq - T.F 1 1 1 1 0 0 * hhex
  exact ⟨hR2, by linear_combination (β.R 1 1 0 ^ 2 + T.F 1 1 1 1 0 0) * hR2 + hsq⟩

end Field

/-- Over the complex numbers the R-symbols satisfy the hexagon equations of `Anyon.Hexagon`. -/
theorem anyonHexagon {S : Type u} [Fintype S] [DecidableEq S] {T : FSymbolSystem ℂ S}
    (β : T.Braiding) : Anyon.Hexagon T.N T.F β.R := by
  have key : ∀ R : S → S → S → ℂ, (∀ a b c d e f,
      ∑ g, T.F a b c d e g * R a g d * T.F b c a d g f = R a b e * T.F b a c d e f * R a c f) →
      ∀ x y z u p q : S, R x z q * T.F y x z u p q * R x y p =
        ∑ r : S, if T.N y z r ∧ T.N x r u then
          T.F y z x u r q * R x r u * T.F x y z u p r else 0 := by
    intro R hR x y z u p q
    rw [show R x z q * T.F y x z u p q * R x y p = R x y p * T.F y x z u p q * R x z q by ring,
      ← hR x y z u p q]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with h
    · ring
    · rw [T.coherent.1.eq_zero fun h' => h ⟨h'.2.2.1, h'.2.2.2⟩, zero_mul, zero_mul]
  have hinv : ∀ a b c, T.N a b c → (β.R a b c)⁻¹ = β.RInv b a c := fun a b c h =>
    inv_eq_of_mul_eq_one_right (β.R_mul_RInv a b c h)
  refine ⟨fun a b c h => ⟨β.N_comm a b c h, left_ne_zero_of_mul_eq_one (β.R_mul_RInv a b c h)⟩,
    fun x y z u p q _ _ _ _ => key β.R β.hexagon x y z u p q, fun x y z u p q h1 _ h3 _ => ?_⟩
  rw [hinv z x q h3, hinv y x p (β.N_comm x y p h1), key β.RInv β.hexagon_clockwise]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs with h
  · rw [hinv r x u (β.N_comm x r u h.2)]
  · rfl

open FSymbol.Fibonacci in
/-- The Fibonacci particle: for `ζ = e^{πi/5}` the exchange of two of them has the R-symbol `ζ⁶`
when their total charge is the vacuum, and `ζ³` when it is a Fibonacci particle. -/
theorem fibonacci (B : SplittingBases ℂ (Fib complexDatum) fusion 0)
    (hB : B.toRealization = Fib.realization complexDatum)
    (hd : ∀ a, ∃ b, Nonempty (ExactPairing (B.X a) (B.X b))) :
    ∃ β : (B.fSymbolSystem hd).Braiding, β.R 1 1 0 = zeta ^ 6 ∧ β.R 1 1 1 = zeta ^ 3 := by
  obtain ⟨β, hβ⟩ := exists_braiding B hd
  have h := RSymbolsSanity.fibonacci B hB
  refine ⟨β, (RSymbolsSanity.eq_of_hasRSymbols hβ h (by decide)).trans ?_,
    (RSymbolsSanity.eq_of_hasRSymbols hβ h (by decide)).trans ?_⟩ <;>
  simp [FSymbol.Fibonacci.rSymbol, fusion]

end Published3.FSymbolBraidingSanity
