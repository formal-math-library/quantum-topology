import Canon.Lemmas.FSymbol.Braided
import Canon.Lemmas.FSymbol.Restrict
import Canon.Lemmas.FusionMat.Braiding
import Canon.Published3.FusionCategory.RSymbols

/-!
# Tests for the R-symbols of a braided fusion category

* Every braided fusion category has R-symbols in given splitting bases, and they are unique where
  the fusion rules allow the splitting.
* Two exchanges multiply a basis vector by the product of the R-symbols, which is `1` in a symmetric
  category. The exchange with the vacuum has the R-symbol `1`.
* The R-symbols satisfy the hexagon equation with the F-symbols.
* The Fibonacci particle has the R-symbols `e^{-4πi/5}` and `e^{3πi/5}`.
-/

namespace Published3.RSymbolsSanity

universe w v u uS

open CategoryTheory MonoidalCategory

section General

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {S : Type uS} [Fintype S] {N : S → S → S → Prop} {vacuum : S} (B : SplittingBases k C N vacuum)

/-- Every braided category with splitting bases has R-symbols. -/
theorem exists_hasRSymbols : ∃ R, B.HasRSymbols R :=
  ⟨_, B.v_braiding⟩

variable {B} {R : S → S → S → k}

/-- An R-symbol is determined where the fusion rules allow the splitting. -/
theorem eq_of_hasRSymbols {R' : S → S → S → k} (h : B.HasRSymbols R) (h' : B.HasRSymbols R')
    {a b c : S} (hN : N a b c) : R a b c = R' a b c := by
  nontriviality k
  have h1 : R a b c • B.v b a c = R' a b c • B.v b a c := (h a b c).symm.trans (h' a b c)
  have h2 := congrArg (fun f => B.coeff c (f ≫ B.w b a c)) h1
  simpa only [Linear.smul_comp, B.v_w b a c (B.symmFusion hN), B.coeff_smul_id] using h2

/-- Two exchanges multiply a basis vector by the product of the R-symbols. -/
theorem v_comp_braiding_comp_braiding (h : B.HasRSymbols R) (a b c : S) :
    B.v a b c ≫ (β_ (B.X a) (B.X b)).hom ≫ (β_ (B.X b) (B.X a)).hom =
      (R a b c * R b a c) • B.v a b c := by
  have h1 : B.v a b c ≫ (β_ (B.X a) (B.X b)).hom = R a b c • B.v b a c := h a b c
  have h2 : B.v b a c ≫ (β_ (B.X b) (B.X a)).hom = R b a c • B.v a b c := h b a c
  rw [reassoc_of% h1, Linear.smul_comp, h2, smul_smul]

/-- The exchange with the vacuum has the R-symbol `1`. -/
theorem eq_one_of_vacuum (h : B.HasRSymbols R) (a : S) : R vacuum a a = 1 ∧ R a vacuum a = 1 :=
  ⟨(eq_of_hasRSymbols h B.v_braiding ((B.isUnital.fusion_left a a).2 rfl)).trans
    (B.isUnital.rSymbol_left a),
    (eq_of_hasRSymbols h B.v_braiding ((B.isUnital.fusion_right a a).2 rfl)).trans
    (B.isUnital.rSymbol_right a)⟩

end General

/-- In a symmetric category the R-symbols of two opposite exchanges have the product `1`. -/
theorem mul_eq_one_of_symmetric {k : Type w} [CommRing k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [SymmetricCategory C] {S : Type uS} [Fintype S] {N : S → S → S → Prop} {vacuum : S}
    {B : SplittingBases k C N vacuum} {R : S → S → S → k} (h : B.HasRSymbols R) {a b c : S}
    (hN : N a b c) :
    R a b c * R b a c = 1 := by
  have h1 := v_comp_braiding_comp_braiding h a b c
  rw [SymmetricCategory.symmetry, Category.comp_id] at h1
  have h2 := congrArg (fun f => B.coeff c (f ≫ B.w a b c)) h1
  simpa only [Linear.smul_comp, B.v_w a b c hN, B.coeff_smul_id, B.coeff_id] using h2.symm

/-- The R-symbols satisfy the hexagon equation with the F-symbols: the particle `a` moves past `b`
and `c` one after the other or at once. -/
theorem hexagon {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
    {S : Type uS} [Fintype S] {N : S → S → S → Prop} {vacuum : S} {B : SplittingBases k C N vacuum}
    {R : S → S → S → k} (h : B.HasRSymbols R) (hR : ∀ a b c, ¬N a b c → R a b c = 0)
    (a b c d e f : S) :
    ∑ g, B.fSymbol a b c d e g * R a g d * B.fSymbol b c a d g f =
      R a b e * B.fSymbol b a c d e f * R a c f := by
  have h1 : R = B.rSymbol := by
    funext a b c
    by_cases hN : N a b c
    · exact eq_of_hasRSymbols h B.v_braiding hN
    · rw [hR a b c hN, B.rSymbol_eq_zero hN]
  rw [h1]
  exact B.rSymbol_hexagon a b c d e f

open FSymbol.Fibonacci in
/-- The R-symbols of the Fibonacci category in its standard bases, for `ζ = e^{πi/5}`: the exchange
of two Fibonacci particles has the R-symbol `ζ⁶` when their total charge is the vacuum, and `ζ³`
when it is a Fibonacci particle. -/
theorem fibonacci (B : SplittingBases ℂ (Fib complexDatum) fusion 0)
    (hB : B.toRealization = Fib.realization complexDatum) :
    B.HasRSymbols (FSymbol.Fibonacci.rSymbol (zeta ^ 6) (zeta ^ 3)) := by
  intro a b c
  rw [hB]
  exact Fib.realization_v_braiding complexDatum zeta zeta_cyclotomic rfl a b c

open FSymbol.Fibonacci Complex in
/-- The two R-symbols of the Fibonacci category are `e^{-4πi/5}` and `e^{3πi/5}`. -/
theorem fibonacci_values :
    FSymbol.Fibonacci.rSymbol (zeta ^ 6) (zeta ^ 3) 1 1 0 = exp (-4 * Real.pi * I / 5) ∧
      FSymbol.Fibonacci.rSymbol (zeta ^ 6) (zeta ^ 3) 1 1 1 = exp (3 * Real.pi * I / 5) := by
  constructor
  · have h : FSymbol.Fibonacci.rSymbol (zeta ^ 6) (zeta ^ 3) 1 1 0 = zeta ^ 6 := by
      simp [FSymbol.Fibonacci.rSymbol, fusion]
    rw [h, zeta, ← exp_nat_mul, ← exp_periodic (-4 * Real.pi * I / 5)]
    congr 1
    push_cast
    ring
  · have h : FSymbol.Fibonacci.rSymbol (zeta ^ 6) (zeta ^ 3) 1 1 1 = zeta ^ 3 := by
      simp [FSymbol.Fibonacci.rSymbol, fusion]
    rw [h, zeta, ← exp_nat_mul]
    congr 1
    push_cast
    ring

end Published3.RSymbolsSanity
