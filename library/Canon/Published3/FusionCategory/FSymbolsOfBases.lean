import Canon.Lemmas.FSymbol.Fusion
import Canon.Published3.FusionCategory.FSymbolSystem
import Canon.Published3.FusionCategory.SplittingBases

/-!
# The system of the F-symbols of a fusion category

* `Published3.SplittingBases.fSymbolSystem`: the F-symbols of a fusion category in given splitting
  bases, with their laws.
-/

universe w v u uS

namespace Published3

open CategoryTheory MonoidalCategory

/-- The system of the F-symbols of a fusion category in given splitting bases. The dual object of
the object `X a` of each label `a` is the object `X b` of a label `b`, the antiparticle of `a`. If
every simple object has a label, all fusion categories have this property.

See more: bbcw-symmetry-fractionalization-defects p.13
See more: bbcw-symmetry-fractionalization-defects p.14 -/
def SplittingBases.fSymbolSystem {k : Type w} [CommRing k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    {S : Type uS} [Fintype S] [DecidableEq S] {N : S → S → S → Prop}
    [∀ a b c, Decidable (N a b c)] {vacuum : S} (B : SplittingBases k C N vacuum)
    (hB : ∀ a, ∃ b, Nonempty (ExactPairing (B.X a) (B.X b))) : FSymbolSystem k S where
  N := N
  vacuum := vacuum
  F := B.fSymbol
  FInv := B.fSymbolInv
  vacuum_left := B.isUnital.fusion_left
  vacuum_right := B.isUnital.fusion_right
  F_support := B.fSymbol_supported
  FInv_support a b c d f e h := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hN <;> apply h
    · simp [fSymbolInv, FSymbol.Realization.fSymbolInv, B.w_eq_zero _ _ _ hN, B.coeff_zero]
    · simp [fSymbolInv, FSymbol.Realization.fSymbolInv, B.w_eq_zero _ _ _ hN, B.coeff_zero]
    · simp [fSymbolInv, FSymbol.Realization.fSymbolInv, B.v_eq_zero _ _ _ hN, B.coeff_zero]
    · simp [fSymbolInv, FSymbol.Realization.fSymbolInv, B.v_eq_zero _ _ _ hN, B.coeff_zero]
  F_mul_FInv := B.fSymbol_isInverse.1
  FInv_mul_F := B.fSymbol_isInverse.2
  triangle := B.fSymbol_normalized B.isUnital
  pentagon a b c d e f g l k := B.fSymbol_pentagon a b c d e f g l k
  exists_antiparticle a := by
    obtain ⟨b, ⟨p⟩⟩ := hB a
    obtain ⟨_, _, _, _, h⟩ :=
      B.toRealization.exists_coevaluation_evaluation_eq_smul B.isUnital a b p
    exact ⟨b, .of_mul_eq_one_right _ h⟩

end Published3
