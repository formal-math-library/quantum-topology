import Canon.Lemmas.Links3.FusionCategory.Antiparticle
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.SimpleDual
import Canon.Published3.FusionCategory.FSymbolsOfBases

/-!
# Tests for the system of the F-symbols of a fusion category

* Every system of F-symbols is the system of a monoidal category in some splitting bases.
* In a fusion category whose simple objects all have labels, the labels have antiparticles.
* A gauge transformation changes the F-symbols and keeps the fusion rules.
-/

namespace Published3.FSymbolsOfBasesSanity

universe w v u uS

open CategoryTheory MonoidalCategory

/-- Every system of F-symbols is the system of a linear monoidal category in some splitting
bases. -/
theorem exists_splittingBases {k : Type v} [CommRing k] {S : Type u} [Fintype S] [DecidableEq S]
    (T : FSymbolSystem k S) :
    ∃ (C : Type (u + 1)) (_ : Category.{max u v} C) (_ : Preadditive C) (_ : Linear k C)
      (_ : MonoidalCategory C) (_ : MonoidalPreadditive C) (_ : MonoidalLinear k C)
      (B : SplittingBases k C T.N T.vacuum)
      (hB : ∀ a, ∃ b, Nonempty (ExactPairing (B.X a) (B.X b))), B.fSymbolSystem hB = T :=
  ⟨T.MatrixCat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, T.standardBases, T.exists_exactPairing,
    FSymbolSystem.eq_of_F_eq rfl rfl (FusionMat.realization_fSymbol T.coherent)⟩

section Values

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {S : Type uS} [Fintype S]
  [DecidableEq S] {N : S → S → S → Prop} [∀ a b c, Decidable (N a b c)] {vacuum : S}
  (B : SplittingBases k C N vacuum) (hB : ∀ a, ∃ b, Nonempty (ExactPairing (B.X a) (B.X b)))

omit [DecidableEq S] [∀ a b c, Decidable (N a b c)] in
/-- In a fusion category whose simple objects all have labels, every label has an antiparticle. -/
theorem exists_exactPairing [TensorCat.IsFusion k C] (hX : ∀ a, Simple (B.X a))
    (h : ∀ Y : C, Simple Y → ∃ b, Nonempty (B.X b ≅ Y)) (a : S) :
    ∃ b, Nonempty (ExactPairing (B.X a) (B.X b)) := by
  have := hX a
  obtain ⟨Y, ⟨p⟩⟩ := TensorCat.IsMultitensor.exists_rightDual k (B.X a)
  obtain ⟨b, ⟨e⟩⟩ := h Y (TensorCat.IsMultitensor.simple_of_exactPairing k (B.X a) Y)
  exact ⟨b, ⟨exactPairingCongrRight e⟩⟩

/-- The associativity isomorphism carries a left splitting tree to the sum of the right splitting
trees with the F-symbols of the system as coefficients. -/
theorem leftSplittingTree_associator (a b c d e : S) :
    B.leftSplittingTree a b c d e ≫ (α_ (B.X a) (B.X b) (B.X c)).hom =
      ∑ f, (B.fSymbolSystem hB).F a b c d e f • B.rightSplittingTree a b c d f :=
  (Category.assoc _ _ _).trans (B.assoc_hom a b c d e)

/-- A gauge transformation multiplies the F-symbols of the system by the factors of the left tree
and divides them by those of the right tree. -/
theorem rescale_F (g : S → S → S → kˣ) {z : kˣ}
    (hg : ∀ a, g vacuum a a = z ∧ g a vacuum a = z) (a b c d e f : S) :
    ((B.rescale g hg).fSymbolSystem hB).F a b c d e f =
      (g a b e * g e c d : k) / (g b c f * g a f d) * (B.fSymbolSystem hB).F a b c d e f := by
  have h := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun
    (B.toRealization.rescale_fSymbol g) a) b) c) d) e) f
  refine h.trans ?_
  simp only [FSymbol.gauge, Units.val_mul, Units.val_inv_eq_inv_val, SplittingBases.fSymbolSystem,
    SplittingBases.fSymbol]
  field_simp

end Values

end Published3.FSymbolsOfBasesSanity
