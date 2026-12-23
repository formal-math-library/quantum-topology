import Canon.Lemmas.FSymbol.Dual
import Canon.Lemmas.FSymbol.Fusion
import Canon.Lemmas.FSymbol.Multiplicity
import Canon.Lemmas.Links3.FusionCategory.Antiparticle
import Canon.Lemmas.Links3.FusionCategory.SixjEquivalence
import Canon.Published3.FusionCategory.FSymbolSystem.Sanity
import Canon.Published3.FusionCategory.FSymbolsOfBases
import Canon.Published3.FusionCategory.SplittingBases.Sanity
import Canon.Published3.FusionCategory.StandardBases

/-!
# Tests for the standard bases

* The F-symbols in the standard bases are those of the system, and the basis vectors are unit
  matrices.
* Every object is a direct sum of objects `[a]`, these are the simple objects, and the category is a
  fusion category.
* The category is equivalent to that of families of vector spaces, `SixjSymbols.Cat`.
* The Fibonacci category is an example. In its standard bases the F-symbols are the known ones;
  after a change of sign of a basis vector they are not. -/

namespace Published3.StandardBasesSanity

universe v u

open CategoryTheory MonoidalCategory Limits

section Ring

variable {k : Type v} [CommRing k] {S : Type u} [Fintype S] [DecidableEq S] (T : FSymbolSystem k S)

/-- The F-symbols in the standard bases are those of the system. -/
theorem fSymbol_standardBases : T.standardBases.fSymbol = T.F :=
  FusionMat.realization_fSymbol T.coherent

/-- The standard bases give the system back: every system of F-symbols is that of a monoidal
category in some splitting bases. -/
theorem fSymbolSystem_standardBases : T.standardBases.fSymbolSystem T.exists_exactPairing = T :=
  FSymbolSystem.eq_of_F_eq rfl rfl (fSymbol_standardBases T)

/-- The basis vector of a splitting space is the matrix with the entry `1` at the summand `c` of the
product of `a` and `b` and zeros elsewhere. -/
theorem v_apply (a b c d : S) (i : (T.standardBases.X c).1) (j : (T.standardBases.X a).1)
    (l : (T.standardBases.X b).1) :
    (T.standardBases.v a b c).1 i (j, l, d) = if d = c ∧ T.N a b c then 1 else 0 :=
  rfl

/-- The unit object is the object of the vacuum label. -/
theorem unitIso_hom : T.standardBases.unitIso.hom = 𝟙 (𝟙_ T.MatrixCat) :=
  rfl

end Ring

section Field

variable {k : Type v} [Field k] {S : Type u} [Fintype S] [DecidableEq S] (T : FSymbolSystem k S)

/-- Every object is a finite direct sum of objects `[a]`. -/
theorem exists_iso_biproduct (Y : T.MatrixCat) :
    ∃ (n : ℕ) (l : Fin n → S), Nonempty (Y ≅ ⨁ fun i => T.standardBases.X (l i)) := by
  obtain ⟨n, l, b, ⟨hb⟩, ⟨i⟩⟩ := FSymbol.Realization.Generates.exists_bicone
    T.standardBases.toRealization (FusionMat.realization_generates T.coherent) Y
  exact ⟨n, l, ⟨i ≪≫ biproduct.uniqueUpToIso _ hb⟩⟩

/-- The objects `[a]` are simple, and every simple object is isomorphic to exactly one of them. -/
theorem simple_X : (∀ a, Simple (T.standardBases.X a)) ∧
    ∀ Y : T.MatrixCat, Simple Y → ∃! a, Nonempty (T.standardBases.X a ≅ Y) := by
  have hg : T.standardBases.toRealization.Generates := FusionMat.realization_generates T.coherent
  refine ⟨T.standardBases.toRealization.simple hg, fun Y hY => ?_⟩
  obtain ⟨a, ⟨i⟩⟩ := T.standardBases.toRealization.exists_iso_of_simple hg Y
  refine ⟨a, ⟨i⟩, fun b ⟨j⟩ => ?_⟩
  exact T.standardBases.toRealization.eq_of_nonempty_iso ⟨j ≪≫ i.symm⟩

/-- The category is a fusion category. -/
theorem isFusion : TensorCat.IsFusion k T.MatrixCat := by
  have hg : T.standardBases.toRealization.Generates := FusionMat.realization_generates T.coherent
  obtain ⟨dual, hN, hd, hF⟩ := T.exists_dual
  have hp (a : S) : Nonempty (ExactPairing (T.standardBases.X a) (T.standardBases.X (dual a))) :=
    T.nonempty_exactPairing (hF a).isUnit
  refine T.standardBases.toRealization.isFusion T.standardBases.unitIso hg
    (nonempty_rigidCategory_of_decomposition T.standardBases.X (fun a => ?_) (fun a => ?_) hg)
  · obtain ⟨p⟩ := hp a
    exact ⟨{ rightDual := _, exact := p }⟩
  · obtain ⟨p⟩ := hp (dual a)
    rw [hd a] at p
    exact ⟨{ leftDual := _, exact := p }⟩

/-- The category is equivalent, as a linear monoidal category, to that of the families of
finite-dimensional vector spaces with the same F-symbols; `[a]` goes to the ground field at the
label `a`. -/
theorem exists_equivalence_sixjSymbolsCat :
    ∃ (G : T.MatrixCat ⥤ T.sixjSymbols.Cat) (_ : G.Monoidal) (_ : G.Additive),
      G.Linear k ∧ G.IsEquivalence ∧ ∀ a, Nonempty (G.obj (T.standardBases.X a) ≅ T.line a) :=
  T.exists_matrixCat_equivalence

end Field

/-! ### The Fibonacci category -/

section Fibonacci

open FSymbol.Fibonacci FSymbolSystemSanity

variable {k : Type v} [Field k] (d : Datum k)

/-- In the standard bases of the Fibonacci category the F-matrix of three particles with a total
charge of the same kind has the entries `a`, `b`, `b` and `-a`. -/
theorem fSymbol_fibonacci :
    (fibonacci d).standardBases.fSymbol 1 1 1 1 0 0 = d.a ∧
      (fibonacci d).standardBases.fSymbol 1 1 1 1 0 1 = d.b ∧
      (fibonacci d).standardBases.fSymbol 1 1 1 1 1 0 = d.b ∧
      (fibonacci d).standardBases.fSymbol 1 1 1 1 1 1 = -d.a := by
  rw [fSymbol_standardBases]
  exact (fibonacci_F d).1

/-- With the opposite sign of the basis vector that creates two particles from the vacuum, the
entries `b` of this matrix change their sign, so that the bases are no longer standard. -/
theorem fSymbol_rescale_fibonacci (g : Fin 2 → Fin 2 → Fin 2 → kˣ)
    (hg : ∀ a b c, g a b c = if a = 1 ∧ b = 1 ∧ c = 0 then -1 else 1) :
    ((fibonacci d).standardBases.rescale g
      (fun _ => ⟨(hg _ _ _).trans (if_neg fun h => zero_ne_one (α := Fin 2) h.1),
        (hg _ _ _).trans (if_neg fun h => zero_ne_one (α := Fin 2) h.2.1)⟩)).fSymbol 1 1 1 1 0 1 =
      -d.b := by
  rw [SplittingBasesSanity.fSymbol_rescale, (fSymbol_fibonacci d).2.1]
  simp [hg]

end Fibonacci

end Published3.StandardBasesSanity
