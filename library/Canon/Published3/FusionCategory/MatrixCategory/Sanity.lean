import Canon.Lemmas.Links3.FusionCategory.SixjEquivalence
import Canon.Published3.FusionCategory.FSymbolSystem.Sanity
import Canon.Published3.FusionCategory.MatrixCategory

/-!
# Tests for the fusion category of a system of F-symbols

* The entries of the associativity isomorphisms are the F-symbols, the unit object is that of the
  vacuum, and the product of two morphisms is formed summand by summand.
* The product of `[a]` and `[b]` is the direct sum of the objects `[c]` for the labels `c` that
  occur in the product of `a` and `b`.
* The category is equivalent to that of families of vector spaces, `SixjSymbols.Cat`.
* In the Fibonacci category the product of the particle with itself is the sum of the vacuum and the
  particle.
-/

namespace Published3.MatrixCategorySanity

universe v u

open CategoryTheory MonoidalCategory Limits

section Ring

variable {k : Type v} [CommRing k] {S : Type u} [Fintype S] [DecidableEq S] (T : FSymbolSystem k S)

/-- The object `[a]`, the family with the only member `a`. -/
def single (a : S) : T.MatrixCat :=
  ⟨PUnit, inferInstance, fun _ => some a⟩

/-- The entries of the associativity isomorphism of three objects `[a]`, `[b]` and `[c]` are the
F-symbols. -/
theorem associator_apply (a b c d e f : S) :
    (α_ (single T a) (single T b) (single T c)).hom.1 ((⟨⟩, ⟨⟩, e), ⟨⟩, d) (⟨⟩, (⟨⟩, ⟨⟩, f), d) =
      T.F a b c d e f := by
  refine (if_pos ⟨rfl, rfl, rfl, rfl⟩).trans ?_
  refine (?_ : (if T.N a b e ∧ T.N e c d ∧ T.N b c f ∧ T.N a f d then T.F a b c d e f else 0) = _)
  exact ite_eq_left_iff.2 fun h => (not_not.1 (mt (T.F_support a b c d e f) h)).symm

/-- The unit object is that of the vacuum label. -/
theorem tensorUnit_eq : 𝟙_ T.MatrixCat = single T T.vacuum :=
  rfl

/-- The product of `[a]` and `[b]` is the direct sum of the objects `[c]` for the labels `c` that
occur in the product of `a` and `b`. -/
theorem nonempty_iso_tensor (a b : S) :
    Nonempty (single T a ⊗ single T b ≅ ⨁ fun c : {c // T.N a b c} => single T c.1) := by
  let R : FSymbol.Realization k T.MatrixCat T.N := FusionMat.realization T.coherent
  let B : Bicone fun c : {c // T.N a b c} => R.X c.1 :=
    { pt := R.X a ⊗ R.X b
      π := fun c => R.w a b c.1
      ι := fun c => R.v a b c.1
      ι_π := fun c c' => by
        split_ifs with h
        · subst h
          simpa using R.v_w a b c.1 c.2
        · exact R.v_w_of_ne fun h' => h (Subtype.ext h') }
  have hB : ∑ c, B.π c ≫ B.ι c = 𝟙 B.pt := by
    refine Eq.trans ?_ (R.sum_w_v a b)
    refine (Finset.sum_subtype {c | T.N a b c} (by simp) fun c => R.w a b c ≫ R.v a b c).symm.trans
      (Finset.sum_filter_of_ne fun c _ h => ?_)
    by_contra hN
    exact h (by rw [R.v_eq_zero a b c hN, comp_zero])
  exact ⟨biproduct.uniqueUpToIso _ (isBilimitOfTotal _ hB)⟩

variable {T} in
/-- The product of two morphisms is formed summand by summand. -/
theorem tensorHom_apply {X X' Y Y' : T.MatrixCat} (f : X ⟶ X') (g : Y ⟶ Y') {a b c : S}
    (hN : T.N a b c) {i : X.1} {j : Y.1} (hi : X.2.2 i = some a) (hj : Y.2.2 j = some b) (i' : X'.1)
    (j' : Y'.1) : (f ⊗ₘ g).1 (i, j, c) (i', j', c) = f.1 i i' * g.1 j j' :=
  (FusionMat.tensorHom_tidx T.N f g i j c i' j' c).trans
    (if_pos ⟨rfl, by simp [FusionMat.tensorLabel, hi, hj, hN]⟩)

end Ring

section Field

variable {k : Type v} [Field k]

/-- The category is equivalent, as a linear monoidal category, to that of the families of
finite-dimensional vector spaces with the same F-symbols; `[a]` goes to the ground field at the
label `a`. -/
theorem exists_equivalence_sixjSymbolsCat {S : Type u} [Fintype S] [DecidableEq S]
    (T : FSymbolSystem k S) :
    ∃ (G : T.MatrixCat ⥤ T.sixjSymbols.Cat) (_ : G.Monoidal) (_ : G.Additive),
      G.Linear k ∧ G.IsEquivalence ∧ ∀ a, Nonempty (G.obj (single T a) ≅ T.line a) :=
  T.exists_matrixCat_equivalence

open FSymbol.Fibonacci FSymbolSystemSanity in
/-- In the Fibonacci category the product of the particle with itself is the direct sum of the
vacuum and the particle. -/
theorem nonempty_iso_fibonacci (d : Datum k) :
    Nonempty (single (fibonacci d) 1 ⊗ single (fibonacci d) 1 ≅
      ⨁ fun c : Fin 2 => single (fibonacci d) c) := by
  obtain ⟨i⟩ := nonempty_iso_tensor (fibonacci d) 1 1
  have hN : ∀ c : Fin 2, fusion 1 1 c := by decide
  exact ⟨i ≪≫ biproduct.whiskerEquiv (Equiv.subtypeUnivEquiv hN) fun _ => Iso.refl _⟩

end Field

end Published3.MatrixCategorySanity
