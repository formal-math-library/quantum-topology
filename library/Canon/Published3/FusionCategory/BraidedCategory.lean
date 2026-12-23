import Canon.Lemmas.FusionMat.Braiding
import Canon.Published3.FusionCategory.MatrixCategory
import Canon.Published3.FusionCategory.FSymbolBraiding

/-!
# The braided fusion category of F-symbols and R-symbols

A system of F-symbols gives a fusion category, whose objects are the direct sums of labels.
R-symbols for this system give a braiding of the category.

* `Published3.FSymbolSystem.Braiding.braidedCategory`: the braiding with given R-symbols.
-/

universe v u

namespace Published3

open CategoryTheory

/-- The **braiding of the fusion category** of a system `T` of F-symbols with the R-symbols `β`. The
exchange `[a] ⊗ [b] ≅ [b] ⊗ [a]` of two simple objects carries the summand `[c]` of the first
product to the summand `[c]` of the second, multiplied by the R-symbol `R a b c`. The exchange of
two direct sums of simple objects is the direct sum of the exchanges of their summands.

See more: kitaev-anyons p.80
See more: kitaev-anyons p.103
Convention: the category is written in coordinates: an object is a finite family of labels, for the direct sum of the simple objects with these labels, and a morphism is a matrix of scalars. -/
@[instance_reducible]
noncomputable def FSymbolSystem.Braiding.braidedCategory {k : Type v} [CommRing k] {S : Type u}
    [Fintype S] [DecidableEq S] {T : FSymbolSystem k S} (β : T.Braiding) :
    BraidedCategory T.MatrixCat :=
  FusionMat.braidedCategory T.coherent β.N_comm (R := β.R) (R' := β.RInv)
    (fun a b c => by
      split_ifs with h
      · exact β.R_mul_RInv a b c h
      · rw [not_not.1 (mt (β.R_support a b c) h), zero_mul])
    β.hexagon β.hexagon_clockwise

end Published3
