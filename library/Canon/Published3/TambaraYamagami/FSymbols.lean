import Canon.Lemmas.TambaraYamagami.Datum
import Canon.Published3.FusionCategory.FSymbolSystem

/-!
# The F-symbols of the Tambara–Yamagami categories

The Tambara–Yamagami category `TY(A, χ, τ)` of a finite abelian group `A` has no fusion
multiplicities, and its associativity isomorphisms are given by numbers made from `χ` and `τ`.

## Main definition

* `Published3.TambaraYamagami.fSymbolSystem d`: the fusion rules and the F-symbols of `TY(A, χ, τ)`.
-/

universe u v

namespace Published3.TambaraYamagami

open _root_.TambaraYamagami

/-- The fusion rules and the **F-symbols**, or 6j-symbols, of the Tambara–Yamagami category
`TY(A, χ, τ)`.

The labels are the elements `a` of the group `A`, written `some a`, and one more label `m`, written
`none`. The fusion rules are `a × b = ab`, `a × m = m × a = m` and `m × m = ∑ a`, the sum over all
`a ∈ A`, and the vacuum is `1 ∈ A`. An F-symbol is zero unless the fusion rules allow both of its
trees. The others are `1`, except for

* `F^{amb}_m = χ(a, b)` and `F^{mam}_b = χ(a, b)`, for `a, b ∈ A`;
* the entries `τ χ(a, b)⁻¹` of the matrix `F^{mmm}_m`, with the rows `a` and the columns `b` in `A`.

See more: bbcw-symmetry-fractionalization-defects p.135
See more: naidu-rowell-finiteness-property p.16
Convention: the group is any finite abelian group and the values lie in any field; the first source has a cyclic group of odd order `N`, complex values and `τ = ϰ / √N`. -/
def fSymbolSystem {k : Type v} [Field k] {A : Type u} [CommGroup A] [Fintype A] [DecidableEq A]
    (d : Datum k A) : FSymbolSystem k (Option A) where
  N := fusion
  vacuum := some 1
  F := fSymbol (fun a b => d.χ a b) d.τ
  FInv := fSymbolInv (fun a b => d.χ a b) d.τ
  vacuum_left := fusion_one_left
  vacuum_right := fusion_one_right
  F_support := fSymbol_supported _ _
  FInv_support a b c u y x h := by
    rcases a with _ | a <;> rcases b with _ | b <;> rcases c with _ | c <;> rcases u with _ | u <;>
      rcases x with _ | x <;> rcases y with _ | y <;> simp_all [fSymbolInv, fusion, mul_assoc]
  F_mul_FInv := (fSymbol_isInverse d.χ d.τ d.symm d.injective d.card_mul_tau_sq).1
  FInv_mul_F := (fSymbol_isInverse d.χ d.τ d.symm d.injective d.card_mul_tau_sq).2
  triangle := fSymbol_normalized d.χ d.τ
  pentagon a b c e u x y q p :=
    fSymbol_pentagon d.χ d.τ d.symm d.injective d.card_mul_tau_sq a b c e u x y q p
  exists_antiparticle
    | some a => ⟨some a⁻¹, by simp [fSymbol]⟩
    | none => ⟨none, by
        have h : d.τ ≠ 0 := fun h => by simpa [h] using d.card_mul_tau_sq
        simp [fSymbol, h]⟩

end Published3.TambaraYamagami
