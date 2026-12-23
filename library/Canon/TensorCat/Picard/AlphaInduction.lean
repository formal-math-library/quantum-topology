/-
The braided autoequivalence of an invertible module category.
-/
import Canon.Lemmas.TensorCat.Picard.BraidedUnit
import Canon.Lemmas.TensorCat.Picard.CentreTransportIso
import Canon.TensorCat.Centralizer

/-!
# Alpha-induction

Let `M` be a module category over a braided category `C`. An object `b` of `C` is a module
endofunctor `b ⊙ -` of `M` in two ways: it passes the objects of `C` by the braiding or by its
inverse. So there are two tensor functors `H⁺` and `H⁻` from `C` to the dual category `C*_M`. If `M`
is invertible they are equivalences, and they differ by a braided autoequivalence `∂(M)` of `C`. For
a non-degenerate braided fusion category `C` this is an isomorphism of `Pic(C)` with `Aut^br(C)`.

* `TensorCat.InducedAut M F`: an isomorphism `∂(M) ≅ F`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

/-- **The braided autoequivalence `∂(M)` induced by an invertible module category `M`** over a
non-degenerate braided fusion category `C`, identified with `F`. The two alpha-inductions of `M` are
tensor functors `H⁺` and `H⁻` from `C` to the dual category `C*_M`, and the first is isomorphic to
the second after `F`. Both send `b` to `b ⊙ -`, which passes an object `a` of `C` by `c_{b,a}` in
`H⁺` and by the inverse of `c_{a,b}` in `H⁻`. So `M` goes to `F` under `∂ : Pic(C) ≅ Aut^br(C)`.

See more: egno-tensor-categories p.227
See more: jones-morrison-nikshych-rowell-g-crossed p.5
Convention: an isomorphism `∂(M) ≅ F`, as data; `∂(M)` is the autoequivalence with `H⁺ ≅ H⁻ ∘ ∂(M)`, where `H⁺` is `M.minusAct` and `H⁻` is `M.plusAct`. Both go to `C*_M` with the reversed tensor product, as right actions do, and are tensor functors by the braiding; then `∂(C)` is the identity. With the tensor product of `C*_M` that needs a balancing of `C`, and if there is one, as for modular `C`, both say the same. Products of module categories are over the reversed braiding. -/
structure InducedAut {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k}
    [BraidedCategory C.carrier] [IsSemisimple C.carrier] (M : SemisimpleModuleCat k C)
    (F : BraidedAutGroupoid k C.carrier) where
  /-- `C` is a fusion category with trivial Müger centre, so that `Pic(C) ≅ Aut^br(C)`. -/
  isNondegenerate : IsFusion k C.carrier ∧ HasTrivialMugerCenter C.carrier
  /-- The module category is invertible. -/
  isInvertible : @SemisimpleModuleCat.IsInvertible k _ C (reverseBraiding C.carrier) _ M
  /-- The isomorphism `H⁺ ≅ H⁻ ∘ F` of functors from `C` to the dual category. -/
  iso : M.minusAct ≅ F.of.obj.toFunctor ⋙ M.plusAct
  /-- It is an isomorphism of tensor functors. -/
  isMonoidal : NatTrans.IsMonoidal iso.hom

end TensorCat
