/-
The Tambara–Yamagami categories `TY(A, χ, τ)`.

For a finite abelian group `A`, a non-degenerate symmetric bicharacter `χ` of `A` with values
in the units of a field `k`, and `τ` in `k` with `τ² |A| = 1`, the category `TY(A, χ, τ)` has
the simple objects `a ∈ A` and one more simple object `m`.  It is realised here by the matrix
model of `Canon.FusionMat.Basic` on the labels `Option A` (`some a` for `a`, `none` for `m`),
with the Tambara–Yamagami fusion rules and F-symbols of `Canon.TambaraYamagami.FSymbol` and the
monoidal structure of `Canon.FusionMat.Monoidal`.
-/
import Canon.Lemmas.FusionMat.Monoidal
import Canon.Lemmas.TambaraYamagami.Datum

universe u v

open CategoryTheory

namespace TambaraYamagami

variable {k : Type v} [Field k] {A : Type u} [CommGroup A] [Fintype A] [DecidableEq A]

/-- The Tambara–Yamagami fusion rules and the F-symbols of the parameters `d = (χ, τ)` satisfy
the laws of a monoidal structure on the matrix model, with the unit label `some 1`. -/
theorem Datum.coherent (d : Datum k A) :
    FusionMat.Coherent fusion (fSymbol (fun a b => d.χ a b) d.τ)
      (fSymbolInv (fun a b => d.χ a b) d.τ) (some 1) :=
  TambaraYamagami.coherent d.χ d.τ d.symm d.injective d.card_mul_tau_sq

/-- The Tambara–Yamagami category `TY(A, χ, τ)` of the parameters `d = (χ, τ)`, as a `k`-linear
monoidal category: the type of its objects with its category structure, the additive and the
`k`-linear structure of its morphisms, and its monoidal structure.

The simple objects are labelled by `Option A`: `some a` is the invertible object `a`, and `none`
is the object `m`.  An object is a finite family of simple objects and zero objects, and a
morphism is a matrix with entries in `k` that vanish except between equal simple objects.  The
tensor product follows the rules `a ⊗ b = ab`, `a ⊗ m = m = m ⊗ a`, `m ⊗ m = ⨁ a`, the unit
object is `1 ∈ A`, and the associativity isomorphisms are trivial except `α_{a,m,b} = χ(a, b)`,
`α_{m,a,m} = ⨁_b χ(a, b)` and `α_{m,m,m} = (τ χ(a, b)⁻¹)_{a,b}`.

Convention: the restriction to a skeletal model is dropped: an object is any finite family of simple objects and zero objects, so isomorphic objects need not be equal, and the unit constraints are the evident isomorphisms `𝟙 ⊗ X ≅ X ≅ X ⊗ 𝟙`.

See more: naidu-rowell-finiteness-property p.16 -/
noncomputable def TY (d : Datum k A) :
    Σ (C : Type (u + 1)) (_ : Category.{max u v} C) (_ : Preadditive C) (_ : Linear k C),
      MonoidalCategory C :=
  ⟨FusionMat.Obj k (Option A), FusionMat.category, FusionMat.preadditive, FusionMat.linear,
    FusionMat.monoidalCategory fusion (fSymbol (fun a b => d.χ a b) d.τ)
      (fSymbolInv (fun a b => d.χ a b) d.τ) (some 1) d.coherent⟩

noncomputable instance TY.category (d : Datum k A) : Category.{max u v} (TY d).1 :=
  (TY d).2.1

noncomputable instance TY.preadditive (d : Datum k A) : Preadditive (TY d).1 :=
  (TY d).2.2.1

noncomputable instance TY.linear (d : Datum k A) : Linear k (TY d).1 :=
  (TY d).2.2.2.1

noncomputable instance TY.monoidalCategory (d : Datum k A) : MonoidalCategory (TY d).1 :=
  (TY d).2.2.2.2

instance TY.monoidalPreadditiveB (d : Datum k A) : MonoidalPreadditive (TY d).1 :=
  FusionMat.monoidalPreadditiveB _ _ _ _ d.coherent

instance TY.monoidalLinear (d : Datum k A) : MonoidalLinear k (TY d).1 :=
  FusionMat.monoidalLinear _ _ _ _ d.coherent

end TambaraYamagami
