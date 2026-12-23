import Canon.TensorCat.DualCoendMul
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Monoidal.Hopf_
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# The pairing of the coend `F = ∫ X ⊗ X∨` and the quotient Hopf algebra by its annihilator

Let `C` be a braided monoidal category with duals inside a braided monoidal category `Ĉ` as a
full subcategory (in the applications `Ĉ` is a cocompletion of `C`), and `F` with the morphisms
`i_X : X ⊗ X∨ ⟶ F` the coend `∫ X ⊗ X∨` in `Ĉ`, a Hopf algebra by the operations that the
braiding and the duals give it on the components.  The pairing `ω : F ⊗ F ⟶ 𝟙` is the morphism
whose composite with `i_X ⊗ i_Y` is the morphism `X ⊗ X∨ ⊗ Y ⊗ Y∨ ⟶ 𝟙` of `C` that links the
two evaluations by the double braiding of `X∨` and `Y`.  Its annihilator is the largest
subobject of `F` that `ω` kills in the first variable, and `f = F / Ann ω` is the cokernel of
the inclusion of the annihilator, with the Hopf algebra structure that descends from `F`.

## Main definitions

* `TensorCat.coendPairingTangle X Y`: the morphism
  `(ev_X ⊗ ev_Y) ∘ (X ⊗ (c_{Y,X∨} ∘ c_{X∨,Y}) ⊗ Y∨)` of `C`.
* `TensorCat.IsCoendHopfAlgebra ι F i`: the Hopf algebra structure on `F` is that of the coend.
* `TensorCat.IsPairingOfCoend ι F i ω`: `F` with `i` is the coend and `ω` is its pairing.
* `TensorCat.IsPairingAnnihilator ω incl`: `incl` is the inclusion of the annihilator of `ω`.
* `TensorCat.IsPairingCokernel ι F i ω π`: `π : F ⟶ f` is the cokernel of that inclusion.
* `TensorCat.IsCoendPairingQuotient ι F i ω π`: `ω` is the pairing of the Hopf algebra `F` and
  `π : F ⟶ f` is the projection to the quotient Hopf algebra `f = F / Ann ω`.
-/

universe v₁ v₂ u₁ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory Limits
open scoped MonObj ComonObj

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [LeftRigidCategory C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- The morphism `(ev_X ⊗ ev_Y) ∘ (X ⊗ (c_{Y,X∨} ∘ c_{X∨,Y}) ⊗ Y∨)` from `X ⊗ X∨ ⊗ Y ⊗ Y∨` to the
unit object: the braiding of `X∨` with `Y` followed by the braiding of `Y` with `X∨`, between
the identities of `X` and of `Y∨`, and then the two evaluations `ev_X : X ⊗ X∨ ⟶ 𝟙` and
`ev_Y : Y ⊗ Y∨ ⟶ 𝟙`. -/
def coendPairingTangle (X Y : C) : (X ⊗ (ᘁX : C)) ⊗ (Y ⊗ (ᘁY : C)) ⟶ 𝟙_ C :=
  (α_ X (ᘁX : C) (Y ⊗ (ᘁY : C))).hom ≫ X ◁ (α_ (ᘁX : C) Y (ᘁY : C)).inv ≫
    X ◁ (((β_ (ᘁX : C) Y).hom ≫ (β_ Y (ᘁX : C)).hom) ▷ (ᘁY : C)) ≫
      X ◁ (α_ (ᘁX : C) Y (ᘁY : C)).hom ≫ (α_ X (ᘁX : C) (Y ⊗ (ᘁY : C))).inv ≫
        (ε_ (ᘁX : C) X ⊗ₘ ε_ (ᘁY : C) Y) ≫ (λ_ (𝟙_ C)).hom

/-- The morphism `X ⊗ coev_X ⊗ X∨` from `X ⊗ X∨` to `(X ⊗ X∨) ⊗ (X ⊗ X∨)`, on which the
coproduct of the coend is `i_X ⊗ i_X`. -/
def coendComulLeg (X : C) : X ⊗ (ᘁX : C) ⟶ (X ⊗ (ᘁX : C)) ⊗ (X ⊗ (ᘁX : C)) :=
  (ρ_ X).inv ▷ (ᘁX : C) ≫ (X ◁ η_ (ᘁX : C) X) ▷ (ᘁX : C) ≫
    (α_ X (ᘁX : C) X).inv ▷ (ᘁX : C) ≫ (α_ (X ⊗ (ᘁX : C)) X (ᘁX : C)).hom

/-- The morphism `ω : F ⊗ F ⟶ 𝟙` is the pairing of the coend `F = ∫^{X ∈ C} X ⊗ X∨`: the
object `F` of `Ĉ` with the morphisms `i_X : X ⊗ X∨ ⟶ F` is the coend, and for all objects
`X`, `Y` of `C`
`ω ∘ (i_X ⊗ i_Y) = (ev_X ⊗ ev_Y) ∘ (X ⊗ (c_{Y,X∨} ∘ c_{X∨,Y}) ⊗ Y∨)`
as morphisms from `X ⊗ X∨ ⊗ Y ⊗ Y∨` to the unit object, the right-hand side being a morphism
of `C` carried to `Ĉ` by the monoidal functor `ι`.  The pairing is unique when the morphisms
`i_X ⊗ i_Y` are jointly epimorphic. -/
def IsPairingOfCoend (ι : C ⥤ D) [ι.Monoidal] (F : D) (i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F)
    (ω : F ⊗ F ⟶ 𝟙_ D) : Prop :=
  IsDualCoend ι F i ∧
    ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω =
      Functor.LaxMonoidal.μ ι (X ⊗ (ᘁX : C)) (Y ⊗ (ᘁY : C)) ≫
        ι.map (coendPairingTangle X Y) ≫ Functor.OplaxMonoidal.η ι

/-- The Hopf algebra structure of `F` is that of the coend: on the components its product is
`i_{L ⊗ M}` after the braiding of `L∨` across `M ⊗ M∨`, its counit is the evaluation, and its
coproduct is `i_X ⊗ i_X` after the coevaluation of `X` between `X` and `X∨`.  When these
components determine the product, they determine the whole structure: a product has at most one
unit and a bialgebra at most one antipode. -/
def IsCoendHopfAlgebra [BraidedCategory D] (ι : C ⥤ D) [ι.Monoidal] (F : D) [HopfObj F]
    (i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F) : Prop :=
  (∀ L M : C, (i L ⊗ₘ i M) ≫ μ[F] =
      Functor.LaxMonoidal.μ ι _ _ ≫ ι.map (dualCoendBraidLM L M) ≫ i (L ⊗ M)) ∧
    (∀ X : C, i X ≫ ε[F] = ι.map (ε_ (ᘁX : C) X) ≫ Functor.OplaxMonoidal.η ι) ∧
      ∀ X : C, i X ≫ Δ[F] =
        ι.map (coendComulLeg X) ≫ Functor.OplaxMonoidal.δ ι _ _ ≫ (i X ⊗ₘ i X)

/-- The morphism `incl : K ⟶ F` is the inclusion of the annihilator of a pairing
`ω : F ⊗ F ⟶ 𝟙`: it is a monomorphism with `ω ∘ (incl ⊗ F) = 0`, and every monomorphism
`j : K' ⟶ F` with `ω ∘ (j ⊗ F) = 0` factors through it, so that `K` is the largest subobject
of `F` that `ω` kills in the first variable. -/
def IsPairingAnnihilator [Preadditive D] {F : D} (ω : F ⊗ F ⟶ 𝟙_ D) {K : D} (incl : K ⟶ F) : Prop :=
  Mono incl ∧ incl ▷ F ≫ ω = 0 ∧
    ∀ ⦃K' : D⦄ (j : K' ⟶ F), Mono j → j ▷ F ≫ ω = 0 → ∃ l : K' ⟶ K, l ≫ incl = j

/-- The morphism `ω` is the pairing of the coend `F` and `π : F ⟶ f` is a cokernel of the
inclusion of the annihilator of `ω`: the pairing and the object `F / Ann ω`, without the Hopf
algebra structures. -/
def IsPairingCokernel [Preadditive D] (ι : C ⥤ D) [ι.Monoidal] (F : D)
    (i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F) (ω : F ⊗ F ⟶ 𝟙_ D) {f : D} (π : F ⟶ f) : Prop :=
  IsPairingOfCoend ι F i ω ∧
    ∃ (K : D) (incl : K ⟶ F), IsPairingAnnihilator ω incl ∧
      ∃ w : incl ≫ π = 0, Nonempty (IsColimit (CokernelCofork.ofπ π w))

/-- The category `C` lies in `Ĉ` as a full braided subcategory by `ι`, the object `F` with the
morphisms `i_X : X ⊗ X∨ ⟶ F` is the coend `∫^{X ∈ C} X ⊗ X∨` with its Hopf algebra structure,
the morphism `ω : F ⊗ F ⟶ 𝟙` is the one with
`ω ∘ (i_X ⊗ i_Y) = (ev_X ⊗ ev_Y) ∘ (X ⊗ (c_{Y,X∨} ∘ c_{X∨,Y}) ⊗ Y∨)` for all objects `X`, `Y` of
`C`, and `π : F ⟶ f` is the projection of `F` to the quotient Hopf algebra `f = F / Ann ω`: a
cokernel of the inclusion `Ann ω ⟶ F` of the largest subobject `K` of `F`, with inclusion
`incl`, such that `ω ∘ (incl ⊗ F) = 0`, which is a morphism of Hopf algebras.

As in a cocompletion, the tensor product of `Ĉ` is cocontinuous in each variable: tensoring
with an object on either side is a left adjoint.  So the morphisms `i_X ⊗ i_Y` of the coend
`F ⊗ F` are jointly epimorphic and `π ⊗ π` is an epimorphism, and `ω` and the operations of `F`
and of `f`, units and antipodes included, are the only ones with these properties.

Convention: `X∨` is `ᘁX`, with the source's `ev'_X`; `Ĉ`: any preadditive braided monoidal category, ⊗ having right adjoints in each variable, fully faithful braided from `C` (source: cocompletion); `Ann ω` in first variable, as there; `Ann ω`, `f` existing and `ω` a Hopf pairing are results, not conditions.

See more: lyubashenko-invariants-mcg p.6
See more: lyubashenko-invariants-mcg p.7
See more: lyubashenko-invariants-mcg p.6
See more: lyubashenko-invariants-mcg p.7 -/
structure IsCoendPairingQuotient [Preadditive D] [BraidedCategory D]
    [∀ Z : D, (tensorLeft Z).IsLeftAdjoint] [∀ Z : D, (tensorRight Z).IsLeftAdjoint]
    (ι : C ⥤ D) [ι.Braided] [ι.Full] [ι.Faithful] (F : D) [HopfObj F] (i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F)
    (ω : F ⊗ F ⟶ 𝟙_ D) {f : D} [HopfObj f] (π : F ⟶ f) : Prop where
  /-- `F` has the Hopf algebra structure of the coend. -/
  isCoendHopfAlgebra : IsCoendHopfAlgebra ι F i
  /-- `ω` is the pairing and `π` is a cokernel of the inclusion of its annihilator. -/
  isPairingCokernel : IsPairingCokernel ι F i ω π
  /-- The product and the unit descend along `π`. -/
  isMonHom : IsMonHom π
  /-- The coproduct and the counit descend along `π`. -/
  isComonHom : IsComonHom π

end TensorCat
