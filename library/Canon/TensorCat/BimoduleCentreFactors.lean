/-
The functors from the centres of the two acting tensor categories of a bimodule category to the
centre of its bimodule endofunctors.
-/
import Canon.FurtherTheory.MonoidalBimodule
import Canon.Lemmas.FurtherTheory.TensorCat.CentreFactors
import Canon.Lemmas.TensorCat.CentreFunctor.BimoduleEnd
import Canon.TensorCat.DrinfeldCenter.MonoidalOpposite

/-!
# The two factors of the centre functor of a bimodule category

Let `C` and `D` be finite tensor categories and `M` a finite bimodule category from `C` to `D`.
A bimodule functor commutes with `z ⊙ₗ -` and with `- ⊙ᵣ w` through its lineators, so these
functors are central objects of the category of bimodule endofunctors of `M` for central objects
`z` of `C` and `w` of `D`.

* `FurtherTheory.leftCentreModule M`: with `F ⊗ G = G ∘ F` the category of these functors is a
  monoidal right module over `Z(C)` by the linear right exact braided monoidal functor
  `z ↦ z ⊙ₗ -` to its centre.
* `FurtherTheory.rightCentreModule M`: by `w ↦ - ⊙ᵣ w` this monoidal right `Z(C)`-module is a
  monoidal `Z(D)`–`Z(C)`-bimodule.
* `TensorCat.FinBimodCat.leftCentreFunctor M`, `TensorCat.FinBimodCat.rightCentreFunctor M`:
  the underlying functors, with their monoidal structures as instances.
-/

noncomputable section

namespace FurtherTheory

open CategoryTheory MonoidalCategory TensorCat

universe w v u

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D)

/-- For a finite bimodule category `M` from `C` to `D`, the monoidal right `Z(C)`-module structure
on the category of bimodule endofunctors of `M` with `F ⊗ G = G ∘ F`: the linear, right exact,
braided monoidal functor to its centre that sends `z` to `z ⊙ₗ -`. The left lineator of
`z ⊙ₗ -` is given by the half-braiding of `z` and its right lineator by the middle associator; its
half-braiding at a bimodule functor `G` is the left lineator `G (z ⊙ₗ m) ⟶ z ⊙ₗ G m`.

See more: kong-zheng-center-functor-fully p.18; kong-zheng-center-functor-fully p.15; kong-zheng-center-functor-fully p.19
Convention: `Z(C)` enters unflipped, as `Fun^rev` is a right `Z(C)`-module: the `Z(C)` leg alone of p.19's example on `Fun^rev` by its remark, i.e. p.15's first evident functor centralised by the lineators; other leg: `rightCentreModule`; both: `endCentreFunctor`. `C`, `D` are rigid. -/
def leftCentreModule : MonoidalRightModule k (DrinfeldCenter C.carrier) M.oppositeEndCat where
  functor :=
    { obj := fun z => (⟨M.actCenterObj z,
        { β := fun G => M.actCenterBraidIso z G
          monoidal := (M.actCenterCentralObj z).2.monoidal
          naturality := (M.actCenterCentralObj z).2.naturality }⟩ : Center (EndMonoidal M))
      map := fun f => M.leftCentre.map f
      map_id := M.leftCentre.map_id
      map_comp := M.leftCentre.map_comp }
  monoidal := M.leftCentreMonoidal
  additive := CentreFactors.additive_left M
  linear := CentreFactors.linear_left M
  preservesFiniteColimits := CentreFactors.preservesFiniteColimits_left M
  braided a b :=
    letI := M.leftCentreBraided
    Functor.LaxBraided.braided (F := M.leftCentre) a b

/-- For a finite bimodule category `M` from `C` to `D`, the monoidal `Z(D)`–`Z(C)`-bimodule
structure on the category of bimodule endofunctors of `M` with `F ⊗ G = G ∘ F` whose monoidal
right `Z(C)`-module is `leftCentreModule M`. Its left `Z(D)`-module is the linear, right exact,
braided monoidal functor to the centre, from `Z(D)` with the reversed braiding, that sends `w` to
`- ⊙ᵣ w`. The right lineator of `- ⊙ᵣ w` is given by the inverse half-braiding of `w` and its left
lineator by the middle associator; its half-braiding at a bimodule functor `G` is the right
lineator `G (m ⊙ᵣ w) ⟶ G m ⊙ᵣ w`.

See more: kong-zheng-center-functor-fully p.18; kong-zheng-center-functor-fully p.15; kong-zheng-center-functor-fully p.19
Convention: `F ⊗ G = G ∘ F` reverses the centre's braiding and swaps the sides: p.19's `Z(C)`–`Z(D)`-bimodule `Fun` is here the `Z(D)`–`Z(C)`-bimodule `Fun^rev`; `Z(D)` enters reversed, `Z(C)` by `leftCentreModule`. The two induce the braided equivalence attached to an invertible `M` (p.15). `C`, `D` are rigid. -/
def rightCentreModule :
    MonoidalBimodule (DrinfeldCenter D.carrier) (braiding := inferInstance)
      (leftCentreModule M) where
  functor :=
    { obj := fun w => (⟨M.actCenterRightObj w,
        { β := fun G => M.actCenterRightBraidIso w G
          monoidal := (M.actCenterRightCentralObj w).2.monoidal
          naturality := (M.actCenterRightCentralObj w).2.naturality }⟩ : Center (EndMonoidal M))
      map := fun f => M.rightCentre.map f
      map_id := M.rightCentre.map_id
      map_comp := M.rightCentre.map_comp }
  monoidal := M.rightCentreMonoidal
  additive := CentreFactors.additive_right M
  linear := CentreFactors.linear_right M
  preservesFiniteColimits := CentreFactors.preservesFiniteColimits_right M
  braided := fun a b =>
    letI : BraidedCategory (Center D.carrier) := reverseBraiding (Center D.carrier)
    letI := M.rightCentreBraided
    Functor.LaxBraided.braided (F := M.rightCentre) a b
  centralize w z := M.centralize_leftCentre_rightCentre z w

end FurtherTheory

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

namespace FinBimodCat

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D)

/-- For a finite bimodule category `M` from `C` to `D`, the functor underlying the braided
monoidal functor `FurtherTheory.leftCentreModule M`, from `Z(C)` to the Drinfeld centre of the
category of bimodule endofunctors of `M` with `F ⊗ G = G ∘ F`. It sends `z` to `z ⊙ₗ -`: its left
lineator is given by the half-braiding of `z` and its right lineator by the middle associator,
and its half-braiding at a bimodule functor `G` is the left lineator `G (z ⊙ₗ m) ⟶ z ⊙ₗ G m`.

See more: kong-zheng-center-functor-fully p.15; kong-zheng-center-functor-fully p.19; kong-zheng-center-functor-fully p.18
Convention: only the underlying functor of `leftCentreModule`; monoidal datum: next instance; linearity, right exactness, braidedness: its fields; p.15's first leg (`Z(C)` alone) lifted to the centre, `F ⊗ G = G ∘ F` (`F ∘ G`: `toMonoidalOpposite`); both: `endCentreFunctor`; p.19's side-swap is no part. -/
def leftCentreFunctor : DrinfeldCenter C.carrier ⥤ DrinfeldCenter M.oppositeEndCat :=
  (FurtherTheory.leftCentreModule M).functor

/-- The monoidal structure of `leftCentreFunctor`: at `m`, the tensorator of `a` and `b` is
`b ⊙ₗ (a ⊙ₗ m) ≅ (b ⊗ a) ⊙ₗ m ≅ (a ⊗ b) ⊙ₗ m`, by the associator of the action and the
half-braiding of `b`, and the unit constraint is `m ≅ 𝟙 ⊙ₗ m`.

See more: kong-zheng-center-functor-fully p.19; kong-zheng-center-functor-fully p.15; kong-zheng-center-functor-fully p.18
Convention: only the monoidal datum of `leftCentreModule`, on `Z(C)` alone, into the centre of `Fun^rev` (`F ⊗ G = G ∘ F`), the flipped centre of `Fun_{C|D}(M, M)`, so `Z(C)` is not reversed; both factors: `endCentreFunctorMonoidal`; linearity and braidedness are fields of that module. -/
instance leftCentreFunctorMonoidal : M.leftCentreFunctor.Monoidal :=
  (FurtherTheory.leftCentreModule M).monoidal

/-- For a finite bimodule category `M` from `C` to `D`, the functor underlying the braided
monoidal functor `FurtherTheory.rightCentreModule M`, from `Z(D)` to the Drinfeld centre of the
category of bimodule endofunctors of `M` with `F ⊗ G = G ∘ F`. It sends `w` to `- ⊙ᵣ w`: its
right lineator is given by the inverse half-braiding of `w` and its left lineator by the middle
associator, and its half-braiding at a bimodule functor `G` is the right lineator
`G (m ⊙ᵣ w) ⟶ G m ⊙ᵣ w`.

See more: kong-zheng-center-functor-fully p.15; kong-zheng-center-functor-fully p.14; kong-zheng-center-functor-fully p.19
Convention: only the underlying functor of `rightCentreModule`; monoidal datum: next instance; linearity, right exactness, braidedness: fields of that module; p.15's second leg (`Z(D)` alone) lifted to the centre; both: `endCentreFunctor`. `C`, `D` are rigid; `F ⊗ G = G ∘ F`, so `Z(D)` enters reversed. -/
def rightCentreFunctor : DrinfeldCenter D.carrier ⥤ DrinfeldCenter M.oppositeEndCat :=
  letI := reverseBraiding (DrinfeldCenter D.carrier)
  (FurtherTheory.rightCentreModule M).functor

/-- The monoidal structure of `rightCentreFunctor`: at `m`, the tensorator of `a` and `b` is the
associator `(m ⊙ᵣ a) ⊙ᵣ b ≅ m ⊙ᵣ (a ⊗ b)` of the action and the unit constraint is
`m ≅ m ⊙ᵣ 𝟙`.

See more: kong-zheng-center-functor-fully p.15; kong-zheng-center-functor-fully p.19; kong-zheng-center-functor-fully p.18
Convention: only the monoidal datum of `rightCentreModule`, on `Z(D)` alone: that of p.15's second evident monoidal functor, lifted to the centre; both factors: `endCentreFunctor`. `C`, `D` are rigid; `F ⊗ G = G ∘ F`, so `Z(D)` enters reversed; linearity and braidedness are fields of that module. -/
instance rightCentreFunctorMonoidal : M.rightCentreFunctor.Monoidal :=
  letI := reverseBraiding (DrinfeldCenter D.carrier)
  (FurtherTheory.rightCentreModule M).monoidal

end FinBimodCat

end TensorCat

end
