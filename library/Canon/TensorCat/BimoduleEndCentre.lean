/-
The canonical functors from the centres of two tensor categories to the centre of the category
of bimodule endofunctors of a bimodule category between them.
-/
import Canon.Lemmas.CategoryTheory.InverseMonodromy
import Canon.TensorCat.BimoduleEndCentre.Opposite
import Canon.TensorCat.DrinfeldCenter.MonoidalOpposite

/-!
# The centre of the category of bimodule endofunctors

Let `C` and `D` be finite tensor categories and `M` a finite bimodule category from `C` to `D`.
A central object `z` of `C` and a central object `w` of `D` give the bimodule endofunctor
`m ↦ (z ⊙ₗ m) ⊙ᵣ w` of `M`, which is a central object of the category of bimodule
endofunctors: another bimodule functor commutes with it through its lineators.
The two factors are given by `TensorCat.FinBimodCat.leftCentreFunctor M` and
`TensorCat.FinBimodCat.rightCentreFunctor M`, and `TensorCat.DrinfeldCenter.toMonoidalOpposite`
changes the order of composition.

* `TensorCat.FinBimodCat.oppositeEndCentreFunctor M`: this monoidal functor from `Z(C) × Z(D)`
  to the centre of `FinBimodCat.oppositeEndCat M` (where `F ⊗ G = G ∘ F`); it is braided for
  the braiding of `Z(C)` and the reversed braiding of `Z(D)`
  (`TensorCat.FinBimodCat.isProdBraided_oppositeEndCentreFunctor`).
* `TensorCat.FinBimodCat.endCentreFunctor M`: the functor to the centre of
  `FinBimodCat.endCat M` (where `F ⊗ G = F ∘ G`), braided for the reversed braiding of `Z(C)`
  and the braiding of `Z(D)` (`TensorCat.FinBimodCat.isProdBraided_endCentreFunctor`).
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

universe w v u

namespace FinBimodCat

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} (M : FinBimodCat k C D)

/-- For a finite bimodule category `M` from `C` to `D`, the canonical monoidal functor from
`Z(C) × Z(D)` to the Drinfeld centre of `Fun_{C|D}(M, M)` (where `F ⊗ G = F ∘ G`): it sends
`(z, w)` to a functor `m ↦ (z ⊙ₗ m) ⊙ᵣ w` with the same bimodule structure as
`TensorCat.FinBimodCat.oppositeEndCentreFunctor M` and the inverse half-braidings. It is
braided for the reversed braiding of `Z(C)` and the braiding of `Z(D)`.

See more: kong-zheng-center-functor-fully p.19
Convention: only the underlying functor of the example's structure, on pairs of objects in place of the Deligne product of the two centres; its monoidal datum is `endCentreFunctorMonoidal`; bilinearity and braidedness are theorems. -/
def endCentreFunctor :
    DrinfeldCenter C.carrier × DrinfeldCenter D.carrier ⥤ DrinfeldCenter M.endCat :=
  M.oppositeEndCentreFunctor ⋙ DrinfeldCenter.toMonoidalOpposite M.oppositeEndCat

/-- The monoidal structure of `endCentreFunctor`: that of the composite, preceded by the
identity of `Z(D)` with the inverse double braiding as tensorator. Thus the left factor
composes by the associator `a ⊙ₗ (a' ⊙ₗ m) ≅ (a ⊗ a') ⊙ₗ m` and the right factor by the
associator `(m ⊙ᵣ b') ⊙ᵣ b ≅ m ⊙ᵣ (b' ⊗ b)` and the inverse braiding `c_{b,b'}⁻¹`.

See more: kong-zheng-center-functor-fully p.19
Convention: only the monoidal structure of the example (functor: `endCentreFunctor`; linearity: `endBimodule`; braidedness from `Z(C)^flp`, same product, braiding `c_{b,a}⁻¹`: `isProdBraided_endCentreFunctor`); associators of both actions, the second corrected by `c_{b,b'}⁻¹` for its opposite order. -/
instance endCentreFunctorMonoidal : M.endCentreFunctor.Monoidal :=
  letI := inverseMonodromyMonoidal (DrinfeldCenter D.carrier)
  inferInstanceAs
    ((𝟭 (DrinfeldCenter C.carrier)).prod (𝟭 (DrinfeldCenter D.carrier)) ⋙
      M.oppositeEndCentreFunctor ⋙
        DrinfeldCenter.toMonoidalOpposite M.oppositeEndCat).Monoidal

/-- The tensorator of `endCentreFunctor` is that of the composite followed by the image of the
inverse double braiding of the second entries. -/
theorem μ_endCentreFunctor (X Y : DrinfeldCenter C.carrier × DrinfeldCenter D.carrier) :
    μ M.endCentreFunctor X Y =
      μ (M.oppositeEndCentreFunctor ⋙ DrinfeldCenter.toMonoidalOpposite M.oppositeEndCat) X Y ≫
        M.endCentreFunctor.map (Y := X ⊗ Y)
          (Prod.mkHom (𝟙 (X.1 ⊗ Y.1)) ((β_ Y.2 X.2).inv ≫ (β_ X.2 Y.2).inv)) :=
  rfl

/-- The canonical functor to the centre of `Fun_{C|D}(M, M)` is braided for the reversed
braiding of `Z(C)` and the braiding of `Z(D)`. -/
theorem isProdBraided_endCentreFunctor :
    letI := reverseBraiding (DrinfeldCenter C.carrier)
    IsProdBraided M.endCentreFunctor := by
  intro X X' Y Y'
  let F := M.oppositeEndCentreFunctor
  let G := DrinfeldCenter.toMonoidalOpposite M.oppositeEndCat
  have h : μ F (X', Y') (X, Y) ≫ F.map (Prod.mkHom (β_ X' X).hom (β_ Y Y').inv) =
      (β_ (F.obj (X', Y')) (F.obj (X, Y))).hom ≫ μ F (X, Y) (X', Y') :=
    M.isProdBraided_oppositeEndCentreFunctor X' X Y' Y
  have h' : μ F (X, Y) (X', Y') ≫ F.map (Prod.mkHom (β_ X' X).inv (β_ Y Y').hom) =
      (β_ (F.obj (X', Y')) (F.obj (X, Y))).inv ≫ μ F (X', Y') (X, Y) := by
    have : IsIso (F.map (Prod.mkHom (β_ X' X).hom (β_ Y Y').inv)) :=
      inferInstanceAs (IsIso (F.mapIso (Iso.prod (β_ X' X) (β_ Y Y').symm)).hom)
    rw [← cancel_mono (F.map (Prod.mkHom (β_ X' X).hom (β_ Y Y').inv)), Category.assoc,
      Category.assoc, h, Iso.inv_hom_id_assoc, ← Functor.map_comp]
    simp [← prod_id]
  have hc : μ (F ⋙ G) (X, Y) (X', Y') ≫ (F ⋙ G).map (Prod.mkHom (β_ X' X).inv (β_ Y Y').hom) =
      (β_ (G.obj (F.obj (X, Y))) (G.obj (F.obj (X', Y')))).hom ≫ μ (F ⋙ G) (X', Y') (X, Y) := by
    change (μ G (F.obj (X, Y)) (F.obj (X', Y')) ≫ G.map (μ F (X, Y) (X', Y'))) ≫
        G.map (F.map (Prod.mkHom (β_ X' X).inv (β_ Y Y').hom)) =
      (β_ (G.obj (F.obj (X, Y))) (G.obj (F.obj (X', Y')))).hom ≫
        μ G (F.obj (X', Y')) (F.obj (X, Y)) ≫ G.map (μ F (X', Y') (X, Y))
    rw [Category.assoc, ← Functor.map_comp, h', Functor.map_comp, ← Category.assoc,
      DrinfeldCenter.μ_toMonoidalOpposite_map_braiding, Category.assoc]
  let t : ∀ Z Z' : DrinfeldCenter D.carrier, Z ⊗ Z' ⟶ Z ⊗ Z' :=
    fun Z Z' => (β_ Z' Z).inv ≫ (β_ Z Z').inv
  change (μ (F ⋙ G) (X, Y) (X', Y') ≫ (F ⋙ G).map (Prod.mkHom (𝟙 (X ⊗ X')) (t Y Y'))) ≫
      (F ⋙ G).map (Prod.mkHom (β_ X' X).inv (β_ Y Y').hom) =
    (β_ (G.obj (F.obj (X, Y))) (G.obj (F.obj (X', Y')))).hom ≫
      μ (F ⋙ G) (X', Y') (X, Y) ≫ (F ⋙ G).map (Prod.mkHom (𝟙 (X' ⊗ X)) (t Y' Y))
  have e : Prod.mkHom (𝟙 (X ⊗ X')) (t Y Y') ≫ Prod.mkHom (β_ X' X).inv (β_ Y Y').hom =
      Prod.mkHom (β_ X' X).inv (β_ Y Y').hom ≫ Prod.mkHom (𝟙 (X' ⊗ X)) (t Y' Y) :=
    Prod.ext (by simp) (inverseMonodromy_braiding Y Y')
  rw [Category.assoc, ← Functor.map_comp, e, Functor.map_comp]
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hc)).trans (Category.assoc _ _ _)

end FinBimodCat

end TensorCat
