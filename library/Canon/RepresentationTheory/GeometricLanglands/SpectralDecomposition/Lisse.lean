import Canon.RepresentationTheory.GeometricLanglands.SpectralDecomposition

universe u₁ u₂ u₃ u₄ v v₁ v₂ v₃ w

open CategoryTheory MonoidalCategory Published2

noncomputable section

namespace GeometricLanglands

variable {R : Type u₂} [Category.{v₃} R]

/-- The lisse subcategory `C_Lisse ⊂ C` of a category `C` with an action of
`QCoh(LocSys_G^dR(X))`: the objects `c` whose Hecke transforms `H(V, c) ∈ C ⊗ D-mod(X)` lie in
`C ⊗ QLisse(X)` for every `V ∈ R = Rep(G)`. The category `R`, the Hecke functors `H(V, -)` (the
action of `E_V ∈ QCoh(LocSys_G^dR(X)) ⊗ D-mod(X)`) and the subcategory `L = C ⊗ QLisse(X)` are
inputs.
See more: agkrrv-restricted-variation, §9.8.4, unnumbered.
Catalogue: rt-def-lisse-subcategory-c-lisse-qcoh-module-category. -/
def lisseSubcategory {C : Type u₃} [Category.{v₁} C] {D : Type u₄} [Category.{v₂} D]
    (H : R ⥤ C ⥤ D) (L : ObjectProperty D) : ObjectProperty C :=
  fun c => ∀ V : R, L ((H.obj V).obj c)

section Betti

variable {k : Type u₁} [CommRing k] {G : CommAlgCat.{u₁} k ⥤ GrpCat.{u₁}} {X : Type u₃}
  [TopologicalSpace X] {C : Type u₄} [Category.{v} C] [Preadditive C] [Linear k C]

/-- The Hecke functors `H(V, -) : C → C ⊗ Shv_loc.const(X) = Fun(Π₁(X), C)` of an action
of `QCoh(LocSys_G^Betti(X))` (an action of `Rep(G)^{⊗X}`): `V` is pulled back to `Rep(G^{*})`,
sent by the component `Rep(G^{*}) ⥤ Fun(Π₁(X^{*}), End(C))` of the action, pulled back
along `X ≃ X^{*}` and transposed, so `H(V, c)(x) = E_V(x)(c)`.
See more: agkrrv-restricted-variation, §9.8.1, unnumbered.
Catalogue: rt-def-finite-monodromy-subcategory-c-fin-mon-qcoh-module-category. -/
def AlgebraicBettiAction.heckeFunctor (A : AlgebraicBettiAction k G X C) :
    GroupFunctor.Rep G ⥤ C ⥤ FundamentalGroupoid X ⥤ C :=
  GroupFunctor.Rep.restrict (ComplementaryLemmas.groupPowerEval k G PUnit.unit) ⋙
    A.app ⟨FintypeCat.of PUnit.{1}⟩ ⋙
    (Functor.whiskeringLeft _ _ _).obj
      (FundamentalGroupoid.map ⟨fun x _ => x, continuous_pi fun _ => continuous_id⟩) ⋙
    (Functor.whiskeringRight _ _ _).obj (ObjectProperty.ι _) ⋙ flipFunctor _ _ _

/-- The finite-monodromy subcategory `C_fin.mon. ⊂ C` of a category `C` with an action `A` of
`QCoh(LocSys_G^Betti(X))`: the objects `c` such that `H(V, c) ∈ Fun(Π₁(X), C)` lies in
`L = C ⊗ QLisse(X)` for every `V ∈ Rep(G)`.
See more: agkrrv-restricted-variation, §9.8.1, unnumbered.
Catalogue: rt-def-finite-monodromy-subcategory-c-fin-mon-qcoh-module-category. -/
def AlgebraicBettiAction.finiteMonodromy (A : AlgebraicBettiAction k G X C)
    (L : ObjectProperty (FundamentalGroupoid X ⥤ C)) : ObjectProperty C :=
  lisseSubcategory A.heckeFunctor L

end Betti

/-- The Hecke-lisse subcategory `Shv(Bun_G)^{Hecke-lisse} ⊂ Shv(Bun_G)` (any sheaf-theoretic
context): the sheaves `F` with `H(V, F) ∈ Shv(Bun_G) ⊗ QLisse(X) ⊂ Shv(Bun_G × X)` for every
`V ∈ R = Rep(Ǧ)`. The category `R`, the Hecke functors `H : Rep(Ǧ) ⥤ (Shv(Bun_G) ⥤ Shv(Bun_G × X))`
and the subcategory `L = Shv(Bun_G) ⊗ QLisse(X)` are inputs.
See more: agkrrv-restricted-variation, §14.4.2, unnumbered.
Catalogue: rt-def-subcategory-shv-hecke-lisse. -/
def heckeLisse {Shv : Type u₃} [Category.{v₁} Shv] {ShvX : Type u₄} [Category.{v₂} ShvX]
    (H : R ⥤ Shv ⥤ ShvX) (L : ObjectProperty ShvX) : ObjectProperty Shv :=
  fun F => ∀ V : R, L ((H.obj V).obj F)

/-- The Hecke-finite-monodromic part `(Shv^all_Nilp(Bun_G))^{Hecke-fin.mon.}` (Betti) of
the nilpotent sheaves `SS F ⊆ N`: the `F` such that for every `V ∈ R = Rep(Ǧ)` the Hecke transform
`H(V, F) ∈ Shv(Bun_G) ⊗ Shv_loc.const(X) = Fun(Π₁(X), Shv(Bun_G))` lies in
`Shv_Nilp(Bun_G) ⊗ QLisse(X)`: it lies in `L = Shv(Bun_G) ⊗ QLisse(X)` and its values are
nilpotent.
See more: agkrrv-restricted-variation, (18.7), §18.3.3.
Catalogue: rt-def-hecke-finite-monodromic-subcategory-shv-all-nilp. -/
def heckeFiniteMonodromic {A : Type u₃} [Category.{v} A] {Λ : Type w} (SS : A → Set Λ)
    (N : Set Λ) {X : Type u₄} [TopologicalSpace X] (H : R ⥤ A ⥤ FundamentalGroupoid X ⥤ A)
    (L : ObjectProperty (FundamentalGroupoid X ⥤ A)) :
    ObjectProperty (nilpotentSheaves SS N).FullSubcategory :=
  fun F => ∀ V : R, L ((H.obj V).obj F.obj) ∧
    ∀ x, nilpotentSheaves SS N (((H.obj V).obj F.obj).obj x)

end GeometricLanglands

end
