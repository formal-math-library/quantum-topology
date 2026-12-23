import Canon.RepresentationTheory.GeometricLanglands.HeckeEigen.AutCategory

noncomputable section

universe w v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace CategoryTheory.ShriekSheafFormalism

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]
  (F : ShriekSheafFormalism.{w} C) {R : Type u₂} [Category.{v₂} R] {Bun X : C}

section Sigma

variable [MonoidalCategory R]

/-- `Hecke_σ(Shv(Bun_G))`, the category of Hecke eigensheaves for the `Ǧ`-local system `σ`:
sheaves `M` on `Bun_G` with isomorphisms `H_V(M) ≅ V_σ ⊠ M`, natural in `V ∈ Rep(Ǧ)` and
compatible with `⊗` through the fusion `Φ` of the Hecke functors; the morphisms are the maps of
sheaves intertwining them. It is the category `AutE` of eigensheaves with eigenvalue `σ`.
See more: agkrrv-restricted-variation, §0.7.7, unnumbered.
Catalogue: rt-def-category-hecke-eigensheaves. -/
abbrev HeckeSigma (H : R ⥤ F.D Bun ⥤ F.D (X ⊗ Bun)) (σ : R ⥤ F.D X) [σ.Monoidal]
    (Φ : F.HeckeFusion H) : Type _ :=
  AutE F H σ Φ

/-- The tautological forgetful functor `Hecke_σ(Shv(Bun_G)) → Shv(Bun_G)`, forgetting the
eigen-isomorphisms: `(M, ı) ↦ M` (formula (0.10)).
See more: agkrrv-restricted-variation, §0.7.7, unnumbered.
Catalogue: rt-def-category-hecke-eigensheaves. -/
def oblvHeckeSigma (H : R ⥤ F.D Bun ⥤ F.D (X ⊗ Bun)) (σ : R ⥤ F.D X) [σ.Monoidal]
    (Φ : F.HeckeFusion H) : HeckeSigma F H σ Φ ⥤ F.D Bun where
  obj A := A.obj
  map f := f.hom

variable {F} {H : R ⥤ F.D Bun ⥤ F.D (X ⊗ Bun)} {σ : R ⥤ F.D X} [σ.Monoidal] {Φ : F.HeckeFusion H}

/-- The forgetful functor `oblvHeckeSigma` on objects: the underlying sheaf `M` of `(M, ı)`.
See more: agkrrv-restricted-variation, §0.7.7, unnumbered.
Catalogue: rt-def-category-hecke-eigensheaves. -/
@[simp]
theorem oblvHeckeSigma_obj (A : HeckeSigma F H σ Φ) : (oblvHeckeSigma F H σ Φ).obj A = A.obj :=
  rfl

/-- The forgetful functor `oblvHeckeSigma` on morphisms: the underlying map of sheaves.
See more: agkrrv-restricted-variation, §0.7.7, unnumbered.
Catalogue: rt-def-category-hecke-eigensheaves. -/
@[simp]
theorem oblvHeckeSigma_map {A B : HeckeSigma F H σ Φ} (f : A ⟶ B) :
    (oblvHeckeSigma F H σ Φ).map f = f.hom :=
  rfl

end Sigma

section Monodromic

variable [MonoidalCategory R]

/-- `Aut^{I_y,m}_E`, the category of monodromic Hecke eigensheaves with eigenvalue `E`: for
`Bun = Bun_{G,I'_y}`, the Hecke functors `H` over `X° = X ∖ y` and the `^LG`-local system `E` on
`X°` (ramified at `y`), the full subcategory of the Hecke eigensheaves with eigenvalue `E`
(`RamifiedHeckeEigensheaf`) whose underlying sheaf lies in the monodromic part `mono`
(`D^m_{c,I'_y}-mod`) of `D(Bun)`.
See more: frenkel-langlands-loop-groups, §10.5.2, unnumbered, p. 374.
Catalogue: rt-def-category-monodromic-hecke-eigensheaves-aut-i-y-m-e. -/
abbrev MonodromicHeckeEigensheaf {Xo : C} (H : R ⥤ F.D Bun ⥤ F.D (Xo ⊗ Bun))
    (E : R ⥤ F.D Xo) [E.Monoidal] (Φ : F.HeckeFusion H) (mono : ObjectProperty (F.D Bun)) :
    Type _ :=
  ObjectProperty.FullSubcategory fun A : RamifiedHeckeEigensheaf F H E Φ => mono A.obj

end Monodromic

/-- `M ∈ Shv(Bun_G)` is a loose Hecke eigensheaf: for every `V` in the heart `Rep(Ǧ)^♥`, the Hecke
functor's value `H(V, M)` is isomorphic to `E_V ⊠ M = pr_X^* E_V ⊗ pr_Bun^* M` for some `E_V` in
`QLisse(X)` (`lisse`), depending on `V`; no compatibility among the `E_V` is asked.
See more: agkrrv-restricted-variation, §14.4.8, unnumbered (within Main Corollary 14.4.9).
Catalogue: rt-def-loose-hecke-eigensheaf. -/
def IsLooseHeckeEigensheaf (H : R ⥤ F.D Bun ⥤ F.D (X ⊗ Bun)) (heart : ObjectProperty R)
    (lisse : ObjectProperty (F.D X)) (M : F.D Bun) : Prop :=
  ∀ V, heart V → ∃ EV, lisse EV ∧
    Nonempty ((H.obj V).obj M ≅ (F.pull (fst X Bun)).obj EV ⊗ (F.pull (snd X Bun)).obj M)

end CategoryTheory.ShriekSheafFormalism
