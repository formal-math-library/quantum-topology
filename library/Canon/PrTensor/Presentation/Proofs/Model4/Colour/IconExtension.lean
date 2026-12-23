import Canon.PrTensor.Presentation.Proofs.Model4.Colour.BoxExt
import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridHom

/-!
# Icons of morphisms of grids from icons at single colours

An icon between morphisms of Morita grids is known at the single colours and any icons there come
from one: on rows and on columns it is the extension for level diagrams, and the two extensions
agree on every box because components at a box are known at the single colours.

## Main results

* `BraidedDualizability.BrTensModel.GridHom.icon_ext_single`: icons agree if they do at single
  colours.
* `BraidedDualizability.BrTensModel.GridHom.exists_icon_single`: icons extend from single colours.
* `BraidedDualizability.BrTensModel.GridHom.isIso_app_of_single`: invertibility on a box is tested
  at single colours.
* `BraidedDualizability.BrTensModel.GridHom.nonempty_iso_of_single`: morphisms agreeing at single
  colours are isomorphic.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q]
  {L L' : GridData k m P Q}

namespace GridHom

variable {F G : GridHom L L'} {single : Fin m → Fin m → Bool} (hs : IsSingleColour single)

include hs in
/-- An icon is known by its icons at the single colours. -/
theorem icon_ext_single (hL : L.IsMorita) {θ θ' : F ⟶ G}
    (w : ∀ a, θ.app (single a) = θ'.app (single a)) : θ = θ' :=
  GridHom.hom_ext fun S ↦ PlaneHom.hom_ext fun p q g ↦
    congrArg (fun ζ ↦ LevelHom.Icon.app ζ S)
      (LevelHom.icon_ext_single hs (hL.level p q g) (θ := θ.row p q g) (θ' := θ'.row p q g)
        fun a ↦ congrArg (fun η ↦ PlaneHom.Icon.app η p q g) (w a))

include hs in
/-- Any icons at the single colours are those of one icon. -/
theorem exists_icon_single (hL : L.IsMorita)
    (η₁ : ∀ a, F.hom (single a) ⟶ G.hom (single a)) :
    ∃ θ : F ⟶ G, ∀ a, θ.app (single a) = η₁ a := by
  choose r hr using fun p q g ↦ LevelHom.exists_icon_single hs (hL.level p q g)
    (F := F.row p q g) (G := G.row p q g) fun a ↦ PlaneHom.Icon.app (η₁ a) p q g
  choose c hc using fun i j h ↦ LevelHom.exists_icon_single hs (hL.colLevel i j h)
    (F := F.col i j h) (G := G.col i j h) fun a ↦ (PlaneHom.colFunctor i j h).map (η₁ a)
  have agree : ∀ (S : Fin m → Bool) (p q : Q) (g : p ≤ q) (i j : P) (h : i ≤ j),
      ((r p q g).app S).app i j h = ((c i j h).app S).app p q g := fun S p q g i j h ↦
    boxApp_ext_single hs (hL.level p q g) (F := F.row p q g) (G := G.row p q g)
      (isBoxFamily_app (r p q g)) (η' := fun S ↦ ((c i j h).app S).app p q g)
      ⟨fun s X Y ↦ (c i j h).ν_comm s g X Y, fun hS ↦ (c i j h).oneIso_comm hS g⟩
      (fun a ↦ (congrArg (fun ζ ↦ CollageHom.Icon.app ζ i j h) (hr p q g a)).trans
        (congrArg (fun ζ ↦ CollageHom.Icon.app ζ p q g) (hc i j h a)).symm) S
  refine ⟨{
    app := fun S ↦
      { app := fun p q g ↦ (r p q g).app S
        vμ_comm := fun {p q s} g g' {i j} h X Y ↦ by
          rw [agree S p s (g.trans g') i j h, agree S p q g i j h, agree S q s g' i j h]
          exact (((c i j h).app S).μ_comm g g' X Y).trans (Category.assoc _ _ _).symm
        vε_comm := fun p {i j} h ↦ by
          rw [agree S p p le_rfl i j h]
          exact ((c i j h).app S).ε_comm p }
    ν_comm := fun {_ _ _} s {p q} g {_ _} h X Y ↦ (r p q g).ν_comm s h X Y
    oneIso_comm := fun {_} hS {p q} g {_ _} h ↦ (r p q g).oneIso_comm hS h }, fun a ↦ ?_⟩
  exact PlaneHom.hom_ext fun p q g ↦ hr p q g a

include hs in
/-- An icon is invertible on a box as soon as it is there at every single colour. -/
theorem isIso_app_of_single (hL : L.IsMorita) (θ : F ⟶ G) {p q : Q} (g : p ≤ q) {i j : P}
    (h : i ≤ j) (w : ∀ a, IsIso (((θ.app (single a)).app p q g).app i j h))
    (S : Fin m → Bool) : IsIso (((θ.app S).app p q g).app i j h) :=
  LevelHom.isIso_app_of_single hs (hL.level p q g) (θ.row p q g) h w S

include hs in
/-- An icon is invertible on degenerate boxes as soon as it is there at every single colour. -/
theorem isIsoDiag_of_single (hL : L.IsMorita) (θ : F ⟶ G)
    (w : ∀ a, PlaneHom.IsIsoDiag (θ.app (single a))) : IsIsoDiag θ := fun S ↦ by
  refine ⟨fun {p q} g i X ↦ ?_, fun p {i j} h X ↦ ?_⟩
  · have := isIso_app_of_single hs hL θ g (le_refl i) (fun a ↦
      have := (w a).row g i
      NatIso.isIso_of_isIso_app _) S
    exact inferInstanceAs (IsIso ((((θ.app S).app p q g).app i i le_rfl).app X))
  · have := isIso_app_of_single hs hL θ (le_refl p) h (fun a ↦
      have := (w a).col p h
      NatIso.isIso_of_isIso_app _) S
    exact inferInstanceAs (IsIso ((((θ.app S).app p p le_rfl).app i j h).app X))

include hs in
/-- Morphisms which agree at the single colours are isomorphic. -/
theorem nonempty_iso_of_single (hL : L.IsMorita) (e : ∀ a, F.hom (single a) = G.hom (single a)) :
    Nonempty (F ≅ G) := by
  obtain ⟨θ, hθ⟩ := exists_icon_single hs hL (F := F) (G := G) fun a ↦ eqToHom (e a)
  obtain ⟨θ', hθ'⟩ := exists_icon_single hs hL (F := G) (G := F) fun a ↦ eqToHom (e a).symm
  refine ⟨⟨θ, θ', icon_ext_single hs hL fun a ↦ ?_, icon_ext_single hs hL fun a ↦ ?_⟩⟩
  · change θ.app (single a) ≫ θ'.app (single a) = 𝟙 (F.hom (single a))
    rw [hθ, hθ', eqToHom_trans, eqToHom_refl]
  · change θ'.app (single a) ≫ θ.app (single a) = 𝟙 (G.hom (single a))
    rw [hθ, hθ', eqToHom_trans, eqToHom_refl]

end GridHom

end BraidedDualizability.BrTensModel

end
