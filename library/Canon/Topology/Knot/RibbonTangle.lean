import Canon.Topology.Knot.RibbonTangle.Core

/-!
# Categories of ribbon tangles

Here we say what it means for a monoidal category `C` to be the category of directed, homogeneous
ribbon tangles in `ℝ² × I`, taken up to isotopy, with components coloured by `Lab`. This is the
structure `RibbonTangleCategory Lab C`. An object is a finite list of ends, each with a colour and
a direction; tangles compose by stacking and are tensored by juxtaposition.

For the definitions of tangles, isotopy, stacking and juxtaposition, see
`Canon.Topology.Knot.RibbonTangle.Core`.
-/

open CategoryTheory MonoidalCategory

universe w w₁ w₂

/-- The data identifying a monoidal category `C` with the category of `Lab`-coloured ribbon
tangles. Objects of `C` correspond to finite lists of coloured directed ends. Each tangle yields a
morphism from its bottom ends to its top ends; all morphisms arise in this way, and tangles with
equal ends yield equal morphisms if and only if they are isotopic. Stacking tangles corresponds to
composition. Placing them side by side corresponds to the tensor product, once `⊗` has been
coherently identified with concatenation of lists.

See more: standard textbooks -/
structure RibbonTangleCategory (Lab : Type w) (C : Type w₁) [Category.{w₂} C]
    [MonoidalCategory C] where
  /-- The correspondence between lists of coloured directed ends and objects. -/
  obj : List (Lab × Bool) ≃ C
  /-- The identification of the unit object with the list without ends. -/
  unit : 𝟙_ C ≅ obj []
  /-- The identification of a tensor product of lists with the concatenated list. -/
  μ : ∀ a b, obj a ⊗ obj b ≅ obj (a ++ b)
  /-- Concatenating with the empty list on the left agrees with the left unitor. -/
  μ_left : ∀ a, (unit.hom ▷ obj a) ≫ (μ [] a).hom = (λ_ (obj a)).hom
  /-- Concatenating with the empty list on the right agrees with the right unitor. -/
  μ_right : ∀ a,
    (obj a ◁ unit.hom) ≫ (μ a []).hom ≫ eqToHom (congrArg obj a.append_nil) =
      (ρ_ (obj a)).hom
  /-- The two ways of concatenating three lists agree through the associator. -/
  μ_assoc : ∀ a b c,
    ((μ a b).hom ▷ obj c) ≫ (μ (a ++ b) c).hom ≫
        eqToHom (congrArg obj (a.append_assoc b c)) =
      (α_ (obj a) (obj b) (obj c)).hom ≫ (obj a ◁ (μ b c).hom) ≫ (μ a (b ++ c)).hom
  /-- The morphism represented by a tangle, read from bottom to top. -/
  toHom : ∀ X : RibbonTangle Lab, obj X.source ⟶ obj X.target
  /-- For tangles whose ends agree, representing the same morphism amounts to being isotopic. -/
  toHom_eq_iff : ∀ (X Y : RibbonTangle Lab) (hbot : X.source = Y.source)
    (htop : X.target = Y.target),
    toHom X = eqToHom (congrArg obj hbot) ≫ toHom Y ≫ eqToHom (congrArg obj htop.symm) ↔
      X.Isotopic Y
  /-- Any morphism is represented by some tangle. -/
  exists_toHom : ∀ {a b} (f : obj a ⟶ obj b),
    ∃ (X : RibbonTangle Lab) (hbot : X.source = a) (htop : X.target = b),
      toHom X = eqToHom (congrArg obj hbot) ≫ f ≫ eqToHom (congrArg obj htop.symm)
  /-- If `Z` arises by stacking `Y` on top of `X`, then it represents the morphism of `X` followed
  by that of `Y`. -/
  toHom_stacking : ∀ (X Y Z : RibbonTangle Lab) (hbot : Z.source = X.source)
    (hmid : X.target = Y.source) (htop : Y.target = Z.target), X.IsStacking Y Z →
    toHom Z =
      eqToHom (congrArg obj hbot) ≫ toHom X ≫ eqToHom (congrArg obj hmid) ≫
        toHom Y ≫ eqToHom (congrArg obj htop)
  /-- If `Z` arises by placing `X` and `Y` next to each other, with `X` on the left, then it
  represents the tensor product of the morphisms of `X` and `Y`. -/
  toHom_juxtaposition : ∀ (X Y Z : RibbonTangle Lab)
    (hbot : Z.source = X.source ++ Y.source)
    (htop : X.target ++ Y.target = Z.target), X.IsJuxtaposition Y Z →
    toHom Z =
      eqToHom (congrArg obj hbot) ≫ (μ X.source Y.source).inv ≫
        (toHom X ⊗ₘ toHom Y) ≫ (μ X.target Y.target).hom ≫ eqToHom (congrArg obj htop)

