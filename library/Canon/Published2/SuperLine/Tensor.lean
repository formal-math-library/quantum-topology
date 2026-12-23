/-
The tensor product of ℤ/2-graded lines.
-/
import Canon.Published2.SuperLine.Groupoid
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# The tensor product of graded lines

* `Published2.SuperLine.monoidal`: the groupoid of graded lines with the graded tensor product.
-/

namespace Published2.SuperLine

open CategoryTheory MonoidalCategory

universe u

variable {R : Type u} [CommRing R]

/-- The **tensor product of graded lines**: the tensor product of the modules, where the degrees add
up. The unit is the ring, in degree `0`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.53 -/
instance monoidal : MonoidalCategory (SuperLine R) where
  tensorObj L M :=
    { line := L.line ⊗ M.line
      invertible :=
        have := L.invertible
        have := M.invertible
        inferInstanceAs (Module.Invertible R (TensorProduct R L.line M.line))
      degree := L.degree + M.degree }
  whiskerLeft L _ _ f := ⟨congrArg (L.degree + ·) f.1, whiskerLeftIso L.line f.2⟩
  whiskerRight f M := ⟨congrArg (· + M.degree) f.1, whiskerRightIso f.2 M.line⟩
  tensorHom f g := ⟨congrArg₂ (· + ·) f.1 g.1, f.2 ⊗ᵢ g.2⟩
  tensorUnit := ⟨𝟙_ (ModuleCat R), inferInstanceAs (Module.Invertible R R), 0⟩
  associator L M N := (Groupoid.isoEquivHom _ _).symm
    ⟨add_assoc L.degree M.degree N.degree, α_ L.line M.line N.line⟩
  leftUnitor L := (Groupoid.isoEquivHom _ _).symm ⟨zero_add L.degree, λ_ L.line⟩
  rightUnitor L := (Groupoid.isoEquivHom _ _).symm ⟨add_zero L.degree, ρ_ L.line⟩
  tensorHom_def f g := Hom.ext (Iso.ext (tensorHom_def f.2.hom g.2.hom))
  id_tensorHom_id L M := Hom.ext (Iso.ext (id_tensorHom_id L.line M.line))
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := Hom.ext <| Iso.ext <|
    tensorHom_comp_tensorHom f₁.2.hom f₂.2.hom g₁.2.hom g₂.2.hom
  whiskerLeft_id L M := Hom.ext (Iso.ext (whiskerLeft_id L.line M.line))
  id_whiskerRight L M := Hom.ext (Iso.ext (id_whiskerRight L.line M.line))
  associator_naturality f₁ f₂ f₃ := Hom.ext <| Iso.ext <|
    associator_naturality f₁.2.hom f₂.2.hom f₃.2.hom
  leftUnitor_naturality f := Hom.ext (Iso.ext (leftUnitor_naturality f.2.hom))
  rightUnitor_naturality f := Hom.ext (Iso.ext (rightUnitor_naturality f.2.hom))
  pentagon L M N P := Hom.ext (Iso.ext (pentagon L.line M.line N.line P.line))
  triangle L M := Hom.ext (Iso.ext (triangle L.line M.line))

end Published2.SuperLine
