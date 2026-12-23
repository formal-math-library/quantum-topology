import Canon.RingTheory.HopfAlgebra.Comodule.Cotensor
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

noncomputable section

open CategoryTheory

universe v u w

section Comod

variable (R : Type u) (C : Type w) [CommRing R] [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- `C-Comod`: an object is an `R`-module together with a left `C`-comodule structure on it.
See more: egno-tensor-categories p.218
See more: lyubashenko-invariants-mcg p.3
Convention: left comodules over a coalgebra over a commutative ring, the underlying module in any universe.
Catalogue: qt-not-categories-of-all-modules-and-comodules-over-a-hopf-algebra. -/
structure ComodCat where
  /-- The underlying `R`-module. -/
  carrier : ModuleCat.{v} R
  /-- The left coaction `carrier → C ⊗ carrier` with its laws. -/
  comodule : LeftComodule R C carrier

namespace ComodCat

variable {R C}

/-- A comodule is read as its underlying type.
See more: lyubashenko-invariants-mcg, §1.1, unnumbered.
Catalogue: qt-not-categories-of-all-modules-and-comodules-over-a-hopf-algebra. -/
instance : CoeSort (ComodCat.{v} R C) (Type v) := ⟨fun P => P.carrier⟩

/-- The category `C-Comod`: morphisms `P ⟶ Q` are the comodule maps, the `R`-linear
`f : P → Q` with `π_Q ∘ f = (id_C ⊗ f) ∘ π_P`; composition is composition of maps.
See more: lyubashenko-invariants-mcg, §1.1, unnumbered.
Catalogue: qt-not-categories-of-all-modules-and-comodules-over-a-hopf-algebra. -/
instance category : Category (ComodCat.{v} R C) where
  Hom P Q := P.comodule.hom Q.comodule
  id P := ⟨LinearMap.id, by
    change P.comodule.coact ∘ₗ LinearMap.id = (LinearMap.id : P.carrier →ₗ[R] P.carrier).lTensor C
      ∘ₗ P.comodule.coact
    rw [LinearMap.lTensor_id, LinearMap.id_comp, LinearMap.comp_id]⟩
  comp {P Q S} f g := ⟨g.1 ∘ₗ f.1, by
    have hf : Q.comodule.coact ∘ₗ f.1 = f.1.lTensor C ∘ₗ P.comodule.coact := f.2
    have hg : S.comodule.coact ∘ₗ g.1 = g.1.lTensor C ∘ₗ Q.comodule.coact := g.2
    change S.comodule.coact ∘ₗ (g.1 ∘ₗ f.1) = (g.1 ∘ₗ f.1).lTensor C ∘ₗ P.comodule.coact
    rw [← LinearMap.comp_assoc, hg, LinearMap.comp_assoc, hf, ← LinearMap.comp_assoc,
      LinearMap.lTensor_comp]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

variable (R C) in
/-- The comodules whose underlying `R`-module is finite (over a field: finite-dimensional).
See more: lyubashenko-invariants-mcg, §1.1, unnumbered.
Catalogue: qt-not-categories-of-all-modules-and-comodules-over-a-hopf-algebra. -/
def isFinite : ObjectProperty (ComodCat.{v} R C) :=
  fun P => Module.Finite R P.carrier

end ComodCat

/-- `C-comod`: the full subcategory of `C-Comod` on the comodules finite over `R`.
See more: lyubashenko-invariants-mcg, §1.1, unnumbered.
Catalogue: qt-not-categories-of-all-modules-and-comodules-over-a-hopf-algebra. -/
abbrev FinComodCat := (ComodCat.isFinite R C : ObjectProperty (ComodCat.{v} R C)).FullSubcategory

end Comod

section Mod

variable (k : Type u) (H : Type w) [CommRing k] [Ring H] [Algebra k H]

/-- The `H`-modules that are finite over `k` through `algebraMap k H` (over a field:
finite-dimensional), i.e. whose restriction of scalars to `k` is a finite `k`-module.
See more: lyubashenko-invariants-mcg, §1.1, unnumbered.
Catalogue: qt-not-categories-of-all-modules-and-comodules-over-a-hopf-algebra. -/
def ModuleCat.isFiniteOver : ObjectProperty (ModuleCat.{v} H) :=
  fun M => Module.Finite k ((ModuleCat.restrictScalars (algebraMap k H)).obj M)

/-- `H-mod`: the full subcategory of `H-Mod = ModuleCat H` on the modules finite over `k`.
See more: lyubashenko-invariants-mcg, §1.1, unnumbered.
Catalogue: qt-not-categories-of-all-modules-and-comodules-over-a-hopf-algebra. -/
abbrev FinModCat :=
  (ModuleCat.isFiniteOver k H : ObjectProperty (ModuleCat.{v} H)).FullSubcategory

end Mod
