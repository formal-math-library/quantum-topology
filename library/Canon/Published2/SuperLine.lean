/-
The symmetric monoidal groupoid of ℤ/2-graded lines and its Γ-space.
-/
import Canon.Published2.GammaSpace.SumDiagram
import Canon.Published2.SuperLine.Tensor
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Data.ZMod.IntUnitsPower

/-!
# The Picard groupoid of graded lines

The `ℤ/2`-graded lines over a commutative ring `R` and their isomorphisms form a symmetric monoidal
groupoid, in which the exchange of two odd lines has the sign `-1`.  Over the integers the
automorphisms of a line are the two signs.

* `Published2.SuperLine.exchange`, `Published2.SuperLine.symmetric`: the exchange of two factors
  with the sign of Koszul, and the symmetric monoidal groupoid.
* `Published2.SuperLine.chains R`: the nerve of the groupoid, with the tensor product and the
  exchange, as a Γ-space.
-/

namespace Published2

open CategoryTheory MonoidalCategory HigherCat

universe u

namespace SuperLine

variable {R : Type u} [CommRing R]

/-- The **exchange** of two graded lines, with the sign of Koszul: the exchange of the factors of
the tensor product, multiplied by `-1` if both lines are odd.

See more: freed-hopkins-reflection-positivity-invertible-phases p.53 -/
def exchange (L M : SuperLine R) : L ⊗ M ≅ M ⊗ L :=
  (Groupoid.isoEquivHom _ _).symm
    ⟨add_comm L.degree M.degree, (-1 : ℤˣ) ^ (L.degree * M.degree) • β_ L.line M.line⟩

/-- The exchange of two graded lines as a map of modules. -/
theorem exchange_hom_iso_hom (L M : SuperLine R) : (exchange L M).hom.iso.hom =
    (((-1 : ℤˣ) ^ (L.degree * M.degree) : ℤˣ) : ℤ) • (β_ L.line M.line).hom :=
  rfl

/-- The **symmetric monoidal groupoid of graded lines**, with the sign of Koszul in the symmetry.

See more: freed-hopkins-reflection-positivity-invertible-phases p.53 -/
instance symmetric : SymmetricCategory (SuperLine R) where
  braiding := exchange
  braiding_naturality_right L M N f := Hom.ext <| Iso.ext <| by
    change L.line ◁ f.iso.hom ≫ (exchange L N).hom.iso.hom =
      (exchange L M).hom.iso.hom ≫ f.iso.hom ▷ L.line
    rw [exchange_hom_iso_hom, exchange_hom_iso_hom, f.degree_eq, Preadditive.comp_zsmul,
      Preadditive.zsmul_comp, BraidedCategory.braiding_naturality_right]
  braiding_naturality_left {L M} f N := Hom.ext <| Iso.ext <| by
    change f.iso.hom ▷ N.line ≫ (exchange M N).hom.iso.hom =
      (exchange L N).hom.iso.hom ≫ N.line ◁ f.iso.hom
    rw [exchange_hom_iso_hom, exchange_hom_iso_hom, f.degree_eq, Preadditive.comp_zsmul,
      Preadditive.zsmul_comp, BraidedCategory.braiding_naturality_left]
  hexagon_forward L M N := Hom.ext <| Iso.ext <| by
    change (α_ L.line M.line N.line).hom ≫ (exchange L (M ⊗ N)).hom.iso.hom ≫
      (α_ M.line N.line L.line).hom = (tensorRight N.line).map (exchange L M).hom.iso.hom ≫
        (α_ M.line L.line N.line).hom ≫ (tensorLeft M.line).map (exchange L N).hom.iso.hom
    simp only [exchange_hom_iso_hom, Functor.map_zsmul, Preadditive.comp_zsmul,
      Preadditive.zsmul_comp]
    rw [smul_smul, ← Units.val_mul, ← uzpow_add, ← mul_add, add_comm]
    exact congrArg _ (BraidedCategory.hexagon_forward L.line M.line N.line)
  hexagon_reverse L M N := Hom.ext <| Iso.ext <| by
    change (α_ L.line M.line N.line).inv ≫ (exchange (L ⊗ M) N).hom.iso.hom ≫
      (α_ N.line L.line M.line).inv = (tensorLeft L.line).map (exchange M N).hom.iso.hom ≫
        (α_ L.line N.line M.line).inv ≫ (tensorRight M.line).map (exchange L N).hom.iso.hom
    simp only [exchange_hom_iso_hom, Functor.map_zsmul, Preadditive.comp_zsmul,
      Preadditive.zsmul_comp]
    rw [smul_smul, ← Units.val_mul, ← uzpow_add, ← add_mul]
    exact congrArg _ (BraidedCategory.hexagon_reverse L.line M.line N.line)
  symmetry L M := Hom.ext <| Iso.ext <| by
    change (exchange L M).hom.iso.hom ≫ (exchange M L).hom.iso.hom = 𝟙 _
    rw [exchange_hom_iso_hom, exchange_hom_iso_hom, mul_comm M.degree, Preadditive.comp_zsmul,
      Preadditive.zsmul_comp, smul_smul, SymmetricCategory.symmetry, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, one_zsmul]
    rfl

/-- The **nerve of the groupoid of graded lines as a Γ-space**: the Γ-space of this symmetric
monoidal category, that is, the simplicial set of chains of isomorphisms of lines, with the tensor
product and the exchange.  A simplex over `⟨m⟩` is a chain of isomorphisms of sum diagrams; over
`⟨1⟩` a sum diagram is the same as a line.

See more: schwede-symmetric-spectra p.165
See more: freed-hopkins-reflection-positivity-invertible-phases p.53
Convention: the values are at the finite pointed sets `⟨m⟩ = {0, …, m}` alone. -/
def chains (R : Type u) [CommRing R] : SegalGamma ⥤ SSet.{u + 1} :=
  SumDiagram.gammaSpace (SuperLine R)

end SuperLine

end Published2
