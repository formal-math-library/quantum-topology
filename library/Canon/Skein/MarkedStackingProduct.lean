/-
The stacking product on the skein module of a marked surface.
-/
import Canon.Lemmas.Skein.MarkedStackingUnique

/-!
# The stacking product on the skein module of a marked surface

Two links of a marked surface `(F, B)` are multiplied by stacking: the product of `L₁` and `L₂`
is the union of a copy of `L₁` in the lower half of the thickened surface and a copy of `L₂` in
the upper half.  The classes of the links span the Kauffman bracket skein module `S(F, B)`, and
exactly one bilinear map on it has these values; it makes the skein module an algebra with the
class of the empty link as unit.

## Main definitions

* `Skein.MarkedSkeinModule.stackingProduct.stacked S₁ S₂`: the union of a copy of the set `S₁` in
  the lower half and a copy of the set `S₂` in the upper half of the thickened surface.
* `Skein.MarkedSkeinModule.stackingProduct o B R A`: the stacking product, as a bilinear map on
  the skein module of the marked surface `(F, B)`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F]

/-- The union of a copy of the subset `S₁` of the thickened surface `F × ℝ` in the lower half and
of a copy of the subset `S₂` in the upper half: the image of `S₁` under the change of heights
`(x, h) ↦ (x, -exp (-h))` together with the image of `S₂` under the change of heights
`(x, h) ↦ (x, exp h)`.  The two changes of heights are increasing and keep the points of the
surface; the copies lie at the negative and at the positive heights, so that they are disjoint
and the copy of `S₂` lies above the copy of `S₁`. -/
def MarkedSkeinModule.stackingProduct.stacked {F : Type*} (S₁ S₂ : Set (F × ℝ)) :
    Set (F × ℝ) :=
  (fun p : F × ℝ => (p.1, -Real.exp (-p.2))) '' S₁ ∪ (fun p : F × ℝ => (p.1, Real.exp p.2)) '' S₂

/-- The **stacking product** on the Kauffman bracket skein module `S(F, B)` of the marked
surface `(F, B)` over the commutative ring `R` at the unit `A`: the bilinear map which sends the
classes of two links `L₁` and `L₂` of `(F, B)` to the class of the link `L₁ · L₂`, the link whose
points are those of a copy of `L₁` in the lower half together with those of a copy of `L₂` in the
upper half of the thickened surface (`Skein.MarkedSkeinModule.stackingProduct.stacked`).  There
is exactly one bilinear map with these values
(`Skein.MarkedSkeinModule.existsUnique_bilinear_stacked`): the classes of the links span the
skein module, isotopic links have isotopic copies, and the skein relations are stable under
stacking.  It is the multiplication of the algebra structure of the skein module, for which the
class of the empty link is the unit.

See more: przytycki-sikora-skein-algebras-surfaces p.2
See more: le-quantum-teichmuller-trace-map p.11
Convention: the first factor is the lower one, as in Przytycki–Sikora (`L₂` on top of `L₁`; Lê stacks the first on top, the opposite algebra); the thickened surface is `F × ℝ`, its lower and upper halves the negative and the positive heights; `F` is any oriented manifold and `B` any set of its points. -/
def MarkedSkeinModule.stackingProduct (o : Manifold.Orientation I F) (B : Set F) (R : Type*)
    [CommRing R] (A : Rˣ) :
    MarkedSkeinModule o B R A →ₗ[R] MarkedSkeinModule o B R A →ₗ[R] MarkedSkeinModule o B R A :=
  Exists.choose (ExistsUnique.exists
    (show ∃! μ : MarkedSkeinModule o B R A →ₗ[R] MarkedSkeinModule o B R A →ₗ[R]
        MarkedSkeinModule o B R A,
      ∀ L₁ L₂ L : MarkedLink I B, L.1 = MarkedSkeinModule.stackingProduct.stacked L₁.1 L₂.1 →
        μ (MarkedSkeinModule.mk o R A L₁) (MarkedSkeinModule.mk o R A L₂) =
          MarkedSkeinModule.mk o R A L
    from MarkedSkeinModule.existsUnique_bilinear_stacked o B R A))

end Skein
