import Canon.AlgebraicGeometry.CharacterVariety.Basic

/-!
# The hyperelliptic involution on the group of the surface of genus two

The closed surface of genus two is the union of two handles along a separating curve. Its
hyperelliptic involution turns each of the handles, and the separating curve, by half a turn. This
file gives an automorphism of the surface group that it induces, by the images of the generators.

## Main definitions

* `Published3.hyperellipticImage`: the images of the standard generators.
-/

namespace Published3

/-- The images of the standard generators `a₁`, `b₁`, `a₂`, `b₂` of the group of the closed surface
of genus two under an automorphism induced by the **hyperelliptic involution**. Every generator is
inverted, and the inverse is conjugated by `b₁ a₁` on the first handle and by `a₂ b₂` on the second,
so that the separating curve `[a₁, b₁] = [a₂, b₂]⁻¹` is fixed.

See more: B. Farb and D. Margalit, A Primer on Mapping Class Groups, Section 3.4
Convention: the involution determines the automorphism up to inner ones; the one chosen here fixes `[a₁, b₁] = a₁ b₁ a₁⁻¹ b₁⁻¹`, on which the base point lies. -/
def hyperellipticImage (x : Fin 2 ⊕ Fin 2) : SurfaceGroup 2 :=
  MulAut.conj (![PresentedGroup.of (.inr 0) * PresentedGroup.of (.inl 0),
    PresentedGroup.of (.inl 1) * PresentedGroup.of (.inr 1)] (x.elim id id)) (PresentedGroup.of x)⁻¹

end Published3
