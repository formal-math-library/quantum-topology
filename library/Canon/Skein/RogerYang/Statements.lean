/-
The product of the skein algebra of arcs and links.
-/
import Canon.Skein.RogerYang

/-!
# The skein algebra of arcs and links

Stacking induces an associative product with unit the empty link on the skein module of arcs and
links, and the variables of the punctures are central and invertible in it.

## Main statements

* `Skein.RogerYang.existsUnique_stacking_product`: the well-defined algebra.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]

/-- **The skein algebra of arcs and links is well defined.**  For an oriented surface with a
finite set `V` of punctures, over any commutative ring with a unit `s` for `q ^ (1/2)` and a unit
`u v` for each puncture, so in particular over the Laurent polynomials in `q ^ (1/2)` and the
punctures, exactly one bilinear product on the skein module sends the classes of `α` and `β` to
the class of `α` stacked above `β`.  It is associative, the class of the empty link is its unit,
and each puncture variable gives a central element with inverse given by the inverse variable.

Catalogue: qt-thm-w-the-rogeryang-skein-algebra-of-arcs-and-links-is
First proved or stated (we believe): Roger, Yang (2011), The skein algebra of arcs and links and the decorated Teichmüller space. -/
theorem existsUnique_stacking_product (o : Manifold.Orientation (𝓡 2) Sbar) {V : Set Sbar}
    (hV : V.Finite) (R : Type*) [CommRing R] (s : Rˣ) (u : V → Rˣ) :
    ∃! mul : SkeinModule o R s u →ₗ[R] SkeinModule o R s u →ₗ[R] SkeinModule o R s u,
      (∀ α β : Link V,
        mul (SkeinModule.mk o R s u α) (SkeinModule.mk o R s u β) =
          SkeinModule.mk o R s u (α.stack β)) ∧
      (∀ x y z, mul (mul x y) z = mul x (mul y z)) ∧
      (∀ x, mul (SkeinModule.mk o R s u (Link.empty V)) x = x ∧
        mul x (SkeinModule.mk o R s u (Link.empty V)) = x) ∧
      ∀ v : V,
        let e : Rˣ → SkeinModule o R s u := fun a => (a : R) • SkeinModule.mk o R s u (Link.empty V)
        (∀ x, mul (e (u v)) x = mul x (e (u v)) ∧ mul (e (u v)) x = (u v : R) • x) ∧
          mul (e (u v)) (e (u v)⁻¹) = SkeinModule.mk o R s u (Link.empty V) :=
  sorry

end Skein.RogerYang
