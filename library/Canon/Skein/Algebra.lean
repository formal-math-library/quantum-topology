/-
The skein algebra of an oriented surface: the skein module of the thickened surface with the
product given by stacking.
-/
import Canon.Skein.Module
import Canon.Manifold.Orientation.Prod
import Canon.Manifold3.MappingTorus
import Canon.Lemmas.Skein.HeightOrientation
import Canon.Lemmas.Skein.StackIsotopy
import Canon.Lemmas.Skein.StackRelations
import Canon.Lemmas.Skein.RelatorAlgebra

/-!
# Skein algebras of surfaces

For an oriented surface `F`, the skein module of the thickened surface `F × ℝ` carries a product:
two framed links are multiplied by placing the first above the second.  Up to isotopy this
stacking is associative and the empty link is a unit for it, so the isotopy classes of framed
links of `F × ℝ` form a monoid; the skein relations are stable under stacking, so the product
descends to the skein module and makes it an algebra over the ring of coefficients, the skein
algebra of `F`.

## Main definitions

* `Skein.thickenedOrientation o`: the orientation of `F × ℝ`, surface first, line upwards.
* `Skein.FramedLink.stack L₁ L₂`: the framed link `L₁` placed above the framed link `L₂`, and the
  instance `Monoid (Skein.LinkClass (I.prod 𝓘(ℝ, ℝ)) (F × ℝ))`.
* `Skein.SkeinAlgebra.mul o R A`: the product of the skein algebra, a bilinear map.
* The instances `Ring` and `Algebra R` on `Skein.SkeinModule (Skein.thickenedOrientation o) R A`,
  for which `Skein.SkeinAlgebra o R A` is a shorter name.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

namespace FramedLink

/-- The stack of two framed links in the thickened surface `F × ℝ`, the first above the second:
the link `L₁` is pushed to the positive heights by `(x, t) ↦ (x, exp t)`, the link `L₂` to the
negative heights by `(x, t) ↦ (x, -exp (-t))`, and the stack is the union of the two. -/
def stack (L₁ L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) where
  isManifold := L₁.isManifold
  t2Space := L₁.t2Space
  carrier := Prod.map id Height.up '' (L₁ : Set (F × ℝ)) ∪
    Prod.map id Height.down '' (L₂ : Set (F × ℝ))
  exists_bands := exists_bands_stack L₁ L₂

/-- The underlying set of a stack: the first link pushed up together with the second pushed
down. -/
theorem coe_stack (L₁ L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    (stack L₁ L₂ : Set (F × ℝ)) = Prod.map id Height.up '' (L₁ : Set (F × ℝ)) ∪
      Prod.map id Height.down '' (L₂ : Set (F × ℝ)) :=
  rfl

/-- Isotopic framed links have isotopic stacks with a given framed link below. -/
theorem stack_isotopic_left {L₁ L₁' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (h : L₁.IsotopicB L₁') :
    (stack L₁ L₂).IsotopicB (stack L₁' L₂) := by
  induction h with
  | rel _ _ h => exact Relation.EqvGen.rel _ _ (bandIsotopic_stack_left h rfl rfl)
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Isotopic framed links have isotopic stacks with a given framed link above. -/
theorem stack_isotopic_right (L₁ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ))
    {L₂ L₂' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)} (h : L₂.IsotopicB L₂') :
    (stack L₁ L₂).IsotopicB (stack L₁ L₂') := by
  induction h with
  | rel _ _ h => exact Relation.EqvGen.rel _ _ (bandIsotopic_stack_right h rfl rfl)
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Stacking is associative up to isotopy. -/
theorem stack_assoc_isotopic (L₁ L₂ L₃ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    (stack (stack L₁ L₂) L₃).IsotopicB (stack L₁ (stack L₂ L₃)) :=
  Relation.EqvGen.rel _ _ (bandIsotopic_stack_assoc rfl rfl)

/-- A framed link stacked above the empty link is isotopic to itself. -/
theorem stack_empty_isotopic [IsManifold I ∞ F] [T2Space F]
    (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    (stack L ∅).IsotopicB L :=
  Relation.EqvGen.rel _ _ (bandIsotopic_up (by simp [coe_stack]))

/-- A framed link stacked below the empty link is isotopic to itself. -/
theorem empty_stack_isotopic [IsManifold I ∞ F] [T2Space F]
    (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    (stack ∅ L).IsotopicB L :=
  Relation.EqvGen.rel _ _ (bandIsotopic_down (by simp [coe_stack]))

end FramedLink

/-- The monoid of isotopy classes of framed links in a thickened surface `F × ℝ`: the product of
the classes of `L₁` and `L₂` is the class of `L₁` stacked above `L₂`, and the unit is the class
of the empty link. -/
instance LinkClass.instMonoid [IsManifold I ∞ F] [T2Space F] :
    Monoid (LinkClass (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) where
  mul := Quotient.map₂ FramedLink.stack fun L₁ L₁' h₁ L₂ L₂' h₂ =>
    Relation.EqvGen.trans _ _ _ (FramedLink.stack_isotopic_left L₂ h₁)
      (FramedLink.stack_isotopic_right L₁' h₂)
  one := Quotient.mk _ ∅
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun L₁ L₂ L₃ =>
    Quotient.sound (FramedLink.stack_assoc_isotopic L₁ L₂ L₃)
  one_mul a := Quotient.inductionOn a fun L => Quotient.sound (FramedLink.empty_stack_isotopic L)
  mul_one a := Quotient.inductionOn a fun L => Quotient.sound (FramedLink.stack_empty_isotopic L)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ F]

/-- The orientation of the thickened surface `F × ℝ` given by an orientation of `F`: the product
of the orientation of `F` and the orientation of the line in which `1` is positive.  A positive
basis of a tangent space of `F` followed by the upward vertical vector is a positive basis.

See more: standard textbooks
Convention: the surface comes first and the line is oriented upwards, by increasing heights. -/
def thickenedOrientation (o : Manifold.Orientation I F) :
    Manifold.Orientation (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) :=
  o.prod Manifold3.realLine

/-- A height change `(x, t) ↦ (x, h t)` with positive derivative preserves the orientation of the
thickened surface. -/
theorem thickenedOrientation_preserves_prodMap_id (o : Manifold.Orientation I F) {h : ℝ → ℝ}
    (hh : Differentiable ℝ h) (hd : ∀ t, 0 < deriv h t) :
    (thickenedOrientation o).Preserves (thickenedOrientation o) (Prod.map (id : F → F) h) :=
  Height.preserves_prodMap_id o _ hh hd

/-- The skein module of the thickened surface `F × ℝ` of an oriented surface `F`, under the name
it bears as an algebra. -/
abbrev SkeinAlgebra (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ) : Type _ :=
  SkeinModule (thickenedOrientation o) R A

namespace SkeinAlgebra

variable (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ) [T2Space F]

/-- The submodule of skein relations of the thickened surface is stable under left translation by
the class of a framed link: placing a fixed framed link above all links of a skein relation gives
a skein relation. -/
theorem mapDomain_mul_left_mem (q : LinkClass (I.prod 𝓘(ℝ, ℝ)) (F × ℝ))
    (x : LinkClass (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) →₀ R)
    (hx : x ∈ skeinSubmodule (thickenedOrientation o) R A) :
    Finsupp.mapDomain (q * ·) x ∈ skeinSubmodule (thickenedOrientation o) R A := by
  have ho := thickenedOrientation_preserves_prodMap_id o Height.differentiable_down
    Height.deriv_down_pos
  refine RelatorAlgebra.mapDomain_mem_span (skeinRelators (thickenedOrientation o) R A) (q * ·)
    (fun ρ hρ => ?_) x hx
  induction q using Quotient.ind with | _ Q =>
  rcases hρ with ⟨Lp, L0, Li, h, rfl⟩ | ⟨L, L', h, rfl⟩
  · refine Submodule.subset_span (Or.inl ⟨Q.stack Lp, Q.stack L0, Q.stack Li,
      h.stack_right ho rfl rfl rfl, ?_⟩)
    exact RelatorAlgebra.mapDomain_single_sub_smul_sub_smul _ _ _ _ _ _
  · refine Submodule.subset_span (Or.inr ⟨Q.stack L, Q.stack L', h.stack_right ho rfl rfl, ?_⟩)
    exact RelatorAlgebra.mapDomain_single_add_smul _ _ _ _

/-- The submodule of skein relations of the thickened surface is stable under right translation
by the class of a framed link: placing a fixed framed link below all links of a skein relation
gives a skein relation. -/
theorem mapDomain_mul_right_mem (q : LinkClass (I.prod 𝓘(ℝ, ℝ)) (F × ℝ))
    (x : LinkClass (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) →₀ R)
    (hx : x ∈ skeinSubmodule (thickenedOrientation o) R A) :
    Finsupp.mapDomain (· * q) x ∈ skeinSubmodule (thickenedOrientation o) R A := by
  have ho := thickenedOrientation_preserves_prodMap_id o Height.differentiable_up
    Height.deriv_up_pos
  refine RelatorAlgebra.mapDomain_mem_span (skeinRelators (thickenedOrientation o) R A) (· * q)
    (fun ρ hρ => ?_) x hx
  induction q using Quotient.ind with | _ Q =>
  rcases hρ with ⟨Lp, L0, Li, h, rfl⟩ | ⟨L, L', h, rfl⟩
  · refine Submodule.subset_span (Or.inl ⟨Lp.stack Q, L0.stack Q, Li.stack Q,
      h.stack_left ho rfl rfl rfl, ?_⟩)
    exact RelatorAlgebra.mapDomain_single_sub_smul_sub_smul _ _ _ _ _ _
  · refine Submodule.subset_span (Or.inr ⟨L.stack Q, L'.stack Q, h.stack_left ho rfl rfl, ?_⟩)
    exact RelatorAlgebra.mapDomain_single_add_smul _ _ _ _

/-- The product of the skein algebra of a surface, as a bilinear map on the skein module of the
thickened surface: the product of the classes of two framed links `L₁` and `L₂` is the class of
the stack of `L₁` above `L₂` (`Skein.FramedLink.stack`).  It is induced on the quotient by the
skein relations from the convolution product of the free module on the monoid of isotopy classes
under stacking.  With this product and the class of the empty link as unit, the skein module of
the thickened surface is the Kauffman bracket skein algebra of the surface.

See more: frohman-gelca-torus p.2
See more: przytycki-sikora p.12
See more: abdiel-frohman-frobenius p.3
Convention: the first factor of a product lies at positive heights, above the second; the thickened surface is the product of the surface with the whole real line, in place of an interval of heights. -/
def mul : SkeinModule (thickenedOrientation o) R A →ₗ[R]
    SkeinModule (thickenedOrientation o) R A →ₗ[R] SkeinModule (thickenedOrientation o) R A :=
  RelatorAlgebra.mul (skeinSubmodule (thickenedOrientation o) R A) (mapDomain_mul_left_mem o R A)
    (mapDomain_mul_right_mem o R A)

/-- The skein module of a thickened surface is a ring, the skein algebra of the surface: the
product is the stacking product `Skein.SkeinAlgebra.mul` and the unit is the class of the empty
link. -/
instance : Ring (SkeinModule (thickenedOrientation o) R A) where
  mul x y := mul o R A x y
  one := SkeinModule.mk (thickenedOrientation o) R A ∅
  left_distrib x y z := map_add (mul o R A x) y z
  right_distrib x y z := LinearMap.map_add₂ (mul o R A) x y z
  zero_mul x := LinearMap.map_zero₂ (mul o R A) x
  mul_zero x := map_zero (mul o R A x)
  mul_assoc := RelatorAlgebra.mul_mul_eq _ _ _
  one_mul := RelatorAlgebra.mk_one_mul _ _ _
  mul_one := RelatorAlgebra.mul_mk_one _ _ _

/-- The skein algebra of a surface is an algebra over the ring of coefficients, with the scalar
action of the module structure. -/
instance : Algebra R (SkeinModule (thickenedOrientation o) R A) :=
  Algebra.ofModule (fun r x y => LinearMap.map_smul₂ (mul o R A) r x y)
    (fun r x y => map_smul (mul o R A x) r y)

end SkeinAlgebra

end Skein
