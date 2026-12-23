import Canon.AlgebraicGeometry.Stack.BettiSheaf
import Canon.ClassicalLanglands.LoopQuotient
import Canon.DerivedGeometry.QuotientPrestack
import Canon.Lemmas.ComplementaryLemmas.EllipticCurve
import Canon.MainEquivalence.PointValues
import Canon.StatementNotions.ChernForm
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.Data.Set.Prod
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# The Betti automorphic category

Let `C` be a smooth projective curve over `ℂ` and `G` an affine algebraic group. The Betti
automorphic category consists of the complexes of sheaves on the complex points of the stack `Bun_G`
of `G`-bundles on `C` whose singular support lies in the global nilpotent cone.

## Main definitions

* `ComplementaryLemmas.AutomorphicSheaf C H e`: the Betti automorphic category; its compact objects are
  `ComplementaryLemmas.WrappedSheaf C H e`.
* `ComplementaryLemmas.EllipticCharacterSheaf E H e`: the case of an elliptic curve.
* `ComplementaryLemmas.ArcEquivariantSheaf X e`: Betti sheaves on the loop space of a `G`-variety modulo
  the arc group.
-/

universe w w' u

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry HopfAlgebra
  LanglandsStatement Limits MonoidalCategory Opposite SatakeTheory.MainEquivalence StatementNotions
open DerivedGeometry.ClassicalPrestack
open scoped ContDiff Manifold

noncomputable section

namespace ComplementaryLemmas

section Automorphic

variable {C : Over (Spec (.of ℂ))} [IsSmoothProjectiveCurve C.hom]
  {H : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FiniteType ℂ H]

/-- Let `a` be a family of bundles over an affine scheme `S`, and `j : M → S(ℂ)` an open set of
smooth points. A real covector of `M` at `m` is *nilpotent* if it is the real part of the inverse
image of a covector of `Bun_G` at the bundle over `j m`, a Higgs field, which is nilpotent at every
point of the curve. -/
def IsNilpotentCovector {a : BunPoint C (hopfGroup ℂ H)} {n : ℕ} {M : Type 1} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (j : M → analyticPoints ((algSpec (.of ℂ)).obj (op a.algebra)))
    (p : Manifold.CotangentBundle (𝓡 n) M) : Prop :=
  ∃ (T : SchemeTorsor (hopfGroup ℂ H) (C ⊗ (algSpec (.of ℂ)).obj (op (.of ℂ ℂ))))
    (g : a ⟶ ⟨.of ℂ ℂ, T⟩)
    (ξ : Covector (X := bunStack C (hopfGroup ℂ H)) (⟨.of ℂ ℂ, T⟩ : BunPoint C (hopfGroup ℂ H))),
    (j p.proj).1 = ((algSpec (.of ℂ)).map g.map.op).left ∧
      (∀ {x : Over.mk (𝟙 (Spec (.of ℂ))) ⟶ C} {t : C.left.presheaf.stalk (ratPointImage x)}
        (ht : IsUniformizerAt x t), IsNilpotentAt ht ξ) ∧
      ∀ (v : TangentSpace (𝓡 n) p.proj) (D : tangentVectors g.map.hom),
        (∀ f, D.1 f = mvfderiv (𝓡 n)
          (regularFunction j (W := ⊤) (toSpecSections (k := ℂ) a.algebra f)) p.proj v) →
            p.snd v = (ξ.toFun g D).re

variable (C H) (e : Type) [Field e]
  [HasDerivedCategory.{w} (DiagramSheaf (complexPointDiagram (bunStack C (hopfGroup ℂ H)))
    (ULift.{1} e))]
  [∀ X : TopCat.{1}, HasDerivedCategory.{w'} (X.Sheaf (ModuleCat.{1} (ULift.{1} e)))]

/-- The complexes of sheaves on the complex points of the affine schemes `S → Bun_G` whose singular
support lies in the global nilpotent cone: for `S` smooth over `Bun_G`, every covector in the
micro-support of the complex on the manifold `S(ℂ)` is nilpotent. -/
def nilpotentSupport : ObjectProperty (DerivedCategory
    (DiagramSheaf (complexPointDiagram (bunStack C (hopfGroup ℂ H))) (ULift.{1} e))) := fun F =>
  ∀ a : BunPoint C (hopfGroup ℂ H), Algebra.FiniteType ℂ a.algebra →
    (bunStack C (hopfGroup ℂ H)).HasInfinitesimalLifting a →
      ∀ {n : ℕ} {M : Type 1} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
        [IsManifold (𝓡 n) ∞ M]
        (j : C(M, analyticPoints ((algSpec (.of ℂ)).obj (op a.algebra)))) (J),
        IsComplexStructure (𝓡 n) j J → MicrolocalSheaf.microSupport (𝓡 n)
          ((inverseImageOnPoints (𝒴 := bunStack C (hopfGroup ℂ H)) (ULift.{1} e) a j).obj F) ⊆
            {p | IsNilpotentCovector j p}

/-- The Betti automorphic category `Shv_N(Bun_G)` of a curve `C` over `ℂ` and `G = Spec H`: the
Betti sheaves of `e`-vector spaces on the stack `Bun_G` of `G`-bundles on `C` with singular support
in the global nilpotent cone. It is the homotopy category of the source's dg category. In the source
`G` is reductive.
See more: ben-zvi-nadler-betti, Definition 4.2.
See more: agkrrv-restricted-variation, §0.3.2, unnumbered.
See more: ben-zvi-sakellaridis-venkatesh-relative, §C.1.1, unnumbered.
Catalogue: rt-def-betti-automorphic-category-nilpotent-singular-support,
rt-def-betti-automorphic-category, rt-def-large-betti-automorphic-category-shv-n. -/
abbrev AutomorphicSheaf : Type _ :=
  ObjectProperty.FullSubcategory (C := BettiSheaf (bunStack C (hopfGroup ℂ H)) e) fun F =>
    nilpotentSupport C H e F.1

/-- The small Betti automorphic category `Shv_N^w(Bun_G)`: the compact objects `F` of
`Shv_N(Bun_G)`, those for which `Hom(F, -)` commutes with direct sums.
See more: ben-zvi-nadler-betti, Definition 4.2(2).
Catalogue: rt-def-small-betti-automorphic-category-shv-n-w. -/
abbrev WrappedSheaf : Type _ :=
  ObjectProperty.FullSubcategory (C := AutomorphicSheaf C H e) fun F =>
    ∀ J : Type 1, PreservesColimitsOfShape (Discrete J) (preadditiveCoyoneda.obj (op F))

/-- Elliptic character sheaves: the objects of the automorphic category `Shv_N(Bun_G(E))` of an
elliptic curve `E` over `ℂ`.
See more: ben-zvi-nadler-betti, Definition 4.18.
Catalogue: rt-def-elliptic-character-sheaf. -/
abbrev EllipticCharacterSheaf (E : EllipticCurve (.of ℂ)) (H : Type) [CommRing H] [HopfAlgebra ℂ H]
    [Algebra.FiniteType ℂ H] (e : Type) [Field e]
    [HasDerivedCategory.{w} (DiagramSheaf
      (complexPointDiagram (bunStack E.obj.right (hopfGroup ℂ H))) (ULift.{1} e))]
    [∀ X : TopCat.{1}, HasDerivedCategory.{w'} (X.Sheaf (ModuleCat.{1} (ULift.{1} e)))] : Type _ :=
  AutomorphicSheaf E.obj.right H e

end Automorphic

section LoopQuotient

/-- The algebra `R((t))` of Laurent series, as a functor of the algebra `R`. -/
def laurentSeriesFunctor (k : Type u) [CommRing k] : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k where
  obj R := .of k (LaurentSeries R)
  map f := CommAlgCat.ofHom (LaurentSeries.mapCoeffAlgHom f.hom)

/-- The loop space `X_F : R ↦ X(R((t)))` of a functor `X` on which the group `G = Spec H` acts, with
the action of the arc group `G_O : R ↦ G(R⟦t⟧)`. -/
def loopSpaceAction {k H : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H]
    (X : ActedFunctor (affineGroupFunctor k H)) : ActedFunctor (arcGroupFunctor k H) where
  space := laurentSeriesFunctor k ⋙ X.space
  act R := (X.act ((laurentSeriesFunctor k).obj R)).comp (ArcGroup.toLoopGroup k H R)
  natural {_ S} f g _ := (X.natural _ _ _).trans
    (congrArg (fun h => X.act ((laurentSeriesFunctor k).obj S) h _)
      (ConcreteCategory.congr_hom ((arcGroupToLoopGroup k H).naturality f) g).symm)

/-- The Betti category of `X_F/G_O`, for a variety `X` over `ℂ` with an action of `G = Spec H`: the
constructible Betti sheaves of `e`-vector spaces on the quotient prestack of the loop space of `X`
by the arc group. In the source `X` is an affine spherical variety, for which `X_F` has countably
many orbits. These are `*`-sheaves, compatible with inverse images `f⁻¹`; the source takes
`!`-sheaves by default and expects them to give an equivalent category.
See more: ben-zvi-sakellaridis-venkatesh-relative, §7.2, prose following the discreteness-of-orbits
box.
Catalogue: rt-def-betti-sheaf-category-x-f-g-o-defined-constructible-category. -/
abbrev ArcEquivariantSheaf {H : Type} [CommRing H] [HopfAlgebra ℂ H]
    (X : ActedFunctor (affineGroupFunctor ℂ H)) (e : Type) [Field e]
    [HasDerivedCategory.{w} (DiagramSheaf (complexPointDiagram (quotient (loopSpaceAction X)))
      (ULift.{1} e))] : Type _ :=
  (constructibleBettiSheaves (quotient (loopSpaceAction X)) e).FullSubcategory

end LoopQuotient

end ComplementaryLemmas

namespace Subgroup

variable {G : Type*} [Group G] (B : Subgroup G) {T : Type*} [CommGroup T] (π : B →* T)

/-- `Ǧ^f = {(g, x) ∈ Ǧ × Ǧ/B̌ | g x = x}`.
See more: bezrukavnikov-two-realizations-affine-hecke, §11.5, unnumbered.
Catalogue: rt-con-group-version-steinberg-variety-st-grp-t1-t2-fibers. -/
def fixedFlags : Set (G × G ⧸ B) := {q | q.1 • q.2 = q.2}

/-- The group Steinberg variety `St_grp = Ǧ^f ×_Ǧ Ǧ^f`.
See more: bezrukavnikov-two-realizations-affine-hecke, §11.5, unnumbered.
Catalogue: rt-con-group-version-steinberg-variety-st-grp-t1-t2-fibers. -/
abbrev GroupSteinberg : Type _ :=
  Function.Pullback (fun q : B.fixedFlags => q.1.1) (fun q : B.fixedFlags => q.1.1)

/-- `(g, hB̌) ∈ Ǧ^f` maps to `t ∈ Ť`: `π(h⁻¹ g h) = t` (independent of `h`).
See more: bezrukavnikov-two-realizations-affine-hecke, §11.5, unnumbered.
Catalogue: rt-con-group-version-steinberg-variety-st-grp-t1-t2-fibers. -/
def LiesOver (q : G × G ⧸ B) (t : T) : Prop :=
  ∃ h : G, (h : G ⧸ B) = q.2 ∧ ∃ hm : h⁻¹ * q.1 * h ∈ B, π ⟨_, hm⟩ = t

/-- The fibre `St^{t₁,t₂}_grp` of `St_grp → Ť × Ť` over `(t₁, t₂)`.
See more: bezrukavnikov-two-realizations-affine-hecke, §11.5, unnumbered.
Catalogue: rt-con-group-version-steinberg-variety-st-grp-t1-t2-fibers. -/
def groupSteinbergFiber (t₁ t₂ : T) : Set B.GroupSteinberg :=
  {s | B.LiesOver π s.1.1.1 t₁ ∧ B.LiesOver π s.1.2.1 t₂}

end Subgroup
