import Canon.AlgebraicGeometry.Group.Linear.Torus
import Canon.AlgebraicGeometry.Group.Reductive
import Canon.AlgebraicGeometry.Group.Representation
import Canon.AlgebraicGeometry.IndCoh.Basic
import Canon.AlgebraicGeometry.Perverse.SixFunctor
import Canon.DerivedGeometry.QuotientPrestack
import Canon.RepresentationTheory.GeometricLanglands.AffineHecke
import Canon.RepresentationTheory.Soergel.Diagrammatic.GraphCategory.Generators
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Grp
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.CategoryTheory.ObjectProperty.Extensions
import Mathlib.CategoryTheory.Quotient.Linear

universe w v u v₁ u₁ v₂ u₂

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

namespace ComplementaryLemmas

/-- The trivial torsors of an affine group `G` over the affine schemes, that is, the points of the
classifying prestack of `G`. A morphism between them is a homomorphism of algebras with an element
of `G`. -/
abbrev TrivialTorsor (G : CommAlgCat.{0} ℂ ⥤ GrpCat.{0}) : Type 1 :=
  DerivedGeometry.ActedFunctor.QuotientPoint (DerivedGeometry.ActedFunctor.point G)

/-- For a homomorphism `ι : H ⟶ G` of affine groups, an object `X` of a category `C` of stacks over
`BG` is the quotient `H/H` of `H` by conjugation, the stack of the `H`-torsors with an automorphism.
This is said in terms of the morphisms to `X` from the affine schemes with the trivial `G`-torsor.
An element of `H` gives such a morphism, the trivial `H`-torsor with this automorphism. A morphism
of trivial `G`-torsors takes the point of `h` to the point of `h'` exactly if it comes from an
element of `H` that conjugates `h` to `h'`, and every point is of this form on a flat covering.
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, §3.1, p. 9.
Catalogue: rt-def-unipotent-completed-unipotent-steinberg-stacks-affine-hecke-. -/
structure ConjugationQuotient {C : Type u} [Category.{v} C] {G H : CommAlgCat.{0} ℂ ⥤ GrpCat.{0}}
    (torsor : (TrivialTorsor G)ᵒᵖ ⥤ C) (ι : H ⟶ G) (X : C) where
  /-- The trivial `H`-torsor with an automorphism. -/
  point (a : TrivialTorsor G) (h : H.obj a.base) : torsor.obj (.op a) ⟶ X
  map_comp_point_eq_iff {a b : TrivialTorsor G} (f : a ⟶ b) (h : H.obj a.base) (h' : H.obj b.base) :
    torsor.map f.op ≫ point a h = point b h' ↔
      ∃ y, (ι.app b.base).hom y = f.elem ∧ y * (H.map f.base).hom h * y⁻¹ = h'
  exists_point {a : TrivialTorsor G} (x : torsor.obj (.op a) ⟶ X) :
    ∃ (b : TrivialTorsor G) (f : a ⟶ b), f.base.hom.toRingHom.FaithfullyFlat ∧
      f.base.hom.toRingHom.FinitePresentation ∧ ∃ h, torsor.map f.op ≫ x = point b h

end ComplementaryLemmas

namespace AlgebraicGeometry

open AffineGroupScheme

/-- Springer data for a complex reductive group `G^∨` with a Borel subgroup `B^∨` and the universal
Cartan group `H^∨`, as classical stacks in `C`: `B^∨/B^∨ = Loc_{B^∨}(S¹)`,
`G^∨/G^∨ = Loc_{G^∨}(S¹)`, the Grothendieck–Springer map between them, the unipotent locus
`Ñ^∨/G^∨ = U^∨/B^∨ ↪ B^∨/B^∨`, for the kernel `U^∨` of `B^∨ → H^∨`, and the formal completion
`N̂^∨/G^∨ → B^∨/B^∨` along it (both monomorphisms).

All of these are representable over `BG^∨`: they are the quotients by `G^∨` of schemes or formal
schemes on which `G^∨` acts. So `C` is a category of stacks over `BG^∨`, and its morphisms form
sets.
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, §3.7, prose, p. 14.
Catalogue: rt-def-unipotent-completed-unipotent-steinberg-stacks-affine-hecke-. -/
structure SpringerDatum (C : Type u) [Category.{v} C] where
  /-- `G^∨`. -/
  group : CommAlgCat.{0} ℂ ⥤ GrpCat.{0}
  [isCorepresentable : (group ⋙ forget GrpCat).IsCorepresentable]
  isReductive : AlgebraicGroup.IsReductive group
  isConnected : IsConnected group
  /-- `B^∨`. -/
  borelSubgroup : ClosedSubgroup group
  isBorel : borelSubgroup.IsBorel
  /-- `H^∨ = B^∨/[B^∨, B^∨]`. -/
  cartan : CommAlgCat.{0} ℂ ⥤ CommGrpCat.{0}
  /-- `B^∨ → H^∨`. -/
  toCartan : borelSubgroup.group ⟶ cartan ⋙ forget₂ CommGrpCat GrpCat
  isQuotient : AlgebraicGroup.IsQuotientByDerivedGroup toCartan
  /-- The affine schemes with the trivial `G^∨`-torsor, as stacks over `BG^∨`. -/
  torsor : (ComplementaryLemmas.TrivialTorsor group)ᵒᵖ ⥤ C
  /-- `B^∨/B^∨`. -/
  borel : C
  borelQuotient : ComplementaryLemmas.ConjugationQuotient torsor borelSubgroup.ι borel
  /-- `G^∨/G^∨`. -/
  adjoint : C
  adjointQuotient : ComplementaryLemmas.ConjugationQuotient torsor (𝟙 group) adjoint
  /-- The Grothendieck–Springer map `B^∨/B^∨ → G^∨/G^∨`. -/
  springer : borel ⟶ adjoint
  point_springer (a : ComplementaryLemmas.TrivialTorsor group) (h : borelSubgroup.group.obj a.base) :
    borelQuotient.point a h ≫ springer =
      adjointQuotient.point a ((borelSubgroup.ι.app a.base).hom h)
  /-- `Ñ^∨/G^∨`. -/
  unipotent : C
  /-- `Ñ^∨/G^∨ ↪ B^∨/B^∨`. -/
  unipotentι : unipotent ⟶ borel
  [mono_unipotentι : Mono unipotentι]
  /-- A point of `B^∨/B^∨` is in the unipotent locus if it comes from elements of `U^∨`. -/
  exists_unipotent_iff {a : ComplementaryLemmas.TrivialTorsor group} (x : torsor.obj (.op a) ⟶ borel) :
    (∃ y, y ≫ unipotentι = x) ↔ ∀ (b : ComplementaryLemmas.TrivialTorsor group) (f : a ⟶ b) h,
      torsor.map f.op ≫ x = borelQuotient.point b h → (toCartan.app b.base).hom h = 1
  /-- `N̂^∨/G^∨`, completed at the unipotent locus. -/
  completed : C
  /-- `N̂^∨/G^∨ → B^∨/B^∨`. -/
  completedι : completed ⟶ borel
  [mono_completedι : Mono completedι]
  /-- A point of `B^∨/B^∨` is in the completion if it is in the unipotent locus over reduced
  rings. -/
  exists_completed_iff {a : ComplementaryLemmas.TrivialTorsor group} (x : torsor.obj (.op a) ⟶ borel) :
    (∃ y, y ≫ completedι = x) ↔ ∀ (b : ComplementaryLemmas.TrivialTorsor group) (f : a ⟶ b),
      _root_.IsReduced b.base → ∃ y, y ≫ unipotentι = torsor.map f.op ≫ x
  /-- `Ñ^∨/G^∨ → N̂^∨/G^∨`. -/
  toCompleted : unipotent ⟶ completed
  toCompleted_comp : toCompleted ≫ completedι = unipotentι

namespace DerivedGeometry

variable {C : Type u} [Category.{v} C] (G : DerivedGeometry.{v, u, v₂, u₂} C)
  (S : SpringerDatum C)

/-- The Grothendieck–Steinberg stack
`St_{G^∨} = B^∨/B^∨ ×^L_{G^∨/G^∨} B^∨/B^∨ ≃ Loc_{G^∨}(Cyl, ∂Cyl)`.
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, §3.7, prose, p. 14.
Catalogue: rt-con-concatenation-e1-algebra-structure-cylinder-steinberg-stack-. -/
abbrev steinbergStack : G.DSch _⦋0⦌ := G.derivedFiberProduct S.springer S.springer

/-- The unipotent Steinberg stack `St^u_{G^∨} = Ñ^∨/G^∨ ×^L_{G^∨/G^∨} Ñ^∨/G^∨`.
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, §3.7, prose, p. 14.
Catalogue: rt-def-unipotent-completed-unipotent-steinberg-stacks-affine-hecke-. -/
def unipotentSteinbergStack : G.DSch _⦋0⦌ :=
  G.derivedFiberProduct (S.unipotentι ≫ S.springer) (S.unipotentι ≫ S.springer)

/-- The completed unipotent Steinberg stack `St^û_{G^∨} = N̂^∨/G^∨ ×^L_{G^∨/G^∨} N̂^∨/G^∨`.
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, §3.7, prose, p. 14.
Catalogue: rt-def-unipotent-completed-unipotent-steinberg-stacks-affine-hecke-. -/
def completedSteinbergStack : G.DSch _⦋0⦌ :=
  G.derivedFiberProduct (S.completedι ≫ S.springer) (S.completedι ≫ S.springer)

/-- The unipotent affine Hecke category `H^u_{G^∨} = Coh(St^u_{G^∨})`.
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, §3.7, prose, p. 14.
Catalogue: rt-def-unipotent-completed-unipotent-steinberg-stacks-affine-hecke-. -/
abbrev unipotentAffineHecke : Type u₂ := G.DGCoh (G.hoObj (G.unipotentSteinbergStack S))

/-- The completed unipotent affine Hecke category `H^û_{G^∨} = Coh(St^û_{G^∨})`.
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, §3.7, prose, p. 14.
Catalogue: rt-def-unipotent-completed-unipotent-steinberg-stacks-affine-hecke-. -/
abbrev completedAffineHecke : Type u₂ := G.DGCoh (G.hoObj (G.completedSteinbergStack S))

/-- The affine Hecke category `H_{G^∨} = Coh(St_{G^∨})`.
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, §3.7, prose, p. 14.
Catalogue: rt-con-concatenation-e1-algebra-structure-cylinder-steinberg-stack-. -/
abbrev affineHecke : Type u₂ := G.DGCoh (G.hoObj (G.steinbergStack S))

/-- The concatenation E₁-structure on `St_{G^∨}` and `H_{G^∨}`, on the homotopy category: a
monoidal structure on `D(St)` whose tensor bifunctor is (naturally isomorphic to) the convolution
along the concatenation correspondence `St × St ← St ×_{B^∨/B^∨} St → St`, with `Coh(St)` closed
under it.
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, §3.7, prose, p. 14.
Catalogue: rt-con-concatenation-e1-algebra-structure-cylinder-steinberg-stack-. -/
structure SteinbergConcatenation where
  /-- The monoidal structure on `D(St)`. -/
  monoidal : MonoidalCategory (G.qcoh.D (G.hoObj (G.steinbergStack S)))
  /-- The tensor bifunctor is the convolution `pr₁₃_*(pr₁₂^* F₁ ⊗ pr₂₃^* F₂)`, naturally in
  `F₁` and `F₂`. -/
  tensorIso : @curriedTensor _ _ monoidal ≅ G.selfIntersectionConvolution S.springer
  isCoh_tensor {F₁ F₂ : G.qcoh.D (G.hoObj (G.steinbergStack S))} :
    G.isCoh _ F₁ → G.isCoh _ F₂ → G.isCoh _ (monoidal.tensorObj F₁ F₂)
  isCoh_unit : G.isCoh _ monoidal.tensorUnit

variable {G S}

/-- Surface operators: for `(S, ∂S)` with a boundary circle, `Coh(Loc_{G^∨}(S, ∂S))` as an
E₁-module over `H_{G^∨}`, on homotopy categories: a monoidal left action of `D(St)` on
`D(Loc(S, ∂S))` whose action bifunctor is (naturally isomorphic to) `glue_*(pr_St^* F ⊗ pr^* M)`
along the gluing correspondence `St ×_{B^∨/B^∨} Loc(S, ∂S) → Loc(S, ∂S)` (over the restriction
to the boundary circle), the glued local system restricting to the boundary circle through the
first projection of `St`, with `Coh` preserved.
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, §3.7, prose, p. 14.
Catalogue: rt-con-e1-module-structure-coh-affine-hecke-category. -/
structure SurfaceOperator (T : G.SteinbergConcatenation S) where
  /-- `Loc_{G^∨}(S, ∂S)`. -/
  surface : G.DSch _⦋0⦌
  /-- Restriction to the boundary circle `S¹ ⊂ ∂S`, with its `B^∨`-reduction. -/
  restrict : G.DSch.Edge surface (G.inclObj S.borel)
  /-- The gluing map `St ×_{B^∨/B^∨} Loc(S, ∂S) → Loc(S, ∂S)`. -/
  glue : G.DSch.Edge (SSet.cubeCorner (G.fiberSquare
    (derivedFiberProduct.snd G S.springer S.springer) restrict) ∅) surface
  /-- The glued local system restricts to the boundary circle through the first projection of
  `St`: gluing is concatenation. -/
  glue_restrict : G.hoHom glue ≫ G.hoHom restrict =
    G.hoHom (G.fiberFst (derivedFiberProduct.snd G S.springer S.springer) restrict) ≫
      G.hoHom (derivedFiberProduct.fst G S.springer S.springer)
  /-- The action. -/
  action : @MonoidalLeftAction (G.qcoh.D (G.hoObj (G.steinbergStack S)))
    (G.qcoh.D (G.hoObj surface)) _ _ T.monoidal
  /-- The action bifunctor is convolution along the gluing correspondence, naturally in `F`
  and `M`. -/
  actionIso : letI := T.monoidal; letI := action; MonoidalLeftAction.curriedAction _ _ ≅
    G.qcoh.pull (G.hoHom (G.fiberFst (derivedFiberProduct.snd G S.springer S.springer)
      restrict)) ⋙ G.qcoh.tensor _ ⋙
      (Functor.whiskeringLeft _ _ _).obj (G.qcoh.pull (G.hoHom
        (G.fiberSnd (derivedFiberProduct.snd G S.springer S.springer) restrict))) ⋙
      (Functor.whiskeringRight _ _ _).obj (G.qcoh.push (G.hoHom glue))
  isCoh_action {F : G.qcoh.D (G.hoObj (G.steinbergStack S))} {M : G.qcoh.D (G.hoObj surface)} :
    G.isCoh _ F → G.isCoh _ M → G.isCoh _ (action.actionObj F M)

/-- The action `F · M` of a surface operator.
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, §3.7, prose, p. 14.
Catalogue: rt-con-e1-module-structure-coh-affine-hecke-category. -/
abbrev SurfaceOperator.act {T : G.SteinbergConcatenation S} (O : SurfaceOperator T)
    (F : G.qcoh.D (G.hoObj (G.steinbergStack S))) (M : G.qcoh.D (G.hoObj O.surface)) :
    G.qcoh.D (G.hoObj O.surface) :=
  O.action.actionObj F M

end DerivedGeometry

end AlgebraicGeometry

namespace CategoryTheory.Triangulated.PerverseFourFunctorFormalism

open Pretriangulated

variable {S : Type u} [Category.{v} S] [CartesianMonoidalCategory S] [BraidedCategory S]
  {D : S → Type u₁} [∀ X, Category.{v₁} (D X)] [∀ X, Preadditive (D X)]
  [∀ X, HasZeroObject (D X)] [∀ X, HasShift (D X) ℤ]
  [∀ X (n : ℤ), (shiftFunctor (D X) n).Additive] [∀ X, Pretriangulated (D X)]
  (P : PerverseFourFunctorFormalism S D) (A : S) {X : S}

/-- `P_mon ⊆ Perv(X)`: for an action `γ : A × X → X` (unital and associative, `ModObj A X`) of
a torus `A` (a commutative group object) on `X`, the unipotently monodromic perverse sheaves:
the objects `M` of the heart `Perv(X)` of the perverse t-structure on `D(X)` lying in every
class `Q` that contains the `A`-equivariant perverse sheaves (`γ^* N ≅ pr₂^* N`) and is closed
under extensions in `Perv(X)` (distinguished triangles with all three vertices in the heart),
i.e. the iterated extensions of `A`-equivariant perverse sheaves.
See more: Bezrukavnikov, On two geometric realizations of an affine Hecke algebra, §9.3.1, p. 44.
Catalogue: rt-def-unipotently-monodromic-perverse-sheaves. -/
def unipotentlyMonodromic [GrpObj A] [IsCommMonObj A] [ModObj A X] : ObjectProperty (D X) :=
  fun M => (P.perverse X).heart M ∧ ∀ Q : ObjectProperty (D X),
    (∀ N, (P.perverse X).heart N → Nonempty ((P.pullback (ModObj.smul (M := A) (X := X))).obj N ≅
      (P.pullback (snd A X)).obj N) → Q N) →
    (∀ T ∈ distTriang (D X), (P.perverse X).heart T.obj₁ → (P.perverse X).heart T.obj₂ →
      (P.perverse X).heart T.obj₃ → Q T.obj₁ → Q T.obj₃ → Q T.obj₂) → Q M

end CategoryTheory.Triangulated.PerverseFourFunctorFormalism

namespace CoxeterMatrix.Realization

open CategoryTheory.Preadditive

variable {k : Type*} [CommRing k] {n : ℕ}

variable (k n) in
/-- `e₁ = x₁ + ⋯ + x_{n+1} ∈ R = k[x₁, …, x_{n+1}]`.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §4.6, prose (unnumbered).
Catalogue: rt-def-e1-quotient-dc1. -/
def firstElementarySymmetric : SymmetricAlgebra k (Module.Dual k (Fin (n + 1) → k)) :=
  ∑ i, SymmetricAlgebra.ι k _ (LinearMap.proj (R := k) (φ := fun _ ↦ k) i)

namespace DiagrammaticHeckeModel

variable [IsDomain k] {P : (CoxeterMatrix.A n).Realization k (Fin (n + 1) → k)}
  (hP : ∀ i, P.coroot i = Pi.single i.castSucc 1 - Pi.single i.succ 1 ∧
    P.root i = LinearMap.proj (R := k) (φ := fun _ ↦ k) i.castSucc -
      LinearMap.proj (R := k) (φ := fun _ ↦ k) i.succ)
  {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A n) W)

/-- `e₁ · id_X`: the box `e₁` in the region left of `X`.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §4.6, prose (unnumbered).
Catalogue: rt-def-e1-quotient-dc1. -/
def e1Action (X : EliasKhovanovCategory P hP cs) : X ⟶ X :=
  (λ_ X).inv ≫ (ComplementaryLemmas.GraphCategory.box P cs (firstElementarySymmetric k n) :
    𝟙_ (EliasKhovanovCategory P hP cs) ⟶ 𝟙_ _) ▷ X ≫ (λ_ X).hom

/-- The ideal `(e₁)` of `DC₁`: `f ~ g` when `f - g = e₁ · h`.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §4.6, prose (unnumbered).
Catalogue: rt-def-e1-quotient-dc1. -/
def e1Ideal : HomRel (EliasKhovanovCategory P hP cs) :=
  fun X _ f g => ∃ h, f - g = e1Action hP cs X ≫ h

/-- `(e₁)` is a congruence (`e₁ · id` is natural).
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §4.6, prose (unnumbered).
Catalogue: rt-def-e1-quotient-dc1. -/
instance : Congruence (e1Ideal hP cs) where
  equivalence :=
    { refl := fun _ => ⟨0, by simp only [sub_self, Limits.comp_zero]⟩
      symm := fun ⟨h, e⟩ => ⟨-h, by rw [comp_neg, ← e, neg_sub]⟩
      trans := fun ⟨h₁, e₁⟩ ⟨h₂, e₂⟩ =>
        ⟨h₁ + h₂, by rw [comp_add, ← e₁, ← e₂, sub_add_sub_cancel]⟩ }
  comp_left {X Y _} f _ _ := fun ⟨h, e⟩ => ⟨f ≫ h, by
    have nat : f ≫ e1Action hP cs Y = e1Action hP cs X ≫ f := by
      simp only [e1Action, Category.assoc]
      rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, leftUnitor_naturality]
    rw [← comp_sub, e, ← Category.assoc, nat, Category.assoc]⟩
  comp_right g := fun ⟨h, e⟩ => ⟨h ≫ g, by rw [← sub_comp, e, Category.assoc]⟩

/-- The e₁-quotient `DC₁/(e₁)`: `DC₁` with `e₁ = 0`.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §4.6, prose (unnumbered).
Catalogue: rt-def-e1-quotient-dc1. -/
abbrev E1Quotient : Type _ := CategoryTheory.Quotient (e1Ideal hP cs)

/-- `DC₁/(e₁)` is preadditive.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §4.6, prose (unnumbered).
Catalogue: rt-def-e1-quotient-dc1. -/
instance : Preadditive (E1Quotient hP cs) :=
  Quotient.preadditive _ fun _ _ f₁ f₂ g₁ g₂ ⟨h, e⟩ ⟨h', e'⟩ =>
    ⟨h + h', by rw [comp_add, ← e, ← e']; abel⟩

/-- `DC₁ ⥤ DC₁/(e₁)` is additive.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §4.6, prose (unnumbered).
Catalogue: rt-def-e1-quotient-dc1. -/
instance : (Quotient.functor (e1Ideal hP cs)).Additive :=
  Quotient.functor_additive _ _

/-- `DC₁/(e₁)` is `k`-linear.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §4.6, prose (unnumbered).
Catalogue: rt-def-e1-quotient-dc1. -/
instance : Linear k (E1Quotient hP cs) :=
  Quotient.linear k _ fun a _ _ f₁ f₂ ⟨h, e⟩ => ⟨a • h, by rw [Linear.comp_smul, ← e, smul_sub]⟩

end DiagrammaticHeckeModel

end CoxeterMatrix.Realization
