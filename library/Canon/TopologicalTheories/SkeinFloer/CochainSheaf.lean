/-
Sheaves of singular cochains of spaces over a base.
-/
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.Algebra.Homology.Functor
import Mathlib.Algebra.Homology.Opposite
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.Topology.Sheaves.Functors
import Canon.MicrolocalSheaf.MicroSupport

/-!
# Sheaves of singular cochains of spaces over a base

For a space `q : E → U` over `U` and a field `k`, the presheaves `V ↦ Cⁱ(q⁻¹V; k)` of singular
cochains form a complex, whose sheafification computes the derived direct image of the constant
sheaf of `E`.  It is contravariant in the space over `U`, and a map `G : U' → U` of bases compares
it with the complexes of `U'`.

## Main definitions

* `FarTopology.SkeinFloer.cochainSheaf k U`: the complex of sheaves, as a functor of `q`.
* `FarTopology.SkeinFloer.cochainSheafPullback k G`: the comparison along a map of bases.
* `FarTopology.SkeinFloer.sheafPullbackComp`: inverse images of sheaves compose.
-/

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace FarTopology.SkeinFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

variable (k : Type) [Field k]

/-- The singular cochain complex with values in `k`, as a functor of the space: the dual of the
singular chain complex, placed in the degrees `≥ 0` of the integers. -/
def cochainFunctor : TopCat.{0}ᵒᵖ ⥤ CochainComplex (ModuleCat.{0} k) ℤ :=
  ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} k)).obj
      (ModuleCat.of k k)).op ⋙
    HomologicalComplex.opFunctor _ _ ⋙
    ((linearYoneda k (ModuleCat.{0} k)).obj (ModuleCat.of k k)).mapHomologicalComplex _ ⋙
    ComplexShape.embeddingUpNat.extendFunctor _

/-- A functor with values in complexes, read as a complex of functors. -/
def complexOfFunctor (T A : Type*) [Category T] [Category A] [Preadditive A] :
    (T ⥤ CochainComplex A ℤ) ⥤ CochainComplex (T ⥤ A) ℤ where
  obj F :=
    { X := fun i => F ⋙ HomologicalComplex.eval A _ i
      d := fun i j =>
        { app := fun t => (F.obj t).d i j
          naturality := fun _ _ f => (F.map f).comm i j }
      shape := fun i j h => by ext t; exact (F.obj t).shape i j h
      d_comp_d' := fun i j l _ _ => by ext t; exact (F.obj t).d_comp_d i j l }
  map η :=
    { f := fun i => Functor.whiskerRight η _
      comm' := fun i j _ => by ext t; exact (η.app t).comm i j }

/-- A map over `U` preserves the inverse images of an open set of `U`. -/
theorem mem_preimage_over {U : TopCat.{0}} {q q' : Over U} (g : q ⟶ q') (V : Opens U)
    (x : ↥((Opens.map q.hom).obj V)) : g.left x.1 ∈ (Opens.map q'.hom).obj V := by
  have h : q'.hom (g.left x.1) = q.hom x.1 := ConcreteCategory.congr_hom (Over.w g) x.1
  show q'.hom (g.left x.1) ∈ V
  rw [h]
  exact x.2

/-- Sheafification of presheaves of modules on a space. -/
def sheafify (U : TopCat.{0}) : U.Presheaf (ModuleCat.{0} k) ⥤ U.Sheaf (ModuleCat.{0} k) :=
  presheafToSheaf (Opens.grothendieckTopology U) (ModuleCat.{0} k)

/-- Sheafification of presheaves of modules is additive. -/
instance sheafify_additive (U : TopCat.{0}) : (sheafify k U).Additive :=
  inferInstanceAs (presheafToSheaf (Opens.grothendieckTopology U) (ModuleCat.{0} k)).Additive

/-- Sheafification is left adjoint to forgetting that a presheaf is a sheaf. -/
def sheafifyAdjunction (U : TopCat.{0}) :
    sheafify k U ⊣ TopCat.Sheaf.forget (ModuleCat.{0} k) U :=
  sheafificationAdjunction (Opens.grothendieckTopology U) (ModuleCat.{0} k)

/-- The inverse images of the open sets of `U` in a space over `U`, as spaces. -/
def preimageSpaces (U : TopCat.{0}) : Over U ⥤ (Opens U ⥤ TopCat.{0}) where
  obj q := Opens.map q.hom ⋙ Opens.toTopCat q.left
  map {q q'} g :=
    { app := fun V => TopCat.ofHom
        ⟨fun x => ⟨g.left x.1, mem_preimage_over g V x⟩,
          (g.left.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩ }

/-- The complex of presheaves `V ↦ C^•(q⁻¹V; k)` of a space `q` over `U`. -/
def cochainPresheaf (U : TopCat.{0}) :
    (Over U)ᵒᵖ ⥤ CochainComplex (U.Presheaf (ModuleCat.{0} k)) ℤ :=
  (preimageSpaces U).op ⋙ Functor.opHom _ _ ⋙
    (Functor.whiskeringRight _ _ _).obj (cochainFunctor k) ⋙
      complexOfFunctor (Opens U)ᵒᵖ (ModuleCat.{0} k)

/-- The complex of sheaves of singular cochains of a space `q` over `U`: the sheafification of
`V ↦ C^•(q⁻¹V; k)`. -/
def cochainSheaf (U : TopCat.{0}) :
    (Over U)ᵒᵖ ⥤ CochainComplex (U.Sheaf (ModuleCat.{0} k)) ℤ :=
  cochainPresheaf k U ⋙
    (sheafify k U).mapHomologicalComplex _

variable {U U' : TopCat.{0}}

/-- Direct image of presheaves of modules is additive. -/
instance presheafPushforward_additive (G : U' ⟶ U) :
    (TopCat.Presheaf.pushforward (ModuleCat.{0} k) G).Additive where
  map_add := by intros; rfl

/-- The natural map from the inverse image of the sheafification of a direct image of presheaves
to the sheafification, adjoint to the direct image of the unit of sheafification. -/
def pushforwardSheafifyCounit (G : U' ⟶ U) :
    TopCat.Presheaf.pushforward (ModuleCat.{0} k) G ⋙ sheafify k U ⋙
        TopCat.Sheaf.pullback (ModuleCat.{0} k) G ⟶
      sheafify k U' :=
  Functor.whiskerRight (sheafifyAdjunction k U').unit
      (TopCat.Presheaf.pushforward (ModuleCat.{0} k) G ⋙
        sheafify k U ⋙
          TopCat.Sheaf.pullback (ModuleCat.{0} k) G) ≫
    Functor.whiskerLeft (sheafify k U')
      (Functor.whiskerLeft (TopCat.Sheaf.pushforward (ModuleCat.{0} k) G)
          (Functor.whiskerRight
            (sheafifyAdjunction k U).counit
            (TopCat.Sheaf.pullback (ModuleCat.{0} k) G)) ≫
        (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) G).counit)

/-- The comparison of the cochain sheaves along a map of bases: for a space `q` over `U'`, the
inverse image of the complex of `q ≫ G` maps to the complex of `q`. -/
def cochainSheafPullback (G : U' ⟶ U) :
    (Over.map G).op ⋙ cochainSheaf k U ⋙
        (TopCat.Sheaf.pullback (ModuleCat.{0} k) G).mapHomologicalComplex _ ⟶
      cochainSheaf k U' where
  app q := (NatTrans.mapHomologicalComplex (pushforwardSheafifyCounit k G) _).app
    ((cochainPresheaf k U').obj q)
  naturality _ _ g := (NatTrans.mapHomologicalComplex (pushforwardSheafifyCounit k G) _).naturality
    ((cochainPresheaf k U').map g)

/-- Inverse images of sheaves along composable maps compose. -/
def sheafPullbackComp {P : TopCat.{0}} (G : P ⟶ U') (H : U' ⟶ U) :
    TopCat.Sheaf.pullback (ModuleCat.{0} k) H ⋙ TopCat.Sheaf.pullback (ModuleCat.{0} k) G ≅
      TopCat.Sheaf.pullback (ModuleCat.{0} k) (G ≫ H) :=
  Adjunction.leftAdjointUniq
    ((TopCat.Sheaf.pullbackPushforwardAdjunction _ H).comp
      (TopCat.Sheaf.pullbackPushforwardAdjunction _ G))
    (TopCat.Sheaf.pullbackPushforwardAdjunction _ (G ≫ H))

/-- Inverse images of complexes of sheaves along the two sides of a commutative square. -/
def pullbackSquareIso {P Q : TopCat.{0}} {i : Q ⟶ U} {G : U' ⟶ U} {j : P ⟶ Q} {i' : P ⟶ U'}
    (h : j ≫ i = i' ≫ G) :
    (TopCat.Sheaf.pullback (ModuleCat.{0} k) i).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        (TopCat.Sheaf.pullback (ModuleCat.{0} k) j).mapHomologicalComplex _ ≅
      (TopCat.Sheaf.pullback (ModuleCat.{0} k) G).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        (TopCat.Sheaf.pullback (ModuleCat.{0} k) i').mapHomologicalComplex _ :=
  NatIso.mapHomologicalComplex
    (sheafPullbackComp k j i ≪≫ eqToIso (by rw [h]) ≪≫ (sheafPullbackComp k i' G).symm) _

end FarTopology.SkeinFloer

end
