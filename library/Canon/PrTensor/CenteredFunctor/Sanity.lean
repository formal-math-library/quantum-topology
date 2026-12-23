/-
Tests for morphisms of centered bimodule categories as a condition on a bimodule functor.
-/
import Canon.Lemmas.PrTensor.CenteredTensorRight
import Canon.Lemmas.PrTensor.CenteredTwist
import Canon.Lemmas.PrTensor.CenteredZero
import Canon.Lemmas.PrTensor.EilenbergWatts
import Canon.Lemmas.PrTensor.RegularCentral
import Canon.PrTensor.Cells.Sanity
import Canon.PrTensor.CenteredFunctor
import Mathlib.Algebra.Field.Rat

/-!
# Tests for morphisms of centered bimodules

* The bimodule functors that are morphisms of centered bimodules are exactly the underlying
  functors of the terms of `PrTensor.CenteredBimod.Hom`, the 1-morphisms of the bicategory of
  centered bimodules; identities and composites are morphisms, and so is every bimodule
  functor isomorphic to a morphism, and the zero functor.
* On the regular centered bimodule of a central algebra the condition is that the functor
  commutes with the half-braidings of the central structure.
* Examples over the vector spaces: the identity functor of the centered bimodule of rational
  vector spaces, and tensoring with any vector space.
* The case of the source: when the second braided tensor category is that of the vector
  spaces, so that the bimodules are centered over `A` alone, the condition is the square of
  the source for the objects `a` of `A`.
* What fails: the identity functor from a centered bimodule to its twist by an automorphism
  of the central functor is a morphism only when the automorphism acts trivially, and for the
  representations of a commutative group it is not one for the action of an element other
  than the unit; tensoring with an object of a braided tensor category is a morphism of the
  regular centered bimodule exactly when the object is transparent, and in the Klein
  four-group representations with their braiding that is not symmetric it is not one for
  the second sign character, although its square commutes at every pair `(a, 𝟙)`: the pairs
  cannot be replaced by the objects of `A` when the second category is not the unit.
-/

namespace PrTensor

open CategoryTheory MonoidalCategory

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D : CentralAlg A B}

namespace CenteredBimod

attribute [local instance] PrTensorLemmas.isMonoidal_centralAut

/-! ### The link with the bundled morphisms -/

/-- A bimodule functor is a morphism of centered bimodules exactly when it is the underlying
bimodule functor of a 1-morphism of the bicategory of centered bimodules. -/
theorem isCenteredFunctor_iff_exists_hom {M N : CenteredBimod C D}
    (F : M.toBimodCatB ⟶ N.toBimodCatB) :
    IsCenteredFunctor M N F ↔ ∃ G : M ⟶ N, G.toHom = F :=
  ⟨fun h => ⟨⟨F, h⟩, rfl⟩, by
    rintro ⟨G, rfl⟩
    exact G.centering_comm⟩

/-- The 1-morphisms of the bicategory of centered bimodules are the bimodule functors that
are morphisms of centered bimodules. -/
def homEquiv (M N : CenteredBimod C D) :
    (M ⟶ N) ≃ {F : M.toBimodCatB ⟶ N.toBimodCatB // IsCenteredFunctor M N F} where
  toFun G := ⟨G.toHom, G.centering_comm⟩
  invFun F := ⟨F.1, F.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-! ### Identities, composites, isomorphic functors, the zero functor -/

/-- The identity bimodule functor is a morphism of centered bimodules. -/
theorem isCenteredFunctor_id (M : CenteredBimod C D) :
    IsCenteredFunctor M M (𝟙 M.toBimodCatB) :=
  (𝟙 M : M ⟶ M).centering_comm

/-- The composite of two morphisms of centered bimodules is a morphism of centered
bimodules. -/
theorem IsCenteredFunctor.comp {M N P : CenteredBimod C D} {F : M.toBimodCatB ⟶ N.toBimodCatB}
    {G : N.toBimodCatB ⟶ P.toBimodCatB} (hF : IsCenteredFunctor M N F)
    (hG : IsCenteredFunctor N P G) : IsCenteredFunctor M P (F ≫ G) :=
  Hom.centering_comm ((show M ⟶ N from ⟨F, hF⟩) ≫ (show N ⟶ P from ⟨G, hG⟩))

/-- A bimodule functor that is isomorphic, by a bimodule transformation, to a morphism of
centered bimodules is a morphism of centered bimodules. -/
theorem IsCenteredFunctor.of_iso {M N : CenteredBimod C D} {F F' : M.toBimodCatB ⟶ N.toBimodCatB}
    (e : F ≅ F') (hF : IsCenteredFunctor M N F) : IsCenteredFunctor M N F' := by
  intro p m
  have hl := e.hom.2.1 (C.functor.obj p).1 m
  have hr := e.hom.2.2 m (D.functor.obj p).1
  have hn := e.hom.1.naturality (M.centering p m).hom
  have hη' : ∀ {x y : N.carrier} (f : x ⟶ y),
      (N.centering p x).hom ≫ (f ⊵ᵣ (D.functor.obj p).1) =
        ((C.functor.obj p).1 ⊴ₗ f) ≫ (N.centering p y).hom := fun f => by
    simpa using (N.centering_naturality (p := p) (p' := p) (𝟙 p) f).symm
  have hη := hη' (e.hom.1.app m)
  have hiso : IsIso (e.hom.1.app ((C.functor.obj p).1 ⊙ₗ m)) :=
    ⟨e.inv.1.app _, by
      have h1 := congrArg (fun t => t.1.app ((C.functor.obj p).1 ⊙ₗ m)) e.hom_inv_id
      have h2 := congrArg (fun t => t.1.app ((C.functor.obj p).1 ⊙ₗ m)) e.inv_hom_id
      exact ⟨h1, h2⟩⟩
  rw [← cancel_epi (e.hom.1.app ((C.functor.obj p).1 ⊙ₗ m))]
  calc e.hom.1.app ((C.functor.obj p).1 ⊙ₗ m) ≫
        F'.toBimoduleFunctor.toFunctor.map (M.centering p m).hom ≫
          δᵣ F'.toBimoduleFunctor.toFunctor m (D.functor.obj p).1
      = F.toBimoduleFunctor.toFunctor.map (M.centering p m).hom ≫
          e.hom.1.app (m ⊙ᵣ (D.functor.obj p).1) ≫
            δᵣ F'.toBimoduleFunctor.toFunctor m (D.functor.obj p).1 := by
        rw [← Category.assoc, ← hn, Category.assoc]
    _ = F.toBimoduleFunctor.toFunctor.map (M.centering p m).hom ≫
          δᵣ F.toBimoduleFunctor.toFunctor m (D.functor.obj p).1 ≫
            (e.hom.1.app m ⊵ᵣ (D.functor.obj p).1) := by
        rw [hr]
    _ = δₗ F.toBimoduleFunctor.toFunctor (C.functor.obj p).1 m ≫
          (N.centering p (F.toBimoduleFunctor.toFunctor.obj m)).hom ≫
            (e.hom.1.app m ⊵ᵣ (D.functor.obj p).1) := by
        rw [← Category.assoc, hF p m, Category.assoc]
    _ = δₗ F.toBimoduleFunctor.toFunctor (C.functor.obj p).1 m ≫
          ((C.functor.obj p).1 ⊴ₗ e.hom.1.app m) ≫
            (N.centering p (F'.toBimoduleFunctor.toFunctor.obj m)).hom := by
        rw [hη]
    _ = e.hom.1.app ((C.functor.obj p).1 ⊙ₗ m) ≫
          δₗ F'.toBimoduleFunctor.toFunctor (C.functor.obj p).1 m ≫
            (N.centering p (F'.toBimoduleFunctor.toFunctor.obj m)).hom := by
        rw [← Category.assoc, hl, Category.assoc]

/-- The zero functor between two centered bimodules is a morphism of centered bimodules. -/
theorem isCenteredFunctor_zero (M N : CenteredBimod C D) :
    IsCenteredFunctor M N (PrTensorLemmas.zeroCenteredHom M N).toHom :=
  (PrTensorLemmas.zeroCenteredHom M N).centering_comm

/-! ### The regular centered bimodule -/

/-- On the regular centered bimodule of a central algebra `C`, whose centered structure is the
half-braiding of the central structure, a bimodule functor `F` of the regular bimodule is a
morphism of centered bimodules exactly when it commutes with the half-braidings: `F` of the
half-braiding of `F_C (p)` with `m`, followed by the right lineator, is the left lineator
followed by the half-braiding of `F_C (p)` with `F m`. -/
theorem isCenteredFunctor_regular_iff (C : CentralAlg A B)
    (F : (regular C).toBimodCatB ⟶ (regular C).toBimodCatB) :
    IsCenteredFunctor (regular C) (regular C) F ↔
      ∀ (p : A.carrier × B.bop.carrier) (m : C.carrier),
        F.toBimoduleFunctor.toFunctor.map ((C.functor.obj p).2.β m).hom ≫
            δᵣ F.toBimoduleFunctor.toFunctor m (C.functor.obj p).1 =
          δₗ F.toBimoduleFunctor.toFunctor (C.functor.obj p).1 m ≫
            ((C.functor.obj p).2.β (F.toBimoduleFunctor.toFunctor.obj m)).hom :=
  Iff.rfl

/-! ### Examples over the vector spaces -/

/-- The identity functor of the rational vector spaces, as the regular centered bimodule
over themselves, is a morphism of centered bimodules. -/
theorem isCenteredFunctor_id_vect_rat :
    IsCenteredFunctor (regular (PrTensorLemmas.regularCentralAlg (BrTensCat.vect ℚ)))
      (regular (PrTensorLemmas.regularCentralAlg (BrTensCat.vect ℚ))) (𝟙 _) :=
  isCenteredFunctor_id _

/-- Tensoring with a vector space `W` is a morphism of centered bimodules from the regular
centered bimodule of the vector spaces to itself: a morphism that is not an identity. -/
theorem isCenteredFunctor_tensorRightHom_vect (k : Type u) [Field k] (W : ModuleCat.{u} k) :
    IsCenteredFunctor (regular (PrTensorLemmas.regularCentralAlg (BrTensCat.vect k)))
      (regular (PrTensorLemmas.regularCentralAlg (BrTensCat.vect k)))
      (BimodCatB.tensorRightHom (BrTensCat.vect k) W) :=
  (isCenteredFunctor_iff_exists_hom _).2
    ((exists_hom_toHom_eq_tensorRightHom_iff (BrTensCat.vect k) W).2 fun b =>
      SymmetricCategory.symmetry (C := ModuleCat.{u} k) b W)

/-! ### The case of the source: bimodules centered over one braided tensor category -/

/-- Let the second braided tensor category be that of the vector spaces, the unit of the
Morita theory, so that the bimodules are centered over `A ⊠ Vect`, which is `A`, and write
`F_C (a)` for `F_C (a ⊠ k)`. A bimodule functor `F` is a morphism of centered bimodules
exactly when, for every object `a` of `A` alone and every object `m`,
`t_{m, F_D (a)} ∘ F (η^M_{a,m}) = η^N_{a, F m} ∘ s_{F_C (a), m}`. -/
theorem isCenteredFunctor_vect_iff_forall_fst {A : BrTensCat k}
    {C D : CentralAlg A (BrTensCat.vect k)} (M N : CenteredBimod C D)
    (F : M.toBimodCatB ⟶ N.toBimodCatB) :
    IsCenteredFunctor M N F ↔ ∀ (a : A.carrier) (m : M.carrier),
      F.toBimoduleFunctor.toFunctor.map (M.centering (a, 𝟙_ (ModuleCat.{u} k)) m).hom ≫
          δᵣ F.toBimoduleFunctor.toFunctor m (D.functor.obj (a, 𝟙_ (ModuleCat.{u} k))).1 =
        δₗ F.toBimoduleFunctor.toFunctor (C.functor.obj (a, 𝟙_ (ModuleCat.{u} k))).1 m ≫
          (N.centering (a, 𝟙_ (ModuleCat.{u} k)) (F.toBimoduleFunctor.toFunctor.obj m)).hom := by
  refine ⟨fun h a m => h (a, 𝟙_ (ModuleCat.{u} k)) m, fun h p m => ?_⟩
  obtain ⟨a, V⟩ := p
  let T := F.toBimoduleFunctor.toFunctor
  let G : ModuleCat.{u} k ⥤ N.carrier :=
    (Functor.curry.obj (C.functor ⋙ Center.forget C.carrier)).obj a ⋙
      (MonoidalLeftAction.curriedAction C.carrier M.carrier).flip.obj m ⋙ T
  let G' : ModuleCat.{u} k ⥤ N.carrier :=
    (Functor.curry.obj (D.functor ⋙ Center.forget D.carrier)).obj a ⋙
      (MonoidalRightAction.curriedAction D.carrier N.carrier).flip.obj (T.obj m)
  have hG : ∀ ι : Type u, Limits.PreservesColimitsOfShape (Discrete ι) G := fun ι => by
    have h1 : Limits.PreservesColimitsOfSize.{u, u}
        ((Functor.curry.obj (C.functor ⋙ Center.forget C.carrier)).obj a) :=
      (C.isCocontinuousBilinear.1 a).2.2
    have h2 : Limits.PreservesColimitsOfSize.{u, u}
        ((MonoidalLeftAction.curriedAction C.carrier M.carrier).flip.obj m) :=
      (M.toBimodCatB.leftAction_bilinear.2 m).2.2
    have h3 : Limits.PreservesColimitsOfSize.{u, u} F.toBimoduleFunctor.toFunctor :=
      F.preservesColimits
    have h4 : Limits.PreservesColimitsOfShape (Discrete ι)
        ((MonoidalLeftAction.curriedAction C.carrier M.carrier).flip.obj m ⋙
          F.toBimoduleFunctor.toFunctor) := inferInstance
    have h5 : Limits.PreservesColimitsOfShape (Discrete ι)
        ((Functor.curry.obj (C.functor ⋙ Center.forget C.carrier)).obj a) :=
      h1.preservesColimitsOfShape
    exact @Limits.comp_preservesColimitsOfShape _ _ _ _ _ _ _ _ _ _ h5 h4
  let α : G ⟶ G' :=
    { app := fun W => T.map (M.centering (a, W) m).hom ≫ δᵣ T m (D.functor.obj (a, W)).1
      naturality := fun W W' f => by
        have h1 : ((C.functor.map (Prod.mkHom (𝟙 a) f)).f ⊵ₗ m) ≫ (M.centering (a, W') m).hom =
            (M.centering (a, W) m).hom ≫ (m ⊴ᵣ (D.functor.map (Prod.mkHom (𝟙 a) f)).f) := by
          simpa using
            M.centering_naturality (p := (a, W)) (p' := (a, W')) (Prod.mkHom (𝟙 a) f) (𝟙 m)
        change T.map ((C.functor.map (Prod.mkHom (𝟙 a) f)).f ⊵ₗ m) ≫
            T.map (M.centering (a, W') m).hom ≫ δᵣ T m (D.functor.obj (a, W')).1 =
          (T.map (M.centering (a, W) m).hom ≫ δᵣ T m (D.functor.obj (a, W)).1) ≫
            (T.obj m ⊴ᵣ (D.functor.map (Prod.mkHom (𝟙 a) f)).f)
        rw [← Functor.map_comp_assoc, h1, Functor.map_comp_assoc, δᵣ_naturality_right,
          Category.assoc] }
  let β : G ⟶ G' :=
    { app := fun W => δₗ T (C.functor.obj (a, W)).1 m ≫ (N.centering (a, W) (T.obj m)).hom
      naturality := fun W W' f => by
        have h2 : ((C.functor.map (Prod.mkHom (𝟙 a) f)).f ⊵ₗ T.obj m) ≫
              (N.centering (a, W') (T.obj m)).hom =
            (N.centering (a, W) (T.obj m)).hom ≫
              (T.obj m ⊴ᵣ (D.functor.map (Prod.mkHom (𝟙 a) f)).f) := by
          simpa using N.centering_naturality (p := (a, W)) (p' := (a, W'))
            (Prod.mkHom (𝟙 a) f) (𝟙 (T.obj m))
        change T.map ((C.functor.map (Prod.mkHom (𝟙 a) f)).f ⊵ₗ m) ≫
            δₗ T (C.functor.obj (a, W')).1 m ≫ (N.centering (a, W') (T.obj m)).hom =
          (δₗ T (C.functor.obj (a, W)).1 m ≫ (N.centering (a, W) (T.obj m)).hom) ≫
            (T.obj m ⊴ᵣ (D.functor.map (Prod.mkHom (𝟙 a) f)).f)
        rw [δₗ_naturality_left_assoc, h2, Category.assoc] }
  have hαβ : α = β := PrTensorLemmas.natTrans_ext_of_app_unit (h a m)
  exact congrArg (fun t => t.app V) hαβ

/-! ### Bimodule functors that are not morphisms of centered bimodules -/

/-- The identity bimodule functor is a morphism of centered bimodules from `M` to its twist
by an automorphism `θ` of the central functor exactly when every `θ_p` acts on every object
of `M` by the identity. -/
theorem isCenteredFunctor_id_twist_iff (M : CenteredBimod C D) (θ : C.functor ≅ C.functor)
    [NatTrans.IsMonoidal θ.hom] :
    IsCenteredFunctor M (M.twist θ) (𝟙 M.toBimodCatB) ↔
      ∀ (p : A.carrier × B.bop.carrier) (m : M.carrier),
        (θ.hom.app p).f ⊵ₗ m = 𝟙 ((C.functor.obj p).1 ⊙ₗ m) :=
  (isCenteredFunctor_iff_exists_hom _).trans (exists_hom_toHom_eq_id_twist_iff M θ)

/-- The identity functor of the regular bimodule of `C` is a morphism of centered bimodules
from the regular centered bimodule to its twist by `θ` exactly when `θ` is the identity. -/
theorem isCenteredFunctor_id_regular_twist_iff (C : CentralAlg A B) (θ : C.functor ≅ C.functor)
    [NatTrans.IsMonoidal θ.hom] :
    IsCenteredFunctor (regular C) ((regular C).twist θ) (𝟙 (regular C).toBimodCatB) ↔
      ∀ p : A.carrier × B.bop.carrier, θ.hom.app p = 𝟙 (C.functor.obj p) :=
  (isCenteredFunctor_iff_exists_hom _).trans (exists_hom_toHom_eq_id_regular_twist_iff C θ)

/-- For the representations of a commutative group `G` and an element `g ≠ 1`, the identity
functor of the regular bimodule is a bimodule functor that is not a morphism of centered
bimodules from the regular centered bimodule to its twist by the action of `g`. -/
theorem not_isCenteredFunctor_id_twist_centralAut (k : Type u) [Field k] (G : Type)
    [CommGroup G] (g : G) (hg : g ≠ 1) :
    ¬ IsCenteredFunctor
      (regular (PrTensorLemmas.regularCentralAlg (PrTensorLemmas.repBrTensCat k G)))
      ((regular (PrTensorLemmas.regularCentralAlg (PrTensorLemmas.repBrTensCat k G))).twist
        (PrTensorLemmas.centralAut k g)) (𝟙 _) := by
  rw [isCenteredFunctor_id_regular_twist_iff]
  intro h
  exact PrTensorLemmas.centralAut_hom_ne_id k hg (NatTrans.ext (funext h))

/-- Tensoring on the right with an object `w` of a braided tensor category `A` is a morphism
of centered bimodules from the regular centered bimodule of `A` to itself exactly when `w`
is transparent: its double braiding with every object is the identity. -/
theorem isCenteredFunctor_tensorRightHom_iff (A : BrTensCat k) (w : A.carrier) :
    IsCenteredFunctor (regular (PrTensorLemmas.regularCentralAlg A))
        (regular (PrTensorLemmas.regularCentralAlg A)) (BimodCatB.tensorRightHom A w) ↔
      ∀ b : A.carrier, (β_ b w).hom ≫ (β_ w b).hom = 𝟙 (b ⊗ w) :=
  (isCenteredFunctor_iff_exists_hom _).trans (exists_hom_toHom_eq_tensorRightHom_iff A w)

/-- In the Klein four-group representations with their braiding that is not symmetric,
tensoring with the second sign character is a bimodule functor of the regular bimodule that is
not a morphism of centered bimodules: the character is not transparent. -/
theorem not_isCenteredFunctor_tensorRightHom_klein (k : Type u) [Field k] [NeZero (2 : k)] :
    ¬ IsCenteredFunctor (regular (PrTensorLemmas.regularCentralAlg (BrTensCat.klein k)))
      (regular (PrTensorLemmas.regularCentralAlg (BrTensCat.klein k)))
      (BimodCatB.tensorRightHom (BrTensCat.klein k)
        (PrTensorLemmas.charRep (PrTensorLemmas.kleinChar₂ k))) := fun h =>
  PrTensorLemmas.kleinBraiding_not_symmetric k
    ((isCenteredFunctor_tensorRightHom_iff (BrTensCat.klein k) _).1 h
      (PrTensorLemmas.charRep (PrTensorLemmas.kleinChar₁ k)))

/-- The acting pairs cannot be replaced by the objects of `A` when the second braided tensor
category is not that of the vector spaces: there are centered bimodules and a bimodule functor
`F` whose square commutes at every pair `(a, 𝟙)` and every object `m`, and which is not a
morphism of centered bimodules. In the Klein four-group representations with their braiding
that is not symmetric, tensoring with the second sign character on the regular centered
bimodule is such a functor: its square fails at a pair `(𝟙, b)`. -/
theorem exists_forall_fst_and_not_isCenteredFunctor (k : Type u) [Field k] [NeZero (2 : k)] :
    ∃ (A B : BrTensCat k) (C D : CentralAlg A B) (M N : CenteredBimod C D)
      (F : M.toBimodCatB ⟶ N.toBimodCatB),
      (∀ (a : A.carrier) (m : M.carrier),
        F.toBimoduleFunctor.toFunctor.map (M.centering (a, 𝟙_ B.carrier) m).hom ≫
            δᵣ F.toBimoduleFunctor.toFunctor m (D.functor.obj (a, 𝟙_ B.carrier)).1 =
          δₗ F.toBimoduleFunctor.toFunctor (C.functor.obj (a, 𝟙_ B.carrier)).1 m ≫
            (N.centering (a, 𝟙_ B.carrier) (F.toBimoduleFunctor.toFunctor.obj m)).hom) ∧
        ¬ IsCenteredFunctor M N F := by
  refine ⟨BrTensCat.klein k, BrTensCat.klein k, PrTensorLemmas.regularCentralAlg _,
    PrTensorLemmas.regularCentralAlg _, regular _, regular _,
    BimodCatB.tensorRightHom (BrTensCat.klein k)
      (PrTensorLemmas.charRep (PrTensorLemmas.kleinChar₂ k)),
    ?_, not_isCenteredFunctor_tensorRightHom_klein k⟩
  intro a (m : (BrTensCat.klein k).carrier)
  have key : ∀ w : (BrTensCat.klein k).carrier,
      ((((PrTensorLemmas.regularFunctor (BrTensCat.klein k).carrier).obj
            (a, 𝟙_ (BrTensCat.klein k).carrier)).2.β m).hom ▷ w) ≫
          (α_ m ((PrTensorLemmas.regularFunctor (BrTensCat.klein k).carrier).obj
            (a, 𝟙_ (BrTensCat.klein k).carrier)).1 w).hom ≫
            (m ◁ (β_ ((PrTensorLemmas.regularFunctor (BrTensCat.klein k).carrier).obj
              (a, 𝟙_ (BrTensCat.klein k).carrier)).1 w).hom) ≫
              (α_ m w ((PrTensorLemmas.regularFunctor (BrTensCat.klein k).carrier).obj
                (a, 𝟙_ (BrTensCat.klein k).carrier)).1).inv =
        (α_ ((PrTensorLemmas.regularFunctor (BrTensCat.klein k).carrier).obj
            (a, 𝟙_ (BrTensCat.klein k).carrier)).1 m w).hom ≫
          (((PrTensorLemmas.regularFunctor (BrTensCat.klein k).carrier).obj
            (a, 𝟙_ (BrTensCat.klein k).carrier)).2.β (m ⊗ w)).hom := by
    intro w
    have h3 : (β_ (𝟙_ (BrTensCat.klein k).carrier) w).hom =
        (β_ w (𝟙_ (BrTensCat.klein k).carrier)).inv := by simp
    exact (PrTensorLemmas.halfBraiding_whiskerRight_comp_braiding_iff
      ((PrTensorLemmas.regularFunctor (BrTensCat.klein k).carrier).obj
        (a, 𝟙_ (BrTensCat.klein k).carrier)) m w).2
      (congrArg (fun t => m ◁ t)
        ((PrTensorLemmas.braiding_tensor_left_eq_iff a (𝟙_ (BrTensCat.klein k).carrier) w).2
          (congrArg (fun t => a ◁ t) h3)))
  exact key _

end CenteredBimod

end PrTensor
