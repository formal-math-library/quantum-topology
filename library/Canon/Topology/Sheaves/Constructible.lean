import Canon.Topology.Sheaves.LocalSystem
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Functors


universe w u

open CategoryTheory Limits TopologicalSpace Opposite

namespace TopCat.Sheaf

variable {R : Type u} [Ring R] {X : TopCat.{u}}

noncomputable def stalkCohomology (K : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℤ) (x : X)
    (i : ℤ) : ModuleCat.{u} R :=
  (((TopCat.Sheaf.forget (ModuleCat.{u} R) X ⋙
    Presheaf.stalkFunctor (ModuleCat.{u} R) x).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      K).homology i

noncomputable def sectionsSupportedAt (x : X) :
    TopCat.Sheaf (ModuleCat.{u} R) X ⥤ ModuleCat.{u} R :=
  let U : Opens X := ⟨(closure {x})ᶜ, isClosed_closure.isOpen_compl⟩
  let ρ : U ⟶ ⊤ := homOfLE le_top
  { obj F := ModuleCat.of R (LinearMap.ker (F.presheaf.map ρ.op).hom)
    map {F G} φ := ModuleCat.ofHom <|
      let φ' : F.presheaf ⟶ G.presheaf := (TopCat.Sheaf.forget (ModuleCat.{u} R) X).map φ
      ((φ'.app (op ⊤)).hom.comp (LinearMap.ker (F.presheaf.map ρ.op).hom).subtype).codRestrict _
        fun s ↦ by
          have h : (φ'.app (op U)).hom ((F.presheaf.map ρ.op).hom s.1) =
              (G.presheaf.map ρ.op).hom ((φ'.app (op ⊤)).hom s.1) :=
            congrArg (fun g ↦ g.hom s.1) (φ'.naturality ρ.op)
          exact LinearMap.mem_ker.2 (h.symm.trans
            ((congrArg (φ'.app (op U)).hom (LinearMap.mem_ker.1 s.2)).trans (map_zero _)))
    map_id F := by ext; rfl
    map_comp φ ψ := by ext; rfl }

instance sectionsSupportedAt_additive (x : X) : (sectionsSupportedAt (R := R) x).Additive where
  map_add := by intros; ext; rfl

instance pushforward_moduleCat_additive {Y : TopCat.{u}} (f : X ⟶ Y) :
    (pushforward (ModuleCat.{u} R) f).Additive where
  map_add {F G φ ψ} := (sheafToPresheaf _ _).map_injective (by ext; rfl)

noncomputable def localCohomologyAt (x : X)
    [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] :
    DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{u} R) X) ⥤
      DerivedCategory.Plus (ModuleCat.{u} R) :=
  (sectionsSupportedAt x).rightDerivedFunctorPlus

noncomputable def compactStalkCohomology
    [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    (K : DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{u} R) X)) (x : X) (i : ℤ) :
    ModuleCat.{u} R :=
  (DerivedCategory.Plus.homologyFunctor _ i).obj ((localCohomologyAt x).obj K)

noncomputable def derivedPushforward {Y : TopCat.{u}} (f : X ⟶ Y)
    [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
    [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) Y)] :
    DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{u} R) X) ⥤
      DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{u} R) Y) :=
  (pushforward (ModuleCat.{u} R) f).rightDerivedFunctorPlus

/-- The presheaf of endomorphisms of a sheaf `F` of modules: a section over `V` is an endomorphism
of the restriction of `F` to `V`. -/
noncomputable def localEndomorphisms (F : TopCat.Sheaf (ModuleCat.{u} R) X) :
    TopCat.Presheaf (ModuleCat.{u} ℤ) X where
  obj V := ModuleCat.of ℤ
    ((Over.forget V.unop).op ⋙ F.presheaf ⟶ (Over.forget V.unop).op ⋙ F.presheaf)
  map f := ModuleCat.ofHom <| AddMonoidHom.toIntLinearMap
    { toFun φ := Functor.whiskerLeft (Over.map f.unop).op φ
      map_zero' := rfl
      map_add' _ _ := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- If all modules of sections are trivial, then so are the groups of endomorphisms. -/
instance (F : TopCat.Sheaf (ModuleCat.{u} R) X)
    [∀ V : Opens X, Subsingleton (F.presheaf.obj (op V))] (V : Opens X) :
    Subsingleton (F.localEndomorphisms.obj (op V)) where
  allEq _ _ := NatTrans.ext <| funext fun W ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦
    Subsingleton.elim (α := F.presheaf.obj (op W.unop.left)) _ _

section

variable (F : TopCat.Sheaf (ModuleCat.{u} R) X) {V : Opens X} {y : X} (hy : y ∈ V)

/-- For an endomorphism `φ` of `F` over an open set `V` around `y`, the map that takes a section of
`F` near `y` to the germ at `y` of its image. -/
noncomputable def endomorphismGerm (W : Opens X) (hW : y ∈ W) :
    F.localEndomorphisms.obj (op V) →+ (F.presheaf.obj (op W) ⟶ F.presheaf.stalk y) where
  toFun φ := F.presheaf.map (homOfLE inf_le_left).op ≫
    NatTrans.app φ (op (Over.mk (homOfLE inf_le_right))) ≫ F.presheaf.germ (W ⊓ V) y ⟨hW, hy⟩
  map_zero' := (congrArg _ zero_comp).trans comp_zero
  map_add' _ _ := (congrArg _ (Preadditive.add_comp _ _ _ _ _ _)).trans
    (Preadditive.comp_add _ _ _ _ _ _)

lemma map_endomorphismGerm (φ : F.localEndomorphisms.obj (op V)) {W W' : Opens X} (f : W' ⟶ W)
    (hW : y ∈ W') : F.presheaf.map f.op ≫ F.endomorphismGerm hy W' hW φ =
      F.endomorphismGerm hy W (f.le hW) φ := by
  let i : W' ⊓ V ⟶ W ⊓ V := homOfLE (inf_le_inf_right V f.le)
  have h := NatTrans.naturality_assoc φ (Over.homMk i : Over.mk (homOfLE inf_le_right) ⟶
    Over.mk (homOfLE inf_le_right)).op (F.presheaf.germ (W' ⊓ V) y ⟨hW, hy⟩)
  refine (F.presheaf.map_comp_assoc f.op (homOfLE inf_le_left).op _).symm.trans ?_
  refine (F.presheaf.map_comp_assoc (homOfLE inf_le_left).op i.op _).trans (congrArg _ ?_)
  exact h.trans (congrArg _ (F.presheaf.germ_res i y ⟨hW, hy⟩))

/-- The endomorphism of the stalk `F_y` that an endomorphism of `F` over an open set around `y`
induces. -/
noncomputable def endomorphismStalk :
    F.localEndomorphisms.obj (op V) →+ Module.End R (F.presheaf.stalk y) where
  toFun φ := (colimit.desc ((OpenNhds.inclusion y).op ⋙ F.presheaf)
    { pt := F.presheaf.stalk y
      ι :=
        { app W := F.endomorphismGerm hy W.unop.1 W.unop.2 φ
          naturality _ W' f :=
            (F.map_endomorphismGerm hy φ f.unop W'.unop.2).trans (Category.comp_id _).symm } }).hom
  map_zero' := by
    refine congrArg ModuleCat.Hom.hom (colimit.hom_ext fun W ↦ (colimit.ι_desc _ _).trans ?_)
    exact (map_zero (F.endomorphismGerm hy W.unop.1 W.unop.2)).trans comp_zero.symm
  map_add' φ ψ := by
    refine congrArg ModuleCat.Hom.hom (colimit.hom_ext fun W ↦ (colimit.ι_desc _ _).trans ?_)
    refine Eq.trans ?_ (Preadditive.comp_add _ _ _ _ _ _).symm
    refine Eq.trans ?_ (congrArg₂ (· + ·) (colimit.ι_desc _ _) (colimit.ι_desc _ _)).symm
    exact map_add (F.endomorphismGerm hy W.unop.1 W.unop.2) φ ψ

end

/-- `F` is a fine sheaf: it has partitions of unity by endomorphisms. For every locally finite open
cover `U` of `X`, each endomorphism `s` of `F` over an open set `V` is a locally finite sum of
endomorphisms `t α` over `V`, where `t α` is zero on the stalks of `F` outside `U α`.

It is enough to ask this of the identity of `F`: composing an endomorphism with the parts of the
identity gives its own parts (`isFine_iff_exists_partition`). Some authors ask `t α` to vanish on a
neighbourhood of the complement of `U α`. On a normal space this is no more, because the cover can be
shrunk first (`IsFine.exists_partition_near`). -/
def IsFine (F : TopCat.Sheaf (ModuleCat.{u} R) X) : Prop :=
  ∀ (ι : Type u) (U : ι → Opens X), iSup U = ⊤ → LocallyFinite (fun α ↦ (U α : Set X)) →
    ∀ (V : Opens X) (s : F.localEndomorphisms.obj (op V)),
      ∃ t : ι → F.localEndomorphisms.obj (op V),
        (∀ α (y : X) (hy : y ∈ V), y ∉ U α → F.endomorphismStalk hy (t α) = 0) ∧
        ∀ y ∈ V, ∃ (W : Opens X) (hWV : W ≤ V), y ∈ W ∧ ∃ T : Finset ι,
          (∀ α ∉ T, (F.localEndomorphisms.map (homOfLE hWV).op).hom (t α) = 0) ∧
          (F.localEndomorphisms.map (homOfLE hWV).op).hom s =
            ∑ α ∈ T, (F.localEndomorphisms.map (homOfLE hWV).op).hom (t α)

structure FineResolution (K : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℤ) where
  T : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℤ
  ι : K ⟶ T
  quasiIso : QuasiIso ι := by infer_instance
  isFine (n : ℤ) : IsFine (T.X n)

attribute [instance] FineResolution.quasiIso

noncomputable def sectionsOver (U : Opens X) :
    TopCat.Sheaf (ModuleCat.{u} R) X ⥤ ModuleCat.{u} R :=
  TopCat.Sheaf.forget (ModuleCat.{u} R) X ⋙ (evaluation _ _).obj (op U)

instance sectionsOver_additive (U : Opens X) : (sectionsOver (R := R) U).Additive where
  map_add := by intros; rfl

noncomputable def hypercohomology (U : Opens X)
    [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] :
    DerivedCategory.Plus (TopCat.Sheaf (ModuleCat.{u} R) X) ⥤
      DerivedCategory.Plus (ModuleCat.{u} R) :=
  (sectionsOver U).rightDerivedFunctorPlus

def IsConstructible {ι : Type*} (S : ι → Set X)
    (K : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℤ) : Prop :=
  (∀ x : X, ∃ j, x ∈ S j) ∧ ∀ (i : ℤ) (j : ι),
    ((pullback (ModuleCat.{u} R) (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
      TopCat.of (S j) ⟶ X)).obj (K.homology i)).IsLocallyConstant ∧
    ∀ x ∈ S j, Module.Finite R ((K.homology i).presheaf.stalk x)

end TopCat.Sheaf
