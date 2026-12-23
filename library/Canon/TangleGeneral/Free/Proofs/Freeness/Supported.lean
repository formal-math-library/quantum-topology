import Canon.TangleGeneral.Free.Proofs.Freeness.SubDiagram
import Mathlib.CategoryTheory.Yoneda

/-!
# Constructions with countable support

A construction on n-uple simplicial spaces has countable support when every value comes from a
countable diagram and equal values are equal on a countable one.  For such constructions a
subdiagram onto which countable ones retract is an elementary substructure: what lifts in the
whole space lifts in it.

## Main definitions

* `TangleGeneral.Freeness.IsCountablySupported F`, `IsCountablySupportedSpace F`.

## Main results

* `TangleGeneral.Freeness.IsCountablySupported.mem_range_app`: the transfer.
* `TangleGeneral.Freeness.IsCountablySupportedSpace.hom`: maps out of a countable simplicial set.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace TangleGeneral.Freeness

variable {N : ℕ}

/-- A construction with countable support. -/
structure IsCountablySupported (F : NUpleSimplicialSpace.{u} N ⥤ Type u) : Prop where
  /-- Every value comes from a countable diagram. -/
  exists_preimage : ∀ (X) (a : F.obj X), ∃ (W : NUpleSimplicialSpace.{u} N) (f : W ⟶ X)
    (b : F.obj W), IsCountableDiagram W ∧ F.map f b = a
  /-- Values which become equal do so in a countable diagram. -/
  exists_map_eq : ∀ {W X : NUpleSimplicialSpace.{u} N} (f : W ⟶ X), IsCountableDiagram W →
    ∀ a b : F.obj W, F.map f a = F.map f b → ∃ (W' : NUpleSimplicialSpace.{u} N) (g : W ⟶ W')
      (f' : W' ⟶ X), IsCountableDiagram W' ∧ g ≫ f' = f ∧ F.map g a = F.map g b

/-- A construction of spaces with countable support in each dimension. -/
abbrev IsCountablySupportedSpace (F : NUpleSimplicialSpace.{u} N ⥤ SSet.{u}) : Prop :=
  ∀ m, IsCountablySupported (F ⋙ (evaluation _ _).obj m)

variable {X : NUpleSimplicialSpace.{u} N}

/-- Countably many maps into a space from countable diagrams factor through a countable
subdiagram of it. -/
theorem exists_common_cover {ι : Type*} [Countable ι] {W : ι → NUpleSimplicialSpace.{u} N}
    (hW : ∀ i, IsCountableDiagram (W i)) (f : ∀ i, W i ⟶ X) :
    ∃ (S : SubDiagram X) (g : ∀ i, W i ⟶ S.diagram),
      IsCountableDiagram S.diagram ∧ ∀ i, g i ≫ S.incl = f i := by
  refine ⟨⨆ i, SubDiagram.range (f i), fun i ↦ SubDiagram.toRange (f i) ≫
    SubDiagram.mapOfHom (Subfunctor.homOfLe (le_iSup (fun i ↦ SubDiagram.range (f i)) i)),
    fun K m ↦ ?_, fun i ↦ ?_⟩
  · refine Set.countable_coe_iff.2 ?_
    rw [Subfunctor.iSup_obj]
    exact Set.countable_iUnion fun i ↦ countable_range_obj (f i) (hW i) (K, m)
  · exact (SubDiagram.toRange_incl (f i) :)

/-- Two maps into a space from countable diagrams factor through a countable subdiagram of it. -/
theorem exists_cover₂ {V W : NUpleSimplicialSpace.{u} N} (hV : IsCountableDiagram V)
    (hW : IsCountableDiagram W) (p : V ⟶ X) (f : W ⟶ X) :
    ∃ (S : SubDiagram X) (v : V ⟶ S.diagram) (w : W ⟶ S.diagram),
      IsCountableDiagram S.diagram ∧ v ≫ S.incl = p ∧ w ≫ S.incl = f := by
  obtain ⟨S, g, hS, hg⟩ := exists_common_cover (ι := Bool) (W := fun i ↦ if i then V else W)
    (fun i ↦ by cases i <;> assumption)
    (fun i ↦ match i with | true => p | false => f)
  exact ⟨S, g true, g false, hS, hg true, hg false⟩

variable {F G : NUpleSimplicialSpace.{u} N ⥤ Type u} {Y : SubDiagram X}

/-- **Transfer**: a value over `Y` which in the whole space lifts along a natural map of
constructions with countable support lifts over `Y`. -/
theorem IsCountablySupported.mem_range_app (hF : IsCountablySupported F)
    (hG : IsCountablySupported G) (η : G ⟶ F) (hY : RetractsCountable Y)
    (y : F.obj Y.diagram) (h : F.map Y.incl y ∈ Set.range (η.app X)) :
    y ∈ Set.range (η.app Y.diagram) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨V, p, b, hV, rfl⟩ := hF.exists_preimage _ y
  obtain ⟨W, f, c, hW, rfl⟩ := hG.exists_preimage _ a
  obtain ⟨S, v, w, hS, hv, hw⟩ := exists_cover₂ hV hW (p ≫ Y.incl) f
  obtain ⟨S', g, e', hS', hge, heq⟩ := hF.exists_map_eq S.incl hS (F.map v b)
    (η.app S.diagram (G.map w c)) (by
      rw [← NatTrans.naturality_apply η S.incl, ← Functor.map_comp_apply,
        ← Functor.map_comp_apply, hv, hw, ha, Functor.map_comp_apply])
  obtain ⟨r, hr⟩ := hY.exists_retraction hS' (v ≫ g) e' p (by
    rw [Category.assoc, hge, hv])
  refine ⟨G.map (w ≫ g ≫ r) c, ?_⟩
  rw [NatTrans.naturality_apply η, ← hr]
  simp only [Functor.map_comp_apply]
  rw [heq, NatTrans.naturality_apply η]

/-- Countably many equalities in a space hold in one countable diagram. -/
theorem IsCountablySupported.exists_map_eq_forall {ι : Type*} [Countable ι]
    {F : ι → NUpleSimplicialSpace.{u} N ⥤ Type u} (hF : ∀ i, IsCountablySupported (F i))
    {W : NUpleSimplicialSpace.{u} N} (f : W ⟶ X) (hW : IsCountableDiagram W)
    (a b : ∀ i, (F i).obj W) (h : ∀ i, (F i).map f (a i) = (F i).map f (b i)) :
    ∃ (W' : NUpleSimplicialSpace.{u} N) (g : W ⟶ W') (f' : W' ⟶ X), IsCountableDiagram W' ∧
      g ≫ f' = f ∧ ∀ i, (F i).map g (a i) = (F i).map g (b i) := by
  choose W₁ g₁ f₁ hW₁ hg₁ heq using fun i ↦ (hF i).exists_map_eq f hW (a i) (b i) (h i)
  obtain ⟨S₁, g, hS₁, hg⟩ := exists_common_cover hW₁ f₁
  obtain ⟨S, v, w, hS, hv, hw⟩ := exists_cover₂ hW hS₁ f S₁.incl
  refine ⟨S.diagram, v, S.incl, hS, hv, fun i ↦ ?_⟩
  have e : g₁ i ≫ g i ≫ w = v := S.incl_cancel (by
    rw [Category.assoc, Category.assoc, hw, hg i, hg₁ i, hv])
  rw [← e]
  simp only [Functor.map_comp_apply]
  rw [heq i]

/-- **Maps out of a countable simplicial set** into a construction of spaces with countable
support form one with countable support. -/
theorem IsCountablySupportedSpace.hom {F : NUpleSimplicialSpace.{u} N ⥤ SSet.{u}}
    (hF : IsCountablySupportedSpace F) (K : SSet.{u}) (hK : ∀ m, Countable (K.obj m)) :
    IsCountablySupported (F ⋙ coyoneda.obj (op K)) := by
  have : Countable SimplexCategoryᵒᵖ := Opposite.equivToOpposite.symm.injective.countable
  have := hK
  have (m m' : SimplexCategoryᵒᵖ) : Countable (m ⟶ m') :=
    (Quiver.Hom.unop_inj (X := m) (Y := m')).countable
  refine ⟨fun X a ↦ ?_, fun {W X} f hW a b h ↦ ?_⟩
  · choose W₁ f₁ b₁ hW₁ hb₁ using fun p : Σ m, K.obj m ↦
      (hF p.1).exists_preimage X (a.app p.1 p.2)
    obtain ⟨S, g, hS, hg⟩ := exists_common_cover hW₁ f₁
    let v : ∀ m (x : K.obj m), (F.obj S.diagram).obj m := fun m x ↦
      (F.map (g ⟨m, x⟩)).app m (b₁ ⟨m, x⟩)
    have hv : ∀ m (x : K.obj m), (F.map S.incl).app m (v m x) = a.app m x := fun m x ↦ by
      rw [← hb₁ ⟨m, x⟩, ← hg ⟨m, x⟩]
      exact (Functor.map_comp_apply (F ⋙ (evaluation _ _).obj m) (g ⟨m, x⟩) S.incl _).symm
    -- naturality holds in the space, hence in a countable diagram
    obtain ⟨W', g', f', hW', hg', heq⟩ := IsCountablySupported.exists_map_eq_forall
      (ι := Σ m m' : SimplexCategoryᵒᵖ, (m ⟶ m') × K.obj m) (fun p ↦ hF p.2.1) S.incl hS
      (fun p ↦ v p.2.1 (K.map p.2.2.1 p.2.2.2))
      (fun p ↦ (F.obj S.diagram).map p.2.2.1 (v p.1 p.2.2.2)) fun ⟨m, m', φ, x⟩ ↦ by
        change (F.map S.incl).app m' _ = (F.map S.incl).app m' _
        rw [hv, NatTrans.naturality_apply, NatTrans.naturality_apply, hv]
    refine ⟨W', f', { app := fun m ↦ ↾fun x ↦ (F.map g').app m (v m x)
                      naturality := fun m m' φ ↦ ?_ }, hW', ?_⟩
    · refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
      exact (heq ⟨m, m', φ, x⟩).trans (NatTrans.naturality_apply (F.map g') φ _)
    · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
      refine Eq.trans ?_ (hv m x)
      rw [← hg']
      exact (Functor.map_comp_apply (F ⋙ (evaluation _ _).obj m) g' f' _).symm
  · obtain ⟨W', g, f', hW', hg, heq⟩ := IsCountablySupported.exists_map_eq_forall
      (ι := Σ m, K.obj m) (fun p ↦ hF p.1) f hW (fun p ↦ a.app p.1 p.2) (fun p ↦ b.app p.1 p.2)
      fun p ↦ congrArg (fun e : K ⟶ F.obj X ↦ e.app p.1 p.2) h
    exact ⟨W', g, f', hW', hg,
      SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ heq ⟨m, x⟩⟩

end TangleGeneral.Freeness
