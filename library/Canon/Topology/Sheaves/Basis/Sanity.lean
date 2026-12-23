import Canon.Topology.Sheaves.Basis
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

universe u v w

open CategoryTheory Limits TopologicalSpace Opposite

namespace TopCat.BasisPresheaf

variable {C : Type u} [Category.{v} C] {X : TopCat.{w}} {B : Set (Opens X)}

/-- A presheaf `P` on `X` restricts to a presheaf on `B` with the same values and the same
restriction maps `P(V) ⟶ P(U)` for `U ⊆ V` in `B`. -/
theorem exists_basisPresheaf_restrict (P : X.Presheaf C) :
    ∃ (F : BasisPresheaf C B) (e : ∀ U : ObjectProperty.FullSubcategory (· ∈ B),
        F.obj (op U) ≅ P.obj (op U.obj)),
      ∀ (U V : ObjectProperty.FullSubcategory (· ∈ B)) (h : U.obj ≤ V.obj),
        F.map (ObjectProperty.homMk (homOfLE h)).op ≫ (e U).hom =
          (e V).hom ≫ P.map (homOfLE h).op :=
  ⟨(ObjectProperty.ι (· ∈ B)).op ⋙ P, fun _ => Iso.refl _, fun _ _ _ => by
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    rfl⟩

/-- On the empty family of open sets all presheaves are isomorphic: a presheaf on `∅` carries no
data. -/
theorem nonempty_iso_of_empty (F G : BasisPresheaf C (∅ : Set (Opens X))) :
    Nonempty (F ≅ G) := by
  have : IsEmpty (ObjectProperty.FullSubcategory (· ∈ (∅ : Set (Opens X))))ᵒᵖ :=
    ⟨fun U => by simpa using U.unop.property⟩
  exact ⟨NatIso.ofComponents (fun U => isEmptyElim U) (fun {U} => isEmptyElim U)⟩

/-- For `U ∈ B` the extension has value `F(U)`: the counit `F'(U) ⟶ F(U)` is an isomorphism. -/
theorem nonempty_extend_obj_iso [HasLimitsOfSize.{w, w} C] (F : BasisPresheaf C B)
    (U : ObjectProperty.FullSubcategory (· ∈ B)) :
    Nonempty ((extend F).obj (op U.obj) ≅ F.obj (op U)) := by
  have := (Functor.pointwiseRightKanExtensionIsPointwiseRightKanExtension
    (ObjectProperty.ι (· ∈ B)).op F).isIso_hom
  exact ⟨(@asIso _ _ _ _ _ this).app (op U)⟩

/-- If the empty open set is not in `B`, no member of `B` lies inside it, so the extension has
the empty limit, a terminal object, as its value on `∅`. -/
theorem nonempty_isTerminal_extend_bot [HasLimitsOfSize.{w, w} C] (F : BasisPresheaf C B)
    (h : ⊥ ∉ B) : Nonempty (IsTerminal ((extend F).obj (op ⊥))) := by
  have : IsEmpty (StructuredArrow (op (⊥ : Opens X)) (ObjectProperty.ι (· ∈ B)).op) :=
    ⟨fun j => h (by
      have hle : j.right.unop.obj ≤ ⊥ := leOfHom j.hom.unop
      rw [le_bot_iff] at hle
      exact hle ▸ j.right.unop.property)⟩
  change Nonempty (IsTerminal
    (limit (StructuredArrow.proj (op (⊥ : Opens X)) (ObjectProperty.ι (· ∈ B)).op ⋙ F)))
  exact ⟨IsTerminal.ofUniqueHom
    (fun T => limit.lift _ ⟨T, ⟨fun j => isEmptyElim j, fun j => isEmptyElim j⟩⟩)
    (fun _ _ => limit.hom_ext fun j => isEmptyElim j)⟩

/-- Condition (F) applied to the empty covering: if `∅ ∈ B`, then `F(∅)` is terminal. -/
theorem IsSheaf.nonempty_isTerminal_bot {F : BasisPresheaf C B} (hF : IsSheaf F) (h : ⊥ ∈ B) :
    Nonempty (IsTerminal (F.obj (op ⟨⊥, h⟩))) := by
  have key := fun T : C => hF ⟨⊥, h⟩ (ι := PEmpty.{w + 1}) PEmpty.elim (iSup_of_empty _) T
    (fun i => i.elim) (fun i => i.elim)
  exact ⟨IsTerminal.ofUniqueHom (fun T => (key T).exists.choose)
    (fun T m => (key T).unique (fun i => i.elim) (key T).exists.choose_spec)⟩

/-- A sheaf of types on `X` restricts, on a basis `B`, to a presheaf on `B` satisfying
condition (F). -/
theorem isSheaf_restrict (hB : Opens.IsBasis B) (P : X.Presheaf (Type w)) (hP : P.IsSheaf) :
    IsSheaf ((ObjectProperty.ι (· ∈ B)).op ⋙ P) := by
  intro U ι V hV T f hf
  let PS : X.Sheaf (Type w) := ⟨P, hP⟩
  have hcomp : ∀ t : T, Presheaf.IsCompatible P (fun i => (V i).obj) (fun i => f i t) := by
    intro t i j
    refine PS.eq_of_locally_eq'
      (fun W : {W : Opens X // W ∈ B ∧ W ≤ (V i).obj ⊓ (V j).obj} => W.1)
      ((V i).obj ⊓ (V j).obj) (fun W => homOfLE W.2.2) ?_ _ _ ?_
    · intro x hx
      obtain ⟨W, hWB, hxW, hW⟩ := Opens.isBasis_iff_nbhd.mp hB hx
      exact Opens.mem_iSup.mpr ⟨⟨W, hWB, hW⟩, hxW⟩
    · intro W
      have e1 : P.map (Opens.infLELeft (V i).obj (V j).obj).op ≫ P.map (homOfLE W.2.2).op =
          ((ObjectProperty.ι (· ∈ B)).op ⋙ P).map
            (ObjectProperty.homMk (homOfLE (W.2.2.trans inf_le_left)) :
              (⟨W.1, W.2.1⟩ : ObjectProperty.FullSubcategory (· ∈ B)) ⟶ V i).op := by
        rw [← P.map_comp]
        rfl
      have e2 : P.map (Opens.infLERight (V i).obj (V j).obj).op ≫ P.map (homOfLE W.2.2).op =
          ((ObjectProperty.ι (· ∈ B)).op ⋙ P).map
            (ObjectProperty.homMk (homOfLE (W.2.2.trans inf_le_right)) :
              (⟨W.1, W.2.1⟩ : ObjectProperty.FullSubcategory (· ∈ B)) ⟶ V j).op := by
        rw [← P.map_comp]
        rfl
      have := types_congr_hom
        (hf i j ⟨W.1, W.2.1⟩ (W.2.2.trans inf_le_left) (W.2.2.trans inf_le_right)) t
      rw [types_comp_apply, types_comp_apply, ← e1, ← e2, types_comp_apply,
        types_comp_apply] at this
      exact this
  have ex := fun t : T => PS.existsUnique_gluing' (fun i => (V i).obj) U.obj
    (fun i => homOfLE ((le_iSup (fun k => (V k).obj) i).trans hV.le)) hV.ge
    (fun i => f i t) (hcomp t)
  refine ⟨TypeCat.ofHom fun t => (ex t).exists.choose, ?_, ?_⟩
  · intro i
    ext t
    exact (ex t).exists.choose_spec i
  · intro g hg
    ext t
    refine (ex t).unique (fun i => ?_) (ex t).exists.choose_spec
    have := types_congr_hom (hg i) t
    rw [types_comp_apply] at this
    exact this

/-- The constant presheaf with value `Bool` on `B = {∅}` does not satisfy condition (F): the empty
covering of `∅` would force `Bool` to be terminal. -/
theorem not_isSheaf_const_bool :
    ¬ IsSheaf ((Functor.const (ObjectProperty.FullSubcategory
      (· ∈ ({⊥} : Set (Opens (TopCat.of PUnit.{1})))))ᵒᵖ).obj Bool) := by
  intro hF
  obtain ⟨t⟩ := hF.nonempty_isTerminal_bot (Set.mem_singleton _)
  have := types_congr_hom (t.hom_ext (TypeCat.ofHom fun b : Bool => b)
    (TypeCat.ofHom fun b : Bool => !b)) true
  simp at this

end TopCat.BasisPresheaf
