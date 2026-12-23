import Canon.PrTensor.Presentation.Proofs.Model.CellFunctorEnds
import Canon.PrTensor.Presentation.Proofs.Model.CodeMapEquivalence
import Canon.PrTensor.Presentation.Proofs.Model.CollageEdgeEnds
import Canon.PrTensor.Presentation.Proofs.Model.StringColumn

/-!
# Strings of length one that are trivial at both ends

A string of length one between the edges of two bimodule categories that is degenerate at both
ends is, up to a morphism fixing the ends, that of a cocontinuous bimodule functor; the morphisms
fixing the ends are exactly the transformations.

## Main results

* `BraidedDualizability.TensModel.TensorCatBimodule.exists_moritaFunctor_iso`: strings are
  functors;
* `BraidedDualizability.TensModel.TensorCatBimodule.moritaFunctor_map_bijective`: morphisms fixing
  the ends are transformations.
-/

universe v u

noncomputable section

open CategoryTheory MonoidalCategory Simplicial Opposite
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear

namespace BraidedDualizability.TensModel

open BrTensModel.Universe

open Canon

/-- In a thin category a morphism between equal objects is an identity. -/
theorem heq_id_of_isThin {A : Type u} [Category.{v} A] [Quiver.IsThin A] {a b : A} (f : a ⟶ b)
    (e : a = b) : HEq f (𝟙 a) := by
  subst e
  exact heq_of_eq (Subsingleton.elim _ _)

/-- A composite of two identities, up to equalities of objects, is one. -/
theorem heq_id_comp {A : Type u} [Category.{v} A] {a b c : A} {f : a ⟶ b} {g : b ⟶ c}
    (e : a = b) (e' : b = c) (hf : HEq f (𝟙 a)) (hg : HEq g (𝟙 b)) : HEq (f ≫ g) (𝟙 a) := by
  subst e e'
  rw [eq_of_heq hf, eq_of_heq hg, Category.comp_id]

variable {k : Type u} [Field k]

namespace LevelHom

variable {P : Type} [Preorder P]

/-- Icons between diagrams of collages are known at the point. -/
theorem app_ext_of_eq_ofCollage {L L' : LevelData k 1 P} {B B' : Collage k P}
    (e : L = LevelData.ofCollage B) (e' : L' = LevelData.ofCollage B') {F G : LevelHom L L'}
    {η θ : F ⟶ G} (h : η.app (fullColour 1) = θ.app (fullColour 1)) : η = θ := by
  subst e e'
  exact (atPoint B B').map_injective h

end LevelHom

namespace LevelCondition

variable {C : LevelCondition k} {P R : Type} [Preorder P] [Preorder R]

/-- A string with given vertices. -/
theorem exists_eq_mk {m : ℕ} {x : C.StringCat m P R} {V : R → C.Obj m P} (h : x.1 = V) :
    ∃ s : C.StringsWith V, x = ⟨V, s⟩ := by
  subst h
  exact ⟨x.2, rfl⟩

/-- Equal strings have equal edges, colour by colour. -/
theorem heq_map_hom {m : ℕ} {x y : C.StringCat m P R} (e : x = y) {β γ : R} (h : β ≤ γ)
    (S : Fin m → Bool) : HEq ((x.2.map h).hom S) ((y.2.map h).hom S) := by
  subst e
  rfl

variable {V : Fin 2 → C.Obj 1 P} {s t : C.StringsWith V} (η : s ⟶ t)

/-- A morphism of equal strings of diagrams of a collage is an identity as soon as it is one at
the edge over the point. -/
theorem heq_id_of_edge {B : Collage k P} (hV : ∀ β, (V β).1 = LevelData.ofCollage B)
    (e : (⟨V, s⟩ : C.StringCat 1 P (Fin 2)) = ⟨V, t⟩)
    (h : HEq ((η.app (Fin.zero_le (1 : Fin 2))).app (fullColour 1))
      (𝟙 ((s.map (Fin.zero_le (1 : Fin 2))).hom (fullColour 1)))) :
    HEq ((C.stringIncl V).map η) (𝟙 (⟨V, s⟩ : C.StringCat 1 P (Fin 2))) := by
  obtain rfl : s = t := eq_of_heq (Sigma.mk.inj e).2
  suffices η = 𝟙 s by
    subst this
    exact heq_of_eq ((C.stringIncl V).map_id s)
  refine LevelString.hom_ext fun {β γ} hh ↦ ?_
  fin_cases β <;> fin_cases γ
  · exact (LevelString.app_refl η _).trans (LevelString.app_refl (𝟙 s) _).symm
  · exact LevelHom.app_ext_of_eq_ofCollage (hV 0) (hV 1) (eq_of_heq h)
  · exact absurd hh (by decide)
  · exact (LevelString.app_refl η _).trans (LevelString.app_refl (𝟙 s) _).symm

/-- A morphism of equal strings that is an identity is one at every edge and colour. -/
theorem heq_id_app {m : ℕ} {V : Fin 2 → C.Obj m P} {s t : C.StringsWith V} {η : s ⟶ t}
    (e : (⟨V, s⟩ : C.StringCat m P (Fin 2)) = ⟨V, t⟩)
    (h : HEq ((C.stringIncl V).map η) (𝟙 (⟨V, s⟩ : C.StringCat m P (Fin 2)))) {β γ : Fin 2}
    (hh : β ≤ γ) (S : Fin m → Bool) : HEq ((η.app hh).app S) (𝟙 ((s.map hh).hom S)) := by
  obtain rfl : s = t := eq_of_heq (Sigma.mk.inj e).2
  obtain rfl : η = 𝟙 s := (C.stringIncl V).map_injective
    ((eq_of_heq h).trans ((C.stringIncl V).map_id s).symm)
  rfl

end LevelCondition

open LevelCondition BrTensModel.Universe.TensorMoritaDiagram

namespace TensorCatBimodule

variable {S T : Canon.TensorCat.{u, u, u + 1} k}
  {M N : Canon.TensorCatBimodule S T}

/-- A string whose edge is, at the point, that of a bimodule functor up to an icon fixing the ends
is the string of that functor. -/
theorem exists_iso_moritaFunctor
    {s : (moritaCondition k).StringsWith ![moritaLevel M, moritaLevel N]}
    {x : (moritaStrings k).cat 1 1 1} (hx : x = ⟨_, s⟩)
    (h₁ : ((moritaStrings k).restrB 1 1 (SimplexCategory.δ 1)).obj x = moritaEdge M)
    (h₀ : ((moritaStrings k).restrB 1 1 (SimplexCategory.δ 0)).obj x = moritaEdge N)
    (hl : ((moritaStrings k).restrA 1 (SimplexCategory.δ 1) 1).obj x =
      ((moritaStrings k).restrB 1 0 (SimplexCategory.σ 0)).obj (TensorCat.moritaObj S))
    (hr : ((moritaStrings k).restrA 1 (SimplexCategory.δ 0) 1).obj x =
      ((moritaStrings k).restrB 1 0 (SimplexCategory.σ 0)).obj (TensorCat.moritaObj T))
    (F : BimHom k S.carrier T.carrier M.carrier N.carrier)
    (u : (LevelHom.atPoint (collage M) (collage N)).obj (s.map (Fin.zero_le (1 : Fin 2))) ≅
      (collageMap M N).obj F) (hu : CollageHom.FixesEnds u.hom) :
    ∃ e : x ≅ (moritaFunctor M N).obj F, FixesEnds e.hom := by
  subst hx
  obtain ⟨i, hi⟩ := LevelString.exists_iso_of_edge (x := s)
    (y := LevelString.ofHom (LevelHom.ofCollageHom ((collageMap M N).obj F)))
    ((LevelHom.atPoint (collage M) (collage N)).preimageIso
      (Y := LevelHom.ofCollageHom ((collageMap M N).obj F)) u)
  have hi' : (i.hom.app (Fin.zero_le (1 : Fin 2))).app (fullColour 1) = u.hom :=
    (congrArg (fun η : LevelHom.Icon _ _ ↦ η.app (fullColour 1)) hi).trans
      ((LevelHom.atPoint (collage M) (collage N)).map_preimage
        (Y := LevelHom.ofCollageHom ((collageMap M N).obj F)) u.hom)
  refine ⟨((moritaCondition k).stringIncl _).mapIso i, fun j ↦ ⟨?_, ?_⟩⟩
  · fin_cases j
    · refine heq_id_of_edge _ (B := TensorCat.collage T) (fun β ↦ ?_) ?_ ?_
      · exact (congrArg Subtype.val (congrFun (congrArg Sigma.fst hr) β)).trans
          (LevelData.pullback_self _)
      · exact hr.trans (moritaFunctor_right M N F).symm
      · refine HEq.trans (heq_of_eq ?_) (hu (SimplexCategory.δ 0))
        exact congrArg (CollageHom.restrictFunctor _).map hi'
    · refine heq_id_of_edge _ (B := TensorCat.collage S) (fun β ↦ ?_) ?_ ?_
      · exact (congrArg Subtype.val (congrFun (congrArg Sigma.fst hl) β)).trans
          (LevelData.pullback_self _)
      · exact hl.trans (moritaFunctor_left M N F).symm
      · refine HEq.trans (heq_of_eq ?_) (hu (SimplexCategory.δ 1))
        exact congrArg (CollageHom.restrictFunctor _).map hi'
  · fin_cases j
    · exact @heq_id_of_isThin _ _ (isThin_stringCat (R := Fin 1)) _ _ _
        (h₀.trans (moritaFunctor_target M N F).symm)
    · exact @heq_id_of_isThin _ _ (isThin_stringCat (R := Fin 1)) _ _ _
        (h₁.trans (moritaFunctor_source M N F).symm)

/-- The vertices of a string between two bimodule categories. -/
theorem fst_eq_of_ends {x : (moritaStrings k).cat 1 1 1}
    (h₁ : ((moritaStrings k).restrB 1 1 (SimplexCategory.δ 1)).obj x = moritaEdge M)
    (h₀ : ((moritaStrings k).restrB 1 1 (SimplexCategory.δ 0)).obj x = moritaEdge N) :
    x.1 = ![moritaLevel M, moritaLevel N] := by
  funext β
  fin_cases β
  · exact (LevelCondition.Obj.pullback_self _).symm.trans (congrFun (congrArg Sigma.fst h₁) 0)
  · exact (LevelCondition.Obj.pullback_self _).symm.trans (congrFun (congrArg Sigma.fst h₀) 0)

/-- Every string between two bimodule categories degenerate at the ends is that of a functor. -/
theorem exists_moritaFunctor_iso (x : (moritaStrings k).cat 1 1 1)
    (h₁ : ((moritaStrings k).restrB 1 1 (SimplexCategory.δ 1)).obj x = moritaEdge M)
    (h₀ : ((moritaStrings k).restrB 1 1 (SimplexCategory.δ 0)).obj x = moritaEdge N)
    (hl : ((moritaStrings k).restrA 1 (SimplexCategory.δ 1) 1).obj x =
      ((moritaStrings k).restrB 1 0 (SimplexCategory.σ 0)).obj (TensorCat.moritaObj S))
    (hr : ((moritaStrings k).restrA 1 (SimplexCategory.δ 0) 1).obj x =
      ((moritaStrings k).restrB 1 0 (SimplexCategory.σ 0)).obj (TensorCat.moritaObj T)) :
    ∃ (F : BimHom k S.carrier T.carrier M.carrier N.carrier)
      (e : x ≅ (moritaFunctor M N).obj F), FixesEnds e.hom := by
  obtain ⟨s, rfl⟩ := exists_eq_mk (fst_eq_of_ends h₁ h₀)
  let H : CollageHom (collage M) (collage N) :=
    (LevelHom.atPoint (collage M) (collage N)).obj (s.map (Fin.zero_le (1 : Fin 2)))
  have hs : HEq (H.pullback (SimplexCategory.δ 1)) (CollageHom.id (TensorCat.collage S)) :=
    heq_map_hom hl (Fin.zero_le (1 : Fin 2)) (fullColour 1)
  have ht : HEq (H.pullback (SimplexCategory.δ 0)) (CollageHom.id (TensorCat.collage T)) :=
    heq_map_hom hr (Fin.zero_le (1 : Fin 2)) (fullColour 1)
  rw [SimplexCategory.δ_one_eq_const] at hs
  rw [SimplexCategory.δ_zero_eq_const] at ht
  obtain ⟨F', u, hu⟩ := Collage.exists_edgeMap_iso (M := code M) (N := code N) H (eq_of_heq hs)
    (eq_of_heq ht)
  have := isEquivalence_codeMap M N
  let v := ((codeMap M N).objObjPreimageIso F').symm
  refine ⟨_, exists_iso_moritaFunctor rfl h₁ h₀ hl hr ((codeMap M N).objPreimage F')
    (u ≪≫ (Collage.edgeFunctor (TensorCat.code S) (TensorCat.code T) (code M) (code N)).mapIso v)
    ?_⟩
  intro f
  refine HEq.trans (heq_of_eq ((CollageHom.pullbackFunctor f).map_comp _ _)) ?_
  refine heq_id_comp ?_ ?_ (hu f) (Collage.edgeIcon_fixesEnds v.hom f) <;>
    rw [SimplexCategory.eq_const_of_zero f] <;> generalize f.toOrderHom 0 = i <;> fin_cases i
  exacts [eq_of_heq hs, eq_of_heq ht, rfl, rfl]

/-- Transformations are the morphisms of strings fixing the ends. -/
theorem moritaFunctor_map_bijective
    (F G : BimHom k S.carrier T.carrier M.carrier N.carrier) :
    Function.Bijective fun η : F ⟶ G ↦
      (⟨(moritaFunctor M N).map η, moritaFunctor_fixesEnds M N η⟩ :
        { u : (moritaFunctor M N).obj F ⟶ (moritaFunctor M N).obj G // FixesEnds u }) := by
  have := isEquivalence_codeMap M N
  refine ⟨fun η θ e ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · refine (codeMap M N).map_injective ((Collage.edgeIcon_bijective _ _).1 (Subtype.ext ?_))
    exact congrArg
      (fun w : LevelString.Icon _ _ ↦ (w.app (Fin.zero_le (1 : Fin 2))).app (fullColour 1))
      (((moritaCondition k).stringIncl _).map_injective (congrArg Subtype.val e))
  · let W : Fin 2 → LevelData k 1 (Fin ((⦋1⦌ : SimplexCategory).len + 1)) :=
      fun β ↦ ((![moritaLevel M, moritaLevel N] :
        Fin 2 → (moritaCondition k).Obj 1 (Fin ((⦋1⦌ : SimplexCategory).len + 1))) β).1
    obtain ⟨w, rfl⟩ :=
      ((moritaCondition k).stringIncl ![moritaLevel M, moritaLevel N]).map_surjective
        (X := LevelString.ofHom (W := W) (LevelHom.ofCollageHom ((collageMap M N).obj F)))
        (Y := LevelString.ofHom (W := W) (LevelHom.ofCollageHom ((collageMap M N).obj G))) u
    let θ : (collageMap M N).obj F ⟶ (collageMap M N).obj G :=
      (w.app (Fin.zero_le (1 : Fin 2))).app (fullColour 1)
    have hθ : CollageHom.FixesEnds θ := fun f ↦ by
      obtain rfl | rfl : f = SimplexCategory.δ 1 ∨ f = SimplexCategory.δ 0 := by
        rw [SimplexCategory.eq_const_of_zero f]
        generalize f.toOrderHom 0 = i
        fin_cases i
        exacts [Or.inl SimplexCategory.δ_one_eq_const.symm,
          Or.inr SimplexCategory.δ_zero_eq_const.symm]
      · exact heq_id_app ((moritaFunctor_left M N F).trans (moritaFunctor_left M N G).symm)
          (hu 1).1 (Fin.zero_le (1 : Fin 2)) (fullColour 1)
      · exact heq_id_app ((moritaFunctor_right M N F).trans (moritaFunctor_right M N G).symm)
          (hu 0).1 (Fin.zero_le (1 : Fin 2)) (fullColour 1)
    obtain ⟨η', hη'⟩ := (Collage.edgeIcon_bijective _ _).2 ⟨θ, hθ⟩
    obtain ⟨η, rfl⟩ := (codeMap M N).map_surjective η'
    refine ⟨η, Subtype.ext (congrArg ((moritaCondition k).stringIncl _).map ?_)⟩
    refine LevelString.hom_ext fun {β γ} h ↦ ?_
    fin_cases β <;> fin_cases γ
    · exact (LevelString.app_refl _ _).trans (LevelString.app_refl w _).symm
    · exact (LevelHom.atPoint (collage M) (collage N)).map_injective (congrArg Subtype.val hη')
    · exact absurd h (by decide)
    · exact (LevelString.app_refl _ _).trans (LevelString.app_refl w _).symm

end TensorCatBimodule

end BraidedDualizability.TensModel

end
