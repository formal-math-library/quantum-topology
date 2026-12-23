/-
Tests for the restriction of bimodule categories and of bimodule functors.
-/
import Canon.Lemmas.FurtherTheory.CentreAutoequivalence.Restrict
import Canon.Lemmas.FusionFieldTheory.Pivotal.TwistedRegular
import Canon.Published3.TensorCat.RestrictBimodule
import Canon.TensorCat.GradedExtension

/-!
# Tests for the restriction of bimodule categories

* Objects act as their images.  The bimodule category of a graded extension, and the library's
  restriction along one functor on both sides, are cases.
* Restriction of bimodule functors is faithful and keeps identities and composites.  Along identity
  functors it is an equivalence.
* Vector spaces graded by `ℤ/2` with the degree forgotten on the right: an odd line acts trivially
  from the right but not from the left.
-/

namespace Published3.RestrictBimoduleSanity

universe w v u

open CategoryTheory MonoidalCategory TensorCat FusionFieldTheory
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear Functor.OplaxRightLinear
  Functor.LeftLinear Functor.RightLinear
open scoped MonoidalLeftAction MonoidalRightAction

section General

variable {k : Type w} [Field k] {A B C D : FinTensorCat.{w, v, u} k}
  (F : A.carrier ⥤ C.carrier) [F.Monoidal] (hF : IsRightExactLinear k F)
  (G : B.carrier ⥤ D.carrier) [G.Monoidal] (hG : IsRightExactLinear k G)

/-- Value. An object of `A` acts as its image in `C`. -/
theorem actionLeft_eq (M : FinBimodCat k C D) (a : A.carrier) :
    MonoidalLeftAction.actionLeft (restrictBimodule F hF G hG M).carrier a =
      MonoidalLeftAction.actionLeft M.carrier (F.obj a) :=
  rfl

/-- Value. An object of `B` acts as its image in `D`. -/
theorem actionRight_eq (M : FinBimodCat k C D) (b : B.carrier) :
    MonoidalRightAction.actionRight (restrictBimodule F hF G hG M).carrier b =
      MonoidalRightAction.actionRight M.carrier (G.obj b) :=
  rfl

/-- Property. The library's restriction along one functor on both sides is this one. -/
theorem restrict_eq (M : FinBimodCat k C C) :
    FurtherTheory.CentreAutoequivalence.restrict F M hF = restrictBimodule F hF F hF M :=
  rfl

/-- Property. A graded extension of `C`, as a bimodule category over `C`, is the restriction of the
regular bimodule category of the whole extension. -/
theorem toBimod_eq {C : FinTensorCat.{w, w, w + 1} k} {Γ : Type*} [Group Γ]
    (E : GradedExtension C Γ) :
    E.toBimod = restrictBimodule E.incl E.incl_isRightExactLinear E.incl E.incl_isRightExactLinear
      (FinBimodCat.regular E.total) :=
  rfl

/-- Property. Restriction keeps identity functors. -/
theorem restrict_id (M : FinBimodCat k C D) :
    (restrictBimoduleFunctor F hF G hG M M).obj (𝟙 M) = 𝟙 (restrictBimodule F hF G hG M) :=
  rfl

/-- Property. Restriction keeps composites. -/
theorem restrict_comp {M N P : FinBimodCat k C D} (Φ : M ⟶ N) (Ψ : N ⟶ P) :
    (restrictBimoduleFunctor F hF G hG M P).obj (Φ ≫ Ψ) =
      (restrictBimoduleFunctor F hF G hG M N).obj Φ ≫
        (restrictBimoduleFunctor F hF G hG N P).obj Ψ :=
  rfl

/-- Property. Different transformations have different restrictions. -/
theorem faithful (M N : FinBimodCat k C D) : (restrictBimoduleFunctor F hF G hG M N).Faithful where
  map_injective {_ _ η θ} h := by
    have h' : η.1 = θ.1 := (congrArg Subtype.val h :)
    exact Subtype.ext h'

end General

section Full

variable {k : Type w} [Field k] {A B C D : FinTensorCat.{w, v, u} k}
  (F : A.carrier ⥤ C.carrier) [F.Monoidal] (hF : IsRightExactLinear k F)
  (G : B.carrier ⥤ D.carrier) [G.Monoidal] (hG : IsRightExactLinear k G)

/-- Property. When every object of `C` and of `D` is isomorphic to an image, all transformations
over `A` and `B` are transformations over `C` and `D`. -/
theorem full [F.EssSurj] [G.EssSurj] (M N : FinBimodCat k C D) :
    (restrictBimoduleFunctor F hF G hG M N).Full where
  map_surjective {Φ Ψ} η := by
    let θ : Φ.toFunctor ⟶ Ψ.toFunctor := η.1
    refine ⟨⟨θ, fun c m => ?_, fun m d => ?_⟩, rfl⟩
    · have i := F.objObjPreimageIso c
      have h : δₗ Φ.toFunctor (F.obj (F.objPreimage c)) m ≫ F.obj (F.objPreimage c) ⊴ₗ θ.app m =
          θ.app (F.obj (F.objPreimage c) ⊙ₗ m) ≫ δₗ Ψ.toFunctor (F.obj (F.objPreimage c)) m :=
        η.2.1 (F.objPreimage c) m
      rw [← cancel_epi (Φ.toFunctor.map (i.hom ⊵ₗ m)), δₗ_naturality_left_assoc,
        ← MonoidalLeftAction.action_exchange, reassoc_of% h, θ.naturality_assoc,
        δₗ_naturality_left]
    · have i := G.objObjPreimageIso d
      have h : δᵣ Φ.toFunctor m (G.obj (G.objPreimage d)) ≫ θ.app m ⊵ᵣ G.obj (G.objPreimage d) =
          θ.app (m ⊙ᵣ G.obj (G.objPreimage d)) ≫ δᵣ Ψ.toFunctor m (G.obj (G.objPreimage d)) :=
        η.2.2 m (G.objPreimage d)
      rw [← cancel_epi (Φ.toFunctor.map (m ⊴ᵣ i.hom)), δᵣ_naturality_right_assoc,
        MonoidalRightAction.action_exchange, reassoc_of% h, θ.naturality_assoc,
        δᵣ_naturality_right]

end Full

section Graded

/-- The group with two elements. -/
abbrev Z2 : Type := Multiplicative (ZMod 2)

/-- Value. On vector spaces graded by `ℤ/2`, with the right action restricted along the functor that
forgets degrees, the odd line acts from the right as the identity. -/
theorem actionRight_forget : Nonempty (MonoidalRightAction.actionRight
    (restrictBimodule (𝟭 (gradedVect ℚ Z2).carrier) isRightExactLinear_id
      (changeOfGroup (1 : Z2 →* Z2)) (isRightExactLinear_changeOfGroup 1)
      (FinBimodCat.regular (gradedVect ℚ Z2))).carrier
      (line ℚ (Multiplicative.ofAdd (1 : ZMod 2))) ≅ 𝟭 _) := by
  obtain ⟨u⟩ := VecG.nonempty_unit_iso_single (k := ℚ)
    (ω := (1 : groupCohomology.mulCocycles₃ Z2 ℚˣ))
  exact ⟨(MonoidalRightAction.curriedAction (gradedVect ℚ Z2).carrier
    (gradedVect ℚ Z2).carrier).mapIso u.symm ≪≫ MonoidalRightAction.actionUnitNatIso _ _⟩

/-- Non-example. From the left the odd line does not act as the identity. -/
theorem not_actionLeft_forget : ¬Nonempty (MonoidalLeftAction.actionLeft
    (restrictBimodule (𝟭 (gradedVect ℚ Z2).carrier) isRightExactLinear_id
      (changeOfGroup (1 : Z2 →* Z2)) (isRightExactLinear_changeOfGroup 1)
      (FinBimodCat.regular (gradedVect ℚ Z2))).carrier
      (line ℚ (Multiplicative.ofAdd (1 : ZMod 2))) ≅ 𝟭 _) := fun ⟨e⟩ =>
  absurd (VecG.single_iso_iff.1 ⟨(lineMulIso _ 1).symm ≪≫ e.app (line ℚ 1)⟩)
    (by decide : Multiplicative.ofAdd (1 : ZMod 2) * 1 ≠ 1)

/-- Value. Restriction along identity functors distinguishes the endomorphisms of bimodule functors
on graded vector spaces. -/
theorem faithful_gradedVect : (restrictBimoduleFunctor (𝟭 (gradedVect ℚ Z2).carrier)
    isRightExactLinear_id (𝟭 (gradedVect ℚ Z2).carrier) isRightExactLinear_id
    (FinBimodCat.regular (gradedVect ℚ Z2)) (FinBimodCat.regular (gradedVect ℚ Z2))).Faithful :=
  faithful _ _ _ _ _ _

end Graded

end Published3.RestrictBimoduleSanity
