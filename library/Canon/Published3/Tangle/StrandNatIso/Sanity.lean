import Canon.Published3.Tangle.StrandNatIso
import Canon.Lemmas.Tangle.Ribbon.ClassInvariants

/-!
# Tests of the natural isomorphism determined by an isomorphism at a strand

* It is monoidal and has the given component at the strand (`isMonoidal`, `app_strand`), and it is
  the only one (`eq_strandNatIso`).
* It exists exactly for the isomorphisms that respect the twist (`exists_iff`).
* Identities and composites go to identities and composites (`strandNatIso_refl`,
  `strandNatIso_trans`).
* Between functors that preserve the twists, every isomorphism at the strand determines one
  (`bijective_app_strand`).
* On the category of framed tangles itself, the full turn of the strand determines an automorphism
  of the identity functor that is not the identity (`strandNatIso_twist_ne`).
-/

namespace Published3

namespace StrandNatIsoSanity

universe v u

open CategoryTheory MonoidalCategory TangleB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {s : Bool}
  {F G H : FT ⥤ C} [F.Braided] [G.Braided] [H.Braided]

/-- The natural isomorphism is monoidal. -/
theorem isMonoidal (u : F.obj (FT.of [s]) ≅ G.obj (FT.of [s]))
    (hu : F.map (FT.twist.hom.app (FT.of [s])) ≫ u.hom =
      u.hom ≫ G.map (FT.twist.hom.app (FT.of [s]))) :
    NatTrans.IsMonoidal (strandNatIso s F G u hu).hom :=
  (Classical.choose_spec (existsUnique_natIso s F G u hu).exists).1

/-- The component of the natural isomorphism at the strand is the given isomorphism. -/
theorem app_strand (u : F.obj (FT.of [s]) ≅ G.obj (FT.of [s]))
    (hu : F.map (FT.twist.hom.app (FT.of [s])) ≫ u.hom =
      u.hom ≫ G.map (FT.twist.hom.app (FT.of [s]))) :
    (strandNatIso s F G u hu).hom.app (FT.of [s]) = u.hom :=
  (Classical.choose_spec (existsUnique_natIso s F G u hu).exists).2

/-- A monoidal natural isomorphism is the one determined by its component at the strand. -/
theorem eq_strandNatIso (α : F ≅ G) [hα : NatTrans.IsMonoidal α.hom] :
    α = strandNatIso s F G (α.app (FT.of [s]))
      (α.hom.naturality (FT.twist.hom.app (FT.of [s]))) :=
  (existsUnique_natIso s F G (α.app (FT.of [s]))
    (α.hom.naturality (FT.twist.hom.app (FT.of [s])))).unique ⟨hα, rfl⟩
      ⟨isMonoidal _ _, app_strand _ _⟩

/-- An isomorphism at the strand is the component of a monoidal natural isomorphism exactly when it
respects the twist. -/
theorem exists_iff (u : F.obj (FT.of [s]) ≅ G.obj (FT.of [s])) :
    (∃ α : F ≅ G, NatTrans.IsMonoidal α.hom ∧ α.hom.app (FT.of [s]) = u.hom) ↔
      F.map (FT.twist.hom.app (FT.of [s])) ≫ u.hom =
        u.hom ≫ G.map (FT.twist.hom.app (FT.of [s])) := by
  refine ⟨?_, fun hu => ⟨_, isMonoidal u hu, app_strand u hu⟩⟩
  rintro ⟨α, -, h⟩
  rw [← h]
  exact α.hom.naturality (FT.twist.hom.app (FT.of [s]))

/-- The identity of the value at the strand determines the identity of the functor. -/
theorem strandNatIso_refl (hu : F.map (FT.twist.hom.app (FT.of [s])) ≫ (Iso.refl _).hom =
      (Iso.refl _).hom ≫ F.map (FT.twist.hom.app (FT.of [s]))) :
    strandNatIso s F F (Iso.refl _) hu = Iso.refl F :=
  (eq_strandNatIso (s := s) (Iso.refl F) (hα := inferInstanceAs (NatTrans.IsMonoidal (𝟙 F)))).symm

/-- A composite of isomorphisms at the strand determines the composite of the natural
isomorphisms. -/
theorem strandNatIso_trans (u : F.obj (FT.of [s]) ≅ G.obj (FT.of [s]))
    (v : G.obj (FT.of [s]) ≅ H.obj (FT.of [s]))
    (hu : F.map (FT.twist.hom.app (FT.of [s])) ≫ u.hom =
      u.hom ≫ G.map (FT.twist.hom.app (FT.of [s])))
    (hv : G.map (FT.twist.hom.app (FT.of [s])) ≫ v.hom =
      v.hom ≫ H.map (FT.twist.hom.app (FT.of [s])))
    (huv : F.map (FT.twist.hom.app (FT.of [s])) ≫ (u ≪≫ v).hom =
      (u ≪≫ v).hom ≫ H.map (FT.twist.hom.app (FT.of [s]))) :
    strandNatIso s F G u hu ≪≫ strandNatIso s G H v hv = strandNatIso s F H (u ≪≫ v) huv := by
  have := isMonoidal u hu
  have := isMonoidal v hv
  refine (existsUnique_natIso s F H (u ≪≫ v) huv).unique
    ⟨inferInstanceAs (NatTrans.IsMonoidal ((strandNatIso s F G u hu).hom ≫
      (strandNatIso s G H v hv).hom)), ?_⟩ ⟨isMonoidal _ _, app_strand _ _⟩
  exact congrArg₂ (· ≫ ·) (app_strand u hu) (app_strand v hv)

/-- Between functors that preserve the twists, the monoidal natural isomorphisms correspond to the
isomorphisms between the values at the strand. -/
theorem bijective_app_strand (s : Bool) {θ : 𝟭 C ≅ 𝟭 C}
    (hF : TensorCat.PreservesTwist F FT.twist θ) (hG : TensorCat.PreservesTwist G FT.twist θ) :
    Function.Bijective fun α : {α : F ≅ G // NatTrans.IsMonoidal α.hom} =>
      α.1.app (FT.of [s]) := by
  refine ⟨fun α β h => ?_, fun u => ?_⟩
  · have := α.2
    have := β.2
    refine Subtype.ext ((eq_strandNatIso (s := s) α.1).trans
      (Eq.trans ?_ (eq_strandNatIso (s := s) β.1).symm))
    congr 1
  · have hu : F.map (FT.twist.hom.app (FT.of [s])) ≫ u.hom =
        u.hom ≫ G.map (FT.twist.hom.app (FT.of [s])) := by
      rw [hF, hG]
      exact (θ.hom.naturality u.hom).symm
    exact ⟨⟨_, isMonoidal u hu⟩, Iso.ext (app_strand u hu)⟩

/-- The full turn of the strand determines an automorphism of the identity functor on framed tangles
that is not the identity. -/
theorem strandNatIso_twist_ne :
    strandNatIso true (𝟭 FT) (𝟭 FT) (FT.twist.app (FT.of [true])) rfl ≠ Iso.refl (𝟭 FT) := by
  intro h
  have h' := app_strand (F := 𝟭 FT) (G := 𝟭 FT) (FT.twist.app (FT.of [true])) rfl
  rw [h] at h'
  exact FramedHom.twist_ne_strands ((FT.twistHom_singleton true).symm.trans h'.symm)

end StrandNatIsoSanity

end Published3
