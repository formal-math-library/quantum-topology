/-
Natural endofunctors of the loops at a central algebra that are equivalences at the regular loop.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.TwoCells.Points
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.TwoCells.DiagramBimod
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.TwoCells.ParallelFamilies

/-!
# Natural endofunctors of loops

Let `z` assign to each loop with enough compact projectives at a central algebra a centered
endofunctor, natural up to isomorphism, and let every object of a loop be a point. On diagrams
`z` is pointwise, so on the hom-sets of a loop it is the action of its value at the unit. If that
value is invertible, `z` consists of equivalences.

* `RigidField.functorIso`: the natural isomorphism under an isomorphism of centered functors.
* `RigidField.exists_pair_iso`: a natural family acts on each hom-set as its value at the unit.
* `RigidField.isEquivalence_of_natural`: the criterion.
-/

noncomputable section

universe u

namespace BraidedDualizability.RigidField

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

open WalkingParallelFamily WalkingParallelFamily.Hom

open scoped MonoidalLeftAction MonoidalRightAction

attribute [local instance] pointwiseLeft pointwiseRight pointwiseBimodule

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D : CentralAlg A B}

/-- The natural isomorphism under an isomorphism of centered bimodule functors. -/
def functorIso {M N : CenteredBimod C D} {F G : M ⟶ N} (i : F ≅ G) :
    F.toHom.toBimoduleFunctor.toFunctor ≅ G.toHom.toBimoduleFunctor.toFunctor where
  hom := i.hom.1
  inv := i.inv.1
  hom_inv_id := congrArg Subtype.val i.hom_inv_id
  inv_hom_id := congrArg Subtype.val i.inv_hom_id

variable (z : ∀ M : CenteredBimod C C, HasEnoughCompactProjectives k M.carrier → (M ⟶ M))
  (hz : ∀ (M N : CenteredBimod C C) (hM : HasEnoughCompactProjectives k M.carrier)
    (hN : HasEnoughCompactProjectives k N.carrier) (G : M ⟶ N),
    Nonempty (z M hM ≫ G ≅ G ≫ z N hN))
  (hpoint : ∀ (M : CenteredBimod C C) (m : M.carrier), ∃ t : CenteredBimod.regular C ⟶ M,
    t.toHom.toBimoduleFunctor.toFunctor = MonoidalRightAction.actionLeft C.carrier m)
  (hC : HasEnoughCompactProjectives k C.carrier)
  (M : CenteredBimod C C) (hM : HasEnoughCompactProjectives k M.carrier)

/-- The functor of a member of the family. -/
abbrev member : M.carrier ⥤ M.carrier :=
  (z M hM).toHom.toBimoduleFunctor.toFunctor

/-- The functor of the member at the regular loop. -/
abbrev regularMember : C.carrier ⥤ C.carrier :=
  member z (CenteredBimod.regular C) hC

/-- The value of the family at the unit of the regular loop. -/
abbrev unitValue : C.carrier :=
  (regularMember z hC).obj (𝟙_ C.carrier)

include hz hpoint in
/-- The family commutes with points. -/
theorem exists_point_iso (m : M.carrier) (c : C.carrier) :
    Nonempty ((member z M hM).obj (m ⊙ᵣ c) ≅
      m ⊙ᵣ (regularMember z hC).obj c) := by
  obtain ⟨t, ht⟩ := hpoint M m
  obtain ⟨i⟩ := hz _ _ hC hM t
  exact ⟨(member z M hM).mapIso (eqToIso (congrArg (fun F => F.obj c) ht).symm) ≪≫
    ((functorIso i).app c).symm ≪≫
    eqToIso (congrArg (fun F => F.obj ((regularMember z hC).obj c)) ht)⟩

include hz hpoint in
/-- The value at the unit is a tensor inverse of any preimage of the unit. -/
theorem exists_inverse_iso {y : C.carrier}
    (e : (regularMember z hC).obj y ≅ 𝟙_ C.carrier) :
    Nonempty (unitValue z hC ⊗ y ≅ 𝟙_ C.carrier) ∧
      Nonempty (y ⊗ unitValue z hC ≅ 𝟙_ C.carrier) := by
  obtain ⟨i⟩ := exists_point_iso z hz hpoint hC (CenteredBimod.regular C) hC y (𝟙_ C.carrier)
  exact ⟨⟨(@Functor.RightLinear.μᵣIso _ _ _ _ (regularMember z hC) _ _ _ _ _
        (z (CenteredBimod.regular C) hC).toHom.toBimoduleFunctor.rightLinear (𝟙_ C.carrier) y) ≪≫
      (regularMember z hC).mapIso (λ_ y) ≪≫ e⟩,
    ⟨i.symm ≪≫ (regularMember z hC).mapIso (ρ_ y) ≪≫ e⟩⟩

include hz hpoint hC in
/-- On each hom-set the family is the action of its value at the unit. -/
theorem exists_pair_iso (p q : M.carrier) :
    ∃ (a : (member z M hM).obj p ≅ p ⊙ᵣ unitValue z hC)
      (b : (member z M hM).obj q ≅ q ⊙ᵣ unitValue z hC),
      ∀ f : p ⟶ q, (member z M hM).map f ≫ b.hom = a.hom ≫ f ⊵ᵣ unitValue z hC := by
  let J := WalkingParallelFamily (p ⟶ q)
  let J₁ := WalkingParallelFamily PUnit.{u + 1}
  have hJ := hasEnoughCompactProjectives_functor (k := k) (J := J) hM
  have hJ₁ := hasEnoughCompactProjectives_functor (k := k) (J := J₁) hM
  let X : J ⥤ M.carrier := parallelFamily fun f : p ⟶ q => f
  obtain ⟨e⟩ := nonempty_iso_comp_of_natural (member z M hM)
    (member z (diagramBimod M hM J) hJ) (member z (diagramBimod M hM J₁) hJ₁)
    (fun j => functorIso (hz _ _ hJ hM (diagramEval M hM j)).some)
    (fun j => functorIso (hz _ _ hJ₁ hM (diagramEval M hM j)).some)
    (functorIso (hz _ _ hM hJ (diagramConst M hM J)).some)
    (fun f =>
      let φ : J₁ ⥤ J := parallelFamily fun _ : PUnit.{u + 1} => line f
      functorIso (hz _ _ hJ hJ₁ (diagramReindex M hM φ)).some) X
  obtain ⟨i⟩ := exists_point_iso z hz hpoint hC (diagramBimod M hM J) hJ X (𝟙_ C.carrier)
  let ε : X ⋙ member z M hM ≅ X ⊙ᵣ unitValue z hC :=
    e.symm ≪≫ (member z (diagramBimod M hM J) hJ).mapIso (ρᵣ X).symm ≪≫ i
  exact ⟨ε.app zero, ε.app one, fun f => ε.hom.naturality (line f)⟩

omit [Field k] in
/-- A functor that is, on each pair of objects, isomorphic to a fully faithful one is fully
faithful. -/
theorem faithful_and_full_of_pairs {L : Type*} [Category L] {F G : L ⥤ L} [G.Full] [G.Faithful]
    (h : ∀ p q, ∃ (a : F.obj p ≅ G.obj p) (b : F.obj q ≅ G.obj q),
      ∀ f : p ⟶ q, F.map f ≫ b.hom = a.hom ≫ G.map f) : F.Faithful ∧ F.Full := by
  refine ⟨⟨fun {p q} f g hfg => ?_⟩, ⟨fun {p q} g => ?_⟩⟩
  · obtain ⟨a, b, hab⟩ := h p q
    refine G.map_injective ((cancel_epi a.hom).1 ?_)
    rw [← hab, ← hab, hfg]
  · obtain ⟨a, b, hab⟩ := h p q
    refine ⟨G.preimage (a.inv ≫ g ≫ b.hom), (cancel_mono b.hom).1 ?_⟩
    rw [hab, G.map_preimage, a.hom_inv_id_assoc]

include hz hpoint in
/-- **A natural family of endofunctors of loops, an equivalence at the regular loop, consists of
equivalences.** -/
theorem isEquivalence_of_natural
    [(regularMember z hC).IsEquivalence] :
    (member z M hM).IsEquivalence := by
  let Z := member z (CenteredBimod.regular C) hC
  let e := (regularMember z hC).objObjPreimageIso (𝟙_ C.carrier)
  obtain ⟨⟨r⟩, ⟨l⟩⟩ := exists_inverse_iso z hz hpoint hC e
  let _ := endofunctorMonoidalCategory M.carrier
  let Φ := MonoidalRightAction.curriedAction C.carrier M.carrier
  let R := Φ.obj (unitValue z hC)
  let E : M.carrier ≌ M.carrier := CategoryTheory.Equivalence.mk R
    (Φ.obj ((regularMember z hC).objPreimage (𝟙_ C.carrier)))
    (Functor.Monoidal.εIso Φ ≪≫ Φ.mapIso r.symm ≪≫ (Functor.Monoidal.μIso Φ _ _).symm)
    (Functor.Monoidal.μIso Φ _ _ ≪≫ Φ.mapIso l ≪≫ (Functor.Monoidal.εIso Φ).symm)
  have : R.IsEquivalence := E.isEquivalence_functor
  have hh := faithful_and_full_of_pairs (G := R) (exists_pair_iso z hz hpoint hC M hM)
  exact
    { faithful := hh.1
      full := hh.2
      essSurj := ⟨fun m => ⟨m ⊙ᵣ (regularMember z hC).objPreimage (𝟙_ C.carrier),
        ⟨(exists_point_iso z hz hpoint hC M hM m _).some ≪≫
          (Φ.mapIso e).app m ≪≫ ρᵣ m⟩⟩⟩ }

end BraidedDualizability.RigidField
