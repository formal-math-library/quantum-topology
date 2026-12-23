/-
Composition in two presentations of one Morita category.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.LabelsThree
import Canon.BraidedDualizability.RigidBrTens.Proofs.InducedTransformations

/-!
# Composition in two presentations

Two spaces may present the same cells with the same composites. Functors between the homotopy
categories of their spaces of arrows that carry each label to the same label carry composition to
composition.

## Main results

* `RefinedNotions.nonempty_comp_iso`: the lemma for functors of two variables.
* `RefinedNotions.nonempty_one_comp_iso`, `RefinedNotions.nonempty_two_comp_iso`,
  `RefinedNotions.nonempty_three_comp_iso`: composition along an object, a 1-morphism and a 2-morphism.
-/

universe v v' u

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open BraidedDualizability BraidedDualizability.Reading

namespace RefinedNotions

/-- Two functors are isomorphic if they are so on labelled objects, naturally in labelled arrows,
and the labels reach everything. -/
theorem nonempty_iso_of_labels {C D : Type*} [Category C] [Category D] {F G : C ⥤ D} {I : Type*}
    {R : I → I → Type*} (o : I → C) (a : ∀ {i j}, R i j → (o i ⟶ o j))
    (ho : ∀ x, ∃ i, Nonempty (o i ≅ x)) (ha : ∀ {i j} (f : o i ⟶ o j), ∃ r : R i j, a r = f)
    (θ : ∀ i, F.obj (o i) ≅ G.obj (o i))
    (hθ : ∀ {i j} (r : R i j), F.map (a r) ≫ (θ j).hom = (θ i).hom ≫ G.map (a r)) :
    Nonempty (F ≅ G) := by
  choose i e using ho
  let e' x := (e x).some
  refine ⟨NatIso.ofComponents (fun x => F.mapIso (e' x).symm ≪≫ θ (i x) ≪≫ G.mapIso (e' x))
    fun {x y} f => ?_⟩
  obtain ⟨r, hr⟩ := ha ((e' x).hom ≫ f ≫ (e' y).inv)
  have h := hθ r
  rw [hr] at h
  have h1 : F.map f ≫ F.map (e' y).inv =
      F.map (e' x).inv ≫ F.map ((e' x).hom ≫ f ≫ (e' y).inv) := by simp
  have h2 : G.map ((e' x).hom ≫ f ≫ (e' y).inv) ≫ G.map (e' y).hom =
      G.map (e' x).hom ≫ G.map f := by simp
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [← h2, reassoc_of% h1, reassoc_of% h]

/-- Functors that carry labels to labels carry one functor of two variables to another, if both are
given by the same operation on labels. -/
theorem nonempty_comp_iso {V₁ V₂ V₃ V₁' V₂' V₃' : Type*} [Category V₁] [Category V₂] [Category V₃]
    [Category V₁'] [Category V₂'] [Category V₃'] {G : V₁ × V₂ ⥤ V₃} {G' : V₁' × V₂' ⥤ V₃'}
    {T : Type*} {S : T → T → Type*} {p : T → V₁} {q : T → V₂} {r : T → V₃} {p' : T → V₁'}
    {q' : T → V₂'} {r' : T → V₃'} {f : ∀ {τ τ'}, S τ τ' → (p τ ⟶ p τ')}
    {g : ∀ {τ τ'}, S τ τ' → (q τ ⟶ q τ')} {h : ∀ {τ τ'}, S τ τ' → (r τ ⟶ r τ')}
    {f' : ∀ {τ τ'}, S τ τ' → (p' τ ⟶ p' τ')} {g' : ∀ {τ τ'}, S τ τ' → (q' τ ⟶ q' τ')}
    {h' : ∀ {τ τ'}, S τ τ' → (r' τ ⟶ r' τ')} (θ : ∀ τ, G.obj (p τ, q τ) ≅ r τ)
    (hθ : ∀ {τ τ'} (s : S τ τ'), G.map (Prod.mkHom (f s) (g s)) ≫ (θ τ').hom = (θ τ).hom ≫ h s)
    (θ' : ∀ τ, G'.obj (p' τ, q' τ) ≅ r' τ) (hθ' : ∀ {τ τ'} (s : S τ τ'),
      G'.map (Prod.mkHom (f' s) (g' s)) ≫ (θ' τ').hom = (θ' τ).hom ≫ h' s)
    {E₁ : V₁ ⥤ V₁'} {E₂ : V₂ ⥤ V₂'} {E₃ : V₃ ⥤ V₃'} (φ₁ : ∀ τ, E₁.obj (p τ) ≅ p' τ)
    (φ₂ : ∀ τ, E₂.obj (q τ) ≅ q' τ) (φ₃ : ∀ τ, E₃.obj (r τ) ≅ r' τ)
    (h₁ : ∀ {τ τ'} (s : S τ τ'), E₁.map (f s) ≫ (φ₁ τ').hom = (φ₁ τ).hom ≫ f' s)
    (h₂ : ∀ {τ τ'} (s : S τ τ'), E₂.map (g s) ≫ (φ₂ τ').hom = (φ₂ τ).hom ≫ g' s)
    (h₃ : ∀ {τ τ'} (s : S τ τ'), E₃.map (h s) ≫ (φ₃ τ').hom = (φ₃ τ).hom ≫ h' s)
    (hT : ∀ x : V₁ × V₂, ∃ τ, Nonempty ((p τ, q τ) ≅ x))
    (hS : ∀ {τ τ'} (u : (p τ, q τ) ⟶ (p τ', q τ')), ∃ s : S τ τ', Prod.mkHom (f s) (g s) = u) :
    Nonempty (G ⋙ E₃ ≅ E₁.prod E₂ ⋙ G') := by
  refine nonempty_iso_of_labels (R := S) _ (fun s => Prod.mkHom (f s) (g s)) hT hS
    (fun τ => E₃.mapIso (θ τ) ≪≫ φ₃ τ ≪≫ (θ' τ).symm ≪≫ G'.mapIso ((φ₁ τ).symm.prod (φ₂ τ).symm))
    fun {τ τ'} s => ?_
  have e₁ := congrArg E₃.map (hθ s)
  have e₂ : G'.map (Prod.mkHom (f' s) (g' s)) ≫ G'.map ((φ₁ τ').symm.prod (φ₂ τ').symm).hom =
      G'.map ((φ₁ τ).symm.prod (φ₂ τ).symm).hom ≫
        G'.map ((E₁.prod E₂).map (Prod.mkHom (f s) (g s))) := by
    rw [← G'.map_comp, ← G'.map_comp]
    refine congrArg G'.map (Prod.ext ?_ ?_)
    · show f' s ≫ (φ₁ τ').inv = (φ₁ τ).inv ≫ E₁.map (f s)
      rw [Iso.comp_inv_eq, Category.assoc, h₁, Iso.inv_hom_id_assoc]
    · show g' s ≫ (φ₂ τ').inv = (φ₂ τ).inv ≫ E₂.map (g s)
      rw [Iso.comp_inv_eq, Category.assoc, h₂, Iso.inv_hom_id_assoc]
  have e₃ : h' s ≫ (θ' τ').inv = (θ' τ).inv ≫ G'.map (Prod.mkHom (f' s) (g' s)) := by
    rw [Iso.comp_inv_eq, Category.assoc, hθ', Iso.inv_hom_id_assoc]
  rw [E₃.map_comp, E₃.map_comp] at e₁
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc, Functor.comp_map]
  rw [reassoc_of% e₁, reassoc_of% (h₃ s), reassoc_of% e₃, e₂]

variable {k : Type u} [Field k] {S : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {A' : SegalGamma ⥤ NUpleSimplicialSpace.{v'} 4} (P : BrTensPresentation S A)
  (P' : BrTensPresentation S A') {X Y Z : S.Obj}

/-- **Composition along an object in two presentations**: functors that carry the labels of the one
to those of the other carry composition to composition. -/
theorem nonempty_one_comp_iso
    {E₁ : hoCat ((A.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)) ⥤
      hoCat ((A'.obj (1 : ℕ)).homSpace (P'.obj X) (P'.obj Y))}
    {E₂ : hoCat ((A.obj (1 : ℕ)).homSpace (P.obj Y) (P.obj Z)) ⥤
      hoCat ((A'.obj (1 : ℕ)).homSpace (P'.obj Y) (P'.obj Z))}
    {E₃ : hoCat ((A.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Z)) ⥤
      hoCat ((A'.obj (1 : ℕ)).homSpace (P'.obj X) (P'.obj Z))}
    (φ₁ : ∀ C, E₁.obj (hoCat.mk (P.one C)) ≅ hoCat.mk (P'.one C))
    (φ₂ : ∀ C, E₂.obj (hoCat.mk (P.one C)) ≅ hoCat.mk (P'.one C))
    (φ₃ : ∀ C, E₃.obj (hoCat.mk (P.one C)) ≅ hoCat.mk (P'.one C))
    (h₁ : ∀ {C D} (M : S.Two C D), E₁.map (hoCat.homMk (P.two M)) ≫ (φ₁ D).hom =
      (φ₁ C).hom ≫ hoCat.homMk (P'.two M))
    (h₂ : ∀ {C D} (M : S.Two C D), E₂.map (hoCat.homMk (P.two M)) ≫ (φ₂ D).hom =
      (φ₂ C).hom ≫ hoCat.homMk (P'.two M))
    (h₃ : ∀ {C D} (M : S.Two C D), E₃.map (hoCat.homMk (P.two M)) ≫ (φ₃ D).hom =
      (φ₃ C).hom ≫ hoCat.homMk (P'.two M)) :
    Nonempty (compFunctor P.complete (P.obj X) (P.obj Y) (P.obj Z) ⋙ E₃ ≅
      E₁.prod E₂ ⋙ compFunctor P'.complete (P'.obj X) (P'.obj Y) (P'.obj Z)) := by
  refine nonempty_comp_iso (oneComposeIso P)
    ((oneReading P X Y Z).composeIso_natural (compFunctorIso P.complete _ _ _)) (oneComposeIso P')
    ((oneReading P' X Y Z).composeIso_natural (compFunctorIso P'.complete _ _ _))
    (fun τ => φ₁ τ.1.1) (fun τ => φ₂ τ.1.2.1) (fun τ => φ₃ τ.1.2.2) (fun s => h₁ s.1.1)
    (fun s => h₂ s.1.2.1) (fun s => h₃ s.1.2.2) ?_ ?_
  · rintro ⟨p, q⟩
    obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨C, hC⟩ := P.one_essSurj x
    obtain ⟨D, hD⟩ := P.one_essSurj y
    exact ⟨oneComposite S C D, ⟨(hoCat.nonempty_iso_of_isEquivalentObj hC).some.prod
      (hoCat.nonempty_iso_of_isEquivalentObj hD).some⟩⟩
  · rintro ⟨⟨C, D, E⟩, c⟩ ⟨⟨C', D', E'⟩, c'⟩ ⟨f, g⟩
    obtain ⟨M, rfl⟩ := exists_twoClass_eq P f
    obtain ⟨N, rfl⟩ := exists_twoClass_eq P g
    obtain ⟨Q, hQ, ⟨q⟩⟩ := Closure.exists_two_hcomposite S c c' M.1 N.1 M.2 N.2
    exact ⟨⟨(M, N, ⟨Q, hQ⟩), q⟩, rfl⟩

/-- **Composition along a 1-morphism in two presentations**: functors that carry the labels of the
one to those of the other carry composition to composition. -/
theorem nonempty_two_comp_iso (C D E : S.One X Y)
    {E₁ : hoCat (((A.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)).homSpace (P.one C) (P.one D)) ⥤
      hoCat (((A'.obj (1 : ℕ)).homSpace (P'.obj X) (P'.obj Y)).homSpace (P'.one C) (P'.one D))}
    {E₂ : hoCat (((A.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)).homSpace (P.one D) (P.one E)) ⥤
      hoCat (((A'.obj (1 : ℕ)).homSpace (P'.obj X) (P'.obj Y)).homSpace (P'.one D) (P'.one E))}
    {E₃ : hoCat (((A.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)).homSpace (P.one C) (P.one E)) ⥤
      hoCat (((A'.obj (1 : ℕ)).homSpace (P'.obj X) (P'.obj Y)).homSpace (P'.one C) (P'.one E))}
    (φ₁ : ∀ M, E₁.obj (hoCat.mk (P.two M)) ≅ hoCat.mk (P'.two M))
    (φ₂ : ∀ M, E₂.obj (hoCat.mk (P.two M)) ≅ hoCat.mk (P'.two M))
    (φ₃ : ∀ M, E₃.obj (hoCat.mk (P.two M)) ≅ hoCat.mk (P'.two M))
    (h₁ : ∀ {M N} (f : S.Three M N), E₁.map (hoCat.homMk (P.three f)) ≫ (φ₁ N).hom =
      (φ₁ M).hom ≫ hoCat.homMk (P'.three f))
    (h₂ : ∀ {M N} (f : S.Three M N), E₂.map (hoCat.homMk (P.three f)) ≫ (φ₂ N).hom =
      (φ₂ M).hom ≫ hoCat.homMk (P'.three f))
    (h₃ : ∀ {M N} (f : S.Three M N), E₃.map (hoCat.homMk (P.three f)) ≫ (φ₃ N).hom =
      (φ₃ M).hom ≫ hoCat.homMk (P'.three f)) :
    Nonempty (compFunctor (isComplete_oneHom P X Y) (P.one C) (P.one D) (P.one E) ⋙ E₃ ≅
      E₁.prod E₂ ⋙ compFunctor (isComplete_oneHom P' X Y) (P'.one C) (P'.one D) (P'.one E)) := by
  refine nonempty_comp_iso (twoComposeIso P)
    ((twoReading P C D E).composeIso_natural (compFunctorIso (isComplete_oneHom P X Y) _ _ _))
    (twoComposeIso P')
    ((twoReading P' C D E).composeIso_natural (compFunctorIso (isComplete_oneHom P' X Y) _ _ _))
    (fun τ => φ₁ τ.1.1) (fun τ => φ₂ τ.1.2.1) (fun τ => φ₃ τ.1.2.2) (fun s => h₁ s.1.1)
    (fun s => h₂ s.1.2.1) (fun s => h₃ s.1.2.2) ?_ ?_
  · rintro ⟨p, q⟩
    obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨M, hM⟩ := P.two_essSurj x
    obtain ⟨N, hN⟩ := P.two_essSurj y
    exact ⟨twoComposite M N, ⟨(hoCat.nonempty_iso_of_isEquivalentObj hM).some.prod
      (hoCat.nonempty_iso_of_isEquivalentObj hN).some⟩⟩
  · rintro ⟨⟨M, N, Q⟩, c⟩ ⟨⟨M', N', Q'⟩, c'⟩ ⟨f, g⟩
    obtain ⟨F, rfl⟩ := exists_threeClass_eq P f
    obtain ⟨G, rfl⟩ := exists_threeClass_eq P g
    obtain ⟨H, hH⟩ := exists_isInducedFunctor_bimodCatB c c' F.1 G.1
    exact ⟨⟨(F, G, ⟨H, S.three_induced c c' hH F.2 G.2⟩), hH⟩, rfl⟩

/-- **Composition along a 2-morphism in two presentations**: functors that carry the labels of the
one to those of the other carry composition to composition. -/
theorem nonempty_three_comp_iso {C D : S.One X Y} (M N Q : S.Two C D)
    {E₁ : hoCat ((threeSpace P C D).homSpace (P.two M) (P.two N)) ⥤
      hoCat ((threeSpace P' C D).homSpace (P'.two M) (P'.two N))}
    {E₂ : hoCat ((threeSpace P C D).homSpace (P.two N) (P.two Q)) ⥤
      hoCat ((threeSpace P' C D).homSpace (P'.two N) (P'.two Q))}
    {E₃ : hoCat ((threeSpace P C D).homSpace (P.two M) (P.two Q)) ⥤
      hoCat ((threeSpace P' C D).homSpace (P'.two M) (P'.two Q))}
    (φ₁ : ∀ f, E₁.obj (hoCat.mk (P.three f)) ≅ hoCat.mk (P'.three f))
    (φ₂ : ∀ f, E₂.obj (hoCat.mk (P.three f)) ≅ hoCat.mk (P'.three f))
    (φ₃ : ∀ f, E₃.obj (hoCat.mk (P.three f)) ≅ hoCat.mk (P'.three f))
    (h₁ : ∀ {f g : S.Three M N} (η : f.1 ⟶ g.1), E₁.map (hoCat.homMk (P.four η)) ≫ (φ₁ g).hom =
      (φ₁ f).hom ≫ hoCat.homMk (P'.four η))
    (h₂ : ∀ {f g : S.Three N Q} (η : f.1 ⟶ g.1), E₂.map (hoCat.homMk (P.four η)) ≫ (φ₂ g).hom =
      (φ₂ f).hom ≫ hoCat.homMk (P'.four η))
    (h₃ : ∀ {f g : S.Three M Q} (η : f.1 ⟶ g.1), E₃.map (hoCat.homMk (P.four η)) ≫ (φ₃ g).hom =
      (φ₃ f).hom ≫ hoCat.homMk (P'.four η)) :
    Nonempty (compFunctor (isComplete_twoHom P C D) (P.two M) (P.two N) (P.two Q) ⋙ E₃ ≅
      E₁.prod E₂ ⋙ compFunctor (isComplete_twoHom P' C D) (P'.two M) (P'.two N) (P'.two Q)) := by
  refine nonempty_comp_iso
    ((threeReading P C D M N Q).composeIso (compFunctorIso (isComplete_twoHom P C D) _ _ _))
    ((threeReading P C D M N Q).composeIso_natural
      (compFunctorIso (isComplete_twoHom P C D) _ _ _))
    ((threeReading P' C D M N Q).composeIso (compFunctorIso (isComplete_twoHom P' C D) _ _ _))
    ((threeReading P' C D M N Q).composeIso_natural
      (compFunctorIso (isComplete_twoHom P' C D) _ _ _))
    (fun τ => φ₁ τ.1) (fun τ => φ₂ τ.2) (fun τ => φ₃ ⟨τ.1.1 ≫ τ.2.1, S.three_comp τ.1.2 τ.2.2⟩)
    (fun s => h₁ s.1) (fun s => h₂ s.2)
    (fun {τ τ'} s => h₃ (f := ⟨τ.1.1 ≫ τ.2.1, S.three_comp τ.1.2 τ.2.2⟩)
      (g := ⟨τ'.1.1 ≫ τ'.2.1, S.three_comp τ'.1.2 τ'.2.2⟩) ((s.1 ▷ τ.2.1) ≫ (τ'.1.1 ◁ s.2)))
    ?_ ?_
  · rintro ⟨p, q⟩
    obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨f, hf⟩ := P.three_essSurj x
    obtain ⟨g, hg⟩ := P.three_essSurj y
    exact ⟨(f, g), ⟨(hoCat.nonempty_iso_of_isEquivalentObj hf).some.prod
      (hoCat.nonempty_iso_of_isEquivalentObj hg).some⟩⟩
  · rintro ⟨f, g⟩ ⟨f', g'⟩ ⟨η, θ⟩
    obtain ⟨η, rfl⟩ := (bijective_fourClass P f f').2 η
    obtain ⟨θ, rfl⟩ := (bijective_fourClass P g g').2 θ
    exact ⟨(η, θ), rfl⟩

end RefinedNotions
