import Canon.PrTensor.Presentation.Proofs.CompositionLaws.FunctorialFamily

/-!
# When labels match the composition of tensor categories

Let the tensor categories, bimodule categories, bimodule functors and bimodule transformations over
a field label cells of a complete 3-fold Segal space `W`, identities by identities.
`PrTensor.TensPresentation.MatchesComposition` asks for functorial families of composition
witnesses. This file shows that it holds exactly when composition in `W`, as a functor on homotopy
categories, is composition in the Morita 3-category `Tens` of Brochier, Jordan and Snyder: the
relative Deligne–Kelly tensor product of bimodule categories, with the functors and transformations
that it induces, and composition of functors and of transformations.

## Main definitions

* `PrTensor.compositionAlongObject`, `PrTensor.arrowCompositionAlongObject`,
  `PrTensor.compositionOfArrows`: composition in a complete Segal space, as functors.

## Main results

* `PrTensor.TensPresentation.matchesComposition_iff`: the criterion.
-/

noncomputable section

universe v u

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open TensorCat.TCPresentation (homSpaceArrow)
open BraidedDualizability BraidedDualizability.TensModel BraidedDualizability.Reading

namespace PrTensor

section Three

variable {W : NUpleSimplicialSpace.{v} 3} (hW : IsCompleteNFoldSegal W) (x y z : W.Obj)

include hW in
/-- The witnesses of composition over three objects of a complete 3-fold Segal space form a pair
span with their two short sides. -/
theorem isPairSpan_compSpace_three : IsPairSpan (W.compFirst x y z) (W.compSecond x y z) :=
  isPairSpan_comp hW x y z

/-- Composition along an object in a complete 3-fold Segal space: the functor of two variables that
composes 1-morphisms and the 2-morphisms between them. -/
def compositionAlongObject :
    hoCat (W.homSpace x y) × hoCat (W.homSpace y z) ⥤ hoCat (W.homSpace x z) :=
  (isPairSpan_compSpace_three hW x y z).thirdSide (W.compComposite x y z)

/-- Composition along an object in a complete 3-fold Segal space, one dimension up: the functor of
two variables that composes 2-morphisms and the 3-morphisms between them. -/
def arrowCompositionAlongObject :
    hoCat ((W.homSpace x y).curry.obj (op ⦋1⦌)) × hoCat ((W.homSpace y z).curry.obj (op ⦋1⦌)) ⥤
      hoCat ((W.homSpace x z).curry.obj (op ⦋1⦌)) :=
  (isPairSpan_compSpace_three hW x y z).arrowThirdSide (W.compComposite x y z)

end Three

section Two

variable {X : NUpleSimplicialSpace.{v} 2} (hX : IsCompleteNFoldSegal X) (x y z : X.Obj)

include hX in
/-- The witnesses of composition over three objects of a complete 2-fold Segal space form a pair
span with their two short sides. -/
theorem isPairSpan_compSpace_two : IsPairSpan (X.compFirst x y z) (X.compSecond x y z) :=
  isPairSpan_comp hX x y z

/-- Composition in a complete 2-fold Segal space: the functor of two variables that composes arrows
and the 2-morphisms between them. -/
def compositionOfArrows :
    hoCat (X.homSpace x y) × hoCat (X.homSpace y z) ⥤ hoCat (X.homSpace x z) :=
  (isPairSpan_compSpace_two hX x y z).thirdSide (X.compComposite x y z)

end Two

/-- A family of 2-morphisms between two witnesses of a span shows that the functor of two variables
on the spaces of all arrows carries the first two members of the family to the third. -/
theorem carriesArrowTriples_of_isSpanFamily {P A B C : NUpleSimplicialSpace.{v} 2} {α : P ⟶ A}
    {β : P ⟶ B} (h : IsPairSpan α β) {γ : P ⟶ C} {t t' : P.Obj} {x x' : A.Obj} {y y' : B.Obj}
    {z z' : C.Obj} {T : Type*} {S : T → T → Type*}
    {F : T → (A.homSpace x x').Obj × (B.homSpace y y').Obj × (C.homSpace z z').Obj}
    {Fm : ∀ {i j : T}, S i j → ((A.homSpace x x').homSpace (F i).1 (F j).1).Obj ×
      ((B.homSpace y y').homSpace (F i).2.1 (F j).2.1).Obj ×
        ((C.homSpace z z').homSpace (F i).2.2 (F j).2.2).Obj}
    {v : T → (P.homSpace t t').Obj}
    {w : ∀ {i j : T}, S i j → ((P.homSpace t t').homSpace (v i) (v j)).Obj}
    (hF : TensPresentation.IsSpanFamily (homSpaceArrow P t t' ≫ (curryMap α).app (op ⦋1⦌))
      (homSpaceArrow P t t' ≫ (curryMap β).app (op ⦋1⦌))
      (homSpaceArrow P t t' ≫ (curryMap γ).app (op ⦋1⦌)) (S := S)
      (fun i => (objMap (homSpaceArrow A x x') (F i).1, objMap (homSpaceArrow B y y') (F i).2.1,
        objMap (homSpaceArrow C z z') (F i).2.2))
      (fun s => (objMap (homSpaceMap (homSpaceArrow A x x') _ _) (Fm s).1,
        objMap (homSpaceMap (homSpaceArrow B y y') _ _) (Fm s).2.1,
        objMap (homSpaceMap (homSpaceArrow C z z') _ _) (Fm s).2.2)) v w) :
    CarriesArrowTriples (h.arrowThirdSide γ) F Fm :=
  (isPairSpan_curryMap_app h ⦋1⦌).carriesTriples_of_isNaturalSpan
    (hF.isNaturalSpan_comp id fun s => s)

variable {k : Type u} [Field k] {W : NUpleSimplicialSpace.{v} 3} (hW : IsCompleteNFoldSegal W)
  (obj : TensCat k → W.Obj)
  (one : ∀ {C D : TensCat k}, BimodCatB C D → (W.homSpace (obj C) (obj D)).Obj)
  (two : ∀ {C D : TensCat k} {M N : BimodCatB C D},
    (M ⟶ N) → ((W.homSpace (obj C) (obj D)).homSpace (one M) (one N)).Obj)
  (three : ∀ {C D : TensCat k} {M N : BimodCatB C D} {f g : M ⟶ N},
    (f ⟶ g) → (((W.homSpace (obj C) (obj D)).homSpace (one M) (one N)).homSpace
      (two f) (two g)).Obj)

set_option maxHeartbeats 400000 in
/-- **Composition in `Tens`.** Labels in a complete 3-fold Segal space `W` that carry identities to
identities satisfy `PrTensor.TensPresentation.MatchesComposition` exactly when composition in `W` is
composition in the Morita 3-category of tensor categories:
1. composition along an object carries `one M` and `one N` to `one Q` for every presentation of `Q`
   as the relative Deligne–Kelly tensor product of `M` and `N`, naturally in pairs of bimodule
   functors `F` and `G` with the functor `H` that they induce on the products: `two F` and `two G`
   go to `two H`;
2. composition along an object carries `two F` and `two G` to `two H` for functors `F` and `G` that
   induce `H` on relative products, naturally in pairs of transformations with the one that they
   induce, for every diagram of functors and transformations;
3. composition along a 1-morphism carries `two f` and `two g` to `two (f ≫ g)`, naturally in
   transformations `η` and `θ` with their horizontal composite;
4. composition of 3-morphisms carries `three η` and `three θ` to `three (η ≫ θ)`. -/
theorem TensPresentation.matchesComposition_iff
    (hid : TensPresentation.LabelsIdentities obj one two three) :
    TensPresentation.MatchesComposition obj one two three ↔
      (∀ C D E : TensCat k,
        CarriesTriples (compositionAlongObject hW (obj C) (obj D) (obj E))
          (fun τ : TensPresentation.PresentedComposite C D E =>
            (one τ.1.1, one τ.1.2.1, one τ.1.2.2))
          (fun {τ τ'} (s : TensPresentation.InducedTriple τ τ') =>
            (two s.1.1, two s.1.2.1, two s.1.2.2))) ∧
      (∀ {C D E : TensCat k} (τ τ' : TensPresentation.PresentedComposite C D E) {J : Type (u + 1)}
        [Category.{u + 1} J] {Φ₁ : J ⥤ (τ.1.1 ⟶ τ'.1.1)} {Φ₂ : J ⥤ (τ.1.2.1 ⟶ τ'.1.2.1)}
        {Φ₃ : J ⥤ (τ.1.2.2 ⟶ τ'.1.2.2)}, BimodCatB.IsInducedDiagram τ.2 τ'.2 Φ₁ Φ₂ Φ₃ →
        CarriesArrowTriples (arrowCompositionAlongObject hW (obj C) (obj D) (obj E))
          (fun i : J => (two (Φ₁.obj i), two (Φ₂.obj i), two (Φ₃.obj i)))
          (fun {i j} (s : i ⟶ j) => (three (Φ₁.map s), three (Φ₂.map s), three (Φ₃.map s)))) ∧
      (∀ {C D : TensCat k} (M N Q : BimodCatB C D),
        CarriesTriples (compositionOfArrows (isCompleteNFoldSegal_homSpace hW (obj C) (obj D))
            (one M) (one N) (one Q))
          (fun p : (M ⟶ N) × (N ⟶ Q) => (two p.1, two p.2, two (p.1 ≫ p.2)))
          (fun {p q} (s : p ⟶ q) =>
            (three s.1, three s.2, three ((s.1 ▷ p.2) ≫ (q.1 ◁ s.2))))) ∧
      ∀ {C D : TensCat k} {M N : BimodCatB C D} {f g h : M ⟶ N} (η : f ⟶ g) (θ : g ⟶ h),
        hoCat.homMk (three η) ≫ hoCat.homMk (three θ) = hoCat.homMk (three (η ≫ θ)) := by
  have hX := fun C D => isCompleteNFoldSegal_homSpace hW (obj C) (obj D)
  have hY := fun {C D} (M N : BimodCatB C D) =>
    isCompleteNFoldSegal_homSpace (hX C D) (one M) (one N)
  constructor
  · rintro ⟨-, h₁, h₂, h₃⟩
    refine ⟨fun C D E => ?_, fun {C D E} τ τ' J _ Φ₁ Φ₂ Φ₃ h => ?_, fun {C D} M N Q => ?_,
      fun η θ => hoCat_homMk_comp_of_isCompositeArrow (h₃ η θ)⟩
    · obtain ⟨t, u, hspan, -⟩ := h₁ C D E
      exact (isPairSpan_compSpace_three hW _ _ _).carriesTriples_of_isNaturalSpan
        hspan.isNaturalSpan
    · obtain ⟨t, u, -, -, -, hw⟩ := h₁ C D E
      obtain ⟨w, hspan, -⟩ := hw τ τ' h
      exact carriesArrowTriples_of_isSpanFamily (isPairSpan_compSpace_three hW _ _ _) hspan
    · obtain ⟨t, u, hspan, -⟩ := h₂ M N Q
      exact (isPairSpan_compSpace_two (hX C D) _ _ _).carriesTriples_of_isNaturalSpan
        hspan.isNaturalSpan
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    have htwo : ∀ {C D : TensCat k} {M N Q : BimodCatB C D} (f : M ⟶ N) (g : N ⟶ Q),
        hoCat.homMk (two f) ≫ hoCat.homMk (two g) = hoCat.homMk (two (f ≫ g)) := by
      intro C D M N Q f g
      exact hoCat_homMk_comp_of_isCompositeArrow ((isPairSpan_compSpace_two (hX C D) _ _
        _).exists_isEquivalentObj_triple (hY M Q) (h₃ M N Q) (f, g))
    have htwo' : ∀ {C D : TensCat k} (M : BimodCatB C D), hoCat.homMk (two (𝟙 M)) = 𝟙 _ := by
      intro C D M
      exact (hoCat.homMk_eq_of_isEquivalentObj (hid.2.1 M)).trans (hoCat.homMk_idHom _)
    have hthree' : ∀ {C D : TensCat k} {M N : BimodCatB C D} (f : M ⟶ N),
        hoCat.homMk (three (𝟙 f)) = 𝟙 _ := by
      intro C D M N f
      exact (hoCat.homMk_eq_of_isEquivalentObj (hid.2.2 f)).trans (hoCat.homMk_idHom _)
    have hmap : ∀ {C D : TensCat k} {M N : BimodCatB C D} {J : Type (u + 1)} [Category.{u + 1} J]
        (Φ : J ⥤ (M ⟶ N)) {i j l : J} (s : i ⟶ j) (s' : j ⟶ l),
        hoCat.homMk (three (Φ.map s)) ≫ hoCat.homMk (three (Φ.map s')) =
          hoCat.homMk (three (Φ.map (s ≫ s'))) := by
      intro C D M N J _ Φ i j l s s'
      exact (h₄ _ _).trans (congrArg (fun η => hoCat.homMk (three η)) (Φ.map_comp s s').symm)
    have hmap' : ∀ {C D : TensCat k} {M N : BimodCatB C D} {J : Type (u + 1)} [Category.{u + 1} J]
        (Φ : J ⥤ (M ⟶ N)) (i : J), hoCat.homMk (three (Φ.map (𝟙 i))) = 𝟙 _ := by
      intro C D M N J _ Φ i
      exact (congrArg (fun η => hoCat.homMk (three η)) (Φ.map_id i)).trans (hthree' _)
    refine ⟨hW, fun C D E => ?_, fun {C D} M N Q => ?_, fun {C D M N f g h} η θ => ?_⟩
    · obtain ⟨R⟩ := IsPairSpan.nonempty_functorialFamily.{v, u + 1, u + 1}
        (isPairSpan_compSpace_three hW _ _ _) (hX C E) (h₁ C D E)
      refine ⟨R.obj, R.map, R.isSpanFamily, fun s s' s'' e => R.isCompositeArrow s s' s'' ?_ ?_,
        fun s e => R.isEquivalentObj_idHom s ?_ ?_, fun τ τ' J _ Φ₁ Φ₂ Φ₃ h => ?_⟩
      · exact (htwo _ _).trans (congrArg (fun p => hoCat.homMk (two p.1)) e.symm)
      · exact (htwo _ _).trans (congrArg (fun p => hoCat.homMk (two p.2.1)) e.symm)
      · exact (congrArg (fun p => hoCat.homMk (two p.1)) e).trans (htwo' _)
      · exact (congrArg (fun p => hoCat.homMk (two p.2.1)) e).trans (htwo' _)
      · exact R.exists_arrows τ τ'
          (fun i => ⟨(Φ₁.obj i, Φ₂.obj i, Φ₃.obj i), h.elim fun e he => ⟨e i, he.1 i⟩⟩)
          (fun s => (three (Φ₁.map s), three (Φ₂.map s), three (Φ₃.map s))) (h₂ τ τ' h)
          (fun s s' => ⟨hmap Φ₁ s s', hmap Φ₂ s s'⟩) fun i => ⟨hmap' Φ₁ i, hmap' Φ₂ i⟩
    · obtain ⟨t, u, hspan, hcomp, hu⟩ := (isPairSpan_compSpace_two (hX C D) _ _
        _).exists_functorialFamily (hY M Q) (h₃ M N Q)
      exact ⟨t, u, hspan, fun s s' => hcomp s s' (s ≫ s') (h₄ s.1 s'.1) (h₄ s.2 s'.2),
        fun p => hu (𝟙 p) (hthree' p.1) (hthree' p.2)⟩
    · exact isCompositeArrow_of_homMk_comp_eq (hY M N).1 (isEquivalentObj_of_homMk_eq (hY M N))
        (h₄ η θ)

end PrTensor

end
