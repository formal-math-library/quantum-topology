import Canon.Lemmas.PrTensor.BrTensLabels
import Canon.PrTensor.Presentation.Proofs.Model4.Small.Descend.CellEquivalence
import Canon.PrTensor.Presentation.Proofs.Model4.Small.Descend.Product

/-!
# Labels of cells along families of maps that are equivalences of cells

A natural family of maps over `Γ`, possibly between two universes, that at one point is an
equivalence of cells carries labels by a sub-4-category of `BrTens` to labels of its target.

## Main definitions and results

* `BraidedDualizability.BrTensModel.Small.UTrans.Carries`
* `BraidedDualizability.BrTensModel.Small.UTrans.exists_carries`
-/

universe a b u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace PrTensor

namespace BraidedDualizability.BrTensModel.Small.UTrans

/-- An equivalence of cells is one on every space of arrows between given images. -/
theorem IsCellEquivalence.homSpace_of_eq {n : ℕ} {X : NUpleSimplicialSpace.{a} (n + 1)}
    {Y : NUpleSimplicialSpace.{b} (n + 1)} {T : UTrans X Y} (h : IsCellEquivalence T)
    {x y : X.Obj} {x₁ y₁ : Y.Obj} (hx : T.obj x = x₁) (hy : T.obj y = y₁) :
    IsCellEquivalence (T.homSpace hx hy) := by
  subst hx hy
  exact h.homSpace x y

variable {k : Type u} [Field k] {S : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{a} 4}
  {A₁ : SegalGamma ⥤ NUpleSimplicialSpace.{b} 4}


/-- The images of labels of cells under a natural family over `Γ` that is an equivalence of cells at
one point are labels of a symmetric monoidal complete target. -/
theorem isLabelling (U : ∀ m, UTrans (A.obj m) (A₁.obj m))
    (hU : ∀ {m m'} (φ : m ⟶ m'), (U m).Commutes (U m') (A.map φ) (A₁.map φ))
    (hA₁ : IsSymmetricMonoidalComplete A₁) (hT : IsCellEquivalence (U (1 : ℕ)))
    (P : BrTensLabels S A)
    {obj₁ : S.Obj → (A₁.obj (1 : ℕ)).Obj}
    {one₁ : ∀ {X Y : S.Obj}, S.One X Y → ((A₁.obj (1 : ℕ)).homSpace (obj₁ X) (obj₁ Y)).Obj}
    {two₁ : ∀ {X Y : S.Obj} {C D : S.One X Y}, S.Two C D →
      (((A₁.obj (1 : ℕ)).homSpace (obj₁ X) (obj₁ Y)).homSpace (one₁ C) (one₁ D)).Obj}
    {three₁ : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D}, S.Three M N →
      ((((A₁.obj (1 : ℕ)).homSpace (obj₁ X) (obj₁ Y)).homSpace (one₁ C) (one₁ D)).homSpace
        (two₁ M) (two₁ N)).Obj}
    {four₁ : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {f g : S.Three M N},
      (f.1 ⟶ g.1) → (((((A₁.obj (1 : ℕ)).homSpace (obj₁ X) (obj₁ Y)).homSpace (one₁ C)
        (one₁ D)).homSpace (two₁ M) (two₁ N)).homSpace (three₁ f) (three₁ g)).Obj}
    (hobj : ∀ X, (U (1 : ℕ)).obj (P.obj X) = obj₁ X)
    (hone : ∀ {X Y : S.Obj} (C : S.One X Y),
      ((U (1 : ℕ)).homSpace (hobj X) (hobj Y)).obj (P.one C) = one₁ C)
    (htwo : ∀ {X Y : S.Obj} {C D : S.One X Y} (M : S.Two C D),
      (((U (1 : ℕ)).homSpace (hobj X) (hobj Y)).homSpace (hone C) (hone D)).obj (P.two M) =
        two₁ M)
    (hthree : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} (f : S.Three M N),
      ((((U (1 : ℕ)).homSpace (hobj X) (hobj Y)).homSpace (hone C) (hone D)).homSpace (htwo M)
        (htwo N)).obj (P.three f) = three₁ f)
    (hfour : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {f g : S.Three M N}
      (η : f.1 ⟶ g.1),
      (((((U (1 : ℕ)).homSpace (hobj X) (hobj Y)).homSpace (hone C) (hone D)).homSpace (htwo M)
        (htwo N)).homSpace (hthree f) (hthree g)).obj (P.four η) = four₁ η) :
    BrTensPresentation.IsLabelling S A₁ obj₁ @one₁ @two₁ @three₁ @four₁ := by
  have c₀ := hA₁.2 (1 : ℕ)
  have e₁ := fun X Y : S.Obj => hT.homSpace_of_eq (hobj X) (hobj Y)
  have e₂ := fun {X Y : S.Obj} (C D : S.One X Y) => (e₁ X Y).homSpace_of_eq (hone C) (hone D)
  have e₃ := fun {X Y : S.Obj} {C D : S.One X Y} (M N : S.Two C D) =>
    (e₂ C D).homSpace_of_eq (htwo M) (htwo N)
  have e₄ := fun {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} (f g : S.Three M N) =>
    (e₃ M N).homSpace_of_eq (hthree f) (hthree g)
  have c₁ := fun X Y : S.Obj => isCompleteNFoldSegal_homSpace c₀ (obj₁ X) (obj₁ Y)
  have c₂ := fun {X Y : S.Obj} (C D : S.One X Y) =>
    isCompleteNFoldSegal_homSpace (c₁ X Y) (one₁ C) (one₁ D)
  have c₃ := fun {X Y : S.Obj} {C D : S.One X Y} (M N : S.Two C D) =>
    isCompleteNFoldSegal_homSpace (c₂ C D) (two₁ M) (two₁ N)
  have c₄ := fun {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} (f g : S.Three M N) =>
    isCompleteNFoldSegal_homSpace (c₃ M N) (three₁ f) (three₁ g)
  exact ⟨hA₁, ⟨exists_label _ c₀ hobj P.obj_essSurj hT.exists_obj,
      fun {X Y} => exists_label _ (c₁ X Y) hone P.one_essSurj (e₁ X Y).exists_obj,
      fun {X Y C D} => exists_label _ (c₂ C D) htwo P.two_essSurj (e₂ C D).exists_obj,
      fun {X Y C D M N} => exists_label _ (c₃ M N) hthree P.three_essSurj (e₃ M N).exists_obj,
      fun {X Y C D M N f g} =>
        exists_label _ (c₄ f g) hfour P.four_surjective (e₄ f g).exists_obj,
      fun {X Y C D M N f g} η θ h => P.four_injective η θ
        ((e₄ f g).isEquivalentObj_of_obj _ _ (by rw [hfour η, hfour θ]; exact h)),
      fun {X Y C D M N} f g => (e₄ f g).isHomotopyDiscrete (P.four_discrete f g)⟩,
    matchesComposition S (U (1 : ℕ)) hobj hone htwo hthree hfour P.matchesComposition,
    by rw [← hobj]; exact UTrans.isUnitObj U hU hA₁.1 P.obj_vect,
    matchesProduct S U hU hA₁.1 hobj hone htwo hthree hfour P.matchesProduct⟩

/-- A family of maps *carries* labels `P` for the cells of `A` to labels `Q` for the cells of `A₁`
if it sends every labelled cell to the one with the same label. -/
structure Carries (T : UTrans (A.obj (1 : ℕ)) (A₁.obj (1 : ℕ))) (P : BrTensLabels S A)
    (Q : BrTensLabels S A₁) : Prop where
  obj (X : S.Obj) : T.obj (P.obj X) = Q.obj X
  one {X Y : S.Obj} (C : S.One X Y) : (T.homSpace (obj X) (obj Y)).obj (P.one C) = Q.one C
  two {X Y : S.Obj} {C D : S.One X Y} (M : S.Two C D) :
    ((T.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).obj (P.two M) = Q.two M
  three {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} (f : S.Three M N) :
    (((T.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace (two M) (two N)).obj
      (P.three f) = Q.three f
  four {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {f g : S.Three M N} (η : f.1 ⟶ g.1) :
    ((((T.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace (two M)
      (two N)).homSpace (three f) (three g)).obj (P.four η) = Q.four η

/-- A natural family over `Γ` that is an equivalence of cells at one point carries labels of cells
to labels of a symmetric monoidal complete target. -/
theorem exists_carries (U : ∀ m, UTrans (A.obj m) (A₁.obj m))
    (hU : ∀ {m m'} (φ : m ⟶ m'), (U m).Commutes (U m') (A.map φ) (A₁.map φ))
    (hA₁ : IsSymmetricMonoidalComplete A₁) (hT : IsCellEquivalence (U (1 : ℕ)))
    (P : BrTensLabels S A) : ∃ Q : BrTensLabels S A₁, (U (1 : ℕ)).Carries P Q := by
  obtain ⟨obj₁, hobj⟩ : ∃ o : S.Obj → (A₁.obj (1 : ℕ)).Obj,
      ∀ X, (U (1 : ℕ)).obj (P.obj X) = o X := ⟨_, fun _ => rfl⟩
  obtain ⟨one₁, hone⟩ : ∃ o : ∀ {X Y : S.Obj}, S.One X Y →
      ((A₁.obj (1 : ℕ)).homSpace (obj₁ X) (obj₁ Y)).Obj, ∀ {X Y : S.Obj} (C : S.One X Y),
      ((U (1 : ℕ)).homSpace (hobj X) (hobj Y)).obj (P.one C) = o C :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨two₁, htwo⟩ : ∃ o : ∀ {X Y : S.Obj} {C D : S.One X Y}, S.Two C D →
      (((A₁.obj (1 : ℕ)).homSpace (obj₁ X) (obj₁ Y)).homSpace (one₁ C) (one₁ D)).Obj,
      ∀ {X Y : S.Obj} {C D : S.One X Y} (M : S.Two C D),
      (((U (1 : ℕ)).homSpace (hobj X) (hobj Y)).homSpace (hone C) (hone D)).obj (P.two M) =
        o M :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨three₁, hthree⟩ : ∃ o : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D},
      S.Three M N → ((((A₁.obj (1 : ℕ)).homSpace (obj₁ X) (obj₁ Y)).homSpace (one₁ C)
        (one₁ D)).homSpace (two₁ M) (two₁ N)).Obj,
      ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} (f : S.Three M N),
      ((((U (1 : ℕ)).homSpace (hobj X) (hobj Y)).homSpace (hone C) (hone D)).homSpace (htwo M)
        (htwo N)).obj (P.three f) = o f :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨four₁, hfour⟩ : ∃ o : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D}
      {f g : S.Three M N}, (f.1 ⟶ g.1) → (((((A₁.obj (1 : ℕ)).homSpace (obj₁ X)
        (obj₁ Y)).homSpace (one₁ C) (one₁ D)).homSpace (two₁ M)
        (two₁ N)).homSpace (three₁ f) (three₁ g)).Obj,
      ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {f g : S.Three M N} (η : f.1 ⟶ g.1),
      (((((U (1 : ℕ)).homSpace (hobj X) (hobj Y)).homSpace (hone C) (hone D)).homSpace (htwo M)
        (htwo N)).homSpace (hthree f) (hthree g)).obj (P.four η) = o η :=
    ⟨_, fun _ => rfl⟩
  exact ⟨(isLabelling U hU hA₁ hT P hobj hone htwo hthree hfour).labels,
    hobj, hone, htwo, hthree, hfour⟩

end BraidedDualizability.BrTensModel.Small.UTrans
