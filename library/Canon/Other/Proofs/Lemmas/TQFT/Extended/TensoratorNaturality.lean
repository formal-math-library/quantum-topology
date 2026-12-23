import Canon.Other.Proofs.TQFT.Extended.TensorFunctor

/-!
# Iterated comparisons of composition with disjoint union

The comparison of composition with disjoint union is natural for horizontal composites of
2-morphisms. So the comparisons for three summands are computed from those for lengthened
bordisms, where they are identifications.
-/

open CategoryTheory Bicategory

noncomputable section

namespace Canon.BordismPoints

universe u

variable {ε : Type u} [InvolutiveNeg ε] {X Y Z X' Y' Z' X'' Y'' Z'' : BordismPoints ε}
  {f f₁ : X ⟶ Y} {g g₁ : Y ⟶ Z} {f' f₁' : X' ⟶ Y'} {g' g₁' : Y' ⟶ Z'} {f'' f₁'' : X'' ⟶ Y''}
  {g'' g₁'' : Y'' ⟶ Z''}

/-- A horizontal composite is one whiskering followed by the other. -/
theorem hcomp_eq_whisker {A B C : BordismPoints ε} {x x₁ : A ⟶ B} {y y₁ : B ⟶ C} (a : x ⟶ x₁)
    (b : y ⟶ y₁) : TwoCell.hcomp a b = a ▷ y ≫ x₁ ◁ b := by
  show _ = (TwoCell.hcomp a (𝟙 y)).vcomp (TwoCell.hcomp (𝟙 x₁) b)
  rw [← TwoCell.hcomp_comp, Category.comp_id, Category.id_comp]

/-- The inverse comparison is natural for horizontal composites. -/
theorem compDisjUnionIso_inv_naturality (a : f ⟶ f₁) (a' : f' ⟶ f₁') (b : g ⟶ g₁)
    (b' : g' ⟶ g₁') :
    (TwoCell.hcomp (sumHom₂ a a') (sumHom₂ b b') :
          (sumHom f f') ≫ (sumHom g g') ⟶ (sumHom f₁ f₁') ≫ (sumHom g₁ g₁')) ≫
        (compDisjUnionIso f₁ f₁' g₁ g₁').inv =
      (compDisjUnionIso f f' g g').inv ≫
        sumHom₂ (TwoCell.hcomp a b : f ≫ g ⟶ f₁ ≫ g₁)
          (TwoCell.hcomp a' b' : f' ≫ g' ⟶ f₁' ≫ g₁') := by
  rw [Iso.comp_inv_eq, Category.assoc, hcomp_eq_whisker, hcomp_eq_whisker, hcomp_eq_whisker,
    sumHom₂_comp, Category.assoc,
    compDisjUnionIso_naturality_right,
    reassoc_of% (compDisjUnionIso_naturality_left a a' g g'),
    Iso.inv_hom_id_assoc]

/-- The comparison for three summands bracketed to the left. -/
abbrev sumComp₃Left (f : X ⟶ Y) (f' : X' ⟶ Y') (f'' : X'' ⟶ Y'') (g : Y ⟶ Z) (g' : Y' ⟶ Z')
    (g'' : Y'' ⟶ Z'') :
    (sumHom (sumHom f f') f'') ≫ (sumHom (sumHom g g') g'') ⟶
      (sumHom (sumHom (f ≫ g) (f' ≫ g')) (f'' ≫ g'')) :=
  (compDisjUnionIso (sumHom f f') f'' (sumHom g g') g'').inv ≫
    sumHom₂ (compDisjUnionIso f f' g g').inv (𝟙 (f'' ≫ g''))

/-- The comparison for three summands bracketed to the right. -/
abbrev sumComp₃Right (f : X ⟶ Y) (f' : X' ⟶ Y') (f'' : X'' ⟶ Y'') (g : Y ⟶ Z) (g' : Y' ⟶ Z')
    (g'' : Y'' ⟶ Z'') :
    (sumHom f (sumHom f' f'')) ≫ (sumHom g (sumHom g' g'')) ⟶
      (sumHom (f ≫ g) (sumHom (f' ≫ g') (f'' ≫ g''))) :=
  (compDisjUnionIso f (sumHom f' f'') g (sumHom g' g'')).inv ≫
    sumHom₂ (𝟙 (f ≫ g)) (compDisjUnionIso f' f'' g' g'').inv

/-- The left comparison is natural. -/
theorem sumComp₃Left_naturality (a : f ⟶ f₁) (a' : f' ⟶ f₁') (a'' : f'' ⟶ f₁'') (b : g ⟶ g₁)
    (b' : g' ⟶ g₁') (b'' : g'' ⟶ g₁'') :
    (TwoCell.hcomp (sumHom₂ (sumHom₂ a a') a'') (sumHom₂ (sumHom₂ b b') b'') :
          (sumHom (sumHom f f') f'') ≫ (sumHom (sumHom g g') g'') ⟶
            (sumHom (sumHom f₁ f₁') f₁'') ≫ (sumHom (sumHom g₁ g₁') g₁'')) ≫
        sumComp₃Left f₁ f₁' f₁'' g₁ g₁' g₁'' =
      sumComp₃Left f f' f'' g g' g'' ≫
        sumHom₂ (sumHom₂ (TwoCell.hcomp a b : f ≫ g ⟶ f₁ ≫ g₁)
          (TwoCell.hcomp a' b' : f' ≫ g' ⟶ f₁' ≫ g₁'))
          (TwoCell.hcomp a'' b'' : f'' ≫ g'' ⟶ f₁'' ≫ g₁'') := by
  dsimp only [sumComp₃Left, sumComp₃Right]
  rw [reassoc_of% (compDisjUnionIso_inv_naturality (sumHom₂ a a') a'' (sumHom₂ b b') b''), ←
      sumHom₂_comp, Category.assoc, ← sumHom₂_comp,
    compDisjUnionIso_inv_naturality]
  erw [Category.comp_id, Category.id_comp]

/-- The right comparison is natural. -/
theorem sumComp₃Right_naturality (a : f ⟶ f₁) (a' : f' ⟶ f₁') (a'' : f'' ⟶ f₁'') (b : g ⟶ g₁)
    (b' : g' ⟶ g₁') (b'' : g'' ⟶ g₁'') :
    (TwoCell.hcomp (sumHom₂ a (sumHom₂ a' a'')) (sumHom₂ b (sumHom₂ b' b'')) :
          (sumHom f (sumHom f' f'')) ≫ (sumHom g (sumHom g' g'')) ⟶
            (sumHom f₁ (sumHom f₁' f₁'')) ≫ (sumHom g₁ (sumHom g₁' g₁''))) ≫
        sumComp₃Right f₁ f₁' f₁'' g₁ g₁' g₁'' =
      sumComp₃Right f f' f'' g g' g'' ≫
        sumHom₂ (TwoCell.hcomp a b : f ≫ g ⟶ f₁ ≫ g₁)
          (sumHom₂ (TwoCell.hcomp a' b' : f' ≫ g' ⟶ f₁' ≫ g₁')
            (TwoCell.hcomp a'' b'' : f'' ≫ g'' ⟶ f₁'' ≫ g₁'')) := by
  dsimp only [sumComp₃Left, sumComp₃Right]
  rw [reassoc_of% (compDisjUnionIso_inv_naturality a (sumHom₂ a' a'') b (sumHom₂ b' b'')), ←
      sumHom₂_comp, Category.assoc, ← sumHom₂_comp,
    compDisjUnionIso_inv_naturality]
  erw [Category.comp_id, Category.id_comp]

/-- Where the lengths in each column are equal the left comparison is an identification. -/
theorem sumComp₃Left_hom_of_length_eq
    (h : MooreBordism.length f = MooreBordism.length f')
    (h' : MooreBordism.length f' = MooreBordism.length f'')
    (k : MooreBordism.length g = MooreBordism.length g')
    (k' : MooreBordism.length g' = MooreBordism.length g'') :
    ∃ e, sumComp₃Left f f' f'' g g' g'' = eqToHom e := by
  have hl : MooreBordism.length (sumHom f f') = MooreBordism.length f'' :=
    (congrArg (max _) h.symm).trans ((max_self _).trans (h.trans h'))
  have kl : MooreBordism.length (sumHom g g') = MooreBordism.length g'' :=
    (congrArg (max _) k.symm).trans ((max_self _).trans (k.trans k'))
  have hi : ∀ {A B : BordismPoints ε} {x y : A ⟶ B} (i : x ≅ y) (q : x = y),
      i.hom = eqToHom q → i.inv = eqToHom q.symm := fun i q hq => by
    rw [← cancel_epi i.hom, Iso.hom_inv_id, hq, eqToHom_trans, eqToHom_refl]
  dsimp only [sumComp₃Left]
  rw [hi _ _ (compDisjUnionIso_hom_of_length_eq hl kl),
    hi _ _ (compDisjUnionIso_hom_of_length_eq h k), (eqToHom_refl (f'' ≫ g'') rfl).symm,
        sumHom₂_eqToHom, eqToHom_trans]
  exact ⟨_, rfl⟩

/-- Where the lengths in each column are equal the right comparison is an identification. -/
theorem sumComp₃Right_hom_of_length_eq
    (h : MooreBordism.length f = MooreBordism.length f')
    (h' : MooreBordism.length f' = MooreBordism.length f'')
    (k : MooreBordism.length g = MooreBordism.length g')
    (k' : MooreBordism.length g' = MooreBordism.length g'') :
    ∃ e, sumComp₃Right f f' f'' g g' g'' = eqToHom e := by
  have hl : MooreBordism.length f = MooreBordism.length (sumHom f' f'') :=
    h.trans ((max_self _).symm.trans (congrArg (max _) h'))
  have kl : MooreBordism.length g = MooreBordism.length (sumHom g' g'') :=
    k.trans ((max_self _).symm.trans (congrArg (max _) k'))
  have hi : ∀ {A B : BordismPoints ε} {x y : A ⟶ B} (i : x ≅ y) (q : x = y),
      i.hom = eqToHom q → i.inv = eqToHom q.symm := fun i q hq => by
    rw [← cancel_epi i.hom, Iso.hom_inv_id, hq, eqToHom_trans, eqToHom_refl]
  dsimp only [sumComp₃Right]
  rw [hi _ _ (compDisjUnionIso_hom_of_length_eq hl kl),
    hi _ _ (compDisjUnionIso_hom_of_length_eq h' k'), (eqToHom_refl (f ≫ g) rfl).symm,
        sumHom₂_eqToHom, eqToHom_trans]
  exact ⟨_, rfl⟩

end Canon.BordismPoints
