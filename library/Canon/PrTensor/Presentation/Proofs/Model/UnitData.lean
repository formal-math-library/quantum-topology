import Canon.PrTensor.Presentation.Proofs.Model.LevelOne

/-!
# Canonical unit data is stable under restriction

The level diagram on one point of a collage restricts to that of the restricted collage, and on
the empty colour to that of the trivial collage, in both cases strictly. The latter gives the
canonical diagram over no point.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace BraidedDualizability.TensModel

open Canon

universe u

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q]

/-- Products of collages with equal functors and comparisons are equal. -/
theorem CollageProduct.ext_of_heq {A B C : Collage k P} {Φ Ψ : CollageProduct A B C}
    (functor : Φ.functor = Ψ.functor)
    (interchange : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l) X Y X' Y',
      HEq (Φ.interchange h h' X Y X' Y') (Ψ.interchange h h' X Y X' Y'))
    (unitIso : ∀ i, HEq (Φ.unitIso i) (Ψ.unitIso i)) : Φ = Ψ := by
  obtain ⟨F, _, _, a, u, _, _, _, _⟩ := Φ
  obtain ⟨G, _, _, b, v, _, _, _, _⟩ := Ψ
  cases functor
  obtain rfl : @a = @b := by
    funext i j l h h' X Y X' Y'
    exact eq_of_heq (interchange h h' X Y X' Y')
  obtain rfl : u = v := funext fun i ↦ eq_of_heq (unitIso i)
  rfl

/-- Level diagrams with the same collages, products, units and constraints are equal. -/
theorem LevelData.ext_of_heq {m : ℕ} {L L' : LevelData k m P}
    (collage : ∀ S, L.collage S = L'.collage S)
    (prod : ∀ {T U W : Fin m → Bool} (s : IsColourSum T U W), HEq (L.prod s) (L'.prod s))
    (one : ∀ {S : Fin m → Bool} (hS : IsColourEmpty S), HEq (L.one hS) (L'.one hS))
    (α : ∀ {T U V TU UV W : Fin m → Bool} (h₁ : IsColourSum T U TU) (h₂ : IsColourSum TU V W)
      (h₃ : IsColourSum U V UV) (h₄ : IsColourSum T UV W) {i j : P} (h : i ≤ j),
      HEq (L.α h₁ h₂ h₃ h₄ h) (L'.α h₁ h₂ h₃ h₄ h))
    (σ : ∀ {T U W : Fin m → Bool} (h₁ : IsColourSum T U W) (h₂ : IsColourSum U T W) {i j : P}
      (h : i ≤ j), HEq (L.σ h₁ h₂ h) (L'.σ h₁ h₂ h))
    (υ : ∀ {E S : Fin m → Bool} (hE : IsColourEmpty E) (h₁ : IsColourSum E S S) {i j : P}
      (h : i ≤ j), HEq (L.υ hE h₁ h) (L'.υ hE h₁ h)) : L = L' := by
  obtain ⟨c, pr, o, a, s, u⟩ := L
  obtain ⟨c', pr', o', a', s', u'⟩ := L'
  obtain rfl : c = c' := funext collage
  obtain rfl : @pr = @pr' := by
    funext T U W h
    exact eq_of_heq (prod h)
  obtain rfl : @o = @o' := by
    funext S h
    exact eq_of_heq (one h)
  obtain rfl : @a = @a' := by
    funext T U V TU UV W h₁ h₂ h₃ h₄ i j h
    exact eq_of_heq (α h₁ h₂ h₃ h₄ h)
  obtain rfl : @s = @s' := by
    funext T U W h₁ h₂ i j h
    exact eq_of_heq (σ h₁ h₂ h)
  obtain rfl : @u = @u' := by
    funext E S hE h₁ i j h
    exact eq_of_heq (υ hE h₁ h)
  rfl

/-- The map of subsets with empty values. -/
def ColourMap.empty (m m' : ℕ) : ColourMap m m' where
  toFun _ _ := false
  map_sum _ _ := ⟨rfl, rfl⟩
  map_empty _ _ := rfl

/-- From no point there is only the map of subsets with empty values. -/
theorem ColourMap.eq_empty {m : ℕ} (φ : ColourMap 0 m) : φ = ColourMap.empty 0 m := by
  obtain ⟨g, hs, he⟩ := φ
  obtain rfl : g = fun _ _ ↦ false := funext fun S ↦ funext fun i ↦ he (S := S) (fun j ↦ j.elim0) i
  rfl

namespace UnitVect

open BraidedDualizability.TensModel.UnitVect.Copower

variable (B : Collage k P) (f : Q →o P)

/-- The collage of a colour restricts to that of the restricted collage. -/
theorem colourCollage_restrict (b : Bool) :
    (colourCollage B b).restrict f = colourCollage (B.restrict f) b := by
  cases b <;> rfl

/-- The product of a splitting restricts to that for the restricted collage. -/
theorem colourProd_restrict {t u w' : Bool} (p : ColourSplit t u w') :
    HEq ((colourProd B p).restrict f) (colourProd (B.restrict f) p) := by
  cases p
  · cases u <;> rfl
  · rfl

/-- The unit of the empty colour restricts to itself. -/
theorem colourOne_restrict {e : Bool} (he : e = false) :
    HEq ((colourOne B he).restrict f) (colourOne (B.restrict f) he) := by
  subst he
  rfl

/-- Associativity restricts to that for the restricted collage. -/
theorem colourα_restrict {t u v tu uv w' : Bool} (p₁ : ColourSplit t u tu)
    (p₂ : ColourSplit tu v w') (p₃ : ColourSplit u v uv) (p₄ : ColourSplit t uv w') {i j : Q}
    (h : i ≤ j) : HEq (colourα B p₁ p₂ p₃ p₄ (f.monotone h))
      (colourα (B.restrict f) p₁ p₂ p₃ p₄ h) := by
  cases p₁ <;> cases p₂ <;> cases p₃ <;> cases p₄
  · cases v <;> rfl
  all_goals rfl

/-- Symmetry restricts to that for the restricted collage. -/
theorem colourσ_restrict {t u w' : Bool} (p₁ : ColourSplit t u w') (p₂ : ColourSplit u t w')
    {i j : Q} (h : i ≤ j) :
    HEq (colourσ B p₁ p₂ (f.monotone h)) (colourσ (B.restrict f) p₁ p₂ h) := by
  cases p₁ <;> cases p₂ <;> rfl

/-- The unit isomorphism restricts to that for the restricted collage. -/
theorem colourυ_restrict {e s : Bool} (he : e = false) (p : ColourSplit e s s) {i j : Q}
    (h : i ≤ j) : HEq (colourυ B he p (f.monotone h)) (colourυ (B.restrict f) he p h) := by
  cases p
  cases s <;> rfl

/-- The exchange for the tensor product from the right as copower exchanges middle factors. -/
theorem copowerInterchange_trivial_right {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (V X V' X' : (code k).Obj) :
    (copowerInterchange (trivialCollage k P) (fun _ _ _ ↦ tensorRightCopower) h h' V X V' X').hom =
      tensorμ X V X' V' := by
  refine (isSpanning_mulHom (trivialCollage k P) (fun _ _ _ ↦ tensorRightCopower) h h' V V' X
    X').hom_ext fun ⟨v, v'⟩ ↦ ?_
  refine (mulHom_ι_copowerInterchange (trivialCollage k P) (fun _ _ _ ↦ tensorRightCopower) h h'
    v v').trans ?_
  refine tensor_hom_ext fun x x' ↦ ?_
  change pair x x' ≫ rightElem (V ⊗ V') (X ⊗ X') (pair v v') =
    pair x x' ≫ bimap (curriedTensor (code k).Obj) (rightElem V X v) (rightElem V' X' v') ≫
      tensorμ X V X' V'
  rw [comp_rightElem, pair_bimap_curriedTensor_assoc, comp_rightElem, comp_rightElem,
    pair_tensorμ]

/-- Commutation of the tensor products from the two sides is the associator. -/
theorem commIso_tensor (V W X : (code k).Obj) :
    (commIso tensorCopower tensorRightCopower tensorCopower tensorRightCopower V W X).hom =
      (α_ V X W).hom := by
  refine tensorRightCopower.hom_ext fun w ↦ tensorCopower.hom_ext fun v ↦ ?_
  rw [ι_commIso_hom]
  refine hom_ext fun x ↦ ?_
  change x ≫ rightElem W X w ≫ leftElem V (X ⊗ W) v =
    x ≫ leftElem V X v ≫ rightElem W (V ⊗ X) w ≫ (α_ V X W).hom
  rw [comp_rightElem_assoc, comp_leftElem, comp_leftElem_assoc, comp_rightElem_assoc,
    pair_associator]

/-- Reversed associativity of the tensor product from the right is the associator. -/
theorem revAssocIso_tensor (V W X : (code k).Obj) :
    (revAssocIso tensorRightCopower tensorRightCopower tensorRightCopower V W X).hom =
      (α_ X V W).hom := by
  refine tensorRightCopower.hom_ext fun w ↦ tensorRightCopower.hom_ext fun v ↦ ?_
  rw [ι_revAssocIso_hom]
  refine hom_ext fun x ↦ ?_
  change x ≫ rightElem (V ⊗ W) X (pair v w) =
    x ≫ rightElem V X v ≫ rightElem W (X ⊗ V) w ≫ (α_ X V W).hom
  rw [comp_rightElem, comp_rightElem_assoc, comp_rightElem_assoc, pair_associator]

/-- Comparison of the tensor products from the left and from the right is the braiding. -/
theorem compareIso_tensor (V X : (code k).Obj) :
    (compareIso tensorCopower tensorRightCopower V X).hom = (β_ V X).hom := by
  refine tensorCopower.hom_ext fun v ↦ ?_
  rw [ι_compareIso_hom]
  refine hom_ext fun x ↦ ?_
  change x ≫ rightElem V X v = x ≫ leftElem V X v ≫ (β_ V X).hom
  rw [comp_rightElem, comp_leftElem_assoc, pair_braiding]

/-- Comparison of the tensor products from the right and from the left is the braiding. -/
theorem compareIso_tensor' (V X : (code k).Obj) :
    (compareIso tensorRightCopower tensorCopower V X).hom = (β_ X V).hom := by
  refine tensorRightCopower.hom_ext fun v ↦ ?_
  rw [ι_compareIso_hom]
  refine hom_ext fun x ↦ ?_
  change x ≫ leftElem V X v = x ≫ rightElem V X v ≫ (β_ X V).hom
  rw [comp_leftElem, comp_rightElem_assoc, pair_braiding]

/-- The tensor product from the right gives the same product on the trivial collage. -/
theorem rightProduct_trivial :
    rightProduct (trivialCollage k P) (fun _ _ _ ↦ tensorRightCopower) =
      leftProduct (trivialCollage k P) (fun _ _ _ ↦ tensorCopower) := by
  refine CollageProduct.ext_of_heq rfl (fun {i j l} h h' X Y X' Y' ↦ heq_of_eq (Iso.ext ?_))
    fun i ↦ heq_of_eq (Iso.ext ?_)
  · exact (copowerInterchange_trivial_right h h' Y X Y' X').trans
      (copowerInterchange_trivial h h' X Y X' Y').symm
  · change rightElem (𝟙_ (code k).Obj) (𝟙_ _) (𝟙 _) = leftElem (𝟙_ (code k).Obj) (𝟙_ _) (𝟙 _)
    refine hom_ext fun x ↦ ?_
    rw [comp_rightElem, comp_leftElem]
    obtain ⟨a, rfl⟩ := bijective_smul_id.2 x
    simp

/-- The collage of every colour of the trivial collage is trivial. -/
theorem colourCollage_trivial (b : Bool) :
    colourCollage (trivialCollage k P) b = trivialCollage k P := by
  cases b <;> rfl

/-- The product of a splitting for the trivial collage is the tensor product. -/
theorem colourProd_trivial {t u w' : Bool} (p : ColourSplit t u w') :
    HEq ((colourProd B (.left false)).restrict f) (colourProd (trivialCollage k Q) p) := by
  cases p
  · cases u
    · rfl
    · change HEq _ (leftProduct (trivialCollage k Q) fun _ _ _ ↦ copower (code k))
      rw [copower_code]
      rfl
  · change HEq _ (rightProduct (trivialCollage k Q) fun _ _ _ ↦ rightCopower (code k))
    rw [rightCopower_code, rightProduct_trivial]
    rfl

/-- Associativity for the trivial collage is the associator. -/
theorem colourα_trivial {t u v tu uv w' : Bool} (p₁ : ColourSplit t u tu)
    (p₂ : ColourSplit tu v w') (p₃ : ColourSplit u v uv) (p₄ : ColourSplit t uv w') {i j : Q}
    (h : i ≤ j) :
    HEq (colourα B (.left false) (.left false) (.left false) (.left false) (f.monotone h))
      (colourα (trivialCollage k Q) p₁ p₂ p₃ p₄ h) := by
  cases p₁ <;> cases p₂ <;> cases p₃ <;> cases p₄
  · cases v
    · rfl
    · change HEq _ fun X Y Z ↦ assocIso (copower (code k)) (copower (code k)) (copower (code k))
        X Y Z
      rw [copower_code]
      rfl
  · change HEq _ fun X Y Z ↦ commIso (copower (code k)) (rightCopower (code k)) (copower (code k))
      (rightCopower (code k)) X Z Y
    rw [copower_code, rightCopower_code]
    exact heq_of_eq (funext fun X ↦ funext fun Y ↦ funext fun Z ↦
      Iso.ext ((assocIso_tensorCopower X Y Z).trans (commIso_tensor X Z Y).symm))
  · change HEq _ fun X Y Z ↦ revAssocIso (rightCopower (code k)) (rightCopower (code k))
      (rightCopower (code k)) Y Z X
    rw [rightCopower_code]
    exact heq_of_eq (funext fun X ↦ funext fun Y ↦ funext fun Z ↦
      Iso.ext ((assocIso_tensorCopower X Y Z).trans (revAssocIso_tensor Y Z X).symm))

/-- Symmetry for the trivial collage is the braiding. -/
theorem colourσ_trivial {t u w' : Bool} (p₁ : ColourSplit t u w') (p₂ : ColourSplit u t w')
    {i j : Q} (h : i ≤ j) :
    HEq (colourσ B (.left false) (.left false) (f.monotone h))
      (colourσ (trivialCollage k Q) p₁ p₂ h) := by
  cases p₁ <;> cases p₂
  · rfl
  · change HEq _ fun X Y ↦ compareIso (copower (code k)) (rightCopower (code k)) X Y
    rw [copower_code, rightCopower_code]
    exact heq_of_eq (funext fun X ↦ funext fun Y ↦ Iso.ext (compareIso_tensor X Y).symm)
  · change HEq _ fun X Y ↦ compareIso (rightCopower (code k)) (copower (code k)) Y X
    rw [copower_code, rightCopower_code]
    exact heq_of_eq (funext fun X ↦ funext fun Y ↦ Iso.ext (compareIso_tensor' Y X).symm)

/-- The unit isomorphism for the trivial collage is the left unitor. -/
theorem colourυ_trivial {e s : Bool} (he : e = false) (p : ColourSplit e s s) {i j : Q}
    (h : i ≤ j) :
    HEq (colourυ B (e := false) rfl (.left false) (f.monotone h))
      (colourυ (trivialCollage k Q) he p h) := by
  cases p
  cases s
  · rfl
  · change HEq _ fun X ↦ (copower (code k)).unitIso X
    rw [copower_code]
    rfl

end UnitVect

namespace LevelData

open UnitVect

variable (B : Collage k P) (f : Q →o P)

/-- Restricting the diagram of a collage is restricting the collage. -/
theorem pullback_id_ofCollage :
    (ofCollage B).pullback (ColourMap.id 1) f = ofCollage (B.restrict f) :=
  ext_of_heq (fun S ↦ colourCollage_restrict B f (S 0)) (fun _ ↦ colourProd_restrict B f _)
    (fun _ ↦ colourOne_restrict B f _) (fun _ _ _ _ _ _ h ↦ colourα_restrict B f _ _ _ _ h)
    (fun _ _ _ _ h ↦ colourσ_restrict B f _ _ h) (fun _ _ _ _ h ↦ colourυ_restrict B f _ _ h)

/-- Restricting the diagram of a collage to the empty colour gives that of the trivial collage. -/
theorem pullback_empty_ofCollage :
    (ofCollage B).pullback (ColourMap.empty 1 1) f = ofCollage (trivialCollage k Q) :=
  ext_of_heq (fun S ↦ (colourCollage_trivial (P := Q) (S 0)).symm)
    (fun s ↦ colourProd_trivial B f (.ofSum (s 0)))
    (fun {S} hS ↦ (colourOne_restrict B f (e := false) rfl).trans
      (by
        change HEq (trivialPoint k Q) (colourOne (trivialCollage k Q) (hS 0))
        generalize hS 0 = e
        revert e
        generalize S 0 = b
        rintro rfl
        rfl))
    (fun h₁ h₂ h₃ h₄ _ _ h ↦ colourα_trivial B f (.ofSum (h₁ 0)) (.ofSum (h₂ 0)) (.ofSum (h₃ 0))
      (.ofSum (h₄ 0)) h)
    (fun h₁ h₂ _ _ h ↦ colourσ_trivial B f (.ofSum (h₁ 0)) (.ofSum (h₂ 0)) h)
    (fun hE h₁ _ _ h ↦ colourυ_trivial B f (hE 0) (.ofSum (h₁ 0)) h)

variable (k P) in
/-- The canonical diagram over no point. -/
def empty : LevelData k 0 P :=
  (ofCollage (trivialCollage k P)).pullback (ColourMap.empty 0 1) OrderHom.id

/-- The diagram of a collage over no point is the canonical one. -/
theorem pullback_zero_ofCollage (φ : ColourMap 0 1) :
    (ofCollage B).pullback φ f = empty k Q := by
  rw [φ.eq_empty]
  change ((ofCollage B).pullback (ColourMap.empty 1 1) f).pullback (ColourMap.empty 0 1)
    OrderHom.id = _
  rw [pullback_empty_ofCollage]
  rfl

/-- The canonical diagram over no point is that of the trivial collage on the empty colour. -/
theorem pullback_empty_empty :
    (empty k P).pullback (ColourMap.empty 1 0) f = ofCollage (trivialCollage k Q) :=
  pullback_empty_ofCollage (trivialCollage k P) f

end LevelData

end BraidedDualizability.TensModel

end
