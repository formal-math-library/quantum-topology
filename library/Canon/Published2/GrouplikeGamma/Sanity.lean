import Canon.HigherCat.PicardCompletion.Sanity
import Canon.HigherCat.SpecialGamma.Sanity
import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.HigherFusion.Condensation.SourceInvariance
import Canon.Lemmas.Links2.GrouplikeGamma.Replacement
import Canon.Published2.GrouplikeGamma
import Canon.Published2.SegalGamma.Shear.Sanity

/-!
# Tests for grouplike Γ-objects and group completion equivalences

* A commutative monoid is grouplike exactly when it is a group. A `Γ`-space of Kan complexes is
  grouplike exactly when it is special and its shear map `(a, b) ↦ (a, a + b)` is an equivalence;
  very special `Γ`-spaces are those with the last two properties. Every replacement of the levels
  by Kan complexes decides whether a functor is very special. A constant `Γ`-space at a set is
  grouplike only for a point.
* Higher Picard groupoids are grouplike, and without directions of morphisms all grouplike functors
  are higher Picard groupoids.
* Levelwise weak homotopy equivalences are group completion equivalences, which satisfy the
  two-out-of-three property. Without directions of morphisms, a map from a symmetric monoidal
  functor to a grouplike one is a group completion equivalence exactly when it is a Picard
  completion. A monoid with an absorbing element has the point as its group completion, the natural
  numbers have not.
-/

namespace Published2.GrouplikeGamma.GrouplikeSanity

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

variable {n : ℕ} {A B C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-! ### Grouplike functors -/

/-- Value.  The `Γ`-object of a commutative monoid `M`, with identity morphisms only, is grouplike
exactly when every element of `M` has an inverse. -/
theorem isGrouplike_gammaConst_iff (n : ℕ) (M : Type u) [AddCommMonoid M] :
    IsGrouplike ((gammaConst n).obj (AddCommMonCat.of M)) ↔ ∀ a : M, IsAddUnit a := by
  constructor
  · intro h a
    exact (InvertibleTheorySanity.isInvertibleObj_gammaConst_iff M _).1
      (h.isInvertibleObj (gammaConst.ofElement n _ a))
  · intro h
    have hM := isSymmetricMonoidalComplete_gammaConst n M
    exact ⟨⟨fun m => (hM.1.1 m).1, hM.1.2⟩, fun m k => (hM.2 m).2.1 k.unop,
      fun x => (InvertibleTheorySanity.isInvertibleObj_gammaConst_iff M x).2 (h _)⟩

/-- Example.  The integers under addition are grouplike. -/
theorem isGrouplike_int (n : ℕ) : IsGrouplike ((gammaConst n).obj (AddCommMonCat.of ℤ)) :=
  (isGrouplike_gammaConst_iff n ℤ).2 AddGroup.isAddUnit

/-- Non-example.  The natural numbers under addition are not grouplike. -/
theorem not_isGrouplike_nat (n : ℕ) : ¬ IsGrouplike ((gammaConst n).obj (AddCommMonCat.of ℕ)) := by
  intro h
  obtain ⟨b, hb⟩ := ((isGrouplike_gammaConst_iff n ℕ).1 h 1).exists_neg
  omega

/-- Link.  A higher Picard groupoid is grouplike. -/
theorem isGrouplike_of_isHigherPicardGroupoid (h : IsHigherPicardGroupoid A) : IsGrouplike A :=
  ⟨⟨fun m => (h.1.1.1 m).1, h.1.1.2⟩, fun m k => (h.1.2 m).2.1 k.unop, h.2.1⟩

/-- Link.  Without directions of morphisms the grouplike functors are the higher Picard
groupoids. -/
theorem isGrouplike_iff_isHigherPicardGroupoid
    {A : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u} 0} :
    IsGrouplike A ↔ IsHigherPicardGroupoid A :=
  ⟨fun h => ⟨⟨⟨fun m => ⟨h.1.1 m, fun i => i.elim0⟩, h.1.2⟩, fun m =>
      ⟨⟨h.1.1 m, fun i => i.elim0⟩, fun k => h.2 m (op k), fun i => i.elim0⟩⟩, h.3,
        fun j h₁ h₂ => absurd h₁ (by omega)⟩, isGrouplike_of_isHigherPicardGroupoid⟩

/-- The shear map in terms of the Segal morphism and the fold map. -/
private theorem gammaShear_eq (X : HigherCat.SegalGamma ⥤ SSet.{u}) :
    gammaShear X = SegalGamma.shear X :=
  CartesianMonoidalCategory.hom_ext _ _
    ((lift_fst _ _).trans (SegalGamma.ShearTest.shear_fst X).symm)
    ((lift_snd _ _).trans (SegalGamma.ShearTest.shear_snd X _ (by decide) (by decide)).symm)

/-- Value.  A `Γ`-space `X`, without directions of morphisms, is grouplike exactly when its values
are Kan complexes, it is special and its shear map `(a, b) ↦ (a, a + b)` is a weak homotopy
equivalence. -/
theorem isGrouplike_const_iff (X : HigherCat.SegalGamma ⥤ SSet.{u}) :
    IsGrouplike (X ⋙ Functor.const (Fin 0 → SimplexCategory)ᵒᵖ) ↔
      (∀ m, SSet.KanComplex (X.obj m)) ∧ IsSpecialGamma X ∧
        IsWeakEquivalence (SegalGamma.shear X) := by
  constructor
  · intro h
    have kX : ∀ m, SSet.KanComplex (X.obj m) := fun m => h.2 m (op (zeroIndex 0))
    have hX := fun m => h.1.2 m (op (zeroIndex 0))
    refine ⟨kX, (SpecialGammaSanity.isSpecialGamma_iff_forall_isWeakEquivalence_pi_lift X kX).2 hX,
      gammaShear_eq X ▸ isWeakEquivalence_shear kX hX fun x => ?_⟩
    obtain ⟨y, q, e, h₀, -, h₂⟩ := h.3 x
    exact ⟨q, e, h₀, h₂⟩
  · rintro ⟨kX, hX, hs⟩
    have hX' := (SpecialGammaSanity.isSpecialGamma_iff_forall_isWeakEquivalence_pi_lift X kX).1 hX
    refine ⟨⟨fun m i => i.elim0, fun m _ => hX' m⟩, fun m _ => kX m, fun x => ?_⟩
    obtain ⟨c, -⟩ := hX.2.bijective_mapπ₀.2
      (SSet.π₀.mk ((toUnit (Δ[0] : SSet.{u})).app _ pointVertex))
    obtain ⟨e, rfl⟩ := SSet.π₀.mk_surjective c
    obtain ⟨c, hc⟩ := hs.bijective_mapπ₀.2
      (SSet.π₀.mk ((x, (X.map TensorCat.unitMorphism).app _ e) :
        (X.obj (1 : ℕ) ⊗ X.obj (1 : ℕ)) _⦋0⦌))
    obtain ⟨q, rfl⟩ := SSet.π₀.mk_surjective c
    rw [← gammaShear_eq] at hc
    exact ⟨_, q, e, congrArg (SSet.mapπ₀ (fst _ _)) hc, rfl, congrArg (SSet.mapπ₀ (snd _ _)) hc⟩

/-- Value.  A constant `Γ`-space at a set is grouplike exactly when the set has one element. All
its objects are invertible, but on two elements it is not special. -/
theorem isGrouplike_const_discrete_iff (S : Type u) :
    IsGrouplike ((Functor.const HigherCat.SegalGamma).obj (discrete.obj S) ⋙
        Functor.const (Fin 0 → SimplexCategory)ᵒᵖ) ↔ Nonempty (Unique S) :=
  (isGrouplike_const_iff _).trans ((and_iff_right fun _ => discrete_kanComplex S).trans
    ((and_iff_left_of_imp fun h => h.1 1 1).trans
      (SpecialGammaSanity.isSpecialGamma_const_discrete_iff S)))

/-! ### Very special functors -/

/-- Property.  Every replacement of the levels by Kan complexes decides whether a functor is very
special. -/
theorem isVerySpecial_iff_of_levelwise (f : A ⟶ B)
    (kB : ∀ m k, SSet.KanComplex ((B.obj m).obj k))
    (h : ∀ m k, IsWeakEquivalence ((f.app m).app k)) : IsVerySpecial A ↔ IsGrouplike B :=
  GrouplikeGamma.isVerySpecial_iff_of_levelwise f kB h

/-- Property.  A functor with Kan levels is very special exactly when it is grouplike. -/
theorem isVerySpecial_iff_isGrouplike (kA : ∀ m k, SSet.KanComplex ((A.obj m).obj k)) :
    IsVerySpecial A ↔ IsGrouplike A :=
  isVerySpecial_iff_of_levelwise (𝟙 A) kA fun _ _ => isWeakEquivalence_id _

/-- Value.  A `Γ`-space, without directions of morphisms, is very special exactly when it is
special and its shear map `(a, b) ↦ (a, a + b)` is a weak homotopy equivalence. -/
theorem isVerySpecial_const_iff (X : HigherCat.SegalGamma ⥤ SSet.{u}) :
    IsVerySpecial (X ⋙ Functor.const (Fin 0 → SimplexCategory)ᵒᵖ) ↔
      IsSpecialGamma X ∧ IsWeakEquivalence (SegalGamma.shear X) := by
  obtain ⟨R, η, hR, hη⟩ := exists_functor_isWeakEquivalence_kanComplex.{u}
  let j : X ⟶ X ⋙ R := { app := fun m => η.app _, naturality := fun _ _ _ => η.naturality _ }
  have hj (m) : IsWeakEquivalence (j.app m) := hη _
  refine (isVerySpecial_iff_of_levelwise (B := (X ⋙ R) ⋙ Functor.const _)
    (Functor.whiskerRight j _) (fun m _ => hR _) fun m _ => hj m).trans ?_
  refine (isGrouplike_const_iff _).trans ((and_iff_right fun m => hR _).trans (and_congr
    (and_congr (forall_congr' fun k => forall_congr' fun l => ?_)
      (isWeakEquivalence_toUnit_iff (hj (0 : ℕ))).symm) ?_))
  · have e : lift (X.map (SegalGamma.collapseLeft k l)) (X.map (SegalGamma.collapseRight k l)) ≫
        (j.app (k : ℕ) ⊗ₘ j.app (l : ℕ)) = j.app (k + l : ℕ) ≫
          lift ((X ⋙ R).map (SegalGamma.collapseLeft k l))
            ((X ⋙ R).map (SegalGamma.collapseRight k l)) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, tensorHom_fst, lift_fst_assoc, lift_fst]
        exact j.naturality _
      · simp only [Category.assoc, tensorHom_snd, lift_snd_assoc, lift_snd]
        exact j.naturality _
    have ht := isWeakEquivalence_tensorHom (hj (k : ℕ)) (hj (l : ℕ))
    exact ⟨fun h => .of_comp_right ht (e ▸ (hj _).comp h),
      fun h => .of_comp_left (hj _) (e ▸ h.comp ht)⟩
  · have e := SegalGamma.ShearTest.shear_naturality j
    have ht := isWeakEquivalence_tensorHom (hj (1 : ℕ)) (hj (1 : ℕ))
    exact ⟨fun h => .of_comp_right ht (e ▸ (hj _).comp h),
      fun h => .of_comp_left (hj _) (e ▸ h.comp ht)⟩

/-- Example.  The constant `Γ`-space at an interval, which is weakly contractible but no Kan
complex, is very special and not grouplike. -/
theorem isVerySpecial_interval_and_not_isGrouplike :
    IsVerySpecial ((Functor.const HigherCat.SegalGamma).obj (Δ[1] : SSet.{u}) ⋙
        Functor.const (Fin 0 → SimplexCategory)ᵒᵖ) ∧
      ¬ IsGrouplike ((Functor.const HigherCat.SegalGamma).obj (Δ[1] : SSet.{u}) ⋙
        Functor.const (Fin 0 → SimplexCategory)ᵒᵖ) :=
  have h := SpecialGammaSanity.isSpecialGamma_const_stdSimplex_one.{u}
  ⟨(isVerySpecial_const_iff _).2 ⟨h, h.1 1 1⟩,
    fun h => not_kanComplex_stdSimplex_one (h.2 (0 : ℕ) (op (zeroIndex 0)))⟩

/-- Non-example.  The natural numbers under addition are not very special. -/
theorem not_isVerySpecial_nat (n : ℕ) :
    ¬ IsVerySpecial ((gammaConst n).obj (AddCommMonCat.of ℕ)) := fun h =>
  not_isGrouplike_nat n ((isVerySpecial_iff_isGrouplike fun m k =>
    ((isSymmetricMonoidalComplete_gammaConst n ℕ).2 m).2.1 k.unop).1 h)

/-! ### Group completion equivalences -/

/-- Property.  A levelwise weak homotopy equivalence is a group completion equivalence. -/
theorem isGroupEquivalence_of_levelwise (f : A ⟶ B)
    (h : ∀ m k, IsWeakEquivalence ((f.app m).app k)) : IsGroupEquivalence f :=
  fun _ hQ => HigherFusion.coherentNat.isWeakEquivalence_precomp _ (fun d => h d.1 d.2)
    fun d => hQ.2 d.1 d.2

/-- Property.  When two of three maps `f`, `g` and `f ≫ g` are group completion equivalences, so
is the third. -/
theorem isGroupEquivalence_comp_iff (f : A ⟶ B) (g : B ⟶ C) :
    (IsGroupEquivalence f → (IsGroupEquivalence (f ≫ g) ↔ IsGroupEquivalence g)) ∧
      (IsGroupEquivalence g → (IsGroupEquivalence (f ≫ g) ↔ IsGroupEquivalence f)) := by
  have e := fun Q : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u} n =>
    (congrArg (coherentNat.precomp · (Functor.uncurry.obj Q)) (Functor.uncurry.map_comp f g)).trans
      (coherentNat.precomp_comp _ _ _)
  refine ⟨fun hf => ⟨fun h Q hQ => ?_, fun hg Q hQ => ?_⟩,
    fun hg => ⟨fun h Q hQ => ?_, fun hf Q hQ => ?_⟩⟩
  · exact .of_comp_right (hf Q hQ) (e Q ▸ h Q hQ)
  · exact e Q ▸ (hg Q hQ).comp (hf Q hQ)
  · exact .of_comp_left (hg Q hQ) (e Q ▸ h Q hQ)
  · exact e Q ▸ (hg Q hQ).comp (hf Q hQ)

/-- The walking object is a point. -/
private theorem isIso_fst_cell
    (F : HigherCat.SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) :
    IsIso (fst F (CategoryTheory.Prod.snd HigherCat.SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
      (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n))) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun d => (NatTrans.isIso_iff_isIso_app _).2 fun Δ =>
    (isIso_iff_bijective _).2 ⟨?_, fun x => ⟨(x, ULift.up (Quot.mk _ (toZero _))), rfl⟩⟩
  rintro ⟨x, ⟨s⟩⟩ ⟨y, ⟨t⟩⟩ (rfl : x = y)
  induction s using Quot.ind
  induction t using Quot.ind
  exact congrArg (fun c => (x, ULift.up (Quot.mk _ c))) (hom_zeroIndex_ext _ _)

/-- Restriction of symmetric monoidal functors along `f` is a weak homotopy equivalence exactly
when precomposition with `f` is one. -/
private theorem isWeakEquivalence_restrictAlong_iff (f : A ⟶ B)
    (Q : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    IsWeakEquivalence (symmMonoidalFun.restrictAlong f Q) ↔
      IsWeakEquivalence (coherentNat.precomp (Functor.uncurry.map f) (Functor.uncurry.obj Q)) := by
  let P := CategoryTheory.Prod.snd HigherCat.SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
    (NUpleSimplicialSpace.cell.{u} n).obj (zeroIndex n)
  have iso (F : HigherCat.SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) :
      IsWeakEquivalence (coherentNat.precomp (fst F P) (Functor.uncurry.obj Q)) := by
    have := isIso_fst_cell F
    have : IsIso (coherentNat.precomp (fst F P) (Functor.uncurry.obj Q)) :=
      ⟨coherentNat.precomp (inv (fst F P)) _,
        by rw [← coherentNat.precomp_comp, IsIso.inv_hom_id, coherentNat.precomp_id],
        by rw [← coherentNat.precomp_comp, IsIso.hom_inv_id, coherentNat.precomp_id]⟩
    exact isWeakEquivalence_of_isIso _
  have e : coherentNat.precomp (Functor.uncurry.map f) (Functor.uncurry.obj Q) ≫
      coherentNat.precomp (fst (Functor.uncurry.obj A) P) (Functor.uncurry.obj Q) =
      coherentNat.precomp (fst (Functor.uncurry.obj B) P) (Functor.uncurry.obj Q) ≫
        coherentNat.precomp (Functor.uncurry.map f ▷ P) (Functor.uncurry.obj Q) := by
    rw [← coherentNat.precomp_comp, ← coherentNat.precomp_comp, whiskerRight_fst]
  change IsWeakEquivalence (coherentNat.precomp (Functor.uncurry.map f ▷ P) _) ↔ _
  constructor
  · intro h
    refine .of_comp_right (iso (Functor.uncurry.obj A)) ?_
    rw [e]
    exact (iso _).comp h
  · intro h
    refine .of_comp_left (iso (Functor.uncurry.obj B)) ?_
    rw [← e]
    exact h.comp (iso _)

/-- Link.  A group completion equivalence from a symmetric monoidal complete n-fold Segal space to a
higher Picard groupoid is a Picard completion. -/
theorem isPicardCompletion_of_isGroupEquivalence {f : A ⟶ B} (hA : IsSymmetricMonoidalComplete A)
    (hB : IsHigherPicardGroupoid B) (h : IsGroupEquivalence f) : IsPicardCompletion f :=
  ⟨hA, hB, fun Q hQ => (isWeakEquivalence_restrictAlong_iff f Q).2
    (h Q (isGrouplike_of_isHigherPicardGroupoid hQ))⟩

/-- Link.  Without directions of morphisms, the Picard completions are the group completion
equivalences from a symmetric monoidal functor to a grouplike one. -/
theorem isPicardCompletion_iff_isGroupEquivalence
    {A B : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u} 0} (f : A ⟶ B) :
    IsPicardCompletion f ↔
      IsSymmetricMonoidalComplete A ∧ IsGrouplike B ∧ IsGroupEquivalence f :=
  ⟨fun h => ⟨h.1, isGrouplike_iff_isHigherPicardGroupoid.2 h.2.1, fun Q hQ =>
      (isWeakEquivalence_restrictAlong_iff f Q).1
        (h.2.2 Q (isGrouplike_iff_isHigherPicardGroupoid.1 hQ))⟩,
    fun h => isPicardCompletion_of_isGroupEquivalence h.1
      (isGrouplike_iff_isHigherPicardGroupoid.1 h.2.1) h.2.2⟩

/-- Example.  In the monoid of the residues modulo `2` under multiplication, `0` is absorbing. The
map of this monoid to the point is a group completion equivalence, although it is not injective. -/
theorem isGroupEquivalence_absorbing :
    IsGroupEquivalence ((gammaConst 0).map
      (AddCommMonCat.ofHom (0 : Additive (ZMod 2) →+ PUnit.{1}))) :=
  ((isPicardCompletion_iff_isGroupEquivalence _).1
    PicardCompletionSanity.isPicardCompletion_absorbing.2.1).2.2

/-- Non-example.  The map of the natural numbers to the point is no group completion equivalence. -/
theorem not_isGroupEquivalence_nat (n : ℕ) :
    ¬ IsGroupEquivalence ((gammaConst n).map (AddCommMonCat.ofHom (0 : ℕ →+ PUnit.{1}))) := by
  have h := PicardCompletionSanity.not_isPicardCompletion_nat_to_punit n
  exact fun h' => h.2 (isPicardCompletion_of_isGroupEquivalence
    (isSymmetricMonoidalComplete_gammaConst n ℕ) h.1 h')

end Published2.GrouplikeGamma.GrouplikeSanity
