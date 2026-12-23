import Canon.Bridge.Proofs.HigherCat.Cells.NaturalComposite
import Canon.Bridge.Proofs.HigherCat.Cells.NaturalFamily
import Canon.HigherCat.HoCat.Witnesses.IsoEquivalent
import Canon.HigherCat.LoopGamma
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.PairSpan
import Canon.BraidedDualizability.TensExistence.Proofs.Homotopy.Points

/-!
# Functorial lifts of families of arrows along a pair of maps

Let `α : P ⟶ A` and `β : P ⟶ B` form a pair span
(`BraidedDualizability.Reading.IsPairSpan`), and let `γ : P ⟶ C` be a third map to a complete
space. Witnesses
`v τ` with arrows between them whose three images are given arrows can be moved to any witnesses
`t τ` with the same first two images: arrows between the `t τ` are then determined by their first
two images, so they respect composites and identities, and their third images are the given
arrows up to one invertible arrow for each `τ`.

## Main results

* `BraidedDualizability.TensModel.isCompositeArrow_of_pair`: composites are seen on the two images.
* `BraidedDualizability.TensModel.exists_functorial_lift`: the lift.
-/

universe v

noncomputable section

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace
open TensorCat (IsCompositeArrow)
open BraidedDualizability.Reading (IsPairSpan)
open TensorCat.TCPresentation (IsInvertibleArrow IsCommutingSquare)

namespace BraidedDualizability.TensModel

variable {n : ℕ}

section Classes

variable {X : NUpleSimplicialSpace.{v} (n + 1)}

/-- In a Segal space in which classes determine arrows up to equivalence, an arrow whose class
is the composite of two classes is a composite of the two arrows. -/
theorem isCompositeArrow_of_homMk_comp_eq (hX : IsNFoldSegal X)
    (hinj : ∀ {x y : X.Obj} {a b : (X.homSpace x y).Obj}, hoCat.homMk a = hoCat.homMk b →
      IsEquivalentObj (X.homSpace x y) a b)
    {x y z : X.Obj} {f : (X.homSpace x y).Obj} {g : (X.homSpace y z).Obj}
    {h : (X.homSpace x z).Obj} (e : hoCat.homMk f ≫ hoCat.homMk g = hoCat.homMk h) :
    IsCompositeArrow X f g h := by
  have key : ∀ t : (X.compSpace x y z).Obj,
      hoCat.homMk (objMap (X.compFirst x y z) t) = hoCat.homMk f →
      hoCat.homMk (objMap (X.compSecond x y z) t) = hoCat.homMk g → IsCompositeArrow X f g h :=
    fun t e₁ e₂ => ⟨t, hinj e₁, hinj e₂, hinj (by rw [← hoCat.homMk_comp, e₁, e₂, e])⟩
  obtain ⟨w, ⟨t, h₁, h₂, -⟩, -⟩ := SegalComposition.existsUnique hX.isSegalSpace_zeroSlice
    (x := X.objZero x) (y := X.objZero y) (z := X.objZero z) (SSet.π₀.mk f) (SSet.π₀.mk g)
  exact key t (hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq h₁))
    (hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq h₂))

/-- In a complete space squares whose classes commute are commuting squares of arrows. -/
theorem isCommutingSquare_of_homMk_comp_eq (hX : IsCompleteNFoldSegal X) {a b c d : X.Obj}
    {f : (X.homSpace a b).Obj} {g : (X.homSpace b d).Obj} {f' : (X.homSpace a c).Obj}
    {g' : (X.homSpace c d).Obj}
    (e : hoCat.homMk f ≫ hoCat.homMk g = hoCat.homMk f' ≫ hoCat.homMk g') :
    IsCommutingSquare X f g f' g' := by
  obtain ⟨h, hh⟩ := hoCat.exists_homMk_eq hX.1.isSegalSpace_zeroSlice
    (hoCat.homMk f ≫ hoCat.homMk g)
  exact ⟨h, isCompositeArrow_of_homMk_comp_eq hX.1 (isEquivalentObj_of_homMk_eq hX) hh.symm,
    isCompositeArrow_of_homMk_comp_eq hX.1 (isEquivalentObj_of_homMk_eq hX) (e.symm.trans hh.symm)⟩

/-- In a complete space every isomorphism of classes is the class of an invertible arrow. -/
theorem exists_isInvertibleArrow (hX : IsCompleteNFoldSegal X) {x y : X.Obj}
    (i : hoCat.mk x ≅ hoCat.mk y) :
    ∃ a : (X.homSpace x y).Obj, IsInvertibleArrow X a ∧ hoCat.homMk a = i.hom := by
  obtain ⟨a, ha⟩ := hoCat.exists_homMk_eq hX.1.isSegalSpace_zeroSlice i.hom
  obtain ⟨b, hb⟩ := hoCat.exists_homMk_eq hX.1.isSegalSpace_zeroSlice i.inv
  refine ⟨a, ⟨b, ?_, ?_⟩, ha⟩
  · exact isCompositeArrow_of_homMk_comp_eq hX.1 (isEquivalentObj_of_homMk_eq hX)
      (by rw [ha, hb, i.hom_inv_id, hoCat.homMk_idHom])
  · exact isCompositeArrow_of_homMk_comp_eq hX.1 (isEquivalentObj_of_homMk_eq hX)
      (by rw [ha, hb, i.inv_hom_id, hoCat.homMk_idHom])

end Classes

section Pair

variable {P A B : NUpleSimplicialSpace.{v} (n + 1)} {α : P ⟶ A} {β : P ⟶ B}

/-- In the apex of a pair span the class of an arrow of the source determines it up to
equivalence. -/
theorem isEquivalentObj_of_homMk_eq_of_pair (hs : IsPairSpan α β) {x y : P.Obj}
    {a b : (P.homSpace x y).Obj} (h : hoCat.homMk a = hoCat.homMk b) :
    IsEquivalentObj (P.homSpace x y) a b := by
  have h₁ := congrArg (hoCat.map (lift α β ≫ fst A B)).map h
  have h₂ := congrArg (hoCat.map (lift α β ≫ snd A B)).map h
  rw [hoCat.map_map_homMk, hoCat.map_map_homMk] at h₁ h₂
  have e : (SSet.π₀.mk a : SSet.π₀ ((P.homSpace x y).obj (op (zeroIndex n)))) = SSet.π₀.mk b :=
    (Reading.bijective_pair_mapπ₀ hs.segal hs.fst_complete hs.snd_complete (lift α β) hs.weak x y).1
      (π₀_mk_prod_eq (π₀_mk_eq_of_homMk_eq hs.fst_complete h₁)
        (π₀_mk_eq_of_homMk_eq hs.snd_complete h₂))
  exact (equivalence_isEquivalentObj (hs.segal.homSpace x y)).eqvGen_iff.1
    (Quot.eqvGen_exact (quot_mk_homSpace_eq_of_π₀_mk_eq hs.segal e))

/-- In the apex of a pair span an arrow is a composite of two as soon as its two images are
composites of theirs. -/
theorem isCompositeArrow_of_pair (h : IsPairSpan α β) {x y z : P.Obj} {x₁ y₁ z₁ : A.Obj}
    {x₂ y₂ z₂ : B.Obj} (hx₁ : objMap α x = x₁) (hy₁ : objMap α y = y₁) (hz₁ : objMap α z = z₁)
    (hx₂ : objMap β x = x₂) (hy₂ : objMap β y = y₂) (hz₂ : objMap β z = z₂)
    {a : (P.homSpace x y).Obj} {b : (P.homSpace y z).Obj} {c : (P.homSpace x z).Obj}
    (e₁ : hoCat.homMk (objMap (homSpaceMapOfEq α hx₁ hy₁) a) ≫
      hoCat.homMk (objMap (homSpaceMapOfEq α hy₁ hz₁) b) =
        hoCat.homMk (objMap (homSpaceMapOfEq α hx₁ hz₁) c))
    (e₂ : hoCat.homMk (objMap (homSpaceMapOfEq β hx₂ hy₂) a) ≫
      hoCat.homMk (objMap (homSpaceMapOfEq β hy₂ hz₂) b) =
        hoCat.homMk (objMap (homSpaceMapOfEq β hx₂ hz₂) c)) :
    IsCompositeArrow P a b c := by
  subst hx₁ hy₁ hz₁ hx₂ hy₂ hz₂
  have := h.isEquivalence
  refine isCompositeArrow_of_homMk_comp_eq h.segal (isEquivalentObj_of_homMk_eq_of_pair h) ?_
  refine (Functor.prod' (hoCat.map α) (hoCat.map β)).map_injective (Prod.ext ?_ ?_)
  · exact ((hoCat.map α).map_comp _ _).trans ((congrArg₂ (fun p q => p ≫ q)
      (hoCat.map_map_homMk α a) (hoCat.map_map_homMk α b)).trans
        (e₁.trans (hoCat.map_map_homMk α c).symm))
  · exact ((hoCat.map β).map_comp _ _).trans ((congrArg₂ (fun p q => p ≫ q)
      (hoCat.map_map_homMk β a) (hoCat.map_map_homMk β b)).trans
        (e₂.trans (hoCat.map_map_homMk β c).symm))

/-- In the apex of a pair span an arrow whose two images have the classes of identities is an
identity arrow, up to equivalence. -/
theorem isEquivalentObj_idHom_of_pair (h : IsPairSpan α β) {x : P.Obj} {x₁ : A.Obj} {x₂ : B.Obj}
    (hx₁ : objMap α x = x₁) (hx₂ : objMap β x = x₂) {a : (P.homSpace x x).Obj}
    (e₁ : hoCat.homMk (objMap (homSpaceMapOfEq α hx₁ hx₁) a) = 𝟙 _)
    (e₂ : hoCat.homMk (objMap (homSpaceMapOfEq β hx₂ hx₂) a) = 𝟙 _) :
    IsEquivalentObj (P.homSpace x x) a (P.idHom x) := by
  subst hx₁ hx₂
  have := h.isEquivalence
  refine isEquivalentObj_of_homMk_eq_of_pair h (Eq.trans ?_ (hoCat.homMk_idHom x).symm)
  refine (Functor.prod' (hoCat.map α) (hoCat.map β)).map_injective (Prod.ext ?_ ?_)
  · exact (hoCat.map_map_homMk α a).trans (e₁.trans ((hoCat.map α).map_id _).symm)
  · exact (hoCat.map_map_homMk β a).trans (e₂.trans ((hoCat.map β).map_id _).symm)

/-- Arrows of witnesses whose images, between named ends, are given arrows give commuting squares
with invertible arrows that serve all of them. -/
theorem exists_squares_of_images (hA : IsCompleteNFoldSegal A) (α : P ⟶ A) {T : Type*}
    {S : T → T → Type*} (F : T → A.Obj)
    (Fm : ∀ {τ τ' : T}, S τ τ' → (A.homSpace (F τ) (F τ')).Obj) (t : T → P.Obj)
    (ht : ∀ τ, objMap α (t τ) = F τ)
    (u : ∀ {τ τ' : T}, S τ τ' → (P.homSpace (t τ) (t τ')).Obj)
    (hu : ∀ {τ τ' : T} (s : S τ τ'),
      IsEquivalentObj _ (objMap (homSpaceMapOfEq α (ht τ) (ht τ')) (u s)) (Fm s)) :
    ∃ a : ∀ τ, (A.homSpace (objMap α (t τ)) (F τ)).Obj,
      (∀ τ, IsInvertibleArrow A (a τ)) ∧
        ∀ {τ τ' : T} (s : S τ τ'),
          IsCommutingSquare A (objMap (homSpaceMap α (t τ) (t τ')) (u s)) (a τ') (a τ) (Fm s) := by
  obtain rfl : (fun τ => objMap α (t τ)) = F := funext ht
  exact ⟨fun τ => A.idHom _, fun τ => Bridge.isInvertibleArrow_idHom hA _,
    fun s => Bridge.isCommutingSquare_idHom hA (hu s)⟩

end Pair

variable {P A B C : NUpleSimplicialSpace.{v} (n + 1)} (α : P ⟶ A) (β : P ⟶ B) (γ : P ⟶ C)

/-- Arrows between witnesses `v` with given images, moved to witnesses `t` with the same first
two images: they respect composites and identities and have the given images up to invertible
arrows that serve all of them. -/
theorem exists_functorial_lift (h : IsPairSpan α β) (hC : IsCompleteNFoldSegal C) {T : Type*}
    {S : T → T → Type*}
    (F : T → A.Obj × B.Obj × C.Obj)
    (Fm : ∀ {τ τ' : T}, S τ τ' → (A.homSpace (F τ).1 (F τ').1).Obj ×
      (B.homSpace (F τ).2.1 (F τ').2.1).Obj × (C.homSpace (F τ).2.2 (F τ').2.2).Obj)
    (v : T → P.Obj) (hv₁ : ∀ τ, objMap α (v τ) = (F τ).1)
    (hv₂ : ∀ τ, objMap β (v τ) = (F τ).2.1) (hv₃ : ∀ τ, objMap γ (v τ) = (F τ).2.2)
    (hl : ∀ {τ τ' : T} (s : S τ τ'), ∃ l : (P.homSpace (v τ) (v τ')).Obj,
      IsEquivalentObj _ (objMap (homSpaceMapOfEq α (hv₁ τ) (hv₁ τ')) l) (Fm s).1 ∧
        IsEquivalentObj _ (objMap (homSpaceMapOfEq β (hv₂ τ) (hv₂ τ')) l) (Fm s).2.1 ∧
          IsEquivalentObj _ (objMap (homSpaceMapOfEq γ (hv₃ τ) (hv₃ τ')) l) (Fm s).2.2)
    (t : T → P.Obj) (ht₁ : ∀ τ, objMap α (t τ) = (F τ).1)
    (ht₂ : ∀ τ, objMap β (t τ) = (F τ).2.1) :
    ∃ u : ∀ {τ τ' : T}, S τ τ' → (P.homSpace (t τ) (t τ')).Obj,
      (∃ (a : ∀ τ, (A.homSpace (objMap α (t τ)) (F τ).1).Obj)
        (b : ∀ τ, (B.homSpace (objMap β (t τ)) (F τ).2.1).Obj)
        (c : ∀ τ, (C.homSpace (objMap γ (t τ)) (F τ).2.2).Obj),
        (∀ τ, IsInvertibleArrow A (a τ) ∧ IsInvertibleArrow B (b τ) ∧ IsInvertibleArrow C (c τ)) ∧
          ∀ {τ τ' : T} (s : S τ τ'),
            IsCommutingSquare A (objMap (homSpaceMap α (t τ) (t τ')) (u s)) (a τ') (a τ)
                (Fm s).1 ∧
              IsCommutingSquare B (objMap (homSpaceMap β (t τ) (t τ')) (u s)) (b τ') (b τ)
                  (Fm s).2.1 ∧
                IsCommutingSquare C (objMap (homSpaceMap γ (t τ) (t τ')) (u s)) (c τ') (c τ)
                  (Fm s).2.2) ∧
      (∀ {τ τ' τ'' : T} (s : S τ τ') (s' : S τ' τ'') (s'' : S τ τ''),
        hoCat.homMk (Fm s).1 ≫ hoCat.homMk (Fm s').1 = hoCat.homMk (Fm s'').1 →
        hoCat.homMk (Fm s).2.1 ≫ hoCat.homMk (Fm s').2.1 = hoCat.homMk (Fm s'').2.1 →
          IsCompositeArrow P (u s) (u s') (u s'')) ∧
      ∀ {τ : T} (s : S τ τ), hoCat.homMk (Fm s).1 = 𝟙 _ → hoCat.homMk (Fm s).2.1 = 𝟙 _ →
        IsEquivalentObj _ (u s) (P.idHom (t τ)) := by
  obtain rfl : (fun τ => (objMap α (v τ), objMap β (v τ), objMap γ (v τ))) = F :=
    funext fun τ => Prod.ext (hv₁ τ) (Prod.ext (hv₂ τ) (hv₃ τ))
  have := h.isEquivalence
  have hA := h.fst_complete
  have hB := h.snd_complete
  let z : ∀ τ, hoCat.mk (t τ) ≅ hoCat.mk (v τ) := fun τ =>
    (Functor.prod' (hoCat.map α) (hoCat.map β)).preimageIso
      ((eqToIso (congrArg hoCat.mk (ht₁ τ))).prod (eqToIso (congrArg hoCat.mk (ht₂ τ))))
  choose l hl₁ hl₂ hl₃ using @hl
  have hu : ∀ {τ τ' : T} (s : S τ τ'), ∃ u : (P.homSpace (t τ) (t τ')).Obj,
      hoCat.homMk u = (z τ).hom ≫ hoCat.homMk (l s) ≫ (z τ').inv :=
    fun s => hoCat.exists_homMk_eq h.segal.isSegalSpace_zeroSlice _
  choose u hu using @hu
  choose a ha ha' using fun τ => exists_isInvertibleArrow hA ((hoCat.map α).mapIso (z τ))
  choose b hb hb' using fun τ => exists_isInvertibleArrow hB ((hoCat.map β).mapIso (z τ))
  choose c hc hc' using fun τ => exists_isInvertibleArrow hC ((hoCat.map γ).mapIso (z τ))
  have mα : ∀ {τ τ' : T} (s : S τ τ'), (hoCat.map α).map (hoCat.homMk (l s)) =
      hoCat.homMk (Fm s).1 := fun s =>
    (hoCat.map_map_homMk α _).trans (hoCat.homMk_eq_of_isEquivalentObj (hl₁ s))
  have mβ : ∀ {τ τ' : T} (s : S τ τ'), (hoCat.map β).map (hoCat.homMk (l s)) =
      hoCat.homMk (Fm s).2.1 := fun s =>
    (hoCat.map_map_homMk β _).trans (hoCat.homMk_eq_of_isEquivalentObj (hl₂ s))
  have mγ : ∀ {τ τ' : T} (s : S τ τ'), (hoCat.map γ).map (hoCat.homMk (l s)) =
      hoCat.homMk (Fm s).2.2 := fun s =>
    (hoCat.map_map_homMk γ _).trans (hoCat.homMk_eq_of_isEquivalentObj (hl₃ s))
  have key : ∀ {D : NUpleSimplicialSpace.{v} (n + 1)} (φ : P ⟶ D) {τ τ' : T} (s : S τ τ'),
      (hoCat.map φ).map (hoCat.homMk (u s)) ≫ ((hoCat.map φ).mapIso (z τ')).hom =
        ((hoCat.map φ).mapIso (z τ)).hom ≫ (hoCat.map φ).map (hoCat.homMk (l s)) := by
    intro D φ τ τ' s
    rw [Functor.mapIso_hom, Functor.mapIso_hom, ← Functor.map_comp, ← Functor.map_comp, hu]
    simp
  refine ⟨@u, ⟨a, b, c, fun τ => ⟨ha τ, hb τ, hc τ⟩, fun {τ τ'} s => ⟨?_, ?_, ?_⟩⟩,
    fun {τ τ' τ''} s s' s'' e₁ e₂ => ?_, fun {τ} s e₁ e₂ => ?_⟩
  · exact isCommutingSquare_of_homMk_comp_eq hA
      ((congrArg₂ (fun p q => p ≫ q) (hoCat.map_map_homMk α (u s)).symm (ha' τ')).trans
        ((key α s).trans (congrArg₂ (fun p q => p ≫ q) (ha' τ).symm (mα s))))
  · exact isCommutingSquare_of_homMk_comp_eq hB
      ((congrArg₂ (fun p q => p ≫ q) (hoCat.map_map_homMk β (u s)).symm (hb' τ')).trans
        ((key β s).trans (congrArg₂ (fun p q => p ≫ q) (hb' τ).symm (mβ s))))
  · exact isCommutingSquare_of_homMk_comp_eq hC
      ((congrArg₂ (fun p q => p ≫ q) (hoCat.map_map_homMk γ (u s)).symm (hc' τ')).trans
        ((key γ s).trans (congrArg₂ (fun p q => p ≫ q) (hc' τ).symm (mγ s))))
  · have e : hoCat.homMk (l s) ≫ hoCat.homMk (l s') = hoCat.homMk (l s'') := by
      refine (Functor.prod' (hoCat.map α) (hoCat.map β)).map_injective (Prod.ext ?_ ?_)
      · exact ((hoCat.map α).map_comp _ _).trans
          ((congrArg₂ (fun p q => p ≫ q) (mα s) (mα s')).trans (e₁.trans (mα s'').symm))
      · exact ((hoCat.map β).map_comp _ _).trans
          ((congrArg₂ (fun p q => p ≫ q) (mβ s) (mβ s')).trans (e₂.trans (mβ s'').symm))
    refine isCompositeArrow_of_homMk_comp_eq h.segal
      (isEquivalentObj_of_homMk_eq_of_pair h) ?_
    simp only [hu, Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% e]
  · have e : hoCat.homMk (l s) = 𝟙 _ := by
      refine (Functor.prod' (hoCat.map α) (hoCat.map β)).map_injective (Prod.ext ?_ ?_)
      · exact (mα s).trans (e₁.trans ((hoCat.map α).map_id _).symm)
      · exact (mβ s).trans (e₂.trans ((hoCat.map β).map_id _).symm)
    refine isEquivalentObj_of_homMk_eq_of_pair h ?_
    rw [hu, e, hoCat.homMk_idHom]
    simp

/-- The spaces of arrows between two objects of a pair span, read between named ends, form a
pair span. -/
theorem isPairSpan_homSpaceMapOfEq {α : P ⟶ A} {β : P ⟶ B} (h : IsPairSpan α β) {t t' : P.Obj}
    {x x' : A.Obj} {y y' : B.Obj} (hx : objMap α t = x) (hx' : objMap α t' = x')
    (hy : objMap β t = y) (hy' : objMap β t' = y') :
    IsPairSpan (homSpaceMapOfEq α hx hx') (homSpaceMapOfEq β hy hy') := by
  subst hx hx' hy hy'
  exact h.homSpace t t'

end BraidedDualizability.TensModel

end
