/-
Composition functors of complete fold Segal spaces on homotopy categories of spaces of arrows.
-/
import Canon.HigherCat.DwyerKan.Witnesses.SegalEquivalentObj
import Canon.HigherCat.HoCat.Witnesses.IsoEquivalent
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.HomSpaceProduct
import Canon.Lemmas.HigherCat.LoopingPath

/-!
# Composition functors on homotopy categories of spaces of arrows

For three objects of a complete (n+2)-fold Segal space, the functor that sends a composition
witness to the pair of its two sides is an equivalence of homotopy categories, so an inverse of
it followed by the long side composes arrows and arrows between arrows.

* `BraidedDualizability.Reading.isEquivalence_pairFunctor`: a levelwise weak equivalence to a
  product of complete spaces gives an equivalence to the product of homotopy categories.
* `BraidedDualizability.Reading.compFunctor`, `compFunctorIso`: composition.
-/

noncomputable section

universe v

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

namespace BraidedDualizability.Reading

section Pair

variable {n : ℕ} {U A B : NUpleSimplicialSpace.{v} (n + 1)} (hU : IsNFoldSegal U)
  (hA : IsCompleteNFoldSegal A) (hB : IsCompleteNFoldSegal B) (e : U ⟶ A ⊗ B)
  (he : ∀ k, IsWeakEquivalence (e.app k))

include hU hA hB he

/-- The two images of arrows between two objects, together, give a bijection of path
components. -/
theorem bijective_pair_mapπ₀ (t t' : U.Obj) :
    Function.Bijective (SSet.mapπ₀
      (lift ((homSpaceMap (e ≫ fst A B) t t').app (op (zeroIndex n)))
        ((homSpaceMap (e ≫ snd A B) t t').app (op (zeroIndex n))))) := by
  have kU : ∀ k, SSet.KanComplex (U.obj k) := hU.kanComplex_level
  have kAB : ∀ k, SSet.KanComplex ((A ⊗ B).obj k) := fun k =>
    have : SSet.KanComplex (A.obj k) := hA.1.kanComplex_level k
    have : SSet.KanComplex (B.obj k) := hB.1.kanComplex_level k
    kanComplex_tensor _ _
  have h₁ := isWeakEquivalence_homSpaceMapOfEq_app e (x := t) (x' := t') rfl rfl kU kAB he
    (op (zeroIndex n))
  rw [homSpaceMapOfEq_rfl] at h₁
  have : IsIso (lift ((homSpaceMap (fst A B) (objMap e t) (objMap e t')).app (op (zeroIndex n)))
      ((homSpaceMap (snd A B) (objMap e t) (objMap e t')).app (op (zeroIndex n)))) :=
    isIso_lift_homSpaceMap_app _ _ (isIso_lift_fst_snd_app A B) _ _ _
  have h := h₁.comp (isWeakEquivalence_of_isIso
    (lift ((homSpaceMap (fst A B) (objMap e t) (objMap e t')).app (op (zeroIndex n)))
      ((homSpaceMap (snd A B) (objMap e t) (objMap e t')).app (op (zeroIndex n)))))
  rw [comp_lift, ← NatTrans.comp_app, ← NatTrans.comp_app, ← homSpaceMap_comp,
    ← homSpaceMap_comp] at h
  exact IsWeakEquivalence.bijective_mapπ₀ h

/-- The functor to the product of homotopy categories is an equivalence. -/
theorem isEquivalence_pairFunctor :
    (Functor.prod' (hoCat.map (e ≫ fst A B)) (hoCat.map (e ≫ snd A B))).IsEquivalence where
  faithful := by
    refine ⟨fun {p q} f g h => ?_⟩
    obtain ⟨t, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨t', rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨u, rfl⟩ := hoCat.exists_homMk_eq hU.isSegalSpace_zeroSlice f
    obtain ⟨u', rfl⟩ := hoCat.exists_homMk_eq hU.isSegalSpace_zeroSlice g
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    simp only [Functor.prod'_map] at h₁ h₂
    rw [hoCat.map_map_homMk, hoCat.map_map_homMk] at h₁ h₂
    refine hoCat.homMk_congr (quot_mk_homSpace_eq_of_π₀_mk_eq hU ?_)
    refine (bijective_pair_mapπ₀ hU hA hB e he t t').1 ?_
    exact π₀_mk_prod_eq (π₀_mk_eq_of_homMk_eq hA h₁) (π₀_mk_eq_of_homMk_eq hB h₂)
  full := by
    refine ⟨fun {p q} f => ?_⟩
    obtain ⟨t, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨t', rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨a, ha⟩ := hoCat.exists_homMk_eq hA.1.isSegalSpace_zeroSlice
      (x := objMap (e ≫ fst A B) t) (y := objMap (e ≫ fst A B) t') f.1
    obtain ⟨b, hb⟩ := hoCat.exists_homMk_eq hB.1.isSegalSpace_zeroSlice
      (x := objMap (e ≫ snd A B) t) (y := objMap (e ≫ snd A B) t') f.2
    obtain ⟨c, hc⟩ := (bijective_pair_mapπ₀ hU hA hB e he t t').2
      (SSet.π₀.mk (X := (A.homSpace _ _).obj _ ⊗ (B.homSpace _ _).obj _) (a, b))
    obtain ⟨u, rfl⟩ := SSet.π₀.mk_surjective c
    rw [SSet.mapπ₀_mk] at hc
    refine ⟨hoCat.homMk u, Prod.ext ?_ ?_⟩
    · refine (hoCat.map_map_homMk (e ≫ fst A B) u).trans (Eq.trans ?_ ha)
      exact hoCat.homMk_congr (quot_mk_homSpace_eq_of_π₀_mk_eq hA.1
        (congrArg (SSet.mapπ₀ (fst _ _)) hc))
    · refine (hoCat.map_map_homMk (e ≫ snd A B) u).trans (Eq.trans ?_ hb)
      exact hoCat.homMk_congr (quot_mk_homSpace_eq_of_π₀_mk_eq hB.1
        (congrArg (SSet.mapπ₀ (snd _ _)) hc))
  essSurj := by
    refine ⟨fun p => ?_⟩
    obtain ⟨a, ha⟩ := hoCat.mk_bijective.2 p.1
    obtain ⟨b, hb⟩ := hoCat.mk_bijective.2 p.2
    obtain ⟨c, hc⟩ := (IsWeakEquivalence.bijective_mapπ₀ (he (op (zeroIndex (n + 1))))).2
      (SSet.π₀.mk (X := A.obj _ ⊗ B.obj _) (a, b))
    obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective c
    rw [SSet.mapπ₀_mk] at hc
    have h₁ : SSet.π₀.mk (objMap (e ≫ fst A B) t) = SSet.π₀.mk a :=
      congrArg (SSet.mapπ₀ (fst _ _)) hc
    have h₂ : SSet.π₀.mk (objMap (e ≫ snd A B) t) = SSet.π₀.mk b :=
      congrArg (SSet.mapπ₀ (snd _ _)) hc
    have := hA.1.kanComplex_level (op (zeroIndex (n + 1)))
    have := hB.1.kanComplex_level (op (zeroIndex (n + 1)))
    obtain ⟨ea⟩ := nonempty_edge_of_π₀_mk_eq _ h₁
    obtain ⟨eb⟩ := nonempty_edge_of_π₀_mk_eq _ h₂
    exact ⟨hoCat.mk t, ⟨((hoCat.nonempty_iso_of_edge ea).some ≪≫ eqToIso ha).prod
      ((hoCat.nonempty_iso_of_edge eb).some ≪≫ eqToIso hb)⟩⟩

end Pair

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 2)} (hX : IsCompleteNFoldSegal X)
  (x y z : X.Obj)

include hX in
/-- The two short edges of witnesses are a levelwise weak equivalence. -/
theorem isWeakEquivalence_compEdges (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((X.compEdges x y z).app K) := by
  let S := X.curry ⋙ (evaluation _ _).obj K
  have h : IsSegalSpace S := hX.1.1.isSegalSpace_curry_comp_evaluation K.unop
  let p : X.Obj → (S _⦋0⦌) _⦋0⦌ := fun o =>
    (X.map (toZero ((consFunctor (n + 1)).obj (⦋0⦌, K.unop))).op).app (op ⦋0⦌) o
  have := h.1 0
  have := h.1 1
  have := h.1 2
  have key : IsWeakEquivalence (lift (compSpace.first S (p x) (p y) (p z))
      (compSpace.second S (p x) (p y) (p z))) :=
    isWeakEquivalence_lift_hoPullback_map_δ S h.isHomotopyPullback_δ.isWeakEquivalence_lift _ _ _ _
  exact key

include hX in
/-- Sending a witness to its two sides is an equivalence of homotopy categories. -/
theorem isEquivalence_sidesFunctor :
    (Functor.prod' (hoCat.map (X.compFirst x y z))
      (hoCat.map (X.compSecond x y z))).IsEquivalence := by
  have h := isEquivalence_pairFunctor (hX.1.compSpace x y z) (isCompleteNFoldSegal_homSpace hX x y)
    (isCompleteNFoldSegal_homSpace hX y z) (X.compEdges x y z)
    (isWeakEquivalence_compEdges hX x y z)
  rw [compEdges, lift_fst, lift_snd] at h
  exact h

/-- The equivalence that sends a witness to its two sides. -/
def sidesEquivalence :
    hoCat (X.compSpace x y z) ≌ hoCat (X.homSpace x y) × hoCat (X.homSpace y z) :=
  have := isEquivalence_sidesFunctor hX x y z
  (Functor.prod' (hoCat.map (X.compFirst x y z)) (hoCat.map (X.compSecond x y z))).asEquivalence

/-- Composition of arrows, and of arrows between arrows, as a functor. -/
def compFunctor :
    hoCat (X.homSpace x y) × hoCat (X.homSpace y z) ⥤ hoCat (X.homSpace x z) :=
  (sidesEquivalence hX x y z).inverse ⋙ hoCat.map (X.compComposite x y z)

/-- Composing the two sides of a witness gives its long side, naturally. -/
def compFunctorIso :
    Functor.prod' (hoCat.map (X.compFirst x y z)) (hoCat.map (X.compSecond x y z)) ⋙
      compFunctor hX x y z ≅ hoCat.map (X.compComposite x y z) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (sidesEquivalence hX x y z).unitIso.symm _ ≪≫ Functor.leftUnitor _

end BraidedDualizability.Reading

end
