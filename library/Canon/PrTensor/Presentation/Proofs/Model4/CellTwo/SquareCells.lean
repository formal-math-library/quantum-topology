import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.SquareStrings
import Canon.PrTensor.Presentation.Proofs.Model4.Colour.PlaneCells
import Canon.PrTensor.Presentation.Proofs.Model4.Conjugate.GridEquivalence
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.RelativeString

/-!
# Strings of squares on one colour from morphisms of planes with prescribed sides

An equivalence of planes that is the identity on the four sides gives an invertible string that is
degenerate there. A string of length one between two squares that is degenerate on the sides is,
up to a morphism fixing the ends, that of a morphism of planes, and the morphisms fixing the ends
between two such strings are the icons that restrict to identities on the sides. So the
exhaustion of cells on squares reduces to planes.

## Main results

* `BraidedDualizability.BrTensModel.exists_invertibleString_square`: invertible strings from
  equivalences of planes;
* `BraidedDualizability.BrTensModel.exists_iso_homString_square`: strings are those of morphisms
  of planes;
* `BraidedDualizability.BrTensModel.bijective_homStringMap_square`: morphisms fixing the ends.
-/

noncomputable section

open CategoryTheory Simplicial Opposite

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel GridDiagram GridCondition

universe v u

variable {k : Type u} [Field k]

namespace GridHom

variable {P Q P' Q' : Type} [Preorder P] [Preorder Q] [Preorder P'] [Preorder Q']

/-- A morphism of planes that restricts to an identity gives a morphism of grids that does. -/
theorem heq_pullback_ofPlaneHom_id {A B : Plane k P Q} {S : Plane k P' Q'} (F : PlaneHom A B)
    (f : P' →o P) (e : Q' →o Q) (hA : A.restrict f e = S) (hB : B.restrict f e = S)
    (h : HEq (F.restrict f e) (PlaneHom.id S)) :
    HEq ((ofPlaneHom F).pullback (ColourMap.id 1) f e) (GridHom.id (GridData.ofPlane S)) := by
  refine (pullback_ofPlaneHom F f e).trans ?_
  have key : ∀ {A' B' : Plane k P' Q'} (G : PlaneHom A' B'), A' = S → B' = S →
      HEq G (PlaneHom.id S) → HEq (ofPlaneHom G) (GridHom.id (GridData.ofPlane S)) := by
    rintro _ _ G rfl rfl hG
    rw [eq_of_heq hG, ofPlaneHom_id]
  exact key _ hA hB h

end GridHom

variable {A B : Plane k (Fin 2) (Fin 2)}

section Three

variable {hA : A.IsMorita} {hB : B.IsMorita}
  {a : Fin 2 → Plane k (Fin 1) (Fin 2)} {ha : ∀ i, (a i).IsMorita}
  {c : Fin 2 → Plane k (Fin 2) (Fin 1)} {hc : ∀ i, (c i).IsMorita}
  (aA : ∀ i, A.restrict (SimplexCategory.δ (n := 0) i).toOrderHom OrderHom.id = a i)
  (aB : ∀ i, B.restrict (SimplexCategory.δ (n := 0) i).toOrderHom OrderHom.id = a i)
  (cA : ∀ i, A.restrict OrderHom.id (SimplexCategory.δ (n := 0) i).toOrderHom = c i)
  (cB : ∀ i, B.restrict OrderHom.id (SimplexCategory.δ (n := 0) i).toOrderHom = c i)

include aA aB cA cB in
/-- A string of length one between two squares degenerate on the four sides is, up to a morphism
fixing the ends, that of one of a family of morphisms of planes, as soon as every morphism of
planes that is the identity on the sides is, up to an icon that is the identity there, one of the
family. -/
theorem exists_iso_homString_square {T : Type v} (F : T → PlaneHom A B)
    (hFP : ∀ t i, HEq ((F t).restrict (SimplexCategory.δ (n := 0) i).toOrderHom OrderHom.id)
      (PlaneHom.id (a i)))
    (hFQ : ∀ t i, HEq ((F t).restrict OrderHom.id (SimplexCategory.δ (n := 0) i).toOrderHom)
      (PlaneHom.id (c i)))
    (hfull : ∀ H : PlaneHom A B,
      (∀ i, HEq (H.restrict (SimplexCategory.δ (n := 0) i).toOrderHom OrderHom.id)
        (PlaneHom.id (a i))) →
      (∀ i, HEq (H.restrict OrderHom.id (SimplexCategory.δ (n := 0) i).toOrderHom)
        (PlaneHom.id (c i))) →
      ∃ (t : T) (u : H ≅ F t),
        (∀ i, HEq
          ((PlaneHom.restrictFunctor (SimplexCategory.δ (n := 0) i).toOrderHom OrderHom.id).map
            u.hom)
          (𝟙 (H.restrict (SimplexCategory.δ (n := 0) i).toOrderHom OrderHom.id))) ∧
        ∀ i, HEq
          ((PlaneHom.restrictFunctor OrderHom.id (SimplexCategory.δ (n := 0) i).toOrderHom).map
            u.hom)
          (𝟙 (H.restrict OrderHom.id (SimplexCategory.δ (n := 0) i).toOrderHom)))
    (x : (moritaGrids k).cat 1 1 1 1)
    (h₁ : ((moritaGrids k).restrS 1 1 1 (SimplexCategory.δ 1)).obj x =
      planeObj (p := 1) (q := 1) A hA)
    (h₀ : ((moritaGrids k).restrS 1 1 1 (SimplexCategory.δ 0)).obj x =
      planeObj (p := 1) (q := 1) B hB)
    (hP : ∀ i, ((moritaGrids k).restrP 1 (SimplexCategory.δ i) 1 1).obj x =
      planeObj (p := 0) (q := 1) (a i) (ha i) 1)
    (hQ : ∀ i, ((moritaGrids k).restrQ 1 1 (SimplexCategory.δ i) 1).obj x =
      planeObj (p := 1) (q := 0) (c i) (hc i) 1) :
    ∃ (t : T) (e : x ≅ planeHomObj (p := 1) (q := 1) (F t) hA hB), FixesEnds e.hom := by
  have hv : x.1 = (![moritaGridCondition.ofPlane A hA, moritaGridCondition.ofPlane B hB] :
      Fin 2 → (moritaGridCondition k).Obj 1 (Fin 2) (Fin 2)) := funext <| Fin.forall_fin_two.2
      ⟨(heq_of_vertices_eq_constString (L := moritaGridCondition.ofPlane A hA)
          ((Functor.congr_obj (restrictStrings_id_eq (C := moritaGridCondition k)
            (SimplexCategory.δ 1 : ⦋0⦌ ⟶ ⦋1⦌).toOrderHom) x).symm.trans h₁)).1,
        (heq_of_vertices_eq_constString (L := moritaGridCondition.ofPlane B hB)
          ((Functor.congr_obj (restrictStrings_id_eq (C := moritaGridCondition k)
            (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌).toOrderHom) x).symm.trans h₀)).1⟩
  obtain ⟨s, rfl⟩ := exists_eq_mk hv
  let H : PlaneHom A B := (s.map (Fin.zero_le (1 : Fin 2))).hom (fullColour 1)
  obtain ⟨t, u, uP, uQ⟩ := hfull H
    (fun i ↦ heq_map_hom (hP i) (Fin.zero_le (1 : Fin 2)) (fullColour 1))
    (fun i ↦ heq_map_hom (hQ i) (Fin.zero_le (1 : Fin 2)) (fullColour 1))
  refine ⟨t, exists_iso_fixesEnds (C := moritaGridCondition k) (A := A) (B := B) rfl rfl
    (fun i ↦ (hP i).trans (restrP_planeHomObj_eq (p := 1) (q := 1) (F t) hA hB _ (ha i) (aA i)
      (aB i) (hFP t i)).symm)
    (fun i ↦ (hQ i).trans (restrQ_planeHomObj_eq (p := 1) (q := 1) (F t) hA hB _ (hc i) (cA i)
      (cB i) (hFQ t i)).symm)
    (Fin.forall_fin_two.2
      ⟨h₀.trans (restrS_planeHomObj_target (p := 1) (q := 1) (F t) hA hB).symm,
        h₁.trans (restrS_planeHomObj_source (p := 1) (q := 1) (F t) hA hB).symm⟩) u uP uQ⟩

/-- A morphism fixing the ends between the strings of two morphisms of squares is that of exactly
one icon, as soon as every icon that is invertible on degenerate boxes and the identity on the
sides is exactly one of a family of these. -/
theorem bijective_homStringMap_square {ι : Type v} {F F' : PlaneHom A B} (η : ι → (F ⟶ F'))
    (hη : ∀ t, PlaneHom.IsIsoDiag (η t)) (hinj : Function.Injective η)
    (hfix : ∀ t, FixesEnds (G := moritaGrids k)
      (planeIconHom (p := 1) (q := 1) hA hB (η t) (hη t)))
    (hfull : ∀ θ : F ⟶ F', PlaneHom.IsIsoDiag θ →
      (∀ i, HEq
        ((PlaneHom.restrictFunctor (SimplexCategory.δ (n := 0) i).toOrderHom OrderHom.id).map θ)
        (𝟙 (F.restrict (SimplexCategory.δ (n := 0) i).toOrderHom OrderHom.id))) →
      (∀ i, HEq
        ((PlaneHom.restrictFunctor OrderHom.id (SimplexCategory.δ (n := 0) i).toOrderHom).map θ)
        (𝟙 (F.restrict OrderHom.id (SimplexCategory.δ (n := 0) i).toOrderHom))) →
      ∃ t, η t = θ) :
    Function.Bijective fun t ↦ (⟨_, hfix t⟩ :
      { v : planeHomObj (p := 1) (q := 1) F hA hB ⟶ planeHomObj (p := 1) (q := 1) F' hA hB //
        FixesEnds (G := moritaGrids k) v }) := by
  refine ⟨fun t t' e ↦ hinj ?_, fun ⟨v, hv⟩ ↦ ?_⟩
  · have h := congrArg (fun w ↦ (w.app (Fin.zero_le (1 : Fin 2))).app (fullColour 1))
      (((moritaGridCondition k).stringIncl _).map_injective (congrArg Subtype.val e))
    exact (GridHom.ofPoint_app (F := GridHom.ofPlaneHom F) (G := GridHom.ofPlaneHom F')
      (η t)).symm.trans (h.trans (GridHom.ofPoint_app (F := GridHom.ofPlaneHom F)
        (G := GridHom.ofPlaneHom F') (η t')))
  · obtain ⟨⟨θ, hθ⟩, rfl, -⟩ := existsUnique_planeIconHom (p := 1) (q := 1) hA hB v
    have e := GridHom.ofPoint_app (F := GridHom.ofPlaneHom F) (G := GridHom.ofPlaneHom F') θ
    obtain ⟨t, rfl⟩ := hfull θ hθ
      (fun i ↦ (heq_of_eq (congrArg (PlaneHom.restrictFunctor _ _).map e).symm).trans
        (heq_id_side_of_fixesP hv.1 i))
      (fun i ↦ (heq_of_eq (congrArg (PlaneHom.restrictFunctor _ _).map e).symm).trans
        (heq_id_side_of_fixesQ hv.2.1 i))
    exact ⟨t, rfl⟩

end Three

/-- An equivalence from the plane of a string of length zero on a square to a square, the identity
on the four sides, is the edge of an invertible string to that square, degenerate on the sides. -/
theorem exists_invertibleString_square (x : (moritaGrids k).cat 1 1 1 0) (hB : B.IsMorita)
    {a : Fin 2 → Plane k (Fin 1) (Fin 2)} (ha : ∀ i, (a i).IsMorita)
    {c : Fin 2 → Plane k (Fin 2) (Fin 1)} (hc : ∀ i, (c i).IsMorita)
    (xP : ∀ i, ((moritaGrids k).restrP 1 (SimplexCategory.δ i) 1 0).obj x =
      planeObj (p := 0) (q := 1) (a i) (ha i))
    (xQ : ∀ i, ((moritaGrids k).restrQ 1 1 (SimplexCategory.δ i) 0).obj x =
      planeObj (p := 1) (q := 0) (c i) (hc i))
    (aB : ∀ i, B.restrict (SimplexCategory.δ (n := 0) i).toOrderHom OrderHom.id = a i)
    (cB : ∀ i, B.restrict OrderHom.id (SimplexCategory.δ (n := 0) i).toOrderHom = c i)
    (F : PlaneHom ((x.1 0).1.plane (fullColour 1)) B)
    (hF : ∀ p q g i j h, ((F.row p q g).app i j h).IsEquivalence)
    (hFP : ∀ i, HEq (F.restrict (SimplexCategory.δ (n := 0) i).toOrderHom OrderHom.id)
      (PlaneHom.id (a i)))
    (hFQ : ∀ i, HEq (F.restrict OrderHom.id (SimplexCategory.δ (n := 0) i).toOrderHom)
      (PlaneHom.id (c i))) :
    ∃ f : (moritaGrids k).cat 1 1 1 1,
      Universe.IsInvertibleString
          ((moritaGrids k).column (SegalGamma.mk 1) (op ⦋1⦌) (op ⦋1⦌)) f ∧
        ((moritaGrids k).restrS 1 1 1 (SimplexCategory.δ 1)).obj f = x ∧
        ((moritaGrids k).restrS 1 1 1 (SimplexCategory.δ 0)).obj f =
          planeObj (p := 1) (q := 1) B hB ∧
        (∀ i, ((moritaGrids k).restrP 1 (SimplexCategory.δ i) 1 1).obj f =
          planeObj (p := 0) (q := 1) (a i) (ha i) 1) ∧
        ∀ i, ((moritaGrids k).restrQ 1 1 (SimplexCategory.δ i) 1).obj f =
          planeObj (p := 1) (q := 0) (c i) (hc i) 1 := by
  let A : Plane k (Fin 2) (Fin 2) := (x.1 0).1.plane (fullColour 1)
  have hx : x.1 0 = moritaGridCondition.ofPlane A ((x.1 0).2.1.plane _) :=
    moritaGridCondition.eq_ofPlane (x.1 0)
  have aA : ∀ i, A.restrict (SimplexCategory.δ (n := 0) i).toOrderHom OrderHom.id = a i :=
    fun i ↦ congrArg (fun w : (moritaGrids k).cat 1 0 1 0 ↦ (w.1 0).1.plane (fullColour 1))
      (xP i)
  have cA : ∀ i, A.restrict OrderHom.id (SimplexCategory.δ (n := 0) i).toOrderHom = c i :=
    fun i ↦ congrArg (fun w : (moritaGrids k).cat 1 1 0 0 ↦ (w.1 0).1.plane (fullColour 1))
      (xQ i)
  obtain ⟨G, hG⟩ : ∃ G : GridHom (x.1 0).1 (GridData.ofPlane B),
      HEq G (GridHom.ofPlaneHom F) := by
    have key : ∀ {L : GridData k 1 (Fin 2) (Fin 2)}, L = GridData.ofPlane A →
        ∃ G : GridHom L (GridData.ofPlane B), HEq G (GridHom.ofPlaneHom F) := by
      rintro _ rfl
      exact ⟨_, HEq.rfl⟩
    exact key (congrArg Subtype.val hx)
  have equiv : ∀ {L L' : GridData k 1 (Fin 2) (Fin 2)} (E : GridHom L L'),
      L = GridData.ofPlane A → L' = GridData.ofPlane B → HEq E (GridHom.ofPlaneHom F) →
      ∀ S v w g i j h, (((E.hom S).row v w g).app i j h).IsEquivalence := by
    rintro _ _ E rfl rfl hE
    cases eq_of_heq hE
    exact GridHom.isEquivalence_box_of_fullColour (GridData.hasCanonicalUnits_ofPlane _)
      (GridData.hasCanonicalUnits_ofPlane _) _ hF
  obtain ⟨f, hinv, h₁, h₀, hside⟩ :=
    exists_relative_string (C := moritaGridCondition k) x (planeObj (p := 1) (q := 1) B hB) G
      (equiv _ (congrArg Subtype.val hx) rfl hG)
  have pull : ∀ {P' Q' : Type} [Preorder P'] [Preorder Q'] {S : Plane k P' Q'}
      (g : P' →o Fin 2) (e : Q' →o Fin 2), A.restrict g e = S → B.restrict g e = S →
      HEq (F.restrict g e) (PlaneHom.id S) →
      HEq (G.pullback (ColourMap.id 1) g e) (GridHom.id (GridData.ofPlane S)) := by
    intro P' Q' _ _ S g e hgA hgB h
    have key : ∀ {L : GridData k 1 (Fin 2) (Fin 2)} (E : GridHom L (GridData.ofPlane B)),
        L = GridData.ofPlane A → HEq E (GridHom.ofPlaneHom F) →
        HEq (E.pullback (ColourMap.id 1) g e)
          ((GridHom.ofPlaneHom F).pullback (ColourMap.id 1) g e) := by
      rintro _ E rfl hE
      rw [eq_of_heq hE]
    exact (key G (congrArg Subtype.val hx) hG).trans
      (GridHom.heq_pullback_ofPlaneHom_id F g e hgA hgB h)
  simp only
    [← map_lengths (C := moritaGridCondition k) (SegalGamma.mk 1) (op ⦋1⦌) (op ⦋1⦌)]
    at hinv
  refine ⟨f, hinv, ?_, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · exact (Functor.congr_obj (restrictStrings_id_eq (C := moritaGridCondition k) _) f).trans h₁
  · exact (Functor.congr_obj (restrictStrings_id_eq (C := moritaGridCondition k) _) f).trans h₀
  · exact hside _ _ _ _ (xP i) (restrP_planeObj_eq hB 0 (SimplexCategory.δ i) (ha i) (aB i))
      (pull _ _ (aA i) (aB i) (hFP i))
  · exact hside _ _ _ _ (xQ i) (restrQ_planeObj_eq hB 0 (SimplexCategory.δ i) (hc i) (cB i))
      (pull _ _ (cA i) (cB i) (hFQ i))

end BraidedDualizability.BrTensModel

end
