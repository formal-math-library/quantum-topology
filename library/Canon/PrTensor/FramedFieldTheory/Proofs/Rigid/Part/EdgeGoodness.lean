/-
Goodness of arrows between arrows read on their edges.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.EdgeClass
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.PartValues

/-!
# Goodness read on edges

An arrow between arrows is, up to isomorphisms of its ends, any edge in its component. So it is
good as soon as each such edge is the 2-morphism of good cells.

* `BraidedDualizability.RigidField.exists_isGood_markedHom_of_edge`: the criterion.
-/

noncomputable section

universe v u

open CategoryTheory Simplicial Opposite Bicategory HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart CobordismGeneral.Algebras

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

/-- Morphisms of points with one arrow differ by identifications of their ends. -/
theorem exists_iso_conj_of_arrow_eq {Z : SimplicialObject SSet.{v}} {hZ : IsSegalSpace Z}
    {p q p' q' : HoPoint hZ} (a : p ⟶ q) (b : p' ⟶ q') (h : HoPoint.arrow a = HoPoint.arrow b) :
    ∃ (i : p ≅ p') (j : q' ≅ q), a = i.hom ≫ b ≫ j.hom := by
  obtain ⟨p⟩ := p
  obtain ⟨q⟩ := q
  obtain ⟨p'⟩ := p'
  obtain ⟨q'⟩ := q'
  obtain rfl : p = p' := congrArg Sigma.fst h
  obtain rfl : q = q' := congrArg (fun r => r.2.1) h
  obtain rfl := HoPoint.arrow_injective h
  exact ⟨Iso.refl _, Iso.refl _, by simp⟩

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {R : SubBrTens k} {x y : (A.obj (1 : ℕ)).Obj}
  {q : labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)) ⟶
    markedObj P.complete x}
  {r : labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)) ⟶
    markedObj P.complete y}

/-- An arrow between arrows is good when every edge in its component is a good 2-morphism. -/
theorem exists_isGood_markedHom_of_edge {g g' : ((A.obj (1 : ℕ)).homSpace x y).Obj}
    (e : (((A.obj (1 : ℕ)).homSpace x y).homSpace g g').Obj)
    (h : ∀ s : (((A.obj (1 : ℕ)).homSpace x y).zeroSlice _⦋1⦌) _⦋0⦌,
      SSet.π₀.mk s = SSet.π₀.mk (arrowVertex e) →
        ∃ (f f' : markedObj P.complete x ⟶ markedObj P.complete y) (μ : f ⟶ f')
          (π : r ⟶ q ≫ f) (σ : r ⟶ q ≫ f'),
          HoPoint.arrow μ =
              HoArrow.ofEdge (((pinHom (A.obj (1 : ℕ)) x y).app (op ⦋1⦌)).app (op ⦋0⦌) s) ∧
            IsGood P (markedComparison P.complete) R π σ (q ◁ μ)) :
    ∃ (π : r ⟶ q ≫ (markedHom P.complete x y).obj (hoCat.mk g))
      (σ : r ⟶ q ≫ (markedHom P.complete x y).obj (hoCat.mk g')),
      IsGood P (markedComparison P.complete) R π σ
        (q ◁ (markedHom P.complete x y).map
          (hoCat.homMk (X := (A.obj (1 : ℕ)).homSpace x y) e)) := by
  have hH : IsCompleteNFoldSegal ((A.obj (1 : ℕ)).homSpace x y) :=
    isCompleteNFoldSegal_homSpace P.complete x y
  let χ := (toPoints hH).map (hoCat.homMk e)
  obtain ⟨s, p, t, hs, ht, a, b, _, _, hes, hχ⟩ := FFT.exists_edge_between_isos χ
  have hse : SSet.π₀.mk s = SSet.π₀.mk (arrowVertex e) := hes.trans
    ((congrArg (fun c => (HoPoint.arrow c).edgeClass) (toPoints_map_homMk hH e)).trans
      (SSet.mapπ₀_mk _ _))
  obtain ⟨f, f', μ, π, σ, hμ, hG⟩ := h s hse
  let hpin := (isMarked_levelCells P.complete.1.1).isPinned.segal 1
  let Φ : HoPoint (isCompleteSegalSpace_zeroSlice hH).1 ⥤ HoPoint hpin :=
    HoPoint.map (pinHom (A.obj (1 : ℕ)) x y)
  let m : (⟨f.edge⟩ : HoPoint hpin) ⟶ ⟨f'.edge⟩ := μ
  have hm : HoPoint.arrow (Φ.map (HoPoint.edgeHom s hs ht)) = HoPoint.arrow m :=
    ((congrArg (fun w => HoArrow.map (pinHom (A.obj (1 : ℕ)) x y) w)
      (HoPoint.arrow_edgeHom s hs ht)).trans (HoArrow.map_ofEdge _ s)).trans hμ.symm
  obtain ⟨i, j, hij⟩ := exists_iso_conj_of_arrow_eq _ m hm
  let K := Φ.mapIso (asIso a) ≪≫ i
  let L := j ≪≫ Φ.mapIso (asIso b)
  let I : (markedHom P.complete x y).obj (hoCat.mk g) ≅ f :=
    ⟨K.hom, K.inv, K.hom_inv_id, K.inv_hom_id⟩
  let J : f' ≅ (markedHom P.complete x y).obj (hoCat.mk g') :=
    ⟨L.hom, L.inv, L.hom_inv_id, L.inv_hom_id⟩
  have hmap : (markedHom P.complete x y).map
      (hoCat.homMk (X := (A.obj (1 : ℕ)).homSpace x y) e) = I.hom ≫ μ ≫ J.hom := by
    have e' : Φ.map χ = K.hom ≫ m ≫ L.hom := by
      rw [hχ, Φ.map_comp, Φ.map_comp, hij]
      simp [K, L]
    exact e'
  have hG' := hG.congrIso (Iso.refl _) (whiskerLeftIso q I.symm) (whiskerLeftIso q J)
  refine ⟨π ≫ q ◁ I.inv, σ ≫ q ◁ J.hom, ?_⟩
  rw [hmap]
  simpa [Bicategory.whiskerLeft_comp] using hG'

end BraidedDualizability.RigidField

end
