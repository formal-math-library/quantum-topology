/-
Related pointings are the ends of a pointing over the interval.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PathMonodromy
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointedCategory

/-!
# Equal morphisms of pointed objects are joined by pointed paths

In a bisimplicial space with complete rows, an invertible cell between pinned edges which
carries one pointing to another is a path of pinned edges with a pointing in the power by the
interval whose ends are the two pointings. So equal morphisms of pointed objects are the ends
of a pointed path.

## Main results

* `BraidedDualizability.FFT.exists_pointing_of_path`
* `BraidedDualizability.FFT.exists_pointing_of_cellIso`
* `BraidedDualizability.FFT.exists_pointedPath_of_homMk_eq`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability.FFT

section HEq

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a b c a' b' c' : MarkedBicat h}

/-- Marked edges with the same edge and equal ends are equal. -/
theorem markedArr_heq {f : MarkedArr h a b} {f' : MarkedArr h a' b'} (ha : a = a') (hb : b = b')
    (e : f.edge = f'.edge) : HEq f f' := by
  subst ha hb
  cases f
  cases f'
  cases e
  rfl

/-- Morphisms of a homotopy category with the same arrow are equal. -/
theorem hom_heq_of_arrow_eq {Z : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z}
    {p q p' q' : HoPoint hZ} {f : p ⟶ q} {f' : p' ⟶ q'}
    (e : HoPoint.arrow f = HoPoint.arrow f') : HEq f f' := by
  obtain rfl : p = p' := congrArg HoPoint.mk (congrArg HoArrow.src e)
  obtain rfl : q = q' := congrArg HoPoint.mk (congrArg HoArrow.tgt e)
  exact heq_of_eq (HoPoint.arrow_injective e)

/-- Moving respects equalities of all the data. -/
theorem moveTo_heq {p : MarkedArr h a b} {q : MarkedArr h a c} {f g : MarkedArr h b c}
    {p' : MarkedArr h a' b'} {q' : MarkedArr h a' c'} {f' g' : MarkedArr h b' c'}
    {π : Pointing p q f} {π' : Pointing p' q' f'} {φ : f.point ⟶ g.point}
    {φ' : f'.point ⟶ g'.point} (ha : a = a') (hb : b = b') (hc : c = c') (hp : HEq p p')
    (hq : HEq q q') (hf : HEq f f') (hg : HEq g g') (hπ : HEq π π') (hφ : HEq φ φ') :
    HEq (moveTo π φ) (moveTo π' φ') := by
  subst ha hb hc
  cases hp; cases hq; cases hf; cases hg; cases hπ; cases hφ
  rfl

/-- A map equal to the identity keeps pointings. -/
theorem mapPointing_heq {F : MarkMap h h} (hF : F = markMapId h) {p : MarkedArr h a b}
    {q : MarkedArr h a c} {f : MarkedArr h b c} (π : Pointing p q f) :
    HEq (mapPointing F π) π := by
  subst hF
  exact heq_of_eq (mapPointing_markMapId π)

end HEq

variable {Y : SimplicialObject (SimplicialObject SSet.{u})}
  {hY : ∀ a, IsSegalSpace (Y.obj a)} {hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}
  {a b c : MarkedBicat (isMarked_pinned hY hc)} {p : MarkedArr (isMarked_pinned hY hc) a b}
  {q : MarkedArr (isMarked_pinned hY hc) a c} {g g' : MarkedArr (isMarked_pinned hY hc) b c}

/-- **A pointing moved along the cell of a path is the end of a pointing over the path.** -/
theorem exists_pointing_of_path (π : Pointing p q g) {φ : g.point ⟶ g'.point}
    (R : (Δ[1] : SSet.{u}) ⟶ ((pinned Y) _⦋1⦌) _⦋0⦌)
    (hR₀ : intervalVertex 0 ≫ R = SSet.const g.edge)
    (hφ : HoPoint.arrow φ = (pathArrow R).map (constMap ((pinned Y) _⦋1⦌))) :
    ∃ (k : MarkedArr (isMarked_pinned_powerSpace hY hc 1)
        ((constMarkMap hY hc 1).obj b) ((constMarkMap hY hc 1).obj c))
      (π' : Pointing ((constMarkMap hY hc 1).arr p) ((constMarkMap hY hc 1).arr q) k),
      k.edge = pathPoint R ∧
        HEq (mapPointing (evalMarkMap hY hc (SSet.stdSimplex.obj₀Equiv.symm 0)) π') π ∧
        HEq (mapPointing (evalMarkMap hY hc (SSet.stdSimplex.obj₀Equiv.symm 1)) π')
          (moveTo π φ) := by
  obtain ⟨k, hk, η, h₀, h₁⟩ := exists_cell_of_path g R hR₀
  have key : ∀ (i : Fin 2) (f : MarkedArr (isMarked_pinned hY hc) b c) (ψ : g.point ⟶ f.point),
      pathEnd R i = f.edge →
      HoPoint.arrow ((evalMarkMap hY hc (SSet.stdSimplex.obj₀Equiv.symm i)).cell η.hom) =
        HoPoint.arrow ψ →
      HEq (mapPointing (evalMarkMap hY hc (SSet.stdSimplex.obj₀Equiv.symm i))
        (moveTo (mapPointing (constMarkMap hY hc 1) π) η.hom)) (moveTo π ψ) := by
    intro i f ψ hf hψ
    let E := evalMarkMap hY hc (SSet.stdSimplex.obj₀Equiv.symm i : (Δ[1] : SSet.{u}) _⦋0⦌)
    have hid : markMapComp (constMarkMap hY hc 1) E = markMapId _ := markMapComp_const_eval hY hc _
    have hobj : ∀ x, E.obj ((constMarkMap hY hc 1).obj x) = x := fun x =>
      congrArg (fun F : MarkMap (isMarked_pinned hY hc) (isMarked_pinned hY hc) => F.obj x) hid
    have harr : ∀ {x y : MarkedBicat (isMarked_pinned hY hc)}
        (t : MarkedArr (isMarked_pinned hY hc) x y),
        HEq (E.arr ((constMarkMap hY hc 1).arr t)) t := fun {x y} t =>
      markedArr_heq (hobj x) (hobj y) (congrArg
        (fun F : MarkMap (isMarked_pinned hY hc) (isMarked_pinned hY hc) =>
          mapPoint F.space t.edge) hid |>.trans rfl)
    have hk' : HEq (E.arr k) f := markedArr_heq (hobj b) (hobj c)
      ((congrArg (mapPoint E.space) hk).trans ((mapPoint_powerEval_pathPoint R i).trans hf))
    rw [mapPointing_moveTo]
    refine moveTo_heq (hobj a) (hobj b) (hobj c) (harr p) (harr q) (harr g) hk' ?_
      (hom_heq_of_arrow_eq hψ)
    exact (heq_of_eq (mapPointing_markMapComp _ _ π)).symm.trans (mapPointing_heq hid π)
  refine ⟨k, moveTo (mapPointing (constMarkMap hY hc 1) π) η.hom, hk, ?_, ?_⟩
  · refine (key 0 g (𝟙 _) ?_ ?_).trans (heq_of_eq (moveTo_id π))
    · exact (congrArg SSet.yonedaEquiv hR₀).trans (SSet.yonedaEquiv_const _)
    · rw [h₀, HoPoint.arrow_id]
  · refine key 1 g' φ ?_ (h₁.trans hφ.symm)
    exact ((constMap_app_zero_apply _ _).symm.trans (congrArg HoArrow.tgt hφ).symm)

variable (hcomp : ∀ a, IsCompleteSegalSpace (Y.obj a))
include hcomp

/-- **An invertible cell carrying a pointing is a pointed path.** -/
theorem exists_pointing_of_cellIso (π : Pointing p q g) (θ : g.point ≅ g'.point) :
    ∃ (R : (Δ[1] : SSet.{u}) ⟶ ((pinned Y) _⦋1⦌) _⦋0⦌)
      (k : MarkedArr (isMarked_pinned_powerSpace hY hc 1)
        ((constMarkMap hY hc 1).obj b) ((constMarkMap hY hc 1).obj c))
      (π' : Pointing ((constMarkMap hY hc 1).arr p) ((constMarkMap hY hc 1).arr q) k),
      intervalVertex 0 ≫ R = SSet.const g.edge ∧ intervalVertex 1 ≫ R = SSet.const g'.edge ∧
        k.edge = pathPoint R ∧
        HEq (mapPointing (evalMarkMap hY hc (SSet.stdSimplex.obj₀Equiv.symm 0)) π') π ∧
        HEq (mapPointing (evalMarkMap hY hc (SSet.stdSimplex.obj₀Equiv.symm 1)) π')
          (moveTo π θ.hom) := by
  obtain ⟨R, hR₀, hR₁, hR⟩ := exists_path_of_cellIso (hY := hY) (hc := hc) hcomp θ
  obtain ⟨k, π', hk, h₀, h₁⟩ := exists_pointing_of_path π (φ := θ.hom) R hR₀ hR
  exact ⟨R, k, π', hR₀, hR₁, hk, h₀, h₁⟩

/-- **Equal morphisms of pointed objects are the ends of a pointed path.** -/
theorem exists_pointedPath_of_homMk_eq {π : Pointing p q g} {π₁ : Pointing p q g'}
    (e : PointedObj.homMk (P := ⟨b, p⟩) (Q := ⟨c, q⟩) g π =
      PointedObj.homMk (P := ⟨b, p⟩) (Q := ⟨c, q⟩) g' π₁) :
    ∃ (R : (Δ[1] : SSet.{u}) ⟶ ((pinned Y) _⦋1⦌) _⦋0⦌)
      (k : MarkedArr (isMarked_pinned_powerSpace hY hc 1)
        ((constMarkMap hY hc 1).obj b) ((constMarkMap hY hc 1).obj c))
      (π' : Pointing ((constMarkMap hY hc 1).arr p) ((constMarkMap hY hc 1).arr q) k),
      intervalVertex 0 ≫ R = SSet.const g.edge ∧ intervalVertex 1 ≫ R = SSet.const g'.edge ∧
        k.edge = pathPoint R ∧
        HEq (mapPointing (evalMarkMap hY hc (SSet.stdSimplex.obj₀Equiv.symm 0)) π') π ∧
        HEq (mapPointing (evalMarkMap hY hc (SSet.stdSimplex.obj₀Equiv.symm 1)) π') π₁ := by
  obtain ⟨θ, hθ⟩ := PointedObj.homMk_eq_homMk_iff.1 e
  exact hθ ▸ exists_pointing_of_cellIso hcomp π θ

end BraidedDualizability.FFT
