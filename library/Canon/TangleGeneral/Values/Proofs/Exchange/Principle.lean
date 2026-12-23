import Canon.CobordismGeneral.Values.Proofs.Exchange.Dictionary.CounitLifts
import Canon.CobordismGeneral.Values.Proofs.ExchangeMember.SCurves
import Canon.CobordismGeneral.Values.Proofs.Instances.ExchangeCorner

/-!
# The exchange principle for targets of tangles in three directions

The exchange of a handle between the values of two members, with invertible S-curves, read in a
trisimplicial space that is Segal in its three directions and complete in the last, with
adjointable 1-morphisms over an edge of the first direction and trivial fibrations at the ends of
the rows there.  The first direction may be a delooping direction: neither completeness nor a
monoidal structure is asked in it.  The conclusion is that the square of the second handle, with
the paths forgotten, carries the unit of an adjunction over its triangle.

## Main results

* `TangleGeneral.Values.isUnitSquare_of_rows`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Exchange
open CobordismGeneral.Values (IsCounitSquare)
open scoped Bicategory

noncomputable section

namespace TangleGeneral.Values

variable {W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{0}))}
  (hW : IsTripleSegal W) (hc : ∀ k a, IsCompleteSegalSpace ((W.obj k).obj a))
  (hrlp : ∀ j : Fin 2, (MorphismProperty.monomorphisms SSet.{0}).rlp
    ((W.obj (op ⦋1⦌) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op))
  {mark : Bool → Objects W}
  (D : WordSystem (isSegalFamily_chainFibre hW)
    (fun a b => edgeShape (mark a) (mark b))
    (fun a b c => pairShape hW (mark a) (mark b) (mark c))
    (fun a b c d => tripleShape hW (mark a) (mark b) (mark c)
      (mark d)))
  {x y : Bool} (hf : IsAlternating x y 1) (hh : IsAlternating y x 1)

include hc hrlp in
/-- **The exchange from the values of two members.** -/
theorem isUnitSquare_of_rows
    (hA : ∀ e, IsAdjointable (W.obj (op ⦋1⦌)) e)
    (M : PinnedRows (D.pair (hh.add hf rfl) hh (rfl : 2 + 1 = 3)) (D.word 1 hh)
      (D.word 3 ((hh.add hf rfl).add hh rfl)))
    (M' : PinnedRows (D.pair hh (hf.add hh rfl) (rfl : 1 + 2 = 3)) (D.word 1 hh)
      (D.word 3 ((hh.add hf rfl).add hh rfl)))
    (hwhole : SSet.π₀.mk M.whole = SSet.π₀.mk M'.whole)
    {u : D.empty x ⟶ D.loop hf hh} (hu : ∃ v₀, Nonempty (D.Zigzags hf hh u v₀))
    {u' : D.empty y ⟶ D.loop hh hf} (hu' : ∃ v₀, Nonempty (D.Zigzags hh hf u' v₀))
    {δ : D.word 1 hh ⟶ D.word 1 hh} (hδ : IsInvertible δ)
    (hi : Nonempty (M.before ≅ δ ≫ D.letterThenUnit hf hh u))
    (hr : Nonempty (M.after ≅ 𝟙 _)) (hidle : Nonempty (M.handleRow 1 ≅ 𝟙 _))
    {ε : D.word 1 hh ⟶ D.word 1 hh} (hε : IsInvertible ε)
    (hi' : Nonempty (M'.before ≅ ε ≫ D.unitThenLetter hh hf u'))
    (hr' : Nonempty (M'.after ≅ 𝟙 _)) (hidle' : Nonempty (M'.handleRow 0 ≅ 𝟙 _))
    {o : levelPoint ((chainFibre W).obj (edgeShape (mark y) (mark x))) 1}
    (ho : SSet.π₀.mk (imageAt (pinnedι _) (imageAt (pinnedMap ((chainFibre W).map
      (pairShape hW (mark y) (mark y) (mark x)).sndMap)) M.handle)) =
      SSet.π₀.mk (rowAt (SimplexCategory.σ (0 : Fin 1)) o))
    {o' : levelPoint ((chainFibre W).obj (edgeShape (mark y) (mark x))) 1}
    (ho' : SSet.π₀.mk (imageAt (pinnedι _) (imageAt (pinnedMap ((chainFibre W).map
      (pairShape hW (mark y) (mark x) (mark x)).fstMap)) M'.handle)) =
      SSet.π₀.mk (rowAt (SimplexCategory.σ (0 : Fin 1)) o'))
    (Δ₁ : HandleTriangle (pairShape hW (mark y) (mark y) (mark x))
      (pairShape hW (mark y) (mark y) (mark x)).sndMap
      (D.pair (IsAlternating.zero y) hh (rfl : 0 + 1 = 1)).pair 0 (imageAt (pinnedι _) M.handle)
      (imageAt (pinnedι _) M.first))
    (hcounit : IsCounitSquare (hW.row (op ⦋1⦌))
      (hW.column (op ⦋1⦌))
      (imageAt (chainForget (edgeShape (mark y) (mark y))) (imageAt ((chainFibre W).map
        (pairShape hW (mark y) (mark y) (mark x)).fstMap)
          (imageAt (pinnedι _) M.handle)))
      (mapPoint (chainForget (edgeShape (mark y) (mark y))) (mapPoint ((chainFibre W).map
        (pairShape hW (mark y) (mark y) (mark x)).fstMap)
          Δ₁.triangle)))
    (Δ₂ : HandleTriangle (pairShape hW (mark y) (mark x) (mark x))
      (pairShape hW (mark y) (mark x) (mark x)).fstMap
      (D.pair hh (IsAlternating.zero x) (rfl : 1 + 0 = 1)).pair 1 (imageAt (pinnedι _) M'.handle)
      (imageAt (pinnedι _) M'.first))
    :
    IsUnitSquare (hW.row (op ⦋1⦌)) (hW.column (op ⦋1⦌))
      (imageAt (chainForget (edgeShape (mark x) (mark x))) (imageAt ((chainFibre W).map
        (pairShape hW (mark y) (mark x) (mark x)).sndMap) (imageAt (pinnedι _) M'.handle)))
      (mapPoint (chainForget (edgeShape (mark x) (mark x))) (mapPoint ((chainFibre W).map
        (pairShape hW (mark y) (mark x) (mark x)).sndMap) Δ₂.triangle)) := by
  let Y := chainFibre W
  let hY := isSegalFamily_chainFibre hW
  let s := pairShape hW (mark y) (mark y) (mark x)
  let s' := pairShape hW (mark y) (mark x) (mark x)
  let w := D.pair (hh.add hf rfl) hh (rfl : 2 + 1 = 3)
  let w' := D.pair hh (hf.add hh rfl) (rfl : 1 + 2 = 3)
  obtain ⟨v₀, ⟨z⟩⟩ := hu
  obtain ⟨v₀', ⟨z'⟩⟩ := hu'
  obtain ⟨i⟩ := hi
  obtain ⟨i'⟩ := hi'
  obtain ⟨r⟩ := hr
  obtain ⟨r'⟩ := hr'
  obtain ⟨e⟩ := hidle
  obtain ⟨e'⟩ := hidle'
  obtain ⟨δ', ⟨dl⟩, ⟨dr⟩⟩ := id hδ
  obtain ⟨ε', ⟨el⟩, ⟨er⟩⟩ := id hε
  -- the two S-curves, with the triangles
  obtain ⟨L, t, t', hL, ht, ht', hlong, hv⟩ :=
    M.exists_sCurve_fst 0 hδ i _ Δ₁
  obtain ⟨L', t₁, t₁', hL', ht₁, ht₁', hlong', hv'⟩ :=
    M'.exists_sCurve_snd 1 hε i' _ Δ₂
  -- the counit
  let g := (imageHom hY s.fstMap w.fst_eq w.fst_eq).obj (M.handleRow 0)
  let g' := (imageHom hY s.fstMap w.fst_eq w.fst_eq).obj (M.handleRow 1)
  let v := (imageHom hY s.fstMap w.fst_eq
    (D.pair (IsAlternating.zero y) hh (rfl : 0 + 1 = 1)).fst_eq).obj t
  let f' := (imageHom hY s.fstMap (D.pair (IsAlternating.zero y) hh (rfl : 0 + 1 = 1)).fst_eq
    w.fst_eq).obj t'
  let LA := mapPoint (pinnedMap (Y.map s.fstMap)) L
  have hg : edgeSource _ (imageAt (pinnedMap (Y.map s.fstMap)) M.handle) = g.edge :=
    edgeSource_imageAt M.handle rfl _ w.fst_eq w.fst_eq
  have hg' : edgeTarget _ (imageAt (pinnedMap (Y.map s.fstMap)) M.handle) = g'.edge :=
    edgeTarget_imageAt M.handle rfl _ w.fst_eq w.fst_eq
  have edges : ∀ {a b : ShapeBicat hY s.shape} {A B : ShapeBicat hY (edgeShape (mark y) (mark y))}
      (ha : (shapeMap hY s.fstMap).obj a = A) (hb : (shapeMap hY s.fstMap).obj b = B) (l : a ⟶ b)
      {i k : Fin 3}, edgeOf _ L i k = l.edge →
      edgeOf _ LA i k = ((imageHom hY s.fstMap ha hb).obj l).edge :=
    fun ha hb l _ _ h => (IsPinned.mapPoint_edgeOf _ L _ _).symm.trans
      ((congrArg (mapPoint _) h).trans (edge_imageHom hY _ ha hb l).symm)
  obtain ⟨adj, hadj₀⟩ := exists_adjunction_of_pinnedTriangle hW hc hrlp hA
    (imageAt (pinnedMap (Y.map s.fstMap)) M.handle) LA hg hg'
    (hg.trans (edges _ _ _ hlong).symm) (f := f') (v := v) (edges _ _ t ht) (edges _ _ t' ht')
    ((imageHom hY s.fstMap w.fst_eq w.fst_eq).mapIso e ≪≫ imageHomId hY s.fstMap w.fst_eq) (by
      rw [imageAt_pinnedι_map]
      exact Eq.mp (congrArg (IsCounitSquare _ _ _) (congrArg (mapPoint (chainForget _))
        (((congrArg (mapPoint (Y.map s.fstMap)) hL).symm.trans
          (imageAt_pinnedι_map s.fstMap L).symm)))) hcounit)
  -- the right adjoint and the corner
  let k := (imageHom hY s'.sndMap w'.snd_eq w'.snd_eq).obj (M'.handleRow 0)
  let k' := (imageHom hY s'.sndMap w'.snd_eq w'.snd_eq).obj (M'.handleRow 1)
  let v' := (imageHom hY s'.sndMap w'.snd_eq
    (D.pair hh (IsAlternating.zero x) (rfl : 1 + 0 = 1)).snd_eq).obj t₁
  let a' := (imageHom hY s'.sndMap (D.pair hh (IsAlternating.zero x) (rfl : 1 + 0 = 1)).snd_eq
    w'.snd_eq).obj t₁'
  have hk : edgeSource _ (imageAt (pinnedMap (Y.map s'.sndMap)) M'.handle) = k.edge :=
    edgeSource_imageAt M'.handle rfl _ w'.snd_eq w'.snd_eq
  have hk' : edgeTarget _ (imageAt (pinnedMap (Y.map s'.sndMap)) M'.handle) = k'.edge :=
    edgeTarget_imageAt M'.handle rfl _ w'.snd_eq w'.snd_eq
  have edges' : ∀ {a b : ShapeBicat hY s'.shape} {A B : ShapeBicat hY (edgeShape (mark x) (mark x))}
      (ha : (shapeMap hY s'.sndMap).obj a = A) (hb : (shapeMap hY s'.sndMap).obj b = B) (l : a ⟶ b)
      {i k : Fin 3}, edgeOf _ L' i k = l.edge →
      edgeOf _ (mapPoint (pinnedMap (Y.map s'.sndMap)) L') i k =
        ((imageHom hY s'.sndMap ha hb).obj l).edge :=
    fun ha hb l _ _ h => (IsPinned.mapPoint_edgeOf _ L' _ _).symm.trans
      ((congrArg (mapPoint _) h).trans (edge_imageHom hY _ ha hb l).symm)
  obtain ⟨a, ⟨adj'⟩⟩ :=
    CobordismGeneral.Values.exists_rightAdjoint_shape hW hc _ hA v'
  let e₀ : k ≅ 𝟙 (D.loop hf hh) :=
    (imageHom hY s'.sndMap w'.snd_eq w'.snd_eq).mapIso e' ≪≫ imageHomId hY s'.sndMap w'.snd_eq
  obtain ⟨e₁, hunit⟩ := exists_iso_isUnitSquare _ (mapPoint (pinnedMap (Y.map s'.sndMap)) L')
    hk hk' (hk'.trans (edges' _ _ _ hlong').symm) (f := v') (g := a') (edges' _ _ t₁ ht₁)
    (edges' _ _ t₁' ht₁') e₀
  obtain ⟨adj'', hadj''⟩ := D.exists_unit_eq_of_members hf hh u v u' v' z z' hv hv' adj adj' M M'
    hwhole dl.symm dr i r el.symm er i' r' hg hg' ho (j := 1)
    ⟨(imageHom hY s.sndMap w.snd_eq w.snd_eq).mapIso e ≪≫ imageHomId hY s.sndMap w.snd_eq⟩
    hadj₀ hk hk' ho' (j' := 0)
    ⟨(imageHom hY s'.fstMap w'.fst_eq w'.fst_eq).mapIso e' ≪≫ imageHomId hY s'.fstMap w'.fst_eq⟩
    e₀ e₁
  have h := (hunit adj'' hadj'').map (chainForget (edgeShape (mark x) (mark x)))
    (hW.row (op ⦋1⦌)) (hW.column (op ⦋1⦌))
  rw [imageAt_pinnedι_map] at h
  have hτL : mapPoint (pinnedι _) (mapPoint (pinnedMap (Y.map s'.sndMap)) L') =
      mapPoint (Y.map s'.sndMap) Δ₂.triangle :=
    (imageAt_pinnedι_map s'.sndMap L').trans (congrArg (mapPoint (Y.map s'.sndMap)) hL')
  rw [hτL] at h
  exact h

end TangleGeneral.Values
