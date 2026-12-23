import Canon.TangleGeneral.Higher.Proofs.Pairs.FlatBirths
import Canon.TangleGeneral.Higher.Proofs.Pairs.MirroredBirths
import Canon.TangleGeneral.Higher.Proofs.Pairs.MirroredRegular

/-!
# Mirrored configurations of flat births are mirrored births

A family of flat birth members of the second chirality gives on the mirrored configuration, with a
constant mark, values in the bottom step over the two regular boxes and idle outer edges.  When
moreover the long boxes move to time one its readings in the plane are mirrored births.

## Main results

* `TangleGeneral.Higher.exists_isMirroredBirth_of_isFlatBirth`: **mirrored configurations of flat
  births.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Function HigherBord HigherTangle
open HigherCat hiding cellIndex
open HigherCat.Bridge (levelPoint levelMap)
open CobordismLow.DimensionTwo.DualPart (cellIndex)
open CobordismGeneral.Generation (cubeIndex cubePairIndex cubeFaces)
open CobordismGeneral.Values (mirrorRegion pairFace_mem_mirror)
open TangleGeneral.Generation (faceIntervals mirrorGrid spannedFace)
open TangleGeneral.Labels (LabelledSimplex pathStart baseMap)
open TangleGeneral.Continuous (constMark markedSub markedTangles markProj)
open TangleGeneral.Values (shape plane planeIndex planeCube cubeReading prefixFace
  prefixFace_mem_cubeFaces pairMap labelledFace reflectFace corepToRepresentable IsIdleEdge
  IsMirroredBirth mirrorLongValue)
open Canon (mapSpace)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {S : SSet.{0}} {p : Fin (n + 2)}

/-- The intervals of the mirrored configuration. -/
abbrev mirrorIntervals (j l : ℕ) : ∀ i, IntSimplex (cubePairIndex j i).len l :=
  faceIntervals (mirrorGrid j) (𝟙 (cubePairIndex j)) l

variable (E : MemberFamily k (n + 1) S)
  (hJ : ∀ {l m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) i,
    (mirrorIntervals (k + n) l i).spatial f =
      mirrorIntervals (k + n) m i)
  (hρ : E.IsPlacedOver (mirrorIntervals (k + n))
    ((shape (cubeFaces (k + n) mirrorRegion)).ι ≫ corepToRepresentable _))
  (v : Mark k (n + 1))
  {W : Local.Sub (markedTangles (baseMap 0 k (n + 1 + 1)) (Mark k (n + 1)))}
  (hW : ∀ {K : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (σ : LabelledSimplex (r := 0) (pathStart (markProj (baseMap 0 k (n + 2)) (Mark k (n + 1))))
      (fun i ↦ (K.unop i).len) L.unop.len)
    (J : ∀ i, IntSimplex (K.unop i).len L.unop.len) hJ hcut,
    W.Mem (K := K) (l := L) σ → W.Mem (K := K) (l := L)
      (σ.cutDown (k' := fun i ↦ (K.unop i).len) J hJ hcut))
  (hle : markedSub (filtrationCondition k (n + 1) 0) (baseMap 0 k (n + 1 + 1)) ≤ W)
  {Y : Local.Diagram (k + n + 2)} (f : W.toDiagram ⟶ Y)
  (C : (shape (cubeFaces (k + n) mirrorRegion)).toDiagram ⋙ tensorRight S ⟶ W.toDiagram)
  (hC : C ≫ W.ι = E.toTang hJ hρ ≫ constMark k (n + 1 + 1) v) (a : S _⦋0⦌)
  (ha : (E.member a).IsFlatBirth p (pairAxisProfile false fun _ ↦ 0))

include hC ha in
/-- Over the boxes with regular reflections the values are in the bottom step. -/
theorem exists_regular_of_isFlatBirth_mirror {α : ⦋1⦌ ⟶ ⦋3⦌} {β : ⦋1⦌ ⟶ ⦋2⦌}
    (h : labelledFace (pairMap α β) ∈ mirrorRegion)
    (hr : CobordismGeneral.Generation.IsRegularBoxFace
      (reflectFace 0 (labelledFace (pairMap α β)))) :
    ∃ r, ((C ≫ f).app (op ((planeIndex (k + n)).obj (cellIndex 1 1)))).app (op ⦋0⦌)
        (⟨prefixFace (k + n) (pairMap α β), prefixFace_mem_cubeFaces (k + n) h⟩, a) =
      ((Local.Sub.homOfLE hle ≫ f).app _).app (op ⦋0⦌) r := by
  obtain ⟨r, e⟩ := E.exists_regular_value hJ hρ v (𝟙 _) (L := op ⦋0⦌)
    (K := op ((planeIndex (k + n)).obj (cellIndex 1 1)))
    (⟨prefixFace (k + n) (pairMap α β), prefixFace_mem_cubeFaces (k + n) h⟩, a)
    (fun τ s hbox ↦ by
      obtain ⟨M', A, hA, hp, hf, hh, hpath⟩ :=
        ha.exists_aligned (contDiff_pairAxisProfile false contDiff_const) s
      obtain ⟨τ, rfl⟩ := hA τ
      rw [hpath] at hbox
      exact fun h0 ↦ slope_ne_zero_of_mirroredRegularBox hp hf hh
        (prefixFace (k + n) (pairMap α β)).unop
        ((Values.lastFace_prefixFace (k + n) (pairMap α β)).symm ▸ hr) hbox
        ((Member.slope_basis_eq_zero_iff hpath hA τ).1 h0))
  refine ⟨r, congrArg ((f.app _).app (op ⦋0⦌)) (Subtype.ext ?_)⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hC _) _) _).trans e

include hC hW ha in
/-- The outer edges of the values are idle. -/
theorem isIdleEdge_of_isFlatBirth_mirror {α : ⦋1⦌ ⟶ ⦋3⦌} {β : ⦋0⦌ ⟶ ⦋2⦌}
    (h : labelledFace (pairMap α β) ∈ mirrorRegion)
    (hαβ : ((∀ x, α.toOrderHom x ≠ 3) ∧ ∀ z, β.toOrderHom z = 0) ∨
      ((∀ x, α.toOrderHom x ≠ 0) ∧ ∀ z, β.toOrderHom z = 2)) :
    IsIdleEdge (Y := plane (k + n) Y)
      (((C ≫ f).app (op ((planeIndex (k + n)).obj (cellIndex 1 0)))).app (op ⦋0⦌)
        (⟨prefixFace (k + n) _, prefixFace_mem_cubeFaces (k + n) h⟩, a)) := by
  let y : levelPoint (NUpleSimplicialSpace.cells 1 (plane (k + n) W.toDiagram)) 1 :=
    (C.app (op ((planeIndex (k + n)).obj (cellIndex 1 0)))).app (op ⦋0⦌)
      (⟨prefixFace (k + n) _, prefixFace_mem_cubeFaces (k + n) h⟩, a)
  refine isIdleEdge_app f (e := y) (isIdleEdge_of_submersive W hW y ?_)
  have hμ : ContDiff ℝ ∞ (pairAxisProfile (l := 0) false fun _ ↦ 0) :=
    contDiff_pairAxisProfile false contDiff_const
  let I := faceIntervals (mirrorGrid (k + n)) (prefixFace (k + n) (pairMap α β)).unop 0
  obtain ⟨M', A, hA, hp, hf, hh, hpath⟩ := ha.exists_aligned hμ ⟨Pi.single 0 1, by simp⟩
  have hy : (y.1 : LabelledSimplex (pathStart (markProj (baseMap 0 k (n + 2)) (Mark k (n + 1))))
      (fun i ↦ ((planeIndex (k + n)).obj (cellIndex 1 0) i).len) 0).M = M'.sheet.carrier I := by
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hC
      (op ((planeIndex (k + n)).obj (cellIndex 1 0)))) (op ⦋0⦌))
      (show (((shape (cubeFaces (k + n) mirrorRegion)).toDiagram ⋙ tensorRight S).obj
        (op ((planeIndex (k + n)).obj (cellIndex 1 0)))) _⦋0⦌ from
        (⟨prefixFace (k + n) _, prefixFace_mem_cubeFaces (k + n) h⟩, a))
    refine (congrArg (fun σ : LabelledSimplex (r := 0)
      (pathStart (markProj (baseMap 0 k (n + 2)) (Mark k (n + 1))))
      (fun i ↦ ((planeIndex (k + n)).obj (cellIndex 1 0) i).len) 0 ↦ σ.M) e).trans ?_
    exact Set.ext fun x ↦ Member.mem_carrier_iff_basis hA hpath
      (Subtype.ext (funext fun i ↦ by
        obtain rfl : i = 0 := Fin.eq_zero i
        have h₁ := x.2.2.2
        rw [Fin.sum_univ_one] at h₁
        exact h₁.trans (Pi.single_eq_same (M := fun _ : Fin 1 ↦ ℝ) 0 1).symm))
  intro x hx
  have hsub := (isPairPlaced_mirrorGrid (prefixFace (k + n) (pairMap α β)).unop
    (prefixFace_mem_cubeFaces (k + n) h)).isSubmersiveOnAt_axis
    (notMem_span_mirrorGrid _ (hαβ.imp (forall_lastFace_prefixFace _ _)
      (forall_lastFace_prefixFace _ _))) hp hf hμ hh (hy ▸ hx)
  rwa [hy]

include hC hW hle ha in
/-- **The mirrored configuration of flat births at a parameter is a mirrored birth**,
when its long box moves to a member at time one. -/
theorem exists_isMirroredBirth_of_isFlatBirth
    (F : MemberFamily k (n + 1) (S ⊗ Δ[1] : SSet.{0}))
    (hJ' : ∀ {l m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) i,
      (longIntervals (k + n) l i).spatial f = longIntervals (k + n) m i)
    (hρ' : F.IsPlacedOver (longIntervals (k + n)) (𝟙 _))
    (H : representable.{0} (cubeIndex (k + n + 2)) ⋙ tensorRight (S ⊗ Δ[1]) ⟶ W.toDiagram)
    (hH : H ≫ W.ι = F.toTang hJ' hρ' ≫ constMark k (n + 1 + 1) v)
    (hstart : cellPathEnd (cubeIndex (k + n + 2)) SSet.ι₀ ≫ H =
      Functor.whiskerRight (mirrorLongValue (k + n)) (tensorRight S) ≫ C)
    (hend : (F.member ((SSet.ι₁ : S ⟶ S ⊗ Δ[1]).app (op ⦋0⦌) a)).IsFlatBirth p
      (pairAxisProfile false fun _ ↦ 1)) :
    ∃ w : (shape mirrorRegion).toDiagram ⟶ plane (k + n) Y,
      mapSpace.ofHom w =
          (cubeReading (k + n) (S := cubeFaces (k + n) mirrorRegion) le_rfl Y).app _
            ((Local.member _ Y S).app (op ⦋0⦌) (a, mapSpace.ofHom (C ≫ f))) ∧
        IsMirroredBirth w := by
  refine exists_isMirroredBirth (Local.Sub.homOfLE hle ≫ f) (C ≫ f) a (H ≫ f)
    (by rw [← Category.assoc, hstart, Category.assoc]) ?_
    (fun h ↦ exists_regular_of_isFlatBirth_mirror E hJ hρ v hle f C hC a ha h)
    (fun h ↦ isIdleEdge_of_isFlatBirth_mirror E hJ hρ v hW f C hC a ha h
      (Or.inl ⟨by decide, by decide⟩))
    (fun h ↦ isIdleEdge_of_isFlatBirth_mirror E hJ hρ v hW f C hC a ha h
      (Or.inr ⟨by decide, by decide⟩))
  obtain ⟨r, e⟩ := F.exists_regular_value hJ' hρ' v (𝟙 _) (L := op ⦋0⦌)
    (K := op ((planeIndex (k + n)).obj (cellIndex 1 1)))
    (ULift.up (planeCube (k + n)), (SSet.ι₁ : S ⟶ S ⊗ Δ[1]).app (op ⦋0⦌) a)
    (Member.slope_ne_zero_of_time_one_bases false fun s ↦ by
      obtain ⟨M', A, hA, hp, hf, hh, hpath⟩ :=
        hend.exists_aligned (contDiff_pairAxisProfile false contDiff_const) s
      exact ⟨M', A, hA, hpath, hp, hf, hh⟩)
  refine ⟨r, congrArg ((f.app _).app (op ⦋0⦌)) (Subtype.ext ?_)⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hH _) _) _).trans e

end TangleGeneral.Higher
