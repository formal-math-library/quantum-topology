import Canon.TangleGeneral.Higher.Proofs.Members.BasisMarks
import Canon.TangleGeneral.Higher.Proofs.Pairs.Births
import Canon.TangleGeneral.Higher.Proofs.Pairs.Flattened
import Canon.TangleGeneral.Higher.Proofs.Pairs.IdleBirths
import Canon.TangleGeneral.Higher.Proofs.Pairs.RegularMembers

/-!
# Configurations of flat births are births

A family of flat birth members gives on the configuration of a pair, with a constant mark, values
without critical points over the regular boxes and idle outer edges.  With long boxes which move to
time one, its readings in the plane are births, in whatever receives the class of its values.

## Main results

* `TangleGeneral.Higher.isPlacedOver_pairIntervals`: the configuration is placed.
* `TangleGeneral.Higher.exists_isBirth_of_isFlatBirth`: **configurations of flat births.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Function HigherBord HigherTangle
open HigherCat hiding cellIndex
open HigherCat.Bridge (levelPoint levelMap)
open CobordismLow.DimensionTwo.DualPart (cellIndex pairFace_mem)
open CobordismLow.Local (pairIndex pairRegion)
open CobordismGeneral.Generation (cubeIndex cubePairIndex cubeRegion cubeLong_le)
open TangleGeneral.Generation (pairIntervals spannedFace)
open TangleGeneral.Labels (LabelledSimplex pathStart baseMap)
open TangleGeneral.Continuous (constMark markedSub markedTangles markProj)
open TangleGeneral.Values (Faces shape shapeMap plane planeIndex planeCube cubeReading prefixFace
  prefixFace_mem_cubeFaces pairMap labelledFace corepToRepresentable IsIdleEdge IsBirth)
open Canon (mapSpace)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {S : SSet.{0}} {p : Fin (n + 2)}

/-- **Flat births with the profile of a pair are placed over its configuration**, and over any
faces of it. -/
theorem isPlacedOver_pairIntervals {T : Faces (cubePairIndex (k + n))}
    (hT : T ≤ cubeRegion (k + n)) (E : MemberFamily k (n + 1) S)
    (hE : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L),
      (E.member z).IsFlatBirth p (pairAxisProfile true fun _ ↦ 0)) :
    E.IsPlacedOver (pairIntervals (𝟙 (cubePairIndex (k + n))))
      ((shape T).ι ≫ corepToRepresentable _) :=
  fun x z ↦ (hE z).isPlaced_sheet (contDiff_pairAxisProfile true contDiff_const)
    (isPairPlaced_pairIntervals x.1.unop (hT x.2))

/-- The image of an idle edge is idle. -/
theorem isIdleEdge_app {Y Y' : Local.Diagram (k + n + 2)} (f : Y ⟶ Y')
    {e : levelPoint (NUpleSimplicialSpace.cells 1 (plane (k + n) Y)) 1} (h : IsIdleEdge e) :
    IsIdleEdge (Y := plane (k + n) Y')
      ((f.app (op ((planeIndex (k + n)).obj (cellIndex 1 0)))).app (op ⦋0⦌) e) := by
  obtain ⟨x, hx⟩ := h
  refine ⟨(f.app _).app (op ⦋0⦌) x, ?_⟩
  have h' := congrArg (SSet.mapπ₀ (f.app (op ((planeIndex (k + n)).obj (cellIndex 1 0))))) hx
  refine (SSet.mapπ₀_mk _ _).symm.trans
    (h'.trans ((SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk ?_)))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality _) (op ⦋0⦌)) x

variable (E : MemberFamily k (n + 1) S)
  (hJ : ∀ {l m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) i,
    (pairIntervals (𝟙 (cubePairIndex (k + n))) l i).spatial f =
      pairIntervals (𝟙 (cubePairIndex (k + n))) m i)
  (hρ : E.IsPlacedOver (pairIntervals (𝟙 (cubePairIndex (k + n))))
    ((shape (cubeRegion (k + n))).ι ≫ corepToRepresentable _))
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
  (C : (shape (cubeRegion (k + n))).toDiagram ⋙ tensorRight S ⟶ W.toDiagram)
  (hC : C ≫ W.ι = E.toTang hJ hρ ≫ constMark k (n + 1 + 1) v) (a : S _⦋0⦌)
  (ha : (E.member a).IsFlatBirth p (pairAxisProfile true fun _ ↦ 0))

variable {T : Faces (cubePairIndex (k + n))}
  (hρT : E.IsPlacedOver (pairIntervals (𝟙 (cubePairIndex (k + n))))
    ((shape T).ι ≫ corepToRepresentable _))
  (CT : (shape T).toDiagram ⋙ tensorRight S ⟶ W.toDiagram)
  (hCT : CT ≫ W.ι = E.toTang hJ hρT ≫ constMark k (n + 1 + 1) v)

include hCT ha in
/-- Over the regular boxes among any faces of the configuration the values are in the bottom
step. -/
theorem exists_regular_of_isFlatBirth {α : ⦋1⦌ ⟶ ⦋3⦌} {β : ⦋1⦌ ⟶ ⦋2⦌}
    (h : labelledFace (prefixFace (k + n) (pairMap α β)) ∈ T)
    (hr : CobordismGeneral.Generation.IsRegularBoxFace (labelledFace (pairMap α β))) :
    ∃ r, ((CT ≫ f).app (op ((planeIndex (k + n)).obj (cellIndex 1 1)))).app (op ⦋0⦌)
        (⟨prefixFace (k + n) (pairMap α β), h⟩, a) =
      ((Local.Sub.homOfLE hle ≫ f).app _).app (op ⦋0⦌) r := by
  obtain ⟨r, e⟩ := E.exists_regular_value hJ hρT v (𝟙 _) (L := op ⦋0⦌)
    (K := op ((planeIndex (k + n)).obj (cellIndex 1 1)))
    (⟨prefixFace (k + n) (pairMap α β), h⟩, a)
    (Member.slope_ne_zero_of_regularBox_bases (prefixFace (k + n) (pairMap α β)).unop
      ((Values.lastFace_prefixFace (k + n) (pairMap α β)).symm ▸ hr) fun s ↦ by
        obtain ⟨M', A, hA, hp, hf, hh, hpath⟩ :=
          ha.exists_aligned (contDiff_pairAxisProfile true contDiff_const) s
        exact ⟨M', A, hA, hpath, hp, hf, hh⟩)
  refine ⟨r, congrArg ((f.app _).app (op ⦋0⦌)) (Subtype.ext ?_)⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hCT _) _) _).trans e

include hC hW ha in
/-- The outer edges of the values are idle. -/
theorem isIdleEdge_of_isFlatBirth {α : ⦋1⦌ ⟶ ⦋3⦌} {β : ⦋0⦌ ⟶ ⦋2⦌}
    (h : labelledFace (pairMap α β) ∈ pairRegion)
    (hαβ : ((∀ x, α.toOrderHom x ≠ 0) ∧ ∀ z, β.toOrderHom z = 0) ∨
      ((∀ x, α.toOrderHom x ≠ 3) ∧ ∀ z, β.toOrderHom z = 2)) :
    IsIdleEdge (Y := plane (k + n) Y)
      (((C ≫ f).app (op ((planeIndex (k + n)).obj (cellIndex 1 0)))).app (op ⦋0⦌)
        (⟨prefixFace (k + n) _, prefixFace_mem_cubeFaces (k + n) h⟩, a)) := by
  let y : levelPoint (NUpleSimplicialSpace.cells 1 (plane (k + n) W.toDiagram)) 1 :=
    (C.app (op ((planeIndex (k + n)).obj (cellIndex 1 0)))).app (op ⦋0⦌)
      (⟨prefixFace (k + n) _, prefixFace_mem_cubeFaces (k + n) h⟩, a)
  refine isIdleEdge_app f (e := y) (isIdleEdge_of_submersive W hW y ?_)
  have hμ : ContDiff ℝ ∞ (pairAxisProfile (l := 0) true fun _ ↦ 0) :=
    contDiff_pairAxisProfile true contDiff_const
  let I := pairIntervals (prefixFace (k + n) (pairMap α β)).unop 0
  obtain ⟨M', A, hA, hp, hf, hh, hpath⟩ := ha.exists_aligned hμ ⟨Pi.single 0 1, by simp⟩
  have hy : (y.1 : LabelledSimplex (pathStart (markProj (baseMap 0 k (n + 2)) (Mark k (n + 1))))
      (fun i ↦ ((planeIndex (k + n)).obj (cellIndex 1 0) i).len) 0).M = M'.sheet.carrier I := by
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hC
      (op ((planeIndex (k + n)).obj (cellIndex 1 0)))) (op ⦋0⦌))
      (show (((shape (cubeRegion (k + n))).toDiagram ⋙ tensorRight S).obj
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
  have hsub := (isPairPlaced_pairIntervals (prefixFace (k + n) (pairMap α β)).unop
    (prefixFace_mem_cubeFaces (k + n) h)).isSubmersiveOnAt_axis
    (notMem_span_pairIntervals _ (hαβ.imp (forall_lastFace_prefixFace _ _)
      (forall_lastFace_prefixFace _ _))) hp hf hμ hh (hy ▸ hx)
  rwa [hy]

include hC hW hle ha in
/-- **The configuration of flat births at a parameter is a birth**, when its long box moves to a
member at time one. -/
theorem exists_isBirth_of_isFlatBirth
    (F : MemberFamily k (n + 1) (S ⊗ Δ[1] : SSet.{0}))
    (hJ' : ∀ {l m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) i,
      (longIntervals (k + n) l i).spatial f = longIntervals (k + n) m i)
    (hρ' : F.IsPlacedOver (longIntervals (k + n)) (𝟙 _))
    (H : representable.{0} (cubeIndex (k + n + 2)) ⋙ tensorRight (S ⊗ Δ[1]) ⟶ W.toDiagram)
    (hH : H ≫ W.ι = F.toTang hJ' hρ' ≫ constMark k (n + 1 + 1) v)
    (hstart : cellPathEnd (cubeIndex (k + n + 2)) SSet.ι₀ ≫ H =
      Functor.whiskerRight (longCell (k + n) ≫ shapeMap (cubeLong_le (k + n))) (tensorRight S) ≫
        C)
    (hend : (F.member ((SSet.ι₁ : S ⟶ S ⊗ Δ[1]).app (op ⦋0⦌) a)).IsFlatBirth p
      (pairAxisProfile true fun _ ↦ 1)) :
    ∃ w : (shape pairRegion).toDiagram ⟶ plane (k + n) Y,
      mapSpace.ofHom w =
          (cubeReading (k + n) (s := pairRegion) (S := cubeRegion (k + n)) le_rfl Y).app _
            ((Local.member _ Y S).app (op ⦋0⦌) (a, mapSpace.ofHom (C ≫ f))) ∧ IsBirth w := by
  refine exists_isBirth (Local.Sub.homOfLE hle ≫ f) (C ≫ f) a (H ≫ f)
    (by rw [← Category.assoc, hstart, Category.assoc]) ?_
    (fun h ↦ exists_regular_of_isFlatBirth E hJ v hle f a ha hρ C hC
      (prefixFace_mem_cubeFaces (k + n) h))
    (fun h ↦ isIdleEdge_of_isFlatBirth E hJ hρ v hW f C hC a ha h
      (Or.inl ⟨by decide, by decide⟩))
    (fun h ↦ isIdleEdge_of_isFlatBirth E hJ hρ v hW f C hC a ha h
      (Or.inr ⟨by decide, by decide⟩))
  obtain ⟨r, e⟩ := F.exists_regular_value hJ' hρ' v (𝟙 _) (L := op ⦋0⦌)
    (K := op ((planeIndex (k + n)).obj (cellIndex 1 1)))
    (ULift.up (planeCube (k + n)), (SSet.ι₁ : S ⟶ S ⊗ Δ[1]).app (op ⦋0⦌) a)
    (Member.slope_ne_zero_of_time_one_bases true fun s ↦ by
      obtain ⟨M', A, hA, hp, hf, hh, hpath⟩ :=
        hend.exists_aligned (contDiff_pairAxisProfile true contDiff_const) s
      exact ⟨M', A, hA, hpath, hp, hf, hh⟩)
  refine ⟨r, congrArg ((f.app _).app (op ⦋0⦌)) (Subtype.ext ?_)⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hH _) _) _).trans e

end TangleGeneral.Higher
