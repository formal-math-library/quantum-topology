import Canon.TangleGeneral.Higher.Proofs.Birth.DualSimplices
import Canon.TangleGeneral.Higher.Proofs.Birth.RelabelKeep
import Canon.TangleGeneral.Higher.Proofs.Meets.DualTailIn
import Canon.TangleGeneral.Higher.Proofs.Meets.EndFactorKeep
import Canon.TangleGeneral.Higher.Proofs.Meets.LegKeep
import Canon.TangleGeneral.Higher.Proofs.Meets.StartEndData

/-!
# The deformations to the starts of a meet stay in the part

The moves of framings of a base which end at the chosen maps of a meet, with factors which the
margins of the covectors of its values allow over a window, stay in the new part at the births
between walls within the window, and so do walls in from them to the starts, the lowering of the
factor to that of the flat weights and, after the release, moving and waiting of the labels.

## Main results

* `TangleGeneral.Higher.DualBase.dualGraph_mem_leg`: **the moves stay.**
* `TangleGeneral.Higher.DualBase.dualGraph_mem_meetIn`: **walls in stay.**
* `TangleGeneral.Higher.DualBase.dualGraph_mem_lowered`: **the lowering stays.**
* `TangleGeneral.Higher.DualChoice.relabelMem_symmetrised_releasedEnd`: **the relabelling stays.**
-/

open CategoryTheory Simplicial Opposite Matrix Set HigherBord HigherTangle
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled baseMap)
open scoped ContDiff unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

section Transfer

variable {k n i l : ℕ} {ι : Type} [Fintype ι] {R₀ : ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {a₀ : ι} {ax : Fin (k + n)} {D D' : DualEnds k n i l} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {kk kk' : Fin (k + (n + 1)) → ℕ}
  {ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) kk' l}
  {o : C(ExtSimplex l, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))))}

/-- Graphs with moving values of equal ends are equal. -/
private theorem dualGraph_valueMap_of_eq (e : D = D') (h : IsDualEnds R₀ a₀ D)
    (h' : IsDualEnds R₀ a₀ D') {w : Fin (l + 1) → ℝ} {J : ∀ a, IntSimplex (kk a) l}
    (hJ : IsPlanePlaced (D.timedFrame R₀ a₀ w).centre (D.timedFrame R₀ a₀ w).plane
      ((D.timedFrame R₀ a₀ w).timedHeight ax fun _ ↦ 0) J)
    (hJ' : IsPlanePlaced (D'.timedFrame R₀ a₀ w).centre (D'.timedFrame R₀ a₀ w).plane
      ((D'.timedFrame R₀ a₀ w).timedHeight ax fun _ ↦ 0) J)
    (ho : ∀ s, o s ∈ fibre ρ.M s) (m₁ : C(ExtSimplex l, Mark k n))
    (hv : ∀ s, (sourcePlanes ho s).1 (verticalVector k n) ≠ 0)
    (hU : ∀ s : ExtSimplex l, IsSourcePlane (D.plane s.1) ax
      (pathStart (markProj π (Mark k n)) (ρ.label ⟨(o s, s), ho s⟩)))
    (hU' : ∀ s : ExtSimplex l, IsSourcePlane (D'.plane s.1) ax
      (pathStart (markProj π (Mark k n)) (ρ.label ⟨(o s, s), ho s⟩))) :
    dualGraph h (markTwistAction k n) hJ (changeValues (D.valueMap h ho hv m₁ w) ρ) o ho hU =
      dualGraph h' (markTwistAction k n) hJ' (changeValues (D'.valueMap h' ho hv m₁ w) ρ) o ho
        hU' := by
  subst e
  rfl

/-- The paths of equal ends are equal. -/
private theorem saddlePath_of_eq (e : D = D') (h : IsDualEnds R₀ a₀ D) (h' : IsDualEnds R₀ a₀ D')
    (hax : (ax : ℕ) + 1 = k + n) (hn : 0 < n)
    (hR : ∀ (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a → (r : ℕ) = k + n + a - (i + 1) →
      ∀ y, (R₀ a₀ *ᵥ y) a = y r) : h.saddlePath hax hn hR = h'.saddlePath hax hn hR := by
  subst e
  rfl

end Transfer

variable {k m : ℕ} {p : Fin (m + 1 + 1)} (hp : (p : ℕ) ≤ m)
  {g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {s : Finset ℕ} {i₀ : s}
  (hi₀ : g i₀ = 1) {d : (Fin (k + (m + 1 + 1)) → SimplexCategory)ᵒᵖ}
  {B : Sub (markedTangles (baseMap 0 k (m + 1 + 1)) (Mark k (m + 1)))}
  {P : ∀ {K : (Fin (k + (m + 1 + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles (baseMap 0 k (m + 1 + 1)) (Mark k (m + 1))).obj K).obj L → Prop}
  {hP : (newMarking (baseMap 0 k (m + 1 + 1))
    (filtrationCondition k (m + 1) ((p : ℕ) + 1))).IsCentreCondition P}
  (h : IsCentredStep (newMarking (baseMap 0 k (m + 1 + 1))
      (filtrationCondition k (m + 1) ((p : ℕ) + 1)))
    (oneNewSub (baseMap 0 k (m + 1 + 1)) (middleCondition k (m + 1) ((p : ℕ) + 1)) hP))
  (hBP : ∀ {d L}
    (z : ((markedTangles (baseMap 0 k (m + 1 + 1)) (Mark k (m + 1))).obj d).obj L),
      B.Mem z → P z)
  (hle : memberwiseSub (HasBirthFormNear p (IsPairClass (fun i : s ↦ g i) (p : ℕ)))
    (fun g _ h ↦ h.restrict g) ≤ B)
  (hall : B ≤ markedSub (filtrationCondition k (m + 1) ((p : ℕ) + 2)) (baseMap 0 k (m + 1 + 1)))
  {Z : ((Labelled (r := 0) (e := k) (n := m + 1 + 1)
    (pathStart (markProj (baseMap 0 k (m + 1 + 1)) (Mark k (m + 1))))).obj d).Subcomplex}
  {S : SimplexData (Z : SSet.{0})}
  (G : DualBase S (Fin.last (k + m)) (fun i : s ↦ slopeMatrix p (g i)) i₀)
  (u : ∀ {L}, S.Data L → (meetFrameSet p (fun i : s ↦ g i) : SSet.{0}).obj L)
  (he : ∀ {L} (D : S.Data L) x,
    IsMeetEndAt (⟨i₀, hi₀⟩ : ∃ i : s, g i = 1) (G.ends D) (u D) x)
  (a : ∀ {L}, S.Data L → ExtSimplex L.unop.len → ℝ)
  (hsrc : ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len) q,
    (pathStart (markProj (baseMap 0 k (m + 1 + 1)) (Mark k (m + 1)))
        ((G.family D).label ⟨(G.point D x, x), G.point_mem D x⟩)).1 q = 0 ↔
      ∃ y, (G.ends D).plane x.1 y = y ∧
        euclidVectorL (k + (m + 1 + 1)) (slopeLift (Fin.last (k + m)) (a D x) *ᵥ y) = q)
  (hwt₀ : ∀ {L} (D : S.Data L) x,
    ((G.family D).label ⟨(G.point D x, x), G.point_mem D x⟩).1.1.2.2.2 = 0)
  (hwt₁ : ∀ {L} (D : S.Data L) x, (G.endMark D x).2.2 = 0)

section Window

variable (hcongr : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → a D = a D')
  {E : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (Z : SSet).obj L → DualEnds k (m + 1) (p : ℕ) L.unop.len}
  (hEG : ∀ {L} (D : S.Data L), E (S.toSimplex D) = G.ends D)
  (hE : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (Z : SSet).obj L),
    IsDualEnds (fun i : s ↦ slopeMatrix p (g i)) i₀ (E x))
  (hℓ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (Z : SSet).obj L),
    Continuous fun q : ExtSimplex L.unop.len × ℝ ↦ G.covectorsAt a x q.1 q.2)
  (hmap : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : (Z : SSet).obj L)
    (t : ExtSimplex L'.unop.len),
    (E ((Z : SSet).map f x)).fixed t.1 = (E x).fixed (ExtSimplex.map f.unop.toOrderHom t).1 ∧
      G.covectorsAt a ((Z : SSet).map f x) t =
        G.covectorsAt a x (ExtSimplex.map f.unop.toOrderHom t))
  (hzero : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (Z : SSet).obj L) t, ∀ τ ∈ Icc (0 : ℝ) 1,
    ((t, τ), (0 : ℝ)) ∈ dualBoundSet (fun i : s ↦ slopeMatrix p (g i)) i₀ (Fin.last (k + m))
      (fun i : s ↦ g i) E (G.covectorsAt a) x)
  (W : InTargets (n := m + 1) S d)
  {R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → s →
    Matrix (Fin ((p : ℕ) + 1)) (Fin (k + (m + 1))) ℝ}
  (T : StraightStarts S d i₀ R)
  (r : NaturalFunction (Z : SSet))
  (hΛ : ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len),
    let bd := W.endsBound T r (Fin.last (k + m)) E hE fun _ _ f x t ↦ (hmap f x t).1
    (dualMargins E (G.covectorsAt a) hE hℓ hmap hzero bd).Allows (S.toSimplex D) x
        ((E (S.toSimplex D)).startFactor x.1 - 1) ∧
      (dualEndMargins E hE (fun _ _ f x t ↦ (hmap f x t).1) bd).Allows (S.toSimplex D) x
        ((E (S.toSimplex D)).startFactor x.1 - 1))
  (hbound : ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len),
    (W.endsBound T r (Fin.last (k + m)) E hE fun _ _ f x t ↦ (hmap f x t).1).value
        (S.toSimplex D) x *
        axisEntry (meetMap p (⟨i₀, hi₀⟩ : ∃ i : s, g i = 1)
          (startDir (smoothPoint (u D) x).1)) ^ 2 ≤
      meetConeBound * (E (S.toSimplex D)).endFactor x.1)
  (hwin : ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len),
    (W.window T r (Fin.last (k + m)) D).left x ≤
        (G.intervals D (Fin.last (k + m)).castSucc).a 0 x ∧
      (G.intervals D (Fin.last (k + m)).castSucc).b (Fin.last _) x ≤
        (W.window T r (Fin.last (k + m)) D).right x)

namespace DualBase

include hp he hsrc hwt₀ hwt₁ hcongr hEG hΛ hbound hwin hBP hle hall in
/-- **The moves stay in the new part at the births** between walls at all times within the window,
where their profiles at the start descend. -/
theorem dualGraph_mem_leg {side : ∀ {L}, S.Data L → ∀ r, Fin ((d.unop r).len + 1) → Bool}
    (hends : ∀ {L} (D : S.Data L) r, side D r 0 = false ∧ side D r (Fin.last _) = true)
    (hwalls : ∀ {L} (D : S.Data L) (t : ExtSimplex L.unop.len) (τ : I), ∃ W : WallBudget,
      IsWalled p (side D) W (((G.isDualEnds D).saddlePath (ax := Fin.last (k + m)) rfl m.succ_pos
        (slopeMatrix_one_reads (g := fun i : s ↦ g i) hp hi₀)).member (t, τ)
          (fun b c ↦ (G.intervals D b).a c t) fun b c ↦ (G.intervals D b).b c t) ∧
      IsWalledFold (side D) (((G.isDualEnds D).saddlePath (ax := Fin.last (k + m)) rfl m.succ_pos
        (slopeMatrix_one_reads (g := fun i : s ↦ g i) hp hi₀)).member (t, τ)
          (fun b c ↦ (G.intervals D b).a c t) fun b c ↦ (G.intervals D b).b c t))
    (hdesc : ∀ {L} (D : S.Data L) (t : ExtSimplex L.unop.len),
      ∃ X, deriv (fun X ↦ (G.ends D).startProfile (X, t.1)) X < 0)
    {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L)
    (hJ : IsPlanePlaced ((G.ends D).timedFrame (fun i : s ↦ slopeMatrix p (g i)) i₀ w).centre
      ((G.ends D).timedFrame (fun i : s ↦ slopeMatrix p (g i)) i₀ w).plane
      (((G.ends D).timedFrame (fun i : s ↦ slopeMatrix p (g i)) i₀ w).timedHeight
        (Fin.last (k + m)) fun _ ↦ 0) (G.intervals D)) :
    dualGraph (G.isDualEnds D) (markTwistAction k (m + 1)) hJ (G.source w D) (G.point D)
        (G.point_mem_source w D) (G.isSource_source w D) ∈
      (birthPart (baseMap 0 k (m + 1 + 1)) p (IsPairClass (fun i : s ↦ g i) (p : ℕ)) B
          IsStarMember d ⊓ newPart h.mem_of_simplicial d :
        ((markedTangles (baseMap 0 k (m + 1 + 1)) (Mark k (m + 1))).obj d).Subcomplex).obj L := by
  have e := hEG D
  have hv : ∀ x, (sourcePlanes (G.point_mem D) x).1 (verticalVector k (m + 1)) ≠ 0 :=
    fun x ↦ (G.isSource D x).apply_vertical
  have heE : ∀ x, IsMeetEndAt (⟨i₀, hi₀⟩ : ∃ i : s, g i = 1) (E (S.toSimplex D)) (u D) x := by
    rw [e]; exact he D
  have hU : ∀ x : ExtSimplex L.unop.len, IsSourcePlane ((E (S.toSimplex D)).plane x.1)
      (Fin.last (k + m)) (pathStart (markProj (baseMap 0 k (m + 1 + 1)) (Mark k (m + 1)))
        ((G.family D).label ⟨(G.point D x, x), G.point_mem D x⟩)) := by
    rw [e]; exact G.isSource D
  have hsrcE : ∀ (x : ExtSimplex L.unop.len) q,
      (pathStart (markProj (baseMap 0 k (m + 1 + 1)) (Mark k (m + 1)))
          ((G.family D).label ⟨(G.point D x, x), G.point_mem D x⟩)).1 q = 0 ↔
        ∃ y, (E (S.toSimplex D)).plane x.1 y = y ∧
          euclidVectorL (k + (m + 1 + 1)) (slopeLift (Fin.last (k + m)) (a D x) *ᵥ y) = q := by
    rw [e]; exact hsrc D
  have hcov := G.covectorsAt_toSimplex a hcongr D (E := E (S.toSimplex D)) fun x ↦ by rw [e]
  have hwallsE : ∀ (t : ExtSimplex L.unop.len) (τ : I), ∃ W : WallBudget,
      IsWalled p (side D) W (((hE (S.toSimplex D)).saddlePath (ax := Fin.last (k + m)) rfl
        m.succ_pos (slopeMatrix_one_reads (g := fun i : s ↦ g i) hp hi₀)).member (t, τ)
          (fun b c ↦ (G.intervals D b).a c t) fun b c ↦ (G.intervals D b).b c t) ∧
      IsWalledFold (side D) (((hE (S.toSimplex D)).saddlePath (ax := Fin.last (k + m)) rfl
        m.succ_pos (slopeMatrix_one_reads (g := fun i : s ↦ g i) hp hi₀)).member (t, τ)
          (fun b c ↦ (G.intervals D b).a c t) fun b c ↦ (G.intervals D b).b c t) := by
    rw [saddlePath_of_eq e _ (G.isDualEnds D)]; exact hwalls D
  have hdescE : ∀ t : ExtSimplex L.unop.len,
      ∃ X, deriv (fun X ↦ (E (S.toSimplex D)).startProfile (X, t.1)) X < 0 := by
    rw [e]; exact hdesc D
  have hJE : IsPlanePlaced
      ((E (S.toSimplex D)).timedFrame (fun i : s ↦ slopeMatrix p (g i)) i₀ w).centre
      ((E (S.toSimplex D)).timedFrame (fun i : s ↦ slopeMatrix p (g i)) i₀ w).plane
      (((E (S.toSimplex D)).timedFrame (fun i : s ↦ slopeMatrix p (g i)) i₀ w).timedHeight
        (Fin.last (k + m)) fun _ ↦ 0) (G.intervals D) := by
    rw [e]; exact hJ
  have key := dualGraph_mem_window (g := fun i : s ↦ g i) (E := E) (ℓ := G.covectorsAt a)
    (side := side D) (J := G.intervals D) hp hi₀
    (ax := Fin.last (k + m)) rfl W T r hE hℓ hmap hzero D heE (G.point_mem D)
    (G.endMark D) hv hU (a := a D) hsrcE (hwt₀ D) (hwt₁ D) hcov (hΛ D) (hbound D)
    h hBP hall hle (fun _ ↦ toSubmodule_baseGrass) (hends D) hwallsE hdescE (hwin D) w hJE
  rw [dualGraph_valueMap_of_eq e (hE _) (G.isDualEnds D) hJE hJ (G.point_mem D) (G.endMark D)
    hv hU (G.isSource D)] at key
  exact key

end DualBase

variable (slot : ∀ {L}, S.Data L →
    (d.unop ⟶ HigherCat.cellIndex (k + (m + 1 + 1)) (k + (m + 1 + 1))))
  (side : ∀ {L}, S.Data L → ∀ r, Fin ((d.unop r).len + 1) → Bool)
  (hwidth : ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len),
    4 * axisEntry (meetMap p (⟨i₀, hi₀⟩ : ∃ i : s, g i = 1) (startDir (smoothPoint (u D) x).1)) ≤
      W.width.value (S.toSimplex D) x)

namespace DualBase

include hp he hsrc hwt₀ hwt₁ hcongr hEG hΛ hbound hwin hwidth hBP hle hall in
/-- **Walls in to the starts of a meet stay in the new part at the births.** -/
theorem dualGraph_mem_meetIn
    (hin : ∀ {L} (D : S.Data L), IsWalledIn p ((G.isDualEnds D).saddlePath (ax := Fin.last (k + m)) rfl m.succ_pos
        (slopeMatrix_one_reads (g := fun i : s ↦ g i) hp hi₀)) 1 (side D) (G.intervals D)
      (meetEndIntervals (⟨i₀, hi₀⟩ : ∃ i : s, g i = 1) (u D) (slot D)))
    {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L)
    (hJ₀ : IsPlanePlaced
      ((G.ends D).timedFrame (fun i : s ↦ slopeMatrix p (g i)) i₀ fun _ ↦ 1).centre
      ((G.ends D).timedFrame (fun i : s ↦ slopeMatrix p (g i)) i₀ fun _ ↦ 1).plane
      (((G.ends D).timedFrame (fun i : s ↦ slopeMatrix p (g i)) i₀ fun _ ↦ 1).timedHeight
        (Fin.last (k + m)) fun _ ↦ 0) (G.intervals D))
    (hmem₀ : dualGraph (G.isDualEnds D) (markTwistAction k (m + 1)) hJ₀
        (G.source (fun _ ↦ 1) D) (G.point D) (G.point_mem_source _ D) (G.isSource_source _ D) ∈
      (birthPart (baseMap 0 k (m + 1 + 1)) p (IsPairClass (fun i : s ↦ g i) (p : ℕ)) B
          IsStarMember d ⊓ newPart h.mem_of_simplicial d :
        ((markedTangles (baseMap 0 k (m + 1 + 1)) (Mark k (m + 1))).obj d).Subcomplex).obj L)
    (hJ : IsPlanePlaced
      ((G.ends D).timedFrame (fun i : s ↦ slopeMatrix p (g i)) i₀ fun _ ↦ 1).centre
      ((G.ends D).timedFrame (fun i : s ↦ slopeMatrix p (g i)) i₀ fun _ ↦ 1).plane
      (((G.ends D).timedFrame (fun i : s ↦ slopeMatrix p (g i)) i₀ fun _ ↦ 1).timedHeight
        (Fin.last (k + m)) fun _ ↦ 0)
      (inIntervals p (G.intervals D)
        (meetEndIntervals (⟨i₀, hi₀⟩ : ∃ i : s, g i = 1) (u D) (slot D)) w)) :
    dualGraph (G.isDualEnds D) (markTwistAction k (m + 1)) hJ (G.source (fun _ ↦ 1) D) (G.point D)
        (G.point_mem_source _ D) (G.isSource_source _ D) ∈
      (birthPart (baseMap 0 k (m + 1 + 1)) p (IsPairClass (fun i : s ↦ g i) (p : ℕ)) B
          IsStarMember d ⊓ newPart h.mem_of_simplicial d :
        ((markedTangles (baseMap 0 k (m + 1 + 1)) (Mark k (m + 1))).obj d).Subcomplex).obj L := by
  have e := hEG D
  have hv : ∀ x, (sourcePlanes (G.point_mem D) x).1 (verticalVector k (m + 1)) ≠ 0 :=
    fun x ↦ (G.isSource D x).apply_vertical
  have heE : ∀ x, IsMeetEndAt (⟨i₀, hi₀⟩ : ∃ i : s, g i = 1) (E (S.toSimplex D)) (u D) x := by
    rw [e]; exact he D
  have hU : ∀ x : ExtSimplex L.unop.len, IsSourcePlane ((E (S.toSimplex D)).plane x.1)
      (Fin.last (k + m)) (pathStart (markProj (baseMap 0 k (m + 1 + 1)) (Mark k (m + 1)))
        ((G.family D).label ⟨(G.point D x, x), G.point_mem D x⟩)) := by
    rw [e]; exact G.isSource D
  have hsrcE : ∀ (x : ExtSimplex L.unop.len) q,
      (pathStart (markProj (baseMap 0 k (m + 1 + 1)) (Mark k (m + 1)))
          ((G.family D).label ⟨(G.point D x, x), G.point_mem D x⟩)).1 q = 0 ↔
        ∃ y, (E (S.toSimplex D)).plane x.1 y = y ∧
          euclidVectorL (k + (m + 1 + 1)) (slopeLift (Fin.last (k + m)) (a D x) *ᵥ y) = q := by
    rw [e]; exact hsrc D
  have hcov := G.covectorsAt_toSimplex a hcongr D (E := E (S.toSimplex D)) fun x ↦ by rw [e]
  have hwin₁ : ∀ x : ExtSimplex L.unop.len, _ ∧ _ := fun x ↦ by
    obtain ⟨hlo, hhi⟩ := meetEndIntervals_axis_le (hone := (⟨i₀, hi₀⟩ : ∃ i : s, g i = 1))
      (u D) (slot D) x
    obtain ⟨-, -, -, hl, hr⟩ := W.window_holds T r (Fin.last (k + m)) rfl D x
    exact And.intro (le_trans (hl.trans (neg_le_neg (hwidth D x))) hlo)
      (hhi.trans ((hwidth D x).trans hr))
  have hinE : IsWalledIn p ((hE (S.toSimplex D)).saddlePath (ax := Fin.last (k + m)) rfl
      m.succ_pos (slopeMatrix_one_reads (g := fun i : s ↦ g i) hp hi₀)) 1 (side D) (G.intervals D)
      (meetEndIntervals (⟨i₀, hi₀⟩ : ∃ i : s, g i = 1) (u D) (slot D)) := by
    rw [saddlePath_of_eq e _ (G.isDualEnds D)]; exact hin D
  have hJE₀ : IsPlanePlaced
      ((E (S.toSimplex D)).timedFrame (fun i : s ↦ slopeMatrix p (g i)) i₀ fun _ ↦ 1).centre
      ((E (S.toSimplex D)).timedFrame (fun i : s ↦ slopeMatrix p (g i)) i₀ fun _ ↦ 1).plane
      (((E (S.toSimplex D)).timedFrame (fun i : s ↦ slopeMatrix p (g i)) i₀
        fun _ ↦ 1).timedHeight (Fin.last (k + m)) fun _ ↦ 0) (G.intervals D) := by
    rw [e]; exact hJ₀
  have hJE : IsPlanePlaced
      ((E (S.toSimplex D)).timedFrame (fun i : s ↦ slopeMatrix p (g i)) i₀ fun _ ↦ 1).centre
      ((E (S.toSimplex D)).timedFrame (fun i : s ↦ slopeMatrix p (g i)) i₀ fun _ ↦ 1).plane
      (((E (S.toSimplex D)).timedFrame (fun i : s ↦ slopeMatrix p (g i)) i₀
        fun _ ↦ 1).timedHeight (Fin.last (k + m)) fun _ ↦ 0)
      (inIntervals p (G.intervals D)
        (meetEndIntervals (⟨i₀, hi₀⟩ : ∃ i : s, g i = 1) (u D) (slot D)) w) := by
    rw [e]; exact hJ
  have hmemE : dualGraph (hE (S.toSimplex D)) (markTwistAction k (m + 1)) hJE₀
      (changeValues ((E (S.toSimplex D)).valueMap (hE _) (G.point_mem D) hv (G.endMark D)
        fun _ ↦ 1) (G.family D)) (G.point D) (G.point_mem D) hU ∈
      (birthPart (baseMap 0 k (m + 1 + 1)) p (IsPairClass (fun i : s ↦ g i) (p : ℕ)) B
          IsStarMember d ⊓ newPart h.mem_of_simplicial d :
        ((markedTangles (baseMap 0 k (m + 1 + 1)) (Mark k (m + 1))).obj d).Subcomplex).obj L := by
    rw [dualGraph_valueMap_of_eq e (hE _) (G.isDualEnds D) hJE₀ hJ₀ (G.point_mem D) (G.endMark D)
      hv hU (G.isSource D)]
    exact hmem₀
  have key := dualGraph_mem_windowIn (g := fun i : s ↦ g i) (E := E) (ℓ := G.covectorsAt a)
    (side := side D) (J := G.intervals D) hp hi₀
    (ax := Fin.last (k + m)) rfl W T r hE hℓ hmap hzero D heE (G.point_mem D)
    (G.endMark D) hv hU (a := a D) hsrcE (hwt₀ D) (hwt₁ D) hcov (hΛ D) (hbound D)
    h hBP hall hle (fun _ ↦ toSubmodule_baseGrass) hinE (hwin D) hwin₁ hJE₀ hmemE hJE
  rw [dualGraph_valueMap_of_eq e (hE _) (G.isDualEnds D) hJE hJ (G.point_mem D) (G.endMark D)
    hv hU (G.isSource D)] at key
  exact key

end DualBase

end Window

section Lowering

variable (slot : ∀ {L}, S.Data L →
    (d.unop ⟶ HigherCat.cellIndex (k + (m + 1 + 1)) (k + (m + 1 + 1))))

namespace DualBase

/-- The factors between that at the end and that of the flat weights are at least the latter. -/
private theorem le_movedFactor {L : SimplexCategoryᵒᵖ} {D : DualEnds k (m + 1) (p : ℕ) L.unop.len}
    {z : (meetFrameSet p (fun i : s ↦ g i) : SSet.{0}).obj L} {hone : ∃ i : s, g i = 1}
    {x : ExtSimplex L.unop.len} (hx : IsMeetEndAt hone D z x) (w : Fin (L.unop.len + 1) → ℝ) :
    6 * ((m : ℝ) + 2) ≤ D.movedFactor (fun _ ↦ 6 * ((m : ℝ) + 2)) w x.1 :=
  le_trans (le_inf hx.factor le_rfl) (D.movedFactor_mem_uIcc (fun _ ↦ 6 * ((m : ℝ) + 2)) w x.1).1

include hp he in
/-- **The graphs are placed while the factor is lowered** to that of the flat weights. -/
theorem isPlanePlaced_lowered {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (D : S.Data L) :
    let E := (G.ends D).withEndFactor
      ((G.ends D).movedFactor (fun _ ↦ 6 * ((m : ℝ) + 2)) w)
    IsPlanePlaced (E.timedFrame (fun i : s ↦ slopeMatrix p (g i)) i₀ fun _ ↦ 1).centre
      (E.timedFrame (fun i : s ↦ slopeMatrix p (g i)) i₀ fun _ ↦ 1).plane
      ((E.timedFrame (fun i : s ↦ slopeMatrix p (g i)) i₀ fun _ ↦ 1).timedHeight
        (Fin.last (k + m)) fun _ ↦ 0)
      (meetEndIntervals (⟨i₀, hi₀⟩ : ∃ i : s, g i = 1) (u D) (slot D)) :=
  IsMeetEndAt.isPlanePlaced_one (g := fun i : s ↦ g i) hp hi₀
    (fun x ↦ (he D x).withEndFactor (le_movedFactor (he D x) w))
    ((G.isDualEnds D).withMovedFactor contDiff_const (fun _ ↦ by positivity) w) rfl (slot D)

include hp hsrc hwt₀ hwt₁ hBP hle hall in
/-- **The lowering of the factor stays in the new part at the births.** -/
theorem dualGraph_mem_lowered
    (hside : ∀ {L} (D : S.Data L) b,
      sideOf (fun _ : ExtSimplex L.unop.len ↦ (0 : ℝ)) (startIntervals (slot D) b) 0 = false ∧
        sideOf (fun _ : ExtSimplex L.unop.len ↦ (0 : ℝ)) (startIntervals (slot D) b)
          (Fin.last _) = true)
    (hdesc : ∀ {L} (D : S.Data L) (t : ExtSimplex L.unop.len),
      ∃ X, deriv (fun X ↦ (G.ends D).startProfile (X, t.1)) X < 0)
    (hfactor : ∀ {L} (D : S.Data L) (x : ExtSimplex L.unop.len),
      1 ≤ (G.ends D).startFactor x.1)
    {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L) :
    dualGraph ((G.isDualEnds D).withMovedFactor (f := fun _ ↦ 6 * ((m : ℝ) + 2)) contDiff_const
        (fun _ ↦ by positivity) w) (markTwistAction k (m + 1))
        (G.isPlanePlaced_lowered hp hi₀ u he slot w D) (G.source (fun _ ↦ 1) D) (G.point D)
        (G.point_mem_source _ D) (G.isSource_source _ D) ∈
      (birthPart (baseMap 0 k (m + 1 + 1)) p (IsPairClass (fun i : s ↦ g i) (p : ℕ)) B
          IsStarMember d ⊓ newPart h.mem_of_simplicial d :
        ((markedTangles (baseMap 0 k (m + 1 + 1)) (Mark k (m + 1))).obj d).Subcomplex).obj L :=
  G.dualGraph_withEndFactor_mem_inf_newPart (g := fun i : s ↦ g i) hp hi₀ rfl (slot D) h hBP hall
    hle (fun _ ↦ toSubmodule_baseGrass) (hends := hside D) D (he D)
    ((G.isDualEnds D).withMovedFactor (f := fun _ ↦ 6 * ((m : ℝ) + 2)) contDiff_const
      (fun _ ↦ by positivity) w).contDiff_endFactor
    ((G.isDualEnds D).withMovedFactor (f := fun _ ↦ 6 * ((m : ℝ) + 2)) contDiff_const
      (fun _ ↦ by positivity) w).endFactor_pos
    (fun x ↦ le_movedFactor (he D x) w) (fun x ↦ ⟨a D x, hsrc D x⟩) (hwt₀ D) (hwt₁ D) (hdesc D)
    (hfactor D) _

end DualBase

end Lowering

variable {S' : SimplexData ((birthPart (baseMap 0 k (m + 1 + 1)) p
      (IsPairClass (fun i : s ↦ g i) (p : ℕ)) B IsStarMember d ⊓
        newPart h.mem_of_simplicial d :
    ((markedTangles (baseMap 0 k (m + 1 + 1)) (Mark k (m + 1))).obj d).Subcomplex) : SSet.{0})}
  (C : DualChoice S' (Fin.last (k + m)) (fun i : s ↦ slopeMatrix p (g i)) i₀)
  (z : ∀ {L}, S'.Data L → (meetFrameSet p (fun i : s ↦ g i) : SSet.{0}).obj L)
  (slot : ∀ {L}, S'.Data L →
    (d.unop ⟶ HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))))
  (congr₁ : ∀ {L} {D D' : S'.Data L}, S'.toSimplex D = S'.toSimplex D' →
    meetEndIntervals (⟨i₀, hi₀⟩ : ∃ i : s, g i = 1) (z D) (slot D) =
      meetEndIntervals (⟨i₀, hi₀⟩ : ∃ i : s, g i = 1) (z D') (slot D'))
  (natural₁ : ∀ {L L'} (φ : L ⟶ L') (D : S'.Data L),
    meetEndIntervals (⟨i₀, hi₀⟩ : ∃ i : s, g i = 1) (z (S'.comap φ D)) (slot (S'.comap φ D)) =
      fun b ↦ (meetEndIntervals (⟨i₀, hi₀⟩ : ∃ i : s, g i = 1) (z D) (slot D) b).spatial
        φ.unop.toOrderHom)
  (hplaced : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S'.Data L),
    let E := (C.ends D).withEndFactor
      ((C.ends D).movedFactor (fun _ ↦ 6 * ((m : ℝ) + 2)) w)
    IsPlanePlaced (E.timedFrame (fun i : s ↦ slopeMatrix p (g i)) i₀ fun _ ↦ 1).centre
      (E.timedFrame (fun i : s ↦ slopeMatrix p (g i)) i₀ fun _ ↦ 1).plane
      ((E.timedFrame (fun i : s ↦ slopeMatrix p (g i)) i₀ fun _ ↦ 1).timedHeight
        (Fin.last (k + m)) fun _ ↦ 0)
      (meetEndIntervals (⟨i₀, hi₀⟩ : ∃ i : s, g i = 1) (z D) (slot D)))
  (hlowered : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S'.Data L),
    dualGraph ((C.isDualEnds D).withMovedFactor contDiff_const (fun _ ↦ by positivity) w)
      C.action (hplaced w D) (C.source (fun _ ↦ 1) D) (C.point D) (C.point_mem _ D)
      (C.isSource _ D) ∈
        (birthPart (baseMap 0 k (m + 1 + 1)) p (IsPairClass (fun i : s ↦ g i) (p : ℕ)) B
            IsStarMember d ⊓ newPart h.mem_of_simplicial d :
          ((markedTangles (baseMap 0 k (m + 1 + 1)) (Mark k (m + 1))).obj d).Subcomplex).obj L)
  (hrel : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S'.Data L),
    let Φ := C.loweredEnd (⟨i₀, hi₀⟩ : ∃ i : s, g i = 1) z slot congr₁ natural₁ hplaced hlowered
    planeGraphLabelled (Φ.isPlaneField _ D) (Φ.contDiff_centre _ D) (Φ.contDiff_height _ D)
        (Φ.placed _ D) Φ.action (Φ.releasedShare w D) (Φ.source (fun _ ↦ 1) D)
        (sectionPoints _ (Φ.point D) (Φ.point_mem (fun _ ↦ 1) D))
        (fun q ↦ Φ.isSource (fun _ ↦ 1) D q.1.2) ∈
      (birthPart (baseMap 0 k (m + 1 + 1)) p (IsPairClass (fun i : s ↦ g i) (p : ℕ)) B
          IsStarMember d ⊓ newPart h.mem_of_simplicial d :
        ((markedTangles (baseMap 0 k (m + 1 + 1)) (Mark k (m + 1))).obj d).Subcomplex).obj L)

include hBP hle in
/-- **Moving and waiting of the labels after the release stay** in the new part at the births. -/
theorem DualChoice.relabelMem_symmetrised_releasedEnd
    (hmeet : C.toGraphChoice.EndsInMeet p fun i : s ↦ g i) :
    ((C.releasedEnd (⟨i₀, hi₀⟩ : ∃ i : s, g i = 1) z slot congr₁ natural₁ hplaced hlowered
        hrel).symmetrised (⟨i₀, hi₀⟩ : ∃ i : s, g i = 1)
        (C.endsInMeet_releasedEnd _ z slot congr₁ natural₁ hplaced hlowered hrel hmeet)
        fun _ _ _ ↦ rfl).RelabelMem :=
  ((C.releasedEnd (⟨i₀, hi₀⟩ : ∃ i : s, g i = 1) z slot congr₁ natural₁ hplaced hlowered
      hrel).symmetrised (⟨i₀, hi₀⟩ : ∃ i : s, g i = 1)
      (C.endsInMeet_releasedEnd _ z slot congr₁ natural₁ hplaced hlowered hrel hmeet)
      fun _ _ _ ↦ rfl).relabelMem_of_isBirthSubpart hle (isBirthSubpart_inf_newPart h hBP)
    fun {_} D x ↦ (C.loweredEnd (⟨i₀, hi₀⟩ : ∃ i : s, g i = 1) z slot congr₁ natural₁ hplaced
      hlowered).share_releaseChoice_one hrel D x

end TangleGeneral.Higher

end
