import Canon.TangleGeneral.Higher.Proofs.Morse.Squeeze.Natural
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.SlotSaddles
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.ThinRates
import Canon.TangleGeneral.Smoothing.Proofs.JoinedMargins

/-!
# Rates which squeeze the families of a slot and keep their saddles thin

The rates of the rows which squeeze a family of a slot to where it is the graph of its saddle
combine with those at which every stage of straightening this saddle along a natural path is
thin, as both allow the smaller ones, and then so do those of the window.  Choosing them is a weak
equivalence onto the families with saddle graphs and gives choices for the squeeze.

## Main definitions

* `TangleGeneral.Higher.SlotPaths`: natural paths of straightening the saddles over a slot.
* `TangleGeneral.Higher.pathRowMargins`, `pathWindowMargins`: the joined rates.
* `TangleGeneral.Higher.pathRates`: the simplices with graphs and rates.
* `TangleGeneral.Higher.pathToSqueezed`, `pathForget`: to the choices of the squeeze and to the
  families with graphs.


## Main results

* `TangleGeneral.Higher.isWeakEquivalence_pathForget`: choosing changes nothing.
* `TangleGeneral.Higher.isThinRate_pathRates`: **every stage is thin** at the chosen rates.
-/

open CategoryTheory Opposite Set HigherBord HigherTangle
open TangleGeneral.Generation (OffBoundary)
open TangleGeneral.Continuous

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {V : Type} [TopologicalSpace V] {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {G G₀ : MarkCondition k (n + 1) V} {h₀ : IsGoodOffHorizontal π G₀}
  {hle : ∀ {U e v}, G₀.Good U e v → G.Good U e v} {j : ℕ}
  {J : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {t : OffBoundary (HigherCat.cellIndex (k + (n + 1)) (k + (n + 1))) J}
  {Y : SSet.{0}} {q : Y ⟶ morseSlot h₀ hle j t}

/-- **Natural paths of straightening the saddles** over a slot. -/
structure SlotPaths (S : SlotSaddles q) where
  /-- The paths. -/
  path : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (y : Y.obj L), (S.graph y).StraightPath
  /-- They pull back. -/
  path_map : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (y : Y.obj L),
    HEq (path (Y.map f y)) ((path y).spatial f.unop.toOrderHom)

variable {S : SlotSaddles q}

namespace SlotPaths

variable (P : SlotPaths S)

/-- What holds over a map of vertices for the graph and the path holds for those of the pulled
back simplex. -/
theorem congr_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (y : Y.obj L)
    (C : ∀ Γ : SaddleGraph k n j L'.unop.len, Γ.StraightPath → Prop) :
    C (S.graph (Y.map f y)) (P.path (Y.map f y)) ↔
      C ((S.graph y).spatial f.unop.toOrderHom) ((P.path y).spatial f.unop.toOrderHom) := by
  have key : ∀ (Γ : SaddleGraph k n j L'.unop.len) (p : Γ.StraightPath),
      Γ = (S.graph y).spatial f.unop.toOrderHom →
      HEq p ((P.path y).spatial f.unop.toOrderHom) →
        (C Γ p ↔ C _ ((P.path y).spatial f.unop.toOrderHom)) := by
    rintro _ _ rfl h
    rw [eq_of_heq h]
  exact key _ _ (S.graph_map f y) (P.path_map f y)

end SlotPaths

variable (P : SlotPaths S) (hj : j ≤ n)

/-- **The rates of the rows with every stage thin.** -/
def thinRowMargins : SmoothMargins Y ℝ where
  Allows L y s α := (S.graph y).IsThinRows (P.path y) hj (S.radius y)
    (morseStepFamily h₀ hle j (q.app L y).1).I s α
  map_iff _ _ f y s α := by
    rw [S.radius_map, app_map_val q f y]
    refine (P.congr_map f y fun Γ p ↦ Γ.IsThinRows p hj _ _ s α).trans ?_
    exact SaddleGraph.isThinRows_spatial_iff f.unop.toOrderHom s α
  isOpen _ y := SaddleGraph.isOpen_setOf_isThinRows (S.isLift y).continuous_radius
  convex _ _ _ := SaddleGraph.ordConnected_setOf_isThinRows.convex
  exists_allows _ y s := SaddleGraph.exists_isThinRows _ hj (S.isLift y).continuous_radius
    (S.isCentred (hj.trans n.le_succ) y).notMem_interval (S.isLift y).radius_pos s

/-- **The rates of the rows** for the squeeze and for thin stages. -/
def pathRowMargins : SmoothMargins (trimMargins q).marked ℝ :=
  (rowMargins S.toSqueezeTarget (hj.trans n.le_succ)).andBelow
    ((thinRowMargins P hj).comap (trimMargins q).proj)
    (fun _ _ _ _ h ↦ h.1.1)
    (fun _ w s _ _ h h₀' hr ↦ ⟨⟨h₀', hr.trans_lt h.1.2⟩, h.2.mono hr le_rfl fun i ↦
      Ioo_subset_Icc_self (morseCentre_mem_trim (hj.trans n.le_succ) w s i)⟩)
    (fun _ _ _ _ h ↦ h.1.1)
    fun _ _ _ _ _ h h₀' hr ↦ SaddleGraph.IsThinRows.mono h h₀' hr

/-- They are rates of the rows for the squeeze. -/
def pathToSqueezedRows : (pathRowMargins P hj).marked ⟶
    (rowMargins S.toSqueezeTarget (hj.trans n.le_succ)).marked :=
  SmoothMargins.markedMap _ _ (𝟙 _) fun _ _ _ _ h ↦ h.1

/-- **The rates of the window with every stage thin.** -/
def thinWindowMargins : SmoothMargins (pathRowMargins P hj).marked ℝ where
  Allows _ v s β := (S.graph v.1.1.1.1).IsThinRate (P.path v.1.1.1.1) hj
    (S.radius v.1.1.1.1) (morseStepFamily h₀ hle j (q.app _ v.1.1.1.1).1).I s (v.1.2 s) β
  map_iff L L' f v s β := by
    show (S.graph (Y.map f v.1.1.1.1)).IsThinRate (P.path (Y.map f v.1.1.1.1))
      hj (S.radius (Y.map f v.1.1.1.1))
      (morseStepFamily h₀ hle j (q.app L' (Y.map f v.1.1.1.1)).1).I s
      (v.1.2 (ExtSimplex.map f.unop.toOrderHom s)) β ↔ _
    rw [S.radius_map, app_map_val q f v.1.1.1.1]
    refine (P.congr_map f v.1.1.1.1 fun Γ p ↦ Γ.IsThinRate p hj _ _ s _ β).trans ?_
    exact SaddleGraph.isThinRate_spatial_iff f.unop.toOrderHom s _ β
  isOpen L v := (SaddleGraph.isOpen_setOf_isThinRate (S.isLift v.1.1.1.1).continuous_radius
    (S.isCentred (hj.trans n.le_succ) v.1.1.1.1).notMem_interval).preimage
      (continuous_fst.prodMk
        (((ExtSimplex.IsSmooth.continuous v.2.1).comp continuous_fst).prodMk continuous_snd))
  convex _ _ _ := SaddleGraph.ordConnected_setOf_isThinRate.convex
  exists_allows _ v s := SaddleGraph.exists_isThinRate (S.isLift v.1.1.1.1).continuous_radius
    (S.isCentred (hj.trans n.le_succ) v.1.1.1.1).notMem_interval (v.2.2 s).2

/-- **The rates of the window** for the squeeze and for thin stages. -/
def pathWindowMargins : SmoothMargins (pathRowMargins P hj).marked ℝ :=
  ((squeezeMargins S.toSqueezeTarget (hj.trans n.le_succ)).comap
      (pathToSqueezedRows P hj)).andBelow (thinWindowMargins P hj)
    (fun _ _ _ _ h ↦ h.1.1)
    (fun _ v s _ _ h h₀' hr ↦ ⟨⟨h₀', hr.trans_lt h.1.2⟩,
      h.2.1.mono le_rfl hr fun i ↦
        Ioo_subset_Icc_self (morseCentre_mem_trim (hj.trans n.le_succ) v.1.1 s i),
      h.2.2.mono hr (Ioo_subset_Icc_self (morseCentre_mem_trim (hj.trans n.le_succ) v.1.1 s _))⟩)
    (fun _ _ _ _ h ↦ h.2.1.1)
    fun _ _ _ _ _ h h₀' hr ↦ SaddleGraph.IsThinRate.mono h h₀' hr

/-- **The simplices with graphs and rates.** -/
abbrev pathRates : SSet.{0} :=
  (pathWindowMargins P hj).marked

/-- They have the choices of the squeeze. -/
def pathToSqueezed : pathRates P hj ⟶
    (squeezeMargins S.toSqueezeTarget (hj.trans n.le_succ)).marked :=
  SmoothMargins.markedMap _ _ (pathToSqueezedRows P hj) fun _ _ _ _ h ↦ h.1

/-- The rates are forgotten. -/
def pathForget : pathRates P hj ⟶ Y :=
  (pathWindowMargins P hj).proj ≫ (pathRowMargins P hj).proj ≫ (trimMargins q).proj

/-- **Choosing them is a weak equivalence.** -/
theorem isWeakEquivalence_pathForget : Canon.IsWeakEquivalence (pathForget P hj) :=
  (pathWindowMargins P hj).isWeakEquivalence_proj.comp
    ((pathRowMargins P hj).isWeakEquivalence_proj.comp (trimMargins q).isWeakEquivalence_proj)

/-- Both lie over the same simplices. -/
theorem pathToSqueezed_squeezeForget :
    pathToSqueezed P hj ≫ squeezeForget S.toSqueezeTarget (hj.trans n.le_succ) = pathForget P hj :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-- **Every stage is thin at the chosen rates.** -/
theorem isThinRate_pathRates {L : SimplexCategoryᵒᵖ} (u : (pathRates P hj).obj L)
    (s : ExtSimplex L.unop.len) :
    (S.graph ((pathForget P hj).app L u)).IsThinRate
      (P.path ((pathForget P hj).app L u)) hj
      (S.radius ((pathForget P hj).app L u))
      (morseStepFamily h₀ hle j (q.app L ((pathForget P hj).app L u)).1).I s
      ((targetRates ((pathToSqueezed P hj).app L u)).rows s)
      ((targetRates ((pathToSqueezed P hj).app L u)).last s) :=
  (u.2.2 s).2

end TangleGeneral.Higher

end
