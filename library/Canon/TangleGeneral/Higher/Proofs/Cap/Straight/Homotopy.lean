import Canon.Lemmas.TangleGeneral.VertexHomotopy
import Canon.TangleGeneral.Higher.Proofs.Cap.Straight.Natural

/-!
# Small bowls of a slot are bowls of the cell up to homotopy

For a natural family of small bowls in one slot, with frames along their turns and sizes, the five
stages of straightening are homotopies, within any part which contains all straightenings.  So
there the class of the map to the small bowls is that of the map which takes the frames to the
bowls of the cell and selects the intervals of the slot.

## Main definitions

* `TangleGeneral.Higher.StraightFamily t X`: natural small bowls in the slot `t`.
* `TangleGeneral.Higher.capLeg t`: the bowls of the cell in a slot.

## Main results

* `TangleGeneral.Higher.StraightFamily.mk_capLeg_lift`: the two maps are homotopic.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord HigherTangle
open TangleGeneral.Generation (cellWith)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {K : (Fin (k + n + 1) → SimplexCategory)ᵒᵖ}

/-- The selections of the intervals of the cell in a slot. -/
abbrev slotSelection (t : K.unop ⟶ cellIndex (k + n + 1) (k + n + 1))
    (i : Fin (k + (n + 1))) : Fin ((K.unop i).len + 1) →o Fin (capLengths k n i + 1) :=
  (t i).toOrderHom

/-- **The bowls of the cell in a slot.** -/
def capLeg (t : K.unop ⟶ cellIndex (k + n + 1) (k + n + 1)) :
    (smoothFrameSet k n : SSet.{0}) ⟶ (Tang 0 k (n + 1)).obj K where
  app L := ↾fun x ↦ (capTang.app K).app L
    ((ULift.up t, x) : ((cellWith (k + n) (smoothFrameSet k n : SSet.{0})).obj K).obj L)
  naturality L _ φ := ConcreteCategory.hom_ext _ _ fun x ↦
    (NatTrans.naturality_apply (capTang.app K) φ
      ((ULift.up t, x) : ((cellWith (k + n) (smoothFrameSet k n : SSet.{0})).obj K).obj L))

/-- **A natural family of small bowls in a slot**, with frames and sizes. -/
structure StraightFamily (t : K.unop ⟶ cellIndex (k + n + 1) (k + n + 1)) (X : SSet.{0}) where
  /-- The small bowls. -/
  bowl : ∀ {L : SimplexCategoryᵒᵖ}, X.obj L → StraightBowl (slotSelection t) L.unop.len
  /-- They pull back. -/
  isPullback : ∀ {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L') (x : X.obj L),
    StraightBowl.IsPullback (bowl x) (bowl (X.map φ x)) φ.unop.toOrderHom

namespace StraightFamily

variable {t : K.unop ⟶ cellIndex (k + n + 1) (k + n + 1)} {X : SSet.{0}} (F : StraightFamily t X)

/-- The families straightened up to the start of a stage. -/
def upTo (i : ℕ) : X ⟶ (Tang 0 k (n + 1)).obj K where
  app L := ↾fun x ↦ (F.bowl x).straighten (Progress.upTo L.unop.len i)
  naturality _ _ φ := ConcreteCategory.hom_ext _ _ fun x ↦ by
    refine Eq.trans ?_ (StraightBowl.straighten_spatial (F.isPullback φ x) _).symm
    rfl

/-- The small bowls. -/
def tangleMap : X ⟶ (Tang 0 k (n + 1)).obj K where
  app _ := ↾fun x ↦ (F.bowl x).tangle
  naturality _ _ φ := ConcreteCategory.hom_ext _ _ fun x ↦ (F.isPullback φ x).tangle_eq

/-- Their frames. -/
def framesMap : X ⟶ (smoothFrameSet k n : SSet.{0}) where
  app _ := ↾fun x ↦ (F.bowl x).frames
  naturality _ _ φ := ConcreteCategory.hom_ext _ _ fun x ↦
    Subtype.ext (ContinuousMap.ext fun s ↦ Subtype.ext (ContinuousMap.ext fun τ ↦
      (F.isPullback φ x).frames_eq s τ))

variable {G : SSet.{0}} (φ : (Tang 0 k (n + 1)).obj K ⟶ G) (T : G.Subcomplex)
  (hT : ∀ (L : SimplexCategoryᵒᵖ) (x : X.obj L) (ξ : Progress L.unop.len),
    φ.app L ((F.bowl x).straighten ξ) ∈ T.obj L)

/-- The families straightened up to a stage, in a part which contains all straightenings. -/
def upToIn (i : ℕ) : X ⟶ (T : SSet.{0}) :=
  SSet.Subcomplex.lift (F.upTo i ≫ φ) (by
    rintro L _ ⟨x, rfl⟩
    exact hT L x _)

/-- A stage is a homotopy within the part. -/
theorem mk_upToIn_succ (i : ℕ) :
    HomotopyClass.mk (F.upToIn φ T hT i) = HomotopyClass.mk (F.upToIn φ T hT (i + 1)) := by
  refine mk_eq_of_vertexValues
    (fun L c x ↦ ⟨φ.app L ((F.bowl x).straighten (Progress.stage i c)), hT L x _⟩)
    (fun {L L'} a c x ↦ ?_) (fun L x ↦ ?_) fun L x ↦ ?_
  · refine Subtype.ext ?_
    show G.map a (φ.app L _) = φ.app L' _
    rw [← Progress.stage_spatial, ← StraightBowl.straighten_spatial (F.isPullback a x)]
    exact (NatTrans.naturality_apply φ a _).symm
  · exact Subtype.ext (congrArg (fun ξ ↦ φ.app L ((F.bowl x).straighten ξ))
      (Progress.stage_zero i))
  · exact Subtype.ext (congrArg (fun ξ ↦ φ.app L ((F.bowl x).straighten ξ))
      (Progress.stage_one i))

/-- **In a part with all straightenings the small bowls of a slot are, up to homotopy, the bowls
of the cell over their frames.** -/
theorem mk_capLeg_lift {a b : X ⟶ (T : SSet.{0})} (ha : a ≫ T.ι = F.framesMap ≫ capLeg t ≫ φ)
    (hb : b ≫ T.ι = F.tangleMap ≫ φ)
    (hT : ∀ (L : SimplexCategoryᵒᵖ) (x : X.obj L) (ξ : Progress L.unop.len),
      φ.app L ((F.bowl x).straighten ξ) ∈ T.obj L) :
    HomotopyClass.mk a = HomotopyClass.mk b := by
  have h₀ : F.upTo 0 = F.tangleMap :=
    SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ (F.bowl x).straighten_upTo_zero
  have h₅ : F.upTo 5 = F.framesMap ≫ capLeg t :=
    SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ (F.bowl x).straighten_upTo_five
  have eb : F.upToIn φ T hT 0 = b := (cancel_mono T.ι).1 (by
    rw [hb, ← h₀]
    exact SSet.Subcomplex.lift_ι _ _)
  have ea : F.upToIn φ T hT 5 = a := (cancel_mono T.ι).1 (by
    rw [ha, ← Category.assoc, ← h₅]
    exact SSet.Subcomplex.lift_ι _ _)
  rw [← eb, ← ea]
  exact ((((F.mk_upToIn_succ φ T hT 0).trans (F.mk_upToIn_succ φ T hT 1)).trans
    (F.mk_upToIn_succ φ T hT 2)).trans (F.mk_upToIn_succ φ T hT 3)).trans
      (F.mk_upToIn_succ φ T hT 4) |>.symm

end StraightFamily

end TangleGeneral.Higher
