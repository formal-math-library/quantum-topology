import Canon.TangleGeneral.Higher.Proofs.Birth.Chain
import Canon.TangleGeneral.Higher.Proofs.Birth.MovedMarks

/-!
# Deformations of marked tangles by isotopies

Isotopies and boxes chosen for the data of a part of the marked tangles with fixed intervals,
depending on the simplices alone and natural in the simplex, deform the part into itself when the
families pulled back stay in it: the values follow the differentials by an action.  An isotopy
which moves nothing changes neither the paths of planes nor the values.

## Main definitions

* `TangleGeneral.Higher.MoveChoice S α`: isotopies and boxes for the data.
* `TangleGeneral.Higher.MoveChoice.stage`: the deformation.

## Main results

* `TangleGeneral.Higher.MoveChoice.toSimplex_stage`: its values are the families pulled back.
* `TangleGeneral.Generation.AmbientMove.label_moveLabelled_of_forall_eq`: nothing moved.
-/

open CategoryTheory Opposite HigherBord HigherTangle
open TangleGeneral.Generation (AmbientMove)
open TangleGeneral.Labels (LabelledSimplex pathStart points Labelled)
open TangleGeneral.Continuous (Plane markProj)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Generation.AmbientMove

variable {k n l : ℕ} (φ : AmbientMove 0 (k + n) l) {V X : Type} [TopologicalSpace V]
  [TopologicalSpace X] {π : C(X, Plane k n)} {K K' : Fin (k + n) → ℕ}

/-- The maps of an isotopy which moves nothing are identities. -/
theorem backMaps_of_forall_eq (h : ∀ s t v, φ.toFun s t v = v) (s : ExtSimplex l)
    (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))) (τ : unitInterval) : φ.backMaps s v τ = 1 := by
  show fderiv ℝ (φ.invFun s (1 - τ)) _ = 1
  rw [show φ.invFun s (1 - (τ : ℝ)) = id from funext fun u ↦ by
    simpa [h] using φ.left_inv s (1 - (τ : ℝ)) u, fderiv_id]
  rfl

/-- **An isotopy which moves nothing keeps the labels.** -/
theorem label_moveLabelled_of_forall_eq (h : ∀ s t v, φ.toFun s t v = v)
    (ρ : LabelledSimplex (r := 0) (e := k) (n := n) (pathStart (markProj π V)) K l)
    (J : ∀ i, IntSimplex (K' i) l)
    (hJ : ∀ x : Total 0 (k + n) l, x.2 ∈ boxFamily J → (φ.pullback x).2 ∈ boxFamily ρ.I)
    (hcut : φ.IsCutInto ρ.toPBordSimplex J) (α : Higher.TwistAction k n V)
    (q : points (φ.moveInto ρ.toPBordSimplex J hJ hcut).M) :
    (φ.moveLabelled ρ J hJ hcut (φ.followValue α)).label q =
      ρ.label ⟨(φ.toFun q.1.2 1 q.1.1, q.1.2), φ.mem_fibre_of_pullback q.2.1⟩ := by
  show Continuous.changeValue _ (Continuous.pushLabel _ _ _ _) = _
  rw [Continuous.pushLabel_of_fixed (φ.backMaps_of_forall_eq h q.1.2 q.1.1)]
  refine Subtype.ext (Prod.ext (Prod.ext rfl ?_) rfl)
  show α.act (φ.backMaps q.1.2 q.1.1 0) _ = _
  rw [φ.backMaps_of_forall_eq h, α.act_one]

end TangleGeneral.Generation.AmbientMove

namespace TangleGeneral.Higher

variable {k n : ℕ} {V X : Type} [TopologicalSpace V] [TopologicalSpace X] {π : C(X, Plane k n)}
  {d : (Fin (k + n) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n) (pathStart (markProj π V))).obj d).Subcomplex}

/-- Isotopies and boxes for the data of a part, which depend on the simplices alone, are natural
and pull the part back into itself. -/
structure MoveChoice (S : SimplexData (Z : SSet)) (α : TwistAction k n V) where
  /-- The isotopy at given times. -/
  move : ∀ {L}, (Fin (L.unop.len + 1) → ℝ) → S.Data L → AmbientMove 0 (k + n) L.unop.len
  /-- The new intervals. -/
  intervals : ∀ {L}, (Fin (L.unop.len + 1) → ℝ) → S.Data L →
    ∀ i, IntSimplex (d.unop i).len L.unop.len
  /-- The moved points of the new boxes lie in the old ones. -/
  mem_box : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L)
    (x : Total 0 (k + n) L.unop.len), x.2 ∈ boxFamily (intervals w D) →
      ((move w D).pullback x).2 ∈ boxFamily (S.toSimplex D).1.I
  /-- The new intervals cut submersively. -/
  cut : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
    (move w D).IsCutInto (S.toSimplex D).1.toPBordSimplex (intervals w D)
  /-- The families pulled back are in the part. -/
  mem : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
    (move w D).moveLabelled (S.toSimplex D).1 (intervals w D) (mem_box w D) (cut w D)
      ((move w D).followValue α) ∈ Z.obj L
  /-- The choices depend on the simplices alone. -/
  congr : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) {D D' : S.Data L},
    S.toSimplex D = S.toSimplex D' → move w D = move w D' ∧ intervals w D = intervals w D'
  /-- They commute with maps of vertices. -/
  natural : ∀ {L L'} (f : L ⟶ L') (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L),
    move (w ∘ f.unop.toOrderHom) (S.comap f D) = (move w D).spatial f.unop.toOrderHom ∧
      intervals (w ∘ f.unop.toOrderHom) (S.comap f D) =
        fun i ↦ (intervals w D i).spatial f.unop.toOrderHom

namespace MoveChoice

variable {S : SimplexData (Z : SSet)} {α : TwistAction k n V} (C : MoveChoice S α)

/-- The family pulled back. -/
def moved {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L) :
    (Z : SSet).obj L :=
  ⟨_, C.mem w D⟩

/-- Equal choices pull one family back to one. -/
theorem moveLabelled_congr {l : ℕ} {K K' : Fin (k + n) → ℕ}
    {φ φ' : AmbientMove 0 (k + n) l}
    {ρ ρ' : LabelledSimplex (r := 0) (e := k) (n := n) (pathStart (markProj π V)) K l}
    {J J' : ∀ i, IntSimplex (K' i) l} (hφ : φ = φ') (hρ : ρ = ρ') (hJJ : J = J')
    (hJ : ∀ x : Total 0 (k + n) l, x.2 ∈ boxFamily J → (φ.pullback x).2 ∈ boxFamily ρ.I)
    (hcut : φ.IsCutInto ρ.toPBordSimplex J)
    (hJ' : ∀ x : Total 0 (k + n) l, x.2 ∈ boxFamily J' → (φ'.pullback x).2 ∈ boxFamily ρ'.I)
    (hcut' : φ'.IsCutInto ρ'.toPBordSimplex J') :
    φ.moveLabelled ρ J hJ hcut (φ.followValue α) =
      φ'.moveLabelled ρ' J' hJ' hcut' (φ'.followValue α) := by
  subst hφ hρ hJJ
  rfl

/-- The families pulled back commute with maps of vertices. -/
theorem moved_natural {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L) :
    C.moved (w ∘ f.unop.toOrderHom) (S.comap f D) = (Z : SSet).map f (C.moved w D) := by
  obtain ⟨hm, hi⟩ := C.natural f w D
  refine Subtype.ext ?_
  refine (moveLabelled_congr (π := π) (α := α) hm (congrArg Subtype.val (S.toSimplex_comap f D))
    hi _ _
    (fun x hx ↦ C.mem_box w D (Total.map f.unop.toOrderHom x) hx) ?_).trans ?_
  · rw [← hm, ← hi]
    exact (congrArg Subtype.val (S.toSimplex_comap f D)) ▸ C.cut _ (S.comap f D)
  · exact (AmbientMove.moveLabelled_spatial (C.move w D) (π := π) (S.toSimplex D).1
      (C.intervals w D) (C.mem_box w D) (C.cut w D) ((C.move w D).followValue α)
      f.unop.toOrderHom _).symm

/-- **The deformation.** -/
def stage : S.Stage where
  deform w D := S.choose (C.moved w D)
  congr := fun {L} w {D D'} h ↦ by
    rw [S.toSimplex_choose, S.toSimplex_choose]
    obtain ⟨hm, hi⟩ := C.congr w h
    exact Subtype.ext (moveLabelled_congr hm (congrArg Subtype.val h) hi _ _ _ _)
  natural := fun {L L'} f w D ↦ by
    rw [S.toSimplex_choose, S.toSimplex_choose]
    exact C.moved_natural f w D

/-- **Its values are the families pulled back.** -/
theorem toSimplex_stage {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L) :
    S.toSimplex (C.stage.deform w D) = C.moved w D :=
  S.toSimplex_choose _

end MoveChoice

end TangleGeneral.Higher
