import Canon.TangleGeneral.Labels.Proofs.Contractible
import Canon.TangleGeneral.Labels.Proofs.Descent
import Canon.TangleGeneral.Labels.Proofs.LabelSub
import Canon.TangleGeneral.Labels.Proofs.PathLabelSub
import Canon.TangleGeneral.Local.Proofs.PointedSequence

/-!
# The theories on tangles with labels over an open piece

The pointed maps out of the tangles with labels over an open piece of the space of labels form a
presheaf on the open pieces. It is excisive when unions of two pieces and of increasing sequences
of pieces are local. Over the whole space it gives the pointed maps out of all labelled tangles,
and over a piece those out of the tangles labelled in the piece, so that over a contractible
piece they are the values at any of its labelled points.

## Main definitions

* `TangleGeneral.Labels.openSub π U`: the tangles with labels over an open piece.
* `TangleGeneral.Labels.labelTheories π C x`: the presheaf of their pointed maps.
* `TangleGeneral.Labels.evPiece π C x U z`: the value at a labelled point of a piece.

## Main results

* `TangleGeneral.Labels.isExcisive_labelTheories`.
* `TangleGeneral.Labels.isWeakEquivalence_restrictTop`: the whole space.
* `TangleGeneral.Labels.isWeakEquivalence_evPiece_of_contractible`: contractible pieces.
-/

open CategoryTheory Simplicial Opposite Limits TopologicalSpace HigherCat

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Labels

open HigherBord HigherTangle TangleGeneral.Local

variable {e n : ℕ} {X : Type} [TopologicalSpace X]
  (π : C(X, RealGrassmannian (0 + e) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (e + n)))))

/-- The tangles with labels over an open piece of the space. -/
abbrev openSub (U : Opens X) : Sub (Labelled (pathStart π)) :=
  labelSub (pathStart π) (pathLabels π (U : Set X))

/-- A larger piece has more labels. -/
theorem openSub_mono : Monotone (openSub π) :=
  fun _ _ h ↦ labelSub_mono _ fun _ hz ↦ h hz

/-- The empty tangles, among those with labels over a piece. -/
abbrev emptyIn (U : Opens X) : IntN (e + n) ⟶ (openSub π U).toDiagram :=
  Sub.lift (emptyLabelled (pathStart π)) (openSub π U) fun _ q ↦ q.2.elim

/-- The empty tangles of a piece are those of a larger one. -/
theorem emptyIn_homOfLE {U V : Opens X} (h : U ≤ V) :
    emptyIn π U ≫ Sub.homOfLE (openSub_mono π h) = emptyIn π V :=
  (cancel_mono (openSub π V).ι).1 rfl

variable (C : NUpleSimplicialSpace.{0} (e + n)) (x : C.Obj)

/-- The pointed maps out of the tangles with labels over the open pieces. -/
def labelTheories : (Opens X)ᵒᵖ ⥤ SSet.{0} where
  obj U := pointedMapSpace (emptyIn π U.unop) C x
  map {U V} h := pointedPrecomp (j := emptyIn π U.unop) (i := emptyIn π V.unop)
    (Sub.homOfLE (openSub_mono π (leOfHom h.unop))) (emptyIn_homOfLE π (leOfHom h.unop)) C x
  map_id U := pointedMapSpace.map_id (emptyIn π U.unop) C x
  map_comp {U V W} f g :=
    (pointedPrecomp_comp (h := emptyIn π W.unop) (i := emptyIn π V.unop) (j := emptyIn π U.unop)
      (Sub.homOfLE (openSub_mono π (leOfHom g.unop)))
      (Sub.homOfLE (openSub_mono π (leOfHom f.unop))) (emptyIn_homOfLE π (leOfHom g.unop))
      (emptyIn_homOfLE π (leOfHom f.unop)) C x).symm

variable {C}

/-- The union of two pieces. -/
theorem union_openSub_le (U V : Opens X) :
    Sub.union (openSub π U) (openSub π V) ≤ openSub π (U ⊔ V) :=
  fun _ _ z h ↦ h.elim (fun h ↦ openSub_mono π le_sup_left z h)
    fun h ↦ openSub_mono π le_sup_right z h

/-- The union of an increasing sequence of pieces. -/
theorem iUnion_openSub_le (U : ℕ → Opens X) :
    Sub.iUnion (fun m ↦ openSub π (U m)) ≤ openSub π (⨆ m, U m) :=
  fun _ _ z ⟨m, h⟩ ↦ openSub_mono π (le_iSup U m) z h

/-- The empty tangles, among those with labels over some member of a sequence of pieces. -/
abbrev emptyUnion (U : ℕ → Opens X) :
    IntN (e + n) ⟶ (Sub.iUnion fun m ↦ openSub π (U m)).toDiagram :=
  Sub.lift (emptyLabelled (pathStart π)) (Sub.iUnion fun m ↦ openSub π (U m))
    fun _ ↦ ⟨0, fun q ↦ q.2.elim⟩

/-- Restriction to a member of a sequence of pieces factors through their union. -/
theorem restrict_iUnion_comp (U : ℕ → Opens X) (m : ℕ) (h : openSub π (U m) ≤
      Sub.iUnion fun m ↦ openSub π (U m)) :
    pointedPrecomp (j := emptyIn π (⨆ m, U m)) (i := emptyUnion π U)
        (Sub.homOfLE (iUnion_openSub_le π U)) ((cancel_mono (openSub π (⨆ m, U m)).ι).1 rfl) C x ≫
      pointedPrecomp (j := emptyUnion π U) (i := emptyIn π (U m)) (Sub.homOfLE h)
        ((cancel_mono (Sub.iUnion fun m ↦ openSub π (U m)).ι).1 rfl) C x =
      (labelTheories π C x).map (homOfLE (le_iSup U m)).op :=
  pointedPrecomp_comp (h := emptyIn π (U m)) (i := emptyUnion π U) (j := emptyIn π (⨆ m, U m))
    (Sub.homOfLE h) (Sub.homOfLE (iUnion_openSub_le π U)) _ _ C x

/-- **The theories are excisive** when the unions of two pieces and of increasing sequences of
pieces are local. -/
theorem isExcisive_labelTheories (hK : ∀ d, SSet.KanComplex (C.obj d)) (hS : IsNUpleSegal C)
    (hsup : ∀ U V, Local.IsLocal (Sub.homOfLE (union_openSub_le π U V)))
    (hiSup : ∀ U : ℕ → Opens X, Monotone U →
      Local.IsLocal (Sub.homOfLE (iUnion_openSub_le π U))) :
    IsExcisive (labelTheories π C x) where
  kanComplex U := kanComplex_pointedMapSpace (emptyIn π U) hK x
  fibration h := fibration_pointedPrecomp (Sub.homOfLE (openSub_mono π h)) rfl hK x
  sup U V := isWeakEquivalence_pullback_lift_pointedPrecomp (F := Labelled (pathStart π))
    (r := openSub π (U ⊓ V)) (a := openSub π U) (b := openSub π V) (w := openSub π (U ⊔ V))
    (openSub_mono π inf_le_left) (openSub_mono π inf_le_right) (openSub_mono π le_sup_left)
    (openSub_mono π le_sup_right) (fun _ ha hb q ↦ ⟨ha q, hb q⟩) (union_openSub_le π U V)
    (hsup U V) (emptyIn π (U ⊓ V)) rfl rfl rfl
    (by simp only [Category.assoc, Sub.homOfLE_comp]) hK hS x
  iSup {U} hU := by
    let s := fun m ↦ openSub π (U m)
    have hs : Monotone s := fun _ _ h ↦ openSub_mono π (hU h)
    have hs' : ∀ m, emptyIn π (U m) ≫ (Sub.chainCocone hs).ι.app m = emptyUnion π U :=
      fun m ↦ (cancel_mono (Sub.iUnion s).ι).1 rfl
    have he : ∀ {m m' : ℕ} (f : m ⟶ m'),
        emptyIn π (U m) ≫ (Sub.chainFunctor hs).map f = emptyIn π (U m') :=
      fun {_ m'} _ ↦ (cancel_mono (openSub π (U m')).ι).1 rfl
    have hl := isLimitPointedCone (Sub.isColimitChainCocone hs) (e := fun m ↦ emptyIn π (U m))
      (s := emptyUnion π U) he hs' C x
    let c : Cone ((openSequence hU).op ⋙ labelTheories π C x) :=
      pointedCone (c := Sub.chainCocone hs) he hs' C x
    have hw : emptyUnion π U ≫ Sub.homOfLE (iUnion_openSub_le π U) = emptyIn π (⨆ m, U m) :=
      (cancel_mono (openSub π (⨆ m, U m)).ι).1 rfl
    let ρ := pointedPrecomp (Sub.homOfLE (iUnion_openSub_le π U)) hw C x
    have e : restrictionLimit (labelTheories π C x) hU = ρ ≫ limit.lift _ c := limit.hom_ext fun m ↦
      (limit.lift_π _ m).trans (((Category.assoc _ _ _).trans
        ((congrArg (ρ ≫ ·) (limit.lift_π c m)).trans
          (restrict_iUnion_comp π x U m.unop fun _ _ _ h ↦ ⟨m.unop, h⟩))).symm)
    rw [e]
    exact IsWeakEquivalence.comp ((hiSup U hU).isWeakEquivalence_pointedPrecomp hw hK hS x)
      (isWeakEquivalence_of_isIso (hl.conePointUniqueUpToIso (limit.isLimit _)).hom)

/-- All tangles have their labels over the whole space. -/
theorem isIso_openSub_top_ι : IsIso (openSub π ⊤).ι := by
  rw [show openSub π ⊤ = Sub.full (Labelled (pathStart π)) from
    Sub.ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ _ ↦ trivial⟩]
  exact Sub.isIso_ι_full _

variable (C) in
/-- Pointed maps out of all labelled tangles, as those out of the tangles with labels over the
whole space. -/
abbrev restrictTop :
    pointedMapSpace (emptyLabelled (pathStart π)) C x ⟶ pointedMapSpace (emptyIn π ⊤) C x :=
  pointedPrecomp (j := emptyLabelled (pathStart π)) (openSub π ⊤).ι (i := emptyIn π ⊤)
    (Sub.lift_ι (emptyLabelled (pathStart π)) (openSub π ⊤) fun _ q ↦ q.2.elim) C x

/-- The restriction to the whole space is a weak equivalence. -/
theorem isWeakEquivalence_restrictTop (hK : ∀ d, SSet.KanComplex (C.obj d)) :
    IsWeakEquivalence (restrictTop π C x) :=
  have := isIso_openSub_top_ι π
  isWeakEquivalence_pointedPrecomp _ _ hK (HigherCat.Bridge.isWeakEquivalence_precomp
    (fun K ↦ isWeakEquivalence_of_isIso ((openSub π ⊤).ι.app K)) hK) x

/-- The labelled point of a label over a piece, among the tangles with labels over the piece. -/
abbrev pieceDesc (U : Opens X) (z : PathSpace π) (hz : pathStart π z = basePoint 0 e n)
    (hU : z.1.1 ∈ U) : representable.{0} (cellIndex (e + n) e) ⟶ (openSub π U).toDiagram :=
  Sub.lift (labelledPointMap (pathStart π) z hz) (openSub π U) fun _ _ ↦ hU

variable (C) in
/-- The value at a labelled point of a piece. -/
def evPiece (U : Opens X) (z : PathSpace π) (hz : pathStart π z = basePoint 0 e n)
    (hU : z.1.1 ∈ U) : pointedMapSpace (emptyIn π U) C x ⟶ kEnd e C x :=
  pointedMapSpace.map _ (pieceDesc π U z hz hU)
    ((cancel_mono (openSub π U).ι).1 (cellBoundary_labelledPointMap z hz)) C x

/-- **Contractible pieces.** If evaluation at the origin of framed tangles is a weak equivalence,
so is the value at a labelled point of a contractible piece. -/
theorem isWeakEquivalence_evPiece_of_contractible (hK : ∀ d, SSet.KanComplex (C.obj d))
    (h : IsWeakEquivalence (evOrigin e n C x)) (U : Opens X) [ContractibleSpace U]
    (z : PathSpace π) (hz : pathStart π z = basePoint 0 e n) (hU : z.1.1 ∈ U) :
    IsWeakEquivalence (evPiece π C x U z hz hU) := by
  have : ContractibleSpace (U : Set X) := ‹_›
  have := isIso_toPathLabelSub π (U : Set X)
  let z' : PathSpace (π.restrict (U : Set X)) := ⟨(⟨z.1.1, hU⟩, z.1.2), z.2⟩
  have he : emptyLabelled (pathStart (π.restrict (U : Set X))) ≫ toPathLabelSub π U =
      emptyIn π U := (cancel_mono (openSub π U).ι).1 ((Category.assoc _ _ _).trans
        (emptyLabelled_map (pathMap (π := π.restrict (U : Set X)) (π' := π) ⟨Subtype.val,
          continuous_subtype_val⟩ fun _ ↦ rfl) fun _ ↦ rfl))
  let ρ := pointedPrecomp (toPathLabelSub π (U : Set X)) he C x
  have hρ : IsWeakEquivalence ρ := isWeakEquivalence_pointedPrecomp _ _ hK
    (HigherCat.Bridge.isWeakEquivalence_precomp
      (fun K ↦ isWeakEquivalence_of_isIso ((toPathLabelSub π (U : Set X)).app K)) hK) x
  have hp : labelledPointMap (pathStart (π.restrict (U : Set X))) z' hz ≫ toPathLabelSub π U =
      pieceDesc π U z hz hU := (cancel_mono (openSub π U).ι).1 ((Category.assoc _ _ _).trans
        (labelledPointMap_map (pathMap (π := π.restrict (U : Set X)) (π' := π) ⟨Subtype.val,
          continuous_subtype_val⟩ fun _ ↦ rfl) (fun _ ↦ rfl) z' hz))
  have hev : evPiece π C x U z hz hU =
      ρ ≫ evLabel (pathStart (π.restrict (U : Set X))) z' hz C x := by
    simp only [ρ, pointedPrecomp, evPiece, evLabel, pointedMapSpace.map_comp, hp, Category.comp_id]
  rw [hev]
  exact hρ.comp (isWeakEquivalence_evLabel_of_contractible hK h z' hz)

end TangleGeneral.Labels
