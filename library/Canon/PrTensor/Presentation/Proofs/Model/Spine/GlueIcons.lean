import Canon.PrTensor.Presentation.Proofs.Model.Spine.Glue
import Canon.PrTensor.Presentation.Proofs.Model.Spine.HomPresentation

/-!
# Gluing of icons

An icon between morphisms out of a glued collage is determined by what it does on the old points and
on the two last points, and a pair of such icons that agree at the shared point comes from one icon.

## Main results

* `CollageHom.glue_hom_ext`, `CollageHom.exists_glue_icon`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace BraidedDualizability.TensModel.CollageHom

open Canon

universe u

variable {k : Type u} [Field k] {I : Type} [Preorder I]
  {B B' : Collage k (WithTop (WithTop I))} {F G : CollageHom B B'}

attribute [local instance] Collage.monoidal Collage.leftAction Collage.rightAction

open PairPresentation Tail

variable (hB : B.IsMoritaDiagram)

include hB

/-- Two icons are equal once their restrictions to the old points and to the last two agree. -/
theorem glue_hom_ext {η θ : F ⟶ G}
    (h₁ : (restrictFunctor (oldPoints I)).map η = (restrictFunctor (oldPoints I)).map θ)
    (h₂ : (restrictFunctor (lastPoints I)).map η = (restrictFunctor (lastPoints I)).map θ) :
    η = θ := by
  have hold : ∀ {x y : WithTop I} (h : x ≤ y),
      η.app (some x) (some y) (WithTop.coe_le_coe.2 h) =
        θ.app (some x) (some y) (WithTop.coe_le_coe.2 h) :=
    fun h ↦ congrArg (fun t ↦ Icon.app t _ _ h) h₁
  have hlast : ∀ {x y : WithTop PUnit.{1}} (h : x ≤ y),
      η.app _ _ ((lastPoints I).monotone h) = θ.app _ _ ((lastPoints I).monotone h) :=
    fun h ↦ congrArg (fun t ↦ Icon.app t _ _ h) h₂
  refine Icon.ext (funext fun i ↦ funext fun j ↦ funext fun h ↦ ?_)
  exact match i, j, h with
    | some _, some _, h => hold (WithTop.coe_le_coe.1 h)
    | some x, none, _ => app_ext_of_through (hB.universal
        (i := (some x : WithTop (WithTop I))) (j := some ⊤) (l := none)
        (WithTop.coe_le_coe.2 le_top) le_top) (hold le_top)
        (hlast (x := (PUnit.unit : PUnit.{1})) (y := ⊤) le_top)
    | none, none, _ => hlast (x := ⊤) (y := ⊤) le_rfl
    | none, some y, h => absurd h (WithTop.not_top_le_coe y)

/-- A pair of icons on the old and on the last two points, equal at the shared point, extends to an
icon. -/
theorem exists_glue_icon (u : F.restrict (oldPoints I) ⟶ G.restrict (oldPoints I))
    (v : F.restrict (lastPoints I) ⟶ G.restrict (lastPoints I))
    (hmid : ∀ X, (u.app ⊤ ⊤ le_rfl).app X =
      (v.app (PUnit.unit : PUnit.{1}) (PUnit.unit : PUnit.{1}) le_rfl).app X) :
    ∃ η : F ⟶ G, (restrictFunctor (oldPoints I)).map η = u ∧
      (restrictFunctor (lastPoints I)).map η = v := by
  let hu (x : WithTop I) := hB.universal (i := (some x : WithTop (WithTop I))) (j := some ⊤)
    (l := none) (WithTop.coe_le_coe.2 le_top) le_top
  choose w hw using fun x : WithTop I ↦ exists_app_of_through (F := F) (G := G) (hu x)
    (u.app x ⊤ le_top) (u.app ⊤ ⊤ le_rfl) (v.app (PUnit.unit : PUnit.{1}) ⊤ le_top)
    (fun W d ↦ u.μ_comm (i := x) (j := ⊤) (l := ⊤) le_top le_rfl W d)
    (fun d n ↦ by
      have e := v.μ_comm (i := ((PUnit.unit : PUnit.{1}) : WithTop PUnit))
        (j := ((PUnit.unit : PUnit.{1}) : WithTop PUnit)) (l := ⊤) le_rfl le_top d n
      rw [← hmid d] at e
      exact e)
  have hw' : w ⊤ = v.app (PUnit.unit : PUnit.{1}) ⊤ le_top :=
    app_eq_of_isPresented (F := F.restrict (lastPoints I)) (G := G.restrict (lastPoints I))
      (i := ((PUnit.unit : PUnit.{1}) : WithTop PUnit))
      (p := ((PUnit.unit : PUnit.{1}) : WithTop PUnit)) (q := ⊤) (h := le_rfl) (h' := le_top)
      (hu ⊤) v (hw ⊤) hmid fun _ ↦ rfl
  let app : ∀ i j (h : i ≤ j), F.app i j h ⟶ G.app i j h
    | some x, some y, h => u.app x y (WithTop.coe_le_coe.1 h)
    | some x, none, _ => w x
    | none, none, _ => v.app ⊤ ⊤ le_rfl
    | none, some y, h => absurd h (WithTop.not_top_le_coe y)
  let η : F ⟶ G :=
    { app := app
      μ_comm := fun {i j l} h h' ↦
        match i, j, l, h, h' with
        | some x, some y, some z, h, h' =>
          u.μ_comm (WithTop.coe_le_coe.1 h) (WithTop.coe_le_coe.1 h')
        | some x, some y, none, h, _ => fun X ↦
          μ_comm_of_isPresented_last (hu y) ((u.app x y (WithTop.coe_le_coe.1 h)).app X)
            (hw y) (hw x)
            fun W ↦ u.μ_comm (i := x) (j := y) (l := ⊤) (WithTop.coe_le_coe.1 h) le_top X W
        | some x, none, none, _, _ => fun Z t ↦
          μ_comm_of_isPresented_first (hu x) ((v.app ⊤ ⊤ le_rfl).app t) (hw x) (hw x)
            (fun n ↦ v.μ_comm (i := ((PUnit.unit : PUnit.{1}) : WithTop PUnit)) (j := ⊤) (l := ⊤)
              le_top le_rfl n t) Z
        | none, none, none, _, _ => v.μ_comm (i := ⊤) (j := ⊤) (l := ⊤) le_rfl le_rfl
        | _, none, some z, _, h' => absurd h' (WithTop.not_top_le_coe z)
        | none, some y, _, h, _ => absurd h (WithTop.not_top_le_coe y)
      ε_comm := fun i ↦ match i with
        | some x => u.ε_comm x
        | none => v.ε_comm ⊤ }
  refine ⟨η, rfl, Icon.ext (funext fun i ↦ funext fun j ↦ funext fun h ↦ ?_)⟩
  exact match i, j, h with
    | some ⟨⟩, some ⟨⟩, _ => NatTrans.ext (funext hmid)
    | some ⟨⟩, none, _ => hw'
    | none, none, _ => rfl
    | none, some y, h => absurd h (WithTop.not_top_le_coe y)

end BraidedDualizability.TensModel.CollageHom

end
