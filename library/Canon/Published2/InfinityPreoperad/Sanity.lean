/-
Tests for `Canon.Published2.InfinityPreoperad`.
-/
import Canon.AlgebraicTopology.Quasicategory.Operad.Preoperad
import Canon.Lemmas.Checks.InfinityCat.SymmetricMonoidalOperad
import Canon.Lemmas.InfinityCat.JoinFamiliesOperad
import Canon.Lemmas.InfinityCat.SymmetricMonoidal
import Canon.Published2.InfinityPreoperad

/-!
# Tests for ∞-preoperads

* The nerve of pointed finite sets, with its inert edges marked, is the terminal ∞-preoperad.
* The morphisms between the ∞-preoperads of two ∞-operads are the maps of ∞-operads.
* In the ∞-operad of the truth values, the operation from `False` to `True` lies over an identity
  and is not marked.
* With degenerate edges alone marked, the nerve of pointed finite sets receives no morphism from the
  one with inert edges marked.
* The category agrees with `SSet.Preoperad`, which uses another model of pointed finite sets.
-/

namespace Published2.InfinityPreoperadSanity

universe u

open CategoryTheory Limits Simplicial SSet InfinityCat InfinityPreoperad
  Checks.SymmetricMonoidalOperad

/-- The nerve of pointed finite sets with its inert edges marked is terminal. -/
theorem nonempty_isTerminal :
    Nonempty (IsTerminal (ofOperad (isInfinityOperad (p := 𝟙 NFin.{u})))) :=
  ⟨IsTerminal.ofUniqueHom (fun X => ⟨X.proj, Category.comp_id _, fun e he =>
      ⟨X.isInertEdge e he, isCoCartesianEdge_id _⟩⟩) fun _ m =>
    Hom.ext ((Category.comp_id _).symm.trans m.map_proj)⟩

/-- A map of ∞-operads is a morphism of their ∞-preoperads. -/
theorem isOperadMap_iff {O P : SSet.{u}} {p : O ⟶ NFin.{u}} {q : P ⟶ NFin.{u}}
    (hp : IsInfinityOperad p) (hq : IsInfinityOperad q) (F : O ⟶ P) :
    IsOperadMap p q F ↔ ∃ g : ofOperad hp ⟶ ofOperad hq, g.map = F :=
  ⟨fun h => ⟨⟨F, h.1, h.2⟩, rfl⟩, by
    rintro ⟨g, rfl⟩
    exact ⟨g.map_proj, g.map_mem⟩⟩

/-- The operation from `False` to `True` in the ∞-operad of the truth values. -/
def operation : (nerve (JoinFam Prop)) _⦋1⦌ :=
  ComposableArrows.mk₁ (JoinFam.pointHom (show False ≤ True from False.elim))

/-- The operation from `False` to `True` lies over an inert map, and is not marked. -/
theorem operation_notMem_marked : NFin.IsInertEdge ((JoinFam.proj Prop).app _ operation) ∧
    operation ∉ (ofOperad (isInfinityOperad (p := JoinFam.proj Prop))).marked := by
  refine ⟨?_, fun h => JoinFam.le_of_isCoCartesianEdge_rho (fun _ : Fin 1 => False) 0
    (JoinFam.pointHom False.elim) ?_ h.2 trivial⟩
  · rw [operation, JoinFam.proj_app_mk₁_pointHom]
    exact fun j : Fin 1 => ⟨j, congrArg some (Subsingleton.elim (0 : Fin 1) j),
      fun i _ => Subsingleton.elim (α := Fin 1) i j⟩
  · funext i
    rw [Subsingleton.elim (α := Fin 1) i 0]
    rfl

/-- The ∞-preoperad of a map with degenerate edges alone marked. -/
def degenerate {C : SSet.{u}} (p : C ⟶ NFin.{u}) : InfinityPreoperad.{u} where
  carrier := C
  proj := p
  marked := Set.range (C.σ 0)
  degenerate_mem x := ⟨x, rfl⟩
  isInertEdge := by
    rintro _ ⟨x, rfl⟩
    have h : ComposableArrows.hom (NFin.{u}.σ 0 (p.app _ x)) = 𝟙 _ := (p.app _ x).map_id _
    rw [σ_naturality_apply, NFin.IsInertEdge, h]
    exact FinPtd.IsInert.id _

/-- Inert edges do not go to degenerate ones. -/
theorem isEmpty_hom :
    IsEmpty (ofOperad (isInfinityOperad (p := 𝟙 NFin.{u})) ⟶ degenerate (𝟙 NFin.{u})) := by
  refine ⟨fun g => ?_⟩
  let e : NFin.{u} _⦋1⦌ :=
    ComposableArrows.mk₁ ((fun _ => none) : FinPtd.of.{u} 1 ⟶ FinPtd.of 0)
  have he : g.map.app _ e ∈ Set.range (NFin.{u}.σ 0) :=
    g.map_mem e ⟨fun j => j.elim0, isCoCartesianEdge_id e⟩
  rw [show g.map = 𝟙 _ from (Category.comp_id _).symm.trans g.map_proj] at he
  obtain ⟨x, hx⟩ := he
  have h₀ : x.obj 0 = FinPtd.of 1 := congrArg (fun s : ComposableArrows FinPtd.{u} 1 => s.obj 0) hx
  have h₁ : x.obj 0 = FinPtd.of 0 := congrArg (fun s : ComposableArrows FinPtd.{u} 1 => s.obj 1) hx
  exact one_ne_zero (congrArg ULift.down (h₀.symm.trans h₁))

/-- The same ∞-preoperad over the nerve of pointed finite sets whose maps are functions that fix the
base point, in place of partial functions. -/
def toPreoperad : InfinityPreoperad.{u} ⥤ Preoperad.{u} where
  obj X :=
    { toSSet := X.carrier
      marked := X.marked
      degenerate_subset := by
        rw [degenerate_eq_iUnion_range_σ, Set.iUnion_subset_iff]
        rintro i _ ⟨x, rfl⟩
        rw [Fin.eq_zero i]
        exact X.degenerate_mem x
      toFin := X.proj ≫ nfinIso.hom
      marked_inert := fun e he => (inert_nfinIso_hom_iff _).2 (X.isInertEdge e he) }
  map f := ⟨⟨f.map, f.map_mem⟩, by
    change f.map ≫ _ ≫ _ = _
    rw [← Category.assoc, f.map_proj]⟩

/-- The category agrees with `SSet.Preoperad`. -/
theorem isEquivalence_toPreoperad : toPreoperad.{u}.IsEquivalence where
  faithful := ⟨fun {_ _ f g} h => Hom.ext (congrArg (fun k => k.hom.hom) h)⟩
  full := ⟨fun {X Y} f =>
    let g : X.carrier ⟶ Y.carrier := f.hom.hom
    ⟨⟨g, (cancel_mono nfinIso.hom).1 ((Category.assoc g Y.proj _).trans f.w), f.hom.map_marked⟩,
      rfl⟩⟩
  essSurj := ⟨fun Y =>
    have h : (Y.toFin ≫ nfinIso.inv) ≫ nfinIso.hom = Y.toFin := by simp
    let X : InfinityPreoperad.{u} :=
      { carrier := Y.toSSet
        proj := Y.toFin ≫ nfinIso.inv
        marked := Y.marked
        degenerate_mem := fun x => Y.degenerate_subset (σ_mem_degenerate _ _ _)
        isInertEdge := fun e he => (inert_nfinIso_hom_iff _).1
          ((congrArg (fun k : Y.toSSet ⟶ finPointedNerve => FinPointed.inert (k.app _ e).down.hom)
            h).mpr (Y.marked_inert e he)) }
    ⟨X, ⟨⟨⟨𝟙 _, fun _ h => h⟩, (Category.id_comp _).trans h.symm⟩,
      ⟨⟨𝟙 _, fun _ h => h⟩, (Category.id_comp _).trans h⟩, rfl, rfl⟩⟩⟩

end Published2.InfinityPreoperadSanity
