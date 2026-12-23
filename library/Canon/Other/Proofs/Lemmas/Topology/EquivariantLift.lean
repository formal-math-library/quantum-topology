import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifts which commute with the deck transformations

For a covering by a simply connected space a map of the base is pulled back to maps of the
covering space. One of them commutes with all deck transformations when the map acts on loops by
conjugation with a path, and isotopies lift to maps of this kind.

## Main definitions

* `Canon.IsEquivariantLift`: a lift which commutes with the deck transformations.

## Main results

* `Canon.exists_deck`: the deck transformations are transitive on the fibres.
* `Canon.exists_isEquivariantLift`: an equivariant lift from a conjugating path.
* `Canon.exists_isEquivariantLift_homotopy`: homotopies from the identity lift equivariantly.
-/

noncomputable section

open Set Function Topology
open scoped unitInterval

namespace Canon

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] {p : E → X}

/-- `F` is a continuous lift of `f` which commutes with every continuous lift of the identity. -/
structure IsEquivariantLift (p : E → X) (f : X → X) (F : E → E) : Prop where
  continuous : Continuous F
  proj_apply : ∀ e, p (F e) = f (p e)
  comm : ∀ d : E → E, Continuous d → (∀ e, p (d e) = p e) → ∀ e, F (d e) = d (F e)

omit [TopologicalSpace X] in
/-- Equivariant lifts compose. -/
theorem IsEquivariantLift.comp {f g : X → X} {F G : E → E} (hF : IsEquivariantLift p f F)
    (hG : IsEquivariantLift p g G) : IsEquivariantLift p (f ∘ g) (F ∘ G) where
  continuous := hF.continuous.comp hG.continuous
  proj_apply e := by simp [hF.proj_apply, hG.proj_apply]
  comm d hd hp e := by simp [hF.comm d hd hp, hG.comm d hd hp]

/-- A homotopy from the identity lifts to one from the identity through equivariant lifts, which
stands still over points that never move. -/
theorem exists_isEquivariantLift_homotopy (hp : IsCoveringMap p) (H : C(I × X, X)) (h0 : ∀ x,
    H (0, x) = x) :
    ∃ K : C(I × E, E), (∀ e, K (0, e) = e) ∧
      (∀ t, IsEquivariantLift p (fun x => H (t, x)) fun e => K (t, e)) ∧
      ∀ e, (∀ t, H (t, p e) = p e) → ∀ t, K (t, e) = e := by
  let H' : C(I × E, X) :=
    ⟨fun z => H (z.1, p z.2), H.continuous.comp (continuous_fst.prodMk
      (hp.continuous.comp continuous_snd))⟩
  set K := hp.liftHomotopy H' (ContinuousMap.id E) fun e => h0 _
  have hK0 : ∀ e, K (0, e) = e := hp.liftHomotopy_zero _ _ _
  have hK : ∀ z, p (K z) = H (z.1, p z.2) := congrFun (hp.liftHomotopy_lifts _ _ _)
  have hslice : ∀ e, Continuous fun t => K (t, e) := fun e => by fun_prop
  refine ⟨K, hK0, fun t => ⟨by fun_prop, fun e => hK (t, e), fun d hd hpd e => ?_⟩,
    fun e he t => ?_⟩
  · exact congrFun (hp.eq_of_comp_eq (hslice (d e)) (hd.comp (hslice e))
      (funext fun s => by simp [hK, hpd]) 0 (by simp [hK0])) t
  · exact congrFun (hp.eq_of_comp_eq (hslice e) continuous_const
      (funext fun s => by simp [hK, he]) 0 (hK0 e)) t

variable [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] (hp : IsCoveringMap p)
include hp

/-- Two points of one fibre differ by a deck transformation. -/
theorem exists_deck {x y : E} (h : p x = p y) :
    ∃ d : E → E, Continuous d ∧ (∀ e, p (d e) = p e) ∧ d x = y :=
  let ⟨d, ⟨hd, hpd⟩, _⟩ := hp.existsUnique_continuousMap_lifts ⟨p, hp.continuous⟩ x y h.symm
  ⟨d, d.continuous, fun e => congrFun hpd e, hd⟩

omit [LocallyPathConnectedSpace E] in
/-- A lift which commutes at one point with every deck transformation is equivariant. -/
theorem isEquivariantLift_of_comm {f : X → X} {F : E → E} (hFc : Continuous F)
    (hF : ∀ e, p (F e) = f (p e)) (e₀ : E)
    (h : ∀ d : E → E, Continuous d → (∀ e, p (d e) = p e) → F (d e₀) = d (F e₀)) :
    IsEquivariantLift p f F where
  continuous := hFc
  proj_apply := hF
  comm d hd hpd := congrFun <| hp.eq_of_comp_eq (hFc.comp hd) (hd.comp hFc)
    (funext fun e => by simp [hF, hpd]) e₀ (h d hd hpd)

/-- A continuous map which acts on the loops at a point by conjugation with a path has an
equivariant lift, sending a point over the first end to that of the lifted path. -/
theorem exists_isEquivariantLift {f : C(X, X)} {e₀ : E} (γ : Path (p e₀) (f (p e₀)))
    (h : ∀ a : Path (p e₀) (p e₀), (γ.trans (a.map f.continuous)).Homotopic (a.trans γ)) :
    ∃ F : E → E, IsEquivariantLift p f F ∧
      F e₀ = hp.liftPath γ e₀ γ.source 1 := by
  set γl := hp.liftPath γ e₀ γ.source with hγl
  have hl : p ∘ γl = γ ∧ γl 0 = e₀ := (hp.eq_liftPath_iff' γ.source).1 rfl
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    (f.comp ⟨p, hp.continuous⟩) e₀ (γl 1)
    (by rw [show p (γl 1) = (p ∘ γl) 1 from rfl, hl.1, γ.target]; rfl)
  refine ⟨F, isEquivariantLift_of_comm hp F.continuous (congrFun hF) e₀ fun d hd hpd => ?_, hF0⟩
  obtain ⟨c⟩ := PathConnectedSpace.joined e₀ (d e₀)
  let γ' : Path e₀ (γl 1) := { toContinuousMap := γl, source' := hl.2, target' := rfl }
  let a : Path (p e₀) (p e₀) := (c.map hp.continuous).cast rfl (hpd e₀).symm
  let L₁ : Path e₀ (F (d e₀)) := γ'.trans ((c.map F.continuous).cast hF0.symm rfl)
  let L₂ : Path e₀ (d (γl 1)) := c.trans (γ'.map hd)
  have h₁ : p ∘ L₁ = γ.trans (a.map f.continuous) := funext fun t => by
    simp only [L₁, comp_apply, Path.trans_apply]
    split_ifs with ht
    · exact congrFun hl.1 _
    · exact congrFun hF _
  have h₂ : p ∘ L₂ = a.trans γ := funext fun t => by
    simp only [L₂, comp_apply, Path.trans_apply]
    split_ifs with ht
    · rfl
    · exact (hpd _).trans (congrFun hl.1 _)
  obtain ⟨H⟩ := h a
  have key := hp.liftPath_apply_one_eq_of_homotopicRel ⟨H⟩ e₀ (by simp) (by simp)
  rw [← (hp.eq_liftPath_iff' (Γ := (L₁ : C(I, E))) _).2 ⟨h₁, L₁.source⟩,
    ← (hp.eq_liftPath_iff' (Γ := (L₂ : C(I, E))) _).2 ⟨h₂, L₂.source⟩] at key
  rw [hF0]
  exact L₁.target.symm.trans (key.trans L₂.target)

end Canon

end
