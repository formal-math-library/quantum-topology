import Canon.Other.Proofs.Lemmas.StableHomotopy.Cofibre
import Canon.Other.Proofs.Lemmas.StableHomotopy.TimedSuspension

/-!
# The boundary of a mapping cone on stable homotopy

Collapsing the target leaves the suspension of the source, which in each level maps to the next
level of the source by the adjoint structure map. These collapses commute with the structure maps
up to a quarter turn of two suspension coordinates, so they induce a boundary homomorphism from
the stable homotopy of the cone to that of the shift of the source, natural in the map.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

namespace Spectrum

open scoped unitInterval Topology
open CategoryTheory Topology.Homotopy

variable {E F E' F' : Spectrum} {k : ℤ}

/-- The map that collapses the target, read in a space by a map on the suspended source. -/
def coneFold {n : ℕ} {Z : Type} [TopologicalSpace Z] (φ : E ⟶ F) (S : C(I × E.space n, Z)) (z : Z)
    (hS : ∀ t x, (t = 0 ∨ t = 1 ∨ x = E.base n) → S (t, x) = z) : C(CofibreSpace φ n, Z) :=
  cofibreLift S (ContinuousMap.const _ z) (fun x => hS _ x (.inl rfl))
    (fun x => hS _ x (.inr (.inl rfl))) fun s => hS s _ (.inr (.inr rfl))

/-- The adjoint structure map as a map on the suspension. -/
def adjointSuspension (E : Spectrum) (n : ℕ) : C(I × E.space n, E.space (1 + n)) :=
  ⟨fun p => E.adjointApp n p.2 p.1,
    (E.continuous_adjointApp n).comp (continuous_snd.prodMk continuous_fst)⟩

theorem adjointSuspension_collapse (E : Spectrum) (n : ℕ) (t : I) (x : E.space n)
    (h : t = 0 ∨ t = 1 ∨ x = E.base n) : E.adjointSuspension n (t, x) = E.base (1 + n) := by
  rcases or_assoc.2 h with h | rfl
  · exact adjointApp_ends n x h
  · exact adjointApp_base n t

/-- The collapse of a level of the cone to the next level of the source. -/
def coneCollapse (φ : E ⟶ F) (n : ℕ) : C(CofibreSpace φ n, E.space (1 + n)) :=
  coneFold φ (E.adjointSuspension n) (E.base (1 + n)) (E.adjointSuspension_collapse n)

theorem coneCollapse_coneMap (φ : E ⟶ F) {n : ℕ} (s : I) (x : E.space n) :
    coneCollapse φ n (coneMap φ n (s, x)) = E.adjointApp n x s :=
  rfl

theorem coneCollapse_coneTarget (φ : E ⟶ F) {n : ℕ} (y : F.space n) :
    coneCollapse φ n (coneTarget φ n y) = E.base (1 + n) :=
  rfl

/-- The collapse of a loop in the cone. -/
def collapseLoop (φ : E ⟶ F) {n m : ℕ}
    (f : Ω^ (Fin m) ((cofibre φ).space n) ((cofibre φ).base n)) :
    Ω^ (Fin m) ((E.shift 1).space n) ((E.shift 1).base n) :=
  ⟨(coneCollapse φ n).comp f.1, fun y hy =>
    (congrArg (coneCollapse φ n) (f.2 y hy)).trans (coneCollapse_coneTarget φ _)⟩

theorem collapseLoop_homotopic (φ : E ⟶ F) {n m : ℕ}
    {f g : Ω^ (Fin m) ((cofibre φ).space n) ((cofibre φ).base n)} (h : GenLoop.Homotopic f g) :
    GenLoop.Homotopic (collapseLoop φ f) (collapseLoop φ g) :=
  h.elim fun H => ⟨H.compContinuousMap (coneCollapse φ n)⟩

/-- The collapse of a representative of the cone. -/
def Representative.collapse (φ : E ⟶ F) (a : (cofibre φ).Representative k) :
    (E.shift 1).Representative k :=
  ⟨a.index, a.dim, a.dim_eq, collapseLoop φ a.loop⟩

/-- The quarter turn between the two composites of a collapse with a structure map. -/
def collapseTurn (φ : E ⟶ F) (n : ℕ) (q : I × I) : C(CofibreSpace φ n, E.space (1 + n + 1)) :=
  coneFold φ ⟨fun p => E.adjointTurn n (((q.2, p.2), q.1), p.1),
      (E.continuous_adjointTurn n).comp (((continuous_const.prodMk continuous_snd).prodMk
        continuous_const).prodMk continuous_fst)⟩
    (E.base (1 + n + 1)) fun s x h =>
      E.adjointTurn_collapse n _ _ s x (by
        rcases or_assoc.2 h with h | h
        · exact .inr h
        · exact .inl (.inr (.inr h)))

theorem continuous_collapseTurn (φ : E ⟶ F) (n : ℕ) :
    Continuous fun p : (I × I) × CofibreSpace φ n => collapseTurn φ n p.1 p.2 :=
  continuous_of_cofibre
    ((E.continuous_adjointTurn n).comp ((((continuous_snd.comp continuous_fst).prodMk
      (continuous_snd.comp continuous_snd)).prodMk (continuous_fst.comp continuous_fst)).prodMk
        (continuous_fst.comp continuous_snd)))
    continuous_const

theorem collapseTurn_zero (φ : E ⟶ F) {n : ℕ} (t : I) (c : CofibreSpace φ n) :
    collapseTurn φ n (0, t) c =
      coneCollapse φ (n + 1) (cofibreStructure φ n (t, c)) := by
  induction c using cofibre_induction with
  | cone s x => exact E.adjointTurn_zero n t s x
  | target z => rfl

theorem collapseTurn_one (φ : E ⟶ F) {n : ℕ} (t : I) (c : CofibreSpace φ n) :
    collapseTurn φ n (1, t) c = E.structureMap (1 + n) (t, coneCollapse φ n c) := by
  induction c using cofibre_induction with
  | cone s x => exact E.adjointTurn_one n t s x
  | target z => exact (E.structureMap_collapse _ _ _ (.inr (.inr rfl))).symm

theorem collapseTurn_ends (φ : E ⟶ F) {n : ℕ} (u t : I) (ht : t = 0 ∨ t = 1)
    (c : CofibreSpace φ n) : collapseTurn φ n (u, t) c = E.base (1 + n + 1) := by
  induction c using cofibre_induction with
  | cone s x => exact E.adjointTurn_collapse n t u s x (.inl (ht.imp_right .inl))
  | target z => rfl

/-- A family of maps of a space moving the suspension coordinate gives a homotopy of loops. -/
theorem homotopic_of_turn {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] {x₀ : X} {z₀ : Z}
    {m : ℕ} (f : Ω^ (Fin m) X x₀) (Φ : C((I × I) × X, Z)) (g₀ g₁ : Ω^ (Fin (m + 1)) Z z₀)
    (h₀ : ∀ y, Φ ((0, y 0), f (Fin.tail y)) = g₀ y)
    (h₁ : ∀ y, Φ ((1, y 0), f (Fin.tail y)) = g₁ y)
    (hb : ∀ u t x, t = 0 ∨ t = 1 ∨ x = x₀ → Φ ((u, t), x) = z₀) : GenLoop.Homotopic g₀ g₁ := by
  have ht : Continuous fun q : I × (Fin (m + 1) → I) => Fin.tail q.2 :=
    continuous_pi fun i => (continuous_apply i.succ).comp continuous_snd
  refine ⟨⟨⟨⟨fun q => Φ ((q.1, q.2 0), f (Fin.tail q.2)), Φ.continuous.comp
    ((continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd)).prodMk
      (f.1.continuous.comp ht))⟩, h₀, h₁⟩, fun u y hy => Eq.trans ?_ (g₀.2 y hy).symm⟩⟩
  obtain ⟨i, hi⟩ := hy
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · exact hb _ _ _ (hi.imp_right .inl)
  · exact hb _ _ _ (.inr (.inr (f.2 _ ⟨j, hi⟩)))

/-- The quarter turn, as one continuous map. -/
def collapseTurnMap (φ : E ⟶ F) (n : ℕ) :
    C((I × I) × CofibreSpace φ n, E.space (1 + n + 1)) :=
  ⟨fun p => collapseTurn φ n p.1 p.2, continuous_collapseTurn φ n⟩

/-- The collapse commutes with suspension up to homotopy. -/
theorem homotopic_collapseLoop_suspend (φ : E ⟶ F) {n m : ℕ}
    (f : Ω^ (Fin m) ((cofibre φ).space n) ((cofibre φ).base n)) :
    GenLoop.Homotopic (collapseLoop φ ((cofibre φ).suspendLoop f))
      ((E.shift 1).suspendLoop (collapseLoop φ f)) :=
  homotopic_of_turn f (collapseTurnMap φ n) _ _ (fun y => collapseTurn_zero φ (y 0) _)
    (fun y => collapseTurn_one φ (y 0) _) fun u t c h => by
      rcases or_assoc.2 h with h | rfl
      · exact collapseTurn_ends φ u t h c
      · exact rfl

theorem Representative.collapse_suspend (φ : E ⟶ F) (a : (cofibre φ).Representative k) :
    Representative.AreHomotopic (a.suspend.collapse φ) (a.collapse φ).suspend := by
  obtain ⟨n, m, h, f⟩ := a
  exact ⟨n + 1, m + 1, by push_cast; omega, _, _, homotopic_collapseLoop_suspend φ f, rfl, rfl⟩

theorem Representative.collapse_suspendIter (φ : E ⟶ F) (a : (cofibre φ).Representative k) :
    ∀ j, Representative.AreHomotopic ((a.suspendIter j).collapse φ) ((a.collapse φ).suspendIter j)
  | 0 => .refl _
  | j + 1 => (collapse_suspend φ _).trans (((collapse_suspendIter φ a j).suspendIter 1))

/-- The boundary of the cone on classes. -/
def collapseClass (φ : E ⟶ F) (k : ℤ) :
    (cofibre φ).StableHomotopyGroup k → (E.shift 1).StableHomotopyGroup k :=
  Quot.lift (fun a => StableHomotopyGroup.mk (a.collapse φ)) <| by
    rintro a b (⟨_, _, h, _, _, H, rfl, rfl⟩ | rfl)
    · exact Quot.sound (.homotopic h (collapseLoop_homotopic φ H))
    · refine (Quot.sound (Step.suspend _)).trans ?_
      obtain ⟨n, m, h, f⟩ := a
      exact (Quot.sound (Step.homotopic _ (homotopic_collapseLoop_suspend φ f))).symm

/-- The boundary homomorphism of the cone. -/
def cofibreBoundary (φ : E ⟶ F) (k : ℤ) :
    (cofibre φ).StableHomotopyGroup k →+ (E.shift 1).StableHomotopyGroup k :=
  AddMonoidHom.mk' (collapseClass φ k) fun a b => by
    obtain ⟨c, n, m, h, f, g, rfl, rfl, -⟩ := exists_concatenation a b
    rw [mk_add_mk]
    refine Eq.trans ?_ (mk_add_mk h (collapseLoop φ f) (collapseLoop φ g)).symm
    exact congrArg (fun l => StableHomotopyGroup.mk (⟨n, m + 1, h, l⟩ :
      (E.shift 1).Representative k)) (GenLoop.ext _ _ fun y => apply_ite (coneCollapse φ n) _ _ _)

theorem cofibreBoundary_mk (φ : E ⟶ F) {n m : ℕ} (h : (m : ℤ) = n + k)
    (f : Ω^ (Fin m) ((cofibre φ).space n) ((cofibre φ).base n)) :
    cofibreBoundary φ k (.mk ⟨n, m, h, f⟩) = .mk ⟨n, m, h, collapseLoop φ f⟩ :=
  rfl

/-- The boundary is natural in the map. -/
theorem cofibreBoundary_natural {φ : E ⟶ F} {φ' : E' ⟶ F'} (a : E ⟶ E') (b : F ⟶ F')
    (w : φ ≫ b = a ≫ φ') (c : (cofibre φ).StableHomotopyGroup k) :
    cofibreBoundary φ' k (stableHomotopyMap (cofibreMap a b w) k c) =
      stableHomotopyMap (shiftMap a 1) k (cofibreBoundary φ k c) := by
  obtain ⟨n, m, h, f⟩ := c
  refine congrArg (fun g => StableHomotopyGroup.mk (⟨n, m, h, g⟩ : (E'.shift 1).Representative k))
    (GenLoop.ext _ _ fun y => ?_)
  show coneCollapse φ' n ((cofibreMap a b w).app n (f y)) =
    a.app (1 + n) (coneCollapse φ n (f y))
  induction (f y : CofibreSpace φ n) using cofibre_induction with
  | cone s x => exact (app_adjointApp a n x s).symm
  | target z => exact (a.map_base _).symm

/-- The boundary kills the classes that come from the target. -/
theorem cofibreBoundary_inclusion (φ : E ⟶ F) (c : F.StableHomotopyGroup k) :
    cofibreBoundary φ k (stableHomotopyMap (cofibreInclusion φ) k c) = 0 := by
  obtain ⟨n, m, h, f⟩ := c
  exact mk_const_eq h _

end Spectrum

end StableHomotopy

end Canon

end
