import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Homotopy.Path

universe u u₁ u₂ u₃ u₄

open Topology Topology.Homotopy unitInterval

namespace DeltaGeneratedQuillen

/-- A retract (in the arrow category of types) of a bijection is a bijection. -/
theorem bijective_of_retract {A : Type u₁} {B : Type u₂} {A' : Type u₃} {B' : Type u₄}
    {f : A → B} {g : A' → B'} (iA : A → A') (rA : A' → A) (iB : B → B') (rB : B' → B)
    (hA : ∀ a, rA (iA a) = a) (hB : ∀ b, rB (iB b) = b) (hi : ∀ a, g (iA a) = iB (f a))
    (hr : ∀ a', f (rA a') = rB (g a')) (hg : Function.Bijective g) : Function.Bijective f := by
  refine ⟨fun a b hab => ?_, fun b => ?_⟩
  · have h := hg.1 (by rw [hi, hi, hab] : g (iA a) = g (iA b))
    rw [← hA a, ← hA b, h]
  · obtain ⟨a', ha'⟩ := hg.2 (iB b)
    exact ⟨rA a', by rw [hr, ha', hB]⟩

section Maps

variable {X : Type u₁} {Y : Type u₂} {Z : Type u₃}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The loop `f ∘ p` at `y`, for an `n`-loop `p` at `x` and `f x = y`. -/
def loopMap (f : C(X, Y)) {x : X} {y : Y} (h : f x = y) (n : ℕ) (p : Ω^ (Fin n) X x) :
    Ω^ (Fin n) Y y :=
  ⟨f.comp p.1, fun t ht => (congrArg f (p.2 t ht)).trans h⟩

/-- `loopMap` on a point of the cube. -/
theorem loopMap_apply (f : C(X, Y)) {x : X} {y : Y} (h : f x = y) (n : ℕ)
    (p : Ω^ (Fin n) X x) (t : I^(Fin n)) : loopMap f h n p t = f (p t) :=
  rfl

/-- The map `πₙ(X, x) → πₙ(Y, y)` induced by `f : C(X, Y)` with `f x = y`. -/
def piMap (f : C(X, Y)) {x : X} {y : Y} (h : f x = y) (n : ℕ) : π_ n X x → π_ n Y y :=
  Quotient.map' (loopMap f h n) (fun _ _ ⟨H⟩ => ⟨H.compContinuousMap f⟩)

/-- `piMap` on the class of a loop. -/
theorem piMap_mk (f : C(X, Y)) {x : X} {y : Y} (h : f x = y) (n : ℕ) (p : Ω^ (Fin n) X x) :
    piMap f h n (Quotient.mk' p) = Quotient.mk' (loopMap f h n p) :=
  rfl

/-- The map `π₀X → π₀Y` induced by `f : C(X, Y)`. -/
def pi0Map (f : C(X, Y)) : ZerothHomotopy X → ZerothHomotopy Y :=
  ZerothHomotopy.lift (ZerothHomotopy.mk ∘ f) fun _ _ p => ZerothHomotopy.sound (p.map f.continuous)

/-- `pi0Map` on the class of a point. -/
theorem pi0Map_mk (f : C(X, Y)) (x : X) :
    pi0Map f (ZerothHomotopy.mk x) = ZerothHomotopy.mk (f x) :=
  rfl

/-- `piMap` does not depend on the maps beyond their equality. -/
theorem piMap_congr {f g : C(X, Y)} (e : f = g) {x : X} {y : Y} (hf : f x = y) (hg : g x = y)
    (n : ℕ) : piMap f hf n = piMap g hg n := by
  subst e
  rfl

/-- Functoriality of `piMap` under composition (any proof of the composite's basepoint
equation). -/
theorem piMap_comp (f : C(X, Y)) (g : C(Y, Z)) {x : X} {y : Y} {z : Z} (hf : f x = y)
    (hg : g y = z) (h : g.comp f x = z) (n : ℕ) :
    piMap g hg n ∘ piMap f hf n = piMap (g.comp f) h n := by
  funext γ
  induction γ using Quotient.inductionOn'
  rfl

/-- `piMap` of the identity at a point is the identity. -/
theorem piMap_id (x : X) (h : ContinuousMap.id X x = x) (n : ℕ) :
    piMap (ContinuousMap.id X) h n = id := by
  funext γ
  induction γ using Quotient.inductionOn'
  rfl

/-- Functoriality of `pi0Map` under composition. -/
theorem pi0Map_comp (f : C(X, Y)) (g : C(Y, Z)) : pi0Map g ∘ pi0Map f = pi0Map (g.comp f) := by
  funext γ
  induction γ using ZerothHomotopy.rec
  rfl

/-- `pi0Map` of the identity is the identity. -/
theorem pi0Map_id : pi0Map (ContinuousMap.id X) = id := by
  funext γ
  induction γ using ZerothHomotopy.rec
  rfl

/-- A homotopy fixed at `x` gives, for every `n`-loop `p` at `x`, a homotopy of `f ∘ p` to
`g ∘ p` fixed on the boundary of the cube. -/
def loopHomotopy {f g : C(X, Y)} {x : X} (H : f.HomotopyRel g {x}) (n : ℕ)
    (p : Ω^ (Fin n) X x) : (f.comp p.1).HomotopyRel (g.comp p.1) (Cube.boundary (Fin n)) where
  toHomotopy := H.toHomotopy.comp (ContinuousMap.Homotopy.refl p.1)
  prop' t c hc := by
    change H (t, p c) = f (p c)
    rw [GenLoop.boundary p c hc]
    exact H.eq_fst t rfl

/-- Homotopy invariance: `piMap` is unchanged along a homotopy fixed at the basepoint. -/
theorem piMap_eq_of_homotopyRel {f g : C(X, Y)} {x : X} {y : Y} (H : f.HomotopyRel g {x})
    (hf : f x = y) (hg : g x = y) (n : ℕ) : piMap f hf n = piMap g hg n := by
  funext γ
  induction γ using Quotient.inductionOn' with
  | h p => exact Quotient.sound ⟨loopHomotopy H n p⟩

/-- Homotopy invariance: `pi0Map` is unchanged along any homotopy. -/
theorem pi0Map_eq_of_homotopy {f g : C(X, Y)} (H : f.Homotopy g) : pi0Map f = pi0Map g := by
  funext γ
  induction γ using ZerothHomotopy.rec with
  | mk x => exact ZerothHomotopy.sound (H.evalAt x)

end Maps

section Retract

variable {X : Type u₁} {Y : Type u₂} {X' : Type u₃} {Y' : Type u₄}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']

/-- A retract of a map bijective on `π₀` is bijective on `π₀`. -/
theorem bijective_pi0Map_of_retract {f : C(X, Y)} {g : C(X', Y')} (iX : C(X, X'))
    (rX : C(X', X)) (iY : C(Y, Y')) (rY : C(Y', Y)) (hX : rX.comp iX = ContinuousMap.id X)
    (hY : rY.comp iY = ContinuousMap.id Y) (hi : g.comp iX = iY.comp f)
    (hr : f.comp rX = rY.comp g) (hg : Function.Bijective (pi0Map g)) :
    Function.Bijective (pi0Map f) := by
  refine bijective_of_retract (pi0Map iX) (pi0Map rX) (pi0Map iY) (pi0Map rY)
    (fun a => (congrFun (pi0Map_comp iX rX) a).trans (by rw [hX, pi0Map_id]; rfl))
    (fun b => (congrFun (pi0Map_comp iY rY) b).trans (by rw [hY, pi0Map_id]; rfl))
    (fun a => (congrFun (pi0Map_comp iX g) a).trans
      ((congrFun (congrArg pi0Map hi) a).trans (congrFun (pi0Map_comp f iY) a).symm))
    (fun a => (congrFun (pi0Map_comp rX f) a).trans
      ((congrFun (congrArg pi0Map hr) a).trans (congrFun (pi0Map_comp g rY) a).symm)) hg

/-- A retract of a map bijective on `πₙ` at `iX x` is bijective on `πₙ` at `x`. -/
theorem bijective_piMap_of_retract {f : C(X, Y)} {g : C(X', Y')} (iX : C(X, X'))
    (rX : C(X', X)) (iY : C(Y, Y')) (rY : C(Y', Y)) (hX : rX.comp iX = ContinuousMap.id X)
    (hY : rY.comp iY = ContinuousMap.id Y) (hi : g.comp iX = iY.comp f)
    (hr : f.comp rX = rY.comp g) (x : X) (n : ℕ)
    (hg : Function.Bijective (piMap g (x := iX x) rfl n)) :
    Function.Bijective (piMap f (x := x) rfl n) := by
  have hxX : rX (iX x) = x := DFunLike.congr_fun hX x
  have hxi : iY (f x) = g (iX x) := (DFunLike.congr_fun hi x).symm
  have hxr : rY (g (iX x)) = f x := by rw [← hxi]; exact DFunLike.congr_fun hY (f x)
  have hfX : f (rX (iX x)) = f x := congrArg f hxX
  refine bijective_of_retract (piMap iX rfl n) (piMap rX hxX n) (piMap iY hxi n)
    (piMap rY hxr n)
    (fun a => (congrFun (piMap_comp iX rX rfl hxX hxX n) a).trans
      (congrFun ((piMap_congr hX hxX rfl n).trans (piMap_id x rfl n)) a))
    (fun b => (congrFun (piMap_comp iY rY hxi hxr (DFunLike.congr_fun hY (f x)) n) b).trans
      (congrFun ((piMap_congr hY (DFunLike.congr_fun hY (f x)) rfl n).trans
        (piMap_id (f x) rfl n)) b))
    (fun a => (congrFun (piMap_comp iX g rfl rfl rfl n) a).trans
      ((congrFun (piMap_congr hi rfl hxi n) a).trans
        (congrFun (piMap_comp f iY rfl hxi hxi n) a).symm))
    (fun a => (congrFun (piMap_comp rX f hxX rfl hfX n) a).trans
      ((congrFun (piMap_congr hr hfX hxr n) a).trans
        (congrFun (piMap_comp g rY rfl hxr hxr n) a).symm)) hg

end Retract

/-- P1, functoriality: `π₀` and `πₙ` preserve composites and identities. -/
def P1_functorial : Prop :=
  ∀ (X Y Z : Type u) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)),
    pi0Map g ∘ pi0Map f = pi0Map (g.comp f) ∧ pi0Map (ContinuousMap.id X) = id ∧
      ∀ (x : X) (y : Y) (z : Z) (hf : f x = y) (hg : g y = z) (h : g.comp f x = z) (n : ℕ),
        piMap g hg n ∘ piMap f hf n = piMap (g.comp f) h n ∧
          piMap (ContinuousMap.id X) (x := x) rfl n = id

/-- P1, homotopy invariance: homotopic maps agree on `π₀`; maps homotopic rel the basepoint
agree on every `πₙ`. -/
def P1_homotopyInvariant : Prop :=
  ∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] (f g : C(X, Y)),
    (f.Homotopic g → pi0Map f = pi0Map g) ∧
      ∀ (x : X) (y : Y) (hf : f x = y) (hg : g x = y), f.HomotopicRel g {x} →
        ∀ n : ℕ, piMap f hf n = piMap g hg n

/-- P1, functoriality, proved. -/
theorem p1_functorial : P1_functorial.{u} := by
  intro X Y Z _ _ _ f g
  exact ⟨pi0Map_comp f g, pi0Map_id, fun x _ _ hf hg h n =>
    ⟨piMap_comp f g hf hg h n, piMap_id x rfl n⟩⟩

/-- P1, homotopy invariance, proved. -/
theorem p1_homotopyInvariant : P1_homotopyInvariant.{u} := by
  intro X Y _ _ f g
  refine ⟨fun ⟨H⟩ => pi0Map_eq_of_homotopy H, fun x y hf hg hH n => ?_⟩
  obtain ⟨H⟩ := hH
  exact piMap_eq_of_homotopyRel H hf hg n

end DeltaGeneratedQuillen
