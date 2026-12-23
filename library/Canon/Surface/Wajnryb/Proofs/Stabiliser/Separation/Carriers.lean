/-
The free group of a punctured surface, the surface group, and the twists acting on them.
-/
import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterRigidity.SurfaceGroup
import Canon.Surface.Wajnryb.Proofs.Stabiliser.Separation.Circles
import Mathlib.Algebra.Group.End

/-!
# Twists as automorphisms

The standard surface group and the free group on its loops and arcs, the group of the surface less
a point, both carry a tuple, and a twist along a circle gives invertible endomorphisms of both.

## Main definitions

* `Surface.Wajnryb.puncturedTuple`, `Surface.Wajnryb.puncturedHom`: the free tuple.
* `Surface.Wajnryb.Circle.surfaceAut`, `Surface.Wajnryb.Circle.puncturedEnd`: the twists.

## Main results

* `Surface.Wajnryb.Circle.map_surfaceAut`, `Surface.Wajnryb.Circle.map_puncturedEnd`: their
  values on the tuples.
-/

open Canon.CharacterVariety.HandlebodyDensity
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)
open Canon.SurfaceWord (orientableWord)

namespace Surface.Wajnryb

variable {G : Type*} [Group G] {g : ℕ}

/-- A tuple without loops or arcs beyond the holes of the genus `g`. -/
def IsSupported (g : ℕ) (P : Tuple G) : Prop := ∀ k, g ≤ k → P.x k = 1 ∧ P.s k = 1

omit [Group G] in
/-- Tuples with the same entries are equal. -/
theorem tuple_ext {P Q : Tuple G} (hx : ∀ k, P.x k = Q.x k) (hs : ∀ k, P.s k = Q.s k) :
    P = Q := by
  obtain ⟨a, b⟩ := P
  obtain ⟨c, d⟩ := Q
  congr 1
  exacts [funext hx, funext hs]

/-- The group of the surface of genus `g` less a point, free on loops and arcs. -/
abbrev PuncturedGroup (g : ℕ) : Type := FreeGroup (Fin g × Bool)

/-- Its tuple. -/
def puncturedTuple (g : ℕ) : Tuple (PuncturedGroup g) where
  x k := if h : k < g then FreeGroup.of (⟨k, h⟩, false) else 1
  s k := if h : k < g then FreeGroup.of (⟨k, h⟩, true) else 1

/-- The free tuple has no entries beyond the holes. -/
theorem isSupported_puncturedTuple (g : ℕ) : IsSupported g (puncturedTuple g) := fun k hk => by
  simp [puncturedTuple, show ¬k < g by omega]

/-- The homomorphism with a given value on the free tuple. -/
def puncturedHom (g : ℕ) (P : Tuple G) : PuncturedGroup g →* G :=
  FreeGroup.lift fun b => bif b.2 then P.s b.1 else P.x b.1

/-- Its values. -/
theorem map_puncturedTuple {P : Tuple G} (hP : IsSupported g P) :
    (puncturedTuple g).map (puncturedHom g P) = P := by
  refine tuple_ext (fun k => ?_) fun k => ?_ <;>
    simp only [Tuple.map, puncturedTuple, puncturedHom, Function.comp_apply] <;> split_ifs with h
  · simp
  · simp [(hP k (not_lt.1 h)).1]
  · simp
  · simp [(hP k (not_lt.1 h)).2]

/-- Homomorphisms of the free group are decided on the tuple. -/
theorem puncturedHom_ext {f f' : PuncturedGroup g →* G}
    (h : (puncturedTuple g).map f = (puncturedTuple g).map f') : f = f' :=
  FreeGroup.ext_hom _ _ fun ⟨k, b⟩ => by
    cases b
    · simpa [Tuple.map, puncturedTuple] using congrFun (congrArg Tuple.x h) k
    · simpa [Tuple.map, puncturedTuple] using congrFun (congrArg Tuple.s h) k

/-- The standard tuple has no entries beyond the holes. -/
theorem isSupported_universalTuple (g : ℕ) : IsSupported g (universalTuple g) := fun k hk => by
  simp [universalTuple, ofStandard, show ¬k < g by omega]

/-- The values of a representation on the standard tuple. -/
theorem map_universalTuple {P : Tuple G} (hP : P.Relation g) (hs : IsSupported g P) :
    (universalTuple g).map (representationOfTuple P hP) = P := by
  obtain ⟨hx, hs'⟩ := universalTuple_map P hP
  refine tuple_ext (fun k => ?_) fun k => ?_ <;> rcases lt_or_ge k g with h | h
  · exact hx k h
  · simp [Tuple.map, (isSupported_universalTuple g k h).1, (hs k h).1]
  · exact hs' k h
  · simp [Tuple.map, (isSupported_universalTuple g k h).2, (hs k h).2]

/-- Homomorphisms of the surface group are decided on the tuple. -/
theorem surfaceHom_ext {f f' : SurfaceGroup g →* G}
    (h : (universalTuple g).map f = (universalTuple g).map f') : f = f' :=
  PresentedGroup.ext fun x => by
    have e := congrFun (standard_ofStandard g (PresentedGroup.of (rels := {orientableWord g}))) x
    rw [← e]
    show (f ∘ (universalTuple g).standard g) x = (f' ∘ (universalTuple g).standard g) x
    rw [← Tuple.standard_map, ← Tuple.standard_map, h]

namespace Circle

variable (σ : Circle)

/-- Powers of a twist compose on a tuple. -/
theorem map_comp {K : Type*} [Group K] (hσ : σ.Valid g) {U : Tuple K} {f f' : K →* K} {n k : ℤ}
    (hf : U.map f = σ.act g (σ.center U ^ n) U) (hf' : U.map f' = σ.act g (σ.center U ^ k) U) :
    U.map (f.comp f') = σ.act g (σ.center U ^ (k + n)) U := by
  have e : U.map (f.comp f') = (U.map f').map f := rfl
  rw [e, hf', ← act_map, map_zpow, ← center_map, hf,
    center_act hσ ((Commute.refl _).zpow_left n), act_act ((Commute.refl _).zpow_zpow k n),
    ← zpow_add]

variable {σ}

/-- The twist tuple has no entries beyond the holes. -/
theorem isSupported_act (hσ : σ.Valid g) (m : G) {P : Tuple G} (hP : IsSupported g P) :
    IsSupported g (σ.act g m P) := fun _ hk => σ.act_eq_one hσ hP hk

/-- The power `n` of a twist on the free group. -/
def puncturedEnd (g : ℕ) (σ : Circle) (n : ℤ) : PuncturedGroup g →* PuncturedGroup g :=
  puncturedHom g (σ.act g (σ.center (puncturedTuple g) ^ n) (puncturedTuple g))

/-- Its value on the tuple. -/
theorem map_puncturedEnd (hσ : σ.Valid g) (n : ℤ) : (puncturedTuple g).map (puncturedEnd g σ n) =
    σ.act g (σ.center (puncturedTuple g) ^ n) (puncturedTuple g) :=
  map_puncturedTuple (isSupported_act hσ _ (isSupported_puncturedTuple g))

/-- Opposite powers are inverse. -/
theorem puncturedEnd_comp_neg (hσ : σ.Valid g) (n : ℤ) :
    (puncturedEnd g σ n).comp (puncturedEnd g σ (-n)) = MonoidHom.id _ :=
  puncturedHom_ext <| by
    rw [map_comp σ hσ (map_puncturedEnd hσ n) (map_puncturedEnd hσ (-n)), neg_add_cancel,
      zpow_zero, act_one]
    rfl

/-- The power `n` of a twist on the surface group. -/
noncomputable def surfaceEnd (hσ : σ.Valid g) (n : ℤ) : SurfaceGroup g →* SurfaceGroup g :=
  representationOfTuple (σ.act g (σ.center (universalTuple g) ^ n) (universalTuple g))
    (relation_act hσ (isSupported_universalTuple g g le_rfl).2 ((Commute.refl _).zpow_left n)
      relation_universalTuple)

/-- Its value on the tuple. -/
theorem map_surfaceEnd (hσ : σ.Valid g) (n : ℤ) : (universalTuple g).map (surfaceEnd hσ n) =
    σ.act g (σ.center (universalTuple g) ^ n) (universalTuple g) :=
  map_universalTuple _ (isSupported_act hσ _ (isSupported_universalTuple g))

/-- Opposite powers are inverse. -/
theorem surfaceEnd_comp_neg (hσ : σ.Valid g) (n : ℤ) :
    (surfaceEnd hσ n).comp (surfaceEnd hσ (-n)) = MonoidHom.id _ :=
  surfaceHom_ext <| by
    rw [map_comp σ hσ (map_surfaceEnd hσ n) (map_surfaceEnd hσ (-n)), neg_add_cancel, zpow_zero,
      act_one]
    rfl

/-- A twist as an automorphism of the surface group. -/
noncomputable def surfaceAut (hσ : σ.Valid g) (n : ℤ) : MulAut (SurfaceGroup g) :=
  MonoidHom.toMulEquiv (surfaceEnd hσ n) (surfaceEnd hσ (-n))
    (by simpa using surfaceEnd_comp_neg hσ (-n)) (surfaceEnd_comp_neg hσ n)

/-- Its value on the tuple. -/
theorem map_surfaceAut (hσ : σ.Valid g) (n : ℤ) : (universalTuple g).map (surfaceAut hσ n) =
    σ.act g (σ.center (universalTuple g) ^ n) (universalTuple g) :=
  map_surfaceEnd hσ n

end Circle

end Surface.Wajnryb
