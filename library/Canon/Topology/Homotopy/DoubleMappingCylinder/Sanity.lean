import Canon.Topology.Homotopy.DoubleMappingCylinder
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Maps.Basic

/-!
# Tests for the double mapping cylinder

The two ends of the cylinder are glued as the source says; maps out of the double mapping
cylinder are given by, and determined by, their restrictions to `Y`, `W` and the cylinder, and
are continuous exactly when these are; `Y` and `W` embed disjointly and the open cylinder is not
glued to anything; for two identity maps the result is the cylinder, and for the empty space it
is the disjoint union of `Y` and `W`.
-/

namespace DoubleMappingCylinder

open unitInterval

universe u v w t

variable {X : Type u} {Y : Type v} {W : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace W] (f : C(X, Y)) (g : C(X, W))

section Gluing

/-- The end `X × {0}` of the cylinder is glued onto `Y` by `f`. -/
theorem cyl_zero (x : X) : cyl f g (x, 0) = inl f g (f x) :=
  Quot.sound (Or.inl ⟨x, rfl, rfl⟩)

/-- The end `X × {1}` of the cylinder is glued onto `W` by `g`. -/
theorem cyl_one (x : X) : cyl f g (x, 1) = inr f g (g x) :=
  Quot.sound (Or.inr ⟨x, rfl, rfl⟩)

/-- Every point of the double mapping cylinder comes from the cylinder, from `Y` or from `W`. -/
theorem exists_rep (z : DoubleMappingCylinder f g) :
    (∃ p, cyl f g p = z) ∨ (∃ y, inl f g y = z) ∨ ∃ w, inr f g w = z := by
  induction z using Quot.ind with
  | mk s =>
    rcases s with p | y | w
    · exact Or.inl ⟨p, rfl⟩
    · exact Or.inr (Or.inl ⟨y, rfl⟩)
    · exact Or.inr (Or.inr ⟨w, rfl⟩)

end Gluing

section Universal

variable {T : Type t} [TopologicalSpace T]

/-- Maps `a` on `Y`, `b` on `W` and `H` on the cylinder that agree on the two ends,
`H (x, 0) = a (f x)` and `H (x, 1) = b (g x)`, come from a map out of the double mapping
cylinder. -/
theorem exists_desc (a : C(Y, T)) (b : C(W, T)) (H : C(X × I, T))
    (h₀ : ∀ x, H (x, 0) = a (f x)) (h₁ : ∀ x, H (x, 1) = b (g x)) :
    ∃ φ : C(DoubleMappingCylinder f g, T),
      φ.comp (inl f g) = a ∧ φ.comp (inr f g) = b ∧ φ.comp (cyl f g) = H :=
  ⟨⟨Quot.lift (Sum.elim H (Sum.elim a b)) (by
      rintro _ _ (⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩)
      · exact h₀ x
      · exact h₁ x),
    continuous_quot_lift _ (H.continuous.sumElim (a.continuous.sumElim b.continuous))⟩,
    rfl, rfl, rfl⟩

/-- A map out of the double mapping cylinder is determined by its restrictions to `Y`, to `W`
and to the cylinder. -/
theorem hom_ext {φ ψ : C(DoubleMappingCylinder f g, T)}
    (hl : φ.comp (inl f g) = ψ.comp (inl f g)) (hr : φ.comp (inr f g) = ψ.comp (inr f g))
    (hc : φ.comp (cyl f g) = ψ.comp (cyl f g)) : φ = ψ := by
  ext z
  rcases exists_rep f g z with ⟨p, rfl⟩ | ⟨y, rfl⟩ | ⟨w, rfl⟩
  · exact DFunLike.congr_fun hc p
  · exact DFunLike.congr_fun hl y
  · exact DFunLike.congr_fun hr w

/-- The topology is the quotient topology: a function out of the double mapping cylinder is
continuous exactly when its restrictions to the cylinder, to `Y` and to `W` are. -/
theorem continuous_iff (φ : DoubleMappingCylinder f g → T) :
    Continuous φ ↔
      Continuous (φ ∘ cyl f g) ∧ Continuous (φ ∘ inl f g) ∧ Continuous (φ ∘ inr f g) := by
  constructor
  · intro h
    exact ⟨h.comp (cyl f g).continuous, h.comp (inl f g).continuous, h.comp (inr f g).continuous⟩
  · rintro ⟨hc, hl, hr⟩
    have h : Continuous (φ ∘ Quot.mk (Glue f g)) := by
      have e : φ ∘ Quot.mk (Glue f g) = Sum.elim (φ ∘ cyl f g) (Sum.elim (φ ∘ inl f g) (φ ∘ inr f g)) := by
        funext s
        rcases s with p | y | w <;> rfl
      rw [e]
      exact hc.sumElim (hl.sumElim hr)
    exact isQuotientMap_quot_mk.continuous_iff.2 h

end Universal

section Separation

/-- The height of a point: `0` on `Y`, `1` on `W` and `t` at the point `(x, t)` of the
cylinder. -/
theorem exists_height :
    ∃ h : C(DoubleMappingCylinder f g, I),
      (∀ y, h (inl f g y) = 0) ∧ (∀ w, h (inr f g w) = 1) ∧ ∀ x t, h (cyl f g (x, t)) = t := by
  obtain ⟨h, hl, hr, hc⟩ := exists_desc f g (ContinuousMap.const Y (0 : I))
    (ContinuousMap.const W (1 : I)) ⟨Prod.snd, continuous_snd⟩ (fun _ => rfl) fun _ => rfl
  exact ⟨h, fun y => DFunLike.congr_fun hl y, fun w => DFunLike.congr_fun hr w,
    fun x t => DFunLike.congr_fun hc (x, t)⟩

/-- The points of `Y` and the points of `W` are not glued to each other. -/
theorem inl_ne_inr (y : Y) (w : W) : inl f g y ≠ inr f g w := fun e => by
  obtain ⟨h, hl, hr, -⟩ := exists_height f g
  have := congrArg h e
  rw [hl, hr] at this
  exact zero_ne_one this

/-- A point `(x, t)` of the cylinder with `0 < t` is not glued to a point of `Y`. -/
theorem cyl_ne_inl (x : X) (t : I) (y : Y) (ht : 0 < t) : cyl f g (x, t) ≠ inl f g y := fun e => by
  obtain ⟨h, hl, -, hc⟩ := exists_height f g
  have := congrArg h e
  rw [hl, hc] at this
  exact ht.ne' this

/-- A point `(x, t)` of the cylinder with `t < 1` is not glued to a point of `W`. -/
theorem cyl_ne_inr (x : X) (t : I) (w : W) (ht : t < 1) : cyl f g (x, t) ≠ inr f g w := fun e => by
  obtain ⟨h, -, hr, hc⟩ := exists_height f g
  have := congrArg h e
  rw [hr, hc] at this
  exact ht.ne this

/-- No two points of `Y` are glued together. -/
theorem inl_injective : Function.Injective (inl f g) := by
  intro y y' h
  let r : DoubleMappingCylinder f g → Option Y :=
    Quot.lift (Sum.elim (fun p => if p.2 = 0 then some (f p.1) else none)
      (Sum.elim some fun _ => none)) (by
      rintro _ _ (⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩) <;> simp)
  exact Option.some_injective _ (congrArg r h)

/-- No two points of `W` are glued together. -/
theorem inr_injective : Function.Injective (inr f g) := by
  intro w w' h
  let r : DoubleMappingCylinder f g → Option W :=
    Quot.lift (Sum.elim (fun p => if p.2 = 1 then some (g p.1) else none)
      (Sum.elim (fun _ => none) some)) (by
      rintro _ _ (⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩) <;> simp)
  exact Option.some_injective _ (congrArg r h)

/-- A point `(x, t)` of the cylinder with `0 < t < 1` is glued to no other point of the
cylinder. -/
theorem eq_of_cyl_eq {p q : X × I} (h : cyl f g p = cyl f g q) (h0 : 0 < p.2) (h1 : p.2 < 1) :
    p = q := by
  classical
  let r : DoubleMappingCylinder f g → Option (X × I) :=
    Quot.lift (Sum.elim (fun p => if 0 < p.2 ∧ p.2 < 1 then some p else none) fun _ => none) (by
      rintro _ _ (⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩) <;> simp)
  have e : r (cyl f g p) = r (cyl f g q) := congrArg r h
  have ep : r (cyl f g p) = some p := if_pos ⟨h0, h1⟩
  have eq : r (cyl f g q) = if 0 < q.2 ∧ q.2 < 1 then some q else none := rfl
  rw [ep, eq] at e
  split_ifs at e with hq
  exact Option.some_injective _ e

end Separation

section Examples

/-- Example: for two identity maps the double mapping cylinder is the cylinder `X × I`. -/
theorem exists_homeomorph_cylinder :
    ∃ e : DoubleMappingCylinder (ContinuousMap.id X) (ContinuousMap.id X) ≃ₜ X × I,
      ∀ p, e (cyl _ _ p) = p := by
  obtain ⟨φ, hl, hr, hc⟩ := exists_desc (ContinuousMap.id X) (ContinuousMap.id X)
    (⟨fun x => (x, 0), by fun_prop⟩ : C(X, X × I)) ⟨fun x => (x, 1), by fun_prop⟩
    (ContinuousMap.id _) (fun _ => rfl) fun _ => rfl
  refine ⟨{ toFun := φ
            invFun := cyl _ _
            left_inv := fun z => ?_
            right_inv := fun p => DFunLike.congr_fun hc p
            continuous_toFun := φ.continuous
            continuous_invFun := ContinuousMap.continuous _ }, fun p => DFunLike.congr_fun hc p⟩
  rcases exists_rep _ _ z with ⟨p, rfl⟩ | ⟨y, rfl⟩ | ⟨w, rfl⟩
  · exact congrArg _ (DFunLike.congr_fun hc p)
  · exact (congrArg _ (DFunLike.congr_fun hl y)).trans (cyl_zero _ _ y)
  · exact (congrArg _ (DFunLike.congr_fun hr w)).trans (cyl_one _ _ w)

/-- Example: for the empty space `X` the double mapping cylinder is the disjoint union of `Y`
and `W`. -/
theorem exists_homeomorph_sum [IsEmpty X] :
    ∃ e : DoubleMappingCylinder f g ≃ₜ Y ⊕ W,
      (∀ y, e (inl f g y) = .inl y) ∧ ∀ w, e (inr f g w) = .inr w := by
  obtain ⟨φ, hl, hr, -⟩ := exists_desc f g (⟨Sum.inl, continuous_inl⟩ : C(Y, Y ⊕ W))
    ⟨Sum.inr, continuous_inr⟩
    ⟨fun p => isEmptyElim p.1, continuous_of_const fun p => isEmptyElim p.1⟩
    (fun x => isEmptyElim x) fun x => isEmptyElim x
  refine ⟨{ toFun := φ
            invFun := Sum.elim (inl f g) (inr f g)
            left_inv := fun z => ?_
            right_inv := fun s => ?_
            continuous_toFun := φ.continuous
            continuous_invFun := (inl f g).continuous.sumElim (inr f g).continuous },
    fun y => DFunLike.congr_fun hl y, fun w => DFunLike.congr_fun hr w⟩
  · rcases exists_rep f g z with ⟨p, rfl⟩ | ⟨y, rfl⟩ | ⟨w, rfl⟩
    · exact isEmptyElim p.1
    · exact congrArg _ (DFunLike.congr_fun hl y)
    · exact congrArg _ (DFunLike.congr_fun hr w)
  · rcases s with y | w
    · exact DFunLike.congr_fun hl y
    · exact DFunLike.congr_fun hr w

end Examples

end DoubleMappingCylinder
