import Canon.Lemmas.Links2.WhitneyPath.Sweep
import Canon.Published2.WhitneyPath

/-!
# Tests for Whitney disks as paths of paths

Between two points the space of paths is the one of Mathlib.  The values of the path of a disk are
those of the disk on its horizontal chords.  Every path from the constant path at `x` to the
constant path at `y` comes from a Whitney disk, and two disks lie in one class exactly if their
paths are homotopic.  Another way of sweeping out the disk gives a homotopic path.
-/

namespace Published2.WhitneyPath.Test

open Metric HeegaardFloer

open scoped unitInterval

variable {X : Type*} [TopologicalSpace X] {Tα Tβ : Set X} {x y : X}

/-- The paths start in `Tβ` and end in `Tα`. -/
theorem pathSpace_ends (f : PathSpace Tα Tβ) : f.1 0 ∈ Tβ ∧ f.1 1 ∈ Tα :=
  f.2

/-- For two points the space is Mathlib's space of paths from one to the other. -/
def pathSpaceSingleton (x y : X) : PathSpace {y} {x} ≃ₜ Path x y where
  toFun f := ⟨f.1, f.2.1, f.2.2⟩
  invFun γ := ⟨γ, γ.source, γ.target⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_rng.2 continuous_subtype_val
  continuous_invFun := Continuous.subtype_mk continuous_induced_dom _

/-- There is a path that joins two points exactly if they lie in one path component. -/
theorem nonempty_pathSpace_iff : Nonempty (PathSpace {x} {y}) ↔ Joined x y :=
  (pathSpaceSingleton y x).toEquiv.nonempty_congr.trans ⟨Joined.symm, Joined.symm⟩

variable (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ)
  (u v : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u})

/-- The path of the disk at the time `t` runs through the chord at the height `sin (π (t - 1/2))`.
-/
theorem ofDisk_apply (t s : I) (z : closedBall (0 : ℂ) 1)
    (hz : (z : ℂ) = ⟨(2 * s - 1) * Real.cos (Real.pi * (t - 1 / 2)),
      Real.sin (Real.pi * (t - 1 / 2))⟩) : (ofDisk hx hy u t).1 s = u.1 z :=
  congrArg u.1 (Subtype.ext hz.symm)

/-- Every path in the space of paths, between the two constant paths, comes from a disk. -/
theorem ofDisk_surjective : Function.Surjective (ofDisk hx hy) := fun γ =>
  ⟨WhitneyPath.toDisk γ, WhitneyPath.toPath_toDisk γ⟩

/-- Two disks are in the same class exactly if their paths are homotopic. -/
theorem homotopic_ofDisk_iff : (ofDisk hx hy u).Homotopic (ofDisk hx hy v) ↔
    (Quot.mk _ u : WhitneyClass Tα Tβ x y) = Quot.mk _ v :=
  Path.Homotopic.Quotient.eq.symm.trans
    ((WhitneyPath.classEquiv hx hy).apply_eq_iff_eq (x := Quot.mk _ u) (y := Quot.mk _ v))

/-- The path is, up to homotopy, the same for every way of sweeping out the disk. -/
theorem homotopic_ofDisk {q : C(I × I, closedBall (0 : ℂ) 1)}
    (h0 : ∀ s, (q (0, s) : ℂ) = -Complex.I) (h1 : ∀ s, (q (1, s) : ℂ) = Complex.I)
    (hl : ∀ t, ‖(q (t, 0) : ℂ)‖ = 1 ∧ (q (t, 0) : ℂ).re ≤ 0)
    (hr : ∀ t, ‖(q (t, 1) : ℂ)‖ = 1 ∧ 0 ≤ (q (t, 1) : ℂ).re)
    {γ : Path (WhitneyPath.constArc x hx) (WhitneyPath.constArc y hy)}
    (hγ : ∀ t s, (γ t).1 s = u.1 (q (t, s))) : γ.Homotopic (ofDisk hx hy u) :=
  homotopic_toPath u h0 h1 hl hr hγ

/-- **The disk itself.** The identity of the disk is a Whitney disk from `-i` to `i` for the two
halves of the circle.  At the time `1/2` its path is the real diameter, from `-1` to `1`. -/
theorem exists_ofDisk_half : ∃ (x y : closedBall (0 : ℂ) 1)
    (hx : x ∈ {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).re} ∩
      {z | ‖(z : ℂ)‖ = 1 ∧ (z : ℂ).re ≤ 0})
    (hy : y ∈ {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1 ∧ 0 ≤ (z : ℂ).re} ∩
      {z | ‖(z : ℂ)‖ = 1 ∧ (z : ℂ).re ≤ 0})
    (h : IsWhitneyDisk _ _ x y (.id _)), (x : ℂ) = -Complex.I ∧ (y : ℂ) = Complex.I ∧
      ∀ s : I,
        ((ofDisk hx hy ⟨.id _, h⟩ ⟨1 / 2, by norm_num, by norm_num⟩).1 s : ℂ) = 2 * s - 1 := by
  refine ⟨⟨-Complex.I, by simp⟩, ⟨Complex.I, by simp⟩, by simp, by simp,
    ⟨fun z hz => Subtype.ext hz, fun z hz => Subtype.ext hz, fun z h h' => ⟨h, h'⟩,
      fun z h h' => ⟨h, h'⟩⟩, rfl, rfl, fun s => ?_⟩
  change (⟨(2 * s - 1) * Real.cos (Real.pi * (1 / 2 - 1 / 2)),
    Real.sin (Real.pi * (1 / 2 - 1 / 2))⟩ : ℂ) = _
  apply Complex.ext <;> simp

end Published2.WhitneyPath.Test
