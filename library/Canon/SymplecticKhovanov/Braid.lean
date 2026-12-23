/-
Smooth loops of centred configurations that represent braids.
-/
import Canon.Braid.Basic
import Canon.Braid.PlaneConfiguration
import Canon.Lemmas.Braid.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Braids as loops of centred configurations

A braid is realised by smooth motions of `m` distinct points of the plane with centre of mass
`0`, starting and ending, up to a permutation, at real points `t`.  Artin's generator, which
closes to a positive crossing, is the clockwise half twist of two neighbouring points; its inverse,
the counterclockwise one, closes to a negative crossing.  A product of braids is performed from
the right, so that monodromy is multiplicative.

## Main definitions

* `SymplecticKhovanov.IsBraidLoop t β γ`: the motion `γ` of the points `t` represents `β`.
* `SymplecticKhovanov.addTrivialStrands n`: the inclusion `β ↦ β × 1_n` of `Br_n` into `Br_{2n}`.
-/

open Braid Set
open scoped ContDiff

noncomputable section

namespace SymplecticKhovanov

variable {m : ℕ}

/-- The loop of a word in Artin's generators: its letters from the last to the first, a generator
as the clockwise half twist and an inverse of a generator as the counterclockwise one. -/
def wordLoop : List (Fin (m - 1) × Bool) → Path (planeBase m) (planeBase m)
  | [] => Path.refl _
  | (j, b) :: w => (wordLoop w).trans (if b then (halfTwistLoop j).symm else halfTwistLoop j)

/-- The motion `γ` of `m` points, for times in `[0, 1]`, is a smooth loop of centred
configurations at `μ`: it starts at `μ`, comes back to it as a set, and keeps the points distinct
with sum zero.

See more: seidel-smith-link-invariant-symplectic p.36
Convention: the points are ordered along the motion; its configurations are the underlying sets; the motion is smooth, where the source's paths may be piecewise smooth, so that transport has a velocity at every time: every class of those has a smooth representative. -/
def IsCentredLoop (μ : Fin m → ℂ) (γ : ℝ → Fin m → ℂ) : Prop :=
  ContDiff ℝ ∞ γ ∧ γ 0 = μ ∧ range (γ 1) = range μ ∧
    ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective (γ s) ∧ ∑ k, γ s k = 0

/-- The unordered configuration `a` is the set of the values of the tuple `μ`, which are
distinct.

See more: seidel-smith-link-invariant-symplectic p.36 -/
def IsConfigurationOf (μ : Fin m → ℂ) (a : UnorderedConfigurationSpace (Fin m) ℂ) : Prop :=
  ∃ h : Function.Injective μ, a = UnorderedConfigurationSpace.mk ⟨μ, h⟩

/-- The path `p` of unordered configurations is traced by the points of the motion `γ`: these run
continuously, for times in `[0, 1]`, and `p` consists of the sets of their positions.

See more: paris-braid-groups-artin p.7 ; seidel-smith-link-invariant-symplectic p.36 -/
def IsTraceOf {a b : UnorderedConfigurationSpace (Fin m) ℂ} (γ : ℝ → Fin m → ℂ) (p : Path a b) :
    Prop :=
  ContinuousOn γ (Icc 0 1) ∧ ∀ s : unitInterval, IsConfigurationOf (γ s) (p s)

/-- The motion `γ` is a smooth loop of centred configurations at the real points `t` in the class
of the braid `β`: its loop of configurations is homotopic to that of a word of `β`, carried from
`t` to the points `1, …, m` and back along the segment between these configurations.

See more: seidel-smith-link-invariant-symplectic p.37 ; seidel-smith-link-invariant-symplectic p.4 ; seidel-smith-link-invariant-symplectic p.42
Convention: a generator, whose closure has a positive crossing, is the clockwise half twist; the source's generator is its inverse, counterclockwise with a negative crossing; in a product the right factor runs first; the points `t` are meant increasing with sum zero; loops are smooth and centred. -/
def IsBraidLoop (t : Fin m → ℝ) (β : BraidGroup m) (γ : ℝ → Fin m → ℂ) : Prop :=
  IsCentredLoop (fun k => (t k : ℂ)) γ ∧
    ∃ (a : UnorderedConfigurationSpace (Fin m) ℂ) (p : Path a a) (seg : Path a (planeBase m))
      (w : List (Fin (m - 1) × Bool)),
      IsTraceOf γ p ∧
      IsTraceOf (fun s k => (1 - (s : ℂ)) * t k + (s : ℂ) * (k.val + 1)) seg ∧
      BraidGroup.mk m (FreeGroup.mk w) = β ∧
      p.Homotopic ((seg.trans (wordLoop w)).trans seg.symm)

/-- The inclusion `β ↦ β × 1_n` of the braids on `n` strands into those on `2n` strands, `β`
moving the first `n` strands: the generator with the index `i` goes to the one with index `i`.

See more: seidel-smith-link-invariant-symplectic p.4 -/
def addTrivialStrands (n : ℕ) : BraidGroup n →* BraidGroup (2 * n) :=
  BraidGroup.lift (fun i => BraidGroup.σ (n := 2 * n) ⟨i.val, by omega⟩)
    (fun _ _ h => BraidGroup.σ_comm h) (fun _ _ h => BraidGroup.σ_braid h)

end SymplecticKhovanov
