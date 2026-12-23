/-
Two curves on a surface that cross transversally in exactly one point.
-/
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Curves crossing once

Two curves on a surface *cross once* when they have exactly one common point and pass through
each other there.  The notion of this file is topological: it asks for a plane chart around the
common point in which the two curves are the two coordinate axes.  It is stated for subsets of an
arbitrary topological space, so that it applies to closed surfaces, punctured surfaces and
surfaces inside other spaces alike.

## Main definition

* `Surface.CrossOnce a b`: the subsets `a` and `b` meet in exactly one point and cross there
  transversally.
-/

open Topology

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-- The subsets `a` and `b` of the topological space `X` (two curves on a surface) *cross
transversally in exactly one point*: they have exactly one common point `x`, and some open
embedding `φ` of the plane `ℝ × ℝ` into `X` with `φ (0, 0) = x` straightens them, that is, the
points of the plane sent into `a` are those of the horizontal axis and the points sent into `b`
are those of the vertical axis.

See more: bullock-przytycki-multiplicative p.2
Convention: transversality is topological, the curves being the two axes in some plane chart; smooth curves with linearly independent tangent vectors at their only common point satisfy this. -/
def CrossOnce (a b : Set X) : Prop :=
  ∃ φ : ℝ × ℝ → X, IsOpenEmbedding φ ∧ a ∩ b = {φ (0, 0)} ∧
    φ ⁻¹' a = {p | p.2 = 0} ∧ φ ⁻¹' b = {p | p.1 = 0}

end Surface
