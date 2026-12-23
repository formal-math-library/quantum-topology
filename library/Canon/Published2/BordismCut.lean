/-
The decomposition of a cobordism at a regular value, and its two elementary halves.
-/
import Canon.Bordism.Decomposition
import Canon.Bordism.Morse
import Canon.Geometry.Manifold.Transversality
import Mathlib.Geometry.Manifold.ContMDiffMap

/-!
# Cutting a cobordism at a regular value

A smooth function `f` on a cobordism `W` and a regular value `t` of `f`, above the incoming and
below the outgoing end, cut `W` into two cobordisms, the part `f ≤ t` and the part `t ≤ f`.  When
`f` is a Morse function with exactly one critical point on either side of `t`, each of the two
parts is a cobordism with a Morse function that has a single critical point.

## Main definitions

* `Published2.BordismCut.LevelDecomposition f t`: the decompositions of a cobordism at the regular
  value `t` of the smooth function `f`.
* `Published2.BordismCut.Halves f t`: the two halves of a cobordism at the level `t` of a Morse
  function `f` with two critical points, each half with its own Morse function.
-/

open scoped Manifold ContDiff

namespace Published2.BordismCut

open BordismB

variable {m : ℕ} {M P : ClosedOrientedManifold m} {W : BordismB M P}

/-- A **decomposition of a cobordism at a regular value**.  Let `f` be a smooth real function on
the cobordism `W` from `M` to `P` and let `t` be a regular value of `f`.  A decomposition of `W`
at `t` consists of a cobordism from `M` to a closed oriented manifold `cut` and a cobordism from
`cut` to `P`, embedded in `W` so that `W` is their gluing along `cut`; the first piece is the part
`f ≤ t` of `W` and the second piece is the part `t ≤ f`.  So `cut` is the level set `f = t`,
oriented with its positive normal towards the second piece.

See more: kock-frobenius-algebras-2d-tqft-notes p.8
Convention: the function takes any real values; the source's `f` has values in `[0, 1]`, is `0` exactly on the incoming end and `1` exactly on the outgoing end. -/
structure LevelDecomposition (f : C^∞⟮𝓡∂ (m + 1), W.carrier; 𝓘(ℝ, ℝ), ℝ⟯) (t : ℝ) extends
    Decomposition W where
  isRegularValue : Manifold.IsRegularValue (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f t
  range_inclFirst : Set.range inclFirst = {x | f x ≤ t}
  range_inclSecond : Set.range inclSecond = {x | t ≤ f x}

/-- The **two halves of a cobordism at a regular level** between two critical points.  Let
`f : W → [0, 1]` be a Morse function adapted to the cobordism `W`.  Halves of `W` at the level `t`
are a decomposition of `W` at the regular value `t` of `f`, into the lower half `f ≤ t` and the
upper half `t ≤ f`, together with an adapted Morse function on each half: the function `f / t` on
the lower half and the function `(f - t) / (1 - t)` on the upper half.  Each of these two Morse
functions has exactly one critical point.

See more: standard textbooks
Convention: adapted Morse functions take the values `0` and `1` on the two ends, so the restrictions of `f` to the halves are rescaled from `[0, t]` and from `[t, 1]` to `[0, 1]`. -/
structure Halves (f : AdaptedMorseFunction W) (t : ℝ) extends
    LevelDecomposition (⟨f.toFun, f.contMDiff_toFun⟩ :
      C^∞⟮𝓡∂ (m + 1), W.carrier; 𝓘(ℝ, ℝ), ℝ⟯) t where
  /-- The Morse function of the lower half. -/
  lower : AdaptedMorseFunction first
  /-- The Morse function of the upper half. -/
  upper : AdaptedMorseFunction second
  apply_inclFirst : ∀ w, f.toFun (inclFirst w) = t * lower.toFun w
  apply_inclSecond : ∀ w, f.toFun (inclSecond w) = t + (1 - t) * upper.toFun w
  existsUnique_lower : ∃! w, Manifold.IsCriticalPoint (𝓡∂ (m + 1)) lower.toFun w
  existsUnique_upper : ∃! w, Manifold.IsCriticalPoint (𝓡∂ (m + 1)) upper.toFun w

end Published2.BordismCut
