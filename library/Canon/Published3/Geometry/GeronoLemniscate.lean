/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The lemniscate of Gerono

The lemniscate of Gerono is the figure eight `x⁴ = a² (x² - y²)`, with the parametrisation
`x = a sin φ`, `y = a sin φ cos φ`.  It is used here as a closed curve in the complex plane with any
node, width and height.

## Main definitions

* `Published3.geronoLemniscate m w h`: the figure eight with node `m`, half width `w` and half
  height `h`, with period one.
-/

namespace Published3

/-- The lemniscate of Gerono, the figure eight curve `x = sin φ`, `y = sin φ cos φ`, stretched to
half width `w` and half height `h` and moved to the node `m`, as a closed curve of period one in the
complex plane: at the time `t` the point `m + w sin (2πt) + i h sin (4πt)`.

Original citation: Lawrence, A Catalog of Special Plane Curves.
See more: standard notion (Wikipedia, Lemniscate of Gerono)
Convention: the curve itself, `x⁴ = a² (x² - y²)`, has `w = a` and `h = a / 2`; other values of `w` and `h` stretch it along the two axes. -/
noncomputable def geronoLemniscate (m : ℂ) (w h : ℝ) (t : ℝ) : ℂ :=
  m + ⟨w * Real.sin (2 * Real.pi * t), h * Real.sin (4 * Real.pi * t)⟩

end Published3
