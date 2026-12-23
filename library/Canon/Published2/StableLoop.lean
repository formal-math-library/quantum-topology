/-
Loops in the spaces of a spectrum, up to suspension.
-/
import Canon.AlgebraicTopology.StableHomotopy.Spectrum

/-!
# Stable properties of loops

The homotopy group `π_n X` of a spectrum `X` is the colimit of the groups `π_(n+k) (X_k)`, so that a
loop `[0, 1]^m → X_k` represents an element of `π_(m-k) X`.  The notions of this file say, for loops
of any dimension in any level, when this element is zero and when it comes from another spectrum.

## Main definitions

* `Published2.StableLoop.suspend γ j`: the `j`-fold suspension of a loop `γ` in a level of a
  spectrum.
* `Published2.StableLoop.IsNull γ`: the loop `γ` represents zero.
* `Published2.StableLoop.Lifts f γ`: the element that `γ` represents is in the image of `f`.
-/

universe u

open CategoryTheory

namespace Published2.StableLoop

variable {X Y : SequentialSpectrum.{u}} {k m : ℕ}

/-- The **iterated suspension** of a loop `γ : [0, 1]^m → X_k` in a level of a spectrum: the loop
`[0, 1]^(m+j) → X_(k+j)` that arises from `γ` in `j` steps.  One step is the suspension of a loop,
followed by the structure map of the spectrum.

See more: hss-symmetric-spectra p.23
Convention: the page has one step, on homotopy classes; here it is repeated, and applied to the loops themselves; the new coordinates of the cube come first. -/
def suspend (γ : GenLoop (Fin m) (X.space k) (X.base k)) :
    ∀ j, GenLoop (Fin (m + j)) (X.space (k + j)) (X.base (k + j))
  | 0 => γ
  | j + 1 => X.suspendLoop (k + j) (m + j) (suspend γ j)

/-- The loop `γ : [0, 1]^m → X_k` is **stably null**: some iterated suspension of it is homotopic to
the constant loop, relative to the boundary of the cube.  This means that `γ` represents zero in the
colimit `π_(m-k) X` of the groups `π_(m+j) (X_(k+j))`.

See more: hss-symmetric-spectra p.23
Convention: the dimension `m` of the cube may be `0`, and then `γ` is a point of `X_k`. -/
def IsNull (γ : GenLoop (Fin m) (X.space k) (X.base k)) : Prop :=
  ∃ j, GenLoop.Homotopic (suspend γ j) GenLoop.const

/-- The loop `γ : [0, 1]^m → Y_k` **lifts stably** along the map `f : X → Y` of spectra: some
iterated suspension of it is homotopic, relative to the boundary of the cube, to the image of a loop
in `X`.  This means that the element of `π_(m-k) Y` represented by `γ` is in the image of
`π_(m-k) X`.

See more: hss-symmetric-spectra p.23
Convention: the dimension `m` of the cube may be `0`, and then `γ` is a point of `Y_k`. -/
def Lifts (f : X ⟶ Y) (γ : GenLoop (Fin m) (Y.space k) (Y.base k)) : Prop :=
  ∃ j, ∃ δ : GenLoop (Fin (m + j)) (X.space (k + j)) (X.base (k + j)),
    GenLoop.Homotopic (f.mapLoop (k + j) δ) (suspend γ j)

end Published2.StableLoop
