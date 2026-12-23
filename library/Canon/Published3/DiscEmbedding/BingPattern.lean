/-
Ramified Bing doubles of the solid torus.
-/
import Canon.TopologicalFour.Skyscraper.BingWhitehead

/-!
# The ramified Bing double

A solid torus contains `n` parallel copies of itself, and each copy contains the standard Bing
double, two solid tori that clasp each other twice.

## Main definition

* `Published3.ramifiedBingTorus n i b`: the solid torus `b` of the Bing double in the parallel copy
  `i` of `n`.
-/

namespace Published3

open TopologicalFour

/-- The **ramified Bing double** of the solid torus `S¹ × D²`: the solid torus number `b` of the
standard Bing double in the parallel copy number `i` of `n`, as a map from the solid torus.  The
copies have the radius `1 / n` and lie side by side along the real axis of `D²`.

Original citation: Behrens, Kalmár, Kim, Powell, Ray, The Disc Embedding Theorem.
See more: Krushkal, Surgery and involutions on 4-manifolds, arXiv:math/0505394, Sections 1-2
Convention: one component at a time, with its parametrisation; the Bing double consists of the closed tubes of two flat ellipses in perpendicular planes. -/
noncomputable def ramifiedBingTorus (n : ℕ) (i : Fin n) (b : Fin 2) : C(SolidTorus, SolidTorus) :=
  (parallelCopy n i).comp (bingTube b)

end Published3
