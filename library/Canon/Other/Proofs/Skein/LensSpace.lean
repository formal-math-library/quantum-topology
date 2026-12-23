import Canon.Other.Proofs.Manifold.LensSpace.Manifold
import Canon.Other.Proofs.Skein.SolidTorus

/-!
# Core links in a lens space

The lens space contains the two solid tori, and so the parallel copies of either core.
-/

noncomputable section

open scoped Manifold

namespace Canon.LensSpace

/-- The `k`-fold cable by parallels of the `n`-framed core of the first solid torus of a lens space.


-/
def leftFramedCores (G : LensGluing) (n : ℤ) (k : ℕ) :
    FramedLink ((𝓡 1).prod 𝓘(ℝ, ℂ)) (LensSpace G) :=
  (SolidTorus.framedParallelCores n k).map contMDiff_left left_injective injective_mfderiv_left

/-- The `k`-fold cable by parallels of the `n`-framed core of the second solid torus of a lens
space.


-/
def rightFramedCores (G : LensGluing) (n : ℤ) (k : ℕ) :
    FramedLink ((𝓡 1).prod 𝓘(ℝ, ℂ)) (LensSpace G) :=
  (SolidTorus.framedParallelCores n k).map contMDiff_right right_injective injective_mfderiv_right

end Canon.LensSpace

end
