import Canon.HeegaardFloer.Holomorphic.Orientation

/-!
# The signed number of holomorphic disks in a class

For a coherent system of orientations, the holomorphic disks of Maslov index one have signs. The
coefficients of the differentials of Heegaard Floer homology over the integers are made of the
signed numbers of the disks in single classes.

## Main definitions

* `Published2.HatFloer.classCount o J φ`: the signed number of disks in the class `φ`.
-/

open HeegaardFloer
open scoped Manifold ContDiff

namespace Published2.HatFloer

/-- The **signed number `#(M_J(φ) / ℝ)` of holomorphic disks in the class** `φ` of Whitney disks,
for a coherent system `o` of orientations and a path `J` of almost complex structures: the sum of
the signs `1` and `-1` of the `J`-holomorphic disks in the class, taken up to translation.

See more: ozsvath-szabo-holomorphic-disks p.34
Convention: for a class of Maslov index one and a generic path, where the disks are finitely many and have signs; a disk without sign counts zero, and an infinite sum reads zero. -/
noncomputable def classCount {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {Tα Tβ : Set X}
    (o : CoherentOrientation 𝒥 Tα Tβ) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    {x y : ↥(Tα ∩ Tβ)} (φ : WhitneyClass Tα Tβ (x : X) y) : ℤ :=
  ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ, o.diskSign J φ O

end Published2.HatFloer
