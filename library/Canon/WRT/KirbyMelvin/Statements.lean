/-
The invariant of Witten, Reshetikhin and Turaev at a primitive fourth root of unity and the
Rokhlin invariant: statements.
-/
import Canon.WRT.KirbyMelvin
import Canon.Manifold3.Rokhlin
import Canon.Manifold3.HomologySphere
import Canon.Bordism.Basic

/-!
# The invariant of Witten, Reshetikhin and Turaev of level four and the Rokhlin invariant

Two forms of a theorem of Kirby and Melvin.

* For an integral homology sphere `M` the invariant at `ζ = √-1`, normalised to be `1` on the
  3-sphere, is `(-1) ^ χ(M)`, where `χ(M)` is the Rokhlin invariant of `M` modulo `2`.
* For a closed oriented 3-manifold `M` the invariant of level `4` in the normalisation of Kirby
  and Melvin is the sum of `exp(-3πi μ(M, σ) / 8)` over the spin structures `σ` of `M`, where
  `μ(M, σ)` is the Rokhlin invariant of `σ` modulo `16`.
-/

open scoped Manifold ContDiff

namespace WRT

/-- The theorem of Kirby and Melvin on integral homology spheres.  Let `M` be an integral homology
sphere with an orientation `o`.  Then `M` has exactly one Rokhlin invariant `χ(M)` modulo `2`, and
the invariant `τ_4(M) = τ_{√-1}(M)` of Witten, Reshetikhin and Turaev, normalised so that the
3-sphere has the value `1`, is equal to `(-1) ^ χ(M)`: this number is a value of the invariant of
level `4` of `(M, o)`, and it is the only one.

The invariant is formed with a fourth root of `ζ = √-1`, and the statement holds for each of
them; in the variable `A` of the Kauffman bracket, `ζ^{1/4} = -A` and `ζ = A⁴`, and `-A` runs
through the fourth roots of `√-1` when `A` does.

Catalogue: qt-lem-4-m-as-1-rochlin-invariant
First proved or stated (we believe): Kirby, Melvin (1991), The 3-manifold invariants of Witten and Reshetikhin-Turaev for sl(2,C). -/
theorem isValue_four_iff_of_isIntegralHomologySphere (M : Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hM : Manifold3.IsIntegralHomologySphere (𝓡∂ 3) M) (o : Manifold.Orientation (𝓡∂ 3) M)
    (A : ℂˣ) (hA : (A : ℂ) ^ 4 = Complex.I) :
    (∃! c : ZMod 2, Manifold3.IsRokhlinInvariantMod2 o c) ∧
      ∀ c : ZMod 2, Manifold3.IsRokhlinInvariantMod2 o c →
        ∀ t : ℂ, IsValue 4 A M o t ↔ t = (-1) ^ c.val :=
  sorry

/-- The formula of Kirby and Melvin for the invariant of level four.  Let `M` be a closed
connected oriented 3-manifold, with orientation `o`, and let spin structures of `M` be taken at a
base frame `p₀`.  Then `M` has finitely many spin structures, each spin structure `σ` has exactly
one Rokhlin invariant `μ(M, σ)` modulo `16`, and the invariant `τ_4(M)` of Witten, Reshetikhin
and Turaev in the normalisation of Kirby and Melvin is the sum over the spin structures `σ` of
`M` of the numbers `exp(-3πi μ(M, σ) / 8)`: this sum is a value of the invariant of level `4` of
`(M, o)` in that normalisation, and it is the only one.

In the exponent the class `μ(M, σ)` is replaced by its representative between `0` and `15`; a
change of the representative by `16` multiplies the exponential by `exp(-6πi) = 1`.

Catalogue: qt-thm-order-4-quantum-su-2-invariant-via-the-rokhlin-invariant
Convention: the manifold is connected, since the invariant is defined by surgery on a framed link in the 3-sphere; spin structures are taken at a base frame `p₀`, and the statement is made for every `p₀`.
First proved or stated (we believe): Kirby–Melvin (1991), The 3-manifold invariants of Witten and Reshetikhin-Turaev for sl(2,C). -/
theorem isKirbyMelvinValue_four_iff_eq_sum_rokhlin (M : BordismB.ClosedOrientedManifold 3)
    [ConnectedSpace M.carrier] (p₀ : Manifold.OrientedFrameBundle M.orientation) :
    Finite (Manifold.SpinStructureB M.orientation p₀) ∧
      (∀ σ : Manifold.SpinStructureB M.orientation p₀,
        ∃! m : ZMod 16, Manifold3.IsRokhlinInvariant σ m) ∧
      ∀ μ : Manifold.SpinStructureB M.orientation p₀ → ZMod 16,
        (∀ σ : Manifold.SpinStructureB M.orientation p₀,
          Manifold3.IsRokhlinInvariant σ (μ σ)) →
          ∀ t : ℂ, IsKirbyMelvinValue 4 M.carrier M.orientation t ↔
            t = ∑ᶠ σ : Manifold.SpinStructureB M.orientation p₀,
              Complex.exp (-(3 * Real.pi * Complex.I * ((μ σ).val : ℂ)) / 8) :=
  sorry

end WRT
