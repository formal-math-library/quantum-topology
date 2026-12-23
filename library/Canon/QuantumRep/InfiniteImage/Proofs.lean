/-
Infinite image of the quantum representations of the mapping class group of a closed surface:
proof.
-/
import Canon.QuantumRep.InfiniteImage.Statements
import Canon.Lemmas.QuantumRep.InfiniteImage.Range
import Canon.Lemmas.QuantumRep.InfiniteImage.Standard
import Canon.Lemmas.QuantumRep.InfiniteImage.Transport
import Canon.Lemmas.Surface.SmoothClassification

/-!
# Infinite image of the quantum representations of closed surfaces: proof
-/

open scoped Manifold ContDiff

namespace QuantumRep

/-- **Infinite image of the quantum representations** (Funar, Masbaum): proof.

Route: Masbaum's element of infinite order, written with skeins. The surface is carried to the
standard surface of its genus by `Surface.exists_diffeomorph_standard_of_isOfType`, and a mapping
class acting with infinite order is transported back by
`exists_actsWithInfiniteOrder_of_diffeomorph`. On the standard surface
`exists_actsWithInfiniteOrder_standard` gives the class: the product of the twist about a neck of
the handlebody with the twist about a bridge between two holes, or with its inverse. Each twist
turns two parallel strands of a flat link once about each other, and the Kauffman relation at the
crossings gives the class of the twisted link (`Skein.SkeinModule.exists_mk_twistedPair_eq_opens`);
so the two twists act on the classes of the flat links round the neck and round the holes by the
matrices of the full twist of two strands (`Surface.StandardModel.map_neckTwist_mk_neckAnnulus`,
`Surface.StandardModel.map_bridgeTwist_mk_holeAnnuli`), the product has no positive power equal to
one when the order of `A⁴` is not `1`, `2`, `3`, `4`, `6` or `10`
(`exists_mul_pow_ne_of_twistMatrices`), and the classes are independent modulo the radical by the
Kauffman brackets with links outside the handlebody
(`exists_actsWithInfiniteOrder_of_twistMatrices`). When `A⁴` has the order `10` the same twists are
taken on three classes, one of them with three strands through the bridge, whose full twist is
`Skein.TripleTwist.IsTripleSetting.exists_mk_tripleTwist`
(`exists_actsWithInfiniteOrder_standard_ten`). Finally `infinite_range_rep_of_actsWithInfiniteOrder`
passes from the action on skeins to the image of the representation. Departure: the source works in
the coloured basis of a sphere with four holes and reads the eigenvalues of the twists from the
twist coefficients; here the two twists are computed on uncoloured multicurves by the Kauffman
relation, and the orders excluded by the source's trace criterion are excluded by the trace and
determinant of the two-by-two or three-by-three matrices. -/
theorem infinite_range_rep_of_five_le_proved
    {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] {g : ℕ} (Sg : Surface.ClosedOriented S g) (hg : 2 ≤ g)
    (r : ℕ) (hr : 5 ≤ r) (hr6 : r ≠ 6) :
    (Odd r → ∀ A : ℂˣ, IsPrimitiveRoot A (2 * r) →
      (Set.range fun φ => rep Sg.orientation (∅ : Set S) A 0 0 φ).Infinite) ∧
    ∀ A : ℂˣ, IsPrimitiveRoot A (4 * r) →
      (Set.range fun φ => rep Sg.orientation (∅ : Set S) A 0 0 φ).Infinite := by
  obtain ⟨e, he⟩ := Surface.exists_diffeomorph_standard_of_isOfType Sg.isOfType Sg.orientation
  have key : ∀ A : ℂˣ, IsPrimitiveRoot ((A : ℂ) ^ 4) r →
      (Set.range fun φ => rep Sg.orientation (∅ : Set S) A 0 0 φ).Infinite := by
    intro A hA
    obtain ⟨f, hf⟩ := exists_actsWithInfiniteOrder_of_diffeomorph e he
      (exists_actsWithInfiniteOrder_standard hg hr hr6 hA)
    exact infinite_range_rep_of_actsWithInfiniteOrder hf
  refine ⟨fun hodd A hA => key A ?_, fun A hA => key A ?_⟩
  · have hA' : IsPrimitiveRoot (A : ℂ) (2 * r) := IsPrimitiveRoot.coe_units_iff.2 hA
    have h2 : IsPrimitiveRoot ((A : ℂ) ^ 2) r := hA'.pow (by omega) rfl
    have h4 := h2.pow_of_coprime 2 (Nat.coprime_two_left.2 hodd)
    rwa [← pow_mul] at h4
  · have hA' : IsPrimitiveRoot (A : ℂ) (4 * r) := IsPrimitiveRoot.coe_units_iff.2 hA
    exact hA'.pow (by omega) rfl

end QuantumRep
