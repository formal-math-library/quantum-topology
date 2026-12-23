/-
The invariance of the normalised Gauss sum of linking matrices: proof.
-/
import Canon.Bridge.Proofs.Kirby.Invariants
import Canon.Kirby.Proofs.Kirby
import Canon.Kirby.Proofs.LickorishWallace
import Canon.Lemmas.AbelianInvariant.KirbyInvariance
import Canon.Lemmas.AbelianInvariant.Root
import Canon.QuantumInvariant.MOO.Statements

/-!
# The Gauss sum invariant of 3-manifolds: proof

The normalised Gauss sum of the linking matrix at a primitive root of unity of order `N` (`N` odd)
or `2 N` (`N` even) is invariant under reversal of components and Kirby moves, hence an invariant of
the surgered manifold.
-/

open scoped Manifold ContDiff Matrix
open Metric

noncomputable section

namespace MurakamiOhtsukiOkada

/-- At every primitive root of unity of order `N` for odd and `2 N` for even `N` the normalised
Gauss sum gives an invariant of closed connected oriented 3-manifolds.

Route: as in the source, by Kirby moves. The terms are periodic
(`Matrix.zpow_dotProduct_mulVec_eq_of_intCast_eq`); the Gauss sums of `(1)` and `(-1)` are not zero,
for their product is `N` (`MurakamiOhtsukiOkada.gaussSum_ne_zero_of_admissible`). Under isotopy,
reversal and handle slides the linking matrix changes by a unimodular congruence, under a blow-up by
a block `(±1)` (`Kirby.Equivalent.normalisedGaussSum_eq`). Kirby's theorem, that homeomorphic
surgeries come from equivalent links, is `Kirby.exists_homeomorphPreserves_iff_equivalent_proved`;
the theorem of Lickorish and Wallace, that every manifold is a surgery, is
`Kirby.exists_isSurgery_proved`. -/
theorem normalisedGaussSum_invariant_proved (N : ℕ) [NeZero N] (_hN : 2 ≤ N) :
    IsPrimitiveRoot (root N) (if Odd N then N else 2 * N) ∧
    ∀ q : ℂ, IsPrimitiveRoot q (if Odd N then N else 2 * N) →
    let Z := fun {m : ℕ} (L : Knot.IntFramedLink (𝓡 3)
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) =>
      normalisedGaussSum N q (L.toLink.linkingMatrix L.framing)
    (∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℤ), A.IsSymm → ∀ x y : Fin m → ℤ,
      (∀ i, (x i : ZMod N) = y i) →
        q ^ dotProduct x (A.mulVec x) = q ^ dotProduct y (A.mulVec y)) ∧
    gaussSum N q (1 : Matrix (Fin 1) (Fin 1) ℤ) ≠ 0 ∧
    gaussSum N q (-1 : Matrix (Fin 1) (Fin 1) ℤ) ≠ 0 ∧
    (∀ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (ε : Fin m → Bool), Z ⟨L.toLink.reorient ε, L.framing⟩ = Z L) ∧
    (∀ (m n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      Kirby.Equivalent L L' → Z L = Z L') ∧
    (∀ (m n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
      [BoundarylessManifold (𝓡∂ 3) M] (o : Manifold.Orientation (𝓡∂ 3) M)
      (M' : Type) [TopologicalSpace M'] [T2Space M'] [SecondCountableTopology M']
      [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M']
      [BoundarylessManifold (𝓡∂ 3) M'] (o' : Manifold.Orientation (𝓡∂ 3) M'),
      Kirby.IsSurgery L M o → Kirby.IsSurgery L' M' o' →
        (∃ h : M ≃ₜ M', o.HomeomorphPreserves o' h) → Z L = Z L') ∧
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
      [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M] (o : Manifold.Orientation (𝓡∂ 3) M),
      ∃! z : ℂ, ∃ (m : ℕ)
        (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
        Kirby.IsSurgery L M o ∧ z = Z L := by
  refine ⟨isPrimitiveRoot_root (NeZero.ne N), ?_⟩
  intro q hq Z
  obtain ⟨h₂, hN⟩ := pow_eq_one_of_admissible (admissible_of_isPrimitiveRoot hq)
  obtain ⟨hp, hn⟩ := gaussSum_ne_zero_of_admissible (admissible_of_isPrimitiveRoot hq)
  have hK : ∀ (m n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      Kirby.Equivalent L L' → Z L = Z L' := fun m n L L' h =>
    h.normalisedGaussSum_eq h₂ hN hp hn
  refine ⟨fun m A hA x y h => Matrix.zpow_dotProduct_mulVec_eq_of_intCast_eq h₂ hN hA h, hp, hn,
    ?_, hK, ?_, ?_⟩
  · intro m L ε
    refine (hK m m L ⟨L.toLink.reorient ε, L.framing⟩
      (Relation.EqvGen.rel _ _ (Or.inl ⟨Equiv.refl _, ε, ?_, fun _ => rfl⟩))).symm
    exact Knot.Link.IsotopicB.refl _
  · intro m n L L' M _ _ _ _ _ _ _ o M' _ _ _ _ _ _ _ o' hL hL' h
    have := hL.connectedSpace
    have := hL'.connectedSpace
    exact hK m n L L'
      ((Kirby.exists_homeomorphPreserves_iff_equivalent_proved.2 m n L L' M o M' o' hL hL').1 h)
  · intro M _ _ _ _ _ _ _ _ o
    obtain ⟨m, L, hL⟩ := Kirby.exists_isSurgery_proved M o
    refine ⟨Z L, ⟨m, L, hL, rfl⟩, ?_⟩
    rintro z ⟨n, L', hL', rfl⟩
    exact (hK m n L L' ((Kirby.exists_homeomorphPreserves_iff_equivalent_proved.2 m n L L' M o M o
      hL hL').1 (Kirby.exists_homeomorphPreserves_self o))).symm

end MurakamiOhtsukiOkada
