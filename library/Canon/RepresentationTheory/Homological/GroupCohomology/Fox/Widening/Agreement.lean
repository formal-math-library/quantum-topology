import Canon.RepresentationTheory.Homological.GroupCohomology.Fox

universe u v

open MonoidAlgebra

noncomputable section

namespace FoxAgreement

section BarPair

variable {k : Type u} {G : Type v} [CommRing k] [Group G]

/-- The pair of two basis elements of `k[G]` of
`Canon.RepresentationTheory.Homological.GroupCohomology.Fox` is the basis element of `k[G × G]`:
`(r g, s h) = (r s) (g, h)`.
Catalogue: qt-def-bar-resolution-chain-complex-of-a-group-low-degrees. -/
theorem barPair_single_single (g h : G) (r s : k) :
    groupHomology.barPair (single g r) (single h s) = single (g, h) (r * s) := by
  simp [groupHomology.barPair, mapDomainRingHom_apply, mapDomain_single, single_mul_single]

/-- The pair of two group elements of `k[G]` of
`Canon.RepresentationTheory.Homological.GroupCohomology.Fox` is the basis element `(g, h)` of
`k[G × G]`, for every group `G` and commutative ring `k`.
Catalogue: qt-def-bar-resolution-chain-complex-of-a-group-low-degrees. -/
theorem barPair_of_of (g h : G) :
    groupHomology.barPair (of k G g) (of k G h) = of k (G × G) (g, h) := by
  simp only [of_apply, barPair_single_single, mul_one]

/-- The pair of `Canon.RepresentationTheory.Homological.GroupCohomology.Fox` is additive in
its first argument. Catalogue: qt-def-bar-resolution-chain-complex-of-a-group-low-degrees. -/
theorem barPair_add_left (a a' b : MonoidAlgebra k G) :
    groupHomology.barPair (a + a') b = groupHomology.barPair a b + groupHomology.barPair a' b := by
  simp only [groupHomology.barPair, map_add, add_mul]

/-- The pair of `Canon.RepresentationTheory.Homological.GroupCohomology.Fox` is additive in
its second argument. Catalogue: qt-def-bar-resolution-chain-complex-of-a-group-low-degrees. -/
theorem barPair_add_right (a b b' : MonoidAlgebra k G) :
    groupHomology.barPair a (b + b') = groupHomology.barPair a b + groupHomology.barPair a b' := by
  simp only [groupHomology.barPair, map_add, mul_add]

/-- The pair of `Canon.RepresentationTheory.Homological.GroupCohomology.Fox` is `k`-homogeneous
in its first argument. Catalogue: qt-def-bar-resolution-chain-complex-of-a-group-low-degrees. -/
theorem barPair_smul_left (c : k) (a b : MonoidAlgebra k G) :
    groupHomology.barPair (c • a) b = c • groupHomology.barPair a b := by
  simp only [groupHomology.barPair, mapDomainRingHom_apply, mapDomain_smul, smul_mul_assoc]

/-- The pair of `Canon.RepresentationTheory.Homological.GroupCohomology.Fox` is `k`-homogeneous
in its second argument. Catalogue: qt-def-bar-resolution-chain-complex-of-a-group-low-degrees. -/
theorem barPair_smul_right (c : k) (a b : MonoidAlgebra k G) :
    groupHomology.barPair a (c • b) = c • groupHomology.barPair a b := by
  simp only [groupHomology.barPair, mapDomainRingHom_apply, mapDomain_smul, mul_smul_comm]

/-- The pair of `Canon.RepresentationTheory.Homological.GroupCohomology.Fox` is `k`-bilinear:
it is the underlying function of a `k`-bilinear map `k[G] × k[G] → k[G × G]`.
Catalogue: qt-def-bar-resolution-chain-complex-of-a-group-low-degrees. -/
theorem barPair_isBilinear :
    ∃ B : MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G →ₗ[k] MonoidAlgebra k (G × G),
      ∀ a b, B a b = groupHomology.barPair a b :=
  ⟨LinearMap.mk₂ k groupHomology.barPair barPair_add_left barPair_smul_left barPair_add_right
    barPair_smul_right, fun _ _ => rfl⟩

/-- The pair of `Canon.RepresentationTheory.Homological.GroupCohomology.Fox` is the `k`-bilinear
extension of `(g, h) ↦ (g, h)`: every `k`-bilinear map sending the pair of basis elements
`g, h` to `(g, h)` equals it.
Catalogue: qt-def-bar-resolution-chain-complex-of-a-group-low-degrees. -/
theorem barPair_eq_of_bilinear
    (B : MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G →ₗ[k] MonoidAlgebra k (G × G))
    (hB : ∀ g h : G, B (of k G g) (of k G h) = of k (G × G) (g, h))
    (a b : MonoidAlgebra k G) : B a b = groupHomology.barPair a b := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp [groupHomology.barPair]
  | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy, barPair_add_left]
  | single g r =>
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp [groupHomology.barPair]
    | add x y hx hy => rw [map_add, hx, hy, barPair_add_right]
    | single h s =>
      have hg : single g r = r • of k G g := by simp
      have hh : single h s = s • of k G h := by simp
      rw [hg, hh]
      simp only [map_smul, LinearMap.smul_apply, hB, barPair_smul_left, barPair_smul_right,
        barPair_of_of, smul_smul]

end BarPair

section BarBoundary

variable {k G : Type u} [CommRing k] [Group G]

/-- The boundary of `Canon.RepresentationTheory.Homological.GroupCohomology.Fox` on a basis
2-chain: `∂(r (g, h)) = r g - r (g h) + r h`.
Catalogue: qt-def-bar-resolution-chain-complex-of-a-group-low-degrees. -/
theorem barBoundary₂_single (g h : G) (r : k) :
    groupHomology.barBoundary₂ (single (g, h) r) = single g r - single (g * h) r + single h r := by
  apply MonoidAlgebra.coeff_injective
  simp [groupHomology.barBoundary₂, groupHomology.d₂₁, coeff_sub, coeff_add]
  abel

/-- The boundary of `Canon.RepresentationTheory.Homological.GroupCohomology.Fox` on the basis
2-chain `(g, h)`: `∂(g, h) = g - g h + h`, for every group `G` and commutative ring `k`.
Catalogue: qt-def-bar-resolution-chain-complex-of-a-group-low-degrees. -/
theorem barBoundary₂_of (g h : G) :
    groupHomology.barBoundary₂ (of k (G × G) (g, h)) = of k G g - of k G (g * h) + of k G h := by
  simp only [of_apply, barBoundary₂_single]

end BarBoundary

end FoxAgreement
