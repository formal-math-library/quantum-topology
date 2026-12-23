/-
The Chern–Simons invariant and the expansion at a certified braid closure.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.CuspedValue
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.CertifiedExpansion
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.ClassCertificate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.GluingVolume

/-!
# The invariant of a certified braid closure

With certified orders, and flattenings that are those of the half logarithms of the squared
determinants, the Chern–Simons invariant of the complement of the closure is minus the real part
of the signed sum of the Rogers values.  So an expansion of the values at the rate given by that
sum is the expansion of the statements; the real part of such a rate is the volume.

## Main results

* `VolumeConjecture.Expansion.SmallKnots.isChernSimonsInvariant_of_closure`
* `VolumeConjecture.Expansion.SmallKnots.isHyperbolic_and_hasKashaevExpansion_of_certificates`
-/

noncomputable section

open scoped ContDiff Manifold MatrixGroups Real
open Filter Asymptotics Metric Hyperbolic

namespace VolumeConjecture.Expansion.SmallKnots

variable {n m : ℕ} {G : GluingData n} {u : ℂ} {w : List (Fin (m - 1) × Bool)}
  {C : HolonomyData n (Canon.BraidWord.closureDiagram w)}
  {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
  {rank : Fin n → Fin 4 → Fin 4} {positive : Fin n → Bool}
  {F : Fin n → FlattenedBloch.Flattening}

/-- The value of the gluing is the invariant of a structure with the group of its pairings. -/
theorem isChernSimonsInvariant_of_group [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {S : CompleteStructure M} (hS : S.IsPositive o)
    (hv : S.volume ≠ ⊤) (hgauge : ∃ g, S.IsGauge g) (hV : G.IsValid) (hu : G.root.IsRoot u)
    (hgroup : otherGroup S.Γ = (G.gluing u).group) (ho : G.orderTest rank positive = true)
    (hF : ∀ i,
      let l := halfLogDet
        (orderedVertices (G.gluing u) (fun i => (GluingData.rankPerm rank i).symm) i)
      (F i).logParam 0 = l 0 3 + l 1 2 - l 0 2 - l 1 3 ∧
        (F i).logParam 1 = l 0 2 + l 1 3 - l 0 1 - l 2 3) :
    IsChernSimonsInvariant o
      (-(∑ i, (if positive i then -1 else 1 : ℂ) * rogersTerm (F i)).re) := by
  set ord : Fin n → Equiv.Perm (Fin 4) := fun i => (GluingData.rankPerm rank i).symm
  have hord : IsVertexOrder (G.gluing u) ord := GluingData.isVertexOrder_gluing ho
  have hD := hV.isMatched hu
  have h := isChernSimonsInvariant_of_idealGluing (F := F)
    (l := fun i => halfLogDet (orderedVertices (G.gluing u) ord i))
    (w := orderedVertices (G.gluing u) ord) hS hv hgauge hD (hV.isGauge hu) hgroup hord
    (fun t k => ⟨1, one_ne_zero, (one_smul _ _).symm⟩)
    (fun f i => by
      have e := hord.perm_ord_succAbove f i
      have hne : ord f.1 (f.2.succAbove i) ≠ ord f.1 f.2 :=
        (ord f.1).injective.ne (Fin.succAbove_ne f.2 i)
      simp only [orderedVertices, Function.comp_apply]
      rw [← e]
      exact hV.mulVec_vertex hu f.1 _ _ hne)
    (fun t a b hab => exp_two_mul_halfLogDet (isIndependent_orderedVertices hD ord t) hab.ne)
    (facePairs_halfLogDet hord fun i a b hb => hV.mulVec_vertex hu i a b hb)
    (fun t => (hF t).1) fun t => (hF t).2
  convert h using 5 with i
  rw [GluingData.cellSign_gluing hV hu ho]
  split_ifs <;> norm_num

/-- **The Chern–Simons invariant of a certified closure.** -/
theorem isChernSimonsInvariant_of_closure [NeZero n] (hV : G.IsValid)
    (hu : G.root.IsRoot u) (hC : C.isValid G = true)
    (ho : G.orderTest rank positive = true)
    (hF : ∀ i,
      let l := halfLogDet
        (orderedVertices (G.gluing u) (fun i => (GluingData.rankPerm rank i).symm) i)
      (F i).logParam 0 = l 0 3 + l 1 2 - l 0 2 - l 1 3 ∧
        (F i).logParam 1 = l 0 2 + l 1 3 - l 0 1 - l 2 3)
    (hw : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) L₀)
    (e : ↥L₀.toSphere.complement ≃ₜ Quot (G.gluing u).Glue)
    {oU : Manifold.Orientation (𝓡 3) ↥L₀.toSphere.complement}
    (hU : oU.Preserves (Manifold.sphereOrientation 3) Subtype.val) :
    IsChernSimonsInvariant oU
      (-(∑ i, (if positive i then -1 else 1 : ℂ) * rogersTerm (F i)).re) := by
  obtain ⟨S, hpos, hvol, hg, hΓ⟩ := exists_structure_of_closure hV hu hC hw e hU
  exact isChernSimonsInvariant_of_group hpos hvol hg hV hu hΓ ho hF

/-- **The statements at a certified closure**, from the expansion of the values at the rate of the
gluing. -/
theorem isHyperbolic_and_hasKashaevExpansion_of_certificates [NeZero n] (hV : G.IsValid)
    (hu : G.root.IsRoot u) (hC : C.isValid G = true)
    (ho : G.orderTest rank positive = true)
    (hF : ∀ i,
      let l := halfLogDet
        (orderedVertices (G.gluing u) (fun i => (GluingData.rankPerm rank i).symm) i)
      (F i).logParam 0 = l 0 3 + l 1 2 - l 0 2 - l 1 3 ∧
        (F i).logParam 1 = l 0 2 + l 1 3 - l 0 1 - l 2 3)
    (hw : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) L₀)
    (e : ↥L₀.toSphere.complement ≃ₜ Quot (G.gluing u).Glue) {ς a : ℂ} {κ : ℕ → ℂ} {k : ℤ}
    {v : ℕ → ℂ}
    (hrate : 2 * π * Complex.I * ς =
      (∑ i, (if positive i then -1 else 1 : ℂ) * rogersTerm (F i)) + k * (π : ℂ) ^ 2)
    (hv : ∀ᶠ N in atTop, kashaevValue L₀.toSphere N = v N) (ha : a ≠ 0)
    (hexp : ∀ d : ℕ,
      (fun N : ℕ => v N / (Complex.exp (N * ς) * ((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) * a) -
          (1 + ∑ i ∈ Finset.Icc 1 d, κ i * (2 * π * Complex.I / N) ^ i))
        =O[atTop] fun N : ℕ => ((N : ℝ) ^ (d + 1))⁻¹) :
    L₀.toSphere.IsHyperbolic ∧ ∀ oU : Manifold.Orientation (𝓡 3) ↥L₀.toSphere.complement,
      oU.Preserves (Manifold.sphereOrientation 3) Subtype.val →
        HasKashaevExpansion L₀.toSphere oU :=
  have h := isHyperbolic_and_volume_of_gluing hV hu e
  ⟨h.1, fun _ hU => hasKashaevExpansion_of_value
    (isChernSimonsInvariant_of_closure hV hu hC ho hF hw e hU) hrate
    (h.2.trans (GluingData.two_pi_mul_re_rate hV hu ho hF hrate).symm) hv ha hexp⟩

end VolumeConjecture.Expansion.SmallKnots

end
