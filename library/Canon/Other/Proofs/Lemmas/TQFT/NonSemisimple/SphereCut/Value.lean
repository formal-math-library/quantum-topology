import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.Invariant
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.Betti
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.ClosedValue
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.Basic
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.Components

/-!
# The value of a closed decorated manifold cut along a sphere

Cutting along a sphere changes one component, into two or into one with a first Betti number one
smaller. When the invariants of these components differ by the factor `u`, or by `η λ u` for a
sphere that does not separate, the values of the closed manifolds differ by `η u`.

## Main results

* `Canon.DecoratedCobordism.IsZValue.eq_mul_of_merge`
* `Canon.DecoratedCobordism.IsZValue.eq_mul_of_handle`
* `Canon.DecoratedCobordism.IsSphereCut.zValue_eq_mul`
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace Canon

open Skein (RibbonPicture SpacePicture)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo]

namespace ColouredTriple

/-- The factor that a component contributes to the value of a closed decorated manifold, from a
value `x` of its invariant. -/
private def weightedValue (Y : ColouredTriple r) (x : ℂ) : ℂ :=
  cgpEta r * cgpLambda r ^ (bettiNumber ℚ 1 Y.manifold.carrier).toNat * x

private theorem IsDiffeomorphic.weightedValue_eq (hr : ¬ 4 ∣ r) {Y Y' : ColouredTriple r}
    (h : Y.IsDiffeomorphic Y') {x x' : ℂ} (hx : Y.IsExtendedCGPInvariant x)
    (hx' : Y'.IsExtendedCGPInvariant x') : Y.weightedValue x = Y'.weightedValue x' := by
  have hy := IsExtendedCGPInvariant.of_isDiffeomorphic hr Y Y' x h hx
  rw [weightedValue, weightedValue, h.bettiNumber_eq,
    (existsUnique_isExtendedCGPInvariant hr Y' hx'.1 hx'.2.1).unique hx' hy]

end ColouredTriple

namespace DecoratedCobordism

open ColouredTriple (weightedValue)

variable {M M' : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)}

/-- The value read in any decomposition, as a product over the components. -/
private theorem IsZValue.eq_prod (hr : ¬ 4 ∣ r) {n : ℕ} {Y : Fin n → ColouredTriple r}
    {ι : ∀ i, (Y i).manifold.carrier → M.Carrier} (hD : M.IsComponentDecomposition Y ι) {z : ℂ}
    (hz : M.IsZValue z) :
    ∃ x : Fin n → ℂ, (∀ i, (Y i).IsExtendedCGPInvariant (x i)) ∧
      z = cgpDelta r ^ M.weight * ∏ i, (Y i).weightedValue (x i) := by
  choose x hx using fun i ↦ (ColouredTriple.existsUnique_isExtendedCGPInvariant hr (Y i)
    (hD.connectedSpace i) (hD.isAdmissible i)).exists
  refine ⟨x, hx, ((existsUnique_isZValue (ColouredTriple.existsUnique_isExtendedCGPInvariant hr)
    (ColouredTriple.IsExtendedCGPInvariant.of_isDiffeomorphic hr) M).unique hz
      ⟨n, Y, ι, x, hD, hx, rfl⟩).trans ?_⟩
  simp only [weightedValue, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
  ring

variable {n n' : ℕ} {Z : Fin n → ColouredTriple r} {Y : Fin n' → ColouredTriple r}
  {κ : ∀ i, (Z i).manifold.carrier → M.Carrier} {ι : ∀ i, (Y i).manifold.carrier → M'.Carrier}
  {u z z' : ℂ} {l₀ : Fin n}

/-- If one component of `M` is two of `M'` merged, with the Betti number their sum and the
product of their invariants `u` times its own, and the others agree, the values differ by
`η u`. -/
theorem IsZValue.eq_mul_of_merge (hr : ¬ 4 ∣ r) (hw : M'.weight = M.weight)
    (hD : M.IsComponentDecomposition Z κ) (hD' : M'.IsComponentDecomposition Y ι)
    {l₁ l₂ : Fin n'} (hl : l₁ ≠ l₂) (σ : {l // l ≠ l₀} ≃ {l // l ≠ l₁ ∧ l ≠ l₂})
    (hσ : ∀ i, (Z i.1).IsDiffeomorphic (Y (σ i).1))
    (hb : (bettiNumber ℚ 1 (Z l₀).manifold.carrier).toNat =
      (bettiNumber ℚ 1 (Y l₁).manifold.carrier).toNat +
        (bettiNumber ℚ 1 (Y l₂).manifold.carrier).toNat)
    (hv : ∀ v v₁ v₂, (Z l₀).IsExtendedCGPInvariant v → (Y l₁).IsExtendedCGPInvariant v₁ →
      (Y l₂).IsExtendedCGPInvariant v₂ → v₁ * v₂ = u * v)
    (hz : M.IsZValue z) (hz' : M'.IsZValue z') : z' = cgpEta r * u * z := by
  obtain ⟨x, hx, rfl⟩ := hz.eq_prod hr hD
  obtain ⟨y, hy, rfl⟩ := hz'.eq_prod hr hD'
  have hrest : ∏ i ∈ Finset.univ.erase l₀, (Z i).weightedValue (x i) =
      ∏ i ∈ (Finset.univ.erase l₁).erase l₂, (Y i).weightedValue (y i) := by
    rw [Finset.prod_subtype (p := fun i ↦ i ≠ l₀) _ (fun i ↦ by simp),
      Finset.prod_subtype (p := fun i ↦ i ≠ l₁ ∧ i ≠ l₂) _ (fun i ↦ by simp [and_comm]),
      ← σ.prod_comp]
    exact Finset.prod_congr rfl fun i _ ↦ (hσ i).weightedValue_eq hr (hx _) (hy _)
  rw [hw, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l₀),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ l₁),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hl.symm, Finset.mem_univ l₂⟩), hrest]
  generalize ∏ i ∈ (Finset.univ.erase l₁).erase l₂, (Y i).weightedValue (y i) = R
  simp only [weightedValue, hb, pow_add]
  linear_combination (cgpDelta r ^ M.weight * cgpEta r ^ 2 *
    cgpLambda r ^ (bettiNumber ℚ 1 (Y l₁).manifold.carrier).toNat *
    cgpLambda r ^ (bettiNumber ℚ 1 (Y l₂).manifold.carrier).toNat * R) *
      hv _ _ _ (hx l₀) (hy l₁) (hy l₂)

/-- If one component of `M` is one of `M'` with a handle, with the Betti number one larger and
the invariant of the other `η λ u` times its own, and the others agree, the values differ by
`η u`. -/
theorem IsZValue.eq_mul_of_handle (hr : ¬ 4 ∣ r) (hw : M'.weight = M.weight)
    (hD : M.IsComponentDecomposition Z κ) (hD' : M'.IsComponentDecomposition Y ι)
    {l₁ : Fin n'} (σ : {l // l ≠ l₀} ≃ {l // l ≠ l₁})
    (hσ : ∀ i, (Z i.1).IsDiffeomorphic (Y (σ i).1))
    (hb : (bettiNumber ℚ 1 (Z l₀).manifold.carrier).toNat =
      (bettiNumber ℚ 1 (Y l₁).manifold.carrier).toNat + 1)
    (hv : ∀ v w, (Z l₀).IsExtendedCGPInvariant v → (Y l₁).IsExtendedCGPInvariant w →
      w = cgpEta r * cgpLambda r * u * v)
    (hz : M.IsZValue z) (hz' : M'.IsZValue z') : z' = cgpEta r * u * z := by
  obtain ⟨x, hx, rfl⟩ := hz.eq_prod hr hD
  obtain ⟨y, hy, rfl⟩ := hz'.eq_prod hr hD'
  have hrest : ∏ i ∈ Finset.univ.erase l₀, (Z i).weightedValue (x i) =
      ∏ i ∈ Finset.univ.erase l₁, (Y i).weightedValue (y i) := by
    rw [Finset.prod_subtype (p := fun i ↦ i ≠ l₀) _ (fun i ↦ by simp),
      Finset.prod_subtype (p := fun i ↦ i ≠ l₁) _ (fun i ↦ by simp), ← σ.prod_comp]
    exact Finset.prod_congr rfl fun i _ ↦ (hσ i).weightedValue_eq hr (hx _) (hy _)
  rw [hw, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l₀),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ l₁), hrest]
  simp only [weightedValue, hb, hv _ _ (hx l₀) (hy l₁), pow_succ]
  ring

variable {φ₁ φ₂ : E3 → M'.Carrier} {e : M'.Carrier → M.Carrier}
  {t : List (TangleEnd (UnrolledWeightModule r))} {x : Fin t.length → ℝ}
  {P₁ P₂ : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}

/-- The value of the cut of a closed decorated manifold along a sphere is `η u` times its value
when the invariants of triples showing the two capped balls multiply to `u` times that of a sum
and are `η λ u` times that of a self-sum. -/
theorem IsSphereCut.zValue_eq_mul (hr : ¬ 4 ∣ r)
    (h : IsSphereCut M M' φ₁ φ₂ e t x P₁ P₂)
    {u : ℂ}
    (hsum : ∀ {X Y₁ Y₂ : ColouredTriple r} {ψ₁ : E3 → Y₁.manifold.carrier}
      {ψ₂ : E3 → Y₂.manifold.carrier} {e₁ : Y₁.manifold.carrier → X.manifold.carrier}
      {e₂ : Y₂.manifold.carrier → X.manifold.carrier}, X.IsSphereSum Y₁ Y₂ ψ₁ ψ₂ e₁ e₂ t x →
      (RibbonPicture.ofGraph Y₁.graph).restrict (ψ₁ '' closedBall 0 4) = P₁.map ψ₁ →
      (RibbonPicture.ofGraph Y₂.graph).restrict (ψ₂ '' closedBall 0 4) = P₂.map ψ₂ →
      ∀ v v₁ v₂, X.IsExtendedCGPInvariant v → Y₁.IsExtendedCGPInvariant v₁ →
        Y₂.IsExtendedCGPInvariant v₂ → v₁ * v₂ = u * v)
    (hself : ∀ {X Y : ColouredTriple r} {ψ₁ ψ₂ : E3 → Y.manifold.carrier}
      {e : Y.manifold.carrier → X.manifold.carrier}, X.IsSelfSum Y ψ₁ ψ₂ e t x →
      (RibbonPicture.ofGraph Y.graph).restrict (ψ₁ '' closedBall 0 4) = P₁.map ψ₁ →
      (RibbonPicture.ofGraph Y.graph).restrict (ψ₂ '' closedBall 0 4) = P₂.map ψ₂ →
      ∀ v w, X.IsExtendedCGPInvariant v → Y.IsExtendedCGPInvariant w →
        w = cgpEta r * cgpLambda r * u * v)
    {z z' : ℂ} (hz : M.IsZValue z) (hz' : M'.IsZValue z') : z' = cgpEta r * u * z := by
  have hz'' := hz'
  obtain ⟨n', Y, ι, -, hD', -, -⟩ := hz''
  obtain ⟨n, Z, κ, l₀, hD, ⟨l₁, l₂, ψ₁, ψ₂, hl, ⟨σ, hσ⟩, ⟨e₁, e₂, hs⟩, hp₁, hp₂⟩ |
    ⟨l₁, ψ₁, ψ₂, ⟨σ, hσ⟩, ⟨e', hs⟩, hp₁, hp₂⟩⟩ := h.exists_componentSums Y ι hD'
  · exact hz.eq_mul_of_merge hr h.exterior.weight hD hD' hl σ hσ
      hs.toNat_bettiNumber_eq
      (hsum hs hp₁ hp₂) hz'
  · exact hz.eq_mul_of_handle hr h.exterior.weight hD hD' σ hσ
      (hs.toNat_bettiNumber_eq (hD'.connectedSpace _)) (hself hs hp₁ hp₂) hz'

end DecoratedCobordism

end Canon

end
