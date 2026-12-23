import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Glued
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.Assembly

/-!
# The weighted sum of a link which gives glued spheres by surgery

If surgery on a framed link gives three-spheres glued along a connected graph, then in a modular
category its weighted sum is `ξ ^ σ D ^ (m + n)`, where `ξ = p⁺/D`, `σ` is the signature of the
linking matrix, `m` the number of components and `n` one more than the pairs exceed the spheres.

## Main results

* `Canon.Modular.colouringSum_eq_of_isGlued_spheres`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.Modular

open SlicedTangle

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsModularCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Finite (SimpleClass C)]

/-- A link whose surgery is glued from three-spheres connected by pairs of discs has as weighted
sum `ξ ^ σ D ^ (m + n)`, where `n` is one more than the pairs exceed the spheres. -/
theorem colouringSum_eq_of_isGlued_spheres {D : k} (hD : D ^ 2 = sphericalDim k C) {m : ℕ}
    {d : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []} (hd : d.IsComponentLabelled)
    {L : SpatialFramedLink} (hrep : d.linkDiagram.RepresentsFramed L)
    {ι σ : Type} [Finite ι] [Finite σ] [Nonempty ι] (G : SphereGluingData ι σ)
    (hS : ∀ a, AreOrientedHomeomorphic (G.part a).orientation (ManifoldOrientation.sphere 3))
    (hG : G.IsConnected) {N : ClosedOrientedManifold 3}
    (hL : L.IsSurgeryPresentation N.orientation) (hN : G.IsGlued N) :
    colouringSum k C d hd = (gaussSum k C / D) ^ ((L.sigmaPos : ℤ) - L.sigmaNeg) *
      D ^ ((m : ℤ) + Nat.card σ + 1 - Nat.card ι) := by
  have := Fintype.ofFinite (SimpleClass C)
  obtain ⟨Q, n, hn, hQ0, hQ, hLQ⟩ := G.exists_isKirbyEquivalent_flatUnknots hS hG hL hN
  have hU := IsModularCategory.isUnit_sMatrix (k := k) (C := C)
  have hpm := (gaussSum_mul_gaussSumInv hU).trans hD.symm
  have hp := gaussSum_ne_zero hU
  have hpi := gaussSumInv_ne_zero hU
  have hD0 : D ≠ 0 := fun h0 => mul_ne_zero hp hpi (by rw [hpm, h0, zero_pow two_ne_zero])
  have h := linkValue_eq_of_isKirbyEquivalent_of_slide hD
    (fun _ _ => linkValue_eq_of_isBandSlide D) hLQ
  rw [linkValue_eq D hd hrep, linkValue_flatUnknots hD Q hQ,
    linkValue_of_numComponents_eq_zero D hQ0, reshetikhinTuraevFormula] at h
  have hxy : gaussSumInv k C / D = (gaussSum k C / D)⁻¹ := by
    rw [inv_div, div_eq_div_iff hD0 hp, mul_comm, hpm, sq]
  rw [hxy, inv_zpow, mul_assoc, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hD0),
    inv_mul_eq_iff_eq_mul₀ (zpow_ne_zero _ (div_ne_zero hp hD0))] at h
  rw [h, show (m : ℤ) + Nat.card σ + 1 - Nat.card ι = ((m + n : ℕ) : ℤ) by push_cast; omega,
    zpow_natCast]
  congr 1
  rw [pow_succ, pow_add]
  field_simp

end Canon.Modular

end
