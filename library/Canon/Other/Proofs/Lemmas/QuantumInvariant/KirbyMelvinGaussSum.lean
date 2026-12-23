import Canon.Other.Proofs.Lemmas.LinearAlgebra.PresentationTorsion
import Canon.Other.Proofs.Lemmas.Manifold.CupCube.Homeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.HandleSlideCongruence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SurgeryCupCube
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyMelvinThree
import Canon.Other.Proofs.QuantumInvariant.KirbyMelvin
import Canon.Other.Proofs.QuantumInvariant.WRT.Manifold

/-!
# `τ₃` as a Gauss sum of the linking form

When a group is presented by the linking matrix `A` of a framed link and a pairing on its torsion
is `-(x · w) / k` on witnesses `A w = k y`, the value `τ₃` of the link is the normalised Gauss sum
of that pairing. It vanishes exactly when the surgery has a class with non-zero cube, and is
otherwise an eighth root of unity times `√2` to the dimension of the homomorphisms to `ℤ/2`.

## Main results

* `Canon.SpatialFramedLink.IsKirbyMelvinValue.eq_linkingGaussSum`
* `Canon.SpatialFramedLink.IsKirbyMelvinValue.exists_eq_eighth_root`
* `Canon.ClosedOrientedManifold.IsPresentedBy.kirbyMelvinValue_eq_zero_iff`
-/

noncomputable section

open Matrix Complex
open scoped ComplexConjugate

namespace Canon

/-- The exponential of the class of `-q` is the conjugate of `exp (2πi q)`. -/
theorem rationalCircleExp_one_neg_coe (q : ℚ) :
    rationalCircleExp 1 ((-q : ℚ) : AddCircle (1 : ℚ)) = conj (expPiI (2 * q)) := by
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1
    (AddCircle.coe_equivIco (p := (1 : ℚ)) (a := 0) (y := ((-q : ℚ) : AddCircle (1 : ℚ)))))
  rw [zsmul_one] at hn
  rw [rationalCircleExp, conj_expPiI, ← mul_one (expPiI _), ← expPiI_two_mul (-n),
    ← AddChar.map_add_eq_mul, expPiI_apply]
  congr 1
  set r : ℚ := (AddCircle.equivIco (1 : ℚ) 0 ((-q : ℚ) : AddCircle (1 : ℚ)) : ℚ)
  have hr : r = -q - n := by rw [hn]; ring
  rw [hr]
  push_cast
  ring

namespace SpatialFramedLink.IsKirbyMelvinValue

variable {F : SpatialFramedLink} {x : ℂ} {G : Type*} [AddCommGroup G]
  {φ : (Fin F.numComponents → ℤ) →+ G}

/-- On a group presented by the linking matrix, the value `τ₃` is `√2` to the rank times the
Gauss sum of the linking pairing over the square root of the order of the torsion. -/
theorem eq_linkingGaussSum (h : F.IsKirbyMelvinValue 3 x) (hφ : Function.Surjective φ)
    (hker : ∀ v, φ v = 0 ↔ ∃ u, F.linkingMatrix *ᵥ u = v)
    {lk : Submodule.torsion ℤ G →+ Submodule.torsion ℤ G →+ AddCircle (1 : ℚ)}
    (hlk : ∀ (a b : Submodule.torsion ℤ G) (u v w : Fin F.numComponents → ℤ) (c : ℤ),
      φ u = a → φ v = b → c ≠ 0 → F.linkingMatrix *ᵥ w = c • v →
        lk a b = ((-(u ⬝ᵥ w : ℤ) / c : ℚ) : AddCircle (1 : ℚ))) :
    x = (Real.sqrt 2 : ℂ) ^ Module.finrank ℤ G *
      (Real.sqrt (Nat.card (Submodule.torsion ℤ G)) : ℂ)⁻¹ * linkingGaussSum 1 lk := by
  obtain ⟨r, k, B, hB, hB0, hc, hx⟩ := h.exists_eq_gaussSum
  obtain ⟨hk, e, he⟩ := exists_torsion_equiv_matrixCokernel hφ hker hB0 hc
  have := finite_matrixCokernel hB0
  have : Fintype (MatrixCokernel B) := Fintype.ofFinite _
  have : Fintype (Submodule.torsion ℤ G) := Fintype.ofEquiv _ e.toEquiv
  have hsum : linkingGaussSum 1 lk = conj (∑ᶠ y, linkingWeight hB hB0 y) := by
    rw [linkingGaussSum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum,
      ← e.toEquiv.sum_comp]
    refine Finset.sum_congr rfl fun y _ => ?_
    induction y using Submodule.Quotient.induction_on with | H y => ?_
    obtain ⟨u, w, c, hc0, hu, hw, hd⟩ := he y
    show rationalCircleExp 1 (lk (e _) (e _)) = _
    rw [hlk _ _ u u w c hu hu hc0 hw, linkingWeight_mk, ← hd, neg_div,
      rationalCircleExp_one_neg_coe]
  rw [hx, hk, hsum, ← Nat.card_congr e.toEquiv, natCard_matrixCokernel hB0]

/-- A non-zero value `τ₃` is an eighth root of unity times `√2` to the dimension of the
homomorphisms to `ℤ/2` of the presented group. -/
theorem exists_eq_eighth_root (h : F.IsKirbyMelvinValue 3 x) (hφ : Function.Surjective φ)
    (hker : ∀ v, φ v = 0 ↔ ∃ u, F.linkingMatrix *ᵥ u = v) (hx : x ≠ 0) :
    ∃ ω : ℂ, ω ^ 8 = 1 ∧
      x = ω * (Real.sqrt 2 : ℂ) ^ Module.finrank (ZMod 2) (G →+ ZMod 2) := by
  have hA := F.isSymm_linkingMatrix
  obtain ⟨ω, hω, hS⟩ := exists_sum_parityWeight_eq hA fun h0 =>
    hx (by rw [h.eq_parityGaussSum, h0, mul_zero])
  refine ⟨cexp (-(Real.pi * I / 4 * IntegralForm.signature F.linkingMatrix)) * ω, ?_, ?_⟩
  · rw [mul_pow, hω, mul_one, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    exact ⟨-IntegralForm.signature F.linkingMatrix, by push_cast; ring⟩
  · rw [h.eq_parityGaussSum, hS, finrank_addMonoidHom_zmod_two hA hφ hker, Fintype.card_fin,
      pow_add]
    have : (Real.sqrt 2 : ℂ) ≠ 0 := by simp
    field_simp

end SpatialFramedLink.IsKirbyMelvinValue

/-- The value `τ₃` of a presentation vanishes exactly when the manifold has a class of degree one
modulo two with non-zero cube. -/
theorem ClosedOrientedManifold.IsPresentedBy.kirbyMelvinValue_eq_zero_iff
    {M : ClosedOrientedManifold 3} {F : SpatialFramedLink} (h : M.IsPresentedBy F) {x : ℂ}
    (hx : F.IsKirbyMelvinValue 3 x) : x = 0 ↔ HasNonzeroCupCube M.carrier := by
  obtain ⟨N, ⟨F', hiso, τ, ψ, σ, hτ, g⟩, e, -⟩ := h
  rw [← hasNonzeroCupCube_congr e, F'.hasNonzeroCupCube_iff hτ g,
    ← exists_parityForm_ne_one_iff F'.isSymm_linkingMatrix,
    ← sum_parityWeight_eq_zero_iff F'.isSymm_linkingMatrix,
    hiso.matrixCongruent_linkingMatrix.sum_parityWeight_eq F.isSymm_linkingMatrix,
        hx.eq_parityGaussSum]
  simp

end Canon

end
