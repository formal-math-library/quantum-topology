/-
The Kirby number of a link with the surgery of a zero-framed unlink.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FirstBetti
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.KirbyTheorem
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BrodaValue

/-!
# Kirby numbers in a ribbon fusion category whose Gauss sums do not vanish

Band slides keep the weighted sum of a link in every ribbon fusion category, so the formula of
Reshetikhin and Turaev with a square root of the product `p⁺ p⁻` of the two Gauss sums in the
place of the root of the dimension is invariant under Kirby moves as soon as that product is not
zero; no modularity enters.

## Main results

* `Dichromatic.IdentityFunctor.linkValue_eq_of_isKirbyEquivalent_of_gaussSum`
* `Dichromatic.IdentityFunctor.colouringSum_eq_of_unlink_surgery`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace Dichromatic.IdentityFunctor

universe w v u

open Canon Canon.SlicedTangle

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [∀ s : Canon.SimpleClass C, HasScalarEnd_o k s.rep]
  [Finite (Canon.SimpleClass C)] [IsFusionCategory k C]

/-- A blow-up keeps the number of a link normalised by a root of the product of the Gauss
sums. -/
theorem linkValue_eq_of_isUnitCircleAdded {D : k} (hD : D ^ 2 = gaussSum k C * gaussSumInv k C)
    (hp : gaussSum k C ≠ 0) (hq : gaussSumInv k C ≠ 0) {A B : SpatialFramedLink}
    (h : A.IsUnitCircleAdded B) :
    Modular.linkValue k C D B = Modular.linkValue k C D A := by
  have hD0 : D ≠ 0 := fun h0 => mul_ne_zero hp hq (by rw [← hD, h0, zero_pow two_ne_zero])
  obtain ⟨d, hd⟩ := A.exists_isNumberedDiagram
  obtain ⟨o, B', hB, hrep, hpos, hneg⟩ := h.exists_stackLabelled hd.representsFramed
  have hk := SlicedTangle.isComponentLabelled_kinkCircleDiagram o
  rw [Modular.linkValue_congr D hB, Modular.linkValue_eq D (hd.isComponentLabelled.stack hk) hrep,
    Modular.linkValue_eq D hd.isComponentLabelled hd.representsFramed, reshetikhinTuraevFormula,
    reshetikhinTuraevFormula, colouringSum_stackLabelled k C hd.isComponentLabelled hk,
    colouringSum_kinkCircleDiagram o hk, hpos, hneg]
  have hr : gaussSumInv k C / D ≠ 0 := div_ne_zero hq hD0
  cases o
  · simp only [Bool.false_eq_true, if_false, Nat.cast_add, Nat.cast_one, add_zero]
    rw [show (A.sigmaPos : ℤ) - (A.sigmaNeg + 1) = A.sigmaPos - A.sigmaNeg - 1 by ring,
      zpow_sub_one₀ hr, pow_succ D (_ + 1)]
    field_simp
  · simp only [if_true, Nat.cast_add, Nat.cast_one, add_zero]
    rw [show (A.sigmaPos : ℤ) + 1 - A.sigmaNeg = A.sigmaPos - A.sigmaNeg + 1 by ring,
      zpow_add_one₀ hr, pow_succ D (_ + 1)]
    field_simp
    linear_combination -colouringSum k C d hd.isComponentLabelled * hD

/-- Kirby equivalent links have one number. -/
theorem linkValue_eq_of_isKirbyEquivalent_of_gaussSum {D : k}
    (hD : D ^ 2 = gaussSum k C * gaussSumInv k C) (hp : gaussSum k C ≠ 0)
    (hq : gaussSumInv k C ≠ 0) {L L' : SpatialFramedLink} (h : L.IsKirbyEquivalent L') :
    Modular.linkValue k C D L = Modular.linkValue k C D L' := by
  have hslide : ∀ {A B : SpatialFramedLink}, A.IsBandSlide B →
      Modular.linkValue k C D A = Modular.linkValue k C D B := fun h =>
    Modular.linkValue_eq_of_isBandSlide D h
  have blowUp : ∀ {P Q : SpatialFramedLink}, P.IsBlowUp Q →
      Modular.linkValue k C D P = Modular.linkValue k C D Q := by
    rintro P Q ⟨A, B, ha, hab, hb⟩
    rw [Modular.linkValue_congr D ha, ← Modular.linkValue_congr D hb,
      linkValue_eq_of_isUnitCircleAdded hD hp hq hab]
  induction h with
  | rel P Q hPQ =>
    rcases hPQ with h | h | h | ⟨A, B, ha, hab, hb⟩
    · exact Modular.linkValue_congr D h
    · exact blowUp h
    · exact (blowUp h).symm
    · rw [Modular.linkValue_congr D ha, hslide hab, Modular.linkValue_congr D hb]
  | refl P => rfl
  | symm P Q _ ih => exact ih.symm
  | trans P Q S _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Some labelled diagram draws `n` circles and has the weighted sum `dim ^ n`. -/
theorem exists_circles_colouringSum (n : ℕ) :
    ∃ (d : SlicedTangle (Fin n) (NoCoupon (Fin n)) [] []) (hd : d.IsComponentLabelled),
      d.linkDiagram.numCrossings = 0 ∧ d.linkDiagram.numFreeCircles = n ∧
      colouringSum k C d hd = sphericalDim k C ^ n := by
  induction n with
  | zero =>
    refine ⟨⟨[], rfl⟩, by unfold IsComponentLabelled; decide +kernel, by decide +kernel,
      by decide +kernel, ?_⟩
    rw [colouringSum, Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
      pow_zero]
    exact Canon.endScalar_id
  | succ n ih =>
    obtain ⟨d, hd, hc, hf, hv⟩ := ih
    have he : (circleDiagram (0 : Fin 1)).IsComponentLabelled := by
      unfold IsComponentLabelled; decide +kernel
    obtain ⟨hfree, e, -⟩ := linkDiagram_stackLabelled_isIso d (circleDiagram (0 : Fin 1))
    refine ⟨d.stackLabelled (circleDiagram 0), hd.stack he, ?_, ?_, ?_⟩
    · refine (Fin.equiv_iff_eq.1 ⟨e⟩).trans ?_
      show d.linkDiagram.numCrossings + _ = 0
      rw [hc]
      decide +kernel
    · refine hfree.trans ?_
      show d.linkDiagram.numFreeCircles + _ = n + 1
      rw [hf]
      congr 1
    · rw [colouringSum_stackLabelled k C hd he, hv, pow_succ]
      congr 1
      simp only [colouringSum, Fin.prod_univ_one, eval_circleDiagram]
      refine (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Canon.SimpleClass C)) _
        (fun s => qdim k s.rep * qdim k s.rep) fun _ => rfl).trans ?_
      rw [sphericalDim]
      exact Finset.sum_congr (by ext; simp) fun s _ => (sq _).symm

/-- If surgery on a framed link gives what surgery on a zero-framed unlink of `n` circles gives,
the weighted sum of a diagram of the link is `dim ^ n`, times `D` to the excess of components,
times `D / p⁻` to the signature, for a root `D` of the product of the Gauss sums. -/
theorem colouringSum_eq_of_unlink_surgery {D : k}
    (hD : D ^ 2 = gaussSum k C * gaussSumInv k C) (hp : gaussSum k C ≠ 0)
    (hq : gaussSumInv k C ≠ 0) {F U : SpatialFramedLink} {N : ClosedOrientedManifold 3}
    (hU : U.toLink = Link.unlink U.numComponents) (hU0 : ∀ i, U.framingNumber i = 0)
    (hFN : F.IsSurgeryPresentation N.orientation) (hUN : U.IsSurgeryPresentation N.orientation)
    {m : ℕ} {d : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []} (hd : d.IsComponentLabelled)
    (hrep : d.linkDiagram.RepresentsFramed F) :
    colouringSum k C d hd = D ^ ((m : ℤ) - U.numComponents) *
      (D / gaussSumInv k C) ^ ((F.sigmaPos : ℤ) - F.sigmaNeg) *
        sphericalDim k C ^ U.numComponents := by
  have hD0 : D ≠ 0 := fun h0 => mul_ne_zero hp hq (by rw [← hD, h0, zero_pow two_ne_zero])
  have hcirc := SpatialFramedLink.representsFramed_circles_of_toLink_eq_unlink hU hU0
  have hM : U.linkingMatrix = 0 :=
    SpatialFramedLink.linkingMatrix_eq_zero_of_numCrossings_eq_zero hcirc rfl
  have hσ : U.sigmaPos = 0 ∧ U.sigmaNeg = 0 := by
    have h2 := SpatialFramedLink.linkingNullity_eq U
    have h3 : U.linkingNullity = U.numComponents := by
      simp [SpatialFramedLink.linkingNullity, hM]
    omega
  obtain ⟨dU, hdU, hc, hf, hv⟩ := exists_circles_colouringSum (k := k) (C := C) U.numComponents
  have hiso := dU.linkDiagram.isIso_circles_of_numCrossings_eq_zero hc
  rw [hf] at hiso
  have h := linkValue_eq_of_isKirbyEquivalent_of_gaussSum hD hp hq
    ((hFN.areOrientedHomeomorphic_iff_isKirbyEquivalent hUN).1 (AreOrientedHomeomorphic.refl _))
  rw [Modular.linkValue_eq D hd hrep, Modular.linkValue_eq D hdU (hcirc.of_isIso hiso.symm),
    reshetikhinTuraevFormula, reshetikhinTuraevFormula, hv, hσ.1, hσ.2, Nat.cast_zero, sub_zero,
    zpow_zero, mul_one] at h
  rw [mul_assoc, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hD0),
    ← eq_inv_mul_iff_mul_eq₀ (zpow_ne_zero _ (div_ne_zero hq hD0))] at h
  rw [h, ← inv_zpow, inv_div, zpow_sub₀ hD0, zpow_natCast, zpow_natCast, pow_succ, pow_succ]
  field_simp

end Dichromatic.IdentityFunctor

end
