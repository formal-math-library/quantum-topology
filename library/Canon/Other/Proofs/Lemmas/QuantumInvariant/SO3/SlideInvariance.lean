import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvenKirbyBracket
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SlideInvariance

/-!
# When two framed links have the same values `⟨·⟩'_r` and `θ_p`

The value `⟨·⟩'_r` is read from the bracket in space threaded with the Kirby colour of even
colours, the number of components and the inertia of the linking matrix. So two framed links with
congruent linking matrices and equal such brackets have the same values.

## Main results

* `Canon.SpatialFramedLink.isSO3RTValue_iff_of_threadValue_eq`
* `Canon.SpatialFramedLink.evenSlide_hypotheses`: at a primitive `2r`-th root of unity for odd
  `r ≥ 3` the hypotheses of the slide over the Kirby colour of even colours hold.
-/

noncomputable section

open Matrix

namespace Canon.SpatialFramedLink

open Skein.SpaceBracket

/-- Two framed links have the same values `⟨·⟩'_r` at every odd `r ≥ 3` and every primitive
`2r`-th root of unity. -/
def HasSameSO3RTValues (A B : SpatialFramedLink) : Prop :=
  ∀ r : ℕ, 3 ≤ r → Odd r → ∀ a : ℂˣ, IsPrimitiveRoot (a : ℂ) (2 * r) →
    ∀ x, A.IsSO3RTValue r a x ↔ B.IsSO3RTValue r a x

/-- Two framed links have the same values `θ_p` at every `p ≥ 3` and every primitive `2p`-th
root of unity. -/
def HasSameThetaValues (A B : SpatialFramedLink) : Prop :=
  ∀ p : ℕ, 3 ≤ p → ∀ a : ℂˣ, IsPrimitiveRoot (a : ℂ) (2 * p) →
    ∀ x, A.IsThetaValue p a x ↔ B.IsThetaValue p a x

variable {F G : SpatialFramedLink}

/-- Framed links with congruent linking matrices and equal brackets threaded with the Kirby colour
of even colours have the same values `⟨·⟩'_r`. -/
theorem isSO3RTValue_iff_of_threadValue_eq (e : Fin F.numComponents ≃ Fin G.numComponents)
    {P : Matrix (Fin F.numComponents) (Fin F.numComponents) ℤ} (hP : IsUnit P.det)
    (hG : G.linkingMatrix.submatrix e e = Pᵀ * F.linkingMatrix * P) (r : ℕ) (a : ℂˣ)
    (h : threadValue a G.toFramedLink (fun _ => ProductToSum.evenKirbyColour a ((r - 1) / 2)) =
      threadValue a F.toFramedLink fun _ => ProductToSum.evenKirbyColour a ((r - 1) / 2)) (x : ℂ) :
    G.IsSO3RTValue r a x ↔ F.IsSO3RTValue r a x := by
  obtain ⟨D, hD⟩ := F.exists_representsFramed
  obtain ⟨E, hE⟩ := G.exists_representsFramed
  rw [hE.isSO3RTValue_iff, hD.isSO3RTValue_iff]
  suffices hv : E.so3RTValue r a = D.so3RTValue r a by rw [hv]
  have hc : E.numComponents = D.numComponents := by
    rw [hE.represents.numComponents_eq, hD.represents.numComponents_eq]
    simpa using (Fintype.card_congr e).symm
  have hi := indices_eq_of_congruence e hP hG hD hE
  rw [LinkDiagram.so3RTValue, LinkDiagram.so3RTValue, hc, hi.1, hi.2,
    hE.bracketEval_evenKirbyBracket_eq, hD.bracketEval_evenKirbyBracket_eq, h]

/-- At a primitive `2r`-th root of unity, `r = 2 M + 1 ≥ 3`, the numbers `A² - A⁻²`, `2` and `r`
are regular and `A ^ (2 r) = 1`. -/
theorem evenSlide_hypotheses {a : ℂˣ} {M : ℕ} (hM : 1 ≤ M)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * (2 * M + 1))) :
    (∀ x : ℂ, (((a ^ (2 : ℤ) : ℂˣ) : ℂ) - ((a ^ (-2 : ℤ) : ℂˣ) : ℂ)) * x = 0 → x = 0) ∧
      (∀ x : ℂ, 2 * x = 0 → x = 0) ∧ a ^ (2 * (2 * M + 1)) = 1 ∧
      ∀ x : ℂ, ((2 * M + 1 : ℕ) : ℂ) * x = 0 → x = 0 :=
  ⟨fun _ hx => (mul_eq_zero.1 hx).resolve_left (by
      simpa [zpow_neg] using LinkDiagram.sq_sub_inv_sq_ne_zero ha (by omega)),
    fun _ hx => (mul_eq_zero.1 hx).resolve_left two_ne_zero,
    Units.ext (by rw [Units.val_pow_eq_pow_val]; exact ha.pow_eq_one),
    fun _ hx => (mul_eq_zero.1 hx).resolve_left (Nat.cast_ne_zero.2 (by omega))⟩

end Canon.SpatialFramedLink

end
