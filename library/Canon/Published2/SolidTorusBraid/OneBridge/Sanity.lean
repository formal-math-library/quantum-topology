import Canon.Published2.SolidTorusBraid.OneBridge
import Canon.Knot.Torus
import Canon.Lemmas.Braid.ClosedBraid.TorusKnot
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.Braid.GammaGroup.CycleBraid
import Canon.Lemmas.Knot.Sphere

/-!
# Tests for one-bridge braids
-/

namespace Published2.SolidTorusBraid

open Braid
open scoped Manifold

/-- Without a bridge the one-bridge braid is a torus knot. -/
theorem isOneBridgeBraid_torusKnot {w q : ℕ} (hw : 2 ≤ w) (hq : 1 ≤ q) (h : Int.gcd q w = 1) :
    IsOneBridgeBraid w 0 q (Knot.torusKnot q w h) := by
  obtain ⟨K₀, hK, he⟩ := exists_isClosure_torusBraid w q hw hq h
  obtain ⟨γ, hγ⟩ := isConj_iff.1 (isConj_torusBraid_dualGarside_zpow w q)
  refine ⟨by omega, K₀, ?_, he ▸ Knot.Link.IsotopicB.refl _⟩
  rw [descendingSegment_of_le le_rfl, one_mul, ← hγ]
  exact hK.conj γ

/-- With four strands, a bridge over two of them and one twist, the one-bridge braid is the
trefoil. -/
theorem isOneBridgeBraid_trefoil :
    IsOneBridgeBraid 4 2 1 (Knot.torusKnot 2 3 (by decide)) := by
  obtain ⟨K₀, hK, he⟩ := exists_isClosure_torusBraid 3 2 (by decide) (by decide) (by decide)
  obtain ⟨γ, hγ⟩ := isConj_iff.1 (isConj_torusBraid_dualGarside_zpow 3 2)
  refine ⟨by decide, K₀, ?_, he ▸ Knot.Link.IsotopicB.refl _⟩
  have h1 := hK.conj γ
  rw [Nat.cast_ofNat, hγ] at h1
  have h2 := h1.stabilise (⟨2, by decide⟩ : Fin (3 + 1 - 1)) rfl true
  -- the two factors of the braid, as words in the generators
  have e3 : dualGarside 3 = BraidGroup.σ ⟨1, by decide⟩ * BraidGroup.σ ⟨0, by decide⟩ := by
    rw [dualGarside, descendingSegment, show ((List.finRange (3 - 1)).filter fun k =>
      0 ≤ k.val ∧ k.val < 3 - 1).reverse = [⟨1, by decide⟩, ⟨0, by decide⟩] by decide]
    simp
  have e4 : descendingSegment 4 0 2 =
      BraidGroup.σ ⟨1, by decide⟩ * BraidGroup.σ ⟨0, by decide⟩ := by
    rw [descendingSegment, show ((List.finRange (4 - 1)).filter fun k =>
      0 ≤ k.val ∧ k.val < 2).reverse = [⟨1, by decide⟩, ⟨0, by decide⟩] by decide]
    simp
  have hd : BraidGroup.inclSucc 3 (dualGarside 3) = descendingSegment 4 0 2 := by
    rw [e3, e4, map_mul, BraidGroup.inclSucc_σ, BraidGroup.inclSucc_σ]
  have hg : dualGarside 4 = BraidGroup.σ ⟨2, by decide⟩ * descendingSegment 4 0 2 := by
    rw [e4, dualGarside, descendingSegment, show ((List.finRange (4 - 1)).filter fun k =>
      0 ≤ k.val ∧ k.val < 4 - 1).reverse = [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] by
        decide]
    simp
  -- the braid is conjugate to the stabilised torus braid on three strands
  rw [map_zpow, hd, if_pos rfl] at h2
  have h3 := h2.conj (descendingSegment 4 0 2)⁻¹
  convert h3 using 1
  rw [hg]
  group

/-- The sign of the permutation of a one-bridge braid. -/
private theorem sign_oneBridge {w b : ℕ} (hb : b < w) (t : ℤ) :
    Equiv.Perm.sign (BraidGroup.toPerm w (descendingSegment w 0 b * dualGarside w ^ t)) =
      (-1) ^ b * ((-1) ^ (w - 1)) ^ t := by
  have hσ : ∀ a, a ≤ w - 1 → Equiv.Perm.sign (BraidGroup.toPerm w (descendingSegment w 0 a)) =
      (-1) ^ a := fun a ha => by
    have h : ∀ k ∈ List.range' 0 (a - 0), ((⇑Equiv.Perm.sign ∘ ⇑(BraidGroup.toPerm w)) ∘
        BraidGroup.σNat w) k = -1 := fun k hk => by
      have hk' : k < w - 1 := by
        have := List.mem_range'_1.1 hk
        omega
      simp only [Function.comp_apply]
      rw [BraidGroup.σNat_of_lt hk', BraidGroup.toPerm_σ_eq_swap, Equiv.Perm.sign_swap]
      exact fun h => by simpa using congrArg Fin.val h
    rw [descendingSegment_eq_prod_range' ha, map_list_prod, map_list_prod, List.map_map,
      List.map_map, List.map_reverse, List.prod_reverse, List.map_congr_left h, List.map_const',
      List.prod_replicate, List.length_range', Nat.sub_zero]
  rw [map_mul, map_mul, map_zpow, map_zpow, hσ b (by omega), dualGarside, hσ _ le_rfl]

/-- A one-bridge braid is a knot only if its braid has the parity of a cycle through all strands:
the number of its crossings has the parity of `w - 1`. So with an even number of strands and a
bridge over an odd number of them the number of twists is even. -/
theorem even_of_isOneBridgeBraid {w b : ℕ} {t : ℤ}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsOneBridgeBraid w b t K) : Even (b + (w - 1) * (t - 1)) := by
  obtain ⟨hb, K₀, hK, -⟩ := h
  obtain ⟨n, rfl⟩ : ∃ n, w = n + 1 := ⟨w - 1, by omega⟩
  have hc := Equiv.Perm.isConj_of_forall_sameCycle (f := BraidGroup.toPerm (n + 1) _)
    (g := finRotate (n + 1)) hK.sameCycle_toPerm (by
      simpa using ClosedBraid.sameCycle_finRotate_pow n.succ_pos (Nat.coprime_one_left (n + 1)))
  have hs := isConj_iff_eq.1 (MonoidHom.map_isConj Equiv.Perm.sign hc)
  rw [sign_oneBridge hb, sign_finRotate, Nat.add_sub_cancel] at hs
  have hz : (-1 : ℤˣ) ^ ((b : ℤ) + ((n + 1 : ℕ) - 1) * (t - 1)) = 1 := by
    rw [show (b : ℤ) + ((n + 1 : ℕ) - 1) * (t - 1) = b + n * t - n by push_cast; ring, zpow_sub,
      zpow_add, zpow_mul, zpow_natCast, zpow_natCast, hs, mul_inv_cancel]
  refine (Int.even_or_odd _).resolve_right fun ⟨k, hk⟩ => ?_
  rw [hk, zpow_add, zpow_mul] at hz
  have h2 : ((-1 : ℤˣ) ^ (2 : ℤ)) = 1 := rfl
  rw [h2, one_zpow, one_mul] at hz
  exact absurd hz (by decide)

/-- A one-bridge braid is determined by its parameters, up to isotopy. -/
theorem isotopic_of_isOneBridgeBraid {w b : ℕ} {t : ℤ}
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsOneBridgeBraid w b t K) (h' : IsOneBridgeBraid w b t K') : K.IsotopicB K' := by
  obtain ⟨-, K₀, hK, he⟩ := h
  obtain ⟨-, K₀', hK', he'⟩ := h'
  exact he.symm.trans ((Knot.Link.IsotopicB.toSphere
    (Knot.Link.equivalent_iff_isotopic.1 (hK.equivalent hK'))).trans he')

end Published2.SolidTorusBraid
