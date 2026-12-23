import Canon.Bridge.Proofs.Hyperbolic.Knot
import Canon.Lemmas.Manifold3.Pattern.Step.FacePoint
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.OctahedraVolume
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.TwistKnots.Corners
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.TwistKnots.VolumeBounds

/-!
# The volume of the twist knots

The volume of a hyperbolic twist knot is `2π` times the real part of the potential at its saddle.

## Main results

* `KashaevVolumeConjecture.TwistKnots.IsSaddle.toReal_volume_eq`
-/

noncomputable section

open Hyperbolic Hyperbolic.CompleteStructure Published3 KashaevVolumeConjecture.CornerCount
  KashaevVolumeConjecture.DoubleTwist
open scoped Manifold MatrixGroups OnePoint Real

namespace KashaevVolumeConjecture.TwistKnots

section Group

variable {G : Type*} [Group G] {a b v w : G}

/-- The two forms of the relation between the meridians of a twist knot. -/
theorem twistRelation_inv_inv_iff {n : ℤ} :
    TwistRelation (-n) b⁻¹ a⁻¹ ↔ TwoBridgeRelation (doubleTwistWord (2 * 1) ^ n) a b := by
  rw [TwoBridgeRelation, map_zpow, lift_doubleTwistWord_even, zpow_one, zpow_one, TwistRelation,
    show a⁻¹ * b⁻¹ * a⁻¹⁻¹ * b⁻¹⁻¹ = b⁻¹ * (b * a⁻¹ * (b⁻¹ * a)) * b⁻¹⁻¹ by group, conj_zpow,
    zpow_neg]
  generalize (b * a⁻¹ * (b⁻¹ * a)) ^ n = w
  have h : b⁻¹ * w⁻¹ * b⁻¹⁻¹ * b⁻¹ * (b⁻¹ * w⁻¹ * b⁻¹⁻¹)⁻¹ = b⁻¹ * (w⁻¹ * (b * w))⁻¹ * b⁻¹⁻¹ := by
    group
  rw [h, mul_left_inj, mul_right_inj, inv_inj, inv_mul_eq_iff_eq_mul, eq_comm]

/-- The two forms of the longitude of a twist knot. -/
theorem longitude_eq (hv : v = b * a⁻¹) (hrel : w * a = b * w) :
    (b⁻¹ * w⁻¹ * b⁻¹⁻¹)⁻¹ * b⁻¹ * (b⁻¹ * w⁻¹ * b⁻¹⁻¹) * a⁻¹ = (v⁻¹ * w * v * w⁻¹ * (b * b))⁻¹ := by
  have h1 : a⁻¹ * w⁻¹ = w⁻¹ * b⁻¹ := by rw [← mul_inv_rev, hrel, mul_inv_rev]
  rw [hv, mul_assoc _ (b * a⁻¹), mul_assoc b, h1]
  group

/-- A generator can be changed by a multiple of the other one. -/
theorem closure_inv_pair_eq (b l : G) :
    Subgroup.closure {b⁻¹, (l * (b * b))⁻¹} = Subgroup.closure {b, l} := by
  have hb : b ∈ Subgroup.closure {b, l} := Subgroup.subset_closure (by simp)
  have hb' : b⁻¹ ∈ Subgroup.closure {b⁻¹, (l * (b * b))⁻¹} := Subgroup.subset_closure (by simp)
  have hl : (l * (b * b))⁻¹ ∈ Subgroup.closure {b⁻¹, (l * (b * b))⁻¹} :=
    Subgroup.subset_closure (by simp)
  refine le_antisymm ((Subgroup.closure_le _).2 (Set.pair_subset (inv_mem hb) (inv_mem ?_)))
    ((Subgroup.closure_le _).2 (Set.pair_subset (inv_mem_iff.1 hb') ?_))
  · exact mul_mem (Subgroup.subset_closure (by simp)) (mul_mem hb hb)
  · simpa [mul_assoc] using mul_mem (inv_mem hl) (mul_mem hb' hb')

/-- The second generator of a stabiliser fixes the point. -/
theorem smul_eq_of_stabilizer_eq {P : Type*} [MulAction G P] {F : P} {l : G}
    (h : MulAction.stabilizer G F = Subgroup.closure {b, l}) : l • F = F := by
  rw [← MulAction.mem_stabilizer_iff, h]
  exact Subgroup.subset_closure (by simp)

end Group

variable {n : ℤ} {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The four tetrahedra have the volume of the twist knot. -/
theorem exists_tetrahedra {S : CompleteStructure ↥K.complement} (h : Knot.IsTwistKnot n K)
    (hn : n ≠ 0) (hΓ : S.IsOriented) (hS : S.volume < ⊤) :
    letI := infinityAction hΓ
    ∃ (x y : S.Γ) (p e : OnePoint ℂ), IsParabolicFixedPoint S.Γ p ∧ x • p = p ∧
      (y * x * y⁻¹ * x⁻¹) • e = e ∧ (∀ γ : S.Γ, (y * x * y⁻¹ * x⁻¹) • γ • p ≠ γ • p) ∧
      TwistRelation (-n) x y ∧
      (∀ (H : Type) [Group H] (A B : H), TwistRelation (-n) A B →
        ∃ f : S.Γ →* H, f x = A ∧ f y = B) ∧
      HasMaximalVolume hΓ orientation (tetrahedron y ((y * x * y⁻¹ * x⁻¹) ^ (-n)) p e) := by
  let _ := infinityAction hΓ
  obtain ⟨a, b, v, w, F, hab, hv, hw, hrel, hF, hfix, hst⟩ :=
    exists_holonomy_even one_ne_zero hn h hΓ hS
  obtain ⟨-, -, m', l', g, t, τ, -, -, hdata⟩ := exists_pair_isCuspData (by omega) h S hS
  have hc := isCuspCoordinates_of_isCuspData (hdata.height_pos ()) hdata
  have hb := (hfix F).2 rfl
  have hne := smul_smul_ne hΓ hc (k := 2 * 1) (n := n) (by omega) (by omega) hab hv
    (hw.trans (by rw [lift_doubleTwistWord_even, hv])) hb
  have hbF : b⁻¹ • F = F := inv_smul_eq_iff.2 hb.symm
  have hcw : a⁻¹ * b⁻¹ * a⁻¹⁻¹ * b⁻¹⁻¹ = b⁻¹ * w * b⁻¹⁻¹ := by
    rw [hw, hv]
    group
  have hm : (a⁻¹ * b⁻¹ * a⁻¹⁻¹ * b⁻¹⁻¹) ^ (-n) = b⁻¹ * (w ^ n)⁻¹ * b⁻¹⁻¹ := by
    rw [hcw, conj_zpow, zpow_neg]
  obtain ⟨-, hxy, hom⟩ := Links.TwoBridge.isTwoBridgePair_iff_exists_lift.1 hab
  rw [← twistRelation_inv_inv_iff] at hxy
  obtain ⟨e, he⟩ := exists_moebiusAtInfinity_eq_self
    ((lift hΓ).toFun (a⁻¹ * b⁻¹ * a⁻¹⁻¹ * b⁻¹⁻¹))
  replace he : (a⁻¹ * b⁻¹ * a⁻¹⁻¹ * b⁻¹⁻¹) • e = e := he
  have hce : ∀ δ : S.Γ, (a⁻¹ * b⁻¹ * a⁻¹⁻¹ * b⁻¹⁻¹) • δ • F ≠ δ • F := fun δ h => by
    rw [hcw, mul_smul, mul_smul, inv_smul_eq_iff, inv_inv, smul_smul b] at h
    exact (hne _).2 h
  have heF : ∀ δ : S.Γ, δ • F ≠ e := fun δ h => hce δ (by rw [h, he])
  refine ⟨b⁻¹, a⁻¹, F, e, hF, hbF, he, hce, hxy, fun H _ A B hAB => ?_, ?_⟩
  · obtain ⟨f, hfa, hfb⟩ := hom H B⁻¹ A⁻¹
      (twistRelation_inv_inv_iff.1 (by rwa [inv_inv, inv_inv]))
    exact ⟨f, by rw [map_inv, hfb, inv_inv], by rw [map_inv, hfa, inv_inv]⟩
  have hcm := Commute.self_zpow (a⁻¹ * b⁻¹ * a⁻¹⁻¹ * b⁻¹⁻¹) (-n)
  have hc0 : a⁻¹ * b⁻¹ * a⁻¹⁻¹ * b⁻¹⁻¹ * b⁻¹ * a⁻¹ = a⁻¹ * b⁻¹ := by group
  have hme := MulAction.mem_stabilizer_iff.1
    (Subgroup.zpow_mem _ (MulAction.mem_stabilizer_iff.2 he) (-n))
  have hvF := (hne 1).1
  rw [one_smul] at hvF
  have hmF : (a⁻¹ * b⁻¹ * a⁻¹⁻¹ * b⁻¹⁻¹) ^ (-n) • F ≠ F := fun h => by
    rw [hm, ← zpow_neg, inv_inv, mul_smul, hb, mul_smul, inv_smul_eq_iff, hb] at h
    exact zpow_neg_smul_ne hv hrel hb hvF h
  rw [zpow_neg v, zpow_one, zpow_neg, ← closure_inv_pair_eq, ← longitude_eq hv hrel, ← hm] at hst
  have hκ := smul_eq_of_stabilizer_eq hst
  refine hasMaximalVolume_of_axis hΓ hS.ne hc hF pairing_involutive orientation_pairing hst
    (fun t δ => ?_) (exists_smul_ne hc0 hcm hxy hbF hκ hmF) (fun q hq hq' => ?_)
    (exists_smul hc0 hcm hxy hbF hκ he hme)
  · have h1 : δ • F ≠ a⁻¹⁻¹ • e := fun h => heF (a⁻¹ * δ) (by rw [mul_smul, h, smul_inv_smul])
    fin_cases t <;> exact ⟨heF δ, h1⟩
  · rw [sum_cornerSum_tetrahedron hc0 hcm hxy hbF hκ he hme heF hmF hq hq']
    exact isUnit_one.neg

/-- **The volume of a twist knot is the value of the potential at the saddle.** -/
theorem IsSaddle.toReal_volume_eq {u : ℂ} (hu : IsSaddle |4 * (n : ℝ) - 1| u) (hn : n ≠ 0)
    (h : Knot.IsTwistKnot n K) (hK : K.IsHyperbolic) :
    (Hyperbolic.volume ↥K.complement).toReal = 2 * π * (potential |4 * (n : ℝ) - 1| u).re := by
  obtain ⟨S, hΓ, hS⟩ := hK
  rw [toReal_volume_of_hasHyperbolicVolume Knot.Link.isOrientableManifold_complement
    (S.hasHyperbolicVolume hS)]
  have hn' : |4 * (n : ℝ) - 1| = |4 * ((-n : ℤ) : ℝ) + 1| := by
    rw [← abs_neg]
    congr 1
    push_cast
    ring
  rw [hn'] at hu ⊢
  obtain ⟨-, -, m', l', g, t, τ, -, -, hdata⟩ := exists_pair_isCuspData (by omega) h S hS
  have hc := isCuspCoordinates_of_isCuspData (hdata.height_pos ()) hdata
  obtain ⟨x, y, p, e, hp, hxp, he, hne, hxy, hom, hV⟩ := exists_tetrahedra h hn hΓ hS
  refine le_antisymm (hu.volume_le hΓ hc hS.ne hp hxy (fun h => hne 1 ?_) hxp he hV)
    (hu.le_volume hΓ hc (hom _) hxp he (fun γ h => hne γ (by rw [h, he])) hV)
  rw [← h, mul_inv_cancel_right, mul_inv_cancel, one_smul]

end KashaevVolumeConjecture.TwistKnots

end
