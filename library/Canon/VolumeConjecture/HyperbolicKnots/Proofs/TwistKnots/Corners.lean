import Canon.VolumeConjecture.HyperbolicKnots.Proofs.CornerCount.Cocycle
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.TwistKnots.Gluing

/-!
# The corners of the tetrahedra of a twist knot in its cusp

The corners of the four tetrahedra of a twist knot cover the torus of the cusp once: their sum is
`-1` for coordinates that the meridian and the longitude translate by the unit vectors.

## Main results

* `KashaevVolumeConjecture.TwistKnots.sum_cornerSum_tetrahedron`
-/

open KashaevVolumeConjecture.CornerCount

namespace KashaevVolumeConjecture.TwistKnots

variable {G P : Type*} [Group G] [MulAction G P] {F e : P} {q : P → ℤ × ℤ} {x y c m : G}

/-- **The corners of the tetrahedra of a twist knot have the sum `-1`.** -/
theorem sum_cornerSum_tetrahedron (hc : c * x * y = y * x) (hcm : Commute c m)
    (hm : m * x * m⁻¹ = x * y * x⁻¹) (hx : x • F = F) (hκ : (m⁻¹ * x * m * y) • F = F)
    (hce : c • e = e) (hme : m • e = e) (he : ∀ δ : G, δ • F ≠ e) (hF : m • F ≠ F)
    (hq : IsTranslated G F q)
    (hq' : ∀ z, z ≠ F → q (x • z) = q z + (1, 0) ∧ q ((m⁻¹ * x * m * y) • z) = q z + (0, 1)) :
    ∑ t, orientation t * cornerSum G F q (tetrahedron y m F e t) = -1 := by
  have h1 := mul_eq_of_relation hc hm
  have h2 := mul_mul_eq_of_relation hc hcm hm
  have he' : ∀ δ : G, δ • F ≠ y⁻¹ • e := fun δ h => he (y * δ) (by rw [mul_smul, h, smul_inv_smul])
  have hne : ∀ δ : G, δ • e ≠ F := fun δ h => he δ⁻¹ (by rw [← h, inv_smul_smul])
  have p1 : x • m⁻¹ • y⁻¹ • e = e := by
    rw [smul_eq_iff_eq_inv_smul, inv_smul_eq_iff, inv_smul_eq_iff, smul_smul y, h1, mul_smul,
      smul_inv_smul, mul_smul, hme, hce]
  have p2 : x • (m * y)⁻¹ • y⁻¹ • e = y⁻¹ • e := by
    rw [smul_eq_iff_eq_inv_smul, inv_smul_eq_iff, inv_smul_eq_iff, smul_smul y, ← mul_assoc, h2,
      mul_smul _ x, smul_inv_smul, mul_smul, smul_inv_smul, hme]
  have p3 : x • (m * y) • F = m • F := by
    rw [mul_smul, mul_smul, mul_smul, inv_smul_eq_iff] at hκ
    rw [mul_smul, hκ]
  have p4 : y⁻¹ • (m * y) • F = (m * y) • F := by
    rw [inv_smul_eq_iff, smul_smul, ← mul_assoc, h2, mul_smul _ x, hx]
  have p5 : x • (m * y)⁻¹ • F = (m * m * y)⁻¹ • (m * y) • F := by
    rw [eq_inv_smul_iff, smul_smul, smul_smul]
    refine congrArg (· • F) ?_
    rw [mul_assoc m m, mul_assoc m, ← h2]
    group
  obtain ⟨hd, hd'⟩ := smul_ne hc hcm hm hx hκ hF
  have r1 : m⁻¹ • e = e := inv_smul_eq_iff.2 hme.symm
  have r2 : (m * y)⁻¹ • e = y⁻¹ • e := by rw [_root_.mul_inv_rev, mul_smul, r1]
  have r3 : (m * m * y)⁻¹ • m • F = (m * y)⁻¹ • F := by
    rw [smul_smul]
    congr 1
    group
  have r4 : m⁻¹ • (m * m * y) • F = (m * y) • F := by
    rw [smul_smul]
    congr 1
    group
  have r5 : (m * y)⁻¹ • (m * m * y) • F = (m * y) • F := by
    rw [_root_.mul_inv_rev, mul_smul, r4, p4]
  have t0 := cornerSum_smul_smul hq he he' (α := m) (β := 1) (by rwa [one_smul])
  have t1 := cornerSum_smul_smul hq he he' (α := m * m * y) (β := m) (fun h => hd (by
    rw [mul_assoc, mul_smul] at h
    exact smul_left_cancel _ h))
  have t2 := cornerSum_smul_smul hq he he' hd'
  have t3 := cornerSum_smul_smul hq he he' (α := m * y) (β := 1) (by rwa [one_smul])
  simp only [one_smul, inv_one, r1, r2, r3, r4, r5, ← p5] at t0 t1 t2 t3
  have e1 := congrArg Prod.fst (hq' (m⁻¹ • y⁻¹ • e) (by rw [smul_smul]; exact hne _)).1
  have e2 := congrArg Prod.fst (hq' ((m * y)⁻¹ • y⁻¹ • e) (by rw [smul_smul]; exact hne _)).1
  have e3 := congrArg Prod.snd (hq' ((m * y)⁻¹ • F) fun h => hd (inv_smul_eq_iff.1 h).symm).2
  have e4 := congrArg Prod.snd (hq' ((m * y) • F) hd).1
  have e5 := congrArg Prod.snd (hq' ((m * y)⁻¹ • F) fun h => hd (inv_smul_eq_iff.1 h).symm).1
  rw [p1] at e1
  rw [p2] at e2
  rw [p3] at e4
  have p6 : (m⁻¹ * x * m * y) • (m * y)⁻¹ • F = m⁻¹ • F := by
    rw [mul_assoc _ m, mul_smul, smul_inv_smul, mul_smul, hx]
  rw [p6] at e3
  rw [Fin.sum_univ_four]
  change 1 * cornerSum G F q ![e, y⁻¹ • e, m • F, F] +
    1 * cornerSum G F q ![e, y⁻¹ • e, (m * m * y) • F, m • F] +
    -1 * cornerSum G F q ![e, y⁻¹ • e, (m * m * y) • F, (m * y) • F] +
    -1 * cornerSum G F q ![e, y⁻¹ • e, (m * y) • F, F] = -1
  rw [t0, t1, t2, t3]
  simp only [Prod.fst_add, Prod.snd_add] at e1 e2 e3 e4 e5
  rw [triangleForm, triangleForm, triangleForm, triangleForm, triangleForm, triangleForm,
    triangleForm, triangleForm, e1, e2, e3, e4, e5]
  ring

end KashaevVolumeConjecture.TwistKnots
