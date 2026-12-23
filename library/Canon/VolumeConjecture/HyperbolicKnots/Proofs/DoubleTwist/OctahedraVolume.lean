import Canon.VolumeConjecture.HyperbolicKnots.Proofs.CornerCount.AxisCount
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.Holonomy
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.OctahedraCorners
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.RepresentationVolume.EquivariantMap

/-!
# The octahedra of a double twist knot have its volume

Take a complete hyperbolic structure on the complement of the double twist knot `J(k, 2n)`.  In its
group the quotient `v` of the meridians and the word `w` of the first band fix no translate of the
fixed point `F` of a meridian.  With fixed points of `v` and `w` as ends of the axes, the eight
tetrahedra of the two octahedra of the knot have the volume of the complement up to sign, and every
representation of the group gives them at most this volume.

## Main results

* `KashaevVolumeConjecture.DoubleTwist.exists_octahedra_even`
* `KashaevVolumeConjecture.DoubleTwist.exists_octahedra_odd`
-/

noncomputable section

open Finset Hyperbolic Hyperbolic.CompleteStructure MeasureTheory FurtherNotions.IdealDegree
  FiniteTypeFoundations
open scoped Manifold MatrixGroups OnePoint

namespace KashaevVolumeConjecture.DoubleTwist

open CornerCount Published3

section Frame

variable {G P : Type*} [Group G] [MulAction G P] {F p₁ p₂ : P} {a b v w L : G} {r n : ℤ}

/-- The relation of the two meridians, written with their quotient. -/
theorem mul_zpow_neg (hv : v = b * a⁻¹) (hrel : w ^ n * a = b * w ^ n) :
    v * w ^ (-n) = b * w ^ (-n) * b⁻¹ := by
  rw [hv, mul_assoc, mul_assoc, zpow_neg, ← mul_inv_rev, ← mul_inv_rev, hrel]

/-- The relations of an even first band follow from the relation of the two meridians. -/
theorem EvenFrame.of_relation (hv : v = b * a⁻¹) (hw : w = v ^ r * (b⁻¹ * a) ^ r)
    (hL : L = v ^ (-r) * w ^ n * v ^ r * w ^ (-n)) (hrel : w ^ n * a = b * w ^ n) (hbF : b • F = F)
    (hLF : L • F = F) (h₁ : v • p₁ = p₁) (h₂ : w • p₂ = p₂) :
    EvenFrame b v (v ^ r) (w ^ (-n)) L F p₁ p₂ where
  smul_X := hbF
  smul_L := hLF
  smul_v := h₁
  smul_A := MulAction.mem_stabilizer_iff.1 (zpow_mem (MulAction.mem_stabilizer_iff.2 h₁) r)
  smul_B := MulAction.mem_stabilizer_iff.1 (zpow_mem (MulAction.mem_stabilizer_iff.2 h₂) (-n))
  comm := (Commute.zpow_self _ r).eq
  mul_L := by rw [hL]; group
  mul_v := mul_zpow_neg hv hrel
  smul_w := by
    rw [hw, (zpow_inv_mul_eq a b r).2, ← hv, zpow_neg] at h₂
    have h := congrArg (b • (v ^ r)⁻¹ • ·) h₂
    simp only [mul_smul, inv_smul_smul, smul_inv_smul] at h
    rw [← h, smul_inv_smul]

/-- The relations of an odd first band follow from the relation of the two meridians. -/
theorem OddFrame.of_relation (hv : v = b * a⁻¹) (hw : w = v ^ r * (b * a) * (b⁻¹ * a) ^ r)
    (hL : L = v ^ (-r) * w ^ (-n) * v ^ r * b * w ^ (-n)) (hrel : w ^ n * a = b * w ^ n)
    (hbF : b • F = F) (hLF : L • F = F) (h₁ : v • p₁ = p₁) (h₂ : w • p₂ = p₂) :
    OddFrame b v (v ^ r) (w ^ (-n)) L F p₁ p₂ where
  smul_X := hbF
  smul_L := hLF
  smul_v := h₁
  smul_A := MulAction.mem_stabilizer_iff.1 (zpow_mem (MulAction.mem_stabilizer_iff.2 h₁) r)
  smul_B := MulAction.mem_stabilizer_iff.1 (zpow_mem (MulAction.mem_stabilizer_iff.2 h₂) (-n))
  comm := (Commute.zpow_self _ r).eq
  mul_L := by rw [hL]; group
  mul_v := mul_zpow_neg hv hrel
  smul_w := by
    rw [hw, (zpow_inv_mul_eq a b r).2, ← hv, zpow_neg] at h₂
    rw [← mul_smul v, (Commute.self_zpow v r).eq]
    generalize v ^ r = A at h₂ ⊢
    have h := congrArg (b • a⁻¹ • b⁻¹ • A⁻¹ • ·) h₂
    simp only [hv, mul_smul, inv_smul_smul, smul_inv_smul] at h ⊢
    rw [← h, smul_inv_smul]

/-- The power of the second element does not fix the fixed point of the meridian. -/
theorem zpow_neg_smul_ne (hv : v = b * a⁻¹) (hrel : w ^ n * a = b * w ^ n) (hbF : b • F = F)
    (hvF : v • F ≠ F) : w ^ (-n) • F ≠ F := fun e => hvF (by
  rw [zpow_neg, inv_smul_eq_iff] at e
  have h1 := congrArg (· • F) hrel
  simp only [mul_smul, ← e, hbF] at h1
  rw [hv, mul_smul, inv_smul_eq_iff.2 (smul_left_cancel _ (e.symm.trans h1.symm)), hbF])

end Frame

/-- The two elements round the bands of a double twist knot have no conjugates that commute with the
meridian. -/
theorem not_commute_conj {G : Type} [Group G] {a b : G} {k n : ℤ} (h0 : k * n ≠ 0)
    (h1 : k * n ≠ 1) (h : IsTwoBridgePair (doubleTwistWord k ^ n) a b) (δ : G) :
    ¬Commute b (δ⁻¹ * (b * a⁻¹) * δ) ∧
      ¬Commute b (δ⁻¹ * FreeGroup.lift ![a, b] (doubleTwistWord k) * δ) := by
  have hD := two_mul_mul_eq_one k n
  have hD1 : Nontrivial (ZMod (2 * k * n - 1).natAbs) := ZMod.nontrivial_iff.2 fun h => by
    rw [mul_assoc] at h
    omega
  generalize (2 * k * n - 1).natAbs = D at hD hD1
  obtain ⟨hab, φ, ha, hb, d, hda, hdb, -⟩ := exists_perm_degree hD h
  have key : ∀ (u : G) (t : ZMod D), (∀ i c, (φ u (i, c)).1 = i + t) →
      Commute b (δ⁻¹ * u * δ) → 2 * t = 0 := fun u t hu hc => by
    obtain ⟨s, f, hδ⟩ := exists_apply_eq hab ha hb hda hdb δ
    obtain ⟨s', f', hg⟩ := exists_apply_eq hab ha hb hda hdb (δ⁻¹ * u * δ)
    have e1 : (φ (δ * (δ⁻¹ * u * δ)) (1, 0)).1 = (φ (u * δ) (1, 0)).1 := by
      rw [mul_assoc, mul_inv_cancel_left]
    have e2 := congrArg (fun g => (φ g (0, 0)).1) hc.eq
    simp only [map_mul φ δ, map_mul φ b, map_mul φ u, map_mul φ _ b, Equiv.Perm.mul_apply, hδ, hg,
      hu, hb, permB_apply] at e1 e2
    linear_combination -2 * e1 - ((d δ).toAdd.negOnePow : ℤ) * e2
  have hw : φ (FreeGroup.lift ![a, b] (doubleTwistWord k)) =
      FreeGroup.lift ![permA D, permB D] (doubleTwistWord k) := by
    have : φ.comp (FreeGroup.lift ![a, b]) = FreeGroup.lift ![permA D, permB D] :=
      FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp [ha, hb]
    rw [← this, MonoidHom.comp_apply]
  refine ⟨fun hc => one_ne_zero (α := ZMod D) ?_, fun hc => one_ne_zero (α := ZMod D) ?_⟩
  · have h2 := key _ 2 (fun i c => ?_) hc
    · linear_combination (k * n) ^ 2 * h2 - (2 * k * n + 1) * hD
    · rw [map_mul, map_inv, ha, hb]
      simpa using congrArg Prod.fst (zpow_mul_inv_apply 1 i c)
  · have h2 := key _ (2 * k) (fun i c => by rw [hw, lift_doubleTwistWord_apply]) hc
    linear_combination k * n ^ 2 * h2 - (2 * k * n + 1) * hD

section Stabiliser

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {N : ℕ} {m l : Fin N → S.Γ}
  {g : Fin N → SL(2, ℂ)} {s t : Fin N → ℂ} {F p₁ p₂ : OnePoint ℂ} {a b v w : S.Γ}

/-- The elements round the bands fix no translate of the fixed point of the meridian. -/
theorem smul_smul_ne (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g s t) {k n : ℤ}
    (h0 : k * n ≠ 0) (h1 : k * n ≠ 1) (hab : IsTwoBridgePair (doubleTwistWord k ^ n) a b)
    (hv : v = b * a⁻¹) (hw : w = FreeGroup.lift ![a, b] (doubleTwistWord k)) :
    letI := infinityAction hΓ
    b • F = F → ∀ δ : S.Γ, v • δ • F ≠ δ • F ∧ w • δ • F ≠ δ • F := by
  let _ := infinityAction hΓ
  intro hb δ
  have key : ∀ u : S.Γ, u • δ • F = δ • F → Commute b (δ⁻¹ * u * δ) := fun u hu =>
    RepresentationVolume.mul_comm_of_smul_eq hΓ h F b hb _ (by
      rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hu, inv_smul_smul])
  have h2 := not_commute_conj h0 h1 hab δ
  rw [← hv, ← hw] at h2
  exact ⟨fun h => h2.1 (key v h), fun h => h2.2 (key w h)⟩

/-- The octahedra for an even first band have the volume of the manifold up to sign. -/
theorem EvenFrame.hasMaximalVolume (hΓ : S.IsOriented) (hvol : S.volume ≠ ⊤)
    (h : S.IsCuspCoordinates m l g s t) (hF : IsParabolicFixedPoint S.Γ F) {X v A B L : S.Γ} :
    letI := infinityAction hΓ
    EvenFrame X v A B L F p₁ p₂ → MulAction.stabilizer S.Γ F = Subgroup.closure {X, L} →
    (∀ δ : S.Γ, δ • F ≠ p₁) → (∀ δ : S.Γ, δ • F ≠ p₂) → A • F ≠ F → B • F ≠ F →
    HasMaximalVolume hΓ evenSign (evenTetrahedra X v A B F p₁ p₂) := by
  let _ := infinityAction hΓ
  intro hE hst hp₁ hp₂ hA hB
  have hXp₂ : ∀ δ : S.Γ, δ • F ≠ X • p₂ := fun δ h => hp₂ (X⁻¹ * δ) (by
    rw [mul_smul, h, inv_smul_smul])
  exact hasMaximalVolume_of_axis hΓ hvol h hF evenPair_involutive evenSign_evenPair hst
    (fun t δ => by fin_cases t <;> first | exact ⟨hp₁ δ, hp₂ δ⟩ | exact ⟨hp₁ δ, hXp₂ δ⟩)
    (hE.exists_smul_ne hA hB)
    (fun q hq hq' => by
      rw [hE.sum_cornerSum hq (fun y hy => (hq' y hy).1) (fun y hy => (hq' y hy).2) hp₁ hp₂ hA hB]
      exact isUnit_one.neg)
    hE.exists_smul

/-- The octahedra for an odd first band have the volume of the manifold up to sign. -/
theorem OddFrame.hasMaximalVolume (hΓ : S.IsOriented) (hvol : S.volume ≠ ⊤)
    (h : S.IsCuspCoordinates m l g s t) (hF : IsParabolicFixedPoint S.Γ F) {X v A B L : S.Γ} :
    letI := infinityAction hΓ
    OddFrame X v A B L F p₁ p₂ → MulAction.stabilizer S.Γ F = Subgroup.closure {X, L} →
    (∀ δ : S.Γ, δ • F ≠ p₁) → (∀ δ : S.Γ, δ • F ≠ p₂) → A • F ≠ B • F → B • F ≠ F →
    HasMaximalVolume hΓ oddSign (oddTetrahedra X v A B F p₁ p₂) := by
  let _ := infinityAction hΓ
  intro hE hst hp₁ hp₂ hAB hB
  have hXp₂ : ∀ δ : S.Γ, δ • F ≠ X • p₂ := fun δ h => hp₂ (X⁻¹ * δ) (by
    rw [mul_smul, h, inv_smul_smul])
  exact hasMaximalVolume_of_axis hΓ hvol h hF oddPair_involutive oddSign_oddPair hst
    (fun t δ => by fin_cases t <;> first | exact ⟨hp₁ δ, hp₂ δ⟩ | exact ⟨hp₁ δ, hXp₂ δ⟩)
    (hE.exists_smul_ne hAB hB)
    (fun q hq hq' => by
      rw [hE.sum_cornerSum hq (fun y hy => (hq' y hy).1) (fun y hy => (hq' y hy).2) hp₁ hp₂ hAB hB]
      exact isUnit_one.neg)
    hE.exists_smul

end Stabiliser

section Knot

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {S : CompleteStructure K.complement}

/-- **The octahedra of a hyperbolic double twist knot with an even first band** have its volume up
to sign. -/
theorem exists_octahedra_even {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : Knot.IsDoubleTwist (2 * m) (2 * n) K) (hΓ : S.IsOriented) (hS : S.volume < ⊤) :
    letI := infinityAction hΓ
    ∃ (a b v w : S.Γ) (F : OnePoint ℂ), IsTwoBridgePair (doubleTwistWord (2 * m) ^ n) a b ∧
      v = b * a⁻¹ ∧ w = v ^ m * (b⁻¹ * a) ^ m ∧ w ^ n * a = b * w ^ n ∧
      (∀ y : OnePoint ℂ, b • y = y ↔ y = F) ∧
      MulAction.stabilizer S.Γ F = Subgroup.closure {b, v ^ (-m) * w ^ n * v ^ m * w ^ (-n)} ∧
      (∀ δ : S.Γ, v • δ • F ≠ δ • F ∧ w • δ • F ≠ δ • F) ∧
      ∀ p₁ p₂ : OnePoint ℂ, v • p₁ = p₁ → w • p₂ = p₂ →
        HasMaximalVolume hΓ evenSign (evenTetrahedra b v (v ^ m) (w ^ (-n)) F p₁ p₂) := by
  let _ := infinityAction hΓ
  obtain ⟨a, b, v, w, F, hab, hv, hw, hrel, hF, hfix, hst⟩ := exists_holonomy_even hm hn h hΓ hS
  obtain ⟨-, -, m', l', g, t, τ, -, -, hdata⟩ := exists_pair_isCuspData (by omega) h S hS
  have hc := isCuspCoordinates_of_isCuspData (hdata.height_pos ()) hdata
  have hb := (hfix F).2 rfl
  have hmn : 2 * m * n ≠ 0 ∧ 2 * m * n ≠ 1 := by
    rw [mul_assoc]
    have := mul_ne_zero hm hn
    omega
  have hne := smul_smul_ne hΓ hc hmn.1 hmn.2 hab hv
    (hw.trans (by rw [lift_doubleTwistWord_even, hv])) hb
  refine ⟨a, b, v, w, F, hab, hv, hw, hrel, hfix, hst, hne, fun p₁ p₂ h₁ h₂ => ?_⟩
  have h1 := hne 1
  rw [one_smul] at h1
  have hE := EvenFrame.of_relation hv hw rfl hrel hb
    (MulAction.mem_stabilizer_iff.1 (hst ▸ Subgroup.subset_closure (by simp))) h₁ h₂
  refine hE.hasMaximalVolume hΓ hS.ne hc hF hst (fun δ h => (hne δ).1 (by rw [h, h₁]))
    (fun δ h => (hne δ).2 (by rw [h, h₂])) (fun e => h1.2 ?_) (zpow_neg_smul_ne hv hrel hb h1.1)
  rw [hw, (zpow_inv_mul_eq a b m).2, ← hv, zpow_neg, mul_smul, mul_smul, mul_smul, hb,
    inv_smul_eq_iff.2 e.symm, inv_smul_eq_iff.2 hb.symm, e]

/-- **The octahedra of a hyperbolic double twist knot with an odd first band** have its volume up
to sign. -/
theorem exists_octahedra_odd {r n : ℤ} (hr : 3 ≤ |2 * r + 1|) (hn : 2 ≤ |n|)
    (h : Knot.IsDoubleTwist (2 * r + 1) (2 * n) K) (hΓ : S.IsOriented) (hS : S.volume < ⊤) :
    letI := infinityAction hΓ
    ∃ (a b v w : S.Γ) (F : OnePoint ℂ), IsTwoBridgePair (doubleTwistWord (2 * r + 1) ^ n) a b ∧
      v = b * a⁻¹ ∧ w = v ^ r * (b * a) * (b⁻¹ * a) ^ r ∧ w ^ n * a = b * w ^ n ∧
      (∀ y : OnePoint ℂ, b • y = y ↔ y = F) ∧
      MulAction.stabilizer S.Γ F =
        Subgroup.closure {b, v ^ (-r) * w ^ (-n) * v ^ r * b * w ^ (-n)} ∧
      (∀ δ : S.Γ, v • δ • F ≠ δ • F ∧ w • δ • F ≠ δ • F) ∧
      ∀ p₁ p₂ : OnePoint ℂ, v • p₁ = p₁ → w • p₂ = p₂ →
        HasMaximalVolume hΓ oddSign (oddTetrahedra b v (v ^ r) (w ^ (-n)) F p₁ p₂) := by
  let _ := infinityAction hΓ
  obtain ⟨a, b, v, w, F, hab, hv, hw, hrel, hF, hfix, hst⟩ := exists_holonomy_odd hr hn h hΓ hS
  obtain ⟨-, -, m', l', g, t, τ, -, -, hdata⟩ := exists_pair_isCuspData (by omega) h S hS
  have hc := isCuspCoordinates_of_isCuspData (hdata.height_pos ()) hdata
  have hb := (hfix F).2 rfl
  have hrn : (2 * r + 1) * n ≠ 0 ∧ (2 * r + 1) * n ≠ 1 := by
    have h1 : 6 ≤ |(2 * r + 1) * n| := by
      rw [abs_mul]
      nlinarith
    constructor <;> intro h2 <;> rw [h2] at h1 <;> norm_num at h1
  have hne := smul_smul_ne hΓ hc hrn.1 hrn.2 hab hv
    (hw.trans (by rw [lift_doubleTwistWord_odd, hv])) hb
  refine ⟨a, b, v, w, F, hab, hv, hw, hrel, hfix, hst, hne, fun p₁ p₂ h₁ h₂ => ?_⟩
  have h1 := hne 1
  rw [one_smul] at h1
  have hE := OddFrame.of_relation hv hw rfl hrel hb
    (MulAction.mem_stabilizer_iff.1 (hst ▸ Subgroup.subset_closure (by simp))) h₁ h₂
  refine hE.hasMaximalVolume hΓ hS.ne hc hF hst (fun δ h => (hne δ).1 (by rw [h, h₁]))
    (fun δ h => (hne δ).2 (by rw [h, h₂])) (fun e => (hne (v ^ r)).2 ?_)
    (zpow_neg_smul_ne hv hrel hb h1.1)
  have h2 : b • v ^ r • F = v ^ r • v • F := by
    rw [← mul_smul _ v, hE.comm, mul_smul v, e, ← mul_smul v, hE.mul_v, mul_smul, mul_smul,
      inv_smul_eq_iff.2 hb.symm]
  rw [hw, (zpow_inv_mul_eq a b r).2, ← hv, zpow_neg]
  simp only [mul_smul, h2, inv_smul_smul]
  rw [hv, mul_smul, inv_smul_smul, smul_inv_smul, hb]

end Knot

end KashaevVolumeConjecture.DoubleTwist

end
