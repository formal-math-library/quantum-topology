import Canon.Published.RootSystem.Linkage
import Canon.Lemmas.Links.RootSystem.Walls
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.RootSystem.AffineWeylFree
import Canon.Lemmas.RootSystem.AlcoveWalls
import Canon.Lemmas.RootSystem.ScaledFormPos
import Canon.Lemmas.Tilting.Linkage.Separation

/-!
# Tests for walls, regular weights and strong linkage

For the datum of a simple Lie algebra the walls are the hyperplanes of the two cases of the
literature, and the weights of the Weyl alcove are regular. If `ℓ` is prime to the ratio of the
square lengths of long and short roots, a weight is regular exactly when its stabilizer in the
affine Weyl group is trivial. Strong linkage is a partial order inside the dominance order and
inside the orbits of the affine Weyl group. All three notions are computed in rank one, and type
`B₂` has a weight that is not regular and two weights of one orbit that are comparable for dominance
and not strongly linked.
-/

namespace Published.RootSystem

namespace LinkageSanity

open QuantumGroup QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- The fundamental weight of rank one has the pairing `1` with the coroot of the simple root. -/
theorem realCorootPairing_typeA1 : realCorootPairing (typeA 1) ![1] ![1] = 1 := by
  have h : (typeA 1).rootNorm ![1] = 2 := by decide
  rw [realCorootPairing, h]
  simp [typeA, ofSymm]

/-- The reflections in the hyperplanes `⟨y, β^∨⟩ = n ℓ` belong to the affine Weyl group. -/
theorem exists_reflection {β : I → ℤ} (hβ : β ∈ C.roots) (ℓ : ℕ) (n : ℤ) :
    ∃ s ∈ C.affineWeylGroup ℓ, ∀ y, s y = y - (C.corootPairing β y - n * ℓ) • C.toWeight β := by
  classical
  obtain ⟨w, -, hw⟩ := C.exists_mem_weylGroup_apply_eq_sub hβ
  have hs : ∀ y, (AffineEquiv.constVAdd ℤ (I → ℤ) ((n * ℓ) • C.toWeight β) * w.toAffineEquiv) y =
      y - (C.corootPairing β y - n * ℓ) • C.toWeight β := fun y => by
    change (n * ℓ) • C.toWeight β + w y = _
    rw [hw, sub_smul]
    abel
  exact ⟨_, Subgroup.subset_closure ⟨β, hβ, n, hs⟩, hs⟩

/-- On the weights the real pairing with the coroot of a root is the integral one. -/
theorem realCorootPairing_intCast {β : I → ℤ} (hβ : β ∈ C.roots) (x : I → ℤ) :
    realCorootPairing C β (fun i => (x i : ℝ)) = C.corootPairing β x := by
  obtain ⟨i, hi, hd⟩ := C.exists_rootNorm_eq_and_dvd_form hβ
  obtain ⟨c, hc⟩ := hd x
  have h0 : (C.d i : ℝ) ≠ 0 := by exact_mod_cast (C.d_pos i).ne'
  have h1 : (∑ j, (β j : ℝ) * (C.d j * (x j : ℝ))) = C.d i * c := by
    have := congrArg (Int.cast : ℤ → ℝ) hc
    rw [form] at this
    push_cast at this
    exact this
  have h2 : C.corootPairing β x = c := by
    rw [corootPairing, hi, hc, ← mul_assoc]
    exact Int.mul_ediv_cancel_left _ (by exact_mod_cast mul_ne_zero two_ne_zero (C.d_pos i).ne')
  rw [realCorootPairing, h1, h2, hi]
  push_cast
  field_simp

/-- A weight `x` is regular at `ℓ` exactly when `ℓ` divides none of the numbers `(β, x + ρ)` for the
positive roots `β`. -/
theorem isRegular_iff (ℓ : ℕ) (x : I → ℤ) :
    IsRegular C ℓ x ↔ ∀ β ∈ C.positiveRoots, ¬ (ℓ : ℤ) ∣ C.form β (x + C.rho) := by
  have key : ∀ β ∈ C.positiveRoots, ((ℓ : ℤ) ∣ C.form β (x + C.rho) ↔
      ∃ k : ℤ, realCorootPairing C β (fun i => (x i : ℝ) + C.rho i) = k * rootLevel C ℓ β) := by
    intro β hβ
    obtain ⟨i, hi, hd⟩ := C.exists_rootNorm_eq_and_dvd_form hβ.1
    obtain ⟨c, hc⟩ := hd (x + C.rho)
    have h2 : C.corootPairing β (x + C.rho) = c := by
      rw [corootPairing, hi, hc, ← mul_assoc]
      exact Int.mul_ediv_cancel_left _ (by exact_mod_cast mul_ne_zero two_ne_zero (C.d_pos i).ne')
    have h3 : realCorootPairing C β (fun i => (x i : ℝ) + C.rho i) = c := by
      rw [← h2, ← realCorootPairing_intCast C hβ.1]
      exact congrArg (realCorootPairing C β) (funext fun j => by rw [Pi.add_apply, Int.cast_add])
    have h4 : rootLevel C ℓ β = ℓ / ℓ.gcd (C.d i) := by
      rw [rootLevel, hi, Int.mul_ediv_cancel_left _ two_ne_zero, Int.gcd_natCast_natCast]
    rw [h3, h4, hc]
    have h5 : ((ℓ / ℓ.gcd (C.d i) : ℕ) : ℤ) ∣ c ↔ (ℓ : ℤ) ∣ C.d i * c := by
      refine ⟨fun h => ?_, fun h => natCast_div_gcd_dvd_of_dvd_mul (C.d_pos i) (by rwa [mul_comm])⟩
      rw [mul_comm]
      exact (Int.natCast_dvd_natCast.2 (dvd_div_gcd_mul ℓ (C.d i))).trans
        (by rw [Nat.cast_mul]; exact mul_dvd_mul_right h _)
    rw [← h5]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, by rw [hk, Int.cast_mul, Int.cast_natCast, mul_comm]⟩
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [mul_comm]
      exact Int.cast_injective (α := ℝ) (by rw [hk, Int.cast_mul, Int.cast_natCast])
  constructor
  · intro h β hβ hdvd
    obtain ⟨k, hk⟩ := (key β hβ).1 hdvd
    exact h _ ⟨β, hβ, k, rfl⟩ hk
  · rintro h H ⟨β, hβ, k, rfl⟩ hx
    exact h β hβ ((key β hβ).2 ⟨k, hx⟩)

/-! ### Walls -/

/-- For the datum of a simple Lie algebra and `ℓ` not divisible by the ratio `D` of the square
lengths of long and short roots, the walls are the hyperplanes `⟨x + ρ, β^∨⟩ = k ℓ`. -/
theorem isWall_iff_of_not_dvd [DecidableEq I] (hC : C.IsSimple) {ℓ : ℕ} (h : ¬ C.lacingNumber ∣ ℓ)
    (H : Set (I → ℝ)) : IsWall C ℓ H ↔ ∃ β ∈ C.positiveRoots, ∃ k : ℤ,
      H = {x | realCorootPairing C β (fun i => x i + C.rho i) = k * ℓ} := by
  have hp : ℓ.Coprime C.lacingNumber := by
    rcases hC.lacingNumber_eq_one_or_prime with h1 | h1
    · exact absurd (h1 ▸ one_dvd ℓ) h
    · exact ((Nat.Prime.coprime_iff_not_dvd h1).2 h).symm
  refine exists_congr fun β => and_congr_right fun hβ => ?_
  obtain ⟨i, hi, -⟩ := C.exists_rootNorm_eq_and_dvd_form hβ.1
  have h1 : rootLevel C ℓ β = ℓ := by
    rw [rootLevel, hi, Int.mul_ediv_cancel_left _ two_ne_zero, Int.gcd_natCast_natCast,
      (C.coprime_d_of_coprime_lacingNumber hC hp i).gcd_eq_one, Nat.div_one]
  rw [h1]

/-- For the datum of a simple Lie algebra and `ℓ` divisible by the ratio `D` of the square lengths
of long and short roots, the walls are the hyperplanes `(x + ρ, β) = k ℓ`. -/
theorem isWall_iff_of_dvd [DecidableEq I] (hC : C.IsSimple) {ℓ : ℕ} (h : C.lacingNumber ∣ ℓ)
    (H : Set (I → ℝ)) : IsWall C ℓ H ↔ ∃ β ∈ C.positiveRoots, ∃ k : ℤ,
      H = {x | ∑ i, (β i : ℝ) * (C.d i * (x i + C.rho i)) = k * ℓ} := by
  refine exists_congr fun β => and_congr_right fun hβ => exists_congr fun k => ?_
  obtain ⟨i, hi, -⟩ := C.exists_rootNorm_eq_and_dvd_form hβ.1
  obtain ⟨n, hn⟩ := (hC.d_dvd_lacingNumber i).trans h
  have h0 : (C.d i : ℝ) ≠ 0 := by exact_mod_cast (C.d_pos i).ne'
  have h1 : (rootLevel C ℓ β : ℝ) * C.d i = ℓ := by
    rw [rootLevel, hi, Int.mul_ediv_cancel_left _ two_ne_zero, Int.gcd_natCast_natCast, hn,
      Nat.gcd_mul_right_left, Nat.mul_div_cancel_left _ (C.d_pos i)]
    push_cast
    ring
  have h2 : ∀ x : I → ℝ, realCorootPairing C β (fun i => x i + C.rho i) = k * rootLevel C ℓ β ↔
      ∑ i, (β i : ℝ) * (C.d i * (x i + C.rho i)) = k * ℓ := fun x => by
    rw [realCorootPairing, hi, ← h1]
    push_cast
    rw [mul_div_mul_left _ _ two_ne_zero, div_eq_iff h0, mul_assoc]
  simp only [h2]

open FurtherNotions FurtherNotions.QuantumGroup.CartanDatum in
/-- Let `ℓ` be positive and prime to the ratio of the square lengths of long and short roots. Then
the walls at `ℓ` are the hyperplanes spanned by the facets in the closures of the alcoves, the walls
`RootPairing.Base.IsWall` of the root datum of `C`. -/
theorem isWall_iff_isWall_rootPairing [DecidableEq I] [Fintype C.roots] (hC : C.IsSimple) {ℓ : ℕ}
    (hℓ : 0 < ℓ) (hD : ℓ.Coprime C.lacingNumber) (H : Set (I → ℝ)) :
    IsWall C ℓ H ↔ RootPairing.Base.IsWall (hC.1.baseOf _ (dotProductEquiv_simpleRoot_single ℤ)) ℓ
      (TensorProduct.piScalarRight ℤ ℝ ℝ I ⁻¹' H) :=
  isWall_iff_isWall_baseOf hC hℓ hD H

/-- In rank one the walls at `ℓ` are the points `k ℓ - 1`. -/
theorem isWall_typeA1_iff (ℓ : ℕ) (H : Set (Fin 1 → ℝ)) :
    IsWall (typeA 1) ℓ H ↔ ∃ k : ℤ, H = {x : Fin 1 → ℝ | x 0 = k * ℓ - 1} := by
  have h1 : rootLevel (typeA 1) ℓ ![1] = ℓ := by
    have h : (typeA 1).rootNorm ![1] = 2 := by decide
    simp [rootLevel, h]
  have h2 : ∀ (k : ℤ) (x : Fin 1 → ℝ), realCorootPairing (typeA 1) ![1] (fun i => x i + 1) = k * ℓ ↔
      x 0 = k * ℓ - 1 := fun k x => by
    have h : (typeA 1).rootNorm ![1] = 2 := by decide
    rw [realCorootPairing, h]
    simp [typeA, ofSymm, eq_sub_iff_add_eq]
  simp [IsWall, positiveRoots_typeA1, h1, rho, h2]

/-! ### Regular weights -/

/-- The weights of the Weyl alcove at `ℓ` are regular at `ℓ`. -/
theorem isRegular_of_mem_alcove (hC : C.IsSimple) {ℓ : ℕ} {x : I → ℤ} (hx : x ∈ C.alcove ℓ) :
    IsRegular C ℓ x :=
  (isRegular_iff C ℓ x).2 fun _ hβ => hC.not_dvd_form_of_mem_alcove hx hβ

/-- In rank one the weight `x` is regular at `ℓ` exactly when `ℓ` does not divide `x + 1`. -/
theorem isRegular_typeA1_iff (ℓ : ℕ) (x : Fin 1 → ℤ) :
    IsRegular (typeA 1) ℓ x ↔ ¬ (ℓ : ℤ) ∣ x 0 + 1 := by
  rw [isRegular_iff, positiveRoots_typeA1]
  simp [form, typeA, ofSymm, rho]

/-- In type `B₂` the first fundamental weight is regular at `5` and not at `6`: the hyperplane
`⟨x + ρ, θ^∨⟩ = 3` of the highest root `θ`, which is long, is a wall at `6`. -/
theorem isRegular_typeB2 : IsRegular typeB2 5 ![1, 0] ∧ ¬ IsRegular typeB2 6 ![1, 0] := by
  rw [isRegular_iff, isRegular_iff, positiveRoots_typeB2]
  constructor
  · simp only [Finset.mem_coe]
    decide
  · simp only [Finset.mem_coe]
    decide

/-- The number `(β, w x)` for a root `β` and an element `w` of the Weyl group is `(γ, x)` for the
root `γ = w⁻¹ β`. -/
theorem exists_form_apply_eq [DecidableEq I] (hC : C.IsFiniteType) {β : I → ℤ} (hβ : β ∈ C.roots)
    {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ C.weylGroup) :
    ∃ γ ∈ C.roots, ∀ x, C.form β (w x) = C.form γ x := by
  have hS : ∀ j, ∀ x ∈ C.toWeight '' C.roots, C.simpleReflection j x ∈ C.toWeight '' C.roots := by
    rintro j _ ⟨γ, hγ, rfl⟩
    exact ⟨C.rootReflection j γ, C.rootReflection_mem_roots j hγ, C.toWeight_rootReflection j γ⟩
  obtain ⟨γ, hγ, h⟩ := C.weylGroup_apply_mem hS (inv_mem hw) ⟨β, hβ, rfl⟩
  refine ⟨γ, hγ, fun x => mul_left_cancel₀ hC.det_cartan_pos.ne' ?_⟩
  change C.index * _ = C.index * _
  rw [← scaledWeightForm_toWeight_left, ← scaledWeightForm_toWeight_left, h,
    ← C.scaledWeightForm_apply_apply_of_mem_weylGroup hw (w⁻¹ (C.toWeight β)) x]
  congr 1
  exact (w.apply_symm_apply _).symm

/-- Let `ℓ` be positive and prime to the ratio of the square lengths of long and short roots. A
weight is regular at `ℓ` exactly when only the identity of the affine Weyl group fixes it, for the
dot action. -/
theorem isRegular_iff_stabilizer [DecidableEq I] (hC : C.IsSimple) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hD : ℓ.Coprime C.lacingNumber) (x : I → ℤ) :
    IsRegular C ℓ x ↔ ∀ w ∈ C.affineWeylGroup ℓ, C.dotAction w x = x → w = 1 := by
  have hfin := hC.1
  rw [isRegular_iff]
  constructor
  · intro hx w hw hwx
    have hy : ∀ β ∈ C.roots, ¬ (ℓ : ℤ) ∣ C.form β (x + C.rho) := fun β hβ hdvd => by
      rcases hfin.nonneg_or_nonpos_of_mem_roots hβ with h | h
      · exact hx β ⟨hβ, h⟩ hdvd
      · refine hx (-β) ⟨neg_mem_roots hβ, neg_nonneg.2 h⟩ ?_
        rwa [form_neg_left, dvd_neg]
    have hwy : w (x + C.rho) = x + C.rho := by rwa [dotAction, sub_eq_iff_eq_add] at hwx
    -- a shortest point `z = g (x + ρ)` of the orbit of `x + ρ`
    let S : (I → ℤ) → ℤ := fun y => C.scaledWeightForm y y
    have hS : ∀ y, 0 ≤ S y := hfin.scaledWeightForm_self_nonneg
    obtain ⟨_, ⟨g₀, hg₀, rfl⟩, hmin⟩ := WellFounded.has_min (measure fun y => (S y).toNat).wf
      {z | ∃ g ∈ C.affineWeylGroup ℓ, g (x + C.rho) = z} ⟨_, 1, one_mem _, rfl⟩
    obtain ⟨v, hv, hdom⟩ := hfin.exists_weylGroup_apply_nonneg (g₀ (x + C.rho))
    set g := v.toAffineEquiv * g₀ with hg
    have hgG : g ∈ C.affineWeylGroup ℓ := mul_mem (C.toAffineEquiv_mem_affineWeylGroup ℓ hv) hg₀
    set z := g (x + C.rho) with hz
    have hzv : z = v (g₀ (x + C.rho)) := rfl
    have hle : ∀ t ∈ C.affineWeylGroup ℓ, S z ≤ S (t z) := fun t ht => by
      have h1 := hmin (t z) ⟨t * g, mul_mem ht hgG, rfl⟩
      have h2 : S z = S (g₀ (x + C.rho)) := C.scaledWeightForm_apply_apply_of_mem_weylGroup hv _ _
      have h3 : ¬ (S (t z)).toNat < (S (g₀ (x + C.rho))).toNat := h1
      have := hS (t z)
      have := hS (g₀ (x + C.rho))
      omega
    -- the numbers `(β, z)` are at most `ℓ (β, β) / 2` and not divisible by `ℓ`
    have hbound : ∀ β ∈ C.roots, 2 * C.form β z ≤ ℓ * C.rootNorm β := fun β hβ => by
      have h1 := hle _ (C.constVAdd_smul_toWeight_mem_affineWeylGroup ℓ (-β))
      have h2 : S (z + (ℓ : ℤ) • C.toWeight (-β)) =
          S z + C.index * (ℓ * (ℓ * C.rootNorm β - 2 * C.form β z)) := by
        have h3 : C.scaledWeightForm (C.toWeight β) (C.toWeight β) = C.index * C.rootNorm β :=
          C.scaledWeightForm_toWeight_left β _
        have h4 := C.scaledWeightForm_toWeight_left β z
        have h5 := C.scaledWeightForm_comm z (C.toWeight β)
        simp only [S, toWeight_neg, smul_neg, scaledWeightForm_add_left, scaledWeightForm_add_right,
          scaledWeightForm_neg_left, scaledWeightForm_neg_right, scaledWeightForm_smul_left,
          scaledWeightForm_smul_right, h3, h4, h5]
        ring
      have h3 : S z ≤ S (z + (ℓ : ℤ) • C.toWeight (-β)) := by
        rw [add_comm z]
        exact h1
      have h4 : 0 < C.index := hfin.det_cartan_pos
      rw [h2, le_add_iff_nonneg_right, mul_nonneg_iff_of_pos_left h4,
        mul_nonneg_iff_of_pos_left (by exact_mod_cast hℓ)] at h3
      linarith
    have hndvd : ∀ β ∈ C.roots, ¬ (ℓ : ℤ) ∣ C.form β z := fun β hβ hdvd => by
      obtain ⟨u, hu, c, hc⟩ := C.exists_forall_apply_eq_of_mem_affineWeylGroup ℓ hgG
      obtain ⟨γ, hγ, hγu⟩ := exists_form_apply_eq C hfin hβ hu
      refine hy γ hγ ?_
      rw [hz, hc, form_add_right, hγu, form_smul_right] at hdvd
      exact (dvd_add_left (dvd_mul_right _ _)).1 hdvd
    have hlt : ∀ β ∈ C.roots, C.corootPairing β z < ℓ := fun β hβ => by
      obtain ⟨i, hi, hd⟩ := C.exists_rootNorm_eq_and_dvd_form hβ
      obtain ⟨c, hc⟩ := hd z
      have h0 : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
      have h1 := hbound β hβ
      have h2 : C.corootPairing β z = c := by
        rw [corootPairing, hi, hc, ← mul_assoc]
        exact Int.mul_ediv_cancel_left _ (mul_pos two_pos h0).ne'
      rw [hi, hc] at h1
      rw [h2]
      refine lt_of_le_of_ne (le_of_mul_le_mul_left (by linarith) (mul_pos two_pos h0)) fun h3 => ?_
      exact hndvd β hβ (by rw [hc, h3]; exact dvd_mul_left _ _)
    have hpos : C.IsDominant (z - C.rho) := fun i => by
      have h1 : z i ≠ 0 := fun h => hndvd _ (C.single_mem_roots i) (by
        rw [form_single_left, h, mul_zero]
        exact dvd_zero _)
      have h2 : 0 ≤ z i := hdom i
      change 0 ≤ z i - 1
      omega
    have hmem : z - C.rho ∈ C.alcove ℓ := by
      rw [alcove]
      split_ifs with h1
      · have h2 : C.lacingNumber = 1 := hD.symm.eq_one_of_dvd h1
        refine ⟨hC.1, hC.2.1, hpos, ?_⟩
        rw [sub_add_cancel, h2, Nat.div_one]
        exact hlt _ (hfin.isGreatest_highestRoot hC.2.1).1
      · refine ⟨hC.1, hC.2.1, hpos, ?_⟩
        rw [sub_add_cancel]
        exact hlt _ (hfin.isGreatest_highestShortRoot hC.2.1).1.1
    have h1 := hC.eq_one_of_dotAction_mem_alcove C hmem
      (mul_mem (mul_mem hgG hw) (inv_mem hgG)) (by
        have : C.dotAction (g * w * g⁻¹ : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)) (z - C.rho) = z - C.rho := by
          rw [dotAction, sub_add_cancel]
          congr 1
          change g (w (g⁻¹ (g (x + C.rho)))) = z
          rw [show g⁻¹ (g (x + C.rho)) = x + C.rho from g.symm_apply_apply _, hwy]
        rw [this]
        exact hmem)
    have h2 : g * w = g := by rwa [mul_inv_eq_one] at h1
    exact mul_eq_left.1 h2
  · intro h β hβ hdvd
    obtain ⟨i, hi, hd⟩ := C.exists_rootNorm_eq_and_dvd_form hβ.1
    obtain ⟨c, hc⟩ := hd (x + C.rho)
    have h0 : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
    have h2 : C.corootPairing β (x + C.rho) = c := by
      rw [corootPairing, hi, hc, ← mul_assoc]
      exact Int.mul_ediv_cancel_left _ (mul_pos two_pos h0).ne'
    have h3 : (ℓ : ℤ) ∣ c := by
      rw [hc] at hdvd
      exact (Nat.isCoprime_iff_coprime.2
        (C.coprime_d_of_coprime_lacingNumber hC hD i)).dvd_of_dvd_mul_left hdvd
    obtain ⟨n, hn⟩ := h3
    obtain ⟨s, hsG, hs⟩ := exists_reflection C hβ.1 ℓ n
    have h4 := h s hsG (by
      rw [dotAction, hs, h2, hn, mul_comm n, sub_self, zero_smul, sub_zero, add_sub_cancel_right])
    have h5 : ∀ y, (C.corootPairing β y - n * ℓ) • C.toWeight β = 0 := fun y => by
      have := hs y
      rw [h4] at this
      exact sub_eq_self.1 this.symm
    have h6 : C.corootPairing β 0 = 0 := by
      rw [corootPairing, form_zero_right, mul_zero, Int.zero_ediv]
    have h7 : (2 : ℤ) • C.toWeight β = 0 := by
      have h8 := h5 (C.toWeight β)
      have h9 := h5 0
      rw [corootPairing_toWeight_self hβ.1, sub_smul] at h8
      rw [h6, zero_sub, neg_smul, neg_eq_zero] at h9
      rwa [h9, sub_zero] at h8
    have h8 := corootPairing_toWeight_self hβ.1
    rw [(smul_eq_zero.1 h7).resolve_left two_ne_zero, h6] at h8
    exact absurd h8 (by decide)

/-! ### Strong linkage -/

/-- If `x ↑ y`, then `y - x` is a combination of simple roots with nonnegative coefficients. -/
theorem exists_eq_sub_of_stronglyLinked {ℓ : ℕ} {x y : I → ℤ} (h : StronglyLinked C ℓ x y) :
    ∃ γ : I → ℤ, 0 ≤ γ ∧ x = y - C.toWeight γ := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, le_rfl, by rw [toWeight_zero, sub_zero]⟩
  | head h _ ih =>
    obtain ⟨β, hβ, k, m, -, rfl⟩ := h
    obtain ⟨γ, hγ, h⟩ := ih
    refine ⟨γ + m • β, add_nonneg hγ (nsmul_nonneg hβ.2 m), ?_⟩
    rw [toWeight_add, ← natCast_zsmul β, toWeight_smul, natCast_zsmul, h, sub_sub]

/-- Strong linkage is antisymmetric for a datum of finite type; so it is a partial order. -/
theorem stronglyLinked_antisymm (hC : C.IsFiniteType) {ℓ : ℕ} {x y : I → ℤ}
    (h : StronglyLinked C ℓ x y) (h' : StronglyLinked C ℓ y x) : x = y := by
  obtain ⟨γ, hγ, hx⟩ := exists_eq_sub_of_stronglyLinked C h
  obtain ⟨γ', hγ', hy⟩ := exists_eq_sub_of_stronglyLinked C h'
  have h1 : C.toWeight (γ + γ') = C.toWeight 0 := by
    rw [toWeight_add, toWeight_zero]
    linear_combination (exp := 1) hx + hy
  have h2 := hC.toWeight_injective h1
  have h3 : γ = 0 := le_antisymm (by
    rw [← h2]
    exact le_add_of_nonneg_right hγ') hγ
  rw [hx, h3, toWeight_zero, sub_zero]

/-- Let `ℓ` be prime to the ratio of the square lengths of long and short roots. If `x ↑ y`, then
`x` lies in the orbit of `y` under the affine Weyl group, for the dot action. -/
theorem exists_dotAction_eq_of_stronglyLinked [DecidableEq I] (hC : C.IsSimple) {ℓ : ℕ}
    (hD : ℓ.Coprime C.lacingNumber) {x y : I → ℤ} (h : StronglyLinked C ℓ x y) :
    ∃ w ∈ C.affineWeylGroup ℓ, C.dotAction w y = x := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨1, one_mem _, add_sub_cancel_right _ _⟩
  | head h _ ih =>
    obtain ⟨β, hβ, k, m, hm, rfl⟩ := h
    obtain ⟨w, hw, rfl⟩ := ih
    obtain ⟨i, hi, -⟩ := C.exists_rootNorm_eq_and_dvd_form hβ.1
    have h1 : rootLevel C ℓ β = ℓ := by
      rw [rootLevel, hi, Int.mul_ediv_cancel_left _ two_ne_zero, Int.gcd_natCast_natCast,
        (C.coprime_d_of_coprime_lacingNumber hC hD i).gcd_eq_one, Nat.div_one]
    obtain ⟨s, hsG, hs⟩ := exists_reflection C hβ.1 ℓ k
    refine ⟨_, mul_mem hsG hw, ?_⟩
    have h2 : w (y + C.rho) = C.dotAction w y + C.rho := (sub_add_cancel _ _).symm
    rw [dotAction, AffineEquiv.mul_def, AffineEquiv.trans_apply, hs, h2, hm, h1,
      add_sub_cancel_left, natCast_zsmul]
    abel

/-- In rank one `x ↑ y` holds exactly when `x ≤ y` and `x` is congruent to `y` or to `- y - 2`
modulo `2 ℓ`. -/
theorem stronglyLinked_typeA1_iff {ℓ : ℕ} (hℓ : 0 < ℓ) (x y : Fin 1 → ℤ) :
    StronglyLinked (typeA 1) ℓ x y ↔
      x 0 ≤ y 0 ∧ (2 * (ℓ : ℤ) ∣ y 0 - x 0 ∨ 2 * (ℓ : ℤ) ∣ y 0 + x 0 + 2) := by
  have hn : (typeA 1).rootNorm ![1] = 2 := by decide
  have h1 : rootLevel (typeA 1) ℓ ![1] = ℓ := by simp [rootLevel, hn]
  have h2 (z : Fin 1 → ℤ) : (typeA 1).corootPairing ![1] (z + (typeA 1).rho) = z 0 + 1 := by
    rw [corootPairing, hn]
    simp [form, typeA, ofSymm, rho]
  have h3 : (typeA 1).toWeight ![1] = ![2] := by decide
  have step : ∀ u z : Fin 1 → ℤ, u 0 ≤ z 0 → 2 * (ℓ : ℤ) ∣ z 0 + u 0 + 2 →
      StronglyLinked (typeA 1) ℓ u z := fun u z h ⟨k, hk⟩ => by
    refine Relation.ReflTransGen.single ⟨![1], by simp [positiveRoots_typeA1], k,
      (z 0 + 1 - k * ℓ).toNat, ?_, ?_⟩
    · rw [h1, h2, Int.toNat_of_nonneg (by linarith)]
      ring
    · rw [h3, ← natCast_zsmul, Int.toNat_of_nonneg (by linarith)]
      funext i
      fin_cases i
      simp
      linarith
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨le_rfl, .inl (by simp)⟩
    | head h _ ih =>
      obtain ⟨β, hβ, k, m, hm, rfl⟩ := h
      rw [positiveRoots_typeA1, Finset.coe_singleton, Set.mem_singleton_iff] at hβ
      subst hβ
      rw [h2, h1] at hm
      have h4 : ∀ u : Fin 1 → ℤ, (u - m • (typeA 1).toWeight ![1]) 0 = u 0 - 2 * m := fun u => by
        simp [h3, mul_comm]
      obtain ⟨h5, ⟨c, hc⟩ | ⟨c, hc⟩⟩ := ih
      · exact ⟨by rw [h4]; omega, .inr ⟨c + k, by rw [h4]; linear_combination hc + 2 * hm⟩⟩
      · exact ⟨by rw [h4]; omega, .inl ⟨c - k, by rw [h4]; linear_combination hc - 2 * hm⟩⟩
  · rintro ⟨hxy, ⟨j, hj⟩ | h⟩
    · have hℓ' : (0 : ℤ) < ℓ := by exact_mod_cast hℓ
      have hj' := nonneg_of_mul_nonneg_right (hj ▸ sub_nonneg.2 hxy) (mul_pos two_pos hℓ')
      rcases hj'.eq_or_lt with h0 | h0
      · have : x = y := funext fun i => by
          fin_cases i
          rw [← h0, mul_zero, sub_eq_zero] at hj
          exact hj.symm
        rw [this]
        exact Relation.ReflTransGen.refl
      · have hr := Int.emod_nonneg (y 0 + 1) hℓ'.ne'
        have hr' := Int.emod_lt_of_pos (y 0 + 1) hℓ'
        have hd := Int.mul_ediv_add_emod (y 0 + 1) ℓ
        refine Relation.ReflTransGen.trans (step x (fun _ => y 0 - 2 * ((y 0 + 1) % ℓ)) ?_ ?_)
          (step _ y ?_ ?_)
        · nlinarith
        · exact ⟨(y 0 + 1) / ℓ - j, by linear_combination -2 * hd - hj⟩
        · linarith
        · exact ⟨(y 0 + 1) / ℓ, by linear_combination -2 * hd⟩
    · exact step x y hxy h

/-- In type `B₂` at `3` the weight `(0, -1)` is `(-2, 2)` minus a sum of simple roots, and an
element of the affine Weyl group carries the one to the other by the dot action, but
`(0, -1) ↑ (-2, 2)` fails. -/
theorem not_stronglyLinked_typeB2 :
    (![0, -1] : Fin 2 → ℤ) = ![-2, 2] - typeB2.toWeight ![1, 2] ∧
      (∃ w ∈ typeB2.affineWeylGroup 3, typeB2.dotAction w ![-2, 2] = ![0, -1]) ∧
      ¬ StronglyLinked typeB2 3 ![0, -1] ![-2, 2] := by
  refine ⟨by decide, ?_, fun h => ?_⟩
  · obtain ⟨s, hs, h1⟩ := exists_reflection typeB2 ((mem_roots_typeB2 ![1, 1]).2 (by decide)) 3 1
    obtain ⟨t, ht, h2⟩ := exists_reflection typeB2 ((mem_roots_typeB2 ![1, 0]).2 (by decide)) 3 0
    refine ⟨t * s, mul_mem ht hs, ?_⟩
    rw [dotAction, AffineEquiv.mul_def, AffineEquiv.trans_apply, h2, h1]
    decide
  · suffices h1 : ∀ z, StronglyLinked typeB2 3 ![0, -1] z → z ≠ ![-2, 2] from h1 _ h rfl
    intro z hz
    induction hz with
    | refl => decide
    | tail h1 h2 ih =>
      rintro rfl
      obtain ⟨β, hβ, k, m, hm, rfl⟩ := h2
      obtain ⟨γ, hγ, hx⟩ := exists_eq_sub_of_stronglyLinked typeB2 h1
      have h3 : typeB2.toWeight (m • β + γ) = typeB2.toWeight ![1, 2] := by
        have h4 : (![0, -1] : Fin 2 → ℤ) = ![-2, 2] - typeB2.toWeight ![1, 2] := by decide
        rw [toWeight_add, ← natCast_zsmul, toWeight_smul, natCast_zsmul]
        linear_combination (exp := 1) hx - h4
      have h5 := typeB2_isFiniteType_and_isIndecomposable.1.toWeight_injective h3
      have h6 : m * β 0 ≤ 1 := by
        have := congrFun h5 0
        have := hγ 0
        simp at *
        omega
      have h7 : m * β 1 ≤ 2 := by
        have := congrFun h5 1
        have := hγ 1
        simp at *
        omega
      have h8 : m ≠ 0 := by
        rintro rfl
        exact ih (by simp)
      rw [positiveRoots_typeB2] at hβ
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hβ
      rcases hβ with rfl | rfl | rfl | rfl
      · simp at h6
        omega
      · have h9 : typeB2.corootPairing ![1, 1] (![-2, 2] + typeB2.rho) = 5 := by decide
        have h10 : rootLevel typeB2 3 ![1, 1] = 3 := by decide
        rw [h9, h10] at hm
        simp at h6
        omega
      · have h9 : typeB2.corootPairing ![0, 1] (![-2, 2] + typeB2.rho) = 3 := by decide
        have h10 : rootLevel typeB2 3 ![0, 1] = 3 := by decide
        rw [h9, h10] at hm
        simp at h7
        omega
      · have h9 : typeB2.corootPairing ![1, 0] (![-2, 2] + typeB2.rho) = -1 := by decide
        have h10 : rootLevel typeB2 3 ![1, 0] = 3 := by decide
        rw [h9, h10] at hm
        simp at h6
        omega

end LinkageSanity

end Published.RootSystem
