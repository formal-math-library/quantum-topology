import Canon.Subfactor.SmallIndex.Proofs.GroupSpin.Tower
import Canon.Lemmas.Subfactor.TowerWords
import Canon.Subfactor.RelativeCommutant

/-!
# The relative commutants of a group–subgroup subfactor

In the Jones tower `Subfactor.GroupSpin.level` of `R ^ G ⊆ R ^ S` the relative commutant of the
zeroth level in the level `k` consists of the fixed points of `G` in the spin level `k`, and that
of the first level of those fixed points that are diagonal at the first site. Their dimensions
are numbers of orbits of `G` on tuples of cosets.

## Main definitions

* `Subfactor.GroupSpin.fixedSpin ρ k`: the fixed points in the spin level `k`.
* `Subfactor.GroupSpin.fixedSpinOne ρ k`: those that are diagonal at the first site.

## Main results

* `Subfactor.GroupSpin.relativeCommutant_level_zero`,
  `Subfactor.GroupSpin.relativeCommutant_level_one`: the relative commutants.
* `Subfactor.GroupSpin.finrank_relativeCommutant_level_zero`,
  `Subfactor.GroupSpin.finrank_relativeCommutant_level_one`: their dimensions.
-/

open scoped TensorProduct

universe u v

namespace Subfactor

namespace GroupSpin

open TensorTower JonesAmplification
open Tower (mem_relativeCommutant_iff)

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G : Type v} [Group G] {n : ℕ} {R P Q : VonNeumannAlgebra H}
  {ρ : G →* Equiv.Perm (Fin n)} {α : G →* (R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra)}

/-- The fixed points of the permutations in the spin level `k`. -/
noncomputable def fixedSpin (ρ : G →* Equiv.Perm (Fin n)) (k : ℕ) :
    StarSubalgebra ℂ (TensorTower n) :=
  FixedTower.level (fun g => permute (ρ g)) (spinLevel n k)

/-- The fixed points in the spin level `k` that are diagonal at the first site. -/
noncomputable def fixedSpinOne (ρ : G →* Equiv.Perm (Fin n)) (k : ℕ) :
    StarSubalgebra ℂ (TensorTower n) :=
  fixedSpin ρ k ⊓
    StarSubalgebra.centralizer ℂ (Set.range fun x : Fin n => siteUnit (n := n) 0 x x)

/-- Membership in the fixed points that are diagonal at the first site. -/
theorem mem_fixedSpinOne {k : ℕ} {t : TensorTower n} :
    t ∈ fixedSpinOne ρ k ↔
      t ∈ fixedSpin ρ k ∧ ∀ x : Fin n, siteUnit 0 x x * t = t * siteUnit 0 x x := by
  unfold fixedSpinOne
  rw [StarSubalgebra.mem_inf, StarSubalgebra.mem_centralizer_iff]
  refine and_congr_right fun _ => ⟨fun h x => (h _ ⟨x, rfl⟩).1, ?_⟩
  rintro h g ⟨x, rfl⟩
  refine ⟨h x, ?_⟩
  rw [star_siteUnit]
  exact h x

/-- A spin operator as an operator of the amplified tower. -/
noncomputable def toAmbient (R : VonNeumannAlgebra H) (n : ℕ) :
    TensorTower n →⋆ₐ[ℂ] Ambient R n where
  toAlgHom := Algebra.TensorProduct.includeLeft
  map_star' t := by simp [TensorProduct.star_tmul]

/-- The value of `toAmbient`. -/
theorem toAmbient_apply (t : TensorTower n) : toAmbient R n t = t ⊗ₜ[ℂ] 1 := rfl

/-- The coefficient of a tensor at a functional of `R`. -/
noncomputable def sliceRight (f : R.toStarSubalgebra →ₗ[ℂ] ℂ) :
    Ambient R n →ₗ[ℂ] TensorTower n :=
  (TensorProduct.rid ℂ (TensorTower n)).toLinearMap ∘ₗ TensorProduct.map LinearMap.id f

/-- The right coefficient of a pure tensor. -/
theorem sliceRight_tmul (f : R.toStarSubalgebra →ₗ[ℂ] ℂ) (t : TensorTower n)
    (a : R.toStarSubalgebra) : sliceRight f (t ⊗ₜ[ℂ] a) = f a • t := by
  simp [sliceRight]

/-- A spin operator is recovered from its amplification. -/
theorem toAmbient_injective {τ : (H →L[ℂ] H) → ℂ} (hτ : R.IsTrace τ) :
    Function.Injective (toAmbient R n) := fun s t h => by
  have h' := congrArg (sliceRight (traceFunctional hτ)) h
  rwa [toAmbient_apply, toAmbient_apply, sliceRight_tmul, sliceRight_tmul,
    traceFunctional_one, one_smul, one_smul] at h'

/-- The coefficients of an element of an amplified spin level lie in the spin level. -/
theorem sliceRight_mem_spinLevel (f : R.toStarSubalgebra →ₗ[ℂ] ℂ) {k : ℕ} {z : Ambient R n}
    (hz : z ∈ fullLevel R n k) : sliceRight f z ∈ spinLevel n k := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨t, ht, a, rfl⟩ := hz
    rw [sliceRight_tmul]
    exact SMulMemClass.smul_mem _ ht
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact SMulMemClass.smul_mem c hx

/-- Left multiplication by `1 ⊗ p` acts on the coefficients from the left. -/
theorem slice_one_tmul_mul (f : TensorTower n →ₗ[ℂ] ℂ) (p : R.toStarSubalgebra)
    (z : Ambient R n) : slice f ((1 : TensorTower n) ⊗ₜ[ℂ] p * z) = p * slice f z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul t a => simp [slice_tmul]
  | add x y hx hy => simp [mul_add, hx, hy]

/-- Right multiplication by `1 ⊗ p` acts on the coefficients from the right. -/
theorem slice_mul_one_tmul (f : TensorTower n →ₗ[ℂ] ℂ) (p : R.toStarSubalgebra)
    (z : Ambient R n) : slice f (z * (1 : TensorTower n) ⊗ₜ[ℂ] p) = slice f z * p := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul t a => simp [slice_tmul]
  | add x y hx hy => simp [add_mul, hx, hy]

variable [Fintype G]

/-- The fixed point algebra of the group has trivial commutant in `R`, in the form used for
coefficients. -/
theorem exists_eq_smul_one (hα : IsOuterAction R α) (hR : R.IsIIOneFactor)
    (hP : IsFixedPointAlgebra R α Set.univ P) {a : R.toStarSubalgebra}
    (ha : ∀ p : R.toStarSubalgebra, (∀ g, α g p = p) → p * a = a * p) :
    ∃ c : ℂ, a = c • 1 := by
  obtain ⟨c, hc⟩ := hP.eq_smul_one_of_commutes hα hR a.2
    (VonNeumannAlgebra.mem_commutant_iff.2 fun p hp =>
      congrArg Subtype.val (ha ⟨p, hP.1 hp⟩ fun g => (hP.2 ⟨p, hP.1 hp⟩).1 hp g trivial))
  exact ⟨c, Subtype.ext hc⟩

/-- An element of an amplified spin level that commutes with the fixed point algebra of the
group is the amplification of a spin operator. -/
theorem exists_eq_toAmbient [NeZero n] (hα : IsOuterAction R α) (hR : R.IsIIOneFactor)
    (hP : IsFixedPointAlgebra R α Set.univ P) {τ : (H →L[ℂ] H) → ℂ} (hτ : R.IsTrace τ) {k : ℕ}
    {z : Ambient R n} (hz : z ∈ fullLevel R n k)
    (hcomm : ∀ p : R.toStarSubalgebra, (∀ g, α g p = p) →
      (1 : TensorTower n) ⊗ₜ[ℂ] p * z = z * (1 : TensorTower n) ⊗ₜ[ℂ] p) :
    ∃ t ∈ spinLevel n k, z = toAmbient R n t := by
  classical
  obtain ⟨b, hb⟩ := exists_eq_sum_of_single_tmul (ampLevel_mono (spinLevel_le_loc k) hz)
  have hc : ∀ j, ∃ c : ℂ, b j = c • (1 : R.toStarSubalgebra) := by
    intro j
    let T := Finset.range (k / 2 + 1)
    let f : TensorTower n →ₗ[ℂ] ℂ := (Fintype.card (Config n T) : ℂ) •
      TensorTower.tr ∘ₗ LinearMap.mulLeft ℂ (star (of T (Matrix.single j.1 j.2 (1 : ℂ))))
    have hf : slice f z = b j := by
      rw [hb, map_sum, Finset.sum_eq_single j]
      · rw [slice_tmul]
        show ((Fintype.card (Config n T) : ℂ) * TensorTower.tr _) • b j = b j
        rw [LinearMap.mulLeft_apply, tr_star_of_single_mul_of_single, if_pos rfl]
        push_cast
        rw [mul_inv_cancel₀ (card_config_ne_zero T), one_smul]
      · intro l _ hl
        rw [slice_tmul]
        show ((Fintype.card (Config n T) : ℂ) * TensorTower.tr _) • b l = 0
        rw [LinearMap.mulLeft_apply, tr_star_of_single_mul_of_single, if_neg (Ne.symm hl),
          mul_zero, zero_smul]
      · intro h
        exact absurd (Finset.mem_univ j) h
    rw [← hf]
    exact exists_eq_smul_one hα hR hP fun p hp => by
      rw [← slice_one_tmul_mul, hcomm p hp, slice_mul_one_tmul]
  choose c hc using hc
  have hzt : z = toAmbient R n
      (∑ j, c j • of (Finset.range (k / 2 + 1)) (Matrix.single j.1 j.2 (1 : ℂ))) := by
    rw [hb, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, toAmbient_apply, hc j, TensorProduct.tmul_smul]
  refine ⟨_, ?_, hzt⟩
  have h := sliceRight_mem_spinLevel (traceFunctional hτ) hz
  rwa [hzt, toAmbient_apply, sliceRight_tmul, traceFunctional_one, one_smul] at h

omit [Fintype G] in
/-- An amplified spin operator is fixed by the action exactly when the spin operator is fixed by
the permutation. -/
theorem action_toAmbient_eq_iff {τ : (H →L[ℂ] H) → ℂ} (hτ : R.IsTrace τ) (g : G)
    (t : TensorTower n) :
    action ρ α g (toAmbient R n t) = toAmbient R n t ↔ permute (ρ g) t = t := by
  rw [toAmbient_apply, action_tmul, map_one]
  exact ⟨fun h => toAmbient_injective hτ h, fun h => by rw [h]⟩

/-- **The relative commutant of the zeroth level** consists of the fixed points in the spin
level. -/
theorem relativeCommutant_level_zero [NeZero n] (hα : IsOuterAction R α) (hR : R.IsIIOneFactor)
    (hP : IsFixedPointAlgebra R α Set.univ P) (k : ℕ) :
    relativeCommutant (level ρ α 0) (level ρ α k) = (fixedSpin ρ k).map (toAmbient R n) := by
  obtain ⟨τ, hτ⟩ := hR.2.2
  ext z
  rw [mem_relativeCommutant_iff, StarSubalgebra.mem_map]
  constructor
  · rintro ⟨hz, hcomm⟩
    obtain ⟨hzf, hzg⟩ := FixedTower.mem_level.1 hz
    obtain ⟨t, ht, rfl⟩ := exists_eq_toAmbient hα hR hP hτ hzf
      fun p hp => hcomm _ (one_tmul_mem_level hp)
    exact ⟨t, FixedTower.mem_level.2 ⟨ht, fun g => (action_toAmbient_eq_iff hτ g t).1 (hzg g)⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨htl, htg⟩ := FixedTower.mem_level.1 ht
    refine ⟨FixedTower.mem_level.2 ⟨tmul_mem_ampLevel htl 1,
      fun g => (action_toAmbient_eq_iff hτ g t).2 (htg g)⟩, fun a ha => ?_⟩
    obtain ⟨p, -, rfl⟩ := exists_eq_one_tmul ha
    rw [toAmbient_apply, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one, one_mul, mul_one]

variable {x₀ : Fin n} {S : Subgroup G} (hS : ∀ g, g ∈ S ↔ ρ g x₀ = x₀)
  (hρ : ∀ i, ∃ g, ρ g x₀ = i)

include hS in
/-- The fixed points of the stabiliser separate the cosets. -/
theorem exists_apply_rep_ne (hα : IsOuterAction R α) (hR : R.IsIIOneFactor)
    (hQ : IsFixedPointAlgebra R α (S : Set G) Q) {i j : Fin n} (hij : i ≠ j) :
    ∃ x, (∀ s ∈ S, α s x = x) ∧ α (rep ρ x₀ hρ i) x ≠ α (rep ρ x₀ hρ j) x := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  let K : Subgroup G :=
    { carrier := {g | ∀ x, (∀ s ∈ S, α s x = x) → α g x = x}
      mul_mem' := fun {g h} hg hh x hx => by rw [action_mul_apply, hh x hx, hg x hx]
      one_mem' := fun x _ => action_one_apply α x
      inv_mem' := fun {g} hg x hx => by
        conv_lhs => rw [← hg x hx]
        rw [← action_mul_apply, inv_mul_cancel, action_one_apply] }
  have hK : IsFixedPointAlgebra R α (K : Set G) Q :=
    ⟨hQ.1, fun x => ⟨fun hx g hg => hg x ((hQ.2 x).1 hx),
      fun hx => (hQ.2 x).2 fun s hs => hx s fun y hy => hy s hs⟩⟩
  have hle := IsFixedPointAlgebra.subgroup_le hα hR hK hQ le_rfl
  have hmem : (rep ρ x₀ hρ j)⁻¹ * rep ρ x₀ hρ i ∈ S := hle fun x hx => by
    rw [action_mul_apply, hcon x hx, ← action_mul_apply, inv_mul_cancel, action_one_apply]
  refine hij ?_
  have h := (hS _).1 hmem
  rw [map_mul, Equiv.Perm.mul_apply, rho_rep, map_inv, Equiv.Perm.inv_eq_iff_eq, rho_rep] at h
  exact h

/-- A spin operator whose blocks between different diagonal matrix units of a site vanish
commutes with them. -/
theorem siteUnit_mul_eq_mul_siteUnit {a : ℕ} {t : TensorTower n}
    (key : ∀ p q : Fin n, p ≠ q → siteUnit a p p * t * siteUnit a q q = 0) (i : Fin n) :
    siteUnit a i i * t = t * siteUnit a i i :=
  calc siteUnit a i i * t = siteUnit a i i * t * ∑ q, siteUnit a q q := by
        rw [sum_siteUnit_diag, mul_one]
    _ = siteUnit a i i * t * siteUnit a i i := by
        rw [Finset.mul_sum, Finset.sum_eq_single i (fun q _ hq => key i q (Ne.symm hq))
          (fun h => absurd (Finset.mem_univ i) h)]
    _ = (∑ p, siteUnit a p p) * t * siteUnit a i i := by
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_eq_single i
          (fun p _ hp => key p i hp) (fun h => absurd (Finset.mem_univ i) h)]
    _ = t * siteUnit a i i := by rw [sum_siteUnit_diag, one_mul]

omit [Fintype G] in
/-- Compressing a diagonal family by two diagonal matrix units from the left. -/
theorem toAmbient_mul_diagonal (p : Fin n) (r : Fin n → R.toStarSubalgebra) :
    toAmbient R n (siteUnit 0 p p) * diagonal r = siteUnit 0 p p ⊗ₜ[ℂ] r p := by
  rw [diagonal, toAmbient_apply, Finset.mul_sum, Finset.sum_eq_single p]
  · rw [Algebra.TensorProduct.tmul_mul_tmul, siteUnit_mul_siteUnit_same, one_mul]
  · intro l _ hl
    rw [Algebra.TensorProduct.tmul_mul_tmul, siteUnit_mul_siteUnit_of_ne 0 (Ne.symm hl),
      TensorProduct.zero_tmul]
  · intro h
    exact absurd (Finset.mem_univ p) h

omit [Fintype G] in
/-- Compressing a diagonal family by a diagonal matrix unit from the right. -/
theorem diagonal_mul_toAmbient (q : Fin n) (r : Fin n → R.toStarSubalgebra) :
    diagonal r * toAmbient R n (siteUnit 0 q q) = siteUnit 0 q q ⊗ₜ[ℂ] r q := by
  rw [diagonal, toAmbient_apply, Finset.sum_mul, Finset.sum_eq_single q]
  · rw [Algebra.TensorProduct.tmul_mul_tmul, siteUnit_mul_siteUnit_same, mul_one]
  · intro l _ hl
    rw [Algebra.TensorProduct.tmul_mul_tmul, siteUnit_mul_siteUnit_of_ne 0 hl,
      TensorProduct.zero_tmul]
  · intro h
    exact absurd (Finset.mem_univ q) h

/-- If a spin operator commutes with a diagonal family, its block between two diagonal matrix
units of the first site vanishes when the two coefficients differ. -/
theorem block_eq_zero_of_commute [NeZero n] {t : TensorTower n}
    {r : Fin n → R.toStarSubalgebra}
    (h : diagonal r * toAmbient R n t = toAmbient R n t * diagonal r) {p q : Fin n}
    (hne : r p ≠ r q) : siteUnit 0 p p * t * siteUnit 0 q q = 0 := by
  by_contra ht0
  have hE : (siteUnit 0 p p * t * siteUnit 0 q q) ⊗ₜ[ℂ] r p =
      (siteUnit 0 p p * t * siteUnit 0 q q) ⊗ₜ[ℂ] r q :=
    calc (siteUnit 0 p p * t * siteUnit 0 q q) ⊗ₜ[ℂ] r p
        = toAmbient R n (siteUnit 0 p p) * diagonal r * toAmbient R n t *
            toAmbient R n (siteUnit 0 q q) := by
          rw [toAmbient_mul_diagonal, toAmbient_apply, toAmbient_apply,
            Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
            mul_one]
      _ = toAmbient R n (siteUnit 0 p p) * toAmbient R n t *
            (diagonal r * toAmbient R n (siteUnit 0 q q)) := by
          rw [mul_assoc (toAmbient R n (siteUnit 0 p p)), h]
          simp only [mul_assoc]
      _ = (siteUnit 0 p p * t * siteUnit 0 q q) ⊗ₜ[ℂ] r q := by
          rw [diagonal_mul_toAmbient, toAmbient_apply, toAmbient_apply,
            Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
            one_mul]
  obtain ⟨c, hc, hc'⟩ := TensorTower.tr_star_mul_self_pos _ ht0
  have h2 := congrArg (slice (TensorTower.tr ∘ₗ
    LinearMap.mulLeft ℂ (star (siteUnit 0 p p * t * siteUnit 0 q q)))) hE
  rw [slice_tmul, slice_tmul, LinearMap.comp_apply, LinearMap.mulLeft_apply, hc'] at h2
  exact hne (smul_right_injective _ (Complex.ofReal_ne_zero.2 hc.ne') h2)

include hS hρ in
/-- **The relative commutant of the first level** consists of the fixed points in the spin level
that are diagonal at the first site. -/
theorem relativeCommutant_level_one [NeZero n] (hα : IsOuterAction R α) (hR : R.IsIIOneFactor)
    (hP : IsFixedPointAlgebra R α Set.univ P) (hQ : IsFixedPointAlgebra R α (S : Set G) Q)
    (k : ℕ) :
    relativeCommutant (level ρ α 1) (level ρ α k) = (fixedSpinOne ρ k).map (toAmbient R n) := by
  refine le_antisymm (fun z hz => ?_) (fun z hz => ?_)
  · obtain ⟨hzl, hcomm⟩ := mem_relativeCommutant_iff.1 hz
    have hz0 : z ∈ relativeCommutant (level ρ α 0) (level ρ α k) :=
      mem_relativeCommutant_iff.2 ⟨hzl, fun a ha =>
        hcomm a (FixedTower.level_mono _ (ampLevel_mono (spinLevel_mono 0)) ha)⟩
    rw [relativeCommutant_level_zero hα hR hP k] at hz0
    obtain ⟨t, ht, rfl⟩ := StarSubalgebra.mem_map.1 hz0
    refine StarSubalgebra.mem_map.2 ⟨t, mem_fixedSpinOne.2 ⟨ht,
      siteUnit_mul_eq_mul_siteUnit fun p q hpq => ?_⟩, rfl⟩
    obtain ⟨x, hx, hne⟩ := exists_apply_rep_ne hS hρ hα hR hQ hpq
    exact block_eq_zero_of_commute (hcomm _ (family_mem_level hS (hρ := hρ) hx)) hne
  · obtain ⟨t, ht, rfl⟩ := StarSubalgebra.mem_map.1 hz
    obtain ⟨ht0, htc⟩ := mem_fixedSpinOne.1 ht
    have hz0 : toAmbient R n t ∈ relativeCommutant (level ρ α 0) (level ρ α k) := by
      rw [relativeCommutant_level_zero hα hR hP k]
      exact StarSubalgebra.mem_map.2 ⟨t, ht0, rfl⟩
    refine mem_relativeCommutant_iff.2 ⟨(mem_relativeCommutant_iff.1 hz0).1, fun a ha => ?_⟩
    obtain ⟨r, rfl⟩ := exists_eq_diagonal (FixedTower.level_le _ _ ha)
    rw [diagonal, toAmbient_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, htc i, mul_one,
      one_mul]

/-- The image of a star-subalgebra under an injective map has the same dimension. -/
theorem finrank_eq_of_eq_map {B B' : Type*} [Ring B] [StarRing B] [Algebra ℂ B]
    [StarModule ℂ B] [Ring B'] [StarRing B'] [Algebra ℂ B'] [StarModule ℂ B']
    (f : B →⋆ₐ[ℂ] B') (hf : Function.Injective f) {A : StarSubalgebra ℂ B}
    {C : StarSubalgebra ℂ B'} (hC : C = A.map f) :
    Module.finrank ℂ C = Module.finrank ℂ A := by
  subst hC
  exact ((Submodule.equivMapOfInjective f.toAlgHom.toLinearMap hf
    A.toSubalgebra.toSubmodule).finrank_eq).symm

/-- The dimension of a relative commutant of the zeroth level. -/
theorem finrank_relativeCommutant_level_zero [NeZero n] (hα : IsOuterAction R α)
    (hR : R.IsIIOneFactor) (hP : IsFixedPointAlgebra R α Set.univ P) (k : ℕ) :
    Module.finrank ℂ (relativeCommutant (level ρ α 0) (level ρ α k)) =
      Module.finrank ℂ (fixedSpin ρ k) := by
  obtain ⟨τ, hτ⟩ := hR.2.2
  have h := finrank_eq_of_eq_map (B := TensorTower n) (B' := Ambient R n) (toAmbient R n)
    (toAmbient_injective hτ) (A := fixedSpin ρ k)
    (C := relativeCommutant (level ρ α 0) (level ρ α k))
  exact h (relativeCommutant_level_zero hα hR hP k)

include hS hρ in
/-- The dimension of a relative commutant of the first level. -/
theorem finrank_relativeCommutant_level_one [NeZero n] (hα : IsOuterAction R α)
    (hR : R.IsIIOneFactor) (hP : IsFixedPointAlgebra R α Set.univ P)
    (hQ : IsFixedPointAlgebra R α (S : Set G) Q) (k : ℕ) :
    Module.finrank ℂ (relativeCommutant (level ρ α 1) (level ρ α k)) =
      Module.finrank ℂ (fixedSpinOne ρ k) := by
  obtain ⟨τ, hτ⟩ := hR.2.2
  have h := finrank_eq_of_eq_map (B := TensorTower n) (B' := Ambient R n) (toAmbient R n)
    (toAmbient_injective hτ) (A := fixedSpinOne ρ k)
    (C := relativeCommutant (level ρ α 1) (level ρ α k))
  exact h (relativeCommutant_level_one hS hρ hα hR hP hQ k)

end GroupSpin

end Subfactor
