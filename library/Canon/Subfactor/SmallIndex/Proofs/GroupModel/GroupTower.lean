import Canon.Subfactor.SmallIndex.Proofs.GroupModel.PointLevel
import Canon.Lemmas.Subfactor.TowerWords

/-!
# Fixed points of a tower of kernels tensored with an algebra

Let a finite group `G` act transitively on a finite set `X` and, compatibly, on an algebraic
Jones tower `A 0 = ℂ ⊆ A 1 = ℂ^X ⊆ A 2 ⊆ ⋯` inside `B`, and by star-automorphisms `α` on a
star-algebra `R` with a trace `φ`. If the fixed points of the stabiliser of a point have
coordinates over those of `G`, the fixed points of the levels `A k ⊗ R` form an algebraic Jones
tower; if moreover only scalars commute with the fixed points of `G`, the relative commutants
of its level `0` are the fixed points of the `A k`, and those of its level `1` the fixed points
that commute with `A 1`.

## Main results

* `SmallIndexSubfactors.isAlgebraicJonesTower_groupTower`
* `SmallIndexSubfactors.exists_orbitEquiv`
* `SmallIndexSubfactors.mem_relativeCommutant_groupLevel_zero`,
  `SmallIndexSubfactors.mem_relativeCommutant_groupLevel_one`
-/

open scoped TensorProduct
open Subfactor Subfactor.JonesAmplification

namespace SmallIndexSubfactors

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R] {G : Type*} [Group G]
  {α : G →* (R ≃⋆ₐ[ℂ] R)} {X : Type*} [Fintype X] [DecidableEq X] [MulAction G X]
  {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]

/-- The levels of the model: the fixed points of the amplifications of the levels of `A`. -/
noncomputable abbrev groupLevel (A : ℕ → StarSubalgebra ℂ B) (ρ : G →* (B ≃⋆ₐ[ℂ] B))
    (α : G →* (R ≃⋆ₐ[ℂ] R)) (k : ℕ) : StarSubalgebra ℂ (B ⊗[ℂ] R) :=
  ampLevel R (A k) ⊓ fixedPoints (ampAction ρ α)

variable {A : ℕ → StarSubalgebra ℂ B} {ea : ℕ → B} {tr : B →ₗ[ℂ] ℂ} {ρ : G →* (B ≃⋆ₐ[ℂ] B)}
  {d : X → B} {x₀ : X} {φ : R →ₗ[ℂ] ℂ} {g : X → G}
  (hg : ∀ x, g x • x₀ = x)
  (hA : IsAlgebraicJonesTower A ea tr)
  (hφ1 : φ 1 = 1) (hφc : ∀ a b, φ (a * b) = φ (b * a)) (hφα : ∀ h a, φ (α h a) = φ a)
  (hpos : ∀ k, ∀ x ∈ ampLevel R (A k), x ≠ 0 →
    ∃ r : ℝ, 0 < r ∧ ampTr tr φ (star x * x) = r)
  (hρA : ∀ h k, ∀ x ∈ A k, ρ h x ∈ A k) (hρe : ∀ h k, ρ h (ea k) = ea k)
  (hρtr : ∀ h x, tr (ρ h x) = tr x) (hρd : ∀ h x, ρ h (d x) = d (h • x))
  (hA0 : A 0 = ⊥) (hd1 : ∀ x, d x ∈ A 1) (hA1 : ∀ z ∈ A 1, ∃ c : X → ℂ, z = ∑ x, c x • d x)
  (hdd : ∀ x y, d x * d y = if x = y then d x else 0) (hd0 : ∀ x, d x ≠ 0)
  (hdsum : ∑ x, d x = 1) (hdstar : ∀ x, star (d x) = d x)
  (hde : (Fintype.card X : ℂ) • ∑ x, d x * ea 1 * d x = 1)
  {ι : Type*} [Fintype ι] {p q : ι → R}
  (hp : ∀ j, ∀ h ∈ MulAction.stabilizer G x₀, α h (p j) = p j)
  (hq : ∀ j, ∀ h ∈ MulAction.stabilizer G x₀, α h (q j) = q j)
  (hin : ∀ h ∈ MulAction.stabilizer G x₀, ∑ j, α h (p j) * q j = 1)
  (hout : ∀ h ∉ MulAction.stabilizer G x₀, ∑ j, α h (p j) * q j = 0)

include hA1 in
omit [DecidableEq X] [MulAction G X] in
/-- The elements of `A 1 ⊗ R` are the `∑ x, d x ⊗ r x`. -/
theorem exists_eq_sum_point_tmul {z : B ⊗[ℂ] R} (hz : z ∈ ampLevel R (A 1)) :
    ∃ r : X → R, z = ∑ x, d x ⊗ₜ[ℂ] r x := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨t, ht, a, rfl⟩ := hz
    obtain ⟨c, rfl⟩ := hA1 t ht
    exact ⟨fun x => c x • a, by simp [TensorProduct.sum_tmul, TensorProduct.smul_tmul]⟩
  | zero => exact ⟨0, by simp⟩
  | add z z' _ _ hz hz' =>
    obtain ⟨r, rfl⟩ := hz
    obtain ⟨r', rfl⟩ := hz'
    exact ⟨r + r', by simp [TensorProduct.tmul_add, Finset.sum_add_distrib]⟩
  | smul c z _ hz =>
    obtain ⟨r, rfl⟩ := hz
    exact ⟨c • r, by simp [TensorProduct.tmul_smul, Finset.smul_sum]⟩

include hg hρd hd1 in
omit [DecidableEq X] in
/-- The lift of a fixed point of the stabiliser lies in the first level. -/
theorem orbitLift_mem_level_one {r : R} (hr : ∀ s ∈ MulAction.stabilizer G x₀, α s r = r) :
    orbitLift α d g r ∈ groupLevel A ρ α 1 :=
  ⟨sum_mem fun x _ => tmul_mem_ampLevel (hd1 x) _, orbitLift_fixed hg hρd hr⟩

include hg hin hout in
omit [Fintype X] [StarModule ℂ R] in
/-- The translated coordinates separate the points. -/
theorem sum_translate_coordinates (x y : X) :
    ∑ j, α (g x) (p j) * α (g y) (q j) = if x = y then 1 else 0 := by
  have e : ∀ j, α (g x) (p j) * α (g y) (q j) =
      α (g y) (α ((g y)⁻¹ * g x) (p j) * q j) := fun j => by
    rw [map_mul (α (g y)), ← starAut_mul_apply, mul_inv_cancel_left]
  simp only [e, ← map_sum]
  have hmem : (g y)⁻¹ * g x ∈ MulAction.stabilizer G x₀ ↔ x = y := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, hg, hg]
  split_ifs with h
  · rw [hin _ (hmem.2 h), map_one]
  · rw [hout _ (fun hh => h (hmem.1 hh)), map_zero]

include hg hA hφ1 hφc hφα hpos hρA hρe hρtr hρd hd1 hde hp hq hin hout in
/-- **The fixed points form an algebraic Jones tower.** -/
theorem isAlgebraicJonesTower_groupTower :
    IsAlgebraicJonesTower (groupLevel A ρ α) (fun k => ea k ⊗ₜ[ℂ] (1 : R)) (ampTr tr φ) := by
  refine isAlgebraicJonesTower_fixed (γ := ampAction ρ α)
    (isAlgebraicJonesTower_ampLevel hA hφ1 hφc hpos)
    (fun h k x hx => ampAction_mem_ampLevel ρ α (fun h => hρA h k) h hx)
    (fun h k => by rw [ampAction_tmul, hρe, map_one])
    (ampTr_ampAction ρ α hρtr hφα)
    (a := fun j => orbitLift α d g (p j))
    (b := fun j => (Fintype.card X : ℂ) • orbitLift α d g (q j))
    (fun j => orbitLift_mem_level_one hg hρd hd1 (hp j))
    (fun j => (groupLevel A ρ α 1).smul_mem (orbitLift_mem_level_one hg hρd hd1 (hq j)) _) ?_
  calc ∑ j, orbitLift α d g (p j) * ea 1 ⊗ₜ[ℂ] (1 : R) *
        ((Fintype.card X : ℂ) • orbitLift α d g (q j))
      = (Fintype.card X : ℂ) • ∑ x, ∑ y, (d x * ea 1 * d y) ⊗ₜ[ℂ]
          ∑ j, α (g x) (p j) * α (g y) (q j) := by
        simp only [orbitLift, mul_smul_comm, Finset.sum_mul, Finset.mul_sum,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← Finset.smul_sum, TensorProduct.tmul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
        rw [Finset.sum_comm]
    _ = ((Fintype.card X : ℂ) • ∑ x, d x * ea 1 * d x) ⊗ₜ[ℂ] 1 := by
        rw [← TensorProduct.smul_tmul', TensorProduct.sum_tmul]
        simp only [sum_translate_coordinates hg hin hout, TensorProduct.tmul_ite,
          Finset.sum_ite_eq, Finset.mem_univ, if_true]
    _ = 1 := by rw [hde, Algebra.TensorProduct.one_def]

include hg hρd hd1 hA1 hdd hd0 hdsum hdstar in
/-- The lifts of the fixed points of the stabiliser fill the first level. -/
theorem exists_orbitEquiv :
    ∃ e : fixedPoints (α.comp (MulAction.stabilizer G x₀).subtype) ≃⋆ₐ[ℂ] groupLevel A ρ α 1,
      ∀ m, (e m : B ⊗[ℂ] R) = orbitLift α d g m := by
  obtain ⟨L, hL⟩ := exists_orbitHom (α := α) hdd g hdsum hdstar
  let K : StarSubalgebra ℂ R := fixedPoints (α.comp (MulAction.stabilizer G x₀).subtype)
  have hfixed : ∀ m : K, ∀ s ∈ MulAction.stabilizer G x₀, α s (m : R) = m :=
    fun m s hs => m.2 ⟨s, hs⟩
  let f : K →⋆ₐ[ℂ] B ⊗[ℂ] R := L.comp K.subtype
  have hval : ∀ m, f m = orbitLift α d g m := fun m => hL m
  have hf : ∀ m, f m ∈ groupLevel A ρ α 1 := fun m => by
    rw [hval]
    exact orbitLift_mem_level_one hg hρd hd1 (hfixed m)
  have hbij : Function.Bijective (f.codRestrict _ hf) := by
    refine ⟨fun m m' e => ?_, fun z => ?_⟩
    · have e0 : f m = f m' := congrArg Subtype.val e
      rw [hval, hval] at e0
      exact Subtype.ext ((α (g x₀)).injective (congrFun (eq_of_sum_tmul_eq hdd hd0 e0) x₀))
    · obtain ⟨hzA, hzF⟩ := StarSubalgebra.mem_inf.1 z.2
      obtain ⟨r, hr⟩ := exists_eq_sum_point_tmul hA1 hzA
      rw [hr] at hzF
      obtain ⟨hs, hl⟩ := exists_orbitLift_eq hg hρd hdd hd0 hzF
      exact ⟨⟨r x₀, fun s => hs s s.2⟩, Subtype.ext ((hval _).trans (hl.trans hr.symm))⟩
  exact ⟨StarAlgEquiv.ofBijective _ hbij, fun m => hval m⟩

include hg hρd hA0 hdd hd0 hdsum in
/-- A lift lies in the level `0` when the element is fixed by the group. -/
theorem orbitLift_mem_level_zero_iff {r : R}
    (hr : ∀ s ∈ MulAction.stabilizer G x₀, α s r = r) :
    orbitLift α d g r ∈ groupLevel A ρ α 0 ↔ ∀ h, α h r = r := by
  refine ⟨fun hm h => ?_, fun hfix => ⟨?_, orbitLift_fixed hg hρd hr⟩⟩
  · obtain ⟨hm0, -⟩ := StarSubalgebra.mem_inf.1 hm
    rw [hA0] at hm0
    obtain ⟨c, hc⟩ := exists_eq_one_tmul_of_mem_ampLevel_bot hm0
    have e : ∀ x, α (g x) r = c := congrFun (eq_of_sum_tmul_eq hdd hd0
      (hc.trans (by rw [← hdsum, TensorProduct.sum_tmul])))
    have h0 : r = c := by
      rw [← e x₀]
      exact (hr _ (MulAction.mem_stabilizer_iff.2 (hg x₀))).symm
    exact (starAut_eq_of_smul_eq hg hr rfl).trans ((e _).trans h0.symm)
  · change orbitLift α d g r ∈ ampLevel R (A 0)
    simp only [orbitLift, hfix, ← TensorProduct.sum_tmul, hdsum]
    exact tmul_mem_ampLevel (one_mem _) _

omit [Fintype X] [DecidableEq X] [MulAction G X] in
/-- An element `z ⊗ 1` lies in a level when `z` is a fixed element of that level of `A`. -/
theorem tmul_one_mem_groupLevel {k : ℕ} {z : B} (hz : z ∈ A k) (hfix : ∀ h, ρ h z = z) :
    z ⊗ₜ[ℂ] (1 : R) ∈ groupLevel A ρ α k :=
  ⟨tmul_mem_ampLevel hz 1, fun h => by rw [ampAction_tmul, hfix, map_one]⟩

include hA0 hφ1 in
omit [Fintype X] [DecidableEq X] [MulAction G X] in
/-- **The relative commutants of level `0`** are the fixed points of the levels of `A`. -/
theorem mem_relativeCommutant_groupLevel_zero
    (hcomm : ∀ a : R, (∀ r, (∀ h, α h r = r) → a * r = r * a) → ∃ c : ℂ, a = c • (1 : R))
    (k : ℕ) {x : B ⊗[ℂ] R} :
    x ∈ relativeCommutant (groupLevel A ρ α 0) (groupLevel A ρ α k) ↔
      ∃ z ∈ A k, (∀ h, ρ h z = z) ∧ x = z ⊗ₜ[ℂ] (1 : R) := by
  refine ⟨fun hx => ?_, ?_⟩
  · obtain ⟨hxk, hxc⟩ := Tower.mem_relativeCommutant_iff.1 hx
    obtain ⟨hxA, hxF⟩ := StarSubalgebra.mem_inf.1 hxk
    obtain ⟨z, rfl⟩ := exists_eq_tmul_one (s := {r | ∀ h, α h r = r}) hcomm (x := x) fun r hr =>
      (hxc _ ⟨tmul_mem_ampLevel (one_mem _) r,
        fun h => by rw [ampAction_tmul, map_one, hr h]⟩).symm
    refine ⟨z, ?_, fun h => tmul_one_injective hφ1 ?_, rfl⟩
    · have := sliceMap_mem φ hxA
      rwa [sliceMap_tmul, hφ1, one_smul] at this
    · have := hxF h
      rwa [ampAction_tmul, map_one] at this
  · rintro ⟨z, hz, hfix, rfl⟩
    refine Tower.mem_relativeCommutant_iff.2 ⟨tmul_one_mem_groupLevel hz hfix, fun s hs => ?_⟩
    obtain ⟨hs0, -⟩ := StarSubalgebra.mem_inf.1 hs
    rw [hA0] at hs0
    obtain ⟨r, rfl⟩ := exists_eq_one_tmul_of_mem_ampLevel_bot hs0
    simp [Algebra.TensorProduct.tmul_mul_tmul]

include hg hφ1 hA0 hρd hd1 hA1 hp hin hout in
/-- **The relative commutants of level `1`** are the fixed points of the levels of `A` that
commute with the points. -/
theorem mem_relativeCommutant_groupLevel_one
    (hcomm : ∀ a : R, (∀ r, (∀ h, α h r = r) → a * r = r * a) → ∃ c : ℂ, a = c • (1 : R))
    (hmono : A 0 ≤ A 1) (k : ℕ) {x : B ⊗[ℂ] R} :
    x ∈ relativeCommutant (groupLevel A ρ α 1) (groupLevel A ρ α k) ↔
      ∃ z ∈ A k, (∀ h, ρ h z = z) ∧ (∀ y, d y * z = z * d y) ∧ x = z ⊗ₜ[ℂ] (1 : R) := by
  refine ⟨fun hx => ?_, ?_⟩
  · obtain ⟨hxk, hxc⟩ := Tower.mem_relativeCommutant_iff.1 hx
    obtain ⟨z, hz, hfix, rfl⟩ := (mem_relativeCommutant_groupLevel_zero hφ1 hA0 hcomm k).1
      (Tower.mem_relativeCommutant_iff.2 ⟨hxk, fun s hs => hxc s
        ⟨Submodule.span_mono (by rintro _ ⟨t, ht, a, rfl⟩; exact ⟨t, hmono ht, a, rfl⟩) hs.1,
          hs.2⟩⟩)
    refine ⟨z, hz, hfix, fun y => tmul_one_injective hφ1 ?_, rfl⟩
    have key : ∑ j, orbitLift α d g (p j) * (1 : B) ⊗ₜ[ℂ] α (g y) (q j) = d y ⊗ₜ[ℂ] (1 : R) := by
      simp only [orbitLift, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      rw [Finset.sum_comm]
      simp only [← TensorProduct.tmul_sum, sum_translate_coordinates hg hin hout,
        TensorProduct.tmul_ite, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hc : d y ⊗ₜ[ℂ] (1 : R) * z ⊗ₜ[ℂ] (1 : R) = z ⊗ₜ[ℂ] (1 : R) * d y ⊗ₜ[ℂ] (1 : R) := by
      rw [← key, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : (1 : B) ⊗ₜ[ℂ] α (g y) (q j) * z ⊗ₜ[ℂ] (1 : R) =
          z ⊗ₜ[ℂ] (1 : R) * (1 : B) ⊗ₜ[ℂ] α (g y) (q j) := by
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      rw [mul_assoc, h1, ← mul_assoc, hxc _ (orbitLift_mem_level_one hg hρd hd1 (hp j)), mul_assoc]
    simpa [Algebra.TensorProduct.tmul_mul_tmul] using hc
  · rintro ⟨z, hz, hfix, hzd, rfl⟩
    refine Tower.mem_relativeCommutant_iff.2 ⟨tmul_one_mem_groupLevel hz hfix, fun s hs => ?_⟩
    obtain ⟨r, rfl⟩ := exists_eq_sum_point_tmul hA1 (StarSubalgebra.mem_inf.1 hs).1
    simp [Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, hzd]

end SmallIndexSubfactors
