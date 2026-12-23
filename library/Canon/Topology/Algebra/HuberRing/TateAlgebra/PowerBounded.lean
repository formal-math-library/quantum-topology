import Canon.Topology.Algebra.HuberRing.TateAlgebra
import Canon.Topology.Algebra.HuberRing.PowerBoundedSubring
import Canon.RingTheory.Valuation.AffinoidAlgebra
import Mathlib.Analysis.SpecificLimits.Basic


open Filter Topology Pointwise

universe u v

namespace IsNonarchimedeanField

variable {k : Type u} [Field k] [TopologicalSpace k] [IsNonarchimedeanField k]

theorem exists_isTopologicallyNilpotent_ne_zero :
    ∃ ϖ : k, ϖ ≠ 0 ∧ IsTopologicallyNilpotent ϖ := by
  obtain ⟨w, hw⟩ := IsNonarchimedeanField.exists_definesNonarchimedeanField (K := k)
  have key : ∀ y : k, w y < 1 → IsTopologicallyNilpotent y := by
    intro y hy
    have hpow : Tendsto (fun n : ℕ => w y ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (w.nonneg y) hy
    unfold IsTopologicallyNilpotent
    rw [(hw.hasBasis_nhds 0).tendsto_right_iff]
    intro ε hε
    filter_upwards [hpow.eventually (gt_mem_nhds hε)] with n hn
    simpa [map_pow] using hn
  obtain ⟨x, hx0, hx1⟩ := hw.isNontrivial
  rcases lt_or_gt_of_ne hx1 with h | h
  · exact ⟨x, hx0, key x h⟩
  · refine ⟨x⁻¹, inv_ne_zero hx0, key _ ?_⟩
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ h

end IsNonarchimedeanField

namespace IsTateAlgebra

section Basis

variable {k : Type u} [Field k] {R : Type v} [CommRing R] [TopologicalSpace R] [Algebra k R]

theorem isOpen_smul_of_hasBasis [IsTopologicalRing R] {R₀ : Subring R}
    (hR₀ : (𝓝 (0 : R)).HasBasis (fun a : k => a ≠ 0) (fun a => a • (R₀ : Set R))) {a : k}
    (ha : a ≠ 0) : IsOpen (a • (R₀ : Set R)) := by
  have hH : ((a • R₀.toAddSubgroup : AddSubgroup R) : Set R) = a • (R₀ : Set R) :=
    AddSubgroup.coe_pointwise_smul a R₀.toAddSubgroup
  rw [← hH]
  exact AddSubgroup.isOpen_of_mem_nhds _ (g := 0) (hH ▸ hR₀.mem_of_mem ha)

theorem isBounded_iff {R₀ : Subring R}
    (hR₀ : (𝓝 (0 : R)).HasBasis (fun a : k => a ≠ 0) (fun a => a • (R₀ : Set R))) (M : Set R) :
    TopologicalRing.IsBounded M ↔ ∃ a : k, a ≠ 0 ∧ M ⊆ a • (R₀ : Set R) := by
  unfold TopologicalRing.IsBounded
  constructor
  · intro hM
    obtain ⟨V, hV, hVM⟩ := hM _ (hR₀.mem_of_mem (one_ne_zero : (1 : k) ≠ 0))
    obtain ⟨c, hc, hcV⟩ := hR₀.mem_iff.1 hV
    have hcV' : algebraMap k R c ∈ V :=
      hcV (Set.mem_smul_set.2 ⟨1, R₀.one_mem, by rw [Algebra.smul_def, mul_one]⟩)
    refine ⟨c⁻¹, inv_ne_zero hc, fun m hm => ?_⟩
    have h1 := hVM _ hcV' m hm
    rw [one_smul] at h1
    refine Set.mem_smul_set.2 ⟨_, h1, ?_⟩
    rw [← Algebra.smul_def, inv_smul_smul₀ hc]
  · rintro ⟨a, ha, hMa⟩ U hU
    obtain ⟨b, hb, hbU⟩ := hR₀.mem_iff.1 hU
    refine ⟨(b / a) • (R₀ : Set R), hR₀.mem_of_mem (div_ne_zero hb ha), ?_⟩
    intro v hv m hm
    obtain ⟨r, hr, rfl⟩ := Set.mem_smul_set.1 hv
    obtain ⟨s, hs, rfl⟩ := Set.mem_smul_set.1 (hMa hm)
    refine hbU (Set.mem_smul_set.2 ⟨r * s, R₀.mul_mem hr hs, ?_⟩)
    rw [smul_mul_smul_comm, div_mul_cancel₀ b ha]

theorem isPowerBounded_iff {R₀ : Subring R}
    (hR₀ : (𝓝 (0 : R)).HasBasis (fun a : k => a ≠ 0) (fun a => a • (R₀ : Set R))) (x : R) :
    IsPowerBounded x ↔ ∃ a : k, a ≠ 0 ∧ Set.range (x ^ · : ℕ → R) ⊆ a • (R₀ : Set R) :=
  isBounded_iff hR₀ _

end Basis

variable {k : Type u} [Field k] [TopologicalSpace k] [IsNonarchimedeanField k]
variable {R : Type v} [CommRing R] [TopologicalSpace R] [Algebra k R]

theorem hasBasis_smul_of_isRingOfDefinition [IsTopologicalRing R]
    (hc : Continuous (algebraMap k R)) {A₀ : Subring R} (hA₀ : A₀.IsRingOfDefinition) :
    (𝓝 (0 : R)).HasBasis (fun a : k => a ≠ 0) (fun a => a • (A₀ : Set R)) := by
  obtain ⟨hopen, I, -, hI⟩ := hA₀
  obtain ⟨ϖ, hϖ0, hϖ⟩ := IsNonarchimedeanField.exists_isTopologicallyNilpotent_ne_zero (k := k)
  have hu : Tendsto (fun n : ℕ => algebraMap k R (ϖ ^ n)) atTop (𝓝 0) := by
    have h := (hc.tendsto 0).comp hϖ
    rw [map_zero] at h
    exact h
  refine ⟨fun U => ⟨fun hU => ?_, fun ⟨a, ha, hsub⟩ => ?_⟩⟩
  · have hU' : Subtype.val ⁻¹' U ∈ 𝓝 (0 : A₀) := (mem_nhds_subtype _ _ _).2 ⟨U, hU, subset_rfl⟩
    obtain ⟨n, hn⟩ := (isAdic_iff.1 hI).2 _ hU'
    have hV : Subtype.val '' ((I ^ n : Ideal A₀) : Set A₀) ∈ 𝓝 (0 : R) :=
      (hopen.isOpenMap_subtype_val _ ((isAdic_iff.1 hI).1 n)).mem_nhds
        ⟨0, (I ^ n).zero_mem, rfl⟩
    obtain ⟨m, y, hy, hyeq⟩ := (hu.eventually hV).exists
    refine ⟨ϖ ^ m, pow_ne_zero _ hϖ0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have h2 : ((y * ⟨x, hx⟩ : A₀) : R) ∈ U := hn (Ideal.mul_mem_right _ _ hy)
    show ϖ ^ m • x ∈ U
    rw [Algebra.smul_def, ← hyeq]
    exact h2
  · exact mem_of_superset ((set_smul_mem_nhds_zero_iff ha).2 (hopen.mem_nhds A₀.zero_mem)) hsub

theorem isRingOfDefinition_of_hasBasis [IsTopologicalRing R]
    (hc : Continuous (algebraMap k R)) {R₀ : Subring R}
    (hR₀ : (𝓝 (0 : R)).HasBasis (fun a : k => a ≠ 0) (fun a => a • (R₀ : Set R))) :
    R₀.IsRingOfDefinition := by
  have hopen₁ : IsOpen (R₀ : Set R) := by
    have h := isOpen_smul_of_hasBasis hR₀ (one_ne_zero : (1 : k) ≠ 0)
    rwa [one_smul] at h
  obtain ⟨ϖ, hϖ0, hϖ⟩ := IsNonarchimedeanField.exists_isTopologicallyNilpotent_ne_zero (k := k)
  have hu : Tendsto (fun n : ℕ => algebraMap k R (ϖ ^ n)) atTop (𝓝 0) := by
    have h := (hc.tendsto 0).comp hϖ
    rw [map_zero] at h
    exact h
  obtain ⟨N, hN1, hN⟩ : ∃ N : ℕ, 1 ≤ N ∧ algebraMap k R (ϖ ^ N) ∈ R₀ :=
    ((eventually_ge_atTop 1).and (hu.eventually (hopen₁.mem_nhds R₀.zero_mem))).exists
  let t : R₀ := ⟨algebraMap k R (ϖ ^ N), hN⟩
  refine ⟨hopen₁, Ideal.span {t}, Submodule.fg_span_singleton t, ?_⟩
  have ht (n : ℕ) : ((t ^ n : R₀) : R) = algebraMap k R (ϖ ^ (N * n)) := by
    rw [SubmonoidClass.coe_pow, pow_mul, map_pow]
  have hmem (n : ℕ) (x : R₀) : x ∈ Ideal.span {t} ^ n ↔ ∃ y : R₀, y * t ^ n = x := by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  rw [isAdic_iff]
  refine ⟨fun n => ?_, fun s hs => ?_⟩
  · refine AddSubgroup.isOpen_of_mem_nhds (Ideal.span {t} ^ n).toAddSubgroup (g := 0) ?_
    have hnb : Subtype.val ⁻¹' ((ϖ ^ (N * n)) • (R₀ : Set R)) ∈ 𝓝 (0 : R₀) :=
      (mem_nhds_subtype _ _ _).2 ⟨_, hR₀.mem_of_mem (pow_ne_zero _ hϖ0), subset_rfl⟩
    refine mem_of_superset hnb fun x hx => ?_
    obtain ⟨y, hy, hyx⟩ := Set.mem_smul_set.1 hx
    refine (hmem n x).2 ⟨⟨y, hy⟩, Subtype.ext ?_⟩
    rw [Subring.coe_mul, ht, ← hyx, Algebra.smul_def]
    exact mul_comm _ _
  · obtain ⟨U, hU, hUs⟩ := (mem_nhds_subtype _ _ _).1 hs
    obtain ⟨a, ha, haU⟩ := hR₀.mem_iff.1 hU
    have hT : Tendsto (fun n : ℕ => algebraMap k R (ϖ ^ (N * n))) atTop (𝓝 0) :=
      hu.comp (tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hN1) tendsto_id)
    obtain ⟨n, hn⟩ := (hT.eventually (hR₀.mem_of_mem ha)).exists
    obtain ⟨z, hz, hzeq⟩ := Set.mem_smul_set.1 hn
    refine ⟨n, fun x hx => hUs (haU ?_)⟩
    obtain ⟨y, rfl⟩ := (hmem n x).1 hx
    refine Set.mem_smul_set.2 ⟨(y : R) * z, R₀.mul_mem y.2 hz, ?_⟩
    rw [Subring.coe_mul, ht, ← hzeq, Algebra.smul_def, Algebra.smul_def]
    exact mul_left_comm _ _ _

theorem nonarchimedeanRing (h : IsTateAlgebra k R) : NonarchimedeanRing R := by
  have := h.isTopologicalRing
  obtain ⟨R₀, hB, hO⟩ := h.exists_subring
  refine { is_nonarchimedean := fun U hU => ?_ }
  obtain ⟨a, ha, haU⟩ := hB.mem_iff.1 hU
  have hH : ((a • R₀.toAddSubgroup : AddSubgroup R) : Set R) = a • (R₀ : Set R) :=
    AddSubgroup.coe_pointwise_smul a R₀.toAddSubgroup
  have hO' : IsOpen ((a • R₀.toAddSubgroup : AddSubgroup R) : Set R) := hH ▸ hO a ha
  exact ⟨⟨a • R₀.toAddSubgroup, hO'⟩, hH ▸ haU⟩

theorem coe_powerBoundedSubring (h : IsTateAlgebra k R) {R₀ : Subring R}
    (hR₀ : (𝓝 (0 : R)).HasBasis (fun a : k => a ≠ 0) (fun a => a • (R₀ : Set R))) :
    (@powerBoundedSubring R _ _ h.nonarchimedeanRing : Set R) =
      {x | ∃ a : k, a ≠ 0 ∧ Set.range (x ^ · : ℕ → R) ⊆ a • (R₀ : Set R)} := by
  ext x
  exact isPowerBounded_iff hR₀ x

theorem of_isHuberRing (hH : IsHuberRing R) (hc : Continuous (algebraMap k R)) :
    IsTateAlgebra k R := by
  have := hH.toIsTopologicalRing
  obtain ⟨A₀, hA₀⟩ := hH.exists_isRingOfDefinition
  have hb := hasBasis_smul_of_isRingOfDefinition hc hA₀
  exact ⟨inferInstance, continuousSMul_of_algebraMap k R hc, A₀, hb,
    fun a ha => isOpen_smul_of_hasBasis hb ha⟩

theorem isTateRing (h : IsTateAlgebra k R) : IsTateRing R := by
  have := h.isTopologicalRing
  have := h.continuousSMul
  have hc : Continuous (algebraMap k R) := continuous_algebraMap k R
  obtain ⟨R₀, hB, -⟩ := h.exists_subring
  obtain ⟨ϖ, hϖ0, hϖ⟩ := IsNonarchimedeanField.exists_isTopologicallyNilpotent_ne_zero (k := k)
  refine { exists_isRingOfDefinition := ⟨R₀, isRingOfDefinition_of_hasBasis hc hB⟩
           exists_isPseudoUniformizer :=
             ⟨algebraMap k R ϖ, (isUnit_iff_ne_zero.2 hϖ0).map (algebraMap k R), ?_⟩ }
  have h' := (hc.tendsto 0).comp hϖ
  rw [map_zero] at h'
  refine h'.congr fun n => ?_
  rw [Function.comp_apply, map_pow]

theorem iff_isTateRing_and_continuous :
    IsTateAlgebra k R ↔ IsTateRing R ∧ Continuous (algebraMap k R) := by
  constructor
  · intro h
    have := h.isTopologicalRing
    have := h.continuousSMul
    exact ⟨h.isTateRing, continuous_algebraMap k R⟩
  · rintro ⟨hT, hc⟩
    exact of_isHuberRing hT.toIsHuberRing hc

end IsTateAlgebra

theorem AffinoidAlgebra.isTateAlgebra {k : Type u} [Field k] [TopologicalSpace k]
    [IsNonarchimedeanField k] {R : Type v} [CommRing R] [TopologicalSpace R] [Algebra k R]
    (P : AffinoidAlgebra k R) : IsTateAlgebra k R :=
  IsTateAlgebra.of_isHuberRing P.isHuberRing P.continuous_algebraMap
