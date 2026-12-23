import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.GermLocal

/-!
# Cochains of a complement that vanish near the closed set

Let `D` be a closed subset of a space `X`, both acyclic, such that near each point of `D` there
are arbitrarily small acyclic pairs. Then every cocycle of `X \ D` that is locally zero at `D` is
the coboundary of one that is locally zero at `D`: extension by zero identifies their cohomology
with that of `X` relative to the germs at `D`.

## Main results

* `Canon.exists_locallyZero_coboundary_eq_of_acyclic`
* `Canon.eq_zero_of_locallyZero_of_acyclic`
-/

noncomputable section

open Finsupp Set Filter Topology

namespace Canon

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] {D : Set X}
  {x₀ : X} {k : ℕ}

/-- The chains of a space modulo those at a point are acyclic, for the trivial twist. -/
abbrev IsPointAcyclic (R : Type) [CommRing R] {Z : Type} [TopologicalSpace Z] (z : Z) : Prop :=
  (EdgeTwist.trivial Z R).IsRelAcyclic univ {z}

open scoped Classical in
/-- A cochain of a subspace extended by zero. -/
def extendCochain (W : Set X) (φ : SingularSimplex W k → R) (σ : SingularSimplex X k) : R :=
  if h : range σ ⊆ W then φ ⟨fun t ↦ ⟨σ t, h ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩ else 0

lemma extendCochain_incl (W : Set X) (φ : SingularSimplex W k → R) (σ : SingularSimplex W k) :
    extendCochain W φ ((subtypeInclusion W).comp σ) = φ σ := by
  rw [extendCochain, dif_pos (by rintro _ ⟨t, rfl⟩; exact (σ t).2)]
  rfl

lemma extendCochain_eq_zero {W U : Set X} {φ : SingularSimplex W k → R}
    (hφ : ∀ σ : SingularSimplex W k, range ((subtypeInclusion W).comp σ) ⊆ U → φ σ = 0)
    {σ : SingularSimplex X k} (hσ : range σ ⊆ U) : extendCochain W φ σ = 0 := by
  rw [extendCochain]
  split_ifs
  · exact hφ _ (by rintro _ ⟨t, rfl⟩; exact hσ ⟨t, rfl⟩)
  · rfl

variable (R) in
/-- Near each point of `D` there are arbitrarily small neighbourhoods whose chains modulo those in
`D` are acyclic. -/
def HasAcyclicPairs (D : Set X) : Prop :=
  ∀ x ∈ D, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ (EdgeTwist.trivial X R).IsRelAcyclic V D

/-- The extension by zero of a cochain of the complement locally zero at `D` is locally zero
at `D`. -/
lemma extendCochain_mem_locallyZero {φ : SingularSimplex ↥Dᶜ k → R}
    (hφ : φ ∈ locallyZero R (subtypeInclusion Dᶜ) D k) :
    extendCochain Dᶜ φ ∈ locallyZero R (ContinuousMap.id X) D k := fun x hx ↦
  (hφ x hx).imp fun _ hU ↦ ⟨hU.1, fun _ hσ ↦ extendCochain_eq_zero hU.2 hσ⟩

/-- The extension by zero of a cocycle of the complement of a closed set `D` that is locally zero
at `D` is a cocycle near each point. -/
lemma coboundary_extendCochain_mem_locallyZero (hD : IsClosed D)
    {φ : SingularSimplex ↥Dᶜ k → R} (hφ : φ ∈ locallyZero R (subtypeInclusion Dᶜ) D k)
    (hd : (EdgeTwist.trivial ↥Dᶜ R).coboundary k φ = 0) :
    (EdgeTwist.trivial X R).coboundary k (extendCochain Dᶜ φ) ∈
      locallyZero R (ContinuousMap.id X) univ (k + 1) := by
  intro x _
  by_cases hx : x ∈ D
  · exact coboundary_mem_locallyZero (EdgeTwist.trivial X R)
      (extendCochain_mem_locallyZero hφ) x hx
  · refine ⟨Dᶜ, hD.isOpen_compl.mem_nhds hx, fun σ hσ ↦ ?_⟩
    let τ : SingularSimplex ↥Dᶜ (k + 1) :=
      ⟨fun t ↦ ⟨σ t, hσ ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩
    have h := congrFun ((EdgeTwist.trivial X R).coboundary_comap (subtypeInclusion Dᶜ)
      (extendCochain Dᶜ φ)) τ
    simp only [extendCochain_incl] at h
    exact h.symm.trans (congrFun hd τ)

/-- A cocycle of the complement of `D` whose extension is, near each point, the coboundary of a
cochain locally zero at `D` is itself the coboundary of such a cochain. -/
lemma exists_locallyZero_coboundary_eq_of_extend {φ : SingularSimplex ↥Dᶜ (k + 1) → R}
    (hd : (EdgeTwist.trivial ↥Dᶜ R).coboundary (k + 1) φ = 0) {ψ : SingularSimplex X k → R}
    (hψ : ψ ∈ locallyZero R (ContinuousMap.id X) D k)
    (hψ' : extendCochain Dᶜ φ - (EdgeTwist.trivial X R).coboundary k ψ ∈
      locallyZero R (ContinuousMap.id X) univ (k + 1)) :
    ∃ χ ∈ locallyZero R (subtypeInclusion Dᶜ) D k,
      (EdgeTwist.trivial ↥Dᶜ R).coboundary k χ = φ := by
  have hres : φ - (EdgeTwist.trivial ↥Dᶜ R).coboundary k
      (fun τ ↦ ψ ((subtypeInclusion Dᶜ).comp τ)) ∈
        locallyZero R (subtypeInclusion Dᶜ) univ (k + 1) := by
    have h := comp_mem_locallyZero (f' := subtypeInclusion Dᶜ) (subtypeInclusion Dᶜ) rfl hψ'
    convert h using 1
    funext τ
    rw [Pi.sub_apply, Pi.sub_apply, extendCochain_incl]
    exact congrArg (φ τ - ·)
      (congrFun ((EdgeTwist.trivial X R).coboundary_comap (subtypeInclusion Dᶜ) ψ) τ)
  obtain ⟨χ, hχ, hχ'⟩ := (EdgeTwist.trivial ↥Dᶜ R).exists_locallyZero_coboundary_eq
    (K := univ) (fun _ ↦ mem_univ _) hres
    (by rw [map_sub, hd, EdgeTwist.coboundary_coboundary, sub_zero])
  refine ⟨(fun τ ↦ ψ ((subtypeInclusion Dᶜ).comp τ)) + χ,
    add_mem (comp_mem_locallyZero _ rfl hψ) (locallyZero_anti (subset_univ D) hχ), ?_⟩
  rw [map_add, hχ', add_sub_cancel]

variable [T2Space X] (hD : IsCompact D) (hpair : HasAcyclicPairs R D) (hx₀ : x₀ ∈ D)
  (hDa : IsPointAcyclic R (⟨x₀, hx₀⟩ : D))

include hD hpair hx₀ in
/-- A germ at `D` that is zero on `D` is null among those vanishing at a point of `D`. -/
lemma isGermNull_of_restrict_mem_locallyZero {ψ : SingularSimplex X k → R}
    (hres : (fun τ ↦ ψ ((subtypeInclusion D).comp τ)) ∈ locallyZero R (subtypeInclusion D) D k)
    (hd : (EdgeTwist.trivial X R).coboundary k ψ ∈
      locallyZero R (ContinuousMap.id X) D (k + 1)) :
    IsGermNull (ContinuousMap.id X) (EdgeTwist.trivial X R) (zeroWithin R {x₀}) D k ψ := by
  classical
  let ψ₂ : SingularSimplex X k → R := fun σ ↦ if range σ ⊆ D then 0 else ψ σ
  have hdiff : ψ - ψ₂ ∈ locallyZero R (ContinuousMap.id X) D k := fun x hx ↦ by
    obtain ⟨U, hU, hU'⟩ := hres x hx
    refine ⟨U, hU, fun σ hσ ↦ ?_⟩
    by_cases hσD : range σ ⊆ D
    · rw [Pi.sub_apply, show ψ₂ σ = 0 from if_pos hσD, sub_zero]
      exact hU' ⟨fun t ↦ ⟨σ t, hσD ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩ hσ
    · rw [Pi.sub_apply, show ψ₂ σ = _ from if_neg hσD, sub_self]
  have hψ₂ : (EdgeTwist.trivial X R).coboundary k ψ₂ ∈
      locallyZero R (ContinuousMap.id X) D (k + 1) := by
    have h := sub_mem hd (coboundary_mem_locallyZero (EdgeTwist.trivial X R) hdiff)
    rwa [map_sub, sub_sub_cancel] at h
  have hnull : IsGermNull (ContinuousMap.id X) (EdgeTwist.trivial X R) (zeroWithin R D) D k ψ₂ :=
    isGermAcyclic_of_forall_singleton (isCochainSystem_zeroWithin _ D) hD k
      (fun j _ x hx ↦ isGermAcyclic_singleton_of_isRelAcyclic fun U hU ↦
        (hpair x hx U hU).imp fun V hV ↦ ⟨hV.1, hV.2.1, hV.2.2⟩)
      ψ₂ (fun σ hσ ↦ if_pos hσ) hψ₂
  cases k with
  | zero =>
    have h := add_mem hdiff (show ψ₂ ∈ _ from hnull)
    rwa [sub_add_cancel] at h
  | succ l =>
    obtain ⟨ω, hω, hω'⟩ := hnull
    refine ⟨ω, fun σ hσ ↦ hω σ (hσ.trans (singleton_subset_iff.2 hx₀)), ?_⟩
    convert add_mem hdiff hω' using 1
    abel

include hD hpair hDa in
/-- The germs at `D` of the cochains of `X` vanishing at a point of `D` are acyclic. -/
theorem isGermAcyclic_zeroWithin_point :
    IsGermAcyclic (ContinuousMap.id X) (EdgeTwist.trivial X R) (zeroWithin R {x₀}) D k := by
  intro ψ hψ hd
  have hd' : (EdgeTwist.trivial D R).coboundary k (fun τ ↦ ψ ((subtypeInclusion D).comp τ)) ∈
      locallyZero R (subtypeInclusion D) D (k + 1) := by
    have h := comp_mem_locallyZero (f' := subtypeInclusion D) (subtypeInclusion D) rfl hd
    rwa [← EdgeTwist.coboundary_comap] at h
  obtain ⟨c, hc, hcψ⟩ := (EdgeTwist.trivial D R).exists_cocycle_sub_mem_locallyZero
    (fun y : D ↦ y.2) hd'
  have hc₀ : c ∈ zeroWithin R {(⟨x₀, hx₀⟩ : D)} k := fun τ hτ ↦ by
    obtain ⟨U, hU, hU'⟩ := hcψ x₀ hx₀
    have hr : range ((subtypeInclusion D).comp τ) ⊆ {x₀} := by
      rintro _ ⟨t, rfl⟩; exact congrArg Subtype.val (hτ ⟨t, rfl⟩)
    have h := hU' τ (hr.trans (singleton_subset_iff.2 (mem_of_mem_nhds hU)))
    rwa [Pi.sub_apply, hψ _ hr, zero_sub, neg_eq_zero] at h
  cases k with
  | zero =>
    have : c = 0 := funext fun τ ↦
      hDa.eq_zero hc₀ (fun σ _ ↦ congrFun hc σ) (subset_univ _)
    exact isGermNull_of_restrict_mem_locallyZero hD hpair hx₀ (by simpa [this] using hcψ) hd
  | succ l =>
    obtain ⟨χ, hχ, hχc⟩ := hDa.exists_sub_coboundary_eq_zero hc₀ fun σ _ ↦ congrFun hc σ
    obtain ⟨ω, hω, hω'⟩ := isGermNull_of_restrict_mem_locallyZero hD hpair hx₀
      (ψ := ψ - (EdgeTwist.trivial X R).coboundary l (extendCochain D χ))
      (by
        convert hcψ using 1
        funext τ
        have h := congrFun ((EdgeTwist.trivial X R).coboundary_comap (subtypeInclusion D)
          (extendCochain D χ)) τ
        simp only [extendCochain_incl] at h
        have hτ := hχc τ (subset_univ _)
        rw [Pi.sub_apply, sub_eq_zero] at hτ
        rw [Pi.sub_apply, Pi.sub_apply, ← h, hτ]
        rfl)
      (by rwa [map_sub, EdgeTwist.coboundary_coboundary, sub_zero])
    refine ⟨extendCochain D χ + ω, add_mem (fun σ hσ ↦ ?_) hω, by rwa [map_add, ← sub_sub]⟩
    rw [extendCochain, dif_pos (hσ.trans (singleton_subset_iff.2 hx₀))]
    exact hχ _ (by rintro _ ⟨t, rfl⟩; exact Subtype.ext (hσ ⟨t, rfl⟩))

variable (hXa : IsPointAcyclic R x₀)

include hD hpair hx₀ hDa hXa in
/-- The cochains of `X` locally zero at `D` have no cohomology. -/
theorem isGermAcyclic_univ :
    IsGermAcyclic (ContinuousMap.id X) (EdgeTwist.trivial X R)
      (locallyZero R (ContinuousMap.id X) D) univ k := by
  intro φ hφ hd
  have huniv : ∀ y : X, (ContinuousMap.id X) y ∈ (univ : Set X) := fun _ ↦ trivial
  obtain ⟨c, hc, hcφ⟩ := (EdgeTwist.trivial X R).exists_cocycle_sub_mem_locallyZero huniv hd
  have hcD : c ∈ locallyZero R (ContinuousMap.id X) D k := by
    simpa using sub_mem hφ (locallyZero_anti (subset_univ D) hcφ)
  have hc₀ : c ∈ zeroWithin R {x₀} k := fun σ hσ ↦ by
    obtain ⟨U, hU, hU'⟩ := hcD x₀ hx₀
    refine hU' σ ?_
    rintro _ ⟨t, rfl⟩
    show σ t ∈ U
    rw [show σ t = x₀ from hσ ⟨t, rfl⟩]
    exact mem_of_mem_nhds hU
  cases k with
  | zero =>
    have : c = 0 := funext fun σ ↦ hXa.eq_zero hc₀ (fun τ _ ↦ congrFun hc τ) (subset_univ _)
    rw [this, sub_zero] at hcφ
    exact hcφ
  | succ l =>
    obtain ⟨ψ, hψ, hψc⟩ := hXa.exists_sub_coboundary_eq_zero hc₀ fun τ _ ↦ congrFun hc τ
    have hψd : (EdgeTwist.trivial X R).coboundary l ψ = c := funext fun σ ↦
      (sub_eq_zero.1 (hψc σ (subset_univ _))).symm
    have hnull := isGermAcyclic_zeroWithin_point (k := l) hD hpair hx₀ hDa ψ hψ
      (by rwa [hψd])
    cases l with
    | zero => exact ⟨ψ, hnull, by rwa [hψd]⟩
    | succ l =>
      obtain ⟨χ, -, hχ⟩ := hnull
      refine ⟨_, hχ, ?_⟩
      rwa [map_sub, EdgeTwist.coboundary_coboundary, sub_zero, hψd]

include hD hpair hx₀ hDa hXa in
/-- A cocycle of the complement of `D` locally zero at `D` is the coboundary of such a cochain. -/
theorem exists_locallyZero_coboundary_eq_of_acyclic {φ : SingularSimplex ↥Dᶜ (k + 1) → R}
    (hφ : φ ∈ locallyZero R (subtypeInclusion Dᶜ) D (k + 1))
    (hd : (EdgeTwist.trivial ↥Dᶜ R).coboundary (k + 1) φ = 0) :
    ∃ ψ ∈ locallyZero R (subtypeInclusion Dᶜ) D k,
      (EdgeTwist.trivial ↥Dᶜ R).coboundary k ψ = φ := by
  obtain ⟨ψ, hψ, hψ'⟩ := isGermAcyclic_univ hD hpair hx₀ hDa hXa _
    (extendCochain_mem_locallyZero hφ) (coboundary_extendCochain_mem_locallyZero hD.isClosed hφ hd)
  exact exists_locallyZero_coboundary_eq_of_extend hd hψ hψ'

include hD hpair hx₀ hDa hXa in
/-- A zero-cocycle of the complement of `D` locally zero at `D` vanishes. -/
theorem eq_zero_of_locallyZero_of_acyclic {φ : SingularSimplex ↥Dᶜ 0 → R}
    (hφ : φ ∈ locallyZero R (subtypeInclusion Dᶜ) D 0)
    (hd : (EdgeTwist.trivial ↥Dᶜ R).coboundary 0 φ = 0) : φ = 0 := by
  have h0 := eq_zero_of_mem_locallyZero (K := univ) (fun _ ↦ mem_univ _)
    (isGermAcyclic_univ hD hpair hx₀ hDa hXa _ (extendCochain_mem_locallyZero hφ)
      (coboundary_extendCochain_mem_locallyZero hD.isClosed hφ hd))
  exact funext fun τ ↦ (extendCochain_incl _ φ τ).symm.trans (congrFun h0 _)

end Canon
