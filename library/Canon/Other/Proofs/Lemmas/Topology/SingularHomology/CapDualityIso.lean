import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CapDuality
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Twisted.Homology

/-!
# Duality by capping with a relative fundamental cycle

The cohomology of the cochains of `W` that are locally zero outside it maps to the homology of
`W` modulo `B` by capping with the late subdivisions of the relative cycle `μ`. The map is
bijective when the cone of capping is acyclic on the whole space.

## Main results

* `Canon.EdgeTwist.capHomology_bijective`
-/

noncomputable section

open Finsupp Set Filter Topology

namespace Canon

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] {W B : Set X} {n k j : ℕ}

/-- A cochain of one degree among those of all degrees. -/
def extendDegree (k : ℕ) : (SingularSimplex W k → R) →ₗ[R] (AnySimplex W → R) where
  toFun φ := Function.extend (Sigma.mk k) φ 0
  map_add' φ ψ := funext fun p ↦ by
    rcases em (∃ σ, Sigma.mk k σ = p) with ⟨σ, rfl⟩ | h
    · simp [sigma_mk_injective.extend_apply]
    · simp [Function.extend_apply' _ _ _ h]
  map_smul' a φ := funext fun p ↦ by
    rcases em (∃ σ, Sigma.mk k σ = p) with ⟨σ, rfl⟩ | h
    · simp [sigma_mk_injective.extend_apply]
    · simp [Function.extend_apply' _ _ _ h]

lemma extendDegree_apply (φ : SingularSimplex W k → R) (σ : SingularSimplex W k) :
    extendDegree k φ ⟨k, σ⟩ = φ σ :=
  sigma_mk_injective.extend_apply _ _ _

lemma extendDegree_apply_of_ne (φ : SingularSimplex W k → R) {p : AnySimplex W} (h : p.1 ≠ k) :
    extendDegree k φ p = 0 :=
  Function.extend_apply' _ _ _ fun ⟨_, hσ⟩ ↦ h (congrArg Sigma.fst hσ).symm

lemma degreePart_mem_within {A : Set W} {u : TotalChains W R} (hu : u ∈ totalWithin R A) :
    degreePart j u ∈ twistedWithin R A j := fun σ hσ ↦ by
  refine hu (a := ⟨j, σ⟩) ?_
  simpa [degreePart, lcomapDomain] using hσ

lemma offChains_univ :
    offChains R W B Set.univ = totalWithin R (Subtype.val ⁻¹' B) := by
  refine congrArg (supported R R) (Set.ext fun p ↦ ⟨?_, Or.inr⟩)
  rintro (h | h)
  · exact absurd trivial (h ⟨simplexVertex 0, rfl⟩)
  · exact h

namespace EdgeTwist

variable (θ : EdgeTwist W R) {μ : TwistedChains X R (n + 1)}

lemma degreePart_totalBoundary (u : TotalChains W R) :
    degreePart j (θ.totalBoundary u) = θ.boundary j (degreePart (j + 1) u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single p a =>
    obtain ⟨m, σ⟩ := p
    rw [show single (⟨m, σ⟩ : AnySimplex W) a = inclDegree m (single σ a) by simp [inclDegree]]
    obtain _ | m := m
    · rw [totalBoundary_inclDegree_zero, map_zero, degreePart_inclDegree_of_ne (by omega), map_zero]
    · rw [totalBoundary_inclDegree_succ]
      obtain rfl | h := eq_or_ne m j
      · rw [degreePart_inclDegree, degreePart_inclDegree]
      · rw [degreePart_inclDegree_of_ne h, degreePart_inclDegree_of_ne (by omega), map_zero]

/-- The coboundary of a cochain of one degree, among those of all degrees. -/
lemma totalCoboundary_extendDegree (φ : SingularSimplex W k → R) :
    θ.totalCoboundary (extendDegree k φ) = extendDegree (k + 1) (θ.coboundary k φ) := by
  funext ⟨m, σ⟩
  obtain _ | m := m
  · rw [totalCoboundary_zero, extendDegree_apply_of_ne _ (by simp)]
  · rw [totalCoboundary_succ]
    obtain rfl | h := eq_or_ne m k
    · simp only [extendDegree_apply]
    · rw [extendDegree_apply_of_ne _ (by simpa using h),
        show (fun τ ↦ extendDegree k φ ⟨m, τ⟩) = (0 : SingularSimplex W m → R) from
          funext fun τ ↦ extendDegree_apply_of_ne φ h, map_zero]
      rfl

lemma alternate_extendDegree (φ : SingularSimplex W k → R) :
    alternate (extendDegree k φ) = (-1 : R) ^ k • extendDegree k φ := by
  funext ⟨m, σ⟩
  obtain rfl | h := eq_or_ne m k
  · simp [alternate]
  · simp [alternate, extendDegree_apply_of_ne φ (p := ⟨m, σ⟩) h]

/-- The part of one degree of a cap product of cochains of all degrees. -/
lemma degreePart_totalCap {N : ℕ} (h : k + j = N) (Φ : AnySimplex W → R)
    (c : TwistedChains X R N) :
    degreePart j (θ.totalCap N Φ c) =
      θ.cap h (fun σ ↦ Φ ⟨k, σ⟩) (restrictChain R W N c) := by
  rw [totalCap_apply, map_sum, Finset.sum_eq_single ⟨k, by omega⟩]
  · obtain rfl : j = N - k := by omega
    rw [degreePart_inclDegree]
  · intro i _ hi
    exact degreePart_inclDegree_of_ne
      (fun e ↦ hi (Fin.ext (by have := i.isLt; dsimp; omega))) _
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Capping with a cochain of one degree, among chains of all degrees. -/
lemma totalCap_extendDegree {N : ℕ} (h : k + j = N) (φ : SingularSimplex W k → R)
    (c : TwistedChains X R N) :
    θ.totalCap N (extendDegree k φ) c = inclDegree j (θ.cap h φ (restrictChain R W N c)) := by
  rw [totalCap_apply, Finset.sum_eq_single ⟨k, by omega⟩]
  · obtain rfl : j = N - k := by omega
    simp only [extendDegree_apply]
  · intro i _ hi
    rw [show (fun σ ↦ extendDegree k φ ⟨(i : ℕ), σ⟩) = (0 : SingularSimplex W i → R) from
      funext fun σ ↦ extendDegree_apply_of_ne φ fun e ↦ hi (Fin.ext e), map_zero,
      LinearMap.zero_apply, map_zero]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

@[simp]
lemma totalCap_zero (N : ℕ) : θ.totalCap (X := X) N (0 : AnySimplex W → R) = 0 := by
  have h := θ.totalCap_add (X := X) N 0 0
  rw [add_zero] at h
  refine LinearMap.ext fun c ↦ ?_
  exact left_eq_add.1 (LinearMap.congr_fun h c)

/-- The cocycles of `W` locally zero outside it. -/
def supportedCocycles (k : ℕ) : Submodule R (SingularSimplex W k → R) :=
  locallyZero R ⟨Subtype.val, continuous_subtype_val⟩ Wᶜ k ⊓
    LinearMap.ker (θ.inv.coboundary k)

/-- The coboundaries of cochains of `W` locally zero outside it. -/
def supportedCoboundaries : ∀ k, Submodule R (SingularSimplex W k → R)
  | 0 => ⊥
  | k + 1 =>
    (locallyZero R ⟨Subtype.val, continuous_subtype_val⟩ Wᶜ k).map (θ.inv.coboundary k)

/-- The cohomology of the cochains of `W` that are locally zero outside it, for the inverse
twist. -/
abbrev SupportedCohomology (k : ℕ) : Type :=
  θ.supportedCocycles k ⧸ (θ.supportedCoboundaries k).submoduleOf (θ.supportedCocycles k)

lemma coe_range_subset {U : Set X} {σ : SingularSimplex W k} :
    range ((⟨Subtype.val, continuous_subtype_val⟩ : C(W, X)).comp σ) ⊆ U ↔
      range σ ⊆ Subtype.val ⁻¹' U := by
  simp [range_subset_iff]

lemma extendDegree_mem_totalZero {C : Set X} {φ : SingularSimplex W k → R}
    (hφ : φ ∈ locallyZero R ⟨Subtype.val, continuous_subtype_val⟩ C k) :
    extendDegree k φ ∈ totalZero R W C := fun x hx ↦ by
  obtain ⟨U, hU, hU'⟩ := hφ x hx
  refine ⟨U, hU, fun ⟨m, σ⟩ hσ ↦ ?_⟩
  obtain rfl | h := eq_or_ne m k
  · rw [extendDegree_apply]; exact hU' σ (coe_range_subset.2 hσ)
  · exact extendDegree_apply_of_ne φ h

lemma component_mem_locallyZero {C : Set X} {Φ : AnySimplex W → R} (hΦ : Φ ∈ totalZero R W C) :
    (fun σ ↦ Φ ⟨k, σ⟩) ∈ locallyZero R ⟨Subtype.val, continuous_subtype_val⟩ C k := fun x hx ↦
  (hΦ x hx).imp fun _ hU ↦ ⟨hU.1, fun σ hσ ↦ hU.2 ⟨k, σ⟩ (coe_range_subset.1 hσ)⟩

lemma extendDegree_mem_coneCochains {φ : SingularSimplex W k → R}
    (hφ : φ ∈ θ.supportedCocycles k) : extendDegree k φ ∈ coneCochains R W :=
  ⟨extendDegree_mem_totalZero hφ.1, k, fun _ hp ↦ extendDegree_apply_of_ne φ hp.ne'⟩

lemma totalCoboundary_alternate_extendDegree {φ : SingularSimplex W k → R}
    (hφ : φ ∈ θ.supportedCocycles k) :
    θ.inv.totalCoboundary (alternate (extendDegree k φ)) = 0 := by
  rw [alternate_extendDegree, map_smul, totalCoboundary_extendDegree,
    LinearMap.mem_ker.1 hφ.2, map_zero, smul_zero]

variable (hW : IsOpen W) (hμ : (EdgeTwist.trivial X R).boundary n μ ∈ twistedWithin R B n)
include hW hμ

/-- Capping a supported cocycle with a late subdivision gives a relative cycle, and consecutive
ones differ by a relative boundary. -/
lemma eventually_cap_mem_relCycles (h : k + j = n + 1) {φ : SingularSimplex W k → R}
    (hφ : φ ∈ θ.supportedCocycles k) :
    ∀ᶠ r in atTop, θ.cap h φ (restrictChain R W (n + 1) (subdivisions μ r)) ∈
        relCycles θ.boundary (twistedWithin R Set.univ) (twistedWithin R (Subtype.val ⁻¹' B)) j ∧
      ∃ w, θ.cap h φ (restrictChain R W (n + 1) (subdivisions μ r)) -
          θ.cap h φ (restrictChain R W (n + 1) (subdivisions μ (r + 1))) - θ.boundary j w ∈
        twistedWithin R (Subtype.val ⁻¹' B) j := by
  filter_upwards [θ.eventually_totalBoundary_totalCap (μ := μ) hW
      (extendDegree_mem_totalZero hφ.1),
    θ.eventually_totalBoundary_totalCap (μ := μ) hW
      (alternate_mem_totalZero (extendDegree_mem_totalZero hφ.1))] with r hr hr'
  constructor
  · have h₁ := hr.1
    rw [totalCoboundary_alternate_extendDegree θ hφ, totalCap_zero, LinearMap.zero_apply, sub_zero,
      totalCap_extendDegree θ h] at h₁
    obtain _ | j := j
    · exact twistedWithin_univ (R := R).ge trivial
    · refine ⟨twistedWithin_univ (R := R).ge trivial, ?_⟩
      have h₂ := congrArg (degreePart (R := R) j) h₁
      rw [degreePart_totalBoundary, degreePart_inclDegree] at h₂
      show θ.boundary j _ ∈ twistedWithin R (Subtype.val ⁻¹' B) j
      rw [h₂]
      exact degreePart_mem_within (θ.totalCap_mem_within _ (boundary_subdivisions_mem hμ r))
  · have h₁ := congrArg (degreePart (R := R) j) hr'.2
    rw [alternate_alternate, totalCoboundary_extendDegree, LinearMap.mem_ker.1 hφ.2, map_zero,
      totalCap_zero, LinearMap.zero_apply, sub_zero, eq_sub_of_add_eq (boundary_stepHomotopy μ r),
      map_sub, map_sub, map_sub, map_sub, degreePart_totalBoundary, degreePart_totalCap θ h,
      degreePart_totalCap θ h] at h₁
    simp only [extendDegree_apply] at h₁
    refine ⟨degreePart (j + 1)
      (θ.totalCap (n + 2) (alternate (extendDegree k φ)) (stepHomotopy μ r)), ?_⟩
    rw [h₁, sub_sub_cancel]
    refine degreePart_mem_within (θ.totalCap_mem_within _ ?_)
    rw [← twistedSmall_const]
    exact homotopy_mem_small _ (by rw [twistedSmall_const]; exact boundary_subdivisions_mem hμ r)

omit hW hμ in
/-- The class of the late cap products: a value that eventually holds. -/
def IsCapClass (μ : TwistedChains X R (n + 1)) (B : Set X) (h : k + j = n + 1)
    (φ : θ.supportedCocycles k) (a : θ.PairHomology Set.univ (Subtype.val ⁻¹' B) j) : Prop :=
  ∀ᶠ r in atTop, ∃ hr, relClass θ.boundary (twistedWithin R Set.univ)
    (twistedWithin R (Subtype.val ⁻¹' B)) j
    ⟨θ.cap h φ.1 (restrictChain R W (n + 1) (subdivisions μ r)), hr⟩ = a

omit hW hμ in
lemma IsCapClass.unique {h : k + j = n + 1} {φ : θ.supportedCocycles k}
    {a b : θ.PairHomology Set.univ (Subtype.val ⁻¹' B) j} (ha : θ.IsCapClass μ B h φ a)
    (hb : θ.IsCapClass μ B h φ b) : a = b := by
  obtain ⟨r, ⟨_, ha⟩, _, hb⟩ := (ha.and hb).exists
  rw [← ha, ← hb]

lemma exists_isCapClass (h : k + j = n + 1) (φ : θ.supportedCocycles k) :
    ∃ a, θ.IsCapClass μ B h φ a := by
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 (θ.eventually_cap_mem_relCycles hW hμ h φ.2)
  refine ⟨relClass _ _ _ _ ⟨_, (hr₀ r₀ le_rfl).1⟩,
    eventually_atTop.2 ⟨r₀, fun r hr ↦ ⟨(hr₀ r hr).1, ?_⟩⟩⟩
  induction r, hr using Nat.le_induction with
  | base => rfl
  | succ r hr ih =>
    rw [← ih]
    refine (relClass_eq ?_).symm
    obtain ⟨w, hw⟩ := (hr₀ r hr).2
    exact ⟨w, twistedWithin_univ (R := R).ge trivial, hw⟩

/-- Capping with the relative cycle, on supported cocycles. -/
def capCocycle (h : k + j = n + 1) :
    θ.supportedCocycles k →ₗ[R] θ.PairHomology Set.univ (Subtype.val ⁻¹' B) j where
  toFun φ := (θ.exists_isCapClass hW hμ h φ).choose
  map_add' φ ψ := by
    refine (θ.exists_isCapClass hW hμ h (φ + ψ)).choose_spec.unique θ ?_
    filter_upwards [(θ.exists_isCapClass hW hμ h φ).choose_spec,
      (θ.exists_isCapClass hW hμ h ψ).choose_spec] with r ⟨h₁, ha⟩ ⟨h₂, hb⟩
    have e : θ.cap h (φ + ψ).1 (restrictChain R W (n + 1) (subdivisions μ r)) =
        θ.cap h φ.1 (restrictChain R W (n + 1) (subdivisions μ r)) +
          θ.cap h ψ.1 (restrictChain R W (n + 1) (subdivisions μ r)) := by simp
    refine ⟨e ▸ add_mem h₁ h₂, ?_⟩
    rw [← ha, ← hb, ← map_add]
    exact congrArg _ (Subtype.ext e)
  map_smul' a φ := by
    refine (θ.exists_isCapClass hW hμ h (a • φ)).choose_spec.unique θ ?_
    filter_upwards [(θ.exists_isCapClass hW hμ h φ).choose_spec] with r ⟨h₁, ha⟩
    have e : θ.cap h (a • φ).1 (restrictChain R W (n + 1) (subdivisions μ r)) =
        a • θ.cap h φ.1 (restrictChain R W (n + 1) (subdivisions μ r)) := by simp
    refine ⟨e ▸ Submodule.smul_mem _ a h₁, ?_⟩
    rw [← ha, RingHom.id_apply]
    exact (congrArg _ (Subtype.ext e)).trans
      ((relClass θ.boundary _ _ j).map_smul a ⟨_, h₁⟩)

lemma capCocycle_spec (h : k + j = n + 1) (φ : θ.supportedCocycles k) :
    θ.IsCapClass μ B h φ (θ.capCocycle hW hμ h φ) :=
  (θ.exists_isCapClass hW hμ h φ).choose_spec

lemma supportedCoboundaries_le_ker (h : k + j = n + 1) :
    (θ.supportedCoboundaries k).submoduleOf (θ.supportedCocycles k) ≤
      LinearMap.ker (θ.capCocycle hW hμ h) := by
  rintro ⟨φ, hφ⟩ hmem
  obtain _ | k := k
  · obtain rfl : φ = 0 := hmem
    exact map_zero (θ.capCocycle hW hμ h)
  obtain ⟨ψ, hψ, hψφ⟩ := hmem
  obtain rfl : θ.inv.coboundary k ψ = φ := hψφ
  rw [LinearMap.mem_ker]
  refine (θ.capCocycle_spec hW hμ h _).unique θ ?_
  filter_upwards [θ.capCocycle_spec hW hμ h ⟨_, hφ⟩,
    θ.eventually_totalBoundary_totalCap (μ := μ) hW
      (alternate_mem_totalZero (extendDegree_mem_totalZero hψ))] with r ⟨h₁, _⟩ hr
  refine ⟨h₁, relClass_eq_zero.2 ⟨-degreePart (j + 1)
    (θ.totalCap (n + 1) (alternate (extendDegree k ψ)) (subdivisions μ r)),
    twistedWithin_univ (R := R).ge trivial, ?_⟩⟩
  have h₂ := congrArg (degreePart (R := R) j) hr.1
  rw [alternate_alternate, totalCoboundary_extendDegree, degreePart_totalBoundary, map_sub,
    degreePart_totalCap θ h] at h₂
  simp only [extendDegree_apply] at h₂
  rw [map_neg, sub_neg_eq_add, h₂, add_sub_cancel]
  exact degreePart_mem_within (θ.totalCap_mem_within _ (boundary_subdivisions_mem hμ r))

/-- Capping with the relative cycle. -/
def capHomology (h : k + j = n + 1) :
    θ.SupportedCohomology k →ₗ[R] θ.PairHomology Set.univ (Subtype.val ⁻¹' B) j :=
  Submodule.liftQ _ (θ.capCocycle hW hμ h) (θ.supportedCoboundaries_le_ker hW hμ h)

omit hW hμ in
/-- A supported cochain whose coboundary is locally zero everywhere agrees, up to a cochain
locally zero everywhere, with a cocycle. -/
lemma exists_supportedCocycle_sub_mem {φ : SingularSimplex W k → R}
    (hφ : φ ∈ locallyZero R ⟨Subtype.val, continuous_subtype_val⟩ Wᶜ k)
    (hd : θ.inv.coboundary k φ ∈
      locallyZero R ⟨Subtype.val, continuous_subtype_val⟩ Set.univ (k + 1)) :
    ∃ ψ ∈ θ.supportedCocycles k,
      φ - ψ ∈ locallyZero R ⟨Subtype.val, continuous_subtype_val⟩ Set.univ k := by
  choose U hU hU' using fun x ↦ hd x (mem_univ x)
  obtain ⟨ψ, hψd, hψ⟩ := θ.inv.exists_cocycle_eq_on_small (φ := φ)
    (U := fun x : X ↦ Subtype.val ⁻¹' interior (U x))
    (fun x ↦ isOpen_interior.preimage continuous_subtype_val)
    (fun y ↦ ⟨y.1, mem_interior_iff_mem_nhds.2 (hU y.1)⟩)
    (by rintro σ ⟨x, hx⟩; exact hU' x σ ((coe_range_subset.2 hx).trans interior_subset))
  have hloc : φ - ψ ∈ locallyZero R ⟨Subtype.val, continuous_subtype_val⟩ Set.univ k := fun x _ ↦
    ⟨interior (U x), interior_mem_nhds.2 (hU x), fun σ hσ ↦ by
      rw [Pi.sub_apply, hψ σ ⟨x, coe_range_subset.1 hσ⟩, sub_self]⟩
  exact ⟨ψ, ⟨by simpa using sub_mem hφ (locallyZero_anti (subset_univ _) hloc), hψd⟩, hloc⟩

omit hW hμ in
/-- A cocycle differing from a supported coboundary by a cochain locally zero everywhere is a
supported coboundary. -/
lemma mem_supportedCoboundaries_of_sub_mem {φ : SingularSimplex W k → R}
    (hφ : φ ∈ θ.supportedCocycles k)
    (h : ∃ χ ∈ θ.supportedCoboundaries k,
      φ - χ ∈ locallyZero R ⟨Subtype.val, continuous_subtype_val⟩ Set.univ k) :
    φ ∈ θ.supportedCoboundaries k := by
  obtain ⟨χ, hχ, hloc⟩ := h
  obtain _ | k := k
  · obtain rfl : χ = 0 := hχ
    refine funext fun σ ↦ ?_
    obtain ⟨U, hU, hU'⟩ := hloc (σ (simplexVertex 0) : W) (mem_univ _)
    rw [sub_zero] at hU'
    refine hU' σ ?_
    rintro _ ⟨t, rfl⟩
    obtain rfl : t = simplexVertex 0 := by
      refine Subtype.ext (funext fun i ↦ ?_)
      fin_cases i
      simpa [simplexVertex] using t.2.2
    exact mem_of_mem_nhds hU
  · obtain ⟨ψ, hψ, rfl⟩ := hχ
    choose U hU hU' using fun x ↦ hloc x (mem_univ x)
    obtain ⟨ξ, hξ, hξd⟩ := θ.inv.exists_small_coboundary_eq
      (φ := φ - θ.inv.coboundary k ψ) (U := fun x : X ↦ Subtype.val ⁻¹' interior (U x))
      (fun x ↦ isOpen_interior.preimage continuous_subtype_val)
      (fun y ↦ ⟨y.1, mem_interior_iff_mem_nhds.2 (hU y.1)⟩)
      (by rw [map_sub, coboundary_coboundary, LinearMap.mem_ker.1 hφ.2, sub_zero])
      (by rintro σ ⟨x, hx⟩; exact hU' x σ ((coe_range_subset.2 hx).trans interior_subset))
    refine ⟨ψ + ξ, add_mem hψ fun x _ ↦ ⟨interior (U x), interior_mem_nhds.2 (hU x),
      fun σ hσ ↦ hξ σ ⟨x, coe_range_subset.1 hσ⟩⟩, ?_⟩
    rw [map_add, hξd, add_sub_cancel]

/-- Duality: capping is bijective when the cone is acyclic on the whole space. -/
theorem capHomology_bijective [T2Space X] [CompactSpace X]
    (hac : (θ.capTheory μ hW hμ).IsAcyclicOn Set.univ) (h : k + j = n + 1) :
    Function.Bijective (θ.capHomology hW hμ h) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨φ, hφ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Submodule.Quotient.mk_eq_zero]
    replace hx : θ.capCocycle hW hμ h ⟨φ, hφ⟩ = 0 := hx
    show φ ∈ θ.supportedCoboundaries k
    have hΦ := extendDegree_mem_coneCochains θ hφ
    obtain ⟨r₀, hr₀⟩ := θ.eventually_coneDefect_mem (c := (0, 0)) hW hμ isClosed_univ hΦ
      (by rw [totalCoboundary_alternate_extendDegree θ hφ]; simp)
    obtain ⟨r, hr, hr₁, hr₂⟩ :=
      ((eventually_ge_atTop r₀).and (θ.capCocycle_spec hW hμ h ⟨φ, hφ⟩)).exists
    rw [hx, relClass_eq_zero] at hr₂
    obtain ⟨w, -, hw⟩ := hr₂
    obtain ⟨z, hz⟩ := θ.exists_coneSeq_eq (μ := μ) (extendDegree k φ) (-inclDegree (j + 1) w) r
    have hzero : ∀ s, θ.coneSeq μ ((0, 0) : (AnySimplex W → R) × TotalChains W R) s = 0 :=
      fun s ↦ by simp [coneSeq]
    have hdef : ∀ s, θ.coneDefect μ (0, 0) (extendDegree k φ, z) s =
        -(θ.totalBoundary (θ.coneSeq μ (extendDegree k φ, z) s) +
          θ.totalCap (n + 1) (extendDegree k φ) (subdivisions μ s)) := fun s ↦ by
      simp only [coneDefect, hzero, zero_sub]
      abel
    have hbase : θ.coneDefect μ (0, 0) (extendDegree k φ, z) r ∈ offChains R W B Set.univ := by
      rw [hdef, hz, map_neg, totalBoundary_inclDegree_succ, totalCap_extendDegree θ h, ← map_neg,
        ← map_add, offChains_univ, neg_mem_iff, neg_add_eq_sub]
      exact inclDegree_mem_within hw
    obtain ⟨d, hd, hdN, -⟩ := hac (extendDegree k φ, z) ⟨hΦ,
      by rw [totalCoboundary_alternate_extendDegree θ hφ]; exact zero_mem _,
      eventually_atTop.2 ⟨r, fun s hs ↦ neg_mem_iff.1
        (hdef s ▸ hr₀ z Set.univ subset_rfl r hr s hs hbase)⟩⟩
    refine θ.mem_supportedCoboundaries_of_sub_mem hφ ?_
    obtain _ | k := k
    · refine ⟨0, zero_mem _, ?_⟩
      have := component_mem_locallyZero (k := 0) hdN
      simpa only [Pi.sub_apply, extendDegree_apply, totalCoboundary_zero, sub_zero] using this
    · refine ⟨_, ⟨_, component_mem_locallyZero (k := k) (alternate_mem_totalZero hd.1), rfl⟩, ?_⟩
      have := component_mem_locallyZero (k := k + 1) hdN
      simp only [Pi.sub_apply, extendDegree_apply, totalCoboundary_succ] at this
      exact this
  · intro a
    obtain ⟨⟨z, hz⟩, rfl⟩ := relClass_surjective a
    have hzero : ∀ s, θ.coneSeq μ ((0, inclDegree j z) : (AnySimplex W → R) × TotalChains W R) s =
        inclDegree j z := fun s ↦ by simp [coneSeq]
    obtain ⟨d, hd, hdN, hdS⟩ := hac (0, inclDegree j z) ⟨zero_mem _,
      by simp, .of_forall fun s ↦ by
        rw [hzero, totalCap_zero, LinearMap.zero_apply, add_zero, offChains_univ]
        obtain _ | j := j
        · rw [totalBoundary_inclDegree_zero]; exact zero_mem _
        · rw [totalBoundary_inclDegree_succ]
          exact inclDegree_mem_within hz.2⟩
    have hd' : θ.inv.coboundary k (fun σ ↦ d.1 ⟨k, σ⟩) ∈
        locallyZero R ⟨Subtype.val, continuous_subtype_val⟩ Set.univ (k + 1) := by
      have := component_mem_locallyZero (k := k + 1) (alternate_mem_totalZero hdN)
      rw [zero_sub, map_neg, alternate_totalCoboundary, neg_neg, alternate_alternate] at this
      simpa only [totalCoboundary_succ] using this
    obtain ⟨ψ, hψ, hψd⟩ := θ.exists_supportedCocycle_sub_mem
      (component_mem_locallyZero (k := k) hd.1) hd'
    refine ⟨Submodule.Quotient.mk ⟨ψ, hψ⟩, ?_⟩
    show θ.capCocycle hW hμ h ⟨ψ, hψ⟩ = _
    refine (θ.capCocycle_spec hW hμ h _).unique θ ?_
    filter_upwards [θ.capCocycle_spec hW hμ h ⟨ψ, hψ⟩, hdS,
      θ.eventually_totalCap_mem_offChains (μ := μ) (B := B) isClosed_univ
        (extendDegree_mem_totalZero (k := k) hψd)] with r ⟨h₁, _⟩ hr hcap
    refine ⟨h₁, (relClass_eq ?_).symm⟩
    refine ⟨degreePart (j + 1) (θ.coneSeq μ d r), twistedWithin_univ (R := R).ge trivial, ?_⟩
    rw [offChains_univ] at hr hcap
    have h₂ := degreePart_mem_within (j := j) (add_mem hr hcap.1)
    rw [coneDefect, hzero, map_add, map_sub, map_sub, degreePart_inclDegree,
      degreePart_totalBoundary, degreePart_totalCap θ h, degreePart_totalCap θ h] at h₂
    simp only [extendDegree_apply] at h₂
    rw [map_sub, LinearMap.sub_apply] at h₂
    convert h₂ using 1
    abel

end EdgeTwist

end Canon
