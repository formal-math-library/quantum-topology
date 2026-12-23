import Canon.Other.Proofs.Lemmas.Topology.CompactVanishing
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.TwistedCap

/-!
# Germs of singular cochains

For a continuous map `f : Y → X`, a function of the simplices of `Y` is locally zero on a set `K`
of `X` if every point of `K` has a neighbourhood such that it vanishes on the simplices which `f`
sends into it. The germs at `K` are the cochains modulo the locally zero ones. They have exact
Mayer–Vietoris sequences on compact sets, are continuous, and at the whole space they compute
twisted cohomology, as a cocycle vanishing on small simplices is the coboundary of a cochain doing
so.

## Main results

* `Canon.exists_add_of_mem_locallyZero_inter`
* `Canon.EdgeTwist.exists_small_coboundary_eq`
* `Canon.germTheory`
-/

noncomputable section

open Finsupp Set Filter Topology

namespace Canon

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {R : Type} [CommRing R] {k : ℕ}

/-- The cochains that vanish on the simplices near each point of a set, measured along a map. -/
def locallyZero (R : Type) [CommRing R] (f : C(Y, X)) (K : Set X) (k : ℕ) :
    Submodule R (SingularSimplex Y k → R) where
  carrier := {φ | ∀ x ∈ K, ∃ U ∈ 𝓝 x, ∀ σ : SingularSimplex Y k, range (f.comp σ) ⊆ U → φ σ = 0}
  zero_mem' := fun _ _ ↦ ⟨univ, univ_mem, fun _ _ ↦ rfl⟩
  add_mem' := fun {φ ψ} hφ hψ x hx ↦ by
    obtain ⟨U, hU, hU'⟩ := hφ x hx
    obtain ⟨V, hV, hV'⟩ := hψ x hx
    refine ⟨U ∩ V, inter_mem hU hV, fun σ hσ ↦ ?_⟩
    rw [Pi.add_apply, hU' σ (hσ.trans inter_subset_left), hV' σ (hσ.trans inter_subset_right),
      add_zero]
  smul_mem' := fun a φ hφ x hx ↦ by
    obtain ⟨U, hU, hU'⟩ := hφ x hx
    exact ⟨U, hU, fun σ hσ ↦ by rw [Pi.smul_apply, hU' σ hσ, smul_zero]⟩

variable {f : C(Y, X)} {K L : Set X} {φ : SingularSimplex Y k → R}

lemma locallyZero_anti (h : K ⊆ L) : locallyZero R f L k ≤ locallyZero R f K k :=
  fun _ hφ x hx ↦ hφ x (h hx)

/-- Being locally zero on two sets is being locally zero on their union. -/
lemma locallyZero_union :
    locallyZero R f (K ∪ L) k = locallyZero R f K k ⊓ locallyZero R f L k :=
  le_antisymm (le_inf (locallyZero_anti subset_union_left) (locallyZero_anti subset_union_right))
    fun _ hφ x hx ↦ hx.elim (hφ.1 x) (hφ.2 x)

lemma locallyZero_empty : locallyZero R f ∅ k = ⊤ :=
  eq_top_iff.2 fun _ _ _ hx ↦ hx.elim

/-- A cochain locally zero on a set is so on an open neighbourhood of it. -/
lemma exists_isOpen_mem_locallyZero (hφ : φ ∈ locallyZero R f K k) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ φ ∈ locallyZero R f U k := by
  refine ⟨⋃₀ {U | IsOpen U ∧ ∀ σ : SingularSimplex Y k, range (f.comp σ) ⊆ U → φ σ = 0},
    isOpen_sUnion fun U hU ↦ hU.1, fun x hx ↦ ?_, ?_⟩
  · obtain ⟨U, hU, hU'⟩ := hφ x hx
    exact ⟨interior U, ⟨isOpen_interior, fun σ hσ ↦ hU' σ (hσ.trans interior_subset)⟩,
      mem_interior_iff_mem_nhds.2 hU⟩
  · rintro x ⟨U, hU, hx⟩
    exact ⟨U, hU.1.mem_nhds hx, hU.2⟩

/-- The twisted coboundary of a locally zero cochain is locally zero. -/
lemma coboundary_mem_locallyZero (θ : EdgeTwist Y R) (hφ : φ ∈ locallyZero R f K k) :
    θ.coboundary k φ ∈ locallyZero R f K (k + 1) := fun x hx ↦ by
  obtain ⟨U, hU, hU'⟩ := hφ x hx
  refine ⟨U, hU, fun σ hσ ↦ ?_⟩
  rw [EdgeTwist.coboundary_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [hU' (σ.face i), mul_zero]
  rintro _ ⟨t, rfl⟩
  exact hσ ⟨_, rfl⟩

open scoped Classical in
/-- A cochain locally zero on the intersection of two compact sets is the sum of one locally zero
on the first and one locally zero on the second, both zero wherever it is zero. -/
theorem exists_add_of_mem_locallyZero_inter [T2Space X] (hK : IsCompact K) (hL : IsCompact L)
    (hφ : φ ∈ locallyZero R f (K ∩ L) k) :
    ∃ φ₁ φ₂, φ₁ ∈ locallyZero R f K k ∧ φ₂ ∈ locallyZero R f L k ∧ φ₁ + φ₂ = φ ∧
      (∀ σ, φ σ = 0 → φ₁ σ = 0) ∧ ∀ σ, φ σ = 0 → φ₂ σ = 0 := by
  obtain ⟨U, hUo, hKU, hU⟩ := exists_isOpen_mem_locallyZero hφ
  obtain ⟨V₁, V₂, hV₁, hV₂, hKV, hLV, hdisj⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hK.diff hUo) (hL.diff hUo)
      (disjoint_left.2 fun x hx hx' ↦ hx.2 (hKU ⟨hx.1, hx'.1⟩))
  refine ⟨fun σ ↦ if range (f.comp σ) ⊆ V₁ then 0 else φ σ,
    fun σ ↦ if range (f.comp σ) ⊆ V₁ then φ σ else 0, fun x hx ↦ ?_, fun x hx ↦ ?_,
    funext fun σ ↦ by simp only [Pi.add_apply]; split_ifs <;> simp,
    fun σ h ↦ by simp [h], fun σ h ↦ by simp [h]⟩
  · by_cases hxU : x ∈ U
    · obtain ⟨W, hW, hW'⟩ := hU x hxU
      exact ⟨W, hW, fun σ hσ ↦ by simp [hW' σ hσ]⟩
    · exact ⟨V₁, hV₁.mem_nhds (hKV ⟨hx, hxU⟩), fun σ hσ ↦ if_pos hσ⟩
  · by_cases hxU : x ∈ U
    · obtain ⟨W, hW, hW'⟩ := hU x hxU
      exact ⟨W, hW, fun σ hσ ↦ by simp [hW' σ hσ]⟩
    · refine ⟨V₂, hV₂.mem_nhds (hLV ⟨hx, hxU⟩), fun σ hσ ↦ if_neg fun h ↦ ?_⟩
      exact disjoint_left.1 hdisj (h ⟨simplexVertex 0, rfl⟩) (hσ ⟨simplexVertex 0, rfl⟩)

/-- A cochain pulled back along a map is locally zero where it was. -/
lemma comp_mem_locallyZero {f' : C(Z, X)} (g : C(Z, Y)) (h : f.comp g = f')
    (hφ : φ ∈ locallyZero R f K k) :
    (fun σ : SingularSimplex Z k ↦ φ (g.comp σ)) ∈ locallyZero R f' K k := fun x hx ↦ by
  subst h
  obtain ⟨U, hU, hU'⟩ := hφ x hx
  exact ⟨U, hU, fun σ hσ ↦ hU' (g.comp σ) hσ⟩

namespace EdgeTwist

variable (θ : EdgeTwist Y R)

/-- The coboundary commutes with pulling back. -/
lemma coboundary_comap (g : C(Z, Y)) (φ : SingularSimplex Y k → R) :
    (θ.comap g).coboundary k (fun σ ↦ φ (g.comp σ)) = fun σ ↦ θ.coboundary k φ (g.comp σ) :=
  funext fun σ ↦ by
    simp only [coboundary_apply]
    rfl

variable {ι : Type*} {U : ι → Set Y}

lemma linearCombination_eq_zero_of_mem_small
    (hφ : ∀ σ : SingularSimplex Y k, (∃ i, range σ ⊆ U i) → φ σ = 0)
    {c : TwistedChains Y R k} (hc : c ∈ twistedSmall R U k) : linearCombination R φ c = 0 := by
  rw [linearCombination_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun σ hσ ↦ by simp [hφ σ (hc hσ)]

/-- The small chains theorem for cochains: a cocycle vanishing on the small simplices of an open
cover is the coboundary of a cochain vanishing on them. -/
theorem exists_small_coboundary_eq (hU : ∀ i, IsOpen (U i)) (hcover : ∀ y, ∃ i, y ∈ U i)
    {φ : SingularSimplex Y (k + 1) → R} (hd : θ.coboundary (k + 1) φ = 0)
    (hφ : ∀ σ : SingularSimplex Y (k + 1), (∃ i, range σ ⊆ U i) → φ σ = 0) :
    ∃ ψ : SingularSimplex Y k → R, (∀ σ : SingularSimplex Y k, (∃ i, range σ ⊆ U i) → ψ σ = 0) ∧
      θ.coboundary k ψ = φ := by
  have hev : ∀ σ : SingularSimplex Y k, ∃ m, ∀ r ≥ m,
      (θ.subdivide k ^ r) (single σ 1) ∈ twistedSmall R U k := fun σ ↦
    eventually_atTop.1 (θ.eventually_iterate_subdivide_mem hU hcover _)
  choose m hm using hev
  refine ⟨fun σ ↦ linearCombination R φ (θ.iterateHomotopy k (m σ) (single σ 1)), fun σ hσ ↦
    linearCombination_eq_zero_of_mem_small hφ
      (θ.iterateHomotopy_mem_small _ (single_mem_supported R 1 hσ)), funext fun σ ↦ ?_⟩
  obtain ⟨r, hr, hrm⟩ := ((θ.eventually_iterate_subdivide_mem hU hcover (single σ 1)).and
    (eventually_ge_atTop (Finset.univ.sup fun i ↦ m (σ.face i)))).exists
  have hface : ∀ i, linearCombination R φ (θ.iterateHomotopy k (m (σ.face i)) (single (σ.face i) 1))
      = linearCombination R φ (θ.iterateHomotopy k r (single (σ.face i) 1)) := fun i ↦ by
    have hmr : m (σ.face i) ≤ r :=
      (Finset.le_sup (f := fun i ↦ m (σ.face i)) (Finset.mem_univ i)).trans hrm
    simp only [iterateHomotopy, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
    refine Finset.sum_subset (Finset.range_subset_range.2 hmr) fun j _ hj ↦ ?_
    exact linearCombination_eq_zero_of_mem_small hφ (θ.homotopy_mem_small
      (hm _ j (not_lt.1 fun h ↦ hj (Finset.mem_range.2 h))))
  have key := congrArg (linearCombination R φ) (θ.boundary_iterateHomotopy r (single σ 1))
  rw [map_add, map_sub, linearCombination_boundary, hd, linearCombination_single, one_smul,
    linearCombination_eq_zero_of_mem_small hφ hr, sub_zero] at key
  simp only [linearCombination_apply (R := R) (v := (0 : SingularSimplex Y (k + 2) → R)),
    Pi.zero_apply, smul_zero, Finsupp.sum_fun_zero, zero_add] at key
  rw [← key, coboundary_apply]
  simp only [boundary, linearCombination_single, one_smul, map_sum, map_smul, hface, smul_eq_mul]

/-- A cochain whose coboundary vanishes on small simplices agrees on them with a cocycle. -/
theorem exists_cocycle_eq_on_small (hU : ∀ i, IsOpen (U i)) (hcover : ∀ y, ∃ i, y ∈ U i)
    (hd : ∀ σ : SingularSimplex Y (k + 1), (∃ i, range σ ⊆ U i) → θ.coboundary k φ σ = 0) :
    ∃ ψ : SingularSimplex Y k → R, θ.coboundary k ψ = 0 ∧
      ∀ σ : SingularSimplex Y k, (∃ i, range σ ⊆ U i) → ψ σ = φ σ := by
  obtain ⟨χ, hχ, hχd⟩ := θ.exists_small_coboundary_eq hU hcover (θ.coboundary_coboundary φ) hd
  exact ⟨φ - χ, by rw [map_sub, hχd, sub_self], fun σ hσ ↦ by simp [hχ σ hσ]⟩

end EdgeTwist

/-- Where the cover of `exists_small_coboundary_eq` comes from: if a cochain is locally zero on a
set containing the image of `f`, it vanishes on the small simplices of some open cover. -/
lemma exists_cover_of_mem_locallyZero (h : ∀ y, f y ∈ K) (hφ : φ ∈ locallyZero R f K k) :
    ∃ U : K → Set Y, (∀ x, IsOpen (U x)) ∧ (∀ y, ∃ x, y ∈ U x) ∧
      (∀ σ : SingularSimplex Y k, (∃ x, range σ ⊆ U x) → φ σ = 0) ∧
      ∀ {l} {ψ : SingularSimplex Y l → R},
        (∀ σ : SingularSimplex Y l, (∃ x, range σ ⊆ U x) → ψ σ = 0) → ψ ∈ locallyZero R f K l := by
  choose V hV hV' using fun x : K ↦ hφ x.1 x.2
  refine ⟨fun x ↦ f ⁻¹' interior (V x), fun x ↦ isOpen_interior.preimage f.continuous,
    fun y ↦ ⟨⟨f y, h y⟩, mem_interior_iff_mem_nhds.2 (hV ⟨f y, h y⟩)⟩, fun σ hσ ↦ ?_,
    fun {l ψ} hψ x hx ↦ ⟨interior (V ⟨x, hx⟩), interior_mem_nhds.2 (hV ⟨x, hx⟩),
      fun σ hσ ↦ hψ σ ⟨⟨x, hx⟩, ?_⟩⟩⟩
  · obtain ⟨x, hx⟩ := hσ
    refine hV' x σ ?_
    rintro _ ⟨t, rfl⟩
    exact interior_subset (show f (σ t) ∈ interior (V x) from hx ⟨t, rfl⟩)
  · rintro _ ⟨t, rfl⟩
    exact hσ ⟨t, rfl⟩

namespace EdgeTwist

variable (θ : EdgeTwist Y R)

/-- If the coboundary of a cochain is locally zero on a set containing the image of `f`, the
cochain differs from a cocycle by a cochain that is locally zero there. -/
theorem exists_cocycle_sub_mem_locallyZero (h : ∀ y, f y ∈ K)
    (hd : θ.coboundary k φ ∈ locallyZero R f K (k + 1)) :
    ∃ ψ, θ.coboundary k ψ = 0 ∧ φ - ψ ∈ locallyZero R f K k := by
  obtain ⟨U, hUo, hcov, hz, hmem⟩ := exists_cover_of_mem_locallyZero h hd
  obtain ⟨ψ, hψ, heq⟩ := θ.exists_cocycle_eq_on_small hUo hcov hz
  exact ⟨ψ, hψ, hmem fun σ hσ ↦ by rw [Pi.sub_apply, heq σ hσ, sub_self]⟩

/-- A cocycle that is locally zero on a set containing the image of `f` is the coboundary of a
cochain that is locally zero there. -/
theorem exists_locallyZero_coboundary_eq (h : ∀ y, f y ∈ K)
    {φ : SingularSimplex Y (k + 1) → R} (hφ : φ ∈ locallyZero R f K (k + 1))
    (hd : θ.coboundary (k + 1) φ = 0) :
    ∃ ψ ∈ locallyZero R f K k, θ.coboundary k ψ = φ := by
  obtain ⟨U, hUo, hcov, hz, hmem⟩ := exists_cover_of_mem_locallyZero h hφ
  obtain ⟨ψ, hψ, heq⟩ := θ.exists_small_coboundary_eq hUo hcov hd hz
  exact ⟨ψ, hmem hψ, heq⟩

end EdgeTwist

/-- A zero-cochain locally zero on a set containing the image of `f` vanishes. -/
lemma eq_zero_of_mem_locallyZero (h : ∀ y, f y ∈ K) {φ : SingularSimplex Y 0 → R}
    (hφ : φ ∈ locallyZero R f K 0) : φ = 0 := funext fun σ ↦ by
  obtain ⟨U, hU, hU'⟩ := hφ _ (h (σ (simplexVertex 0)))
  refine hU' σ ?_
  rintro _ ⟨t, rfl⟩
  obtain rfl : t = simplexVertex 0 := Subtype.ext (funext fun j ↦ by
    fin_cases j; simpa [simplexVertex] using t.2.2)
  exact mem_of_mem_nhds hU

section Theory

/-- A family of submodules of cochains stable under the coboundary and under setting values to
zero. -/
structure IsCochainSystem (θ : EdgeTwist Y R)
    (A : ∀ k, Submodule R (SingularSimplex Y k → R)) : Prop where
  coboundary_mem : ∀ ⦃k φ⦄, φ ∈ A k → θ.coboundary k φ ∈ A (k + 1)
  of_le : ∀ ⦃k φ ψ⦄, (∀ σ, φ σ = 0 → ψ σ = 0) → φ ∈ A k → ψ ∈ A k

/-- The cochains vanishing on the simplices in a subset. -/
def zeroWithin (R : Type) [CommRing R] (S : Set Y) (k : ℕ) :
    Submodule R (SingularSimplex Y k → R) where
  carrier := {φ | ∀ σ : SingularSimplex Y k, range σ ⊆ S → φ σ = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := fun hφ hψ σ hσ ↦ by rw [Pi.add_apply, hφ σ hσ, hψ σ hσ, add_zero]
  smul_mem' := fun a φ hφ σ hσ ↦ by rw [Pi.smul_apply, hφ σ hσ, smul_zero]

lemma zeroWithin_empty : zeroWithin R (∅ : Set Y) k = ⊤ :=
  eq_top_iff.2 fun _ _ _ hσ ↦ absurd (hσ ⟨simplexVertex 0, rfl⟩) (notMem_empty _)

/-- The cochains vanishing on the simplices in a subset form a system. -/
lemma isCochainSystem_zeroWithin (θ : EdgeTwist Y R) (S : Set Y) :
    IsCochainSystem θ (zeroWithin R S) where
  coboundary_mem k φ hφ σ hσ := by
    rw [EdgeTwist.coboundary_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [hφ _ ((range_comp_subset_range _ σ).trans hσ), mul_zero]
  of_le _ _ _ h hφ σ hσ := h σ (hφ σ hσ)

variable (θ : EdgeTwist Y R) (f) (A : ∀ k, Submodule R (SingularSimplex Y k → R))

/-- A cochain is null among the germs at `K` of the cochains in `A`. -/
def IsGermNull (K : Set X) : ∀ k, (SingularSimplex Y k → R) → Prop
  | 0, φ => φ ∈ locallyZero R f K 0
  | k + 1, φ => ∃ ψ ∈ A k, φ - θ.coboundary k ψ ∈ locallyZero R f K (k + 1)

/-- In degree `k` the germs at `K` of the cochains in `A` have no cohomology. -/
def IsGermAcyclic (K : Set X) (k : ℕ) : Prop :=
  ∀ φ ∈ A k, θ.coboundary k φ ∈ locallyZero R f K (k + 1) →
    IsGermNull f θ A K k φ

/-- The condition on intersections for gluing null germs in degree `k`. -/
def IsGermAcyclicBelow (L : Set X) : ℕ → Prop
  | 0 => True
  | k + 1 => IsGermAcyclic f θ A L k

variable {f θ A}

lemma IsGermNull.mono (h : K ⊆ L) {φ : SingularSimplex Y k → R}
    (hφ : IsGermNull f θ A L k φ) : IsGermNull f θ A K k φ := by
  cases k with
  | zero => exact locallyZero_anti h hφ
  | succ k => exact hφ.imp fun ψ hψ ↦ ⟨hψ.1, locallyZero_anti h hψ.2⟩

lemma exists_isOpen_isGermNull {φ : SingularSimplex Y k → R} (hφ : IsGermNull f θ A K k φ) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ IsGermNull f θ A U k φ := by
  cases k with
  | zero => exact exists_isOpen_mem_locallyZero hφ
  | succ k =>
    obtain ⟨ψ, hψD, hψ⟩ := hφ
    exact (exists_isOpen_mem_locallyZero hψ).imp fun U hU ↦ ⟨hU.1, hU.2.1, ψ, hψD, hU.2.2⟩

/-- The Mayer–Vietoris step for germs. -/
lemma IsGermNull.union [T2Space X] (hA : IsCochainSystem θ A) (hK : IsCompact K) (hL : IsCompact L)
    {φ : SingularSimplex Y k → R} (h₁ : IsGermNull f θ A K k φ) (h₂ : IsGermNull f θ A L k φ)
    (hlow : IsGermAcyclicBelow f θ A (K ∩ L) k) : IsGermNull f θ A (K ∪ L) k φ := by
  cases k with
  | zero => exact (SetLike.ext_iff.1 locallyZero_union φ).2 ⟨h₁, h₂⟩
  | succ k =>
    obtain ⟨a, haD, ha⟩ := h₁
    obtain ⟨b, hbD, hb⟩ := h₂
    have hab : θ.coboundary k (a - b) ∈ locallyZero R f (K ∩ L) (k + 1) := by
      rw [map_sub, show θ.coboundary k a - θ.coboundary k b =
        (φ - θ.coboundary k b) - (φ - θ.coboundary k a) by abel]
      exact sub_mem (locallyZero_anti inter_subset_right hb) (locallyZero_anti inter_subset_left ha)
    obtain ⟨e, heD, he, hmem⟩ : ∃ e : SingularSimplex Y k → R, e ∈ A k ∧
        θ.coboundary k e = 0 ∧ a - b - e ∈ locallyZero R f (K ∩ L) k := by
      cases k with
      | zero => exact ⟨0, zero_mem _, map_zero _, by
          rw [sub_zero]
          exact hlow _ (sub_mem haD hbD) hab⟩
      | succ k =>
        obtain ⟨c, hcD, hc⟩ := hlow _ (sub_mem haD hbD) hab
        exact ⟨θ.coboundary k c, hA.coboundary_mem hcD, θ.coboundary_coboundary c, hc⟩
    obtain ⟨n₁, n₂, hn₁, hn₂, hsum, hz₁, -⟩ := exists_add_of_mem_locallyZero_inter hK hL hmem
    refine ⟨a - e - n₁,
      sub_mem (sub_mem haD heD) (hA.of_le hz₁ (sub_mem (sub_mem haD hbD) heD)), ?_⟩
    rw [locallyZero_union]
    refine ⟨?_, ?_⟩
    · rw [map_sub, map_sub, he, sub_zero, sub_sub_eq_add_sub, add_sub_right_comm]
      exact add_mem ha (coboundary_mem_locallyZero θ hn₁)
    · rw [show a - e - n₁ = b + n₂ by rw [sub_eq_iff_eq_add, add_assoc, add_comm n₂, hsum]; abel,
        map_add, ← sub_sub]
      exact sub_mem hb (coboundary_mem_locallyZero θ hn₂)

variable (f θ A) in
/-- The local theory of germs in degree `k`, with acyclicity one degree below as the condition on
intersections. -/
def germTheory [T2Space X] (hA : IsCochainSystem θ A) (k : ℕ) : VanishingTheory.{0, 0} X where
  Cls := A k
  IsCycle K φ := θ.coboundary k φ.1 ∈ locallyZero R f K (k + 1)
  IsNull K φ := IsGermNull f θ A K k φ.1
  Lower L := IsGermAcyclicBelow f θ A L k
  isCycle_mono _ _ _ h hφ := locallyZero_anti h hφ
  isNull_mono _ _ _ h hφ := hφ.mono h
  isNull_empty φ := by
    cases k with
    | zero => show φ.1 ∈ locallyZero R f ∅ 0; rw [locallyZero_empty]; trivial
    | succ k => exact ⟨0, zero_mem _, by rw [locallyZero_empty]; trivial⟩
  isNull_nhds _ φ _ hφ := (exists_isOpen_isGermNull hφ).imp fun U hU ↦
    ⟨hU.1, hU.2.1, fun L _ hLU _ ↦ hU.2.2.mono hLU⟩
  isNull_union _ _ _ hK hL _ h₁ h₂ hlow := h₁.union hA hK hL h₂ hlow

/-- If the germs are acyclic up to degree `k` at each point, they are so at each compact set. -/
theorem isGermAcyclic_of_forall_singleton [T2Space X] (hA : IsCochainSystem θ A)
    (hK : IsCompact K) :
    ∀ k, (∀ j ≤ k, ∀ x ∈ K, IsGermAcyclic f θ A {x} j) → IsGermAcyclic f θ A K k := by
  intro k
  induction k generalizing K with
  | zero =>
    exact fun h φ hφ hd ↦ (germTheory f θ A hA 0).isNull_of_forall_singleton hK (c := ⟨φ, hφ⟩) hd
      (fun x hx ↦ h 0 le_rfl x hx φ hφ (locallyZero_anti (singleton_subset_iff.2 hx) hd))
      fun _ _ _ ↦ trivial
  | succ k ih =>
    exact fun h φ hφ hd ↦ (germTheory f θ A hA (k + 1)).isNull_of_forall_singleton hK
      (c := ⟨φ, hφ⟩) hd
      (fun x hx ↦ h _ le_rfl x hx φ hφ (locallyZero_anti (singleton_subset_iff.2 hx) hd))
      fun L hL hLK ↦ ih hL fun j hj x hx ↦ h j (hj.trans k.le_succ) x (hLK hx)

end Theory

end Canon
