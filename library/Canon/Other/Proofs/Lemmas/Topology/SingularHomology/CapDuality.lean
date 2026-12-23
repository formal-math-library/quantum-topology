import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Germs
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.TwistedTotal
import Mathlib.Topology.Separation.Regular

/-!
# The cone of capping with a relative fundamental cycle

Let `X` be a compact Hausdorff space, `W` an open set with a twist, `B` a set and `μ` a chain of
degree `n + 1` with boundary in `B`. Capping the subdivisions of `μ` maps germs at a compact set
`K` of cochains on `W` locally zero outside `W` to chains of `W` modulo those avoiding `K` and
those in `B`. A class of the cone is a cochain with an initial chain, continued along the
subdivisions by capping their homotopies; this makes a local theory. It is acyclic at the points
outside `W`, so it is acyclic everywhere once it is at the points of `W`.

## Main results

* `Canon.EdgeTwist.isAcyclicOn_singleton_of_notMem`
* `Canon.EdgeTwist.capTheory_isAcyclicOn`
-/

noncomputable section

open Finsupp Set Filter Topology

namespace Canon

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] {W : Set X} {n : ℕ}

/-- The cochains of all degrees on `W` that vanish on the simplices near each point of a set. -/
def totalZero (R : Type) [CommRing R] (W K : Set X) : Submodule R (AnySimplex W → R) where
  carrier := {Φ | ∀ x ∈ K, ∃ U ∈ 𝓝 x, ∀ p : AnySimplex W,
    range p.2 ⊆ Subtype.val ⁻¹' U → Φ p = 0}
  zero_mem' := fun _ _ ↦ ⟨univ, univ_mem, fun _ _ ↦ rfl⟩
  add_mem' := fun {Φ Ψ} hΦ hΨ x hx ↦ by
    obtain ⟨U, hU, hU'⟩ := hΦ x hx
    obtain ⟨V, hV, hV'⟩ := hΨ x hx
    refine ⟨U ∩ V, inter_mem hU hV, fun p hp ↦ ?_⟩
    rw [Pi.add_apply, hU' p (hp.trans (preimage_mono inter_subset_left)),
      hV' p (hp.trans (preimage_mono inter_subset_right)), add_zero]
  smul_mem' := fun a Φ hΦ x hx ↦ by
    obtain ⟨U, hU, hU'⟩ := hΦ x hx
    exact ⟨U, hU, fun p hp ↦ by rw [Pi.smul_apply, hU' p hp, smul_zero]⟩

/-- The cochains of all degrees that are zero beyond some degree. -/
def boundedCochains (R : Type) [CommRing R] (W : Set X) : Submodule R (AnySimplex W → R) where
  carrier := {Φ | ∃ N : ℕ, ∀ p : AnySimplex W, N < p.1 → Φ p = 0}
  zero_mem' := ⟨0, fun _ _ ↦ rfl⟩
  add_mem' := fun {Φ Ψ} ⟨M, hM⟩ ⟨N, hN⟩ ↦ ⟨max M N, fun p hp ↦ by
    rw [Pi.add_apply, hM p (by omega), hN p (by omega), add_zero]⟩
  smul_mem' := fun a Φ ⟨N, hN⟩ ↦ ⟨N, fun p hp ↦ by rw [Pi.smul_apply, hN p hp, smul_zero]⟩

/-- The chains of `W` made of simplices that avoid `K` or lie in `B`. -/
def offChains (R : Type) [CommRing R] (W B K : Set X) : Submodule R (TotalChains W R) :=
  supported R R {p | range p.2 ⊆ Subtype.val ⁻¹' Kᶜ ∨ range p.2 ⊆ Subtype.val ⁻¹' B}

/-- The cochains allowed in the cone: locally zero outside `W` and bounded. -/
def coneCochains (R : Type) [CommRing R] (W : Set X) : Submodule R (AnySimplex W → R) :=
  totalZero R W Wᶜ ⊓ boundedCochains R W

variable {B K L : Set X} {Φ : AnySimplex W → R}

lemma totalZero_anti (h : K ⊆ L) : totalZero R W L ≤ totalZero R W K :=
  fun _ hΦ x hx ↦ hΦ x (h hx)

lemma totalZero_union : totalZero R W (K ∪ L) = totalZero R W K ⊓ totalZero R W L :=
  le_antisymm (le_inf (totalZero_anti subset_union_left) (totalZero_anti subset_union_right))
    fun _ hΦ x hx ↦ hx.elim (hΦ.1 x) (hΦ.2 x)

lemma totalZero_empty : totalZero R W ∅ = ⊤ :=
  eq_top_iff.2 fun _ _ _ hx ↦ hx.elim

/-- A cochain locally zero on a set is so on an open neighbourhood of it. -/
lemma exists_isOpen_mem_totalZero (hΦ : Φ ∈ totalZero R W K) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ Φ ∈ totalZero R W U := by
  refine ⟨⋃₀ {U | IsOpen U ∧ ∀ p : AnySimplex W, range p.2 ⊆ Subtype.val ⁻¹' U → Φ p = 0},
    isOpen_sUnion fun U hU ↦ hU.1, fun x hx ↦ ?_, ?_⟩
  · obtain ⟨U, hU, hU'⟩ := hΦ x hx
    exact ⟨interior U, ⟨isOpen_interior,
      fun p hp ↦ hU' p (hp.trans (preimage_mono interior_subset))⟩,
      mem_interior_iff_mem_nhds.2 hU⟩
  · rintro x ⟨U, hU, hx⟩
    exact ⟨U, hU.1.mem_nhds hx, hU.2⟩

lemma totalZero_of_le {Ψ : AnySimplex W → R} (h : ∀ p, Φ p = 0 → Ψ p = 0)
    (hΦ : Φ ∈ totalZero R W K) : Ψ ∈ totalZero R W K :=
  fun x hx ↦ (hΦ x hx).imp fun _ hU ↦ ⟨hU.1, fun p hp ↦ h p (hU.2 p hp)⟩

lemma coneCochains_of_le {Ψ : AnySimplex W → R} (h : ∀ p, Φ p = 0 → Ψ p = 0)
    (hΦ : Φ ∈ coneCochains R W) : Ψ ∈ coneCochains R W :=
  ⟨totalZero_of_le h hΦ.1, hΦ.2.imp fun _ hN p hp ↦ h p (hN p hp)⟩

open scoped Classical in
/-- A cochain locally zero on the intersection of two compact sets is the sum of one locally zero
on the first and one locally zero on the second, both zero wherever it is zero. -/
lemma exists_add_of_mem_totalZero_inter [T2Space X] (hK : IsCompact K) (hL : IsCompact L)
    (hΦ : Φ ∈ totalZero R W (K ∩ L)) :
    ∃ Φ₁ Φ₂, Φ₁ ∈ totalZero R W K ∧ Φ₂ ∈ totalZero R W L ∧ Φ₁ + Φ₂ = Φ ∧
      (∀ p, Φ p = 0 → Φ₁ p = 0) ∧ ∀ p, Φ p = 0 → Φ₂ p = 0 := by
  obtain ⟨U, hUo, hKU, hU⟩ := exists_isOpen_mem_totalZero hΦ
  obtain ⟨V₁, V₂, hV₁, hV₂, hKV, hLV, hdisj⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hK.diff hUo) (hL.diff hUo)
      (disjoint_left.2 fun x hx hx' ↦ hx.2 (hKU ⟨hx.1, hx'.1⟩))
  refine ⟨fun p ↦ if range p.2 ⊆ Subtype.val ⁻¹' V₁ then 0 else Φ p,
    fun p ↦ if range p.2 ⊆ Subtype.val ⁻¹' V₁ then Φ p else 0, fun x hx ↦ ?_, fun x hx ↦ ?_,
    funext fun p ↦ by simp only [Pi.add_apply]; split_ifs <;> simp,
    fun p h ↦ by simp [h], fun p h ↦ by simp [h]⟩
  · by_cases hxU : x ∈ U
    · obtain ⟨V, hV, hV'⟩ := hU x hxU
      exact ⟨V, hV, fun p hp ↦ by simp [hV' p hp]⟩
    · exact ⟨V₁, hV₁.mem_nhds (hKV ⟨hx, hxU⟩), fun p hp ↦ if_pos hp⟩
  · by_cases hxU : x ∈ U
    · obtain ⟨V, hV, hV'⟩ := hU x hxU
      exact ⟨V, hV, fun p hp ↦ by simp [hV' p hp]⟩
    · refine ⟨V₂, hV₂.mem_nhds (hLV ⟨hx, hxU⟩), fun p hp ↦ if_neg fun h ↦ ?_⟩
      exact disjoint_left.1 hdisj (h ⟨simplexVertex 0, rfl⟩) (hp ⟨simplexVertex 0, rfl⟩)

lemma alternate_mem_totalZero (hΦ : Φ ∈ totalZero R W K) :
    EdgeTwist.alternate Φ ∈ totalZero R W K :=
  totalZero_of_le (fun _ h ↦ by simp [EdgeTwist.alternate, h]) hΦ

lemma alternate_mem_coneCochains (hΦ : Φ ∈ coneCochains R W) :
    EdgeTwist.alternate Φ ∈ coneCochains R W :=
  coneCochains_of_le (fun _ h ↦ by simp [EdgeTwist.alternate, h]) hΦ

lemma offChains_anti (h : K ⊆ L) : offChains R W B L ≤ offChains R W B K :=
  supported_mono fun _ hp ↦ hp.imp_left fun hL ↦ hL.trans (preimage_mono (compl_subset_compl.2 h))

lemma offChains_union :
    offChains R W B (K ∪ L) = offChains R W B K ⊓ offChains R W B L := by
  rw [offChains, offChains, offChains, ← supported_inter]
  refine congrArg (supported R R) (Set.ext fun p ↦ ?_)
  simp only [compl_union, preimage_inter, subset_inter_iff, mem_ofPred_eq, mem_inter_iff]
  tauto

lemma offChains_empty : offChains R W B ∅ = ⊤ :=
  eq_top_iff.2 fun _ _ _ _ ↦ Or.inl fun _ _ ↦ notMem_empty _

lemma totalWithin_le_offChains : totalWithin R (Subtype.val ⁻¹' B) ≤ offChains R W B K :=
  supported_mono fun _ hp ↦ Or.inr hp

/-- A chain avoiding a compact set avoids a neighbourhood of it. -/
lemma exists_isOpen_offChains [T2Space X] {c : TotalChains W R} (hc : c ∈ offChains R W B K) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ ∀ L ⊆ U, c ∈ offChains R W B L := by
  classical
  let s := c.support.filter fun p ↦ range p.2 ⊆ Subtype.val ⁻¹' Kᶜ
  refine ⟨(⋃ p ∈ s, Subtype.val '' range p.2)ᶜ, ?_, ?_, fun L hL p hp ↦ ?_⟩
  · refine IsClosed.isOpen_compl (self := ?_)
    exact (s.finite_toSet.isCompact_biUnion fun p _ ↦
      (isCompact_range p.2.continuous).image continuous_subtype_val).isClosed
  · rintro x hx h
    obtain ⟨p, hp, _, ⟨t, rfl⟩, rfl⟩ := mem_iUnion₂.1 h
    exact (Finset.mem_filter.1 hp).2 ⟨t, rfl⟩ hx
  · refine (hc hp).imp_left fun h y hy hyL ↦ hL hyL (mem_iUnion₂.2 ⟨p, ?_, y, hy, rfl⟩)
    exact Finset.mem_filter.2 ⟨hp, h⟩

namespace EdgeTwist

variable (θ : EdgeTwist W R)

lemma totalCoboundary_mem_totalZero (hΦ : Φ ∈ totalZero R W K) :
    θ.totalCoboundary Φ ∈ totalZero R W K := fun x hx ↦ by
  obtain ⟨U, hU, hU'⟩ := hΦ x hx
  refine ⟨U, hU, fun ⟨k, σ⟩ hσ ↦ ?_⟩
  obtain _ | k := k
  · exact θ.totalCoboundary_zero Φ σ
  · rw [totalCoboundary_succ, coboundary_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hU' ⟨k, σ.face i⟩, mul_zero]
    rintro _ ⟨t, rfl⟩
    exact hσ ⟨_, rfl⟩

lemma totalCoboundary_mem_coneCochains (hΦ : Φ ∈ coneCochains R W) :
    θ.totalCoboundary Φ ∈ coneCochains R W := by
  refine ⟨θ.totalCoboundary_mem_totalZero hΦ.1, ?_⟩
  obtain ⟨N, hN⟩ := hΦ.2
  refine ⟨N + 1, fun ⟨k, σ⟩ hk ↦ ?_⟩
  obtain _ | k := k
  · simp at hk
  · rw [totalCoboundary_succ, coboundary_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hN ⟨k, σ.face i⟩ (by simpa using hk), mul_zero]

/-- The subdivisions of a chain of `X`. -/
def subdivisions (μ : TwistedChains X R (n + 1)) (r : ℕ) : TwistedChains X R (n + 1) :=
  ((EdgeTwist.trivial X R).subdivide (n + 1) ^ r) μ

/-- The homotopies between consecutive subdivisions. -/
def stepHomotopy (μ : TwistedChains X R (n + 1)) (r : ℕ) : TwistedChains X R (n + 2) :=
  (EdgeTwist.trivial X R).homotopy (n + 1) (subdivisions μ r)

variable (μ : TwistedChains X R (n + 1))

lemma eventually_subdivisions_small {ι : Type*} {U : ι → Set X} (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) :
    ∀ᶠ r in atTop, subdivisions μ r ∈ twistedSmall R U (n + 1) ∧
      stepHomotopy μ r ∈ twistedSmall R U (n + 2) :=
  ((EdgeTwist.trivial X R).eventually_iterate_subdivide_mem hU hcover μ).mono fun _ h ↦
    ⟨h, (EdgeTwist.trivial X R).homotopy_mem_small h⟩

lemma twistedSmall_const {A : Set X} (k : ℕ) :
    twistedSmall R (fun _ : Unit ↦ A) k = twistedWithin R A k :=
  congrArg (supported R R) (Set.ext fun _ ↦ ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨(), h⟩⟩)

variable {μ}

lemma boundary_subdivisions_mem {A : Set X}
    (hμ : (EdgeTwist.trivial X R).boundary n μ ∈ twistedWithin R A n) (r : ℕ) :
    (EdgeTwist.trivial X R).boundary n (subdivisions μ r) ∈ twistedWithin R A n := by
  rw [subdivisions, boundary_iterate_subdivide, ← twistedSmall_const]
  induction r with
  | zero => rwa [← twistedSmall_const] at hμ
  | succ r ih => rw [pow_succ', Module.End.mul_apply]; exact subdivide_mem_small _ ih

variable (μ) in
lemma boundary_stepHomotopy (r : ℕ) :
    (EdgeTwist.trivial X R).boundary (n + 1) (stepHomotopy μ r) +
      (EdgeTwist.trivial X R).homotopy n ((EdgeTwist.trivial X R).boundary n (subdivisions μ r)) =
      subdivisions μ r - subdivisions μ (r + 1) := by
  rw [stepHomotopy, EdgeTwist.boundary_homotopy]
  simp only [subdivisions, pow_succ', Module.End.mul_apply]

/-- The boundary formula for a cap product, for chains small with respect to the neighbourhoods on
which the cochain vanishes. -/
lemma eventually_totalBoundary_totalCap (hW : IsOpen W) (hΦ : Φ ∈ totalZero R W Wᶜ) :
    ∀ᶠ r in atTop,
      θ.totalBoundary (θ.totalCap (n + 1) Φ (subdivisions μ r)) =
        θ.totalCap n (alternate Φ) ((EdgeTwist.trivial X R).boundary n (subdivisions μ r)) -
          θ.totalCap (n + 1) (θ.inv.totalCoboundary (alternate Φ)) (subdivisions μ r) ∧
      θ.totalBoundary (θ.totalCap (n + 2) Φ (stepHomotopy μ r)) =
        θ.totalCap (n + 1) (alternate Φ)
            ((EdgeTwist.trivial X R).boundary (n + 1) (stepHomotopy μ r)) -
          θ.totalCap (n + 2) (θ.inv.totalCoboundary (alternate Φ)) (stepHomotopy μ r) := by
  obtain ⟨O, hO, hWO, hΦO⟩ := exists_isOpen_mem_totalZero hΦ
  choose V hV hΦV using hΦO
  let U : Option O → Set X := fun o ↦ o.elim W fun x ↦ interior (V x.1 x.2)
  have hU : ∀ o, IsOpen (U o) := by rintro (_ | _); exacts [hW, isOpen_interior]
  have hcover : ∀ x, ∃ o, x ∈ U o := fun x ↦ by
    by_cases hx : x ∈ W
    · exact ⟨none, hx⟩
    · exact ⟨some ⟨x, hWO hx⟩, mem_interior_iff_mem_nhds.2 (hV x (hWO hx))⟩
  have key : ∀ (N : ℕ) (c : TwistedChains X R (N + 1)), c ∈ twistedSmall R U (N + 1) →
      θ.totalBoundary (θ.totalCap (N + 1) Φ c) =
        θ.totalCap N (alternate Φ) ((EdgeTwist.trivial X R).boundary N c) -
          θ.totalCap (N + 1) (θ.inv.totalCoboundary (alternate Φ)) c := by
    intro N c hc
    rw [← sum_single c, Finsupp.sum]
    simp only [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    obtain ⟨_ | x, hσU⟩ := hc hσ
    · refine θ.totalBoundary_totalCap (O := ∅) Φ (fun p hp ↦ (hp ⟨simplexVertex 0, rfl⟩).elim)
        (single_mem_supported R _ ⟨true, hσU⟩)
    · exact θ.totalBoundary_totalCap (O := interior (V x.1 x.2)) Φ
        (fun p hp ↦ hΦV x.1 x.2 p (hp.trans (preimage_mono interior_subset)))
        (single_mem_supported R _ ⟨false, hσU⟩)
  exact (eventually_subdivisions_small μ hU hcover).mono fun r hr ↦
    ⟨key n _ hr.1, key (n + 1) _ hr.2⟩

/-- Capping with a cochain that is locally zero on a closed set gives chains avoiding it. -/
lemma eventually_totalCap_mem_offChains {C : Set X} (hC : IsClosed C) (hΦ : Φ ∈ totalZero R W C) :
    ∀ᶠ r in atTop, θ.totalCap (n + 1) Φ (subdivisions μ r) ∈ offChains R W B C ∧
      θ.totalCap (n + 2) Φ (stepHomotopy μ r) ∈ offChains R W B C := by
  choose V hV hΦV using hΦ
  let U : Option C → Set X := fun o ↦ o.elim Cᶜ fun x ↦ interior (V x.1 x.2)
  have hU : ∀ o, IsOpen (U o) := by rintro (_ | _); exacts [hC.isOpen_compl, isOpen_interior]
  have hcover : ∀ x, ∃ o, x ∈ U o := fun x ↦ by
    by_cases hx : x ∈ C
    · exact ⟨some ⟨x, hx⟩, mem_interior_iff_mem_nhds.2 (hV x hx)⟩
    · exact ⟨none, hx⟩
  have key : ∀ (N : ℕ) (c : TwistedChains X R N), c ∈ twistedSmall R U N →
      θ.totalCap N Φ c ∈ offChains R W B C := by
    intro N c hc
    rw [← sum_single c, Finsupp.sum, map_sum]
    refine sum_mem fun σ hσ ↦ ?_
    obtain ⟨_ | x, hσU⟩ := hc hσ
    · exact supported_mono (fun _ hp ↦ Or.inl hp)
        (θ.totalCap_mem_within Φ (single_mem_supported R _ hσU))
    · rw [θ.totalCap_eq_zero (A := interior (V x.1 x.2))
        (fun p hp ↦ hΦV x.1 x.2 p (hp.trans (preimage_mono interior_subset)))
        (single_mem_supported R _ hσU)]
      exact zero_mem _
  exact (eventually_subdivisions_small μ hU hcover).mono fun r hr ↦
    ⟨key _ _ hr.1, key _ _ hr.2⟩

variable (μ) in
/-- The sequence of chains of a class of the cone. -/
def coneSeq (c : (AnySimplex W → R) × TotalChains W R) (r : ℕ) : TotalChains W R :=
  c.2 + ∑ i ∈ Finset.range r, θ.totalCap (n + 2) (alternate c.1) (stepHomotopy μ i)

lemma coneSeq_succ (c : (AnySimplex W → R) × TotalChains W R) (r : ℕ) :
    θ.coneSeq μ c (r + 1) =
      θ.coneSeq μ c r + θ.totalCap (n + 2) (alternate c.1) (stepHomotopy μ r) := by
  simp [coneSeq, Finset.sum_range_succ, add_assoc]

lemma coneSeq_sub (c c' : (AnySimplex W → R) × TotalChains W R) (r : ℕ) :
    θ.coneSeq μ (c - c') r = θ.coneSeq μ c r - θ.coneSeq μ c' r := by
  simp only [coneSeq, Prod.fst_sub, Prod.snd_sub, map_sub, totalCap_sub, LinearMap.sub_apply,
    Finset.sum_sub_distrib]
  abel

/-- The class of the cone with a given cochain and a given value at stage `r`. -/
lemma exists_coneSeq_eq (Φ : AnySimplex W → R) (z : TotalChains W R) (r : ℕ) :
    ∃ z₀, θ.coneSeq μ (Φ, z₀) r = z :=
  ⟨z - ∑ i ∈ Finset.range r, θ.totalCap (n + 2) (alternate Φ) (stepHomotopy μ i), by simp [coneSeq]⟩

variable (μ) in
/-- A class of the cone is a cycle on a set. -/
def IsConeCycle (B K : Set X) (c : (AnySimplex W → R) × TotalChains W R) : Prop :=
  c.1 ∈ coneCochains R W ∧ θ.inv.totalCoboundary (alternate c.1) ∈ totalZero R W K ∧
    ∀ᶠ r in atTop, θ.totalBoundary (θ.coneSeq μ c r) +
      θ.totalCap (n + 1) c.1 (subdivisions μ r) ∈ offChains R W B K

variable (μ) in
/-- The defect of a candidate primitive of a class of the cone, at stage `r`. -/
def coneDefect (c d : (AnySimplex W → R) × TotalChains W R) (r : ℕ) : TotalChains W R :=
  θ.coneSeq μ c r - θ.totalBoundary (θ.coneSeq μ d r) - θ.totalCap (n + 1) d.1 (subdivisions μ r)

variable (μ) in
/-- A class of the cone is null on a set. -/
def IsConeNull (B K : Set X) (c : (AnySimplex W → R) × TotalChains W R) : Prop :=
  ∃ d : (AnySimplex W → R) × TotalChains W R, d.1 ∈ coneCochains R W ∧
    c.1 - θ.inv.totalCoboundary (alternate d.1) ∈ totalZero R W K ∧
    ∀ᶠ r in atTop, θ.coneDefect μ c d r ∈ offChains R W B K

variable {c d : (AnySimplex W → R) × TotalChains W R}

/-- From one stage to the next the defect changes by a cap product, up to chains in `B`. -/
lemma eventually_coneDefect_succ (hW : IsOpen W)
    (hμ : (EdgeTwist.trivial X R).boundary n μ ∈ twistedWithin R B n)
    {ψ : AnySimplex W → R} (hψ : ψ ∈ coneCochains R W) :
    ∀ᶠ r in atTop, ∀ w : TotalChains W R,
      θ.coneDefect μ c (ψ, w) (r + 1) - θ.coneDefect μ c (ψ, w) r -
        θ.totalCap (n + 2) (alternate (c.1 - θ.inv.totalCoboundary (alternate ψ)))
          (stepHomotopy μ r) ∈ totalWithin R (Subtype.val ⁻¹' B) := by
  filter_upwards [θ.eventually_totalBoundary_totalCap (μ := μ) hW
    (alternate_mem_totalZero hψ.1)] with r hr w
  have h := hr.2
  rw [alternate_alternate, eq_sub_of_add_eq (boundary_stepHomotopy μ r), map_sub, map_sub] at h
  have hB : θ.totalCap (n + 1) ψ ((EdgeTwist.trivial X R).homotopy n
      ((EdgeTwist.trivial X R).boundary n (subdivisions μ r))) ∈
      totalWithin R (Subtype.val ⁻¹' B) := by
    refine θ.totalCap_mem_within _ ?_
    rw [← twistedSmall_const]
    exact homotopy_mem_small _ (by rw [twistedSmall_const]; exact boundary_subdivisions_mem hμ r)
  convert hB using 1
  simp only [coneDefect, coneSeq_succ, map_add, map_sub, alternate_totalCoboundary,
    alternate_alternate, totalCap_sub, totalCap_neg, LinearMap.sub_apply, LinearMap.neg_apply, h]
  abel

/-- The defect stays away from a closed set once it is so at a late stage. -/
lemma eventually_coneDefect_mem (hW : IsOpen W)
    (hμ : (EdgeTwist.trivial X R).boundary n μ ∈ twistedWithin R B n) {C : Set X} (hC : IsClosed C)
    {ψ : AnySimplex W → R} (hψ : ψ ∈ coneCochains R W)
    (hN : c.1 - θ.inv.totalCoboundary (alternate ψ) ∈ totalZero R W C) :
    ∃ r₀, ∀ (w : TotalChains W R), ∀ L ⊆ C, ∀ r ≥ r₀, ∀ s ≥ r,
      θ.coneDefect μ c (ψ, w) r ∈ offChains R W B L →
        θ.coneDefect μ c (ψ, w) s ∈ offChains R W B L := by
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 ((θ.eventually_coneDefect_succ (c := c) hW hμ hψ).and
    (θ.eventually_totalCap_mem_offChains (μ := μ) (B := B) hC (alternate_mem_totalZero hN)))
  refine ⟨r₀, fun w L hL r hr s hs hmem ↦ ?_⟩
  induction s, hs using Nat.le_induction with
  | base => exact hmem
  | succ s hs ih =>
    obtain ⟨h₁, h₂⟩ := hr₀ s (hr.trans hs)
    have h :=
      add_mem (add_mem (totalWithin_le_offChains (K := L) (h₁ w)) (offChains_anti hL h₂.2)) ih
    rwa [sub_add_cancel, sub_add_cancel] at h

lemma IsConeCycle.mono (h : K ⊆ L) (hc : θ.IsConeCycle μ B L c) : θ.IsConeCycle μ B K c :=
  ⟨hc.1, totalZero_anti h hc.2.1, hc.2.2.mono fun _ hr ↦ offChains_anti h hr⟩

lemma IsConeNull.mono (h : K ⊆ L) (hc : θ.IsConeNull μ B L c) : θ.IsConeNull μ B K c :=
  hc.imp fun _ hd ↦ ⟨hd.1, totalZero_anti h hd.2.1, hd.2.2.mono fun _ hr ↦ offChains_anti h hr⟩

/-- A null class is null on a neighbourhood. -/
lemma IsConeNull.exists_isOpen [T2Space X] [CompactSpace X] (hW : IsOpen W)
    (hμ : (EdgeTwist.trivial X R).boundary n μ ∈ twistedWithin R B n) (hK : IsCompact K)
    (hc : θ.IsConeNull μ B K c) : ∃ U, IsOpen U ∧ K ⊆ U ∧ θ.IsConeNull μ B U c := by
  obtain ⟨d, hd, hN, hS⟩ := hc
  obtain ⟨U, hUo, hKU, hU⟩ := exists_isOpen_mem_totalZero hN
  obtain ⟨C, V, hV, hC, hKC, hCV, hVU⟩ : ∃ C V : Set X, IsOpen V ∧ IsClosed C ∧ K ⊆ V ∧ V ⊆ C ∧
      C ⊆ U := by
    obtain ⟨C, hCn, hCc, hCU⟩ := exists_mem_nhdsSet_isCompact_mapsTo continuous_id hK hUo hKU
    exact ⟨C, interior C, isOpen_interior, hCc.isClosed, subset_interior_iff_mem_nhdsSet.2 hCn,
      interior_subset, hCU⟩
  obtain ⟨r₀, hr₀⟩ := θ.eventually_coneDefect_mem hW hμ hC hd (totalZero_anti hVU hU)
  obtain ⟨r₁, hr₁, hr₁'⟩ := ((eventually_ge_atTop r₀).and hS).exists
  obtain ⟨V', hV'o, hKV', hV'⟩ := exists_isOpen_offChains hr₁'
  refine ⟨V ∩ V', hV.inter hV'o, subset_inter hKC hKV', d, hd,
    totalZero_anti ((inter_subset_left.trans hCV).trans hVU) hU,
    eventually_atTop.2 ⟨r₁, fun s hs ↦ ?_⟩⟩
  exact hr₀ d.2 _ (inter_subset_left.trans hCV) r₁ hr₁ s hs (hV' _ inter_subset_right)

/-- Iterated subdivision of chains of all degrees. -/
def totalSubdivide (r : ℕ) : TotalChains W R →ₗ[R] TotalChains W R :=
  linearCombination R fun p ↦ inclDegree p.1 ((θ.subdivide p.1 ^ r) (single p.2 1))

/-- The homotopy between the identity and iterated subdivision, in all degrees. -/
def totalHomotopy (r : ℕ) : TotalChains W R →ₗ[R] TotalChains W R :=
  linearCombination R fun p ↦ inclDegree (p.1 + 1) (θ.iterateHomotopy p.1 r (single p.2 1))

lemma totalHomotopy_inclDegree {k : ℕ} (r : ℕ) (c : TwistedChains W R k) :
    θ.totalHomotopy r (inclDegree k c) = inclDegree (k + 1) (θ.iterateHomotopy k r c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single σ a =>
    rw [← smul_single_one σ a]
    simp only [map_smul]
    congr 1
    simp [totalHomotopy, inclDegree]

lemma totalBoundary_totalHomotopy (r : ℕ) (u : TotalChains W R) :
    θ.totalBoundary (θ.totalHomotopy r u) + θ.totalHomotopy r (θ.totalBoundary u) =
      u - θ.totalSubdivide r u := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add]; rw [add_add_add_comm, hx, hy]; abel
  | single p a =>
    rw [← smul_single_one p a]
    simp only [map_smul, ← smul_add, ← smul_sub]
    congr 1
    obtain ⟨k, σ⟩ := p
    have hp : (single (⟨k, σ⟩ : AnySimplex W) 1) = inclDegree k (single σ (1 : R)) := by
      simp [inclDegree]
    have hsub : θ.totalSubdivide r (inclDegree k (single σ 1)) =
        inclDegree k ((θ.subdivide k ^ r) (single σ 1)) := by
      simp [totalSubdivide, inclDegree]
    rw [hp, hsub, totalHomotopy_inclDegree, totalBoundary_inclDegree_succ]
    obtain _ | k := k
    · rw [totalBoundary_inclDegree_zero, map_zero, add_zero]
      have h0 : ∀ j, (θ.subdivide 0 ^ j) (single σ 1) = single σ 1 := fun j ↦ by
        induction j with
        | zero => rfl
        | succ j ih => rw [pow_succ', Module.End.mul_apply, ih, subdivide_zero]
      have hzero : θ.homotopy 0 = (0 : TwistedChains W R 0 →ₗ[R] TwistedChains W R 1) :=
        lhom_ext fun τ b ↦ by simp [homotopy, subdivisionHomotopy]
      simp [h0, iterateHomotopy, hzero]
    · rw [totalBoundary_inclDegree_succ, totalHomotopy_inclDegree, ← map_add, ← map_sub,
        boundary_iterateHomotopy]

/-- The total subdivision and homotopy stay in the set of a simplex. -/
lemma totalHomotopy_mem {P : Set (AnySimplex W)} (r : ℕ)
    (hP : ∀ p ∈ P, ∀ q : AnySimplex W, range q.2 ⊆ range p.2 → q ∈ P) {u : TotalChains W R}
    (hu : u ∈ supported R R P) : θ.totalHomotopy r u ∈ supported R R P := by
  rw [totalHomotopy, linearCombination_apply, Finsupp.sum]
  refine sum_mem fun p hp ↦ Submodule.smul_mem _ _ ?_
  have h : θ.iterateHomotopy p.1 r (single p.2 1) ∈ twistedWithin R (range p.2) (p.1 + 1) := by
    rw [← twistedSmall_const]
    exact θ.iterateHomotopy_mem_small r (single_mem_supported R 1 ⟨(), subset_rfl⟩)
  exact supported_mono (fun q hq ↦ hP p (hu hp) q hq) (inclDegree_mem_within h)

/-- A late subdivision of a chain avoiding an intersection avoids one of the two sets. -/
lemma eventually_totalSubdivide_mem_sup [T2Space X] (hK : IsClosed K) (hL : IsClosed L)
    {u : TotalChains W R} (hu : u ∈ offChains R W B (K ∩ L)) :
    ∀ᶠ r in atTop, θ.totalSubdivide r u ∈ offChains R W B K ⊔ offChains R W B L := by
  have key : ∀ p ∈ u.support, ∀ᶠ r in atTop, inclDegree p.1 ((θ.subdivide p.1 ^ r) (single p.2 1)) ∈
      offChains R W B K ⊔ offChains R W B L := by
    intro p hp
    have hmem : ∀ r, (θ.subdivide p.1 ^ r) (single p.2 1) ∈ twistedWithin R (range p.2) p.1 := by
      intro r
      rw [← twistedSmall_const]
      induction r with
      | zero => exact single_mem_supported R 1 ⟨(), subset_rfl⟩
      | succ r ih => rw [pow_succ', Module.End.mul_apply]; exact θ.subdivide_mem_small ih
    rcases hu hp with h | h
    · let U : Option Bool → Set W := fun o ↦ o.elim (range p.2)ᶜ
        fun b ↦ Subtype.val ⁻¹' cond b Kᶜ Lᶜ
      have hU : ∀ o, IsOpen (U o) := by
        rintro (_ | _ | _)
        exacts [(isCompact_range p.2.continuous).isClosed.isOpen_compl,
          hL.isOpen_compl.preimage continuous_subtype_val,
          hK.isOpen_compl.preimage continuous_subtype_val]
      have hcover : ∀ y, ∃ o, y ∈ U o := fun y ↦ by
        by_cases hy : y ∈ range p.2
        · by_cases hyK : (y : X) ∈ K
          · exact ⟨some false, fun hyL ↦ h hy ⟨hyK, hyL⟩⟩
          · exact ⟨some true, hyK⟩
        · exact ⟨none, hy⟩
      filter_upwards [θ.eventually_iterate_subdivide_mem hU hcover (single p.2 1)] with r hr
      rw [offChains, offChains, ← supported_union]
      intro q hq
      classical
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (mapDomain_support hq)
      obtain ⟨_ | _ | _, hσU⟩ := hr hσ
      · exact (hσU ⟨simplexVertex 0, rfl⟩ (hmem r hσ ⟨simplexVertex 0, rfl⟩)).elim
      · exact Or.inr (Or.inl hσU)
      · exact Or.inl (Or.inl hσU)
    · refine .of_forall fun r ↦ Submodule.mem_sup_left (totalWithin_le_offChains ?_)
      exact supported_mono (fun _ hq ↦ hq.trans h) (inclDegree_mem_within (hmem r))
  filter_upwards [(eventually_all_finset _).2 key] with r hr
  rw [totalSubdivide, linearCombination_apply, Finsupp.sum]
  exact sum_mem fun p hp ↦ Submodule.smul_mem _ _ (hr p hp)

/-- Splitting a chain avoiding an intersection, up to a boundary. -/
lemma exists_sub_totalBoundary_mem_sup [T2Space X] (hK : IsClosed K) (hL : IsClosed L)
    {u : TotalChains W R} (hu : u ∈ offChains R W B (K ∩ L))
    (hdu : θ.totalBoundary u ∈ offChains R W B K ⊔ offChains R W B L) :
    ∃ y, u - θ.totalBoundary y ∈ offChains R W B K ⊔ offChains R W B L := by
  obtain ⟨r, hr⟩ := (θ.eventually_totalSubdivide_mem_sup hK hL hu).exists
  refine ⟨θ.totalHomotopy r u, ?_⟩
  have h := θ.totalBoundary_totalHomotopy r u
  rw [← eq_sub_iff_add_eq] at h
  rw [h, sub_sub, sub_sub_cancel]
  refine add_mem hr ?_
  rw [offChains, offChains, ← supported_union] at hdu ⊢
  refine θ.totalHomotopy_mem r ?_ hdu
  intro p hp q hq
  exact hp.imp (Or.imp hq.trans hq.trans) (Or.imp hq.trans hq.trans)

/-- The boundary keeps chains away from a set. -/
lemma totalBoundary_mem_offChains {u : TotalChains W R} (hu : u ∈ offChains R W B K) :
    θ.totalBoundary u ∈ offChains R W B K := by
  rw [← sum_single u, Finsupp.sum, map_sum]
  refine sum_mem fun p hp ↦ ?_
  obtain ⟨_ | k, σ⟩ := p
  · simp [totalBoundary]
  rw [show single (⟨k + 1, σ⟩ : AnySimplex W) (u ⟨k + 1, σ⟩) =
      inclDegree (k + 1) (single σ (u ⟨k + 1, σ⟩)) by simp [inclDegree],
    totalBoundary_inclDegree_succ]
  have h : θ.boundary k (single σ (u ⟨k + 1, σ⟩)) ∈ twistedWithin R (range σ) k := by
    rw [← twistedSmall_const]
    exact θ.boundary_mem_small (single_mem_supported R _ ⟨(), subset_rfl⟩)
  exact supported_mono (fun q hq ↦ (hu hp).imp hq.trans hq.trans) (inclDegree_mem_within h)

lemma totalCoboundary_alternate_twice (Φ : AnySimplex W → R) :
    θ.totalCoboundary (alternate (θ.totalCoboundary (alternate Φ))) = 0 := by
  rw [alternate_totalCoboundary, alternate_alternate, map_neg, totalCoboundary_totalCoboundary,
    neg_zero]

/-- The primitive on a union at one stage, from those on the two sets and the one for their
difference on the intersection. -/
lemma exists_coneDefect_mem_union [T2Space X] (hK : IsClosed K) (hL : IsClosed L)
    {d₁ d₂ g : (AnySimplex W → R) × TotalChains W R} {n₁ n₂ : AnySimplex W → R} {r : ℕ}
    (hsum : n₁ + n₂ = d₁.1 - d₂.1 - θ.inv.totalCoboundary (alternate g.1))
    (h₁ : θ.coneDefect μ c d₁ r ∈ offChains R W B K)
    (h₂ : θ.coneDefect μ c d₂ r ∈ offChains R W B L)
    (hg : θ.coneDefect μ (d₁ - d₂) g r ∈ offChains R W B (K ∩ L))
    (hc₁ : θ.totalCap (n + 1) n₁ (subdivisions μ r) ∈ offChains R W B K)
    (hc₂ : θ.totalCap (n + 1) n₂ (subdivisions μ r) ∈ offChains R W B L)
    {b : TotalChains W R} (hb : b ∈ totalWithin R (Subtype.val ⁻¹' B))
    (hcap : θ.totalBoundary (θ.totalCap (n + 1) g.1 (subdivisions μ r)) =
      b - θ.totalCap (n + 1) (θ.inv.totalCoboundary (alternate g.1)) (subdivisions μ r)) :
    ∃ w, θ.coneDefect μ c (d₂.1 + n₂, w) r ∈ offChains R W B K ∧
      θ.coneDefect μ c (d₂.1 + n₂, w) r ∈ offChains R W B L := by
  have hsum' : θ.totalCap (n + 1) n₁ (subdivisions μ r) + θ.totalCap (n + 1) n₂ (subdivisions μ r) =
      θ.totalCap (n + 1) d₁.1 (subdivisions μ r) - θ.totalCap (n + 1) d₂.1 (subdivisions μ r) -
        θ.totalCap (n + 1) (θ.inv.totalCoboundary (alternate g.1)) (subdivisions μ r) := by
    rw [← LinearMap.add_apply, ← totalCap_add, hsum, totalCap_sub, totalCap_sub,
      LinearMap.sub_apply, LinearMap.sub_apply]
  have hu : θ.coneDefect μ (d₁ - d₂) g r =
      θ.coneSeq μ d₁ r - θ.coneSeq μ d₂ r - θ.totalBoundary (θ.coneSeq μ g r) -
        θ.totalCap (n + 1) g.1 (subdivisions μ r) := by
    rw [coneDefect, coneSeq_sub]
  have hdu : θ.totalBoundary (θ.coneDefect μ (d₁ - d₂) g r) =
      -(θ.coneDefect μ c d₁ r + θ.totalCap (n + 1) n₁ (subdivisions μ r) + b) +
        (θ.coneDefect μ c d₂ r - θ.totalCap (n + 1) n₂ (subdivisions μ r)) := by
    rw [hu, map_sub, map_sub, map_sub, totalBoundary_totalBoundary, sub_zero, hcap,
      eq_sub_of_add_eq hsum', coneDefect, coneDefect]
    abel
  obtain ⟨y, hy⟩ := θ.exists_sub_totalBoundary_mem_sup hK hL hg (by
    rw [hdu]
    exact Submodule.mem_sup.2 ⟨_, neg_mem (add_mem (add_mem h₁ hc₁) (totalWithin_le_offChains hb)),
      _, sub_mem h₂ hc₂, rfl⟩)
  obtain ⟨s₁, hs₁, s₂, hs₂, hs⟩ := Submodule.mem_sup.1 hy
  obtain ⟨w, hw⟩ := θ.exists_coneSeq_eq (μ := μ) (d₂.1 + n₂) (θ.coneSeq μ d₂ r + s₂) r
  have hdef : θ.coneDefect μ c (d₂.1 + n₂, w) r = θ.coneSeq μ c r -
      (θ.totalBoundary (θ.coneSeq μ d₂ r) + θ.totalBoundary s₂) -
      (θ.totalCap (n + 1) d₂.1 (subdivisions μ r) + θ.totalCap (n + 1) n₂ (subdivisions μ r)) := by
    rw [coneDefect, hw, map_add, totalCap_add, LinearMap.add_apply]
  refine ⟨w, ?_, ?_⟩
  · have hs' : θ.totalBoundary s₂ =
        θ.totalBoundary (θ.coneDefect μ (d₁ - d₂) g r) - θ.totalBoundary s₁ := by
      rw [eq_sub_iff_add_eq, ← map_add, add_comm, hs, map_sub, totalBoundary_totalBoundary,
        sub_zero]
    have h : θ.coneDefect μ c (d₂.1 + n₂, w) r = θ.coneDefect μ c d₁ r + θ.totalBoundary s₁ +
        θ.totalCap (n + 1) n₁ (subdivisions μ r) + b := by
      rw [hdef, hs', hdu, coneDefect, coneDefect]
      abel
    rw [h]
    exact add_mem (add_mem (add_mem h₁ (θ.totalBoundary_mem_offChains hs₁)) hc₁)
      (totalWithin_le_offChains hb)
  · have h : θ.coneDefect μ c (d₂.1 + n₂, w) r = θ.coneDefect μ c d₂ r - θ.totalBoundary s₂ -
        θ.totalCap (n + 1) n₂ (subdivisions μ r) := by
      rw [hdef, coneDefect]
      abel
    rw [h]
    exact sub_mem (sub_mem h₂ (θ.totalBoundary_mem_offChains hs₂)) hc₂

/-- The Mayer–Vietoris step for the cone. -/
lemma IsConeNull.union [T2Space X] (hW : IsOpen W)
    (hμ : (EdgeTwist.trivial X R).boundary n μ ∈ twistedWithin R B n)
    (hK : IsCompact K) (hL : IsCompact L)
    (h₁ : θ.IsConeNull μ B K c) (h₂ : θ.IsConeNull μ B L c)
    (hlow : ∀ e, θ.IsConeCycle μ B (K ∩ L) e → θ.IsConeNull μ B (K ∩ L) e) :
    θ.IsConeNull μ B (K ∪ L) c := by
  obtain ⟨d₁, hd₁, hN₁, hS₁⟩ := h₁
  obtain ⟨d₂, hd₂, hN₂, hS₂⟩ := h₂
  obtain ⟨g, hg, hn, hgS⟩ : θ.IsConeNull μ B (K ∩ L) (d₁ - d₂) := by
    refine hlow _ ⟨sub_mem hd₁ hd₂, ?_, ?_⟩
    · rw [Prod.fst_sub, map_sub, map_sub, ← sub_sub_sub_cancel_left _ _ c.1]
      exact sub_mem (totalZero_anti inter_subset_right hN₂) (totalZero_anti inter_subset_left hN₁)
    · filter_upwards [hS₁, hS₂] with r h₁ h₂
      convert sub_mem (offChains_anti (L := L) inter_subset_right h₂)
        (offChains_anti (L := K) inter_subset_left h₁) using 1
      simp only [coneDefect, coneSeq_sub, Prod.fst_sub, map_sub, totalCap_sub, LinearMap.sub_apply]
      abel
  rw [Prod.fst_sub] at hn
  obtain ⟨n₁, n₂, hn₁, hn₂, hsum, hz₁, -⟩ := exists_add_of_mem_totalZero_inter hK hL hn
  have hnA : n₁ ∈ coneCochains R W :=
    coneCochains_of_le hz₁ (sub_mem (sub_mem hd₁ hd₂)
      (totalCoboundary_mem_coneCochains _ (alternate_mem_coneCochains hg)))
  set ψ := d₁.1 - θ.inv.totalCoboundary (alternate g.1) - n₁ with hψ
  have hψA : ψ ∈ coneCochains R W := sub_mem (sub_mem hd₁
    (totalCoboundary_mem_coneCochains _ (alternate_mem_coneCochains hg))) hnA
  have hψ' : ψ = d₂.1 + n₂ := by
    rw [hψ, sub_eq_iff_eq_add, add_assoc, add_comm n₂, hsum]
    abel
  have hψK : c.1 - θ.inv.totalCoboundary (alternate ψ) ∈ totalZero R W K := by
    rw [hψ, map_sub, map_sub, map_sub, map_sub, totalCoboundary_alternate_twice, sub_zero,
      sub_sub_eq_add_sub, add_sub_right_comm]
    exact add_mem hN₁ (totalCoboundary_mem_totalZero _ (alternate_mem_totalZero hn₁))
  have hψL : c.1 - θ.inv.totalCoboundary (alternate ψ) ∈ totalZero R W L := by
    rw [hψ', map_add, map_add, ← sub_sub]
    exact sub_mem hN₂ (totalCoboundary_mem_totalZero _ (alternate_mem_totalZero hn₂))
  obtain ⟨rK, hrK⟩ := θ.eventually_coneDefect_mem hW hμ hK.isClosed hψA hψK
  obtain ⟨rL, hrL⟩ := θ.eventually_coneDefect_mem hW hμ hL.isClosed hψA hψL
  obtain ⟨r₀, hr₁, hr₂, hgr, hc₁, hc₂, hcap, hK₀, hL₀⟩ := (hS₁.and (hS₂.and (hgS.and
    ((θ.eventually_totalCap_mem_offChains (μ := μ) (B := B) hK.isClosed hn₁).and
      ((θ.eventually_totalCap_mem_offChains (μ := μ) (B := B) hL.isClosed hn₂).and
        ((θ.eventually_totalBoundary_totalCap (μ := μ) hW hg.1).and
          ((eventually_ge_atTop rK).and (eventually_ge_atTop rL)))))))).exists
  obtain ⟨w, hK', hL'⟩ := θ.exists_coneDefect_mem_union hK.isClosed hL.isClosed hsum hr₁ hr₂
    hgr hc₁.1 hc₂.1 (θ.totalCap_mem_within _ (boundary_subdivisions_mem hμ r₀)) hcap.1
  rw [← hψ'] at hK' hL'
  refine ⟨(ψ, w), hψA, by rw [totalZero_union]; exact ⟨hψK, hψL⟩,
    eventually_atTop.2 ⟨r₀, fun r hr ↦ ?_⟩⟩
  rw [offChains_union]
  exact ⟨hrK w K subset_rfl r₀ hK₀ r hr hK', hrL w L subset_rfl r₀ hL₀ r hr hL'⟩

variable (μ) in
/-- The local theory of the cone. -/
def capTheory [T2Space X] [CompactSpace X] (hW : IsOpen W)
    (hμ : (EdgeTwist.trivial X R).boundary n μ ∈ twistedWithin R B n) :
    VanishingTheory.{0, 0} X where
  Cls := (AnySimplex W → R) × TotalChains W R
  IsCycle K c := θ.IsConeCycle μ B K c
  IsNull K c := θ.IsConeNull μ B K c
  Lower L := ∀ e, θ.IsConeCycle μ B L e → θ.IsConeNull μ B L e
  isCycle_mono _ _ _ h hc := hc.mono θ h
  isNull_mono _ _ _ h hc := hc.mono θ h
  isNull_empty _ := ⟨0, zero_mem _, by rw [totalZero_empty]; trivial,
    .of_forall fun _ ↦ by rw [offChains_empty]; trivial⟩
  isNull_nhds _ _ hK hc := (hc.exists_isOpen θ hW hμ hK).imp fun _ hU ↦
    ⟨hU.1, hU.2.1, fun _ _ hLU _ ↦ hU.2.2.mono θ hLU⟩
  isNull_union _ _ _ hK hL _ h₁ h₂ hlow := h₁.union θ hW hμ hK hL h₂ hlow

/-- At a point outside `W` the cone is acyclic. -/
theorem isAcyclicOn_singleton_of_notMem [T2Space X] [CompactSpace X] (hW : IsOpen W)
    (hμ : (EdgeTwist.trivial X R).boundary n μ ∈ twistedWithin R B n) {x : X} (hx : x ∉ W) :
    (θ.capTheory μ hW hμ).IsAcyclicOn {x} := by
  intro c hc
  refine ⟨0, zero_mem _, ?_, .of_forall fun r p _ ↦ Or.inl ?_⟩
  · simpa using totalZero_anti (singleton_subset_iff.2 (show x ∈ Wᶜ from hx)) hc.1.1
  · rintro _ ⟨t, rfl⟩
    exact fun h ↦ hx (mem_singleton_iff.1 h ▸ (p.2 t).2)

/-- The cone is acyclic on every compact set if it is so at the points of `W` and the space
embeds into a Euclidean space near each point. -/
theorem capTheory_isAcyclicOn [T2Space X] [CompactSpace X] (hW : IsOpen W)
    (hμ : (EdgeTwist.trivial X R).boundary n μ ∈ twistedWithin R B n)
    (hloc : ∀ x : X, ∃ U ∈ 𝓝 x, ∃ (m : ℕ) (f : X → Fin m → ℝ), ContinuousOn f U ∧ InjOn f U)
    (hpt : ∀ x ∈ W, (θ.capTheory μ hW hμ).IsAcyclicOn {x}) (hK : IsCompact K) :
    (θ.capTheory μ hW hμ).IsAcyclicOn K :=
  (θ.capTheory μ hW hμ).isAcyclicOn_of_forall_singleton (fun _ _ h ↦ h) hK
    (fun x _ ↦ (em (x ∈ W)).elim (hpt x) (θ.isAcyclicOn_singleton_of_notMem hW hμ))
    fun x _ ↦ hloc x

end EdgeTwist

end Canon
