import Canon.Other.Proofs.Lemmas.Topology.CompactVanishing
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Twisted.Homology

/-!
# Classes of a pair on compact sets

For a subset `B` of a space `X`, the chains of `X` modulo those missing a set `K` and those lying
in `B`. They satisfy Mayer–Vietoris and continuity on compact sets, so classes that vanish at
points vanish on compact sets, and classes prescribed compatibly at points glue.

## Main results

* `Canon.isRelNull_union`
* `Canon.isRelNull_of_forall_singleton`
* `Canon.isRelAcyclicAbove_of_forall_singleton`
* `Canon.exists_isRelCycle_of_local`
-/

noncomputable section

open Finsupp Set Filter Topology

namespace Canon

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] {B K L : Set X} {n : ℕ}

/-- The boundary for the trivial twist. -/
abbrev chainBoundary (X : Type) [TopologicalSpace X] (R : Type) [CommRing R] (n : ℕ) :
    TwistedChains X R (n + 1) →ₗ[R] TwistedChains X R n :=
  (EdgeTwist.trivial X R).boundary n

/-- The chains on simplices that miss `K` or lie in `B`. -/
def awayChains (R : Type) [CommRing R] (B K : Set X) (n : ℕ) :
    Submodule R (TwistedChains X R n) :=
  twistedWithin R Kᶜ n ⊔ twistedWithin R B n

/-- A chain is a cycle of the pair on `K`. -/
def IsRelCycle (B K : Set X) (c : TwistedChains X R (n + 1)) : Prop :=
  chainBoundary X R n c ∈ awayChains R B K n

/-- A chain is null in the pair on `K`. -/
def IsRelNull (B K : Set X) (c : TwistedChains X R n) : Prop :=
  ∃ w, c - chainBoundary X R n w ∈ awayChains R B K n

lemma awayChains_anti (h : K ⊆ L) : awayChains R B L n ≤ awayChains R B K n :=
  sup_le_sup_right (twistedWithin_mono (compl_subset_compl.2 h)) _

lemma awayChains_empty : awayChains R B ∅ n = ⊤ := by
  rw [awayChains, compl_empty, twistedWithin_univ, top_sup_eq]

lemma chainBoundary_mem_awayChains {c : TwistedChains X R (n + 1)}
    (hc : c ∈ awayChains R B K (n + 1)) : chainBoundary X R n c ∈ awayChains R B K n := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hc
  rw [map_add]
  exact Submodule.add_mem_sup ((EdgeTwist.trivial X R).boundary_mem_within ha)
    ((EdgeTwist.trivial X R).boundary_mem_within hb)

/-- The chains missing a union of two sets are those missing both. -/
lemma awayChains_union :
    awayChains R B (K ∪ L) n = awayChains R B K n ⊓ awayChains R B L n := by
  simp only [awayChains, twistedWithin, ← supported_union, ← supported_inter]
  congr 1
  ext σ
  simp only [compl_union, mem_union, mem_inter_iff, mem_ofPred_eq, subset_inter_iff]
  tauto

/-- Membership in the chains missing a set, from a compact set carrying the chain. -/
lemma exists_isOpen_mem_awayChains [T2Space X] {c : TwistedChains X R n}
    (hc : c ∈ awayChains R B K n) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ c ∈ awayChains R B U n := by
  classical
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hc
  refine ⟨(⋃ σ ∈ a.support, range σ)ᶜ, IsClosed.isOpen_compl
    (self := (a.support.isCompact_biUnion fun σ _ ↦ isCompact_range σ.continuous).isClosed),
    fun x hx h ↦ ?_, Submodule.add_mem_sup (fun σ hσ ↦ ?_) hb⟩
  · obtain ⟨σ, hσ, hxσ⟩ := mem_iUnion₂.1 h
    exact ha hσ hxσ hx
  · simp only [mem_ofPred_eq, compl_compl]
    exact subset_biUnion_of_mem (u := fun σ : SingularSimplex X n ↦ range σ) hσ

lemma IsRelCycle.mono (h : K ⊆ L) {c : TwistedChains X R (n + 1)} (hc : IsRelCycle B L c) :
    IsRelCycle B K c :=
  awayChains_anti h hc

lemma IsRelNull.mono (h : K ⊆ L) {c : TwistedChains X R n} (hc : IsRelNull B L c) :
    IsRelNull B K c :=
  hc.imp fun _ hw ↦ awayChains_anti h hw

lemma IsRelNull.add {c d : TwistedChains X R n} (hc : IsRelNull B K c) (hd : IsRelNull B K d) :
    IsRelNull B K (c + d) := by
  obtain ⟨v, hv⟩ := hc
  obtain ⟨w, hw⟩ := hd
  exact ⟨v + w, by rw [map_add, add_sub_add_comm]; exact add_mem hv hw⟩

lemma IsRelNull.smul {c : TwistedChains X R n} (a : R) (hc : IsRelNull B K c) :
    IsRelNull B K (a • c) := by
  obtain ⟨w, hw⟩ := hc
  exact ⟨a • w, by rw [map_smul, ← smul_sub]; exact Submodule.smul_mem _ _ hw⟩

lemma IsRelNull.sub {c d : TwistedChains X R n} (hc : IsRelNull B K c) (hd : IsRelNull B K d) :
    IsRelNull B K (c - d) := by
  simpa [sub_eq_add_neg] using hc.add (hd.smul (-1))

lemma isRelNull_empty (c : TwistedChains X R n) : IsRelNull B ∅ c :=
  ⟨0, by rw [awayChains_empty]; trivial⟩

/-- Being null spreads to nearby sets. -/
lemma IsRelNull.exists_isOpen [T2Space X] {c : TwistedChains X R n} (hc : IsRelNull B K c) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ IsRelNull B U c := by
  obtain ⟨w, hw⟩ := hc
  obtain ⟨U, hUo, hKU, hU⟩ := exists_isOpen_mem_awayChains hw
  exact ⟨U, hUo, hKU, w, hU⟩

/-- Being a cycle spreads to nearby sets. -/
lemma IsRelCycle.exists_isOpen [T2Space X] {c : TwistedChains X R (n + 1)}
    (hc : IsRelCycle B K c) : ∃ U, IsOpen U ∧ K ⊆ U ∧ IsRelCycle B U c :=
  exists_isOpen_mem_awayChains hc

/-- A chain missing the intersection of two closed sets, whose boundary splits into one part
missing each, splits so after adding a boundary. -/
lemma exists_sub_boundary_mem_awayChains_sup (hK : IsClosed K) (hL : IsClosed L)
    {c : TwistedChains X R (n + 1)} (hc : c ∈ awayChains R B (K ∩ L) (n + 1))
    (hdc : chainBoundary X R n c ∈ awayChains R B K n ⊔ awayChains R B L n) :
    ∃ w, c - chainBoundary X R (n + 1) w ∈
      awayChains R B K (n + 1) ⊔ awayChains R B L (n + 1) := by
  let θ := EdgeTwist.trivial X R
  let U : Fin 3 → Set X := ![Kᶜ, Lᶜ, B]
  have hsmall : ∀ m, twistedSmall R U m = awayChains R B K m ⊔ awayChains R B L m := fun m ↦ by
    simp only [awayChains, twistedWithin, twistedSmall, ← supported_union]
    congr 1
    ext σ
    simp only [U, Fin.exists_fin_succ, mem_union, mem_ofPred_eq]
    simp
    tauto
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hc
  have hcov : a ∈ twistedWithin R (⋃ i : Bool, cond i Kᶜ Lᶜ) (n + 1) := fun σ hσ ↦
    Set.Subset.trans (ha hσ) fun x hx ↦ by
      rw [mem_iUnion]
      rcases not_and_or.1 hx with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩
  obtain ⟨r, hr⟩ := (θ.eventually_iterate_subdivide_mem_of_within
    (U := fun i : Bool ↦ cond i Kᶜ Lᶜ)
    (fun i ↦ by cases i <;> simp [hK.isOpen_compl, hL.isOpen_compl]) hcov).exists
  refine ⟨θ.iterateHomotopy (n + 1) r (a + b), ?_⟩
  rw [← hsmall] at hdc ⊢
  have hb' : (θ.subdivide (n + 1) ^ r) b ∈ twistedSmall R U (n + 1) := by
    have : b ∈ twistedSmall R U (n + 1) := fun σ hσ ↦ ⟨2, hb hσ⟩
    clear hr
    induction r with
    | zero => simpa using this
    | succ r ih => rw [pow_succ', Module.End.mul_apply]; exact θ.subdivide_mem_small ih
  have ha' : (θ.subdivide (n + 1) ^ r) a ∈ twistedSmall R U (n + 1) :=
    by
      refine Finsupp.supported_mono ?_ hr
      rintro σ ⟨(_ | _), hi⟩
      · exact ⟨1, hi⟩
      · exact ⟨0, hi⟩
  have h := θ.boundary_iterateHomotopy r (a + b)
  rw [← eq_sub_iff_add_eq] at h
  rw [show chainBoundary X R (n + 1) _ = _ from h, sub_sub, sub_sub_cancel, map_add]
  exact add_mem (add_mem ha' hb') (θ.iterateHomotopy_mem_small r hdc)

/-- The vanishing needed on intersections in degree `n`: cycles one degree up are null. -/
def IsRelAcyclicAbove (R : Type) [CommRing R] (B K : Set X) (n : ℕ) : Prop :=
  ∀ c : TwistedChains X R (n + 1), IsRelCycle B K c → IsRelNull B K c

/-- The Mayer–Vietoris step. -/
theorem isRelNull_union [T2Space X] (hK : IsCompact K) (hL : IsCompact L)
    {c : TwistedChains X R n} (h₁ : IsRelNull B K c) (h₂ : IsRelNull B L c)
    (hlow : IsRelAcyclicAbove R B (K ∩ L) n) : IsRelNull B (K ∪ L) c := by
  obtain ⟨v, hv⟩ := h₁
  obtain ⟨w, hw⟩ := h₂
  have hsplit : chainBoundary X R n (v - w) ∈ awayChains R B K n ⊔ awayChains R B L n := by
    rw [map_sub, show chainBoundary X R n v - chainBoundary X R n w =
      -(c - chainBoundary X R n v) + (c - chainBoundary X R n w) by abel]
    exact Submodule.add_mem_sup (neg_mem hv) hw
  have hle : awayChains R B K n ⊔ awayChains R B L n ≤ awayChains R B (K ∩ L) n :=
    sup_le (awayChains_anti inter_subset_left) (awayChains_anti inter_subset_right)
  obtain ⟨e, he⟩ := hlow (v - w) (hle hsplit)
  obtain ⟨e', he'⟩ := exists_sub_boundary_mem_awayChains_sup hK.isClosed hL.isClosed he
    (by rwa [map_sub, EdgeTwist.boundary_boundary, sub_zero])
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 he'
  refine ⟨v - a, ?_⟩
  rw [awayChains_union]
  refine ⟨?_, ?_⟩
  · rw [map_sub, sub_sub_eq_add_sub, add_sub_right_comm]
    exact add_mem hv (chainBoundary_mem_awayChains ha)
  · have hva : v - a = w + b + chainBoundary X R (n + 1) e + chainBoundary X R (n + 1) e' := by
      rw [sub_eq_iff_eq_add, show w + b + chainBoundary X R (n + 1) e +
        chainBoundary X R (n + 1) e' + a = w + (a + b) + chainBoundary X R (n + 1) e +
          chainBoundary X R (n + 1) e' by abel, hab]
      abel
    rw [hva, map_add, map_add, map_add, EdgeTwist.boundary_boundary, EdgeTwist.boundary_boundary,
      add_zero, add_zero, ← sub_sub]
    exact sub_mem hw (chainBoundary_mem_awayChains hb)

/-- The theory in degree `n + 1`. -/
def pairTheory [T2Space X] (R : Type) [CommRing R] (B : Set X) (n : ℕ) :
    VanishingTheory.{0, 0} X where
  Cls := TwistedChains X R (n + 1)
  IsCycle K c := IsRelCycle B K c
  IsNull K c := IsRelNull B K c
  Lower L := IsRelAcyclicAbove R B L (n + 1)
  isCycle_mono _ _ _ h hc := hc.mono h
  isNull_mono _ _ _ h hc := hc.mono h
  isNull_empty := isRelNull_empty
  isNull_nhds _ _ _ hc := hc.exists_isOpen.imp fun _ hU ↦
    ⟨hU.1, hU.2.1, fun _ _ hL _ ↦ hU.2.2.mono hL⟩
  isNull_union _ _ _ hK hL _ h₁ h₂ hlow := isRelNull_union hK hL h₁ h₂ hlow

/-- All degrees from `n` on, as one theory whose condition on intersections is its own
acyclicity. -/
def pairTheoryFrom [T2Space X] (R : Type) [CommRing R] (B : Set X) (n : ℕ) :
    VanishingTheory.{0, 0} X where
  Cls := Σ j : ℕ, TwistedChains X R (n + j + 1)
  IsCycle K c := IsRelCycle B K c.2
  IsNull K c := IsRelNull B K c.2
  Lower L := ∀ j, IsRelAcyclicAbove R B L (n + j)
  isCycle_mono _ _ _ h hc := hc.mono h
  isNull_mono _ _ _ h hc := hc.mono h
  isNull_empty c := isRelNull_empty c.2
  isNull_nhds _ _ _ hc := hc.exists_isOpen.imp fun _ hU ↦
    ⟨hU.1, hU.2.1, fun _ _ hL _ ↦ hU.2.2.mono hL⟩
  isNull_union _ _ c hK hL _ h₁ h₂ hlow := isRelNull_union hK hL h₁ h₂ (hlow (c.1 + 1))

/-- Vanishing above a degree at points gives it on compact sets, in a space that embeds into
Euclidean spaces near each point. -/
theorem isRelAcyclicAbove_of_forall_singleton [T2Space X] (hK : IsCompact K)
    (hpt : ∀ x ∈ K, ∀ j, IsRelAcyclicAbove R B {x} (n + j))
    (hloc : ∀ x ∈ K, ∃ U ∈ 𝓝 x, ∃ (m : ℕ) (f : X → Fin m → ℝ),
      ContinuousOn f U ∧ InjOn f U) (j : ℕ) : IsRelAcyclicAbove R B K (n + j) := by
  have h := (pairTheoryFrom R B n).isAcyclicOn_of_forall_singleton (K := K)
    (fun L _ hL i c hc ↦ hL ⟨i, c⟩ hc) hK (fun x hx c hc ↦ hpt x hx c.1 c.2 hc) hloc
  exact fun c hc ↦ h ⟨j, c⟩ hc

/-- A class is null on a compact set when it is so at its points, if the degree above vanishes on
all smaller compact sets. -/
theorem isRelNull_of_forall_singleton [T2Space X] (hK : IsCompact K)
    {c : TwistedChains X R (n + 1)} (hc : IsRelCycle B K c)
    (hpt : ∀ x ∈ K, IsRelNull B {x} c)
    (habove : ∀ L, IsCompact L → L ⊆ K → IsRelAcyclicAbove R B L (n + 1)) : IsRelNull B K c :=
  (pairTheory R B n).isNull_of_forall_singleton hK hc hpt habove

/-- Classes given near each point that agree at common points glue on a compact set. -/
theorem exists_isRelCycle_of_local [T2Space X] (hK : IsCompact K)
    (s : X → TwistedChains X R (n + 1))
    (hloc : ∀ x ∈ K, ∃ N ∈ 𝓝 x, ∃ c, IsRelCycle B N c ∧
      ∀ y ∈ N, y ∈ K → IsRelNull B {y} (c - s y))
    (habove : ∀ L, IsCompact L → L ⊆ K → IsRelAcyclicAbove R B L (n + 1)) :
    ∃ c, IsRelCycle B K c ∧ ∀ x ∈ K, IsRelNull B {x} (c - s x) := by
  classical
  choose! N hN c₀ hc₀ hs₀ using hloc
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover (fun x ↦ interior (N x)) fun x hx ↦
    interior_mem_nhds.2 (hN x hx)
  obtain ⟨C, hCc, hCU, hKC⟩ := hK.finite_compact_cover t (fun x ↦ interior (N x))
    (fun x _ ↦ isOpen_interior) ht
  suffices ∀ u ⊆ t, ∃ c, IsRelCycle B (⋃ x ∈ u, C x) c ∧
      ∀ y ∈ ⋃ x ∈ u, C x, IsRelNull B {y} (c - s y) by
    obtain ⟨c, hc, hs⟩ := this t subset_rfl
    rw [← hKC] at hc hs
    exact ⟨c, hc, hs⟩
  intro u
  induction u using Finset.induction_on with
  | empty => exact fun _ ↦ ⟨0, by simp [IsRelCycle, awayChains_empty], by simp⟩
  | insert i u _ ih =>
    intro hu
    rw [Finset.insert_subset_iff] at hu
    obtain ⟨c₁, hc₁, hs₁⟩ := ih hu.2
    have hCK : ∀ j ∈ t, C j ⊆ K := fun j hj ↦
      hKC.symm ▸ subset_biUnion_of_mem (u := C) hj
    set A := C i
    set A' := ⋃ x ∈ u, C x
    have hA : IsCompact A := hCc i
    have hA' : IsCompact A' := u.finite_toSet.isCompact_biUnion fun x _ ↦ hCc x
    have hcA : IsRelCycle B A (c₀ i) :=
      (hc₀ i (htK i hu.1)).mono ((hCU i).trans interior_subset)
    have hsA : ∀ y ∈ A, IsRelNull B {y} (c₀ i - s y) := fun y hy ↦
      hs₀ i (htK i hu.1) y (interior_subset (hCU i hy)) (hCK i hu.1 hy)
    have hcyc : IsRelCycle B (A ∩ A') (c₀ i - c₁) := by
      rw [IsRelCycle, map_sub]
      exact sub_mem (hcA.mono inter_subset_left) (hc₁.mono inter_subset_right)
    obtain ⟨w, hw⟩ := isRelNull_of_forall_singleton (hA.inter hA') hcyc
      (fun y hy ↦ by simpa using (hsA y hy.1).sub (hs₁ y hy.2))
      fun L hL hLA ↦ habove L hL ((hLA.trans inter_subset_left).trans (hCK i hu.1))
    obtain ⟨w', hw'⟩ := exists_sub_boundary_mem_awayChains_sup hA.isClosed hA'.isClosed hw
      (by
        rw [map_sub, EdgeTwist.boundary_boundary, sub_zero, map_sub]
        exact sub_mem (Submodule.mem_sup_left hcA) (Submodule.mem_sup_right hc₁))
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hw'
    have heq : c₀ i - a = c₁ + chainBoundary X R (n + 1) (w + w') + b := by
      rw [map_add, sub_eq_iff_eq_add, add_assoc _ b a, add_comm b a, hab]
      abel
    have hs : ∀ y ∈ A, IsRelNull B {y} (c₀ i - a - s y) := fun y hy ↦ by
      rw [sub_right_comm]
      exact (hsA y hy).sub ⟨0, by simpa using awayChains_anti (singleton_subset_iff.2 hy) ha⟩
    refine ⟨c₀ i - a, ?_, ?_⟩
    · rw [Finset.set_biUnion_insert, IsRelCycle, awayChains_union]
      refine ⟨?_, ?_⟩
      · rw [map_sub]
        exact sub_mem hcA (chainBoundary_mem_awayChains ha)
      · rw [heq, map_add, map_add, EdgeTwist.boundary_boundary, add_zero]
        exact add_mem hc₁ (chainBoundary_mem_awayChains hb)
    · rw [Finset.set_biUnion_insert]
      rintro y (hy | hy)
      · exact hs y hy
      · rw [heq, show c₁ + chainBoundary X R (n + 1) (w + w') + b - s y =
          (c₁ - s y) + (chainBoundary X R (n + 1) (w + w') + b) by abel]
        exact (hs₁ y hy).add ⟨w + w', by
          simpa using awayChains_anti (singleton_subset_iff.2 hy) hb⟩

end Canon
