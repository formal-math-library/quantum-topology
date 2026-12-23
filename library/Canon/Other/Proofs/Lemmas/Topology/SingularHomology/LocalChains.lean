import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.MayerVietoris

/-!
# Cycles and boundaries modulo the chains missing a subset

For a subset `A`, the chains of `X` modulo those lying in the complement of `A`: excision for them
and the Mayer–Vietoris step of the vanishing theorem for manifolds.
-/

noncomputable section

open Filter

namespace Canon

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ} {A B : Set X}

/-- A chain whose boundary misses `A`. -/
def IsCycleAway (A : Set X) (z : singularChains X n) : Prop :=
  (singularChainComplex X).d n (n - 1) z ∈ chainsWithin Aᶜ (n - 1)

/-- A chain that is a boundary up to a chain missing `A`. -/
def IsNullAway (A : Set X) (z : singularChains X n) : Prop :=
  ∃ a : singularChains X (n + 1), z - singularBoundary X n a ∈ chainsWithin Aᶜ n

lemma isCycleAway_succ {z : singularChains X (n + 1)} :
    IsCycleAway A z ↔ singularBoundary X n z ∈ chainsWithin Aᶜ n :=
  Iff.rfl

lemma isCycleAway_zero (z : singularChains X 0) : IsCycleAway A z := by
  simp [IsCycleAway]

lemma IsCycleAway.mono (h : A ⊆ B) {z : singularChains X n} (hz : IsCycleAway B z) :
    IsCycleAway A z :=
  chainsWithin_mono (Set.compl_subset_compl.2 h) hz

lemma IsNullAway.mono (h : A ⊆ B) {z : singularChains X n} (hz : IsNullAway B z) :
    IsNullAway A z :=
  hz.imp fun _ ha ↦ chainsWithin_mono (Set.compl_subset_compl.2 h) ha

lemma IsNullAway.add {z w : singularChains X n} (hz : IsNullAway A z) (hw : IsNullAway A w) :
    IsNullAway A (z + w) := by
  obtain ⟨a, ha⟩ := hz
  obtain ⟨b, hb⟩ := hw
  refine ⟨a + b, ?_⟩
  rw [map_add, add_sub_add_comm]
  exact add_mem ha hb

lemma IsNullAway.neg {z : singularChains X n} (hz : IsNullAway A z) : IsNullAway A (-z) := by
  obtain ⟨a, ha⟩ := hz
  refine ⟨-a, ?_⟩
  rw [map_neg, neg_sub_neg, ← neg_sub]
  exact neg_mem ha

lemma IsNullAway.sub {z w : singularChains X n} (hz : IsNullAway A z) (hw : IsNullAway A w) :
    IsNullAway A (z - w) :=
  sub_eq_add_neg z w ▸ hz.add hw.neg

lemma isNullAway_of_mem {z : singularChains X n} (hz : z ∈ chainsWithin Aᶜ n) : IsNullAway A z :=
  ⟨0, by simpa⟩

lemma isNullAway_boundary (a : singularChains X (n + 1)) :
    IsNullAway A (singularBoundary X n a) :=
  ⟨a, by simp⟩

lemma isNullAway_empty (z : singularChains X n) : IsNullAway (∅ : Set X) z :=
  isNullAway_of_mem (by simp [chainsWithin_univ])

lemma IsNullAway.exists_eq_boundary {z : singularChains X n} (hz : IsNullAway Set.univ z) :
    ∃ a, singularBoundary X n a = z := by
  obtain ⟨a, ha⟩ := hz
  rw [Set.compl_univ, chainsWithin_empty, AddSubgroup.mem_bot, sub_eq_zero] at ha
  exact ⟨a, ha.symm⟩

lemma IsNullAway.pushChain (f : C(X, Y)) {B : Set Y} (h : Set.MapsTo f Aᶜ Bᶜ)
    {z : singularChains X n} (hz : IsNullAway A z) : IsNullAway B (pushChain f n z) := by
  obtain ⟨a, ha⟩ := hz
  refine ⟨Canon.pushChain f (n + 1) a, ?_⟩
  rw [← pushChain_singularBoundary, ← map_sub]
  exact pushChain_mem_chainsWithin f h ha

lemma IsCycleAway.pushChain (f : C(X, Y)) {B : Set Y} (h : Set.MapsTo f Aᶜ Bᶜ)
    {z : singularChains X n} (hz : IsCycleAway A z) : IsCycleAway B (pushChain f n z) := by
  cases n with
  | zero => exact isCycleAway_zero _
  | succ n =>
    rw [isCycleAway_succ, ← pushChain_singularBoundary]
    exact pushChain_mem_chainsWithin f h (isCycleAway_succ.1 hz)

/-- A chain lying in `A` lies in a compact subset of `A`. -/
lemma exists_isCompact_chainsWithin {z : singularChains X n} (hz : z ∈ chainsWithin A n) :
    ∃ C, IsCompact C ∧ C ⊆ A ∧ z ∈ chainsWithin C n := by
  let H : AddSubgroup (singularChains X n) :=
    { carrier := {z | ∃ C, IsCompact C ∧ C ⊆ A ∧ z ∈ chainsWithin C n}
      zero_mem' := ⟨∅, isCompact_empty, Set.empty_subset _, zero_mem _⟩
      add_mem' := fun {z w} ⟨C, hC, hCA, hz⟩ ⟨D, hD, hDA, hw⟩ ↦
        ⟨C ∪ D, hC.union hD, Set.union_subset hCA hDA,
          add_mem (chainsWithin_mono Set.subset_union_left hz)
            (chainsWithin_mono Set.subset_union_right hw)⟩
      neg_mem' := fun {z} ⟨C, hC, hCA, hz⟩ ↦ ⟨C, hC, hCA, neg_mem hz⟩ }
  exact chainsOf_le (H := H)
    (fun σ hσ ↦ ⟨Set.range σ, isCompact_range σ.continuous, hσ, toChain_mem_chainsOf subset_rfl⟩) hz

section Small

variable {ι : Type*} {U : ι → Set X} {W : Set X}

lemma eventually_iterate_subdivideChain_mem_of_within (hU : ∀ i, IsOpen (U i))
    (hW : ∀ x ∈ W, ∃ i, x ∈ U i) {c : singularChains X n} (hc : c ∈ chainsWithin W n) :
    ∀ᶠ r in atTop, (subdivideChain X n)^[r] c ∈ smallChains U n := by
  obtain ⟨c', rfl⟩ := exists_pushChain_eq hc
  filter_upwards [eventually_iterate_subdivideChain_mem (U := fun i ↦ ((↑) : W → X) ⁻¹' U i)
    (fun i ↦ (hU i).preimage continuous_subtype_val) (fun x ↦ hW x x.2) c'] with r hr
  have e : ∀ r, (subdivideChain X n)^[r] (pushChain (subtypeInclusion W) n c') =
      pushChain (subtypeInclusion W) n ((subdivideChain W n)^[r] c') := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih, subdivideChain_pushChain, Function.iterate_succ_apply']
  rw [e]
  refine map_mem_of_mem_chainsOf _ (fun σ ⟨i, hσ⟩ ↦ ?_) hr
  rw [pushChain_toChain]
  refine toChain_mem_chainsOf ⟨i, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact hσ ⟨t, rfl⟩

/-- A chain lying in the union of an open family, with small boundary, is small up to a
boundary. -/
theorem exists_sub_boundary_mem_smallChains (hU : ∀ i, IsOpen (U i))
    (hW : ∀ x ∈ W, ∃ i, x ∈ U i) {c : singularChains X n} (hc : c ∈ chainsWithin W n)
    (hd : (singularChainComplex X).d n (n - 1) c ∈ smallChains U (n - 1)) :
    ∃ b, c - singularBoundary X n b ∈ smallChains U n := by
  obtain ⟨r, hr⟩ := (eventually_iterate_subdivideChain_mem_of_within hU hW hc).exists
  cases n with
  | zero =>
    refine ⟨0, ?_⟩
    rw [map_zero, sub_zero]
    have e : ∀ r, (subdivideChain X 0)^[r] c = c := fun r ↦ by
      induction r with
      | zero => rfl
      | succ r ih => rw [Function.iterate_succ_apply', ih, subdivideChain_zero]
    rwa [e] at hr
  | succ n =>
    suffices ∀ r, ∃ b, c - (subdivideChain X (n + 1))^[r] c - singularBoundary X (n + 1) b ∈
        smallChains U (n + 1) by
      obtain ⟨b, hb⟩ := this r
      refine ⟨b, ?_⟩
      have := add_mem hb hr
      rwa [sub_right_comm, sub_add_cancel] at this
    intro r
    clear hr
    induction r with
    | zero => exact ⟨0, by simp⟩
    | succ r ih =>
      obtain ⟨b, hb⟩ := ih
      set y := (subdivideChain X (n + 1))^[r] c with hy
      refine ⟨b + chainHomotopy X (n + 1) y, ?_⟩
      have hdy : singularBoundary X n y ∈ smallChains U n := by
        rw [hy, singularBoundary_iterate_subdivideChain]
        exact iterate_subdivideChain_mem_smallChains hd r
      have h := singularBoundary_chainHomotopy y
      rw [Function.iterate_succ_apply', map_add, ← hy]
      have key : c - subdivideChain X (n + 1) y -
          (singularBoundary X (n + 1) b + singularBoundary X (n + 1) (chainHomotopy X (n + 1) y)) =
          (c - y - singularBoundary X (n + 1) b) +
            chainHomotopy X n (singularBoundary X n y) := by
        linear_combination (norm := abel) -h
      rw [key]
      exact add_mem hb (chainHomotopy_mem_smallChains hdy)

end Small

section Excision

variable {U : Set X}

lemma chainRestriction_mem_preimage {c : singularChains X n} (hc : c ∈ chainsWithin A n) :
    chainRestriction U n c ∈ chainsWithin (((↑) : U → X) ⁻¹' A) n := by
  refine map_mem_of_mem_chainsOf _ (fun σ hσ ↦ ?_) hc
  rw [chainRestriction, evalChain_toChain]
  split_ifs with h
  · refine toChain_mem_chainsOf ?_
    rintro _ ⟨t, rfl⟩
    exact hσ ⟨t, rfl⟩
  · exact zero_mem _

/-- A chain whose boundary is small for an open set `O` and the complement of a closed subset of
`O` splits along them up to a boundary. -/
lemma exists_split_of_smallBoundary {O : Set X} (hO : IsOpen O) (hAc : IsClosed A) (hAO : A ⊆ O)
    {c : singularChains X n} (hd : (singularChainComplex X).d n (n - 1) c ∈
      smallChains (fun i : Bool ↦ cond i O Aᶜ) (n - 1)) :
    ∃ b, ∃ u ∈ chainsWithin O n, ∃ v ∈ chainsWithin Aᶜ n,
      u + v = c - singularBoundary X n b := by
  obtain ⟨b, hb⟩ := exists_sub_boundary_mem_smallChains (W := Set.univ)
    (bool_isOpen hO hAc.isOpen_compl)
    (fun x _ ↦ (em (x ∈ A)).elim (fun h ↦ ⟨true, hAO h⟩) fun h ↦ ⟨false, h⟩)
    (by rw [chainsWithin_univ]; exact AddSubgroup.mem_top c) hd
  exact ⟨b, mem_smallChains_pair hb⟩

/-- Excision: modulo the chains missing a closed set inside the interior of `U`, every cycle comes
from `U`. -/
theorem exists_pushChain_isNullAway_sub (hAc : IsClosed A) (hA : A ⊆ interior U)
    {z : singularChains X n} (hz : IsCycleAway A z) :
    ∃ z' : singularChains U n, IsCycleAway (((↑) : U → X) ⁻¹' A) z' ∧
      IsNullAway A (z - pushChain (subtypeInclusion U) n z') := by
  obtain ⟨b, u, hu, v, hv, huv⟩ := exists_split_of_smallBoundary isOpen_interior hAc hA
    (chainsWithin_le_smallChains (U := fun i : Bool ↦ cond i (interior U) Aᶜ) false hz)
  obtain ⟨z', hz'⟩ := exists_pushChain_eq (chainsWithin_mono interior_subset hu)
  refine ⟨z', ?_, b, ?_⟩
  · cases n with
    | zero => exact isCycleAway_zero _
    | succ n =>
      have h1 : singularBoundary X n u ∈ chainsWithin Aᶜ n := by
        have : u = z - singularBoundary X (n + 1) b - v := eq_sub_of_add_eq huv
        rw [this, map_sub, map_sub, singularBoundary_boundary, sub_zero]
        exact sub_mem hz (singularBoundary_mem_chainsWithin hv)
      rw [← hz', ← pushChain_singularBoundary] at h1
      have := chainRestriction_mem_preimage (U := U) h1
      rwa [chainRestriction_pushChain, Set.preimage_compl] at this
  · rw [hz', sub_right_comm, ← huv, add_sub_cancel_left]
    exact hv

/-- Excision: a chain in `U` that is null modulo the chains missing a closed set inside the
interior of `U` is so within `U`. -/
theorem IsNullAway.of_pushChain (hAc : IsClosed A) (hA : A ⊆ interior U)
    {z : singularChains U n} (hzc : IsCycleAway (((↑) : U → X) ⁻¹' A) z)
    (hz : IsNullAway A (Canon.pushChain (subtypeInclusion U) n z)) :
    IsNullAway (((↑) : U → X) ⁻¹' A) z := by
  -- first make the chain itself small, so that its boundary is compared inside the two open sets
  obtain ⟨b₀, z₁, hz₁, z₂, hz₂, hz12⟩ := exists_split_of_smallBoundary (X := U)
    (A := ((↑) : U → X) ⁻¹' A) (isOpen_interior.preimage continuous_subtype_val)
    (hAc.preimage continuous_subtype_val) (fun _ h ↦ hA h)
    (chainsWithin_le_smallChains
      (U := fun i : Bool ↦ cond i (((↑) : U → X) ⁻¹' interior U) (((↑) : U → X) ⁻¹' A)ᶜ) false hzc)
  have hnull : IsNullAway A (Canon.pushChain (subtypeInclusion U) n z₁) := by
    have e : z₁ = z - singularBoundary U n b₀ - z₂ := eq_sub_of_add_eq hz12
    rw [e, map_sub, map_sub, pushChain_singularBoundary]
    exact (hz.sub (isNullAway_boundary _)).sub
      (isNullAway_of_mem (pushChain_mem_chainsWithin _ (fun _ h ↦ h) hz₂))
  suffices IsNullAway (((↑) : U → X) ⁻¹' A) z₁ by
    have e : z = singularBoundary U n b₀ + (z₁ + z₂) := by rw [hz12, add_sub_cancel]
    rw [e]
    exact (isNullAway_boundary _).add (this.add (isNullAway_of_mem hz₂))
  obtain ⟨a, ha⟩ := hnull
  have hsmall : singularBoundary X n a ∈
      smallChains (fun i : Bool ↦ cond i (interior U) Aᶜ) n := by
    have e : singularBoundary X n a = Canon.pushChain (subtypeInclusion U) n z₁ -
        (Canon.pushChain (subtypeInclusion U) n z₁ - singularBoundary X n a) :=
      (sub_sub_cancel _ _).symm
    rw [e]
    exact sub_mem (chainsWithin_le_smallChains (U := fun i : Bool ↦ cond i (interior U) Aᶜ) true
      (pushChain_mem_chainsWithin _ (fun _ h ↦ h) hz₁))
      (chainsWithin_le_smallChains (U := fun i : Bool ↦ cond i (interior U) Aᶜ) false ha)
  obtain ⟨b, u, hu, v, hv, huv⟩ := exists_split_of_smallBoundary (c := a) isOpen_interior hAc hA
    hsmall
  obtain ⟨u', hu'⟩ := exists_pushChain_eq (chainsWithin_mono interior_subset hu)
  have key : Canon.pushChain (subtypeInclusion U) n (z₁ - singularBoundary U n u') ∈
      chainsWithin Aᶜ n := by
    rw [map_sub, pushChain_singularBoundary, hu',
      show singularBoundary X n u = singularBoundary X n a - singularBoundary X n v by
        rw [eq_sub_iff_add_eq, ← map_add, huv, map_sub, singularBoundary_boundary, sub_zero],
      sub_sub_eq_add_sub, add_comm, add_sub_assoc]
    exact add_mem (singularBoundary_mem_chainsWithin hv) ha
  refine ⟨u', ?_⟩
  have := chainRestriction_mem_preimage (U := U) key
  rwa [chainRestriction_pushChain, Set.preimage_compl] at this

end Excision

/-- In degrees from `n` on, a cycle modulo the chains missing `A` is null there as soon as, in
degree `n`, it is so at every point of `A`. -/
def IsTopExact (n : ℕ) (A : Set X) : Prop :=
  ∀ (i : ℕ) (z : singularChains X i), n ≤ i → IsCycleAway A z →
    (i = n → ∀ x ∈ A, IsNullAway {x} z) → IsNullAway A z

private lemma isCycleAway_inter_sub {a b : singularChains X (n + 1)} {t : singularChains X n}
    (ha : singularBoundary X n a - t ∈ chainsWithin Aᶜ n)
    (hb : singularBoundary X n b - t ∈ chainsWithin Bᶜ n) : IsCycleAway (A ∩ B) (a - b) := by
  rw [isCycleAway_succ, map_sub, ← sub_sub_sub_cancel_right _ _ t, Set.compl_inter]
  exact sub_mem (chainsWithin_mono Set.subset_union_left ha)
    (chainsWithin_mono Set.subset_union_right hb)

/-- Chains with a given boundary modulo the chains missing two closed sets glue to one for their
union, when their difference is null modulo the chains missing the intersection. -/
theorem IsNullAway.exists_glue {a b : singularChains X (n + 1)} (hab : IsNullAway (A ∩ B) (a - b))
    (hA : IsClosed A) (hB : IsClosed B) {t : singularChains X n}
    (ha : singularBoundary X n a - t ∈ chainsWithin Aᶜ n)
    (hb : singularBoundary X n b - t ∈ chainsWithin Bᶜ n) :
    ∃ c, singularBoundary X n c - t ∈ chainsWithin (A ∪ B)ᶜ n ∧
      IsNullAway A (c - a) ∧ IsNullAway B (c - b) := by
  let U : Bool → Set X := fun j ↦ cond j Aᶜ Bᶜ
  obtain ⟨d, hd⟩ := hab
  obtain ⟨f, hf⟩ := exists_sub_boundary_mem_smallChains (U := U) (W := (A ∩ B)ᶜ)
    (bool_isOpen hA.isOpen_compl hB.isOpen_compl)
    (fun x hx ↦ by
      rcases not_and_or.1 hx with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩)
    hd (by
      show singularBoundary X n _ ∈ _
      rw [map_sub, singularBoundary_boundary, sub_zero, map_sub, ← sub_sub_sub_cancel_right _ _ t]
      exact sub_mem (chainsWithin_le_smallChains (U := U) true ha)
        (chainsWithin_le_smallChains (U := U) false hb))
  obtain ⟨u, hu, v, hv, huv⟩ := mem_smallChains_pair hf
  have e : a - u = b + v + singularBoundary X (n + 1) (d + f) := by
    rw [map_add]
    linear_combination (norm := abel) -huv
  refine ⟨a - u, ?_, ?_, ?_⟩
  · rw [Set.compl_union]
    refine mem_chainsWithin_inter ?_ ?_
    · rw [map_sub, sub_right_comm]
      exact sub_mem ha (singularBoundary_mem_chainsWithin hu)
    · rw [e, map_add, map_add, singularBoundary_boundary, add_zero, add_sub_right_comm]
      exact add_mem hb (singularBoundary_mem_chainsWithin hv)
  · rw [sub_sub_cancel_left]
    exact (isNullAway_of_mem hu).neg
  · rw [e, add_assoc, add_sub_cancel_left]
    exact (isNullAway_of_mem hv).add (isNullAway_boundary _)

/-- The Mayer–Vietoris step. -/
theorem IsTopExact.union (hA : IsTopExact n A) (hB : IsTopExact n B) (hAB : IsTopExact n (A ∩ B))
    (hAc : IsClosed A) (hBc : IsClosed B) : IsTopExact n (A ∪ B) := by
  intro i z hi hz hloc
  obtain ⟨a, ha⟩ := hA i z hi (hz.mono Set.subset_union_left)
    fun e x hx ↦ hloc e x (Or.inl hx)
  obtain ⟨b, hb⟩ := hB i z hi (hz.mono Set.subset_union_right)
    fun e x hx ↦ hloc e x (Or.inr hx)
  rw [← neg_sub, neg_mem_iff] at ha hb
  obtain ⟨c, hc, -, -⟩ := (hAB (i + 1) (a - b) (le_add_right hi) (isCycleAway_inter_sub ha hb)
    (fun h ↦ absurd h (by omega))).exists_glue hAc hBc ha hb
  exact ⟨c, by rwa [← neg_sub, neg_mem_iff]⟩

/-- Chains with a given boundary modulo the chains missing two closed sets glue to one for their
union, when their difference is null at the points of the intersection and the latter is exact. -/
theorem exists_glue_of_isTopExact
    (hA : IsClosed A) (hB : IsClosed B) (hAB : IsTopExact (n + 1) (A ∩ B))
    {a b : singularChains X (n + 1)} {t : singularChains X n}
    (ha : singularBoundary X n a - t ∈ chainsWithin Aᶜ n)
    (hb : singularBoundary X n b - t ∈ chainsWithin Bᶜ n)
    (hloc : ∀ x ∈ A ∩ B, IsNullAway {x} (a - b)) :
    ∃ c, singularBoundary X n c - t ∈ chainsWithin (A ∪ B)ᶜ n ∧
      (∀ x ∈ A, IsNullAway {x} (c - a)) ∧ ∀ x ∈ B, IsNullAway {x} (c - b) := by
  obtain ⟨c, hc, hca, hcb⟩ := (hAB (n + 1) (a - b) le_rfl (isCycleAway_inter_sub ha hb)
    fun _ ↦ hloc).exists_glue hA hB ha hb
  exact ⟨c, hc, fun x hx ↦ hca.mono (Set.singleton_subset_iff.2 hx),
    fun x hx ↦ hcb.mono (Set.singleton_subset_iff.2 hx)⟩

/-- Exactness passes from a family of closed sets stable under intersection to its finite
unions. -/
theorem isTopExact_biUnion {𝒦 : Set (Set X)} (hclosed : ∀ K ∈ 𝒦, IsClosed K)
    (hinter : ∀ K ∈ 𝒦, ∀ L ∈ 𝒦, K ∩ L ∈ 𝒦) (hexact : ∀ K ∈ 𝒦, IsTopExact n K) :
    ∀ l : List (Set X), (∀ K ∈ l, K ∈ 𝒦) → IsTopExact n (⋃ K ∈ l, K) := by
  intro l
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | _ m ih =>
    intro hl
    cases l with
    | nil => exact fun i z _ _ _ ↦ by simpa using isNullAway_empty z
    | cons K l =>
      have hK := hl K List.mem_cons_self
      have hrest : ∀ L ∈ l, L ∈ 𝒦 := fun L hL ↦ hl L (List.mem_cons_of_mem _ hL)
      have hm : l.length < m := by rw [← h]; exact Nat.lt_succ_self _
      have hu : (⋃ L ∈ K :: l, L) = K ∪ ⋃ L ∈ l, L := by simp [Set.iUnion_or, Set.iUnion_union_distrib]
      rw [hu]
      refine (hexact K hK).union (ih _ hm l rfl hrest) ?_ (hclosed K hK)
        ((List.finite_toSet l).isClosed_biUnion fun L hL ↦ hclosed L (hrest L hL))
      have e : K ∩ ⋃ L ∈ l, L = ⋃ L ∈ l.map (K ∩ ·), L := by
        ext x; simp
      rw [e]
      refine ih _ (by rwa [List.length_map]) _ rfl ?_
      simp only [List.mem_map]
      rintro _ ⟨L, hL, rfl⟩
      exact hinter K hK L (hrest L hL)

end Canon

end
