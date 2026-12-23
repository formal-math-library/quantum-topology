import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.LocalChains
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Prism
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Int.Basic

/-!
# Cochains that vanish on relative cycles

A real cochain which is closed on a set `O` may take the value zero on every chain in `S ⊆ O` with
boundary in `B`. This passes to unions of increasing families, along deformations in `O`, over open
covers by two sets and disjoint closed unions, and it is the condition for the cochain to be a
coboundary, on the simplices in `S`, of a cochain vanishing on those in `B`. When no more cycles
detect the relative cycles of `S` than there are cycles with dual cochains, these cycles detect
them.
-/

noncomputable section

open Set

namespace Canon

variable {X : Type} [TopologicalSpace X] {n : ℕ} {a : SingularSimplex X (n + 1) → ℝ}
  {B O S T U V : Set X}

/-- The cochain takes the value zero on the chains in `S` with boundary in `B`. -/
def VanishesOnRelCycles (a : SingularSimplex X (n + 1) → ℝ) (B S : Set X) : Prop :=
  ∀ z ∈ chainsWithin S (n + 1), singularBoundary X n z ∈ chainsWithin B n → evalChain a z = 0

/-- The cochain is zero on the boundaries of chains in `O`. -/
def IsClosedOn (a : SingularSimplex X (n + 1) → ℝ) (O : Set X) : Prop :=
  ∀ c ∈ chainsWithin O (n + 2), evalChain a (singularBoundary X (n + 1) c) = 0

theorem evalChain_eq_zero_of_mem_chainsWithin
    (hB : ∀ σ : SingularSimplex X (n + 1), range σ ⊆ B → a σ = 0)
    {c : singularChains X (n + 1)} (hc : c ∈ chainsWithin B (n + 1)) : evalChain a c = 0 :=
  AddSubgroup.mem_bot.1 <| map_mem_of_mem_chainsOf (evalChain a) (H := ⊥)
    (fun σ hσ ↦ by rw [AddSubgroup.mem_bot, evalChain_toChain, hB σ hσ]) hc

theorem VanishesOnRelCycles.mono (h : VanishesOnRelCycles a B S) (hTS : T ⊆ S) :
    VanishesOnRelCycles a B T :=
  fun z hz hzB ↦ h z (chainsWithin_mono hTS hz) hzB

/-- It is enough to look at compact subsets. -/
theorem VanishesOnRelCycles.of_isCompact
    (h : ∀ C, IsCompact C → C ⊆ S → VanishesOnRelCycles a B C) : VanishesOnRelCycles a B S :=
  fun z hz hzB ↦ by
    obtain ⟨C, hC, hCS, hzC⟩ := exists_isCompact_chainsWithin hz
    exact h C hC hCS z hzC hzB

/-- A deformation in `O` that keeps `B` in itself and ends in `T` carries the property back. -/
theorem VanishesOnRelCycles.of_deformation (hO : IsClosedOn a O)
    (hB : ∀ σ : SingularSimplex X (n + 1), range σ ⊆ B → a σ = 0)
    (h : VanishesOnRelCycles a B T) (K : C(X × ℝ, X))
    (h0 : ∀ x, K (x, 0) = x) (h1 : ∀ x ∈ S, K (x, 1) ∈ T) (hKO : ∀ x ∈ S, ∀ t, K (x, t) ∈ O)
    (hKB : ∀ x ∈ B, ∀ t, K (x, t) ∈ B) : VanishesOnRelCycles a B S := by
  intro z hz hzB
  let i1 : C(X, X × ℝ) := (ContinuousMap.id X).prodMk (ContinuousMap.const _ 1)
  let i0 : C(X, X × ℝ) := (ContinuousMap.id X).prodMk (ContinuousMap.const _ (0 : ℝ))
  have hP := congrArg (pushChain K (n + 1)) (singularBoundary_prismChain (X := X) 1 z)
  rw [pushChain_singularBoundary, map_sub, map_sub, ← pushChain_comp, ← pushChain_comp,
    show K.comp i0 = ContinuousMap.id X from ContinuousMap.ext h0, pushChain_id] at hP
  have hP0 : evalChain a (pushChain (K.comp i1) (n + 1) z - z -
      pushChain K (n + 1) (prismChain X 1 n (singularBoundary X n z))) = 0 := by
    rw [← hP]
    exact hO _ (pushChain_mem_chainsWithin K (fun p hp ↦ hKO p.1 hp.1 p.2)
      (prismChain_mem_chainsWithin 1 hz))
  have h2 : evalChain a (pushChain (K.comp i1) (n + 1) z) = 0 := by
    refine h _ (pushChain_mem_chainsWithin _ (fun x hx ↦ h1 x hx) hz) ?_
    rw [← pushChain_singularBoundary]
    exact pushChain_mem_chainsWithin _ (fun x hx ↦ hKB x hx 1) hzB
  have h3 : evalChain a (pushChain K (n + 1) (prismChain X 1 n (singularBoundary X n z))) = 0 :=
    evalChain_eq_zero_of_mem_chainsWithin hB
      (pushChain_mem_chainsWithin K (fun p hp ↦ hKB p.1 hp.1 p.2)
        (prismChain_mem_chainsWithin 1 hzB))
  rw [map_sub, map_sub, h2, h3] at hP0
  linarith

/-- A chain in the union of two open sets with boundary in the first splits along them up to the
boundary of a chain in the union. -/
theorem exists_split_in_union (hU : IsOpen U) (hV : IsOpen V) (hBU : B ⊆ U)
    {z : singularChains X (n + 1)} (hz : z ∈ chainsWithin (U ∪ V) (n + 1))
    (hzB : singularBoundary X n z ∈ chainsWithin B n) :
    ∃ p ∈ chainsWithin U (n + 1), ∃ q ∈ chainsWithin V (n + 1),
      ∃ b ∈ chainsWithin (U ∪ V) (n + 2), z = p + q + singularBoundary X (n + 1) b := by
  obtain ⟨z', rfl⟩ := exists_pushChain_eq hz
  let j : C(↥(U ∪ V), X) := subtypeInclusion (U ∪ V)
  let U' : Set ↥(U ∪ V) := j ⁻¹' U
  let V' : Set ↥(U ∪ V) := j ⁻¹' V
  have hd : singularBoundary _ n z' ∈ smallChains (fun i : Bool ↦ cond i U' V') n := by
    have e : singularBoundary _ n z' = chainRestriction (U ∪ V) n
        (singularBoundary X n (pushChain j (n + 1) z')) := by
      rw [← pushChain_singularBoundary]
      exact (chainRestriction_pushChain _ _).symm
    rw [e]
    exact chainsWithin_le_smallChains (fun i : Bool ↦ cond i U' V') true
      (chainRestriction_mem_preimage (chainsWithin_mono hBU hzB))
  have hopen : ∀ i : Bool, IsOpen (cond i U' V') :=
    bool_isOpen (hU.preimage j.continuous) (hV.preimage j.continuous)
  have hcov : ∀ x ∈ (univ : Set ↥(U ∪ V)), ∃ i : Bool, x ∈ cond i U' V' :=
    fun x _ ↦ x.2.elim (fun h ↦ ⟨true, h⟩) fun h ↦ ⟨false, h⟩
  obtain ⟨b, hb⟩ := exists_sub_boundary_mem_smallChains (n := n + 1)
    (U := fun i : Bool ↦ cond i U' V') (c := z') hopen hcov
    (by rw [chainsWithin_univ]; exact AddSubgroup.mem_top z') hd
  obtain ⟨p, hp, q, hq, hpq⟩ := mem_smallChains_pair hb
  refine ⟨pushChain j _ p, pushChain_mem_chainsWithin j (fun x hx ↦ hx) hp,
    pushChain j _ q, pushChain_mem_chainsWithin j (fun x hx ↦ hx) hq,
    pushChain j _ b, pushChain_mem j (fun x ↦ x.2) b, ?_⟩
  rw [← pushChain_singularBoundary, ← map_add, ← map_add, hpq, sub_add_cancel]

/-- In an open cover by `U ∪ V`, it is enough that each chain in `V` that completes one of `U` to
a relative cycle is worth one in `U`. -/
theorem VanishesOnRelCycles.union (hO : IsClosedOn a O) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V ⊆ O) (hBU : B ⊆ U) (h : VanishesOnRelCycles a B U)
    (hq : ∀ p ∈ chainsWithin U (n + 1), ∀ q ∈ chainsWithin V (n + 1),
      singularBoundary X n q ∈ chainsWithin (U ∩ V) n →
      singularBoundary X n (p + q) ∈ chainsWithin B n →
      ∃ q' ∈ chainsWithin U (n + 1),
        singularBoundary X n (q - q') ∈ chainsWithin B n ∧ evalChain a q = evalChain a q') :
    VanishesOnRelCycles a B (U ∪ V) := by
  intro z hz hzB
  obtain ⟨p, hp, q, hqV, b, hb, rfl⟩ := exists_split_in_union hU hV hBU hz hzB
  rw [map_add (singularBoundary X n), singularBoundary_boundary, add_zero] at hzB
  have hqU : singularBoundary X n q ∈ chainsWithin U n := by
    rw [map_add] at hzB
    simpa using sub_mem (chainsWithin_mono hBU hzB) (singularBoundary_mem_chainsWithin hp)
  obtain ⟨q', hq', hqB, hval⟩ := hq p hp q hqV
    (mem_chainsWithin_inter hqU (singularBoundary_mem_chainsWithin hqV)) hzB
  have h0 : evalChain a (p + q') = 0 := by
    refine h _ (add_mem hp hq') ?_
    have := sub_mem hzB hqB
    rwa [← map_sub, show p + q - (q - q') = p + q' by abel] at this
  rw [map_add, map_add, hO b (chainsWithin_mono hUV hb), hval, ← map_add, h0, add_zero]

/-- A reduced cycle in a contractible set bounds there. -/
theorem exists_boundary_eq_of_contractible {m : ℕ} [ContractibleSpace V]
    {z : singularChains X m} (hz : z ∈ chainsWithin V m) (hzc : z ∈ reducedCycles X m) :
    ∃ w ∈ chainsWithin V (m + 1), singularBoundary X m w = z := by
  obtain ⟨z', rfl⟩ := exists_pushChain_eq hz
  have := subsingleton_reducedHomology_of_contractible (X := V) (n := m)
  obtain ⟨w, hw⟩ := reducedClass_eq_zero.1 (Subsingleton.elim
    (reducedClass (⟨z', mem_reducedCycles_of_pushChain hzc⟩ : reducedCycles V m)) 0)
  exact ⟨_, pushChain_mem _ (fun x ↦ x.2) w, by rw [← pushChain_singularBoundary, hw]⟩

/-- A contractible `V` whose overlap with `U` has no reduced homology below the degree. -/
theorem VanishesOnRelCycles.union_of_contractible (hO : IsClosedOn a O) (hU : IsOpen U)
    (hV : IsOpen V) [ContractibleSpace V] (hUV : U ∪ V ⊆ O) (hBU : B ⊆ U)
    [Subsingleton (ReducedHomology ↥(U ∩ V) n)] (h : VanishesOnRelCycles a B U) :
    VanishesOnRelCycles a B (U ∪ V) := by
  refine h.union hO hU hV hUV hBU fun p hp q hq hqUV _ ↦ ?_
  obtain ⟨y, hy⟩ := exists_pushChain_eq hqUV
  obtain ⟨r, hr⟩ := reducedClass_eq_zero.1 (Subsingleton.elim (reducedClass
    (⟨y, mem_reducedCycles_of_pushChain (hy ▸ singularBoundary_mem_reducedCycles q)⟩ :
      reducedCycles _ n)) 0)
  let r' := pushChain (subtypeInclusion (U ∩ V)) (n + 1) r
  have hr' : r' ∈ chainsWithin (U ∩ V) (n + 1) := pushChain_mem _ (fun x ↦ x.2) r
  have hd : singularBoundary X n r' = singularBoundary X n q := by
    rw [← pushChain_singularBoundary, hr, hy]
  obtain ⟨e, he, hed⟩ := exists_boundary_eq_of_contractible
    (sub_mem hq (chainsWithin_mono inter_subset_right hr'))
    (show singularBoundary X n (q - r') = 0 by rw [map_sub, hd, sub_self])
  refine ⟨r', chainsWithin_mono inter_subset_left hr', by
    rw [map_sub, hd, sub_self]; exact zero_mem _,
    ?_⟩
  rw [← sub_eq_zero, ← map_sub, ← hed]
  exact hO e (chainsWithin_mono (subset_union_right.trans hUV) he)

/-- A contractible `V` whose overlap with `U` has cyclic reduced homology below the degree adds
one relative cycle. -/
theorem exists_relCycle_union_of_contractible (hU : IsOpen U) (hV : IsOpen V) [ContractibleSpace V]
    (hUV : U ∪ V ⊆ O) (hBU : B ⊆ U) [IsAddCyclic (ReducedHomology ↥(U ∩ V) n)] :
    ∃ D ∈ chainsWithin (U ∪ V) (n + 1), singularBoundary X n D ∈ chainsWithin B n ∧
      ∀ a : SingularSimplex X (n + 1) → ℝ, IsClosedOn a O → VanishesOnRelCycles a B U →
        evalChain a D = 0 → VanishesOnRelCycles a B (U ∪ V) := by
  obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := ReducedHomology ↥(U ∩ V) n)
  obtain ⟨⟨c, hc⟩, rfl⟩ := reducedClass_surjective g
  let γ := pushChain (subtypeInclusion (U ∩ V)) n c
  have hγ : γ ∈ chainsWithin (U ∩ V) n := pushChain_mem _ (fun x ↦ x.2) c
  obtain ⟨D₀, hD₀, hD₀γ⟩ := exists_boundary_eq_of_contractible
    (chainsWithin_mono inter_subset_right hγ) (pushChain_mem_reducedCycles _ hc)
  let N : AddSubgroup ℤ :=
    ((chainsWithin U (n + 1)).map (singularBoundary X n) ⊔ chainsWithin B n).comap
      (zmultiplesHom _ γ)
  obtain ⟨j, hj⟩ := Int.subgroup_cyclic N
  have hjN : j ∈ N := by rw [hj]; exact AddSubgroup.mem_closure_singleton_self j
  obtain ⟨_, ⟨C, hC, rfl⟩, b, hb, hCb⟩ := AddSubgroup.mem_sup.1 hjN
  simp only [zmultiplesHom_apply] at hCb
  refine ⟨j • D₀ - C, sub_mem (zsmul_mem (chainsWithin_mono subset_union_right hD₀) _)
    (chainsWithin_mono subset_union_left hC), ?_, fun a hO h hD ↦ ?_⟩
  · rw [map_sub, map_zsmul, hD₀γ, ← hCb, add_sub_cancel_left]
    exact hb
  refine h.union hO hU hV hUV hBU fun p hp q hq hqUV hpq ↦ ?_
  obtain ⟨y, hy⟩ := exists_pushChain_eq hqUV
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (hg (reducedClass
    (⟨y, mem_reducedCycles_of_pushChain (hy ▸ singularBoundary_mem_reducedCycles q)⟩ :
      reducedCycles _ n)))
  rw [← map_zsmul, eq_comm, ← sub_eq_zero, ← map_sub, reducedClass_eq_zero] at hm
  obtain ⟨r, hr⟩ := hm
  let r' := pushChain (subtypeInclusion (U ∩ V)) (n + 1) r
  have hr' : r' ∈ chainsWithin (U ∩ V) (n + 1) := pushChain_mem _ (fun x ↦ x.2) r
  have hd : singularBoundary X n r' = singularBoundary X n q - m • γ := by
    rw [← pushChain_singularBoundary, hr]
    simp only [AddSubgroup.coe_sub, AddSubgroup.coe_zsmul, map_sub, map_zsmul, hy, γ]
  have hmN : m ∈ N := by
    refine AddSubgroup.mem_sup.2 ⟨_, ⟨-(p + r'), neg_mem (add_mem hp
      (chainsWithin_mono inter_subset_left hr')), rfl⟩, _, hpq, ?_⟩
    rw [map_neg, map_add, map_add, hd, zmultiplesHom_apply]
    abel
  rw [hj, AddSubgroup.mem_closure_singleton] at hmN
  obtain ⟨i, rfl⟩ := hmN
  obtain ⟨e, he, hed⟩ := exists_boundary_eq_of_contractible
    (sub_mem (sub_mem hq (chainsWithin_mono inter_subset_right hr'))
      (zsmul_mem hD₀ (i • j)))
    (show singularBoundary X n (q - r' - (i • j) • D₀) = 0 by
      rw [map_sub, map_sub, map_zsmul, hd, hD₀γ]; abel)
  refine ⟨r' + i • C, add_mem (chainsWithin_mono inter_subset_left hr') (zsmul_mem hC i), ?_, ?_⟩
  · rw [show singularBoundary X n (q - (r' + i • C)) = i • b by
      rw [map_sub, map_add, map_zsmul, hd, smul_assoc, ← hCb, zsmul_add]; abel]
    exact zsmul_mem hb i
  · have h0 := hO e (chainsWithin_mono (subset_union_right.trans hUV) he)
    rw [hed] at h0
    simp only [map_sub, map_add, map_zsmul, smul_assoc] at h0 hD ⊢
    rw [sub_eq_zero] at hD
    rw [hD] at h0
    linarith

/-- For disjoint closed sets with `B` in the second it is enough to look at each. -/
theorem VanishesOnRelCycles.union_of_isClosed {L : Set X} (hL : IsClosed L) (hS : IsClosed S)
    (hd : Disjoint L S) (hBS : B ⊆ S) (hL' : VanishesOnRelCycles a B L)
    (hS' : VanishesOnRelCycles a B S) : VanishesOnRelCycles a B (L ∪ S) := by
  intro z hz hzB
  have hsplit : z ∈ chainsWithin L (n + 1) ⊔ chainsWithin S (n + 1) := by
    refine chainsOf_le (fun σ hσ ↦ ?_) hz
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_range σ.continuous)
        L S hL hS hσ (by rw [hd.inter_eq, inter_empty]) with h | h
    · exact AddSubgroup.mem_sup_left (toChain_mem_chainsOf h)
    · exact AddSubgroup.mem_sup_right (toChain_mem_chainsOf h)
  obtain ⟨p, hp, q, hq, rfl⟩ := AddSubgroup.mem_sup.1 hsplit
  rw [map_add] at hzB
  have hp0 : singularBoundary X n p = 0 := by
    have := mem_chainsWithin_inter (singularBoundary_mem_chainsWithin hp)
      (show singularBoundary X n p ∈ chainsWithin S n by
        simpa using sub_mem (chainsWithin_mono hBS hzB) (singularBoundary_mem_chainsWithin hq))
    rwa [hd.inter_eq, chainsWithin_empty, AddSubgroup.mem_bot] at this
  rw [hp0, zero_add] at hzB
  rw [map_add, hL' p hp (hp0 ▸ zero_mem _), hS' q hq hzB, add_zero]

/-- A cochain that vanishes on relative cycles is, on the simplices in `S`, the coboundary of a
cochain that vanishes on those in `B`. -/
theorem VanishesOnRelCycles.exists_primitive (h : VanishesOnRelCycles a B S) :
    ∃ b : SingularSimplex X n → ℝ, (∀ σ : SingularSimplex X n, range σ ⊆ B → b σ = 0) ∧
      ∀ σ : SingularSimplex X (n + 1), range σ ⊆ S →
        evalChain b (singularBoundary X n σ.toChain) = a σ := by
  let ψ : chainsWithin S (n + 1) × chainsWithin B n →+ singularChains X n :=
    ((singularBoundary X n).comp (chainsWithin S (n + 1)).subtype).coprod
      (chainsWithin B n).subtype
  let φ : chainsWithin S (n + 1) × chainsWithin B n →+ ℝ :=
    ((evalChain a).comp (chainsWithin S (n + 1)).subtype).comp (AddMonoidHom.fst _ _)
  have hker : ψ.rangeRestrict.ker ≤ φ.ker := by
    rintro ⟨⟨z, hz⟩, ⟨c, hc⟩⟩ hzc
    replace hzc : singularBoundary X n z + c = 0 := congrArg Subtype.val hzc
    exact h z hz (eq_neg_of_add_eq_zero_left hzc ▸ neg_mem hc)
  obtain ⟨G, hG⟩ := (Module.Baer.of_divisible (A := ℝ)).extension_property_addMonoidHom
    ψ.range.subtype Subtype.val_injective
    (ψ.rangeRestrict.liftOfSurjective ψ.rangeRestrict_surjective ⟨φ, hker⟩)
  have key : ∀ x, G (ψ x) = φ x := fun x ↦
    (DFunLike.congr_fun hG (ψ.rangeRestrict x)).trans
      (AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨φ, hker⟩ x)
  refine ⟨fun σ ↦ G σ.toChain, fun σ hσ ↦ ?_, fun σ hσ ↦ ?_⟩
  · simpa [ψ, φ] using key (0, ⟨_, toChain_mem_chainsOf hσ⟩)
  · rw [show evalChain (fun σ : SingularSimplex X n ↦ G σ.toChain) = G from
      singularChains_addHom_ext fun σ ↦ evalChain_toChain _ σ]
    simpa [ψ, φ] using key (⟨_, toChain_mem_chainsOf hσ⟩, 0)

/-- Evaluating a linear combination of cochains. -/
theorem evalChain_sum_smul {ι : Type*} [Fintype ι] (c : ι → ℝ)
    (φ : ι → SingularSimplex X (n + 1) → ℝ) (z : singularChains X (n + 1)) :
    evalChain (fun σ ↦ ∑ i, c i * φ i σ) z = ∑ i, c i * evalChain (φ i) z := by
  have h : evalChain (fun σ ↦ ∑ i, c i * φ i σ) =
      ∑ i, (AddMonoidHom.mulLeft (c i)).comp (evalChain (φ i)) :=
    singularChains_addHom_ext fun σ ↦ by simp
  rw [h]
  simp

/-- If at most as many cycles as there are cycles `core j` with dual closed cochains detect the
relative cycles in `S`, then the cycles `core j` detect them. -/
theorem VanishesOnRelCycles.of_dual {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝒟 : Finset (singularChains X (n + 1))} (hcard : 𝒟.card ≤ Fintype.card ι)
    (hspan : ∀ a : SingularSimplex X (n + 1) → ℝ, IsClosedOn a O →
      (∀ σ : SingularSimplex X (n + 1), range σ ⊆ B → a σ = 0) →
      (∀ D ∈ 𝒟, evalChain a D = 0) → VanishesOnRelCycles a B S)
    {φ : ι → SingularSimplex X (n + 1) → ℝ} {core : ι → singularChains X (n + 1)}
    (hφ : ∀ i, IsClosedOn (φ i) O)
    (hφB : ∀ i (σ : SingularSimplex X (n + 1)), range σ ⊆ B → φ i σ = 0)
    (hcore : ∀ j, core j ∈ chainsWithin S (n + 1) ∧
      singularBoundary X n (core j) ∈ chainsWithin B n)
    (hdual : ∀ i j, evalChain (φ i) (core j) = if i = j then 1 else 0)
    (ha : IsClosedOn a O) (hB : ∀ σ : SingularSimplex X (n + 1), range σ ⊆ B → a σ = 0)
    (hzero : ∀ j, evalChain a (core j) = 0) : VanishesOnRelCycles a B S := by
  let T : (ι → ℝ) →ₗ[ℝ] (𝒟 → ℝ) :=
    { toFun := fun c D ↦ evalChain (fun σ ↦ ∑ i, c i * φ i σ) D.1
      map_add' := fun c d ↦ funext fun D ↦ by
        rw [Pi.add_apply, evalChain_sum_smul, evalChain_sum_smul, evalChain_sum_smul]
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun t c ↦ funext fun D ↦ by
        rw [RingHom.id_apply, Pi.smul_apply, evalChain_sum_smul, evalChain_sum_smul]
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc] }
  -- a combination of the duals that is zero on `𝒟`, up to `a`, has no coefficient
  have key : ∀ (t : ℝ) (c : ι → ℝ),
      (∀ D : 𝒟, T c D = t * evalChain a D.1) → c = 0 := fun t c hc ↦ by
    let ψ : SingularSimplex X (n + 1) → ℝ := fun σ ↦ (∑ i, c i * φ i σ) - t * a σ
    have hψ : ∀ z, evalChain ψ z =
        evalChain (fun σ ↦ ∑ i, c i * φ i σ) z - t * evalChain a z := fun z ↦
      DFunLike.congr_fun (singularChains_addHom_ext (f := evalChain ψ)
        (g := evalChain (fun σ ↦ ∑ i, c i * φ i σ) - (AddMonoidHom.mulLeft t).comp (evalChain a))
        fun σ ↦ by simp [ψ]) z
    have hψ0 := hspan ψ (fun z hz ↦ by
        rw [hψ, evalChain_sum_smul, ha z hz, mul_zero, sub_zero]
        exact Finset.sum_eq_zero fun i _ ↦ by rw [hφ i z hz, mul_zero])
      (fun σ hσ ↦ by simp [ψ, hB σ hσ, hφB _ σ hσ]) fun D hD ↦ by
        rw [hψ]; exact sub_eq_zero.2 (hc ⟨D, hD⟩)
    funext j
    have h := hψ0 _ (hcore j).1 (hcore j).2
    rw [hψ, hzero, mul_zero, sub_zero, evalChain_sum_smul] at h
    simpa [hdual] using h
  have hinj : Function.Injective T := (injective_iff_map_eq_zero T).2 fun c hc ↦
    key 0 c fun D ↦ by simp [hc]
  have hsurj : Function.Surjective T := by
    have h1 : Module.finrank ℝ (ι → ℝ) = Module.finrank ℝ (𝒟 → ℝ) := by
      refine le_antisymm (LinearMap.finrank_le_finrank_of_injective hinj) ?_
      simpa using hcard
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h1).1 hinj
  obtain ⟨c, hc⟩ := hsurj fun D ↦ evalChain a D.1
  have hc0 := key 1 c fun D ↦ by rw [hc, one_mul]
  refine hspan a ha hB fun D hD ↦ ?_
  have := congrFun hc ⟨D, hD⟩
  rw [hc0, map_zero] at this
  exact this.symm

end Canon

end
