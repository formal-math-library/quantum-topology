import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Sphere
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.FiniteType

/-!
# Additivity of the Euler characteristic

For the homology of a space with a point added, the Euler characteristic is defined as soon as
the ranks are finite and vanish in high degrees. Under an open cover by two sets this passes from
the two sets and their intersection to the whole space, with inclusion and exclusion.

## Main results

* `HasEulerChar.of_cover`: `χ(U ∪ V) = χ(U) + χ(V) - χ(U ∩ V)`, with existence.
* `HasEulerChar.of_homotopyEquiv`, `HasEulerChar.unique`.
* `hasEulerChar_of_contractible`, `hasEulerChar_circle`.
-/

noncomputable section

open Set Function Topology
open scoped ContinuousMap

namespace Canon

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### The end of the Mayer–Vietoris sequence -/

section MayerVietoris

variable {U V : Set X} {n : ℕ}

/-- If classes of the two open sets cancel in the whole space, a class of the intersection maps
to the first and to the negative of the second. -/
theorem exists_inter_class_eq (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (u : ReducedHomology U n) (v : ReducedHomology V n)
    (h : reducedMap (subtypeInclusion U) n u + reducedMap (subtypeInclusion V) n v = 0) :
    ∃ y : ReducedHomology ↥(U ∩ V) n,
      reducedMap (ContinuousMap.inclusion inter_subset_left) n y = u ∧
      reducedMap (ContinuousMap.inclusion inter_subset_right) n y = -v := by
  obtain ⟨a, rfl⟩ := reducedClass_surjective u
  obtain ⟨b, rfl⟩ := reducedClass_surjective v
  rw [reducedMap_reducedClass, reducedMap_reducedClass, ← map_add, reducedClass_eq_zero] at h
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc', hbd⟩ := exists_smallChains_boundary_eq (U := fun i : Bool ↦ cond i U V)
    (bool_isOpen hU hV) (bool_cover hcover)
    (z := pushChain (subtypeInclusion U) n a.1 + pushChain (subtypeInclusion V) n b.1)
    (add_mem (chainsWithin_le_smallChains _ true (pushChain_mem _ (fun x ↦ x.2) _))
      (chainsWithin_le_smallChains _ false (pushChain_mem _ (fun x ↦ x.2) _)))
    (c := c) hc
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_smallChains_pair hc'
  rw [map_add] at hbd
  set e := pushChain (subtypeInclusion U) n a.1 - singularBoundary X n p with he
  have heq : e = singularBoundary X n q - pushChain (subtypeInclusion V) n b.1 := by
    rw [he, sub_eq_sub_iff_add_eq_add, ← hbd, add_comm]
  obtain ⟨y, hy⟩ := exists_pushChain_eq (mem_chainsWithin_inter
    (he ▸ sub_mem (pushChain_mem (subtypeInclusion U) (fun x ↦ x.2) _)
      (singularBoundary_mem_chainsWithin hp) : e ∈ chainsWithin U n)
    (heq ▸ sub_mem (singularBoundary_mem_chainsWithin hq)
      (pushChain_mem (subtypeInclusion V) (fun x ↦ x.2) _) : e ∈ chainsWithin V n))
  have hyc : y ∈ reducedCycles ↥(U ∩ V) n := mem_reducedCycles_of_pushChain (by
    rw [hy, he]
    exact sub_mem (pushChain_mem_reducedCycles _ a.2) (singularBoundary_mem_reducedCycles p))
  obtain ⟨p', rfl⟩ := exists_pushChain_eq hp
  obtain ⟨q', rfl⟩ := exists_pushChain_eq hq
  refine ⟨reducedClass ⟨y, hyc⟩, ?_, ?_⟩
  · rw [reducedMap_reducedClass]
    refine reducedClass_eq_of_sub_eq (w := -p') (pushChain_subtypeInclusion_injective U ?_)
    show _ = pushChain _ n (pushChain _ n y - a.1)
    rw [map_neg, map_neg, map_sub, ← pushChain_comp, pushChain_singularBoundary]
    rw [show (subtypeInclusion U).comp (ContinuousMap.inclusion inter_subset_left) =
      subtypeInclusion (U ∩ V) from rfl, hy, he]
    abel
  · rw [reducedMap_reducedClass, ← map_neg]
    refine reducedClass_eq_of_sub_eq (w := q') (pushChain_subtypeInclusion_injective V ?_)
    show _ = pushChain _ n (pushChain _ n y - -b.1)
    rw [map_sub, map_neg, ← pushChain_comp, pushChain_singularBoundary]
    rw [show (subtypeInclusion V).comp (ContinuousMap.inclusion inter_subset_right) =
      subtypeInclusion (U ∩ V) from rfl, hy, heq]
    abel

/-- In degree zero the two sets of a cover with a common point generate reduced homology. -/
theorem exists_eq_add_of_cover (hcover : U ∪ V = univ) {x₀ : X} (hx₀ : x₀ ∈ U ∩ V)
    (x : ReducedHomology X 0) : ∃ (u : ReducedHomology U 0) (v : ReducedHomology V 0),
      reducedMap (subtypeInclusion U) 0 u + reducedMap (subtypeInclusion V) 0 v = x := by
  obtain ⟨z, rfl⟩ := reducedClass_surjective x
  have hsmall : z.1 ∈ smallChains (fun i : Bool ↦ cond i U V) 0 := by
    refine chainsOf_le (H := smallChains _ 0) (fun σ _ ↦ toChain_mem_chainsOf ?_)
      ((chainsOf_true (X := X) (n := 0)).symm ▸ AddSubgroup.mem_top z.1)
    obtain ⟨i, hi⟩ := bool_cover hcover (σ (stdSimplex.vertex 0))
    exact ⟨i, by rintro _ ⟨t, rfl⟩; rwa [Subsingleton.elim t (stdSimplex.vertex 0)]⟩
  obtain ⟨a, ha, b, hb, hab⟩ := mem_smallChains_pair hsmall
  let P : singularChains X 0 :=
    SingularSimplex.toChain (ContinuousMap.const _ x₀ : SingularSimplex X 0)
  have hP : ∀ A : Set X, x₀ ∈ A → P ∈ chainsWithin A 0 := fun A h ↦
    toChain_mem_chainsOf (by rintro _ ⟨t, rfl⟩; exact h)
  set m := chainAugmentation X a with hm
  obtain ⟨a', ha'⟩ := exists_pushChain_eq (sub_mem ha (zsmul_mem (hP U hx₀.1) m))
  obtain ⟨b', hb'⟩ := exists_pushChain_eq (add_mem hb (zsmul_mem (hP V hx₀.2) m))
  have hz : chainAugmentation X z.1 = 0 := z.2
  have hA : a' ∈ reducedCycles U 0 := mem_reducedCycles_of_pushChain (by
    show chainAugmentation X _ = 0
    simp [ha', P, hm])
  have hB : b' ∈ reducedCycles V 0 := mem_reducedCycles_of_pushChain (by
    show chainAugmentation X _ = 0
    rw [← hab, map_add] at hz
    simp [hb', P, hm]
    omega)
  refine ⟨reducedClass ⟨a', hA⟩, reducedClass ⟨b', hB⟩, ?_⟩
  rw [reducedMap_reducedClass, reducedMap_reducedClass, ← map_add]
  refine congrArg reducedClass (Subtype.ext ?_)
  show pushChain (subtypeInclusion U) 0 a' + pushChain (subtypeInclusion V) 0 b' = z.1
  rw [ha', hb', ← hab]
  abel

/-- The map of a class of the intersection to the two sets, the second sign reversed. -/
def coverInclusion (U V : Set X) (n : ℕ) :
    ReducedHomology ↥(U ∩ V) n →+ ReducedHomology U n × ReducedHomology V n :=
  (reducedMap (ContinuousMap.inclusion inter_subset_left) n).prod
    (-reducedMap (ContinuousMap.inclusion inter_subset_right) n)

/-- The sum of classes of the two sets in the space. -/
def coverSum (U V : Set X) (n : ℕ) :
    ReducedHomology U n × ReducedHomology V n →+ ReducedHomology X n :=
  (reducedMap (subtypeInclusion U) n).coprod (reducedMap (subtypeInclusion V) n)

/-- The sequence is exact at the two sets. -/
theorem exact_coverInclusion_coverSum (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (n : ℕ) : Exact (coverInclusion U V n) (coverSum U V n) := by
  rintro ⟨u, v⟩
  refine ⟨fun h ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · obtain ⟨y, h₁, h₂⟩ := exists_inter_class_eq hU hV hcover u v h
    exact ⟨y, Prod.ext h₁ (by simpa [coverInclusion] using congrArg Neg.neg h₂)⟩
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hy
    simp only [coverInclusion, coverSum, AddMonoidHom.coprod_apply, AddMonoidHom.prod_apply,
      AddMonoidHom.neg_apply,
      map_neg, ← reducedMap_comp]
    exact add_neg_cancel _

/-- The sequence is exact at the space. -/
theorem exact_coverSum_connectingMap (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (n : ℕ) : Exact (coverSum U V (n + 1)) (connectingMap hU hV hcover n) := by
  intro x
  refine ⟨fun h ↦ ?_, fun ⟨⟨u, v⟩, h⟩ ↦ ?_⟩
  · obtain ⟨u, v, h⟩ := exists_eq_add_of_connectingMap_eq_zero hU hV hcover h
    exact ⟨(u, v), h⟩
  · obtain ⟨p, rfl⟩ := reducedClass_surjective u
    obtain ⟨q, rfl⟩ := reducedClass_surjective v
    rw [← h]
    simp only [coverSum, AddMonoidHom.coprod_apply, reducedMap_reducedClass, ← map_add]
    refine (connectingMap_reducedClass hU hV hcover (y := 0) ⟨_,
      pushChain_mem (subtypeInclusion U) (fun x ↦ x.2) p.1, _,
      pushChain_mem (subtypeInclusion V) (fun x ↦ x.2) q.1, ⟨0, ?_⟩, ?_⟩).trans (map_zero _)
    · rw [map_zero]
      exact (sub_self _).symm
    · rw [ZeroMemClass.coe_zero, map_zero, ← pushChain_singularBoundary]
      rw [show singularBoundary U n p.1 = 0 from p.2, map_zero]

/-- The sequence is exact at the intersection. -/
theorem exact_connectingMap_coverInclusion (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = univ) (n : ℕ) :
    Exact (connectingMap hU hV hcover n) (coverInclusion U V n) := by
  intro y
  simp only [coverInclusion, AddMonoidHom.prod_apply, AddMonoidHom.neg_apply, Prod.mk_eq_zero,
    neg_eq_zero]
  refine ⟨fun h ↦ exists_connectingMap_eq hU hV hcover h.1 h.2, fun ⟨x, hx⟩ ↦ ?_⟩
  obtain ⟨z, rfl⟩ := reducedClass_surjective x
  obtain ⟨y', hy'⟩ := exists_isConnectingPair hU hV hcover z
  rw [connectingMap_reducedClass hU hV hcover hy'] at hx
  subst hx
  obtain ⟨a, ha, b, hb, ⟨w, hw⟩, hy⟩ := hy'
  have hsum : singularBoundary _ n a + singularBoundary _ n b = 0 := by
    have := congrArg (singularBoundary _ n) hw
    rw [singularBoundary_boundary, map_sub, show singularBoundary _ n z.1 = 0 from z.2,
      zero_sub, eq_comm, neg_eq_zero, map_add] at this
    exact this
  obtain ⟨a', rfl⟩ := exists_pushChain_eq ha
  obtain ⟨b', rfl⟩ := exists_pushChain_eq hb
  refine ⟨?_, ?_⟩
  · rw [reducedMap_reducedClass, reducedClass_eq_zero]
    refine ⟨a', pushChain_subtypeInclusion_injective U ?_⟩
    rw [pushChain_singularBoundary, ← hy]
    exact (pushChain_comp (subtypeInclusion U) (ContinuousMap.inclusion inter_subset_left) y'.1 :)
  · rw [reducedMap_reducedClass, reducedClass_eq_zero]
    refine ⟨-b', pushChain_subtypeInclusion_injective V ?_⟩
    rw [map_neg, map_neg, pushChain_singularBoundary, ← eq_neg_of_add_eq_zero_left hsum, ← hy]
    exact (pushChain_comp (subtypeInclusion V) (ContinuousMap.inclusion inter_subset_right) y'.1 :)

/-- The sequence ends in a surjection when the two sets meet. -/
theorem surjective_coverSum (hcover : U ∪ V = univ) {x₀ : X} (hx₀ : x₀ ∈ U ∩ V) :
    Surjective (coverSum U V 0) := by
  intro x
  obtain ⟨u, v, h⟩ := exists_eq_add_of_cover hcover
    hx₀ x
  exact ⟨(u, v), h⟩

end MayerVietoris

/-! ### Ranks in a long exact sequence -/

section ExactSequence

variable {I S L : ℕ → Type} [∀ n, AddCommGroup (I n)] [∀ n, AddCommGroup (S n)]
  [∀ n, AddCommGroup (L n)]

/-- An alternating partial sum. -/
def alternatingRankSum (r : ℕ → ℕ) (N : ℕ) : ℤ :=
  ∑ n ∈ Finset.range N, (-1) ^ n * (r n : ℤ)

/-- The rank of the domain is that of the kernel plus that of the range. -/
theorem rank_eq_rank_range_add_rank_ker {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) :
    Module.rank ℤ A = Module.rank ℤ f.toIntLinearMap.range + Module.rank ℤ f.toIntLinearMap.ker :=
  f.toIntLinearMap.rank_range_add_rank_ker.symm

/-- The rank of a product is the sum of the ranks. -/
theorem rank_prod_int (A B : Type) [AddCommGroup A] [AddCommGroup B] :
    Module.rank ℤ (A × B) = Module.rank ℤ A + Module.rank ℤ B := by
  have h := (LinearMap.fst ℤ A B).rank_range_add_rank_ker
  rw [LinearMap.range_eq_top.2 (Prod.fst_surjective : Surjective (LinearMap.fst ℤ A B)),
    rank_top, LinearMap.ker_fst,
    ← (LinearEquiv.ofInjective (LinearMap.inr ℤ A B) LinearMap.inr_injective).rank_eq] at h
  exact h.symm

/-- In a long exact sequence whose end terms have finite ranks vanishing in high degrees, so
does the third, and the alternating sum is the difference. -/
theorem exists_alternatingRankSum_of_exact (i : ∀ n, I n →+ S n) (j : ∀ n, S n →+ L n)
    (δ : ∀ n, L (n + 1) →+ I n) (hS : ∀ n, Exact (i n) (j n))
    (hL : ∀ n, Exact (j (n + 1)) (δ n)) (hI : ∀ n, Exact (δ n) (i n)) (hj : Surjective (j 0))
    {rI rS : ℕ → ℕ} {N : ℕ} (hrI : ∀ n, Module.rank ℤ (I n) = rI n)
    (hrS : ∀ n, Module.rank ℤ (S n) = rS n) (hIN : ∀ n ≥ N, rI n = 0)
    (hSN : ∀ n ≥ N, rS n = 0) :
    ∃ rL : ℕ → ℕ, (∀ n, Module.rank ℤ (L n) = rL n) ∧ (∀ n ≥ N + 1, rL n = 0) ∧
      alternatingRankSum rL (N + 1) = alternatingRankSum rS N - alternatingRankSum rI N := by
  have hlt : ∀ {A : Type} [AddCommGroup A] (M : Submodule ℤ A) {m : ℕ},
      Module.rank ℤ A = m → Module.rank ℤ M < Cardinal.aleph0 := fun M m h ↦
    ((Submodule.rank_le M).trans h.le).trans_lt Cardinal.natCast_lt_aleph0
  have kS : ∀ n, (j n).toIntLinearMap.ker = (i n).toIntLinearMap.range := fun n ↦
    Submodule.ext fun x ↦ hS n x
  have kL : ∀ n, (δ n).toIntLinearMap.ker = (j (n + 1)).toIntLinearMap.range := fun n ↦
    Submodule.ext fun x ↦ hL n x
  have kI : ∀ n, (i n).toIntLinearMap.ker = (δ n).toIntLinearMap.range := fun n ↦
    Submodule.ext fun x ↦ hI n x
  have hrange : ∀ n, ∃ a b c : ℕ, Module.rank ℤ (i n).toIntLinearMap.range = a ∧
      Module.rank ℤ (j n).toIntLinearMap.range = b ∧
      Module.rank ℤ (δ n).toIntLinearMap.range = c := by
    intro n
    obtain ⟨a, ha⟩ := Cardinal.lt_aleph0.1 (hlt (i n).toIntLinearMap.range (hrS n))
    obtain ⟨c, hc⟩ := Cardinal.lt_aleph0.1 (hlt (δ n).toIntLinearMap.range (hrI n))
    have := rank_eq_rank_range_add_rank_ker (j n)
    rw [hrS n] at this
    obtain ⟨b, hb⟩ :=
      Cardinal.lt_aleph0.1 ((le_self_add.trans this.symm.le).trans_lt Cardinal.natCast_lt_aleph0)
    exact ⟨a, b, c, ha, hb, hc⟩
  choose a b c ha hb hc using hrange
  have eS : ∀ n, rS n = b n + a n := fun n ↦ by
    have := rank_eq_rank_range_add_rank_ker (j n)
    rw [kS, hrS n, hb, ha] at this
    exact_mod_cast this
  have eI : ∀ n, rI n = a n + c n := fun n ↦ by
    have := rank_eq_rank_range_add_rank_ker (i n)
    rw [kI, hrI n, ha, hc] at this
    exact_mod_cast this
  let rL : ℕ → ℕ := fun n ↦ match n with
    | 0 => b 0
    | m + 1 => c m + b (m + 1)
  have hrL : ∀ n, Module.rank ℤ (L n) = rL n := by
    rintro (_ | m)
    · refine Eq.trans ?_ (hb 0)
      rw [show (j 0).toIntLinearMap.range = ⊤ from LinearMap.range_eq_top.2 hj, rank_top]
    · have := rank_eq_rank_range_add_rank_ker (δ m)
      rw [kL, hc, hb] at this
      exact_mod_cast this
  have key : ∀ M : ℕ, alternatingRankSum rL (M + 1) - (alternatingRankSum rS (M + 1) -
      alternatingRankSum rI (M + 1)) = (-1) ^ M * (c M : ℤ) := by
    intro M
    induction M with
    | zero => simp [alternatingRankSum, rL, eS, eI]; ring
    | succ M ih =>
      simp only [alternatingRankSum, Finset.sum_range_succ _ (M + 1)] at ih ⊢
      have : rL (M + 1) = c M + b (M + 1) := rfl
      rw [this, eS (M + 1), eI (M + 1)]
      push_cast
      linear_combination ih
  refine ⟨rL, hrL, fun n hn ↦ ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h₁ := eI m
    have h₂ := eS (m + 1)
    have h₃ := hIN m (by omega)
    have h₄ := hSN (m + 1) (by omega)
    show c m + b (m + 1) = 0
    omega
  · have h := key N
    have hc0 : c N = 0 := by have := eI N; have := hIN N le_rfl; omega
    simp only [alternatingRankSum, Finset.sum_range_succ _ N, hSN N le_rfl, hIN N le_rfl,
      hc0] at h ⊢
    simpa [sub_eq_zero] using h

end ExactSequence

/-! ### The Euler characteristic -/

/-- The space `X` has Euler characteristic `χ`: the homology groups of `X` (reduced, after a point
is added) have finite ranks, zero from some degree on, with alternating sum `χ`. -/
def HasEulerChar (X : Type) [TopologicalSpace X] (χ : ℤ) : Prop :=
  ∃ (r : ℕ → ℕ) (N : ℕ), (∀ n, Module.rank ℤ (ReducedHomology (X ⊕ Unit) n) = r n) ∧
    (∀ n ≥ N, r n = 0) ∧ alternatingRankSum r N = χ

/-- An alternating sum does not change beyond the last non-zero term. -/
theorem alternatingRankSum_eq {r : ℕ → ℕ} {N M : ℕ} (h : ∀ n ≥ N, r n = 0) (hM : N ≤ M) :
    alternatingRankSum r M = alternatingRankSum r N := by
  refine (Finset.sum_subset (Finset.range_mono hM) fun n _ hn ↦ ?_).symm
  simp [h n (by simpa using hn)]

/-- The Euler characteristic is unique. -/
theorem HasEulerChar.unique {χ χ' : ℤ} (h : HasEulerChar X χ) (h' : HasEulerChar X χ') :
    χ = χ' := by
  obtain ⟨r, N, hr, hN, rfl⟩ := h
  obtain ⟨r', N', hr', hN', rfl⟩ := h'
  obtain rfl : r = r' := funext fun n ↦ Nat.cast_inj.1 ((hr n).symm.trans (hr' n))
  exact (alternatingRankSum_eq hN (le_max_left N N')).symm.trans
    (alternatingRankSum_eq hN' (le_max_right N N'))

/-- Homotopy equivalences pass to the spaces with a point added. -/
def homotopyEquivAddPoint (e : X ≃ₕ Y) : (X ⊕ Unit) ≃ₕ (Y ⊕ Unit) where
  toFun := ⟨Sum.map e.toFun id, e.toFun.continuous.sumMap continuous_id⟩
  invFun := ⟨Sum.map e.invFun id, e.invFun.continuous.sumMap continuous_id⟩
  left_inv := by
    obtain ⟨H⟩ := e.left_inv
    exact ⟨{
      toFun := fun p ↦ Sum.map H Prod.snd (Homeomorph.prodSumDistrib p)
      continuous_toFun :=
        (H.continuous.sumMap continuous_snd).comp Homeomorph.prodSumDistrib.continuous
      map_zero_left := by
        rintro (x | _)
        exacts [congrArg Sum.inl (H.apply_zero x), rfl]
      map_one_left := by
        rintro (x | _)
        exacts [congrArg Sum.inl (H.apply_one x), rfl] }⟩
  right_inv := by
    obtain ⟨H⟩ := e.right_inv
    exact ⟨{
      toFun := fun p ↦ Sum.map H Prod.snd (Homeomorph.prodSumDistrib p)
      continuous_toFun :=
        (H.continuous.sumMap continuous_snd).comp Homeomorph.prodSumDistrib.continuous
      map_zero_left := by
        rintro (x | _)
        exacts [congrArg Sum.inl (H.apply_zero x), rfl]
      map_one_left := by
        rintro (x | _)
        exacts [congrArg Sum.inl (H.apply_one x), rfl] }⟩

/-- The Euler characteristic is a homotopy invariant. -/
theorem HasEulerChar.of_homotopyEquiv {χ : ℤ} (h : HasEulerChar X χ) (e : X ≃ₕ Y) :
    HasEulerChar Y χ := by
  obtain ⟨r, N, hr, hN, hχ⟩ := h
  exact ⟨r, N, fun n ↦ (reducedEquivOfHomotopyEquiv (homotopyEquivAddPoint e) n).toIntLinearEquiv
    |>.rank_eq.symm.trans (hr n), hN, hχ⟩

/-- The Euler characteristic is a topological invariant. -/
theorem HasEulerChar.of_homeomorph {χ : ℤ} (h : HasEulerChar X χ) (e : X ≃ₜ Y) :
    HasEulerChar Y χ :=
  h.of_homotopyEquiv e.toHomotopyEquiv

/-- A set with a point added, inside the space with a point added. -/
def addPoint (A : Set X) : Set (X ⊕ Unit) := Sum.elim (· ∈ A) fun _ ↦ True

/-- Adding a point to an open set leaves it open. -/
theorem isOpen_addPoint {A : Set X} (hA : IsOpen A) : IsOpen (addPoint A) :=
  isOpen_sum_iff.2 ⟨hA, isOpen_univ⟩

/-- A set with a point added is the sum of the set and a point. -/
def addPointHomeomorph (A : Set X) : (A ⊕ Unit) ≃ₜ addPoint A where
  toFun := Sum.elim (fun a ↦ ⟨Sum.inl a.1, a.2⟩) fun u ↦ ⟨Sum.inr u, trivial⟩
  invFun p := match p with
    | ⟨Sum.inl x, hx⟩ => Sum.inl ⟨x, hx⟩
    | ⟨Sum.inr u, _⟩ => Sum.inr u
  left_inv := by rintro (a | u) <;> rfl
  right_inv := by rintro ⟨x | u, hx⟩ <;> rfl
  continuous_toFun := Continuous.sumElim (by fun_prop) (by fun_prop)
  continuous_invFun := by
    refine continuous_def.2 fun s hs ↦ ?_
    obtain ⟨h₁, h₂⟩ := isOpen_sum_iff.1 hs
    obtain ⟨O, hO, hO'⟩ := isOpen_induced_iff.1 h₁
    refine isOpen_induced_iff.2 ⟨Sum.inl '' O ∪ Sum.inr '' (Sum.inr ⁻¹' s),
      (isOpenMap_inl _ hO).union (isOpenMap_inr _ h₂), ?_⟩
    ext ⟨x | u, hx⟩
    · simpa using Set.ext_iff.1 hO' ⟨x, hx⟩
    · obtain ⟨⟩ := u
      simp only [mem_preimage, mem_union, mem_image]
      exact ⟨fun h ↦ by rcases h with ⟨_, _, h⟩ | ⟨⟨⟩, h, _⟩ <;> simp_all, fun h ↦ Or.inr ⟨(), h, trivial⟩⟩

/-- For an open cover by two sets, Euler characteristics of the two sets and of their
intersection give one of the space, by inclusion and exclusion. -/
theorem HasEulerChar.of_cover {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = univ) {a b c : ℤ} (ha : HasEulerChar U a) (hb : HasEulerChar V b)
    (hc : HasEulerChar ↥(U ∩ V) c) : HasEulerChar X (a + b - c) := by
  obtain ⟨rU, NU, hrU, hNU, rfl⟩ := ha
  obtain ⟨rV, NV, hrV, hNV, rfl⟩ := hb
  obtain ⟨rI, NI, hrI, hNI, rfl⟩ := hc
  set U' := addPoint U with hU'
  set V' := addPoint V with hV'
  have hc' : U' ∪ V' = univ := eq_univ_of_forall <| by
    rintro (x | u)
    · exact hcover.symm.le (mem_univ x)
    · exact Or.inl trivial
  have hUo : IsOpen U' := isOpen_addPoint hU
  have hVo : IsOpen V' := isOpen_addPoint hV
  have hI' : addPoint (U ∩ V) = U' ∩ V' := by
    ext (x | u)
    · rfl
    · exact ⟨fun _ ↦ ⟨trivial, trivial⟩, fun _ ↦ trivial⟩
  let eI : ↥(U ∩ V) ⊕ Unit ≃ₜ ↥(U' ∩ V') :=
    (addPointHomeomorph (U ∩ V)).trans (Homeomorph.setCongr hI')
  have rank : ∀ {A B : Type} [TopologicalSpace A] [TopologicalSpace B], A ≃ₜ B → ∀ n,
      Module.rank ℤ (ReducedHomology B n) = Module.rank ℤ (ReducedHomology A n) :=
    fun e n ↦ (reducedEquivOfHomotopyEquiv e.toHomotopyEquiv n).toIntLinearEquiv.rank_eq.symm
  set N := max NU (max NV NI)
  obtain ⟨rL, hrL, hLN, hsum⟩ := exists_alternatingRankSum_of_exact
    (I := fun n ↦ ReducedHomology ↥(U' ∩ V') n)
    (S := fun n ↦ ReducedHomology U' n × ReducedHomology V' n)
    (L := fun n ↦ ReducedHomology (X ⊕ Unit) n)
    (coverInclusion U' V') (coverSum U' V') (connectingMap hUo hVo hc')
    (exact_coverInclusion_coverSum hUo hVo hc') (exact_coverSum_connectingMap hUo hVo hc')
    (exact_connectingMap_coverInclusion hUo hVo hc')
    (surjective_coverSum hc' (x₀ := (Sum.inr () : X ⊕ Unit)) ⟨trivial, trivial⟩)
    (rI := rI) (rS := fun n ↦ rU n + rV n) (N := N)
    (fun n ↦ (rank eI n).trans (hrI n))
    (fun n ↦ by
      rw [rank_prod_int, rank (addPointHomeomorph U) n, rank (addPointHomeomorph V) n, hrU, hrV,
        Nat.cast_add])
    (fun n hn ↦ hNI n (by omega))
    (fun n hn ↦ by rw [hNU n (by omega), hNV n (by omega)])
  refine ⟨rL, N + 1, hrL, hLN, hsum.trans ?_⟩
  rw [← alternatingRankSum_eq hNU (show NU ≤ N from le_max_left NU _),
    ← alternatingRankSum_eq hNV (show NV ≤ N from le_trans (le_max_left NV NI) (le_max_right NU _)),
    ← alternatingRankSum_eq hNI (show NI ≤ N from le_trans (le_max_right NV NI)
      (le_max_right NU _))]
  simp [alternatingRankSum, mul_add, Finset.sum_add_distrib]

/-- An empty space has Euler characteristic `0`. -/
theorem hasEulerChar_of_isEmpty [IsEmpty X] : HasEulerChar X 0 := by
  have : ContractibleSpace (X ⊕ Unit) :=
    (Homeomorph.emptySum (X := Unit) (Y := X)).contractibleSpace
  refine ⟨fun _ ↦ 0, 0, fun n ↦ ?_, fun _ _ ↦ rfl, rfl⟩
  have := subsingleton_reducedHomology_of_contractible (X := X ⊕ Unit) (n := n)
  simp

/-- A contractible space has Euler characteristic `1`. -/
theorem hasEulerChar_of_contractible [ContractibleSpace X] : HasEulerChar X 1 := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit X
  refine HasEulerChar.of_homotopyEquiv (X := Unit) ?_ e.symm
  obtain ⟨⟨e₀⟩, h⟩ := reducedHomology_two_points (X := Unit ⊕ Unit) (p := Sum.inl ())
    (q := Sum.inr ()) Sum.inl_ne_inr (by rintro (⟨⟩ | ⟨⟩) <;> simp)
  refine ⟨fun n ↦ if n = 0 then 1 else 0, 1, ?_, fun n hn ↦ if_neg (by omega), by
    simp [alternatingRankSum]⟩
  rintro (_ | n)
  · simpa using e₀.toIntLinearEquiv.rank_eq.trans (Module.rank_self ℤ)
  · have := h n
    simp

/-- The Euler characteristic of a disjoint union of two open sets is the sum. -/
theorem HasEulerChar.of_disjoint {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = univ) (hd : Disjoint U V) {a b : ℤ} (ha : HasEulerChar U a)
    (hb : HasEulerChar V b) : HasEulerChar X (a + b) := by
  have : IsEmpty ↥(U ∩ V) := (isEmpty_subtype _).2 fun x hx ↦ Set.disjoint_left.1 hd hx.1 hx.2
  simpa using ha.of_cover hU hV hcover hb hasEulerChar_of_isEmpty

/-- The Euler characteristic of a sum of two spaces is the sum. -/
theorem HasEulerChar.sum {a b : ℤ} (ha : HasEulerChar X a) (hb : HasEulerChar Y b) :
    HasEulerChar (X ⊕ Y) (a + b) :=
  HasEulerChar.of_disjoint isOpen_range_inl isOpen_range_inr range_inl_union_range_inr
    isCompl_range_inl_range_inr.disjoint
    (ha.of_homeomorph IsEmbedding.inl.toHomeomorph)
    (hb.of_homeomorph IsEmbedding.inr.toHomeomorph)

/-- The circle has Euler characteristic `0`. -/
theorem hasEulerChar_circle : HasEulerChar Circle 0 := by
  let v : ℂ := 1
  have hv : ‖v‖ = 1 := norm_one
  let S := Metric.sphere (0 : ℂ) 1
  let p : S := ⟨v, mem_sphere_zero_iff_norm.2 hv⟩
  let q : S := ⟨-v, mem_sphere_zero_iff_norm.2 (by rw [norm_neg, hv])⟩
  have hpq : p ≠ q := fun h ↦ ne_neg_self (one_ne_zero (α := ℂ)) (congrArg Subtype.val h)
  have hp : ContractibleSpace ↥({p}ᶜ : Set S) := contractibleSpace_sphere_compl hv
  have hq : ContractibleSpace ↥({q}ᶜ : Set S) :=
    contractibleSpace_sphere_compl (v := -v) (by rw [norm_neg, hv])
  have hfr : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have hrank : Module.finrank ℝ (ℝ ∙ v)ᗮ = 1 :=
    Submodule.finrank_orthogonal_span_singleton (one_ne_zero (α := ℂ))
  -- the equator consists of two points
  obtain ⟨u, hu⟩ : ∃ u : (ℝ ∙ v)ᗮ, ‖u‖ = 1 := by
    have : Nontrivial (ℝ ∙ v)ᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    exact exists_norm_eq _ zero_le_one
  let e₀ : Unit ⊕ Unit → Metric.sphere (0 : (ℝ ∙ v)ᗮ) 1 :=
    Sum.elim (fun _ ↦ ⟨u, by simp [hu]⟩) fun _ ↦ ⟨-u, by simp [hu]⟩
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  have hbij : Bijective e₀ := by
    refine ⟨?_, fun w ↦ ?_⟩
    · rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h <;>
        first
        | rfl
        | (exfalso; have h' := congrArg Subtype.val h; simp [e₀] at h'
           exact hu0 (by linear_combination (norm := module) ((1 : ℝ) / 2) • h'))
        | (exfalso; have h' := congrArg Subtype.val h; simp [e₀] at h'
           exact hu0 (by linear_combination (norm := module) (-(1 : ℝ) / 2) • h'))
    · obtain ⟨t, ht⟩ := exists_smul_eq_of_finrank_eq_one hrank hu0 (w : (ℝ ∙ v)ᗮ)
      have hw := mem_sphere_zero_iff_norm.1 w.2
      rw [← ht, norm_smul, hu, mul_one, Real.norm_eq_abs] at hw
      rcases eq_or_eq_neg_of_abs_eq hw with rfl | rfl
      · exact ⟨Sum.inl (), Subtype.ext (by simpa [e₀] using ht)⟩
      · exact ⟨Sum.inr (), Subtype.ext (by simpa [e₀] using ht)⟩
  have e : Unit ⊕ Unit ≃ₜ Metric.sphere (0 : (ℝ ∙ v)ᗮ) 1 :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e₀ hbij)
      (by continuity)
  have htwo : HasEulerChar ↥(({p}ᶜ ∩ {q}ᶜ) : Set S) (1 + 1) :=
    ((hasEulerChar_of_contractible (X := Unit)).sum
      (hasEulerChar_of_contractible (X := Unit))).of_homeomorph e |>.of_homotopyEquiv
      (equatorHomotopyEquiv v hv).symm
  have h : HasEulerChar S (1 + 1 - (1 + 1)) :=
    (hasEulerChar_of_contractible (X := ↥({p}ᶜ : Set S))).of_cover isOpen_compl_singleton
      isOpen_compl_singleton
      (by rw [← compl_inter, singleton_inter_eq_empty.2 (by simpa using hpq), compl_empty])
      hasEulerChar_of_contractible htwo
  simpa using h.of_homeomorph (Homeomorph.refl Circle : S ≃ₜ Circle)

end Canon

end
