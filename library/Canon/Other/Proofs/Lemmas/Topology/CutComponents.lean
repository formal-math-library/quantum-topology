import Canon.Other.Proofs.Lemmas.Topology.SeparatingComponent
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Separation.Regular

/-!
# A simply connected space cut along finitely many two-sided sets

In a compact simply connected space let finitely many disjoint connected closed sets be, near
them, the zeros of a function, and let a set off them be connected near every other point and have
one side of each sign near theirs. Then it has one component more than there are sets: the sides
give a map from potentials on the components to jumps along the sets, onto because each set
separates alone, with kernel the constants. On either side of one of the sets there is again one
component more than sets: the count with the other side left uncut.

## Main results

* `Canon.finite_components_cut`
* `Canon.exists_function_of_cut`
* `Canon.ncard_components_cut`
* `Canon.ncard_components_cut_side`
-/

open Set Filter Topology Function

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- A function without zeros on a preconnected set has one sign there. -/
private theorem pos_iff_of_isPreconnected {S : Set X} (hS : IsPreconnected S) {H : X → ℝ}
    (hH : ContinuousOn H S) (h0 : ∀ x ∈ S, H x ≠ 0) {a b : X} (ha : a ∈ S) (hb : b ∈ S) :
    0 < H a ↔ 0 < H b := by
  constructor <;> intro hpos <;> by_contra hle
  · obtain ⟨w, hw, hw0⟩ := hS.intermediate_value hb ha hH ⟨not_lt.1 hle, hpos.le⟩
    exact h0 w hw hw0
  · obtain ⟨w, hw, hw0⟩ := hS.intermediate_value ha hb hH ⟨not_lt.1 hle, hpos.le⟩
    exact h0 w hw hw0

variable {ι : Type*} {A : ι → Set X} {v : X → ℝ} {O M : Set X}

section Finite

variable [CompactSpace X] (hzero : O ∩ {x | v x = 0} = ⋃ i, A i)
  (hM : Disjoint M (⋃ i, A i))
  (hoff : ∀ x ∉ ⋃ i, A i, ∃ W ∈ 𝓝 x, IsPreconnected (W ∩ M) ∧ x ∈ closure M)
  (hon : ∀ x ∈ ⋃ i, A i, ∃ W ∈ 𝓝 x, W ⊆ O ∧ ∀ s : ℝ, s ≠ 0 →
    IsPreconnected (W ∩ M ∩ {y | 0 < s * v y}) ∧ x ∈ closure (M ∩ {y | 0 < s * v y}))
include hzero hM hoff hon

omit [CompactSpace X] in
/-- Every point has a neighbourhood that meets finitely many components of the cut. -/
private theorem exists_nhds_finite_image (x : X) :
    ∃ W ∈ 𝓝 x, (connectedComponentIn M '' (W ∩ M)).Finite := by
  have hsub : ∀ {S : Set X}, IsPreconnected S → S ⊆ M →
      (connectedComponentIn M '' S).Subsingleton := by
    rintro S hS hSM _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact connectedComponentIn_eq (hS.subset_connectedComponentIn ha hSM hb)
  by_cases hx : x ∈ ⋃ i, A i
  · obtain ⟨W, hW, hWO, hs⟩ := hon x hx
    refine ⟨W, hW, (((hsub (hs 1 one_ne_zero).1 fun y hy => hy.1.2).finite).union
      (hsub (hs (-1) (by norm_num)).1 fun y hy => hy.1.2).finite).subset ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rcases lt_trichotomy (v y) 0 with h | h | h
    · exact .inr ⟨y, ⟨hy, show (0 : ℝ) < -1 * v y by linarith⟩, rfl⟩
    · exact absurd (hzero.subset ⟨hWO hy.1, h⟩) (disjoint_left.1 hM hy.2)
    · exact .inl ⟨y, ⟨hy, show (0 : ℝ) < 1 * v y by linarith⟩, rfl⟩
  · obtain ⟨W, hW, hWM, -⟩ := hoff x hx
    exact ⟨W, hW, (hsub hWM inter_subset_right).finite⟩

/-- The cut has finitely many components. -/
theorem finite_components_cut : (connectedComponentIn M '' M).Finite := by
  choose W hW hfin using exists_nhds_finite_image hzero hM hoff hon
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover W fun x _ => hW x
  refine (t.finite_toSet.biUnion fun x _ => hfin x).subset ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (ht (mem_univ y))
  exact mem_biUnion (Finset.mem_coe.2 hxt) ⟨y, ⟨hyx, hy⟩, rfl⟩

end Finite

variable [T2Space X] [CompactSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
  [Fintype ι]

/-- Each of finitely many disjoint connected closed sets that near them are the zeros of a
function is alone the zeros of a function with the same germ along it. -/
theorem exists_function_of_cut (hconn : ∀ i, IsConnected (A i)) (hclosed : ∀ i, IsClosed (A i))
    (hdisj : Pairwise (Disjoint on A)) (hv : Continuous v) (hO : IsOpen O)
    (hzero : O ∩ {x | v x = 0} = ⋃ i, A i) (i : ι) :
    ∃ H : X → ℝ, Continuous H ∧ {z | H z = 0} = A i ∧ ∀ z ∈ A i, H =ᶠ[𝓝 z] v := by
  have hAO : ∀ i, ∀ x ∈ A i, x ∈ O ∧ v x = 0 := fun i x hx =>
    hzero.ge (mem_iUnion.2 ⟨i, hx⟩)
  obtain ⟨W, hWo, hAW, hWsub⟩ := normal_exists_closure_subset (hclosed i)
    (hO.sdiff (isClosed_iUnion_of_finite fun j : {j // j ≠ i} => hclosed j))
    fun x hx => ⟨(hAO i x hx).1, fun h => by
      obtain ⟨⟨j, hj⟩, hxj⟩ := mem_iUnion.1 h
      exact (hdisj hj).le_bot ⟨hxj, hx⟩⟩
  have honly : ∀ z ∈ closure W, v z = 0 → z ∈ A i := fun z hz h => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hzero.subset ⟨(hWsub hz).1, h⟩)
    by_contra hne
    exact (hWsub hz).2 (mem_iUnion.2 ⟨⟨j, fun e => hne (e ▸ hj)⟩, hj⟩)
  obtain ⟨η, hη, hle⟩ := (isClosed_frontier (s := W)).isCompact.exists_forall_le'
    (f := fun z => |v z|) hv.abs.continuousOn (a := 0) fun z hz => abs_pos.2 fun h => by
      have hzA := hAW (honly z (frontier_subset_closure hz) h)
      rw [hWo.frontier_eq] at hz
      exact hz.2 hzA
  obtain ⟨H, hH, hHzero, hgerm, -⟩ := exists_slab_function hv hη hWo hle (hconn i)
    (Subset.antisymm (fun z hz => honly z (subset_closure hz.1) hz.2)
      fun z hz => ⟨hAW hz, (hAO i z hz).2⟩)
  exact ⟨H, hH, hHzero, hgerm⟩

/-- **The dual graph is a tree.** A simply connected compact space cut along finitely many
disjoint connected two-sided closed sets falls into one part more than there are sets. -/
theorem ncard_components_cut (hconn : ∀ i, IsConnected (A i)) (hclosed : ∀ i, IsClosed (A i))
    (hdisj : Pairwise (Disjoint on A)) (hv : Continuous v) (hO : IsOpen O)
    (hzero : O ∩ {x | v x = 0} = ⋃ i, A i) (hM : Disjoint M (⋃ i, A i))
    (hoff : ∀ x ∉ ⋃ i, A i, ∃ W ∈ 𝓝 x, IsPreconnected (W ∩ M) ∧ x ∈ closure M)
    (hon : ∀ x ∈ ⋃ i, A i, ∃ W ∈ 𝓝 x, W ⊆ O ∧ ∀ s : ℝ, s ≠ 0 →
      IsPreconnected (W ∩ M ∩ {y | 0 < s * v y}) ∧ x ∈ closure (M ∩ {y | 0 < s * v y})) :
    (connectedComponentIn M '' M).ncard = Fintype.card ι + 1 := by
  classical
  set V := connectedComponentIn M '' M with hV
  have hVfin : V.Finite := finite_components_cut hzero hM hoff hon
  have := hVfin.fintype
  have hAO : ∀ i, ∀ x ∈ A i, x ∈ O ∧ v x = 0 := fun i x hx =>
    hzero.ge (mem_iUnion.2 ⟨i, hx⟩)
  -- each set alone is the zero set of a function
  choose H hH hHzero hgerm using exists_function_of_cut hconn hclosed hdisj hv hO hzero
  -- a point on either side of each point of the sets, and the component of the sides
  choose! W hW hWO hside using hon
  have hdense : ∀ x, x ∈ closure M := fun x => by
    by_cases hx : x ∈ ⋃ i, A i
    · exact closure_mono inter_subset_left (hside x hx 1 one_ne_zero).2
    · obtain ⟨-, -, -, h⟩ := hoff x hx
      exact h
  let cls : ∀ x ∈ M, V := fun x hx => ⟨_, mem_image_of_mem _ hx⟩
  have hcls : ∀ {S : Set X}, IsPreconnected S → (hSM : S ⊆ M) → ∀ {a b} (ha : a ∈ S) (hb : b ∈ S),
      cls a (hSM ha) = cls b (hSM hb) := fun hS hSM _ _ ha hb =>
    Subtype.ext (connectedComponentIn_eq (hS.subset_connectedComponentIn ha hSM hb))
  have hbeside : ∀ i, ∀ s : ℝ, s ≠ 0 → ∀ x ∈ A i, ∀ U ∈ 𝓝 x,
      ∃ z, z ∈ U ∧ z ∈ W x ∧ z ∈ M ∧ 0 < s * v z := fun i s hs x hx U hU => by
    have hx' := mem_iUnion.2 ⟨i, hx⟩
    obtain ⟨z, ⟨hzU, hzW⟩, hzM, hzv⟩ :=
      mem_closure_iff_nhds.1 (hside x hx' s hs).2 _ (inter_mem hU (hW x hx'))
    exact ⟨z, hzU, hzW, hzM, hzv⟩
  have hbase : ∀ i, ∀ s : ℝ, s ≠ 0 → ∃ e : V,
      ∀ x ∈ A i, ∀ z (hz : z ∈ M), z ∈ W x → 0 < s * v z → cls z hz = e := by
    intro i s hs
    obtain ⟨x₀, hx₀⟩ := (hconn i).nonempty
    choose z hzU hzW hzM hzv using fun x hx => hbeside i s hs x hx univ univ_mem
    let g : A i → V := fun x => cls (z x x.2) (hzM x x.2)
    have hin : ∀ x ∈ A i, x ∈ ⋃ i, A i := fun x hx => mem_iUnion.2 ⟨i, hx⟩
    have hloc : IsLocallyConstant g := by
      refine (IsLocallyConstant.iff_eventually_eq g).2 fun x => ?_
      filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
        (interior_mem_nhds.2 (hW x (hin x x.2)))] with y hy
      obtain ⟨q, hqU, hqW, hqM, hqv⟩ :=
        hbeside i s hs y y.2 _ (isOpen_interior.mem_nhds hy)
      have e₁ := hcls (hside y (hin y y.2) s hs).1 (fun w hw => hw.1.2)
        (a := z y y.2) (b := q) ⟨⟨hzW y y.2, hzM y y.2⟩, hzv y y.2⟩ ⟨⟨hqW, hqM⟩, hqv⟩
      have e₂ := hcls (hside x (hin x x.2) s hs).1 (fun w hw => hw.1.2)
        (a := z x x.2) (b := q) ⟨⟨hzW x x.2, hzM x x.2⟩, hzv x x.2⟩
        ⟨⟨interior_subset hqU, hqM⟩, hqv⟩
      exact e₁.trans e₂.symm
    have := isPreconnected_iff_preconnectedSpace.1 (hconn i).isPreconnected
    refine ⟨g ⟨x₀, hx₀⟩, fun x hx q hq hqW hqv => ?_⟩
    rw [← hloc.apply_eq_of_preconnectedSpace ⟨x, hx⟩]
    exact hcls (hside x (hin x hx) s hs).1 (fun w hw => hw.1.2) (a := q) (b := z x hx)
      ⟨⟨hqW, hq⟩, hqv⟩ ⟨⟨hzW x hx, hzM x hx⟩, hzv x hx⟩
  choose P hP using fun i => hbase i 1 one_ne_zero
  choose Q hQ using fun i => hbase i (-1) (by norm_num)
  let L : (V → ℚ) →ₗ[ℚ] ι → ℚ :=
    LinearMap.pi fun i =>
      (LinearMap.proj (P i) : (V → ℚ) →ₗ[ℚ] ℚ) - LinearMap.proj (Q i)
  have hL : ∀ c i, L c i = c (P i) - c (Q i) := fun c i => rfl
  -- each set separates alone, so every jump occurs
  have hunit : ∀ i, Pi.single i (1 : ℚ) ∈ L.range := by
    intro i
    choose r hrM hr using fun e : V => e.2
    refine ⟨fun e => if 0 < H i (r e) then 1 else 0, funext fun j => ?_⟩
    have hval : ∀ z (hz : z ∈ M), (0 < H i (r (cls z hz)) ↔ 0 < H i z) := fun z hz => by
      refine pos_iff_of_isPreconnected (S := connectedComponentIn M z)
        isPreconnected_connectedComponentIn (hH i).continuousOn (fun w hw h0 => ?_) ?_
        (mem_connectedComponentIn hz)
      · exact disjoint_left.1 hM (connectedComponentIn_subset _ _ hw)
          (mem_iUnion.2 ⟨i, (hHzero i).subset h0⟩)
      · rw [← show connectedComponentIn M (r (cls z hz)) = connectedComponentIn M z from
          hr (cls z hz)]
        exact mem_connectedComponentIn (hrM _)
    obtain ⟨x, hx⟩ := (hconn j).nonempty
    have hnear : ∀ᶠ z in 𝓝 x, (j = i → H i z = v z) ∧ (j ≠ i → (0 < H i z ↔ 0 < H i x)) := by
      rcases eq_or_ne j i with rfl | hne
      · exact (hgerm j x hx).mono fun z hz => ⟨fun _ => hz, fun h => absurd rfl h⟩
      · have hne' : H i x ≠ 0 := fun h => (hdisj hne).le_bot ⟨hx, (hHzero i).subset h⟩
        rcases lt_or_gt_of_ne hne' with h | h
        · exact ((hH i).continuousAt.eventually_lt continuousAt_const h).mono fun z hz =>
            ⟨fun e => absurd e hne, fun _ => iff_of_false hz.not_gt h.not_gt⟩
        · exact (continuousAt_const.eventually_lt (hH i).continuousAt h).mono fun z hz =>
            ⟨fun e => absurd e hne, fun _ => iff_of_true hz h⟩
    obtain ⟨a, haU, haW, haM, hav⟩ := hbeside j 1 one_ne_zero x hx _ hnear
    obtain ⟨b, hbU, hbW, hbM, hbv⟩ := hbeside j (-1) (by norm_num) x hx _ hnear
    rw [hL, ← hP j x hx a haM haW hav, ← hQ j x hx b hbM hbW hbv]
    simp only [hval]
    rcases eq_or_ne j i with rfl | hne
    · have ha : 0 < H j a := by rw [haU.1 rfl]; linarith
      have hb : ¬ 0 < H j b := by rw [hbU.1 rfl]; linarith
      simp [ha, hb]
    · simp only [haU.2 hne, hbU.2 hne, sub_self, Pi.single_eq_of_ne hne]
  have hrange : L.range = ⊤ := by
    refine eq_top_iff.2 fun f _ => ?_
    rw [pi_eq_sum_univ' f]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hunit i)
  -- potentials without jumps are constant
  have hkey : ∀ c ∈ L.ker, ∀ e e' : V, c e = c e' := by
    intro c hc
    have hc' : ∀ i, c (P i) = c (Q i) := fun i =>
      sub_eq_zero.1 ((hL c i).symm.trans (congrFun (LinearMap.mem_ker.1 hc) i))
    have hloc : ∀ x, ∃ q : ℚ, ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ M, c (cls y hy) = q := by
      intro x
      by_cases hx : x ∈ ⋃ i, A i
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        refine ⟨c (P i), mem_of_superset (hW x hx) fun y hy hyM => ?_⟩
        rcases lt_trichotomy (v y) 0 with h | h | h
        · rw [hQ i x hi y hyM hy (by linarith), hc' i]
        · exact absurd (hzero.subset ⟨hWO x hx hy, h⟩) (disjoint_left.1 hM hyM)
        · rw [hP i x hi y hyM hy (by linarith)]
      · obtain ⟨U, hU, hUM, hxcl⟩ := hoff x hx
        obtain ⟨a, haU, haM⟩ := mem_closure_iff_nhds.1 hxcl U hU
        refine ⟨c (cls a haM), mem_of_superset hU fun y hy hyM => ?_⟩
        rw [hcls hUM inter_subset_right (a := y) (b := a) ⟨hy, hyM⟩ ⟨haU, haM⟩]
    choose q hq using hloc
    have hqc : IsLocallyConstant q := (IsLocallyConstant.iff_eventually_eq q).2 fun x => by
      filter_upwards [(hq x).eventually_nhds] with y hy
      obtain ⟨z, ⟨h₁, h₂⟩, hzM⟩ := mem_closure_iff_nhds.1 (hdense y) _ (inter_mem (hq y) hy)
      exact (h₁ hzM).symm.trans (h₂ hzM)
    intro e e'
    obtain ⟨a, ha, hae⟩ := e.2
    obtain ⟨b, hb, hbe⟩ := e'.2
    rw [show e = cls a ha from Subtype.ext hae.symm, show e' = cls b hb from Subtype.ext hbe.symm,
      (hq a).self_of_nhds ha, (hq b).self_of_nhds hb, hqc.apply_eq_of_preconnectedSpace a b]
  have hne : Nonempty V := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    exact ⟨⟨_, mem_image_of_mem _ (closure_nonempty_iff.1 ⟨x, hdense x⟩).some_mem⟩⟩
  let one : ℚ →ₗ[ℚ] V → ℚ := LinearMap.pi fun _ => LinearMap.id
  have hker : L.ker = one.range := by
    refine le_antisymm (fun c hc => ⟨c hne.some, funext fun e => hkey c hc _ e⟩) ?_
    rintro _ ⟨q, rfl⟩
    exact LinearMap.mem_ker.2 (funext fun i => by simp [hL, one])
  have hone : Injective one := fun q q' h => congrFun h hne.some
  have h := L.finrank_range_add_finrank_ker
  rw [hrange, finrank_top, hker, LinearMap.finrank_range_of_inj hone, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    ← Nat.card_eq_fintype_card (α := V), Nat.card_coe_set_eq] at h
  exact h.symm

/-- A simply connected compact space cut along finitely many sets falls, on either side of one of
them, into one part more than there are sets on that side. -/
theorem ncard_components_cut_side (hconn : ∀ i, IsConnected (A i)) (hclosed : ∀ i, IsClosed (A i))
    (hdisj : Pairwise (Disjoint on A)) (hv : Continuous v) (hO : IsOpen O)
    (hzero : O ∩ {x | v x = 0} = ⋃ i, A i) (hM : Disjoint M (⋃ i, A i))
    (hoff : ∀ x ∉ ⋃ i, A i, ∃ W ∈ 𝓝 x, IsPreconnected (W ∩ M) ∧ x ∈ closure M)
    (hon : ∀ x ∈ ⋃ i, A i, ∃ W ∈ 𝓝 x, W ⊆ O ∧ ∀ s : ℝ, s ≠ 0 →
      IsPreconnected (W ∩ M ∩ {y | 0 < s * v y}) ∧ x ∈ closure (M ∩ {y | 0 < s * v y}))
    (i : ι) {y : X} (hy : y ∉ A i) :
    {E ∈ connectedComponentIn M '' M | E ⊆ connectedComponentIn (A i)ᶜ y}.ncard =
      {j | A j ⊆ connectedComponentIn (A i)ᶜ y}.ncard + 1 := by
  classical
  set B : Set X := (A i)ᶜ
  have hB : IsOpen B := (hclosed i).isOpen_compl
  have hAB : ∀ {j}, j ≠ i → A j ⊆ B := fun hne z hz hz' => (hdisj hne).le_bot ⟨hz, hz'⟩
  have hMB : M ⊆ B := fun z hz hz' => disjoint_left.1 hM hz (mem_iUnion.2 ⟨i, hz'⟩)
  have hzeroA : ∀ {j z}, z ∈ A j → z ∈ O ∧ v z = 0 := fun hz => hzero.ge (mem_iUnion.2 ⟨_, hz⟩)
  have hdense : ∀ x, x ∈ closure M := fun x => by
    by_cases hx : x ∈ ⋃ j, A j
    · obtain ⟨W, -, -, h⟩ := hon x hx
      exact closure_mono inter_subset_left (h 1 one_ne_zero).2
    · obtain ⟨W, -, -, h⟩ := hoff x hx
      exact h
  -- near a point of a set the whole of either side is connected
  have hbox : ∀ j, ∀ x ∈ A j, ∃ W ∈ 𝓝 x, W ⊆ O ∧ (∀ k, k ≠ j → Disjoint W (A k)) ∧
      ∀ s : ℝ, s ≠ 0 → IsPreconnected (W ∩ M ∩ {z | 0 < s * v z}) ∧
        IsPreconnected (W ∩ {z | 0 < s * v z}) ∧ x ∈ closure (M ∩ {z | 0 < s * v z}) := by
    intro j x hx
    obtain ⟨W, hW, hWO, hs⟩ := hon x (mem_iUnion.2 ⟨j, hx⟩)
    set K : Set X := ⋃ k : {k // k ≠ j}, A k.1
    have hK : IsClosed K := isClosed_iUnion_of_finite fun k => hclosed k.1
    have hxK : x ∉ K := fun h => by
      obtain ⟨⟨k, hk⟩, hxk⟩ := mem_iUnion.1 h
      exact (hdisj hk).le_bot ⟨hxk, hx⟩
    refine ⟨interior W \ K ∪ W ∩ M, mem_of_superset
      (inter_mem (interior_mem_nhds.2 hW) (hK.isOpen_compl.mem_nhds hxK)) fun z hz => .inl hz,
      union_subset (fun z hz => hWO (interior_subset hz.1)) fun z hz => hWO hz.1,
      fun k hk => disjoint_left.2 fun z hz hzk => ?_, fun s hs0 => ?_⟩
    · rcases hz with hz | hz
      · exact hz.2 (mem_iUnion.2 ⟨⟨k, hk⟩, hzk⟩)
      · exact disjoint_left.1 hM hz.2 (mem_iUnion.2 ⟨k, hzk⟩)
    obtain ⟨hpre, hcl⟩ := hs s hs0
    have heq : (interior W \ K ∪ W ∩ M) ∩ M ∩ {z | 0 < s * v z} =
        W ∩ M ∩ {z | 0 < s * v z} := by
      ext z
      exact ⟨fun h => ⟨⟨h.1.1.elim (fun h' => interior_subset h'.1) fun h' => h'.1, h.1.2⟩, h.2⟩,
        fun h => ⟨⟨.inr h.1, h.1.2⟩, h.2⟩⟩
    refine ⟨heq.symm ▸ hpre, hpre.subset_closure
      (fun z hz => ⟨.inr hz.1, hz.2⟩) fun z ⟨hz, hzs⟩ => ?_, hcl⟩
    rcases hz with hz | hz
    swap
    · exact subset_closure ⟨hz, hzs⟩
    refine mem_closure_iff.2 fun U hU hzU => ?_
    obtain ⟨w, ⟨⟨hwU, hwW⟩, hws⟩, hwM⟩ := mem_closure_iff.1 (hdense z)
      (U ∩ interior W ∩ {z | 0 < s * v z}) ((hU.inter isOpen_interior).inter
        (isOpen_lt continuous_const (continuous_const.mul hv))) ⟨⟨hzU, hz.1⟩, hzs⟩
    exact ⟨w, hwU, ⟨interior_subset hwW, hwM⟩, hws⟩
  -- the set alone has two sides
  have hsplit : ∀ p : ι → Prop,
      O \ (⋃ j : {j // ¬ p j}, A j.1) ∩ {x | v x = 0} = ⋃ j : {j // p j}, A j.1 := fun p => by
    ext x
    constructor
    · rintro ⟨⟨hxO, hx⟩, hv0⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hzero.subset ⟨hxO, hv0⟩)
      exact mem_iUnion.2 ⟨⟨j, by_contra fun h => hx (mem_iUnion.2 ⟨⟨j, h⟩, hj⟩)⟩, hj⟩
    · intro hx
      obtain ⟨⟨j, hpj⟩, hj⟩ := mem_iUnion.1 hx
      refine ⟨⟨(hzeroA hj).1, fun h => ?_⟩, (hzeroA hj).2⟩
      obtain ⟨⟨k, hpk⟩, hk⟩ := mem_iUnion.1 h
      exact (hdisj (fun e : k = j => hpk (e ▸ hpj))).le_bot ⟨hk, hj⟩
  have hOp : ∀ p : ι → Prop, IsOpen (O \ ⋃ j : {j // ¬ p j}, A j.1) := fun p =>
    hO.sdiff (isClosed_iUnion_of_finite fun j => hclosed _)
  have htwo : (connectedComponentIn B '' B).ncard = 2 := by
    refine (ncard_components_cut (A := fun j : {j // j = i} => A j.1) (fun j => hconn _)
      (fun j => hclosed _) (fun a b h => hdisj fun e => h (Subtype.ext e)) hv (hOp _)
      (hsplit (· = i)) ?_ ?_ ?_).trans (by simp)
    · exact disjoint_left.2 fun z hz hz' => by
        obtain ⟨⟨j, rfl⟩, hj⟩ := mem_iUnion.1 hz'
        exact hz hj
    · intro x hx
      have hxB : x ∈ B := fun h => hx (mem_iUnion.2 ⟨⟨i, rfl⟩, h⟩)
      refine ⟨connectedComponentIn B x, hB.connectedComponentIn.mem_nhds
        (mem_connectedComponentIn hxB), ?_, subset_closure hxB⟩
      rw [inter_eq_left.2 (connectedComponentIn_subset _ _)]
      exact isPreconnected_connectedComponentIn
    · intro x hx
      obtain ⟨⟨j, rfl⟩, hj⟩ := mem_iUnion.1 hx
      obtain ⟨W, hW, hWO, hWA, hs⟩ := hbox j x hj
      refine ⟨W, hW, fun z hz => ⟨hWO hz, fun h => ?_⟩, fun s hs0 => ?_⟩
      · obtain ⟨⟨k, hk⟩, hzk⟩ := mem_iUnion.1 h
        exact disjoint_left.1 (hWA k hk) hz hzk
      obtain ⟨-, hpre, hcl⟩ := hs s hs0
      have heq : W ∩ B ∩ {z | 0 < s * v z} = W ∩ {z | 0 < s * v z} := by
        ext z
        refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun hz => ?_⟩, h.2⟩⟩
        simp [(hzeroA hz).2] at h
      exact ⟨heq.symm ▸ hpre, closure_mono (inter_subset_inter_left _ hMB) hcl⟩
  obtain ⟨Y', hYY', hcomps⟩ : ∃ Y', connectedComponentIn B y ≠ Y' ∧
      connectedComponentIn B '' B = {connectedComponentIn B y, Y'} := by
    obtain ⟨a, b, hab, he⟩ := ncard_eq_two.1 htwo
    rcases he.subset (mem_image_of_mem _ hy) with h | h
    · exact ⟨b, h ▸ hab, h ▸ he⟩
    · rw [mem_singleton_iff] at h
      exact ⟨a, h ▸ hab.symm, by rw [h, he, pair_comm]⟩
  set Y := connectedComponentIn B y
  obtain ⟨y', hy', rfl⟩ : Y' ∈ connectedComponentIn B '' B := hcomps.ge (.inr rfl)
  set Y' := connectedComponentIn B y'
  have hYo : IsOpen Y := hB.connectedComponentIn
  have hY'o : IsOpen Y' := hB.connectedComponentIn
  have hYd : Disjoint Y Y' := disjoint_left.2 fun z hz hz' =>
    hYY' ((connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm)
  have hor : ∀ {z}, z ∈ B → z ∈ Y ∨ z ∈ Y' := fun {z} hz => by
    rcases hcomps.subset (mem_image_of_mem _ hz) with h | h
    · exact .inl (h ▸ mem_connectedComponentIn hz)
    · exact .inr (mem_singleton_iff.1 h ▸ mem_connectedComponentIn hz)
  have hpart : ∀ {S : Set X}, IsPreconnected S → S ⊆ B → (S ∩ Y).Nonempty → S ⊆ Y := by
    rintro S hS hSB ⟨w, hwS, hwY⟩
    rw [show Y = connectedComponentIn B w from connectedComponentIn_eq hwY]
    exact hS.subset_connectedComponentIn hwS hSB
  -- cut only the side of `y`
  set p : ι → Prop := fun j => j = i ∨ A j ⊆ Y
  set M' := M ∩ Y ∪ Y'
  have hcount := ncard_components_cut (A := fun j : {j // p j} => A j.1) (M := M')
    (fun j => hconn _) (fun j => hclosed _) (fun a b h => hdisj fun e => h (Subtype.ext e)) hv
    (hOp p) (hsplit p) ?_ ?_ ?_
  · -- read off the count
    have hcomp : ∀ z ∈ M ∩ Y, connectedComponentIn M' z = connectedComponentIn M z ∧
        connectedComponentIn M z ⊆ Y := fun z hz => by
      have hsub : connectedComponentIn M z ⊆ Y := hpart isPreconnected_connectedComponentIn
        ((connectedComponentIn_subset _ _).trans hMB) ⟨z, mem_connectedComponentIn hz.1, hz.2⟩
      have hsub' : connectedComponentIn M' z ⊆ Y := hpart isPreconnected_connectedComponentIn
        ((connectedComponentIn_subset _ _).trans (union_subset
          (inter_subset_left.trans hMB) (connectedComponentIn_subset _ _)))
        ⟨z, mem_connectedComponentIn (.inl hz), hz.2⟩
      refine ⟨Subset.antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn (.inl hz)) fun w hw => ?_)
        (isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn hz.1) fun w hw =>
            .inl ⟨connectedComponentIn_subset _ _ hw, hsub hw⟩), hsub⟩
      exact ((connectedComponentIn_subset M' z hw).resolve_right fun h =>
        hYd.le_bot ⟨hsub' hw, h⟩).1
    have hcomp' : ∀ z ∈ Y', connectedComponentIn M' z = Y' := fun z hz => by
      refine Subset.antisymm (fun w hw => ?_) (isPreconnected_connectedComponentIn
        |>.subset_connectedComponentIn hz fun w hw => .inr hw)
      rcases connectedComponentIn_subset M' z hw with h | h
      · exact (hYd.le_bot ⟨hpart isPreconnected_connectedComponentIn
          ((connectedComponentIn_subset _ _).trans (union_subset (inter_subset_left.trans hMB)
            (connectedComponentIn_subset _ _))) ⟨w, hw, h.2⟩
          (mem_connectedComponentIn (show z ∈ M' from .inr hz)), hz⟩).elim
      · exact h
    have hset : connectedComponentIn M' '' M' =
        insert Y' {E ∈ connectedComponentIn M '' M | E ⊆ Y} := by
      ext E
      constructor
      · rintro ⟨z, hz | hz, rfl⟩
        · exact .inr ⟨⟨z, hz.1, (hcomp z hz).1.symm⟩, (hcomp z hz).1 ▸ (hcomp z hz).2⟩
        · exact .inl (hcomp' z hz)
      · rintro (rfl | ⟨⟨z, hz, rfl⟩, hzY⟩)
        · exact ⟨y', .inr (mem_connectedComponentIn hy'), hcomp' y' (mem_connectedComponentIn hy')⟩
        · have hz' : z ∈ M ∩ Y := ⟨hz, hzY (mem_connectedComponentIn hz)⟩
          exact ⟨z, .inl hz', (hcomp z hz').1⟩
    rw [hset, ncard_insert_of_notMem
      (fun h => hYd.le_bot ⟨h.2 (mem_connectedComponentIn hy'), mem_connectedComponentIn hy'⟩)
      ((finite_components_cut hzero hM hoff hon).subset fun E hE => hE.1)] at hcount
    have hi : i ∉ {j | A j ⊆ Y} := fun h => by
      obtain ⟨z, hz⟩ := (hconn i).nonempty
      exact connectedComponentIn_subset B y (h hz) hz
    have hcard : Fintype.card {j // p j} = {j | A j ⊆ Y}.ncard + 1 := by
      rw [← ncard_insert_of_notMem hi (toFinite _), Fintype.card_eq_nat_card,
        ← Nat.card_coe_set_eq]
      rfl
    omega
  · refine disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨⟨j, hj⟩, hzj⟩ := mem_iUnion.1 hz'
    rcases hz with hz | hz
    · exact disjoint_left.1 hM hz.1 (mem_iUnion.2 ⟨j, hzj⟩)
    · rcases hj with rfl | hj
      · exact connectedComponentIn_subset B y' hz hzj
      · exact hYd.le_bot ⟨hj hzj, hz⟩
  · intro x hx
    have hxi : x ∈ B := fun h => hx (mem_iUnion.2 ⟨⟨i, .inl rfl⟩, h⟩)
    rcases hor hxi with hxY | hxY'
    swap
    · refine ⟨Y', hY'o.mem_nhds hxY', ?_, subset_closure (.inr hxY')⟩
      rw [inter_eq_left.2 fun z hz => .inr hz]
      exact isPreconnected_connectedComponentIn
    have hxA : x ∉ ⋃ j, A j := fun h => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact hx (mem_iUnion.2 ⟨⟨j, .inr (hpart (hconn j).isPreconnected
        (hAB fun e => hxi (e ▸ hj)) ⟨x, hj, hxY⟩)⟩, hj⟩)
    obtain ⟨W, hW, hpre, hcl⟩ := hoff x hxA
    have hWY : W ∩ M ⊆ Y := by
      obtain ⟨w, ⟨hwW, hwY⟩, hwM⟩ :=
        mem_closure_iff_nhds.1 hcl _ (inter_mem hW (hYo.mem_nhds hxY))
      exact hpart hpre (inter_subset_right.trans hMB) ⟨w, ⟨hwW, hwM⟩, hwY⟩
    refine ⟨W ∩ Y, inter_mem hW (hYo.mem_nhds hxY), ?_, ?_⟩
    · convert hpre using 1
      ext z
      exact ⟨fun h => ⟨h.1.1, (h.2.resolve_right fun h' => hYd.le_bot ⟨h.1.2, h'⟩).1⟩,
        fun h => ⟨⟨h.1, hWY h⟩, .inl ⟨h.2, hWY h⟩⟩⟩
    · refine closure_mono (fun z hz => Or.inl hz) ?_
      rw [inter_comm]
      exact hYo.inter_closure ⟨hxY, hdense x⟩
  · intro x hx
    obtain ⟨⟨j, hj⟩, hxj⟩ := mem_iUnion.1 hx
    obtain ⟨W, hW, hWO, hWA, hs⟩ := hbox j x hxj
    have hsub : W ⊆ O \ ⋃ k : {k // ¬ p k}, A k.1 := fun z hz => ⟨hWO hz, fun h => by
      obtain ⟨⟨k, hk⟩, hzk⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (hWA k fun e => hk (e ▸ hj)) hz hzk⟩
    refine ⟨W, hW, hsub, fun s hs0 => ?_⟩
    obtain ⟨hpreM, hpre, hcl⟩ := hs s hs0
    have hSB : W ∩ {z | 0 < s * v z} ⊆ B := fun z hz hzA => by
      simp [(hzeroA hzA).2] at hz
    -- the side lies in `Y` or in `Y'`
    by_cases hne : (W ∩ {z | 0 < s * v z} ∩ Y).Nonempty
    · have hSY := hpart hpre hSB hne
      refine ⟨?_, ?_⟩
      · convert hpreM using 1
        ext z
        exact ⟨fun h => ⟨⟨h.1.1, (h.1.2.resolve_right fun h' =>
          hYd.le_bot ⟨hSY ⟨h.1.1, h.2⟩, h'⟩).1⟩, h.2⟩,
          fun h => ⟨⟨h.1.1, .inl ⟨h.1.2, hSY ⟨h.1.1, h.2⟩⟩⟩, h.2⟩⟩
      · refine mem_closure_iff_nhds.2 fun U hU => ?_
        obtain ⟨w, ⟨hwU, hwW⟩, hwM, hws⟩ := mem_closure_iff_nhds.1 hcl _ (inter_mem hU hW)
        exact ⟨w, hwU, .inl ⟨hwM, hSY ⟨hwW, hws⟩⟩, hws⟩
    · have hSY : W ∩ {z | 0 < s * v z} ⊆ Y' := fun z hz =>
        (hor (hSB hz)).resolve_left fun h => hne ⟨z, hz, h⟩
      refine ⟨?_, ?_⟩
      · convert hpre using 1
        ext z
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, .inr (hSY h)⟩, h.2⟩⟩
      · refine mem_closure_iff_nhds.2 fun U hU => ?_
        obtain ⟨w, ⟨hwU, hwW⟩, -, hws⟩ := mem_closure_iff_nhds.1 hcl _ (inter_mem hU hW)
        exact ⟨w, hwU, .inr (hSY ⟨hwW, hws⟩), hws⟩

end Canon
