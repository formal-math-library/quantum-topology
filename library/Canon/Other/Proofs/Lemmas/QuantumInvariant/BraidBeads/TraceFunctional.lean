import Canon.Other.Proofs.Lemmas.QuantumInvariant.BraidBeads.Cycles
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Evaluating beads by combinations of traces

A combination `∑ j, c j • tr (ρ (·) * P j)` of traces of one matrix representation, cut down by
idempotents that commute with it, gives beads on strands that close up by a permutation the sum
over colourings of the cycles of a product of matrix entries, one for each strand.

## Main results

* `Canon.BraidBeads.IsCycleList.prod_trace`
* `Canon.BraidBeads.cycleTrace_sum_trace`
-/

noncomputable section

open scoped TensorProduct
open Function Matrix

namespace Canon.BraidBeads

variable {k ι S : Type*} [CommRing k] [Fintype S] [DecidableEq S]

/-- The product of matrix units along a list, later entries to the left. -/
theorem prod_reverse_single (u v : ι → S) : ∀ (p : ι) (l : List ι),
    ((p :: l).map fun q => Matrix.single (u q) (v q) (1 : k)).reverse.prod =
      if l.map v = ((p :: l).map u).dropLast then
        Matrix.single (((p :: l).map u).getLast (by simp)) (v p) 1 else 0
  | p, [] => by simp
  | p, q :: l => by
    rw [List.map_cons, List.reverse_cons, List.prod_append, prod_reverse_single u v q l,
      List.prod_singleton]
    by_cases h : v q = u p
    · by_cases h' : l.map v = ((q :: l).map u).dropLast
      · simp_all
      · simp_all
    · by_cases h' : l.map v = ((q :: l).map u).dropLast
      · simp_all [Matrix.single_mul_single_of_ne]
      · simp_all

/-- The trace of matrix units along a cycle: each has to begin where its successor ends. -/
theorem trace_prod_reverse_single {σ : Equiv.Perm ι} (u v : ι → S) {l : List ι} (hl : l ≠ [])
    (hσ : l.map σ = l.rotate 1) :
    ((l.map fun q => Matrix.single (u q) (v q) (1 : k)).reverse.prod).trace =
      if ∀ q ∈ l, v (σ q) = u q then 1 else 0 := by
  obtain ⟨p, l, rfl⟩ := List.exists_cons_of_ne_nil hl
  have hiff : (∀ q ∈ p :: l, v (σ q) = u q) ↔
      l.map v ++ [v p] = (p :: l).map u := by
    rw [← List.map_inj_left, show (p :: l).map (fun q => v (σ q)) = ((p :: l).map σ).map v by simp,
      hσ]
    simp
  have hsplit : l.map v ++ [v p] = (p :: l).map u ↔
      l.map v = ((p :: l).map u).dropLast ∧ v p = ((p :: l).map u).getLast (by simp) := by
    conv_lhs => rw [← List.dropLast_append_getLast (l := (p :: l).map u) (by simp)]
    exact ⟨fun h => (List.append_inj' h rfl).imp_right (by simp), fun h => by rw [h.1, h.2]⟩
  rw [prod_reverse_single, if_congr (hiff.trans hsplit) rfl rfl]
  by_cases h : l.map v = ((p :: l).map u).dropLast
  · by_cases h' : v p = ((p :: l).map u).getLast (by simp)
    · rw [if_pos h, if_pos ⟨h, h'⟩, h', Matrix.trace_single_eq_same]
    · rw [if_pos h, if_neg fun e => h' e.2,
        Matrix.trace_single_eq_of_ne _ _ _ (Ne.symm h')]
  · rw [if_neg h, if_neg fun e => h e.1, Matrix.trace_zero]

variable [DecidableEq ι] [Fintype ι]

/-- The product over the cycles of the traces of the products along them is the sum over the ways
to put an index on each strand of the products of the entries. -/
theorem IsCycleList.prod_trace {σ : Equiv.Perm ι} {C : List (List ι)} (hC : IsCycleList σ C)
    (M : ι → Matrix S S k) :
    (C.map fun l => ((l.map M).reverse.prod).trace).prod =
      ∑ a : ι → S, ∏ p, M p (a (σ p)) (a p) := by
  classical
  -- a matrix is the sum of its entries times matrix units
  have hM : M = fun p => ∑ e : S × S, M p e.1 e.2 • Matrix.single e.1 e.2 (1 : k) :=
      funext fun p => by
    conv_lhs => rw [Matrix.matrix_eq_sum_single (M p)]
    simp [Fintype.sum_prod_type]
  let F : (ι → Matrix S S k) → k := fun N => (C.map fun l => ((l.map N).reverse.prod).trace).prod
  have hlin : ∀ N p, ∃ g : Matrix S S k →ₗ[k] k, ∀ x, F (update N p x) = g x := by
    intro N p
    obtain ⟨l₀, hl₀, hp⟩ := List.mem_flatten.1 (hC.mem p)
    have hd := List.nodup_flatten.1 hC.nodup
    have key : ∀ D : List (List ι), (∀ l ∈ D, l.Nodup) → D.Pairwise List.Disjoint →
        ∀ g₀ : k →ₗ[k] k, p ∈ D.flatten →
        ∃ g : Matrix S S k →ₗ[k] k, ∀ x,
          g₀ (D.map fun l => ((l.map (update N p x)).reverse.prod).trace).prod = g x := by
      intro D
      induction D with
      | nil => intro _ _ _ h; simp at h
      | cons l D ih =>
        intro hn hdis g₀ hmem
        obtain ⟨hlD, hdis⟩ := List.pairwise_cons.1 hdis
        by_cases hpl : p ∈ l
        · have hrest : ∀ x, (D.map fun l => ((l.map (update N p x)).reverse.prod).trace) =
              D.map fun l => ((l.map N).reverse.prod).trace := fun x =>
            List.map_congr_left fun l' hl' => by
              rw [List.map_congr_left (f := update N p x) (g := N) fun q hq => update_of_ne
                (fun e => hlD l' hl' hpl (by rwa [e] at hq)) _ _]
          obtain ⟨A, B, rfl⟩ := List.append_of_mem hpl
          have hnl := hn _ List.mem_cons_self
          have hA : p ∉ A ∧ p ∉ B := by
            simp [List.nodup_append, List.nodup_cons] at hnl
            exact ⟨fun h => (hnl.2.2 p h).1 rfl, hnl.2.1.1⟩
          refine ⟨g₀ ∘ₗ ((D.map fun l => ((l.map N).reverse.prod).trace).prod •
            (Matrix.traceLinearMap S k k ∘ₗ LinearMap.mulLeft k (B.map N).reverse.prod ∘ₗ
              LinearMap.mulRight k (A.map N).reverse.prod)), fun x => ?_⟩
          rw [List.map_cons, List.prod_cons, hrest, List.map_append, List.map_cons, update_self,
            List.map_congr_left (f := update N p x) (g := N) fun q hq => update_of_ne
                (ne_of_mem_of_not_mem hq hA.1) _ _,
            List.map_congr_left (f := update N p x) (g := N) fun q hq => update_of_ne
                (ne_of_mem_of_not_mem hq hA.2) _ _]
          simp [mul_assoc, mul_comm]
        · obtain ⟨g, hg⟩ := ih (fun l' hl' => hn l' (List.mem_cons_of_mem _ hl')) hdis
            (g₀ ∘ₗ LinearMap.mulLeft k ((l.map N).reverse.prod).trace)
            (by simpa [hpl] using hmem)
          refine ⟨g, fun x => ?_⟩
          rw [← hg x, List.map_cons, List.prod_cons,
            List.map_congr_left (f := update N p x) (g := N) fun q hq => update_of_ne
                (ne_of_mem_of_not_mem hq hpl) _ _]
          rfl
    exact key C hd.1 hd.2 LinearMap.id (hC.mem p)
  let Fm : MultilinearMap k (fun _ : ι => Matrix S S k) k := MultilinearMap.mk' F
    (fun N p x y => by obtain ⟨g, hg⟩ := hlin N p; simp [hg])
    (fun N p c x => by obtain ⟨g, hg⟩ := hlin N p; simp [hg])
  have hunit : ∀ e : ι → S × S, F (fun p => Matrix.single (e p).1 (e p).2 1) =
      if ∀ p, (e (σ p)).2 = (e p).1 then 1 else 0 := by
    intro e
    show (C.map _).prod = _
    rw [List.map_congr_left fun l hl =>
      trace_prod_reverse_single _ _ (hC.ne_nil l hl) (hC.map_eq l hl)]
    split_ifs with h
    · exact List.prod_eq_one fun x hx => by
        obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
        simp [h]
    · obtain ⟨p, hp⟩ := not_forall.1 h
      obtain ⟨l, hl, hpl⟩ := List.mem_flatten.1 (hC.mem p)
      exact List.prod_eq_zero (List.mem_map.2 ⟨l, hl, if_neg fun h' => hp (h' p hpl)⟩)
  calc F M = Fm fun p => ∑ e : S × S, M p e.1 e.2 • Matrix.single e.1 e.2 (1 : k) := by
        conv_lhs => rw [hM]
        rfl
    _ = ∑ e : ι → S × S, (∏ p, M p (e p).1 (e p).2) *
          if ∀ p, (e (σ p)).2 = (e p).1 then 1 else 0 := by
        rw [Fm.map_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Fm.map_smul_univ, smul_eq_mul, ← hunit]
        rfl
    _ = ∑ a : ι → S, ∏ p, M p (a (σ p)) (a p) := by
        simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
        refine Finset.sum_nbij' (fun e p => (e p).2) (fun a p => (a (σ p), a p))
          (by simp) (by simp) (fun e he => ?_) (by simp) (fun e he => ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
          exact funext fun p => Prod.ext (he p) rfl
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
          simp [he]

variable {H J K : Type*} [Ring H] [HopfAlgebra k H] [Fintype J] [Fintype K] [DecidableEq K]

omit [DecidableEq ι] [Fintype ι] in
/-- An idempotent commuting with matrices can be put into every factor of their product. -/
theorem prod_map_mul_idempotent {P : Matrix S S k} (hP : P * P = P) {M : ι → Matrix S S k}
    (hc : ∀ p, Commute (M p) P) : ∀ {l : List ι}, l ≠ [] →
    (l.map fun p => M p * P).prod = (l.map M).prod * P
  | [p], _ => by simp
  | p :: q :: l, _ => by
    have hX : Commute P ((q :: l).map M).prod :=
      Commute.list_prod_right _ _ fun x hx => by
        obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
        exact (hc r).symm
    simp only [List.map_cons, List.prod_cons] at hX
    rw [List.map_cons, List.prod_cons, prod_map_mul_idempotent hP hc (List.cons_ne_nil q l),
      List.map_cons (f := M), List.prod_cons, mul_assoc (M p) P, ← mul_assoc P, hX.eq,
      mul_assoc _ P, hP]
    simp only [List.map_cons, List.prod_cons, mul_assoc]

/-- **Combinations of traces on closed beads.** When `l` names the cycles of `σ` by `K`, the
functional `∑ j, c j • tr (ρ (·) * P j)` gives the beads `f` on the strands the sum over the
colourings `g` of the cycles of `∏ c (g i)` times the sum of the products of the entries. -/
theorem cycleTrace_sum_trace (ρ : H →ₐ[k] Matrix S S k) (P : J → Matrix S S k)
    (hP : ∀ j, P j * P j = P j) (hc : ∀ j x, Commute (ρ x) (P j)) (c : J → k)
    {σ : Equiv.Perm ι} {l : ι → K} (hl : Surjective l)
    (hσ : ∀ p q, l p = l q ↔ σ.SameCycle p q) (f : ι → H) :
    cycleTrace (∑ j, c j • (Matrix.traceLinearMap S k k ∘ₗ
        LinearMap.mulRight k (P j) ∘ₗ ρ.toLinearMap)) σ (PiTensorProduct.tprod k f) =
      ∑ g : K → J, (∏ i, c (g i)) *
        ∑ a : ι → S, ∏ p, (ρ (f p) * P (g (l p))) (a (σ p)) (a p) := by
  classical
  let _ : Fintype (Quotient (Equiv.Perm.SameCycle.setoid σ)) := Fintype.ofFinite _
  let e : Quotient (Equiv.Perm.SameCycle.setoid σ) ≃ K :=
    Equiv.ofBijective (Quotient.lift l fun p q h => (hσ p q).2 h)
      ⟨fun x y => Quotient.inductionOn₂ x y fun p q h => Quotient.sound ((hσ p q).1 h),
        fun i => let ⟨p, hp⟩ := hl i; ⟨⟦p⟧, hp⟩⟩
  have hout : ∀ q : Quotient (Equiv.Perm.SameCycle.setoid σ), l q.out = e q := fun q => by
    conv_rhs => rw [← Quotient.out_eq q]
    rfl
  rw [cycleTrace_tprod]
  calc listsValue _ (cycleList σ) f
      = ∏ i : K, ∑ j, c j *
          (((orbitList σ (e.symm i).out).map fun p => ρ (f p)).reverse.prod * P j).trace := by
        rw [← e.prod_comp]
        simp only [e.symm_apply_apply, listsValue, cycleList, List.map_map, Finset.prod_map_toList]
        refine Finset.prod_congr rfl fun q _ => ?_
        simp [listWord, map_list_prod, List.map_map, List.map_reverse, Function.comp_def]
    _ = ∑ g : K → J, (∏ i, c (g i)) * ∏ i,
          (((orbitList σ (e.symm i).out).map fun p => ρ (f p) * P
              (g (l p))).reverse.prod).trace := by
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.prod_mul_distrib]
        refine congrArg _ (Finset.prod_congr rfl fun i _ => congrArg Matrix.trace ?_)
        rw [← List.map_reverse, ← List.map_reverse,
          ← prod_map_mul_idempotent (hP (g i)) (fun p => hc (g i) (f p))]
        · refine congrArg List.prod (List.map_congr_left fun p hp => ?_)
          have hp' := mem_orbitList.1 (List.mem_reverse.1 hp)
          rw [← (hσ _ _).2 hp', hout, e.apply_symm_apply]
        · simpa using (isCycleList_cycleList σ).ne_nil _
            (List.mem_map.2 ⟨e.symm i, by simp, rfl⟩)
    _ = _ := by
        refine Finset.sum_congr rfl fun g _ => congrArg _ ?_
        rw [← (isCycleList_cycleList σ).prod_trace, cycleList, List.map_map,
          Finset.prod_map_toList, ← e.prod_comp]
        simp [Function.comp_def]

end Canon.BraidBeads

end
