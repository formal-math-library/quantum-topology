import Canon.Other.Proofs.Lemmas.Braid.BlockCable
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedClosure
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Block.WordMap

/-!
# Block cables read from the other side

A block cable read from the other side is the word of blocks of the word read from there, and the
labels of its positions are the blocks, in that order.

## Main results

* `Canon.BraidWord.blockLetters_map_rev`
* `Canon.BraidWord.ofFn_blockLabels_rev`
-/

noncomputable section

open Finset

namespace Canon.BraidWord

open BraidGroup CableFormula

variable {n : ℕ} {κ κ' : Type*}

theorem ofFn_comp_rev {α : Type*} (g : Fin n → α) :
    List.ofFn (g ∘ Fin.rev) = (List.ofFn g).reverse := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp [List.getElem_reverse]
  congr 1
  ext
  simp
  omega

/-- A list indexed by numbered pairs is that of the blocks. -/
theorem ofFn_finSigmaFinEquiv_symm {α : Type*} : ∀ {m : ℕ} {s : Fin m → ℕ}
    (g : (Σ p, Fin (s p)) → α),
    List.ofFn (g ∘ finSigmaFinEquiv.symm) =
      (List.ofFn fun p => List.ofFn fun k => g ⟨p, k⟩).flatten
  | 0, s, g => by simp
  | m + 1, s, g => by
    rw [List.ofFn_succ' (f := fun p => List.ofFn fun k => g ⟨p, k⟩), List.concat_eq_append,
      List.flatten_append, List.flatten_singleton,
      ← ofFn_finSigmaFinEquiv_symm (s := fun p => s p.castSucc) fun x => g ⟨x.1.castSucc, x.2⟩,
      ← List.ofFn_fin_append, List.ofFn_congr (Fin.sum_univ_castSucc s)]
    congr 1
    funext i
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left, Function.comp_apply]
      obtain ⟨⟨p, k⟩, rfl⟩ := finSigmaFinEquiv.surjective i
      refine congrArg g ?_
      rw [Equiv.symm_apply_eq, Equiv.symm_apply_apply, Fin.ext_iff]
      simp [finSigmaFinEquiv_apply]
    | right k =>
      simp only [Fin.append_right, Function.comp_apply]
      refine congrArg g ?_
      rw [Equiv.symm_apply_eq, Fin.ext_iff]
      simp [finSigmaFinEquiv_apply]
      exact Finset.sum_congr rfl fun i _ => congrArg s (Fin.ext rfl)

/-- The letters read from the other side, by their numbers. -/
theorem map_rev_natLetters {N : ℕ} (v : BraidWord N) :
    ((v.map (Prod.map Fin.rev id) : BraidWord N).map fun a => ((a.1 : ℕ), a.2)) =
      (natLetters v).map (Prod.map (N - 2 - ·) id) := by
  simp only [natLetters, List.map_map]
  refine List.map_congr_left fun a _ => Prod.ext ?_ rfl
  simp only [Function.comp_apply, Prod.map_fst, Fin.val_rev]
  omega

/-- The labels of the positions of a block cable read from the other side are the blocks. -/
theorem ofFn_blockLabels_rev {ι : Type*} (f : Fin n → ι) (q : ι → ℕ) (g : (Σ i, Fin (q i)) → κ') :
    List.ofFn ((fun P => g ⟨f (finSigmaFinEquiv.symm P).1, (finSigmaFinEquiv.symm P).2.rev⟩) ∘
        (Fin.rev : Fin (∑ p, q (f p)) → _)) =
      (List.ofFn (f ∘ Fin.rev)).flatMap fun i => List.ofFn fun k => g ⟨i, k⟩ := by
  rw [ofFn_comp_rev]
  refine (congrArg List.reverse (ofFn_finSigmaFinEquiv_symm
    fun x : Σ p, Fin (q (f p)) => g ⟨f x.1, x.2.rev⟩)).trans ?_
  rw [List.reverse_flatten, List.map_ofFn, ← ofFn_comp_rev, List.flatMap_def, List.map_ofFn]
  congr 2
  funext p
  simp only [Function.comp_apply, ← ofFn_comp_rev]
  simp [Function.comp_def]

theorem length_flatMap_take (B : κ → List κ') (c : Fin n → κ) (k : ℕ) :
    (((List.ofFn c).take k).flatMap B).length =
      ∑ j with j.1 < k, (B (c j)).length := by
  rw [List.length_flatMap, List.map_take, List.map_ofFn, List.sum_take_ofFn]
  rfl

variable (B : κ → List (TangleEnd κ'))

/-- **A block cable read from the other side is the word of blocks.** -/
theorem blockLetters_map_rev : ∀ (w : BraidWord (n + 1)) (s : Fin (n + 1) → ℕ)
    (c : Fin (n + 1) → κ) (_ : ∀ p, s p = (B (c p.rev)).length),
    (blockLetters w s).map (Prod.map (∑ p, s p - 2 - ·) id) =
      blockWordLetters B c (w.map (Prod.map Fin.rev id))
  | [], _, _, _ => rfl
  | (e, o) :: w, s, c, hs => by
    rw [blockLetters_cons, List.map_append, List.map_cons, blockWordLetters]
    congr 1
    · have hl : B (c (Fin.rev e).succ) = B (c (left e).rev) :=
        congrArg (fun x => B (c x)) (Fin.ext (by
          have := e.isLt
          simp [left]; omega))
      have hr : B (c (Fin.rev e).castSucc) = B (c (right e).rev) :=
        congrArg (fun x => B (c x)) (Fin.ext (by
          have := e.isLt
          simp [right]))
      have hoff : (((upEnds c).take (Fin.rev e : ℕ)).flatMap fun x => B x.1).length =
          ∑ p with (right e).1 < p.1, s p := by
        have h : ((upEnds c).take (Fin.rev e : ℕ)).flatMap (fun x => B x.1) =
            ((List.ofFn c).take (Fin.rev e : ℕ)).flatMap B := by
          rw [upEnds_eq_ofFn, ← show (List.ofFn c).map (fun k => (k, true)) =
            List.ofFn fun i => (c i, true) by simp [List.map_ofFn, Function.comp_def],
            ← List.map_take, List.flatMap_map]
        rw [h, length_flatMap_take]
        refine Finset.sum_equiv Fin.revPerm (fun j => ?_) fun j _ => by simp [hs]
        have := e.isLt
        have := j.isLt
        refine Iff.trans ?_ (Finset.mem_filter_univ _).symm
        simp only [right, Fin.revPerm_apply, Fin.val_rev, Finset.mem_filter_univ]
        omega
      have hsplit : blockStart s (right e) + s (right e) + (∑ p with (right e).1 < p.1, s p) =
          ∑ p, s p := by
        have h := Finset.sum_filter_add_sum_filter_not univ (fun p => p.1 < (right e).1) s
        have h' : ({p | ¬ p.1 < (right e).1} : Finset (Fin (n + 1))) =
            insert (right e) ({p | (right e).1 < p.1} : Finset (Fin (n + 1))) := by
          ext p
          simp [Fin.ext_iff]
          omega
        rw [h', Finset.sum_insert (by simp), ← add_assoc] at h
        refine Eq.trans ?_ h
        congr 2
        exact Finset.sum_congr (by ext p; simp) fun _ _ => rfl
      rw [blockStart_right] at hsplit
      simp only [blockGrid, letterGrid, SlicedTangle.revGrid, hl, hr, hoff, ← hs,
          List.map_map, Prod.map_fst,
        Prod.map_snd, id]
      refine List.map_congr_left fun i hi => ?_
      have := add_two_le_of_mem_gridLetters hi
      simp only [Function.comp_apply, Prod.map_apply, id]
      refine Prod.ext ?_ rfl
      simp only
      omega
    · have ih := blockLetters_map_rev w (s ∘ Equiv.swap (left e) (right e))
        (coloursAbove c (Fin.rev e)) fun p => by
          rw [coloursAbove_rev, Function.comp_apply, hs]
      rwa [show ∑ p, (s ∘ Equiv.swap (left e) (right e)) p = ∑ p, s p from sum_comp_swap s e] at ih

end Canon.BraidWord
