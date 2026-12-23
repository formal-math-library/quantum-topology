import Canon.Soergel.HochschildHomology.Statements
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.MarkovMirror
import Canon.Lemmas.FurtherTheorems.TriplyGraded.Invariance
import Canon.Lemmas.PLMarkov.Assembly
import Canon.Lemmas.Soergel.MarkovInvariance

/-!
# Link invariance of triply graded homology: proof

The triply graded homology of a braid word is invariant under the Markov moves up to a shift
of its three gradings, hence, by Markov's theorem, it is an invariant of the closure of the
braid.  Its dimensions determine those of the reduced theory, over the differences of the
variables, which is therefore an invariant as well.
-/

namespace Soergel

open scoped Manifold
open KhovanovRozansky.Rasmussen (writhe)
open FurtherTheorems.TriplyGraded (nonempty_tripleHomology_rouquierComplex
  nonempty_tripleHomology_diffModel_of_shift)

/-- **Link invariance of triply graded homology.**  Let `w` be a braid word on `n` strands and
`w'` a braid word on `n'` strands, and let closures `L` and `L'` of their braids be equivalent as
oriented links in `ℝ³`.  Then there are integers `a`, `b`, `c` such that, for all `i`, `p`, `k`,
the part of degree `(i, p, k)` of the triply graded homology of the Rouquier complex of `w` over
`ℚ` is isomorphic to the part of degree `(i + a, p + b, k + c)` of that of `w'`.  The same is true
over the differences of the variables.

Route: Khovanov identifies this homology with the reduced homology of Khovanov and Rozansky and
cites their proof of invariance; here the invariance is proved directly, first over all the
variables. Markov's theorem, `Braid.markovEquiv_of_equivalent_closures`, and
`Braid.rel_of_markovEquiv` reduce it, in `Soergel.exists_shift_of_markovEquiv`, to three facts about
words. Words of the same braid: Rouquier's theorem `Soergel.homotopyEquivalent_rouquierEH_of_mk_eq`
and the homotopy invariance `Soergel.BimoduleComplex.tripleHomology_equiv_of_homotopyEquivalent`.
Conjugation: `Soergel.tripleHomology_rouquierEH_append_comm`, from the trace property
`Soergel.BimoduleComplex.tripleHomology_tensor_comm` of Hochschild homology, which compares both
tensor products with the Koszul complex of the tensor product over the ground ring
(`Soergel.BimoduleComplex.tripleHomology_equiv_of_regular`, `Soergel.mem_iSup_range_shiftSub`,
`Soergel.BimoduleComplex.tripleHomology_equiv_of_blockSwap`). Stabilisation:
`Soergel.nonempty_tripleHomology_rouquierEH_stabilisation_pos` and
`Soergel.nonempty_tripleHomology_rouquierEH_stabilisation_neg`, with the shifts `(-1, 1, -1)` and
`(0, 1, 0)`, from `Soergel.htpyEquiv_rouquierEH_map_extend`,
`Soergel.HHH.nonempty_linearEquiv_Fp_last`, `Soergel.HHH.nonempty_linearEquiv_Fm_last` and
`Soergel.BimoduleComplex.HtpyEquiv.coneEval`. Over the differences: the complex over all the
variables is the polynomial ring in one variable tensored with the complex over the differences
(`FurtherTheorems.TriplyGraded.exists_isExpansion_rouquierModel`), so the dimensions of the homology
over all the variables determine those over the differences
(`FurtherTheorems.TriplyGraded.finrank_tripleHomology_rouquierEH_sub`,
`FurtherTheorems.TriplyGraded.nonempty_tripleHomology_diffModel_of_shift`); Khovanov's complex of a
word has the letters of the inverse word, whose braids are Markov equivalent by
`Braid.MarkovEquiv.mirror`. Departure: the comparison with matrix factorizations and Khovanov's
Lemma 1 on regular sequences are not used; the regular sequences used here are those of the trace
property. A word on no strand closes to the empty link, and then both words are empty. -/
theorem exists_shift_tripleHomology_rouquierEH_linearEquiv_proved {n n' m : ℕ}
    (w : List (Fin (n - 1) × Bool)) (w' : List (Fin (n' - 1) × Bool))
    (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m)
    (hL : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L)
    (hL' : Braid.IsClosure (Braid.BraidGroup.mk n' (FreeGroup.mk w')) L') (h : L.Equivalent L') :
    (∃ a b c : ℤ, ∀ i p k : ℤ,
      Nonempty (tripleHomology (rouquierEH ℚ n w) i p k ≃ₗ[ℚ]
        tripleHomology (rouquierEH ℚ n' w') (i + a) (p + b) (k + c))) ∧
    ∃ a b c : ℤ, ∀ i p k : ℤ,
      Nonempty (tripleHomology (FurtherTheorems.TriplyGraded.rouquierComplex n w) i p k ≃ₗ[ℚ]
        tripleHomology (FurtherTheorems.TriplyGraded.rouquierComplex n' w')
          (i + a) (p + b) (k + c)) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    obtain ⟨_, _, -, ⟨f, -⟩, -⟩ := hL
    have hm : m = 0 := by
      rcases Nat.eq_zero_or_pos m with hm | hm
      · exact hm
      · exact (f ⟨0, hm⟩).elim0
    subst hm
    obtain ⟨_, _, -, ⟨f', hf', -⟩, -⟩ := hL'
    have hn' : n' = 0 := by
      rcases Nat.eq_zero_or_pos n' with hn' | hn'
      · exact hn'
      · obtain ⟨c, -⟩ := hf' ⟨0, hn'⟩
        exact c.elim0
    subst hn'
    have hw (w : List (Fin (0 - 1) × Bool)) : w = [] := by
      cases w with
      | nil => rfl
      | cons x _ => exact x.1.elim0
    rw [hw w, hw w']
    refine ⟨⟨0, 0, 0, fun i p k => ?_⟩, 0, 0, 0, fun i p k => ?_⟩ <;>
    · rw [add_zero, add_zero, add_zero]
      exact ⟨LinearEquiv.refl _ _⟩
  · have hm : 0 < m := by
      obtain ⟨_, _, -, ⟨f, hf, -⟩, -⟩ := hL
      obtain ⟨c, -⟩ := hf ⟨0, hn⟩
      exact c.pos
    have hn' : 0 < n' := by
      obtain ⟨_, _, -, ⟨f', -⟩, -⟩ := hL'
      exact (f' ⟨0, hm⟩).pos
    have hM := Braid.markovEquiv_of_equivalent_closures hn hn' hL hL' h
    refine ⟨exists_shift_of_markovEquiv hM, ?_⟩
    have hM' := hM.mirror
    simp only [Braid.BraidGroup.mirror_mk_mk] at hM'
    obtain ⟨a, b, c, habc⟩ := exists_shift_of_markovEquiv hM'
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨N', rfl⟩ := Nat.exists_eq_add_of_le' hn'
    refine ⟨a, b + writhe w' - writhe w, c, fun i p k => ?_⟩
    obtain ⟨e⟩ := nonempty_tripleHomology_rouquierComplex w i p k
    obtain ⟨e'⟩ := nonempty_tripleHomology_rouquierComplex w' (i + a)
      (p + (b + writhe w' - writhe w)) (k + c)
    obtain ⟨e''⟩ := nonempty_tripleHomology_diffModel_of_shift habc i (p - writhe w) k
    rw [show p + (b + writhe w' - writhe w) - writhe w' = p - writhe w + b by ring] at e'
    exact ⟨(e.trans e'').trans e'.symm⟩

end Soergel
