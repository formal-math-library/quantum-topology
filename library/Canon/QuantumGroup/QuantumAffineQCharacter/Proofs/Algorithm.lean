import Canon.Lemmas.QuantumAffine.Algorithm
import Canon.Lemmas.QuantumAffine.Expansion
import Canon.QuantumGroup.QuantumAffineQCharacter.Statements

/-!
# The algorithm of Frenkel and Mukhin

The character of a module decomposes at each node into expansions, and the expansions are unique,
so every run of the algorithm is a run along one fixed choice of expansions, which reproduces a
character with one dominant monomial.
-/

open Module

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine _root_.QuantumAffine.RankOne

/-- The q-character decomposes at each node into expansions of its monomials dominant there. -/
theorem exists_expansion_decomposition {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    {q : ℂˣ} (hfin : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) (V : TypeOneModule C q) (j : I)
    (L : (I × ℂˣ →₀ ℤ) → (I × ℂˣ →₀ ℤ) →₀ ℕ)
    (hL : ∀ m, IsDominantAt j m → IsSl2Expansion C q j m (L m)) :
    ∃ coeff : (I × ℂˣ →₀ ℤ) →₀ ℕ,
      (∀ m, coeff m ≠ 0 → IsDominantAt j m ∧ (qCharacter C q V).coeff m ≠ 0) ∧
      ∀ r, (qCharacter C q V).coeff r =
        ((∑ m ∈ (qCharacter C q V).coeff.support, coeff m * L m r : ℕ) : ℤ) := by
  classical
  set hq' := qPow_sub_inv_ne_zero (C := C) hq
  set A := loopAction C q V V.typeOne.1 hq'
  obtain ⟨coeff, hdom, -, hdec⟩ := (A.onlyAt j).exists_node_decomposition C.cartan_diag
    C.cartan_nonpos C.d_pos hq hfin.shortStrings (A.onlyNode_onlyAt j)
    (LoopAction.fullAt_onlyAt (isFull_loopAction V.typeOne.1 hq' j))
    (dom := IsDominantAt j)
    (fun N hN v p hv hplus hp => exists_dominantAt_of_singular hfin hfin.shortStrings
      V.typeOne hq j hN hv
      (fun n => by simpa [LoopAction.onlyAt, loopAction] using! hplus j n) hp)
    (L := fun m => ⇑(L m))
    (fun m r hm hr => by
      obtain ⟨β, hβ⟩ := ((hL m hm).spec hq).2.1 r hr
      exact ⟨_, hβ.trans (sub_sum_eq_add_nodeRoots β)⟩)
    fun m hm W _ _ _ B u hB hBs hu hplus hu' n => by
      obtain ⟨g, -, -, hg⟩ := exists_mult_of_isSimple (k := ℂ) (q := qPow C q j) (hq' j)
        (fun h => hq (h.of_pow (C.d_pos j).ne')) (m := nodeExponent j m) hm
      exact Int.ofNat_inj.1 (((hL m hm).spec hq).2.2 g hg n |>.trans
        (hg W B u hB hBs hu hplus hu' _).symm)
  have hsub : coeff.support ⊆ (qCharacter C q V).coeff.support := fun m hm =>
    Finsupp.mem_support_iff.2 ((coeff_qCharacter_ne_zero_iff V.typeOne hq m).2 (hdom m hm).2)
  refine ⟨coeff, fun m hm => ⟨(hdom m (Finsupp.mem_support_iff.2 hm)).1,
    Finsupp.mem_support_iff.1 (hsub (Finsupp.mem_support_iff.2 hm))⟩, fun r => ?_⟩
  rw [coeff_qCharacter V.typeOne hq, Nat.cast_inj]
  exact (hdec r).trans (Finsupp.sum_of_support_subset _ hsub (fun m k => k * L m r)
    fun m _ => Nat.zero_mul _)

/-- The algorithm computes the q-character of a module with one dominant monomial of coefficient
one, whatever is chosen among the monomials with no higher one left: each monomial that may come
next is admissible, has an expansion and is not a second dominant one, every unfinished run goes
on, the runs are bounded, so one finishes, and a finished one has the coefficients of the
q-character.

Route: Frenkel and Mukhin argue on a coloured graph of the monomials of the character, a tree with
the highest one as root, and exchange vertices between the parts of its decompositions as the
algorithm goes on. Here the decomposition at each node stays fixed and only counts how often each
expansion occurs (`exists_expansion_decomposition`, from `LoopAction.exists_node_decomposition`,
which also stands for their lemma that the factors `A⁻¹` of a node restrict to those of `sl₂`);
expansions exist and are unique by `exists_isSl2Expansion` and `IsSl2Expansion.eq`. In place of the
graph, `Special.invariant_of_reaches` carries an invariant of the coefficients and colours along a
run. Monomials are ordered by their quotients, and no order of the weights is chosen. -/
theorem algorithm_computes_qCharacter_proved {I : Type} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (q : ℂˣ) (hfin : C.IsFiniteType) (_hsimple : C.IsIndecomposable)
    (_hcoprime : Finset.univ.gcd C.d = 1) (hq : ¬ IsOfFinOrder q) (V : TypeOneModule C q)
    (top : I × ℂˣ →₀ ℤ)
    (_htop : IsDominant top) (hone : (qCharacter C q V).coeff top = 1)
    (hunique : ∀ m, (qCharacter C q V).coeff m ≠ 0 → IsDominant m → m = top) :
    (∀ S k, ReachesAlong C q (IsAProductBelow C q) top S k →
      (∀ m, CanExpandAlong (IsAProductBelow C q) S m → S.IsAdmissibleAt m ∧
        (∃ S', IsExpansion C q S m S') ∧ (m ≠ top → ¬ IsDominant m)) ∧
      (¬ S.IsFinished → ∃ m, CanExpandAlong (IsAProductBelow C q) S m)) ∧
    (∃ N, ∀ S k, ReachesAlong C q (IsAProductBelow C q) top S k → k ≤ N) ∧
    (∃ S k, ReachesAlong C q (IsAProductBelow C q) top S k ∧ S.IsFinished) ∧
    ∀ S k, ReachesAlong C q (IsAProductBelow C q) top S k → S.IsFinished →
      ∀ m, (S.s m : ℤ) = (qCharacter C q V).coeff m := by
  classical
  -- the expansions
  choose E hE using fun j m (hm : IsDominantAt j m) => exists_isSl2Expansion (C := C) hq hm
  let L : I → (I × ℂˣ →₀ ℤ) → (I × ℂˣ →₀ ℤ) →₀ ℕ := fun j m =>
    if hm : IsDominantAt j m then E j m hm else 0
  have hL : ∀ j m (hm : IsDominantAt j m), L j m = E j m hm := fun j m hm => dif_pos hm
  choose coeff hdom hdec using fun j => exists_expansion_decomposition (C := C) hfin hq V j
    (L j) fun m hm => by rw [hL j m hm]; exact hE j m hm
  set P := qCharacter C q V
  have hnn : ∀ x, 0 ≤ P.coeff x := fun x => by
    rw [coeff_qCharacter V.typeOne hq]; exact Nat.cast_nonneg _
  have hS : Special C q L top (fun x => (P.coeff x).toNat) P.coeff.support
      (fun j m => coeff j m) :=
    { below_trans := fun _ _ _ hab hbc => hab.trans hfin hq hbc
      mem_supp := fun n => by
        rw [Finsupp.mem_support_iff]
        constructor <;> intro h0
        · intro h1
          exact h0 (le_antisymm (Int.toNat_eq_zero.1 h1) (hnn n))
        · exact fun h1 => h0 (by simp [h1])
      expansion_eq := fun j m L' hL' => by rw [hL j m hL'.1]; exact hL'.eq hq (hE j m hL'.1)
      expansion_self := fun j m hm => by rw [hL j m hm]; exact ((hE j m hm).spec hq).1
      expansion_lt := fun j m n hm hne hn => by
        rw [hL j m hm] at hn
        obtain ⟨β, rfl⟩ := ((hE j m hm).spec hq).2.1 n hn
        exact ⟨hne, β.mapDomain (Prod.mk j), sub_sum_add_aProduct β⟩
      coeff_dom := fun j m hm => ⟨(hdom j m hm).1, Finsupp.mem_support_iff.2 (hdom j m hm).2⟩
      decomposition := fun j n => by rw [hdec j n, Int.toNat_natCast]
      top_one := by simp [hone]
      unique_dom := fun n hn h => hunique n (Finsupp.mem_support_iff.1 hn) h }
  have hexp : ∀ S k, ReachesAlong C q (IsAProductBelow C q) top S k →
      ∀ m, CanExpandAlong (IsAProductBelow C q) S m → S.IsAdmissibleAt m ∧
        (∃ S', IsExpansion C q S m S') ∧ (m ≠ top → ¬ IsDominant m) := fun S k h m hm => by
    obtain ⟨hadm, hndom⟩ := (hS.invariant_of_reaches h).1.isAdmissibleAt hS hm
    have hex : IsExpansion C q S m (S.process C q (fun j => L j m) m hm.2.1
        fun j hj => by rw [hL j m (hadm j hj)]; exact hE j m _) :=
      ⟨hadm, hm.2.1, _, _, rfl⟩
    exact ⟨hadm, ⟨_, hex⟩, hndom⟩
  have hnext : ∀ S k, ReachesAlong C q (IsAProductBelow C q) top S k → ¬ S.IsFinished →
      ∃ m, CanExpandAlong (IsAProductBelow C q) S m := fun S k h hnot => by
    simp only [Algorithm.State.IsFinished, not_forall] at hnot
    obtain ⟨n, hn, hnd⟩ := hnot
    exact hS.exists_canExpand h hn hnd
  refine ⟨fun S k h => ⟨hexp S k h, hnext S k h⟩,
    ⟨P.coeff.support.card, fun S k h => hS.steps_le h⟩, ?_, fun S k h hfinal m => ?_⟩
  · by_contra hnone
    have hall : ∀ k, ∃ S, ReachesAlong C q (IsAProductBelow C q) top S k := fun k => by
      induction k with
      | zero => exact ⟨_, ReachesAlong.start⟩
      | succ k ih =>
        obtain ⟨S, hSk⟩ := ih
        obtain ⟨m, hm⟩ := hnext S k hSk fun hf => hnone ⟨S, k, hSk, hf⟩
        obtain ⟨-, ⟨S', hS'⟩, -⟩ := hexp S k hSk m hm
        exact ⟨S', hSk.step hm hS'⟩
    obtain ⟨S, hSk⟩ := hall (P.coeff.support.card + 1)
    exact Nat.not_succ_le_self _ (hS.steps_le hSk)
  · rw [hS.eq_of_terminal h hfinal m]
    exact Int.toNat_of_nonneg (hnn m)

end QuantumGroup.QuantumAffine
