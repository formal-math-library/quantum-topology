import Canon.Bridge.Proofs.HigherCat.Completion.Universal
import Canon.Lemmas.HigherCat.KMonoidalLevel
import Canon.Lemmas.HigherCat.LoopDelooping
import Canon.Other.Proofs.HigherCategory.SegalSpace.KTuplyMonoidal

/-!
# Inner completions of pointed connected spaces are Dwyer–Kan equivalences

When the levels with an index `0` at one of the first `k` places are weakly contractible, the
spaces of objects and of the first `k - 1` iterated arrows have one component, and the space of
`k`-fold arrows is the inner part at `(1, …, 1)`. So a map of such spaces is a Dwyer–Kan
equivalence as soon as its inner part at `(1, …, 1)` is one.

## Main results

* `TangleGeneral.Free.isSurjDwyerKan_of_whiskerLeft_onesIncl`
* `TangleGeneral.Free.isDwyerKanEquivalence_of_isInnerCompletion`
-/

universe u

open CategoryTheory Simplicial Opposite CartesianMonoidalCategory HigherCat

namespace TangleGeneral.Free

open NUpleSimplicialSpace

/-- Putting `k` indices `1` in front of a multi-index. -/
def onesIncl (k n : ℕ) : (Fin n → SimplexCategory) ⥤ (Fin (n + k) → SimplexCategory) :=
  match k with
  | 0 => 𝟭 _
  | k + 1 => onesIncl k n ⋙ consAt (n + k) ⦋1⦌

/-- The first `k` indices put in front are `1`. -/
theorem onesIncl_comp_eval_of_lt (k n : ℕ) (p : Fin (n + k)) (hp : (p : ℕ) < k) :
    onesIncl k n ⋙ Pi.eval (fun _ : Fin (n + k) => SimplexCategory) p =
      (Functor.const _).obj ⦋1⦌ := by
  induction k with
  | zero => exact absurd hp (Nat.not_lt_zero _)
  | succ k ih =>
    induction p using Fin.cases with
    | zero => rfl
    | succ q => exact ih q (Nat.succ_lt_succ_iff.1 hp)

/-- After the indices put in front comes the multi-index. -/
theorem onesIncl_comp_eval_of_eq (k n : ℕ) (p : Fin (n + k)) (i : Fin n)
    (hp : (p : ℕ) = k + i) :
    onesIncl k n ⋙ Pi.eval (fun _ : Fin (n + k) => SimplexCategory) p =
      Pi.eval (fun _ : Fin n => SimplexCategory) i := by
  induction k with
  | zero =>
    obtain rfl : p = i := Fin.ext (by omega)
    rfl
  | succ k ih =>
    induction p using Fin.cases with
    | zero => simp only [Fin.val_zero] at hp; omega
    | succ q => exact ih q (by rw [Fin.val_succ] at hp; omega)

/-- A map of diagrams of Kan complexes whose levels with an index `0` at one of the first `k`
places are weakly contractible is a surjective Dwyer–Kan equivalence when its restriction to
the levels with indices `1` at these places is one. -/
theorem isSurjDwyerKan_of_whiskerLeft_onesIncl (k : ℕ) {n : ℕ}
    {X Y : NUpleSimplicialSpace.{u} (n + k)} (f : X ⟶ Y)
    (kX : ∀ K, SSet.KanComplex (X.obj K)) (kY : ∀ K, SSet.KanComplex (Y.obj K))
    (hX : ∀ (L : Fin (n + k) → SimplexCategory) (i : Fin (n + k)), (i : ℕ) < k → L i = ⦋0⦌ →
      IsWeakEquivalence (toUnit (X.obj (op L))))
    (hY : ∀ (L : Fin (n + k) → SimplexCategory) (i : Fin (n + k)), (i : ℕ) < k → L i = ⦋0⦌ →
      IsWeakEquivalence (toUnit (Y.obj (op L))))
    (h : IsSurjDwyerKan (Functor.whiskerLeft (onesIncl k n).op f)) : IsSurjDwyerKan f := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have h₁ : IsSurjDwyerKan ((curryMap f).app (op ⦋1⦌)) :=
      ih _ (fun _ => kX _) (fun _ => kY _)
        (fun L i hi h0 => hX _ i.succ (Nat.succ_lt_succ hi) h0)
        (fun L i hi h0 => hY _ i.succ (Nat.succ_lt_succ hi) h0) h
    refine ⟨fun y => ?_, fun x x' => ?_⟩
    · have hf : IsWeakEquivalence (f.app (op (zeroIndex (n + k + 1)))) :=
        (hY _ 0 (Nat.succ_pos k) rfl).of_comp_right
          (by rw [comp_toUnit]; exact hX _ 0 (Nat.succ_pos k) rfl)
      obtain ⟨c, hc⟩ := hf.bijective_mapπ₀.2 (SSet.π₀.mk y)
      obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
      exact ⟨x, hc⟩
    · exact (isSurjDwyerKan_iff_of_square (b := hoPullbackFunctor.fst _ _)
        (homSpaceMapOfEq_comp_fst f (x := x) (y := x') rfl rfl)
        (kanComplex_homSpace_obj kX x x') (kanComplex_homSpace_obj kY _ _) (fun _ => kX _)
        (fun _ => kY _)
        (fun K => isWeakEquivalence_homSpace_fst kX x x' K.unop (hX _ 0 (Nat.succ_pos k) rfl))
        (fun K => isWeakEquivalence_homSpace_fst kY _ _ K.unop
          (hY _ 0 (Nat.succ_pos k) rfl))).2 h₁

/-- Surjective Dwyer–Kan equivalences do not see a renumbering of the places. -/
theorem isSurjDwyerKan_of_whiskerLeft_castIndexFunctor {a b : ℕ} (h : a = b)
    {X Y : NUpleSimplicialSpace.{u} b} {f : X ⟶ Y}
    (hf : IsSurjDwyerKan (Functor.whiskerLeft (castIndexFunctor h).op f)) : IsSurjDwyerKan f := by
  subst h
  exact hf

/-- An inner completion between diagrams of Kan complexes whose levels with an index `0` at one
of the first `k` places are weakly contractible is a Dwyer–Kan equivalence. -/
theorem isDwyerKanEquivalence_of_isInnerCompletion {k n : ℕ}
    {X Y : NUpleSimplicialSpace.{u} (k + n)} {c : X ⟶ Y}
    (hc : Canon.MultiSimplicialSpace.IsInnerCompletion c)
    (kX : ∀ K, SSet.KanComplex (X.obj K)) (kY : ∀ K, SSet.KanComplex (Y.obj K))
    (hX : ∀ (L : Fin (k + n) → SimplexCategory) (i : Fin (k + n)), (i : ℕ) < k → L i = ⦋0⦌ →
      IsWeakEquivalence (toUnit (X.obj (op L))))
    (hY : ∀ (L : Fin (k + n) → SimplexCategory) (i : Fin (k + n)), (i : ℕ) < k → L i = ⦋0⦌ →
      IsWeakEquivalence (toUnit (Y.obj (op L)))) :
    IsDwyerKanEquivalence c := by
  refine IsSurjDwyerKan.isDwyerKanEquivalence kY
    (isSurjDwyerKan_of_whiskerLeft_castIndexFunctor (Nat.add_comm n k)
      (isSurjDwyerKan_of_whiskerLeft_onesIncl k _ (fun _ => kX _) (fun _ => kY _)
        (fun L i hi h0 => hX _ (Fin.cast (Nat.add_comm n k) i) hi h0)
        (fun L i hi h0 => hY _ (Fin.cast (Nat.add_comm n k) i) hi h0) ?_))
  have he : onesIncl k n ⋙ castIndexFunctor (Nat.add_comm n k) =
      Canon.MultiSimplex.innerIncl (n := n) fun _ : Fin k => ⦋1⦌ := by
    refine Functor.pi_ext _ _ fun j => ?_
    induction j using Fin.addCases with
    | left i =>
      refine (onesIncl_comp_eval_of_lt k n _ i.isLt).trans ?_
      simp [Canon.MultiSimplex.innerIncl]
    | right i =>
      refine (onesIncl_comp_eval_of_eq k n _ i (Fin.val_natAdd k i)).trans ?_
      simp [Canon.MultiSimplex.innerIncl]
  have key : ∀ F : (Fin n → SimplexCategory) ⥤ (Fin (k + n) → SimplexCategory),
      F = Canon.MultiSimplex.innerIncl (n := n) (fun _ : Fin k => ⦋1⦌) →
        IsSurjDwyerKan (Functor.whiskerLeft F.op c) := by
    rintro _ rfl
    exact isSurjDwyerKan_of_universal (hc.level _)
  exact key _ he

end TangleGeneral.Free
