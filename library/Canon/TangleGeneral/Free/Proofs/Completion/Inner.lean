import Canon.Bridge.Proofs.HigherCat.NFoldConverse
import Canon.HigherCat.KMonoidal
import Canon.Lemmas.HigherCat.BarSpace
import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.HigherCat.HybridDiscrete
import Canon.Lemmas.HigherCat.StrictModel
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.Inner
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InnerRetract
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.UnderlyingFold.Replacement

/-!
# Completing a delooped diagram in its last directions

A `(k + n)`-fold Segal space of Kan complexes whose levels with a `0` among the first `k` indices
are contractible is a `k`-fold Segal monoid in `n`-fold Segal spaces. Completing the inner parts
and replacing the contractible levels by points gives a `k`-monoidal complete `n`-fold Segal space
in delooped form.

## Main results

* `TangleGeneral.Free.exists_innerCompletion`
-/

open CategoryTheory Simplicial Opposite Limits HigherCat
open CartesianMonoidalCategory (toUnit toUnit_unique isTerminalTensorUnit)

namespace TangleGeneral.Free

variable {k n : ℕ}

/-- Contractibility by the map to the unit is contractibility by the map to the terminal object. -/
theorem isWeakEquivalence_toUnit_iff_from (A : SSet.{0}) :
    IsWeakEquivalence (toUnit A) ↔ Canon.IsWeakEquivalence (terminal.from A) := by
  let e := (isTerminalTensorUnit (C := SSet.{0})).uniqueUpToIso terminalIsTerminal
  rw [← Bridge.isWeakEquivalence_iff, ← terminal.hom_ext (toUnit A ≫ e.hom) (terminal.from A)]
  exact (Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso e.hom)).symm

/-- Fixing the first indices of an `n`-fold Segal space leaves one in the remaining
directions. -/
theorem isNFoldSegalSpace_innerPart {T : Canon.MultiSimplicialSpace.{0} (k + n)}
    (hT : T.IsNFoldSegalSpace) (a : Canon.MultiSimplex k) :
    (T.innerPart a).IsNFoldSegalSpace where
  isKan _ := hT.isKan _
  isSegal i b := by
    rw [Canon.MultiSimplicialSpace.innerPart_direction]
    exact hT.isSegal _ _
  essentiallyConstant i b hb := by
    show Canon.IsWeakEquivalence
      (T.map ((Canon.MultiSimplex.innerIncl a).map (Canon.MultiSimplicialSpace.toZeroAbove i b)).op)
    rw [Canon.MultiSimplex.innerIncl_map_toZeroAbove, op_comp, Functor.map_comp, eqToHom_op,
      eqToHom_map]
    exact (Canon.IsWeakEquivalence.of_isIso _).comp (hT.essentiallyConstant _ _ (by simp [hb]))

/-- A `k`-fold Segal monoid in complete `n`-fold Segal spaces is a `(k + n)`-fold Segal space. -/
theorem isNFoldSegalSpace_of_isKTuplyMonoidal {T : Canon.MultiSimplicialSpace.{0} (k + n)}
    (hT : T.IsKTuplyMonoidal) : T.IsNFoldSegalSpace := by
  have he : ∀ L : Canon.MultiSimplex (k + n), ∃ a b,
      L = (Canon.MultiSimplex.innerIncl a).obj b := fun L =>
    ⟨fun i => L (Fin.castAdd n i), fun i => L (Fin.natAdd k i), funext fun j => by
      induction j using Fin.addCases <;> simp⟩
  refine ⟨⟨Canon.MultiSimplicialSpace.kanComplex_of_innerPart T fun a b =>
    (hT.isComplete a).isKan b, fun i => ?_⟩, fun i => ?_⟩
  · refine Fin.addCases (fun i L => hT.segal i L) (fun i L => ?_) i
    obtain ⟨a, b, rfl⟩ := he L
    rw [← Canon.MultiSimplicialSpace.innerPart_direction]
    exact (hT.isComplete a).isSegal _ _
  · refine Fin.addCases (fun i L hL => ?_) (fun i L hL => ?_) i
    · refine (Canon.IsWeakEquivalence.comp_iff_left (hT.contractible i L hL)).1 ?_
      rw [terminal.comp_from]
      refine hT.contractible i _ ?_
      simp [Canon.MultiSimplicialSpace.zeroAbove, hL]
    · obtain ⟨a, b, rfl⟩ := he L
      have h : Canon.IsWeakEquivalence (T.map ((Canon.MultiSimplex.innerIncl a).map
          (Canon.MultiSimplicialSpace.toZeroAbove i b)).op) :=
        (hT.isComplete a).essentiallyConstant i b (by simpa using hL)
      rw [Canon.MultiSimplex.innerIncl_map_toZeroAbove, op_comp, Functor.map_comp] at h
      exact (Canon.IsWeakEquivalence.comp_iff_right
        (Canon.IsWeakEquivalence.of_isIso _)).1 h

/-- A `k`-fold Segal monoid in complete `n`-fold Segal spaces is a connected `k`-hybrid
`(k + n)`-fold Segal space. -/
theorem isHybrid_and_isJConnected_of_isKTuplyMonoidal {T : NUpleSimplicialSpace.{0} (k + n)}
    (hT : Canon.MultiSimplicialSpace.IsKTuplyMonoidal T) :
    IsHybrid (0 + k) T ∧ ∀ j, j + 1 = k → IsJConnected j T := by
  have hS := isNFoldSegalSpace_of_isKTuplyMonoidal hT
  have h0 : ∀ (i : Fin (k + n)), (i : ℕ) < k → ∀ L x : Fin (k + n) → SimplexCategory,
      IsWeakEquivalence (toUnit (T.obj (op ((freezeFunctor i L).obj x)))) := fun i hi L x => by
    refine (isWeakEquivalence_toUnit_iff_from _).2 (hT.contractible ⟨i, hi⟩ _ ?_)
    change (freezeFunctor i L).obj x i = ⦋0⦌
    rw [freezeFunctor_obj_apply, if_neg (lt_irrefl i)]
    exact if_pos rfl
  refine ⟨⟨Bridge.isNFoldSegal_of_canon hS, fun K => hS.isKan _, fun i hi L => ?_,
    fun j hj => ?_⟩, fun j hj i hi L => ?_⟩
  · rw [Nat.zero_add] at hi
    revert hi
    refine Fin.addCases (fun i hi => absurd hi (by simp)) (fun i _ => ?_) i
    refine Bridge.isCompleteSegalSpace_of_canon ?_
    have e : zeroAfter (Fin.natAdd k i) L = (Canon.MultiSimplex.innerIncl
        fun a => L (Fin.castAdd n a)).obj (zeroAfter i fun a => L (Fin.natAdd k a)) :=
      funext fun j => by
        induction j using Fin.addCases with
        | left a =>
          rw [Canon.MultiSimplex.innerIncl_obj_castAdd, zeroAfter, if_neg]
          simp [Fin.lt_def]
          omega
        | right a =>
          simp [zeroAfter, Fin.natAdd_lt_natAdd_iff]
    show (Canon.MultiSimplicialSpace.direction T _ _).IsCompleteSegalSpace
    rw [e, ← Canon.MultiSimplicialSpace.innerPart_direction]
    exact (hT.isComplete _).isComplete i _ fun _ h => if_pos h
  · rw [Nat.zero_add] at hj
    refine (satisfiesSC_iff_isWeakEquivalence _ _).2 fun L => ⟨⟨PUnit, ?_⟩, fun x => ?_⟩
    · refine ⟨discreteHomEquiv.symm fun _ => PUnit.unit, IsWeakEquivalence.of_comp_right
        ((isWeakEquivalence_toUnit_discrete_iff PUnit.{1}).2 ⟨inferInstance⟩) ?_⟩
      rw [toUnit_unique (_ ≫ toUnit _) (toUnit _)]
      exact h0 j hj L _
    · refine IsWeakEquivalence.of_comp_right (h0 j hj L x) ?_
      rw [toUnit_unique (_ ≫ toUnit _) (toUnit _)]
      exact h0 j hj L _
  · exact h0 i (by omega) _ L

/-- An inner completion followed by a levelwise weak equivalence to a diagram of Kan complexes is an
inner completion. -/
theorem isInnerCompletion_comp {X Y Z : NUpleSimplicialSpace.{0} (k + n)} {c : X ⟶ Y}
    (hc : Canon.MultiSimplicialSpace.IsInnerCompletion c) (φ : Y ⟶ Z)
    (hφ : ∀ K, IsWeakEquivalence (φ.app K)) (hZ : ∀ K, SSet.KanComplex (Z.obj K)) :
    Canon.MultiSimplicialSpace.IsInnerCompletion (c ≫ φ) where
  level m := by
    have h : Canon.IsLevelwiseWeakEquivalence
        (Functor.whiskerLeft (Canon.MultiSimplex.innerIncl m).op φ) := fun K =>
      (Bridge.isWeakEquivalence_iff _).2 (hφ _)
    refine ⟨(hc.level m).isNFold, (hc.level m).isComplete.of_levelwise h fun _ => hZ _,
      fun W hW hW' => ?_⟩
    rw [Functor.whiskerLeft_comp, Canon.mapSpace.precomp_comp]
    exact (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise h hW').comp
      ((hc.level m).universal W hW hW')

/-- A `(k + n)`-fold Segal space of Kan complexes with contractible levels at a `0` among the
first `k` indices has an inner completion that is `k`-monoidal. -/
theorem exists_innerCompletion {T₀ : NUpleSimplicialSpace.{0} (k + n)} (hS : IsNFoldSegal T₀)
    (hK : ∀ K, SSet.KanComplex (T₀.obj K))
    (h0 : ∀ (L : Fin (k + n) → SimplexCategory) (i : Fin (k + n)), (i : ℕ) < k → L i = ⦋0⦌ →
      IsWeakEquivalence (toUnit (T₀.obj (op L)))) :
    ∃ (T : NUpleSimplicialSpace.{0} (k + n)) (c : T₀ ⟶ T),
      Canon.MultiSimplicialSpace.IsInnerCompletion c ∧ IsKMonoidal k 0 T := by
  have hN := Bridge.canon_isNFoldSegalSpace hS hK
  obtain ⟨T, c, hc, hT⟩ := Canon.MultiSimplicialSpace.exists_isInnerCompletion T₀
    (isNFoldSegalSpace_innerPart hN) (fun i L => hN.isSegal _ L)
    fun i L hL => (isWeakEquivalence_toUnit_iff_from _).1 (h0 L _ i.is_lt hL)
  obtain ⟨hT₁, hT₂⟩ := isHybrid_and_isJConnected_of_isKTuplyMonoidal hT
  obtain ⟨T', φ, hφ, hT'⟩ := exists_isKMonoidal_of_isHybrid hT₁ hT₂
  exact ⟨T', c ≫ φ, isInnerCompletion_comp hc φ hφ fun K => hT'.1.2.1 K.unop, hT'⟩

end TangleGeneral.Free
