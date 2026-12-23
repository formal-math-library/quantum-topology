import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Canon.Lemmas.StrandChord.Chords
import Canon.Published2.ChordAssociator.Coboundary
import Canon.Published2.ChordAssociator.Cosimplicial
import Canon.StrandChord.SlotOperations

/-!
# Tests for the cosimplicial module of chord diagrams on strands

The cofaces add a strand without chords in front of or behind the other strands and double a
strand; the codegeneracies delete a strand.  The alternating sum of the cofaces is the coboundary on
chord diagrams, so that the coboundary of a coboundary is zero on any number of strands.
-/

namespace Published2.ChordAssociator.CosimplicialTests

open CategoryTheory StrandChord ChordAlgebra

open scoped Simplicial

variable {R : Type*} [CommRing R] {k n : ℕ}

/-- The first coface adds a strand without chords in front of the others. -/
theorem δ_zero (x : degreePart R (Fin n) k) :
    (cosimplicialModule R k).δ (n := n) 0 x =
      (⟨pull R (Fin.insertNth 0 none fun a => some a) x, pull_mem_degreePart R _ k _ x.2⟩ :
        degreePart R (Fin (n + 1)) k) := by
  refine Subtype.ext (congrArg (fun f => pull R f (x : ChordAlgebra R (Fin n)))
    (funext fun j => Option.ext fun i => ?_))
  rw [strandBelow_eq_some_iff]
  change Fin.succAbove 0 _ ≤ _ ∧ _ < Fin.succAbove 0 _ ↔ _
  rw [Fin.succAbove_zero]
  refine Fin.cases ?_ (fun l => ?_) j
  · simp
  · simpa using and_comm.trans le_antisymm_iff.symm

/-- The last coface adds a strand without chords behind the others. -/
theorem δ_last (x : degreePart R (Fin n) k) :
    (cosimplicialModule R k).δ (n := n) (Fin.last (n + 1)) x =
      (⟨pull R (Fin.insertNth (Fin.last n) none fun a => some a) x,
        pull_mem_degreePart R _ k _ x.2⟩ : degreePart R (Fin (n + 1)) k) := by
  refine Subtype.ext (congrArg (fun f => pull R f (x : ChordAlgebra R (Fin n)))
    (funext fun j => Option.ext fun i => ?_))
  rw [strandBelow_eq_some_iff]
  change Fin.succAbove (Fin.last _) _ ≤ _ ∧ _ < Fin.succAbove (Fin.last _) _ ↔ _
  rw [Fin.succAbove_last]
  refine Fin.lastCases ?_ (fun l => ?_) j
  · simp
  · simpa using and_comm.trans le_antisymm_iff.symm

/-- The other cofaces double a strand. -/
theorem δ_succ (i : Fin n) (x : degreePart R (Fin n) k) :
    (cosimplicialModule R k).δ (n := n) i.succ.castSucc x =
      (⟨pull R (fun a => some (i.predAbove a)) x, pull_mem_degreePart R _ k _ x.2⟩ :
        degreePart R (Fin (n + 1)) k) := by
  refine Subtype.ext (congrArg (fun f => pull R f (x : ChordAlgebra R (Fin n)))
    (funext fun j => strandBelow_eq_some_iff.2 ?_))
  change i.succ.castSucc.succAbove _ ≤ _ ∧ _ < i.succ.castSucc.succAbove _
  have h (l : Fin (n + 1)) : (i.succ.castSucc.succAbove l).val =
      if l.val < i.val + 1 then l.val else l.val + 1 := by
    simp only [Fin.succAbove, Fin.lt_def]
    split_ifs <;> simp_all
  have h' : (i.predAbove j).val = if i.castSucc.val < j.val then j.val - 1 else j.val := by
    simp only [Fin.predAbove, Fin.lt_def]
    split_ifs <;> rfl
  rw [show i.castSucc.val = i.val from rfl] at h'
  rw [Fin.le_def, Fin.lt_def, h, h, Fin.val_castSucc, Fin.val_succ, Fin.val_castSucc, h']
  split_ifs <;> omega

/-- The doubling of a strand is the first of the two operations `Δ_i` and `ε_i`. -/
theorem δ_succ_eq_slotOperations (i : Fin (n + 1)) (x : degreePart R (Fin (n + 1)) k) :
    (cosimplicialModule R k).δ (n := n + 1) i.succ.castSucc x =
      (⟨(slotOperations R i).1 x, pull_mem_degreePart R _ k _ x.2⟩ :
        degreePart R (Fin (n + 2)) k) :=
  δ_succ i x

/-- The codegeneracies delete a strand: they are the second of the two operations. -/
theorem σ_eq_slotOperations (i : Fin (n + 1)) (x : degreePart R (Fin (n + 1)) k) :
    (cosimplicialModule R k).σ (n := n) i x =
      (⟨(slotOperations R i).2 x, pull_mem_degreePart R _ k _ x.2⟩ : degreePart R (Fin n) k) := by
  refine Subtype.ext (congrArg (fun f => pull R f (x : ChordAlgebra R (Fin (n + 1))))
    (funext fun j => strandBelow_eq_some_iff.2 ?_))
  change i.predAbove _ ≤ _ ∧ _ < i.predAbove _
  have h' (l : Fin (n + 2)) : (i.predAbove l).val =
      if i.castSucc.val < l.val then l.val - 1 else l.val := by
    simp only [Fin.predAbove, Fin.lt_def]
    split_ifs <;> rfl
  have h (l : Fin n) : (i.succAbove l).val = if l.castSucc.val < i.val then l.val else l.val + 1 := by
    simp only [Fin.succAbove, Fin.lt_def]
    split_ifs <;> rfl
  rw [Fin.le_def, Fin.lt_def, h', h', Fin.val_castSucc, Fin.val_succ, Fin.val_castSucc, h]
  simp only [Fin.val_castSucc]
  split_ifs <;> omega

/-- The first coface sends the chord that joins the two strands to the chord that joins the second
and the third of three strands. -/
theorem δ_zero_chord :
    (cosimplicialModule ℚ 1).δ (n := 2) 0 (⟨of ℚ (Fin 2) (Diagram.chord 0 1),
      of_chord_mem_degreePart ℚ 0 1⟩ : degreePart ℚ (Fin 2) 1) =
        (⟨of ℚ (Fin 3) (Diagram.chord 1 2), of_chord_mem_degreePart ℚ 1 2⟩ :
          degreePart ℚ (Fin 3) 1) := by
  refine (δ_zero _).trans (Subtype.ext ?_)
  change pull ℚ _ (of ℚ (Fin 2) (Diagram.chord 0 1)) = _
  rw [pull_of_chord _ _ zero_ne_one,
    show Finset.univ.filter (fun a : Fin 3 => Fin.insertNth (α := fun _ => Option (Fin 2)) 0 none
      (fun a => some a) a = some 0) = {1} by decide,
    show Finset.univ.filter (fun a : Fin 3 => Fin.insertNth (α := fun _ => Option (Fin 2)) 0 none
      (fun a => some a) a = some 1) = {2} by decide, Finset.sum_singleton, Finset.sum_singleton]

open GradedCompletion in
/-- The alternating sum of the cofaces is the part of degree `k` of the coboundary. -/
theorem objD_eq_coboundary (ψ : CompletedChordAlgebra R (Fin n)) :
    AlgebraicTopology.AlternatingCofaceMapComplex.objD (cosimplicialModule R k) n
        (⟨component (degreePart R (Fin n)) k ψ, component_mem k ψ⟩ : degreePart R (Fin n) k) =
      (⟨component (degreePart R (Fin (n + 1))) k (coboundary R n ψ), component_mem k _⟩ :
        degreePart R (Fin (n + 1)) k) := by
  let v : (cosimplicialModule R k).obj ⦋n + 1⦌ →ₗ[R] ChordAlgebra R (Fin (n + 1)) :=
    (degreePart R (Fin (n + 1)) k).subtype
  have h1 (x : (cosimplicialModule R k).obj ⦋n⦌) :
      v (AlgebraicTopology.AlternatingCofaceMapComplex.objD (cosimplicialModule R k) n x) =
        v ((cosimplicialModule R k).δ 0 x) +
          (∑ i : Fin n, (-1 : R) ^ (i.val + 1) • v ((cosimplicialModule R k).δ i.succ.castSucc x) +
            (-1 : R) ^ (n + 1) • v ((cosimplicialModule R k).δ (Fin.last (n + 1)) x)) := by
    have h2 (m : ℕ) (y : (cosimplicialModule R k).obj ⦋n + 1⦌) :
        v ((-1 : ℤ) ^ m • y) = (-1 : R) ^ m • v y := by
      rw [map_zsmul, ← Int.cast_smul_eq_zsmul R]
      push_cast
      rfl
    rw [AlgebraicTopology.AlternatingCofaceMapComplex.objD, Fin.sum_univ_succ,
      Fin.sum_univ_castSucc]
    simp only [ModuleCat.hom_add, ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.add_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, Fin.val_zero, pow_zero, one_smul, map_add, map_sum,
      h2]
    rfl
  refine Subtype.ext ((h1 _).trans ?_)
  have e0 : v ((cosimplicialModule R k).δ 0
      (⟨component (degreePart R (Fin n)) k ψ, component_mem k ψ⟩ : degreePart R (Fin n) k)) =
        pull R (Fin.insertNth 0 none fun a => some a) (component (degreePart R (Fin n)) k ψ) :=
    congrArg v (δ_zero _)
  have e1 (i : Fin n) : v ((cosimplicialModule R k).δ i.succ.castSucc
      (⟨component (degreePart R (Fin n)) k ψ, component_mem k ψ⟩ : degreePart R (Fin n) k)) =
        pull R (fun a => some (i.predAbove a)) (component (degreePart R (Fin n)) k ψ) :=
    congrArg v (δ_succ i _)
  have e2 : v ((cosimplicialModule R k).δ (Fin.last (n + 1))
      (⟨component (degreePart R (Fin n)) k ψ, component_mem k ψ⟩ : degreePart R (Fin n) k)) =
        pull R (Fin.insertNth (Fin.last n) none fun a => some a)
          (component (degreePart R (Fin n)) k ψ) :=
    congrArg v (δ_last _)
  rw [e0, e2]
  simp only [e1]
  simp only [coboundary, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_add,
    map_sum, map_smul, AlgHom.toLinearMap_apply, add_assoc]
  simp only [idTensor, tensorId, CompletedChordAlgebra.addStrand, CompletedChordAlgebra.double,
    CompletedChordAlgebra.component_pull]

open GradedCompletion in
/-- The coboundary of a coboundary is zero, on any number of strands. -/
theorem coboundary_coboundary (ψ : CompletedChordAlgebra R (Fin n)) :
    coboundary R (n + 1) (coboundary R n ψ) = 0 := by
  refine GradedCompletion.ext fun k => ?_
  have h := congrArg (fun f => f (⟨component (degreePart R (Fin n)) k ψ, component_mem k ψ⟩ :
    degreePart R (Fin n) k))
      (AlgebraicTopology.AlternatingCofaceMapComplex.d_squared (cosimplicialModule R k) n)
  have h1 := (congrArg (AlgebraicTopology.AlternatingCofaceMapComplex.objD
    (cosimplicialModule R k) (n + 1)) (objD_eq_coboundary ψ)).symm.trans h
  rw [map_zero]
  exact congrArg Subtype.val ((objD_eq_coboundary (coboundary R n ψ)).symm.trans h1)

end Published2.ChordAssociator.CosimplicialTests
