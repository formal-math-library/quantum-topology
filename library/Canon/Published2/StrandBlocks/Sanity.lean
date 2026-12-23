import Canon.Kontsevich.Combinatorial.Associator
import Canon.Lemmas.Links2.AssociatorBraid.Series
import Canon.Published2.HorizontalStrandMap.Sanity
import Canon.Published2.StrandBlocks

/-!
# Tests for R-matrices and associators on blocks of strands

* In the algebra of all chord diagrams on strands, the two notions are the images of the R-matrix
  and of the associator under the cabling maps `StrandChord.CompletedChordAlgebra.pull`.
* The first terms of the R-matrix of two blocks, and the R-matrix of two single strands.
* The associator of three blocks is the value of the series at two sums of chords.
* For a Drinfeld associator, the pentagon relation and the hexagon relation.
-/

namespace Published2.StrandBlocks.Sanity

open ChordDiagram GradedCompletion StrandChord HorizontalStrandMap HorizontalChords

variable (k : Type*) [CommRing k] {m n : ℕ}

/-! ### Comparison with the cabling of all chord diagrams -/

/-- Among all series of chord diagrams, replacing the strands by blocks is the cabling map. -/
theorem toCompletedChordAlgebra_strandMapSeries (f : Fin n → Option (Fin m))
    (x : GradedCompletion (HorizontalAlgebra.gradedPart k m)) :
    toCompletedChordAlgebra k n (strandMapSeries k f x) =
      CompletedChordAlgebra.pull k f (toCompletedChordAlgebra k m x) := by
  refine GradedCompletion.ext fun d => ?_
  unfold toCompletedChordAlgebra strandMapSeries CompletedChordAlgebra.pull
  rw [component_map, component_map, component_map, component_map]
  exact HorizontalStrandMapSanity.toChordAlgebra_strandMap k f _

/-- The R-matrix of two blocks is the image of `exp(u₁₂ / 2)` under the cabling map. -/
theorem toCompletedChordAlgebra_blockBraiding [Algebra ℚ k] (f : Fin n → Option (Fin 2)) :
    toCompletedChordAlgebra k n (blockBraiding k f).val =
      CompletedChordAlgebra.pull k f (CompletedChordAlgebra.rMatrix k 0 1).val := by
  refine (toCompletedChordAlgebra_strandMapSeries k f _).trans (congrArg _ ?_)
  refine (map_exp _ _ _).trans (congrArg exp (GradedCompletion.ext fun d => ?_))
  rw [component_map, CompletedChordAlgebra.component_halfChord, halfChord, map_smul,
    component_ofHomogeneous]
  split_ifs
  · rw [map_smul, HorizontalChords.Tests.toChordAlgebra_chord]
  · rw [smul_zero, map_zero]

/-- The associator of three blocks is the image of `Φ(u₁₂, u₂₃)` under the cabling map. -/
theorem toCompletedChordAlgebra_blockAssociator
    (Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))) (f : Fin n → Option (Fin 3)) :
    toCompletedChordAlgebra k n (blockAssociator Φ f) =
      CompletedChordAlgebra.pull k f (associatorOfSeries k Φ) := by
  refine (toCompletedChordAlgebra_strandMapSeries k f _).trans
    (congrArg _ (GradedCompletion.ext fun d => ?_))
  unfold toCompletedChordAlgebra associatorOfSeries CompletedChordAlgebra.evalChords
  rw [component_map, component_map, component_map]
  refine DFunLike.congr_fun (f := (toChordAlgebra k 3).comp (FreeAlgebra.lift k _))
    (FreeAlgebra.hom_ext (funext fun x => ?_)) _
  fin_cases x <;> simp [HorizontalChords.Tests.toChordAlgebra_chord]

/-! ### Values -/

/-- The first terms of the R-matrix of two blocks are `1` and half the sum of the chords between the
blocks. -/
theorem component_blockBraiding [Algebra ℚ k] (f : Fin n → Option (Fin 2)) :
    component (HorizontalAlgebra.gradedPart k n) 0 (blockBraiding k f).val = 1 ∧
      component (HorizontalAlgebra.gradedPart k n) 1 (blockBraiding k f).val = algebraMap ℚ k 2⁻¹ •
        ∑ a with f a = some 0, ∑ b with f b = some 1,
          if h : a = b then 0 else HorizontalAlgebra.chord k a b h := by
  have h (d : ℕ) : component (HorizontalAlgebra.gradedPart k n) d (blockBraiding k f).val =
      strandMap k f (component (HorizontalAlgebra.gradedPart k 2) d (exp (halfChord k))) :=
    component_map _ _ _ _
  rw [h, h, component_zero_exp, map_one, component_one_exp, halfChord, map_smul,
    component_ofHomogeneous_self, map_smul, strandMap_chord]
  exact ⟨rfl, rfl⟩

/-- The R-matrix of two single strands `i` and `j` is `exp(u_ij / 2)`. -/
theorem blockBraiding_single [Algebra ℚ k] {i j : Fin n} (h : i ≠ j) :
    (blockBraiding k fun a => if a = i then some 0 else if a = j then some 1 else none).val =
      exp (algebraMap ℚ k 2⁻¹ • ofHomogeneous (HorizontalAlgebra.gradedPart k n) 1
        ⟨HorizontalAlgebra.chord k i j h, HorizontalAlgebra.chord_mem_gradedPart_one i j h⟩) := by
  rw [AssociatorBraid.blockBraiding_eq (A := {i}) (B := {j}), AssociatorBraid.chordSum_singleton h]
  · rfl
  · intro a
    split_ifs <;> simp_all
  · intro a
    split_ifs <;> simp_all

/-- The associator of three blocks is the value `Φ(t, t')`, as a power series, where `t` is the sum
of the chords between the first two blocks and `t'` that of the chords between the last two. -/
theorem coe_blockAssociator (Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2)))
    (f : Fin n → Option (Fin 3)) :
    (blockAssociator Φ f : PowerSeries (HorizontalAlgebra k n)) = Associator.eval Φ
      (∑ a with f a = some 0, ∑ b with f b = some 1,
        if h : a = b then 0 else HorizontalAlgebra.chord k a b h)
      (∑ a with f a = some 1, ∑ b with f b = some 2,
        if h : a = b then 0 else HorizontalAlgebra.chord k a b h) := by
  ext d
  rw [Associator.coeff_eval, ← strandMap_chord k f 0 1 (by decide),
    ← strandMap_chord k f 1 2 (by decide)]
  change component (HorizontalAlgebra.gradedPart k n) d (blockAssociator Φ f) = _
  rw [blockAssociator, strandMapSeries, component_map, component_map]
  refine DFunLike.congr_fun (f := (strandMap k f).comp (FreeAlgebra.lift k _))
    (FreeAlgebra.hom_ext (funext fun x => ?_)) _
  fin_cases x <;> simp

/-! ### The relations of a Drinfeld associator -/

section Relations

open AssociatorBraid

variable {k} [Algebra ℚ k] {μ : k} {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))}

/-- Drinfeld associators satisfy the pentagon relation
`Φ^{1,2,34} Φ^{12,3,4} = Φ^{2,3,4} Φ^{1,23,4} Φ^{1,2,3}`. -/
theorem pentagon (hΦ : Associator.IsDrinfeldAssociator μ Φ) :
    blockAssociator Φ ![some 0, some 1, some 2, some 2] *
        blockAssociator Φ ![some 0, some 0, some 1, some 2] =
      blockAssociator Φ ![none, some 0, some 1, some 2] *
        blockAssociator Φ ![some 0, some 1, some 1, some 2] *
        blockAssociator Φ ![some 0, some 1, some 2, none] := by
  have h := congrArg Units.val (value_pentagon hΦ (A := {(0 : Fin 4)}) (B := {1}) (C := {2})
    (D := {3}) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  rw [blockAssociator_eq hΦ (A := {0}) (B := {1}) (C := {2} ∪ {3}) (by decide) (by decide)
      (by decide),
    blockAssociator_eq hΦ (A := {0} ∪ {1}) (B := {2}) (C := {3}) (by decide) (by decide)
      (by decide),
    blockAssociator_eq hΦ (A := {1}) (B := {2}) (C := {3}) (by decide) (by decide) (by decide),
    blockAssociator_eq hΦ (A := {0}) (B := {1} ∪ {2}) (C := {3}) (by decide) (by decide)
      (by decide),
    blockAssociator_eq hΦ (A := {0}) (B := {1}) (C := {2}) (by decide) (by decide) (by decide)]
  exact h

/-- Drinfeld associators with parameter `1` satisfy the hexagon relation
`Φ^{1,2,3} R^{12,3} Φ^{3,1,2} = R^{2,3} Φ^{1,3,2} R^{1,3}`. -/
theorem hexagon (hΦ : Associator.IsDrinfeldAssociator (1 : k) Φ) :
    blockAssociator Φ ![some 0, some 1, some 2] * (blockBraiding k ![some 0, some 0, some 1]).val *
        blockAssociator Φ ![some 1, some 2, some 0] =
      (blockBraiding k ![none, some 0, some 1]).val * blockAssociator Φ ![some 0, some 2, some 1] *
        (blockBraiding k ![some 0, none, some 1]).val := by
  have h := congrArg Units.val (value_hexagon hΦ (B := {(0 : Fin 3)}) (C := {1}) (D := {2})
    (by decide) (by decide) (by decide))
  rw [blockAssociator_eq hΦ (A := {0}) (B := {1}) (C := {2}) (by decide) (by decide) (by decide),
    blockAssociator_eq hΦ (A := {2}) (B := {0}) (C := {1}) (by decide) (by decide) (by decide),
    blockAssociator_eq hΦ (A := {0}) (B := {2}) (C := {1}) (by decide) (by decide) (by decide),
    blockBraiding_eq (A := {0} ∪ {1}) (B := {2}) (by decide) (by decide),
    blockBraiding_eq (A := {1}) (B := {2}) (by decide) (by decide),
    blockBraiding_eq (A := {0}) (B := {2}) (by decide) (by decide), chordSum_comm {2} {0},
    chordSum_comm {2} {1}]
  exact h

end Relations

end Published2.StrandBlocks.Sanity
