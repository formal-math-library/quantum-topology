/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.StateSum.TetrahedronPartition
import Canon.Topology.PiecewiseLinear.LabelledComplex
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Tactic.Ring

/-!
# Tests for the partition function of a labelled tetrahedron

* The faces.  The source of the partition function of `+(0123)` is the tensor product of the
  state spaces of the faces `∂₁` and `∂₃` of the labelled tetrahedron, its target that of the
  faces `∂₀` and `∂₂` (`negFaces_eq_faceSpace`, `posFaces_eq_faceSpace`): the boundary of
  `+(0123)` is `∂₀ - ∂₁ + ∂₂ - ∂₃`.  Their dimensions are the products of the dimensions of the
  state spaces of these faces (`finrank_negFaces`, `finrank_posFaces`).  With state spaces whose
  dimensions spell their labels and the labels `e₀₁ = 1`, `e₀₂ = 2`, `e₀₃ = 3`, `e₁₂ = 4`,
  `e₁₃ = 5`, `e₂₃ = 6` the source is `H(6, 3, 2) ⊗ H(4, 2, 1)` and the target is
  `H(6, 5, 4) ⊗ H(5, 3, 1)` (`finrank_negFaces_spell`, `finrank_posFaces_spell`).
* The direction.  For these labels the source of `pos` has a smaller dimension than its target,
  so that no `pos` is surjective and no `neg` is injective (`not_surjective_pos_spell`,
  `not_injective_neg_spell`): a family of linear isomorphisms is not a partition function here.
* The Dijkgraaf–Witten weights of the group `ℤ/2` on the state spaces `ℚ`: the partition function
  of either orientation is the identity of `ℚ ⊗ ℚ` on the flat labellings and zero on the others
  (`dijkgraafWitten`, with its values `dijkgraafWitten_pos_of_isFlat`,
  `dijkgraafWitten_pos_of_not_isFlat`, `dijkgraafWitten_pos_flat`, `dijkgraafWitten_pos_nonflat`
  and the same for `neg`); the flat labellings are the eight differences of labellings of the
  vertices (`isFlat_iff_exists_vertices`, `card_isFlat`).
* The two orientations carry independent maps (`exists_ne_of_pos_eq`, `exists_ne_of_neg_eq`),
  and a partition function may vanish (`exists_pos_eq_zero`): `pos` and `neg` need not be
  inverse to each other.
* The older `TetrahedronPartitionFunction`, whose labellings are functions on the edges of the
  tetrahedron: it has the same partition functions (`toListed`, `bijective_toListed`).
-/

namespace StateSum

namespace TetrahedronPartitionSanity

open scoped TensorProduct

open TetrahedronPartition

universe u v w

section Faces

variable {k : Type u} [Field k] {I : Type v} (H : I → I → I → Type w)
  [∀ a b c, AddCommGroup (H a b c)] [∀ a b c, Module k (H a b c)]

/-- The dimension of the source of `pos`: the product of the dimensions of the state spaces
`H(e₂₃, e₀₃, e₀₂)` and `H(e₁₂, e₀₂, e₀₁)` of the faces `(023)` and `(012)`. -/
theorem finrank_negFaces (e01 e02 e03 e12 e23 : I) :
    Module.finrank k (negFaces k H e01 e02 e03 e12 e23) =
      Module.finrank k (H e23 e03 e02) * Module.finrank k (H e12 e02 e01) :=
  Module.finrank_tensorProduct

/-- The dimension of the target of `pos`: the product of the dimensions of the state spaces
`H(e₂₃, e₁₃, e₁₂)` and `H(e₁₃, e₀₃, e₀₁)` of the faces `(123)` and `(013)`. -/
theorem finrank_posFaces (e01 e03 e12 e13 e23 : I) :
    Module.finrank k (posFaces k H e01 e03 e12 e13 e23) =
      Module.finrank k (H e23 e13 e12) * Module.finrank k (H e13 e03 e01) :=
  Module.finrank_tensorProduct

end Faces

section Spell

/-- State spaces whose dimensions spell their labels: `spell a b c` has the dimension
`100 a + 10 b + c`. -/
abbrev spell (a b c : ℕ) : Type :=
  Fin (100 * a + 10 * b + c) → ℚ

/-- With the labels `e₀₁, …, e₂₃ = 1, …, 6` the source of `pos` is `H(6, 3, 2) ⊗ H(4, 2, 1)`. -/
theorem finrank_negFaces_spell : Module.finrank ℚ (negFaces ℚ spell 1 2 3 4 6) = 632 * 421 := by
  rw [finrank_negFaces, Module.finrank_fin_fun, Module.finrank_fin_fun]

/-- With the labels `e₀₁, …, e₂₃ = 1, …, 6` the target of `pos` is `H(6, 5, 4) ⊗ H(5, 3, 1)`. -/
theorem finrank_posFaces_spell : Module.finrank ℚ (posFaces ℚ spell 1 3 4 5 6) = 654 * 531 := by
  rw [finrank_posFaces, Module.finrank_fin_fun, Module.finrank_fin_fun]

/-- The partition function of `+(0123)` goes from the smaller space of the faces `(023)`, `(012)`
to the larger space of the faces `(123)`, `(013)`: it is never surjective for these labels. -/
theorem not_surjective_pos_spell (Z : TetrahedronPartition ℚ spell) :
    ¬ Function.Surjective (Z.pos 1 2 3 4 5 6) := fun h => by
  have : Module.Finite ℚ (negFaces ℚ spell 1 2 3 4 6) := by
    delta negFaces
    infer_instance
  have := LinearMap.finrank_le_finrank_of_surjective h
  rw [finrank_negFaces_spell, finrank_posFaces_spell] at this
  omega

/-- The partition function of `-(0123)` goes from the larger space of the faces `(123)`, `(013)`
to the smaller space of the faces `(023)`, `(012)`: it is never injective for these labels. -/
theorem not_injective_neg_spell (Z : TetrahedronPartition ℚ spell) :
    ¬ Function.Injective (Z.neg 1 2 3 4 5 6) := fun h => by
  have : Module.Finite ℚ (negFaces ℚ spell 1 2 3 4 6) := by
    delta negFaces
    infer_instance
  have := LinearMap.finrank_le_finrank_of_injective h
  rw [finrank_negFaces_spell, finrank_posFaces_spell] at this
  omega

end Spell

section DijkgraafWitten

/-- A labelling of the edges of the tetrahedron `(0123)` by `ℤ/2` is flat if on the faces `(012)`,
`(023)` and `(123)` the label of the long edge is the sum of the labels of the two others; the
same then holds on the face `(013)`. -/
def IsFlat (e01 e02 e03 e12 e13 e23 : ZMod 2) : Prop :=
  e01 + e12 = e02 ∧ e02 + e23 = e03 ∧ e12 + e23 = e13

instance (e01 e02 e03 e12 e13 e23 : ZMod 2) : Decidable (IsFlat e01 e02 e03 e12 e13 e23) := by
  delta IsFlat
  infer_instance

/-- The flat labellings are the differences of the labellings of the four vertices. -/
theorem isFlat_iff_exists_vertices (e01 e02 e03 e12 e13 e23 : ZMod 2) :
    IsFlat e01 e02 e03 e12 e13 e23 ↔ ∃ g : Fin 4 → ZMod 2, e01 = g 1 - g 0 ∧ e02 = g 2 - g 0 ∧
      e03 = g 3 - g 0 ∧ e12 = g 2 - g 1 ∧ e13 = g 3 - g 1 ∧ e23 = g 3 - g 2 := by
  constructor
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨![0, e01, e01 + e12, e01 + e12 + e23], ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
    ring
  · rintro ⟨g, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨by ring, by ring, by ring⟩

/-- There are eight flat labellings. -/
theorem card_isFlat :
    Fintype.card {e : Fin 6 → ZMod 2 // IsFlat (e 0) (e 1) (e 2) (e 3) (e 4) (e 5)} = 8 := by
  decide

/-- The Dijkgraaf–Witten weights of the group `ℤ/2`: all state spaces are `ℚ`, and the partition
function of a labelled tetrahedron of either orientation is the identity of `ℚ ⊗ ℚ`, the
weight `1`, if the labelling is flat, and zero if it is not. -/
def dijkgraafWitten : TetrahedronPartition ℚ (fun _ _ _ : ZMod 2 => ℚ) where
  pos e01 e02 e03 e12 e13 e23 := if IsFlat e01 e02 e03 e12 e13 e23 then LinearMap.id else 0
  neg e01 e02 e03 e12 e13 e23 := if IsFlat e01 e02 e03 e12 e13 e23 then LinearMap.id else 0

theorem dijkgraafWitten_pos_of_isFlat {e01 e02 e03 e12 e13 e23 : ZMod 2}
    (h : IsFlat e01 e02 e03 e12 e13 e23) (x : ℚ ⊗[ℚ] ℚ) :
    dijkgraafWitten.pos e01 e02 e03 e12 e13 e23 x = x := by
  change (if IsFlat e01 e02 e03 e12 e13 e23 then LinearMap.id else 0 : _ →ₗ[ℚ] _) x = x
  rw [if_pos h]
  rfl

theorem dijkgraafWitten_pos_of_not_isFlat {e01 e02 e03 e12 e13 e23 : ZMod 2}
    (h : ¬ IsFlat e01 e02 e03 e12 e13 e23) : dijkgraafWitten.pos e01 e02 e03 e12 e13 e23 = 0 := by
  simp [dijkgraafWitten, h]

theorem dijkgraafWitten_neg_of_isFlat {e01 e02 e03 e12 e13 e23 : ZMod 2}
    (h : IsFlat e01 e02 e03 e12 e13 e23) (x : ℚ ⊗[ℚ] ℚ) :
    dijkgraafWitten.neg e01 e02 e03 e12 e13 e23 x = x := by
  change (if IsFlat e01 e02 e03 e12 e13 e23 then LinearMap.id else 0 : _ →ₗ[ℚ] _) x = x
  rw [if_pos h]
  rfl

theorem dijkgraafWitten_neg_of_not_isFlat {e01 e02 e03 e12 e13 e23 : ZMod 2}
    (h : ¬ IsFlat e01 e02 e03 e12 e13 e23) : dijkgraafWitten.neg e01 e02 e03 e12 e13 e23 = 0 := by
  simp [dijkgraafWitten, h]

/-- The labelling `e₀₁ = e₀₂ = e₀₃ = 1`, `e₁₂ = e₁₃ = e₂₃ = 0` is flat: the weight is `1`. -/
theorem dijkgraafWitten_pos_flat :
    dijkgraafWitten.pos 1 1 1 0 0 0 ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) = (1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ) :=
  dijkgraafWitten_pos_of_isFlat (by decide) _

/-- The labelling `e₀₁ = 1` with all other labels `0` is not flat: the weight is `0`. -/
theorem dijkgraafWitten_pos_nonflat : dijkgraafWitten.pos 1 0 0 0 0 0 = 0 :=
  dijkgraafWitten_pos_of_not_isFlat (by decide)

end DijkgraafWitten

section Independence

theorem one_tmul_one_ne_zero : ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) ≠ 0 := fun h => by
  simpa using congrArg (TensorProduct.lid ℚ ℚ) h

/-- The partition functions of the two orientations are independent: two families may agree on
`+(0123)` and differ on `-(0123)`. -/
theorem exists_ne_of_pos_eq :
    ∃ Z Z' : TetrahedronPartition ℚ (fun _ _ _ : Unit => ℚ), Z.pos = Z'.pos ∧ Z ≠ Z' :=
  ⟨⟨fun _ _ _ _ _ _ => 0, fun _ _ _ _ _ _ => 0⟩,
    ⟨fun _ _ _ _ _ _ => 0, fun _ _ _ _ _ _ => LinearMap.id⟩, rfl, fun h =>
      one_tmul_one_ne_zero (congrArg (fun Z => Z.neg () () () () () () (1 ⊗ₜ[ℚ] 1)) h).symm⟩

/-- Two families may agree on `-(0123)` and differ on `+(0123)`. -/
theorem exists_ne_of_neg_eq :
    ∃ Z Z' : TetrahedronPartition ℚ (fun _ _ _ : Unit => ℚ), Z.neg = Z'.neg ∧ Z ≠ Z' :=
  ⟨⟨fun _ _ _ _ _ _ => 0, fun _ _ _ _ _ _ => 0⟩,
    ⟨fun _ _ _ _ _ _ => LinearMap.id, fun _ _ _ _ _ _ => 0⟩, rfl, fun h =>
      one_tmul_one_ne_zero (congrArg (fun Z => Z.pos () () () () () () (1 ⊗ₜ[ℚ] 1)) h).symm⟩

/-- A partition function may vanish on a labelled tetrahedron, as the Dijkgraaf–Witten weight of
a labelling that is not flat does: `neg` is not asked to invert `pos`. -/
theorem exists_pos_eq_zero :
    ∃ Z : TetrahedronPartition ℚ (fun _ _ _ : ZMod 2 => ℚ), Z.pos 1 0 0 0 0 0 = 0 :=
  ⟨dijkgraafWitten, dijkgraafWitten_pos_nonflat⟩

end Independence

section Listed

variable {k : Type u} [Field k] {I : Type v} (H : I → I → I → ModuleCat.{u} k)

/-- The source of `pos` is the tensor product of the state spaces of the faces `∂₁` and `∂₃` of
the labelled tetrahedron, those with the sign `-1` in the boundary `∂₀ - ∂₁ + ∂₂ - ∂₃`. -/
theorem negFaces_eq_faceSpace (e : SimplexLabelling 3 I) :
    negFaces k (fun a b c => H a b c) (e ⟨(0, 1), by decide⟩) (e ⟨(0, 2), by decide⟩)
      (e ⟨(0, 3), by decide⟩) (e ⟨(1, 2), by decide⟩) (e ⟨(2, 3), by decide⟩) =
      (e.faceSpace H 1 ⊗[k] e.faceSpace H 3) :=
  rfl

/-- The target of `pos` is the tensor product of the state spaces of the faces `∂₀` and `∂₂` of
the labelled tetrahedron, those with the sign `+1` in the boundary `∂₀ - ∂₁ + ∂₂ - ∂₃`. -/
theorem posFaces_eq_faceSpace (e : SimplexLabelling 3 I) :
    posFaces k (fun a b c => H a b c) (e ⟨(0, 1), by decide⟩) (e ⟨(0, 3), by decide⟩)
      (e ⟨(1, 2), by decide⟩) (e ⟨(1, 3), by decide⟩) (e ⟨(2, 3), by decide⟩) =
      (e.faceSpace H 0 ⊗[k] e.faceSpace H 2) :=
  rfl

/-- The labelling of the edges of the tetrahedron by six given labels. -/
def labelling (e01 e02 e03 e12 e13 e23 : I) : SimplexLabelling 3 I := fun p =>
  if p.1 = (0, 1) then e01 else if p.1 = (0, 2) then e02 else if p.1 = (0, 3) then e03
  else if p.1 = (1, 2) then e12 else if p.1 = (1, 3) then e13 else e23

theorem labelling_eta (e : SimplexLabelling 3 I) :
    labelling (e ⟨(0, 1), by decide⟩) (e ⟨(0, 2), by decide⟩) (e ⟨(0, 3), by decide⟩)
      (e ⟨(1, 2), by decide⟩) (e ⟨(1, 3), by decide⟩) (e ⟨(2, 3), by decide⟩) = e := by
  funext ⟨⟨i, j⟩, h⟩
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)

/-- The partition functions in the older form, indexed by the labellings of the edges. -/
def toListed (Z : TetrahedronPartition k (fun a b c => H a b c)) :
    TetrahedronPartitionFunction H where
  pos e := Z.pos (e ⟨(0, 1), by decide⟩) (e ⟨(0, 2), by decide⟩) (e ⟨(0, 3), by decide⟩)
    (e ⟨(1, 2), by decide⟩) (e ⟨(1, 3), by decide⟩) (e ⟨(2, 3), by decide⟩)
  neg e := Z.neg (e ⟨(0, 1), by decide⟩) (e ⟨(0, 2), by decide⟩) (e ⟨(0, 3), by decide⟩)
    (e ⟨(1, 2), by decide⟩) (e ⟨(1, 3), by decide⟩) (e ⟨(2, 3), by decide⟩)

/-- The partition functions in the form of this file, from the older form. -/
def ofListed (W : TetrahedronPartitionFunction H) :
    TetrahedronPartition k (fun a b c => H a b c) where
  pos e01 e02 e03 e12 e13 e23 := W.pos (labelling e01 e02 e03 e12 e13 e23)
  neg e01 e02 e03 e12 e13 e23 := W.neg (labelling e01 e02 e03 e12 e13 e23)

theorem ofListed_toListed (Z : TetrahedronPartition k (fun a b c => H a b c)) :
    ofListed H (toListed H Z) = Z :=
  rfl

theorem toListed_ofListed (W : TetrahedronPartitionFunction H) :
    toListed H (ofListed H W) = W := by
  have key : ∀ e e' : SimplexLabelling 3 I, e' = e →
      HEq (W.pos e') (W.pos e) ∧ HEq (W.neg e') (W.neg e) := by
    rintro e _ rfl
    exact ⟨HEq.rfl, HEq.rfl⟩
  have ext : ∀ W' : TetrahedronPartitionFunction H, W'.pos = W.pos → W'.neg = W.neg → W' = W := by
    rintro ⟨_, _⟩ hp hn
    cases W
    cases hp
    cases hn
    rfl
  exact ext _ (funext fun e => eq_of_heq (key e _ (labelling_eta e)).1)
    (funext fun e => eq_of_heq (key e _ (labelling_eta e)).2)

/-- The older `TetrahedronPartitionFunction` has the same partition functions. -/
theorem bijective_toListed : Function.Bijective (toListed H) :=
  Function.bijective_iff_has_inverse.2
    ⟨ofListed H, ofListed_toListed H, toListed_ofListed H⟩

end Listed

end TetrahedronPartitionSanity

end StateSum
