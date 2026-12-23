import Canon.Topology.SequentialColimit
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

open Function

namespace Topology

/-- `{true}` is not open in the indiscrete topology on `Bool`. -/
theorem not_isOpen_top_singleton_true : ¬ IsOpen[⊤] ({true} : Set Bool) := by
  rw [TopologicalSpace.isOpen_top_iff]
  rintro (h | h)
  · exact Set.singleton_ne_empty true h
  · have := Set.eq_univ_iff_forall.1 h false
    simp at this

/-- Stage topologies on `Bool`: discrete at stage `0`, indiscrete from stage `1` on. -/
abbrev discThenIndisc : ℕ → TopologicalSpace Bool
  | 0 => ⊥
  | _ + 1 => ⊤

/-- Stage topologies on `Bool`: indiscrete at stage `0`, discrete from stage `1` on. -/
abbrev indiscThenDisc : ℕ → TopologicalSpace Bool
  | 0 => ⊤
  | _ + 1 => ⊥

/-- The real line is the sequential colimit of the closed intervals `[-n, n]` along the
inclusions. Catches a definition demanding open stages (an open exhaustion instead of a colimit)
and one whose topology condition fails for a non-discrete colimit; the `←` direction of
`isOpen_iff` is the classical fact that a set meeting every `[-n, n]` in a relatively open set
is open.
Catalogue: qt-def-sequential-colimit-of-spaces. -/
theorem isSeqColimit_real_Icc :
    IsSeqUnion (fun n : ℕ ↦ Set.Icc (-(n : ℝ)) n) fun _ ↦ Subtype.val where
  injective _ := Subtype.val_injective
  exists_comp n :=
    ⟨Set.inclusion (Set.Icc_subset_Icc (by simp) (by simp)), continuous_inclusion _, rfl⟩
  exists_eq x := by
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    exact ⟨n, ⟨x, abs_le.1 hn⟩, rfl⟩
  isOpen_iff U := by
    refine ⟨fun hU _ ↦ hU.preimage continuous_subtype_val, fun hU ↦ ?_⟩
    refine isOpen_iff_forall_mem_open.2 fun x hx ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.1 (hU n)
    have hxn : x ∈ Set.Ioo (-(n : ℝ)) n := abs_lt.1 hn
    refine ⟨V ∩ Set.Ioo (-(n : ℝ)) n, fun y ⟨hyV, hy⟩ ↦ ?_, hV.inter isOpen_Ioo, ?_, hxn⟩
    · have : (⟨y, Set.Ioo_subset_Icc_self hy⟩ : Set.Icc (-(n : ℝ)) n) ∈ Subtype.val ⁻¹' V := hyV
      rw [hVU] at this
      exact this
    · have : (⟨x, Set.Ioo_subset_Icc_self hxn⟩ : Set.Icc (-(n : ℝ)) n) ∈ Subtype.val ⁻¹' U := hx
      rw [← hVU] at this
      exact this

/-- The identity of `Bool` from the discrete stage `0` and the indiscrete later stages into the
indiscrete `Bool` is a sequential colimit, although the first stage map is not an embedding (the `ι n` need not be embeddings). Catches a definition that demands the
stage maps be embeddings, as for the colimit of a CW filtration.
Catalogue: qt-def-sequential-colimit-of-spaces. -/
theorem isSeqColimit_discThenIndisc :
    @IsSeqUnion Bool ⊤ (fun _ : ℕ ↦ Bool) discThenIndisc fun _ ↦ id :=
  @IsSeqUnion.mk Bool ⊤ (fun _ ↦ Bool) discThenIndisc (fun _ ↦ id) (fun _ ↦ injective_id)
    (fun _ ↦ ⟨id, continuous_top, rfl⟩) (fun x ↦ ⟨0, x, rfl⟩) fun _ ↦
    ⟨fun hU n ↦ match n with
      | 0 => @isOpen_discrete _ ⊥ ⟨rfl⟩ _
      | _ + 1 => hU, fun hU ↦ hU 1⟩

/-- A constant map `Bool → Unit` is not a stage of a sequential colimit. Catches a definition that
drops the injectivity of the stage maps (a colimit along arbitrary maps).
Catalogue: qt-def-sequential-colimit-of-spaces. -/
theorem not_isSeqColimit_const_unit :
    ¬ IsSeqUnion (fun _ : ℕ ↦ Bool) fun _ (_ : Bool) ↦ () := fun h ↦ by
  have : true = false := h.injective 0 rfl
  exact Bool.noConfusion this

/-- Stages that all land on `0 : ℕ` do not exhaust `ℕ`. Catches a definition that drops the
condition that `X` is covered by the images of the stages.
Catalogue: qt-def-sequential-colimit-of-spaces. -/
theorem not_isSeqColimit_const_zero :
    ¬ IsSeqUnion (fun _ : ℕ ↦ Unit) fun _ (_ : Unit) ↦ (0 : ℕ) := fun h ↦ by
  obtain ⟨n, y, hy⟩ := h.exists_eq 1
  exact zero_ne_one hy

/-- Point stages landing on `true` at stage `0` and on `false` afterwards cover the discrete
`Bool` with the right topology but are not nested. Catches a definition that drops the
factorisation `ι n = ι (n + 1) ∘ u n` (a union of unrelated pieces rather than a sequence).
Catalogue: qt-def-sequential-colimit-of-spaces. -/
theorem not_isSeqColimit_unit_not_nested :
    ¬ IsSeqUnion (fun _ : ℕ ↦ Unit) fun n (_ : Unit) ↦ decide (n = 0) := fun h ↦ by
  obtain ⟨u, -, hu⟩ := h.exists_comp 0
  have := congrFun hu ()
  simp at this

/-- The identity of `Bool` from an indiscrete stage `0` into discrete later stages is not a
sequence of continuous bonding maps, although every other field holds for the indiscrete `Bool`.
Catches a definition whose factorisation `ι n = ι (n + 1) ∘ u n` does not ask `u n` to be
continuous.
Catalogue: qt-def-sequential-colimit-of-spaces. -/
theorem not_isSeqColimit_discontinuous_bonding :
    ¬ @IsSeqUnion Bool ⊤ (fun _ : ℕ ↦ Bool) indiscThenDisc fun _ ↦ id := by
  rintro ⟨-, hc, -, -⟩
  obtain ⟨u, hu, hcomp⟩ := hc 0
  have hu' : u = id := hcomp
  subst hu'
  exact not_isOpen_top_singleton_true <| @Continuous.isOpen_preimage _ _ (indiscThenDisc 0)
    (indiscThenDisc 1) id hu {true} (@isOpen_discrete _ ⊥ ⟨rfl⟩ _)

/-- The indiscrete `Bool` is not the sequential colimit of discrete copies of `Bool` along the
identity, although every stage map is continuous: the colimit carries the final topology, here
the discrete one. Catches a definition that only asks the stage maps to be continuous (any
topology coarser than the final one) instead of `U` open iff open on every stage.
Catalogue: qt-def-sequential-colimit-of-spaces. -/
theorem not_isSeqColimit_indiscrete :
    ¬ @IsSeqUnion Bool ⊤ (fun _ : ℕ ↦ Bool) (fun _ ↦ ⊥) fun _ ↦ id := by
  rintro ⟨-, -, -, hopen⟩
  exact not_isOpen_top_singleton_true <| (hopen {true}).2 fun _ ↦ @isOpen_discrete _ ⊥ ⟨rfl⟩ _

/-- `consHomeomorph` puts the first factor in position `0` and shifts the tuple, as
`Fin.consEquiv` does: `(5, (7, 9)) ↦ (5, 7, 9)`. Catches a version that appends at the end or
permutes the factors.
Catalogue: qt-def-sequential-colimit-of-spaces. -/
theorem consHomeomorph_nat_apply :
    IsSeqUnion.consHomeomorph (fun _ : Fin 3 ↦ ℕ) (5, ![7, 9]) = ![5, 7, 9] ∧
      Fin.consEquiv (fun _ : Fin 3 ↦ ℕ) (5, ![7, 9]) = ![5, 7, 9] := by
  constructor <;> ext i <;> fin_cases i <;> rfl

/-- The inverse of `consHomeomorph` splits off the head: `(5, 7, 9) ↦ (5, (7, 9))`. Catches an
inverse that splits off the last entry.
Catalogue: qt-def-sequential-colimit-of-spaces. -/
theorem consHomeomorph_symm_nat_apply :
    (IsSeqUnion.consHomeomorph (fun _ : Fin 3 ↦ ℕ)).symm ![5, 7, 9] = (5, ![7, 9]) :=
  Prod.ext rfl (funext fun i ↦ by fin_cases i <;> rfl)

end Topology
