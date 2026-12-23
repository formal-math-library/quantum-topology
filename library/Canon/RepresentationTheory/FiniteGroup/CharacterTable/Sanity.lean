import Canon.RepresentationTheory.FiniteGroup.CharacterTable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RepresentationTheory.FinGroupCharZero
import Mathlib.RingTheory.RootsOfUnity.Basic

noncomputable section

open CategoryTheory

namespace CharacterTableSanity

/-- The one-dimensional representation of `μ₃ = rootsOfUnity 3 ℂ` on `ℂ` by multiplication. -/
def rootsRep : Representation ℂ (rootsOfUnity 3 ℂ) ℂ :=
  (algebraMap ℂ (Module.End ℂ ℂ) : ℂ →+* Module.End ℂ ℂ).toMonoidHom.comp
    ((Units.coeHom ℂ).comp (rootsOfUnity 3 ℂ).subtype)

instance : Fintype (rootsOfUnity 3 ℂ) := Fintype.ofFinite _

/-- The character of `rootsRep` is the inclusion `μ₃ → ℂ`. -/
theorem rootsRep_character (g : rootsOfUnity 3 ℂ) :
    (FDRep.of rootsRep).character g = ((g : ℂˣ) : ℂ) := by
  show LinearMap.trace ℂ ℂ (rootsRep g) = _
  simp [rootsRep, Module.algebraMap_end_eq_smul_id, LinearMap.trace_id]

/-- `rootsRep` is simple (its character has norm `1`). -/
theorem rootsRep_simple : Simple (FDRep.of rootsRep) := by
  rw [FDRep.simple_iff_char_is_norm_one, Nat.card_eq_fintype_card, ← Finset.card_univ,
    Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [rootsRep_character, rootsRep_character]
  simp

/-- The trivial one-dimensional complex representation of a finite group is simple. -/
theorem trivial_simple (G : Type) [Group G] [Fintype G] :
    Simple (FDRep.of (Representation.trivial ℂ G ℂ)) := by
  rw [FDRep.simple_iff_char_is_norm_one]
  have h : ∀ g : G, (FDRep.of (Representation.trivial ℂ G ℂ)).character g = 1 := fun g => by
    show (Representation.trivial ℂ G ℂ).character g = 1
    simp [Representation.character, LinearMap.trace_id]
  simp [h, Nat.card_eq_fintype_card]

/-- Two simple representations give the same row of the character table exactly when they are
isomorphic. -/
theorem simpleIsoClass_mk_eq_mk_iff {k G : Type*} [Field k] [Group G] (V W : FDRep k G)
    [Simple V] [Simple W] :
    (Quotient.mk _ ⟨V, inferInstance⟩ : FDRep.SimpleIsoClass k G) =
      Quotient.mk _ ⟨W, inferInstance⟩ ↔ Nonempty (V ≅ W) :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

/-- Every simple representation `V` gives a row of the character table, and that row is the
character of `V`. -/
theorem exists_row_of_simple {k G : Type*} [Field k] [Group G] (V : FDRep k G) [Simple V] :
    ∃ χ : FDRep.SimpleIsoClass k G,
      ∀ g : G, FDRep.characterTable k G χ (ConjClasses.mk g) = V.character g :=
  ⟨Quotient.mk _ ⟨V, inferInstance⟩, fun _ => rfl⟩

/-- Non-instance: the zero representation is not a row. Over `ℂ`, every row of the character
table of a finite group is nonzero in the identity column. -/
theorem characterTable_one_ne_zero {G : Type} [Group G] [Fintype G]
    (χ : FDRep.SimpleIsoClass ℂ G) : FDRep.characterTable ℂ G χ (ConjClasses.mk 1) ≠ 0 := by
  obtain ⟨⟨V, hV⟩, rfl⟩ := Quotient.exists_rep χ
  show V.character 1 ≠ 0
  rw [FDRep.char_one, Nat.cast_ne_zero]
  intro h0
  have hsub : Subsingleton V :=
    ⟨fun a b => ((finrank_zero_iff_forall_zero.mp h0) a).trans
      ((finrank_zero_iff_forall_zero.mp h0) b).symm⟩
  have hz : ∀ g : G, V.character g = 0 := fun g => by
    rw [FDRep.character, Subsingleton.elim (V.ρ g) 0, map_zero]
  have hs := (FDRep.simple_iff_char_is_norm_one V).mp hV
  simp only [hz, zero_mul, Finset.sum_const_zero] at hs
  exact (Nat.cast_ne_zero.mpr Nat.card_pos.ne') hs.symm

/-- The row of the trivial representation of a finite group over `ℂ` is
constantly `1`. -/
theorem characterTable_trivial (G : Type) [Group G] [Fintype G] (c : ConjClasses G) :
    FDRep.characterTable ℂ G
      (Quotient.mk _ ⟨FDRep.of (Representation.trivial ℂ G ℂ), trivial_simple G⟩) c = 1 := by
  obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
  show (Representation.trivial ℂ G ℂ).character g = 1
  simp [Representation.character, LinearMap.trace_id]

/-- First column, after Webb: the entry of the row `[V]` in the identity column is the degree
`dim V`. -/
theorem characterTable_one {k G : Type*} [Field k] [Group G] (V : FDRep k G) [Simple V] :
    FDRep.characterTable k G (Quotient.mk _ ⟨V, inferInstance⟩) (ConjClasses.mk 1) =
      Module.finrank k V :=
  FDRep.char_one V

/-- Concrete row: for `μ₃` acting on `ℂ` by multiplication, the entry at the class of `g` is `g`
(not `g⁻¹ = ḡ`, which differs from `g` at a primitive cube root of unity). -/
theorem characterTable_rootsRep (g : rootsOfUnity 3 ℂ) :
    FDRep.characterTable ℂ (rootsOfUnity 3 ℂ)
      (Quotient.mk _ ⟨FDRep.of rootsRep, rootsRep_simple⟩) (ConjClasses.mk g) = ((g : ℂˣ) : ℂ) :=
  rootsRep_character g

end CharacterTableSanity
