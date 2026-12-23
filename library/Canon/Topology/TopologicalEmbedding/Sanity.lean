import Canon.Topology.TopologicalEmbedding
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.Real
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.MetricSpace.Pseudo.Defs

namespace IsTopologicalEmbedding.Sanity

open Topology

section General

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Characterisation: `f` is a topological embedding exactly when it is continuous and some
homeomorphism from `X` to the subspace `Set.range f` of `Y` has the values of `f`. -/
theorem iff_continuous_and_homeomorph_range (f : X → Y) :
    IsTopologicalEmbedding f ↔
      Continuous f ∧ ∃ h : X ≃ₜ Set.range f, ∀ x, (h x : Y) = f x := by
  constructor
  · intro hf
    exact ⟨hf.continuous, hf.toHomeomorph, fun _ => rfl⟩
  · rintro ⟨-, h, hh⟩
    have : f = Subtype.val ∘ h := funext fun x => (hh x).symm
    rw [this]
    exact IsEmbedding.subtypeVal.comp h.isEmbedding

/-- Characterisation in terms of the data: `f` is a topological embedding exactly when it is
injective and continuous and the inverse of its corestriction, a map from the subspace
`Set.range f` back to `X`, is continuous. -/
theorem iff_injective_and_continuous_inverse (f : X → Y) :
    IsTopologicalEmbedding f ↔
      Function.Injective f ∧ Continuous f ∧
        ∃ g : Set.range f → X, Continuous g ∧ ∀ x, g ⟨f x, Set.mem_range_self x⟩ = x := by
  constructor
  · intro hf
    exact ⟨hf.injective, hf.continuous, hf.toHomeomorph.symm, hf.toHomeomorph.symm.continuous,
      fun x => hf.toHomeomorph.symm_apply_apply x⟩
  · rintro ⟨-, hc, g, hg, hgf⟩
    have hcr : Continuous (Set.rangeFactorization f) := hc.subtype_mk _
    have hid : g ∘ Set.rangeFactorization f = id := funext hgf
    have h1 : IsEmbedding (Set.rangeFactorization f) :=
      IsEmbedding.of_comp hcr hg (hid ▸ IsEmbedding.id)
    exact IsEmbedding.subtypeVal.comp h1

/-- Property: a topological embedding is injective. -/
theorem injective_of {f : X → Y} (hf : IsTopologicalEmbedding f) : Function.Injective f :=
  hf.injective

/-- Property: a topological embedding is continuous. -/
theorem continuous_of {f : X → Y} (hf : IsTopologicalEmbedding f) : Continuous f :=
  hf.continuous

/-- Property: a set is open in `X` exactly when it is the preimage of an open set of `Y`. -/
theorem isOpen_iff_of {f : X → Y} (hf : IsTopologicalEmbedding f) (s : Set X) :
    IsOpen s ↔ ∃ t : Set Y, IsOpen t ∧ f ⁻¹' t = s :=
  hf.isOpen_iff

/-- Example: every homeomorphism is a topological embedding. -/
theorem of_homeomorph (h : X ≃ₜ Y) : IsTopologicalEmbedding h :=
  h.isEmbedding

/-- Example: the inclusion of any subspace is a topological embedding. -/
theorem subtype_val (s : Set Y) : IsTopologicalEmbedding (fun x : s => (x : Y)) :=
  IsEmbedding.subtypeVal

/-- Property: topological embeddings compose. -/
theorem comp_of {g : Y → Z} {f : X → Y} (hg : IsTopologicalEmbedding g)
    (hf : IsTopologicalEmbedding f) : IsTopologicalEmbedding (g ∘ f) :=
  IsEmbedding.comp hg hf

end General

/-- Example: the inclusion of the closed interval `[0, 1]` in the real line, whose image is not
open. -/
theorem subtype_val_Icc : IsTopologicalEmbedding (fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) :=
  IsEmbedding.subtypeVal

/-- Example: the inclusion of the open interval `(0, 1)` in the real line, whose image is not
closed. -/
theorem subtype_val_Ioo : IsTopologicalEmbedding (fun x : Set.Ioo (0 : ℝ) 1 => (x : ℝ)) :=
  IsEmbedding.subtypeVal

/-- Example: the real line embedded in the plane as the horizontal axis. -/
theorem real_axis : IsTopologicalEmbedding (fun x : ℝ => ((x, 0) : ℝ × ℝ)) :=
  isEmbedding_prodMkLeft (0 : ℝ)

/-- `IsTopologicalEmbedding` for a map `f : X → Y` with the topologies `tX` on `X` and `tY` on
`Y` written out as arguments. -/
def EmbeddingFor (X Y : Type) (tX : TopologicalSpace X) (tY : TopologicalSpace Y) (f : X → Y) :
    Prop :=
  @IsTopologicalEmbedding X Y tX tY f

/-- Non-example: the constant map from two points with the coarsest topology `⊤` to a point; its
domain carries the induced topology, but the map is not injective. -/
theorem not_of_const_indiscrete :
    ¬ EmbeddingFor Bool Unit ⊤ ⊥ (fun _ : Bool => ()) := fun h =>
  Bool.false_ne_true (@Topology.IsEmbedding.injective Bool Unit ⊤ ⊥ _ h false true rfl)

/-- Continuity of a map `f : X → Y` with the topologies `tX` on `X` and `tY` on `Y` written out
as arguments. -/
def ContinuousFor (X Y : Type) (tX : TopologicalSpace X) (tY : TopologicalSpace Y) (f : X → Y) :
    Prop :=
  @Continuous X Y tX tY f

/-- Non-example: the identity from two points with the discrete topology `⊥` to two points with
the coarsest topology `⊤` is continuous and injective, and no topological embedding: these two
properties alone do not suffice. -/
theorem not_of_id_discrete_indiscrete :
    ContinuousFor Bool Bool ⊥ ⊤ (fun b : Bool => b) ∧ Function.Injective (fun b : Bool => b) ∧
      ¬ EmbeddingFor Bool Bool ⊥ ⊤ (fun b : Bool => b) := by
  refine ⟨continuous_bot, Function.injective_id, fun h => ?_⟩
  have h1 : (⊥ : TopologicalSpace Bool) = @TopologicalSpace.induced Bool Bool id ⊤ :=
    @Topology.IsInducing.eq_induced Bool Bool ⊥ ⊤ id
      (@Topology.IsEmbedding.toIsInducing Bool Bool ⊥ ⊤ id h)
  have h2 : @IsOpen Bool (@TopologicalSpace.induced Bool Bool id ⊤) {true} := h1 ▸ trivial
  obtain ⟨t, ht, hts⟩ := (@isOpen_induced_iff Bool Bool ⊤ {true} id).1 h2
  rcases (TopologicalSpace.isOpen_top_iff t).1 ht with h3 | h3
  · subst h3
    exact Set.singleton_ne_empty _ hts.symm
  · subst h3
    have : false ∈ ({true} : Set Bool) := hts ▸ Set.mem_univ false
    simp at this

/-- Non-example: a constant map of the real line is not a topological embedding. -/
theorem not_of_const_real : ¬ IsTopologicalEmbedding (fun _ : ℝ => (0 : ℝ)) := fun h =>
  zero_ne_one (h.injective (a₁ := (0 : ℝ)) (a₂ := 1) rfl)

end IsTopologicalEmbedding.Sanity
