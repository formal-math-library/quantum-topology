import Canon.Topology.ConfigurationSpace.Maps
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Tests for the configuration space of maps

The inclusion of `Conf(I; M)` into `M^I` is an embedding with image the injective maps, open when
`I` is finite and `M` is Hausdorff; `Conf(Unit; M)` is `M`; `Conf(Fin 2; M)` is the complement of
the diagonal in `M × M`; two points of a Euclidean space form the space `ℝ^n × (ℝ^n ∖ {0})`;
`Conf(Fin 2; ℝ)` is not connected while `Conf(Fin 2; ℂ)` is; there is no configuration of two
points in a one-point space.
-/

namespace TopCat.ConfigurationSpaceSanity

universe u v

open Topology

/-- The inclusion of the configuration space into the product `M^I` is a topological embedding:
the topology is the subspace topology of the product topology. -/
theorem isEmbedding_val (I : Type u) (M : Type v) [TopologicalSpace M] :
    IsEmbedding fun c : configurationSpace I M => (c.1 : I → M) :=
  IsEmbedding.subtypeVal

/-- The points of the configuration space are exactly the injective maps. -/
theorem range_val (I : Type u) (M : Type v) [TopologicalSpace M] :
    (Set.range fun c : configurationSpace I M => (c.1 : I → M)) = {f | Function.Injective f} :=
  Subtype.range_val

/-- For a finite set `I` and a Hausdorff space `M`, the configuration space is an open subspace
of the product `M^I`. -/
theorem isOpenEmbedding_val (I : Type u) (M : Type v) [Finite I] [TopologicalSpace M]
    [T2Space M] : IsOpenEmbedding fun c : configurationSpace I M => (c.1 : I → M) := by
  have h : {f : I → M | Function.Injective f} =
      ⋂ p : {p : I × I // p.1 ≠ p.2}, {f : I → M | f p.1.1 ≠ f p.1.2} := by
    ext f
    rw [Set.mem_iInter]
    exact ⟨fun hf p h => p.2 (hf h), fun hf i j h => by_contra fun hij => hf ⟨(i, j), hij⟩ h⟩
  have hopen : IsOpen {f : I → M | Function.Injective f} := by
    rw [h]
    exact isOpen_iInter_of_finite fun p => isOpen_ne_fun (continuous_apply _) (continuous_apply _)
  exact hopen.isOpenEmbedding_subtypeVal

/-- A configuration of one point is a point: `Conf(Unit; M)` is homeomorphic to `M` by
evaluation. -/
theorem exists_homeomorph_unit (M : Type v) [TopologicalSpace M] :
    ∃ e : configurationSpace Unit M ≃ₜ M, ∀ c, e c = c.1 () :=
  ⟨{ toFun := fun c => c.1 ()
     invFun := fun x => ⟨fun _ => x, fun _ _ _ => rfl⟩
     left_inv := fun _ => Subtype.ext (funext fun _ => rfl)
     right_inv := fun _ => rfl
     continuous_toFun := (continuous_apply ()).comp continuous_subtype_val
     continuous_invFun := Continuous.subtype_mk (continuous_pi fun _ => continuous_id) _ },
    fun _ => rfl⟩

/-- A configuration of two points is an ordered pair of distinct points: `Conf(Fin 2; M)` is
homeomorphic to the complement of the diagonal in `M × M`. -/
theorem exists_homeomorph_fin_two (M : Type v) [TopologicalSpace M] :
    ∃ e : configurationSpace (Fin 2) M ≃ₜ {p : M × M // p.1 ≠ p.2},
      ∀ c, (e c).1 = (c.1 0, c.1 1) :=
  ⟨{ toFun := fun c => ⟨(c.1 0, c.1 1), fun h => absurd (c.2 h) (by decide)⟩
     invFun := fun p => ⟨![p.1.1, p.1.2], fun i j h => by
       fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h p.2 | exact absurd h.symm p.2⟩
     left_inv := fun c => Subtype.ext (funext fun i => by fin_cases i <;> rfl)
     right_inv := fun p => rfl
     continuous_toFun := Continuous.subtype_mk
       (((continuous_apply 0).comp continuous_subtype_val).prodMk
         ((continuous_apply 1).comp continuous_subtype_val)) _
     continuous_invFun := Continuous.subtype_mk (continuous_pi fun i => by
       fin_cases i
       · exact continuous_fst.comp continuous_subtype_val
       · exact continuous_snd.comp continuous_subtype_val) _ },
    fun _ => rfl⟩

/-- In a topological additive group `E`, two distinct points are a point and a nonzero
difference: `Conf(Fin 2; E)` is homeomorphic to `E × (E ∖ {0})`. -/
theorem exists_homeomorph_fin_two_addGroup (E : Type v) [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] :
    ∃ e : configurationSpace (Fin 2) E ≃ₜ E × {v : E // v ≠ 0},
      ∀ c, (e c).1 = c.1 0 ∧ ((e c).2 : E) = c.1 1 - c.1 0 :=
  ⟨{ toFun := fun c => (c.1 0, ⟨c.1 1 - c.1 0, fun h =>
       absurd (c.2 (sub_eq_zero.1 h)) (by decide)⟩)
     invFun := fun p => ⟨![p.1, p.1 + p.2.1], fun i j h => by
       fin_cases i <;> fin_cases j
       · rfl
       · exact absurd (left_eq_add.1 h) p.2.2
       · exact absurd (add_eq_left.1 h) p.2.2
       · rfl⟩
     left_inv := fun c => Subtype.ext (funext fun i => by
       fin_cases i
       · rfl
       · exact add_sub_cancel (c.1 0) (c.1 1))
     right_inv := fun p => Prod.ext rfl (Subtype.ext (add_sub_cancel_left p.1 p.2.1))
     continuous_toFun := ((continuous_apply 0).comp continuous_subtype_val).prodMk
       (Continuous.subtype_mk (((continuous_apply 1).comp continuous_subtype_val).sub
         ((continuous_apply 0).comp continuous_subtype_val)) _)
     continuous_invFun := Continuous.subtype_mk (continuous_pi fun i => by
       fin_cases i
       · exact continuous_fst
       · exact continuous_fst.add (continuous_subtype_val.comp continuous_snd)) _ },
    fun _ => ⟨rfl, rfl⟩⟩

/-- The source's example: the configuration space of two points of the Euclidean space `ℝ^n`
is homeomorphic to `ℝ^n × (ℝ^n ∖ {0})`. -/
theorem exists_homeomorph_fin_two_euclideanSpace (n : ℕ) :
    ∃ e : configurationSpace (Fin 2) (EuclideanSpace ℝ (Fin n)) ≃ₜ
        EuclideanSpace ℝ (Fin n) × {v : EuclideanSpace ℝ (Fin n) // v ≠ 0},
      ∀ c, (e c).1 = c.1 0 ∧ ((e c).2 : EuclideanSpace ℝ (Fin n)) = c.1 1 - c.1 0 :=
  exists_homeomorph_fin_two_addGroup _

/-- Two distinct points of the plane can be moved into any other two: `Conf(Fin 2; ℂ)` is
path connected. -/
theorem pathConnectedSpace_fin_two_complex : PathConnectedSpace (configurationSpace (Fin 2) ℂ) := by
  obtain ⟨e, -⟩ := exists_homeomorph_fin_two_addGroup ℂ
  have h : IsPathConnected ({0}ᶜ : Set ℂ) :=
    isPathConnected_compl_singleton_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) 0
  have : PathConnectedSpace {v : ℂ // v ≠ 0} := isPathConnected_iff_pathConnectedSpace.1 h
  exact e.symm.surjective.pathConnectedSpace e.symm.continuous

/-- Two distinct points of the line cannot be exchanged: `Conf(Fin 2; ℝ)` is not connected. -/
theorem not_connectedSpace_fin_two_real : ¬ConnectedSpace (configurationSpace (Fin 2) ℝ) := by
  intro _
  have h0 : Continuous fun c : configurationSpace (Fin 2) ℝ => c.1 0 :=
    (continuous_apply 0).comp continuous_subtype_val
  have h1 : Continuous fun c : configurationSpace (Fin 2) ℝ => c.1 1 :=
    (continuous_apply 1).comp continuous_subtype_val
  have hc : {c : configurationSpace (Fin 2) ℝ | c.1 0 < c.1 1}ᶜ = {c | c.1 1 < c.1 0} := by
    ext c
    have hne : c.1 0 ≠ c.1 1 := fun h => absurd (c.2 h) (by decide)
    exact ⟨fun h => lt_of_le_of_ne (not_lt.1 (show ¬c.1 0 < c.1 1 from h)) hne.symm,
      fun h => show ¬c.1 0 < c.1 1 from not_lt.2 (show c.1 1 < c.1 0 from h).le⟩
  have hU : IsClopen {c : configurationSpace (Fin 2) ℝ | c.1 0 < c.1 1} :=
    ⟨⟨hc ▸ isOpen_lt h1 h0⟩, isOpen_lt h0 h1⟩
  have hinj : ∀ a b : ℝ, a ≠ b → Function.Injective ![a, b] := fun a b hab i j h => by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h hab | exact absurd h.symm hab
  rcases isClopen_iff.1 hU with h | h
  · have hm : (⟨![0, 1], hinj 0 1 zero_ne_one⟩ : configurationSpace (Fin 2) ℝ) ∈
        {c : configurationSpace (Fin 2) ℝ | c.1 0 < c.1 1} :=
      show ((0 : ℝ) < 1) from zero_lt_one
    rw [h] at hm
    exact hm
  · have hm : (⟨![1, 0], hinj 1 0 one_ne_zero⟩ : configurationSpace (Fin 2) ℝ) ∈
        {c : configurationSpace (Fin 2) ℝ | c.1 0 < c.1 1} := by
      rw [h]
      trivial
    exact absurd (show ((1 : ℝ) < 0) from hm) (by norm_num)

/-- There is no configuration of two points in a one-point space. -/
theorem isEmpty_fin_two_unit : IsEmpty (configurationSpace (Fin 2) Unit) :=
  ⟨fun c => absurd (c.2 (Subsingleton.elim (c.1 0) (c.1 1))) (by decide)⟩

/-- For finite `I` and `M`, a configuration exists exactly when `M` has at least as many points
as `I`. -/
theorem nonempty_iff_card_le (I : Type u) (M : Type v) [Fintype I] [Fintype M]
    [TopologicalSpace M] :
    Nonempty (configurationSpace I M) ↔ Fintype.card I ≤ Fintype.card M :=
  ⟨fun ⟨c⟩ => Fintype.card_le_of_injective c.1 c.2, fun h =>
    (Function.Embedding.nonempty_of_card_le h).map fun f => ⟨f.1, f.2⟩⟩

/-- Two labelled points among three: `Conf(Fin 2; Fin 3)` has `3 · 2 = 6` points. -/
theorem card_fin_two_fin_three : Nat.card (configurationSpace (Fin 2) (Fin 3)) = 6 := by
  have h : Nat.card (configurationSpace (Fin 2) (Fin 3)) = Nat.card (Fin 2 ↪ Fin 3) :=
    Nat.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin 2) (Fin 3))
  rw [h, Nat.card_eq_fintype_card, Fintype.card_embedding_eq]
  rfl

end TopCat.ConfigurationSpaceSanity
