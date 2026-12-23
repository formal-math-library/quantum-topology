/-
The theorem of Haglund and Wise on compact special cube complexes.
-/
import Canon.Lemmas.GroupTheory.RightAngledArtinGroup.ConvexOrbit
import Canon.Lemmas.Topology.CubeComplex.DevelopmentGroup
import Canon.Lemmas.Topology.CubeComplex.FreeQuotient
import Canon.Lemmas.Topology.CubeComplex.Labelling.Relabel
import Canon.Topology.SpecialCubeComplex.Statements

/-!
# Compact special cube complexes

The hyperplane labelling of a special complex identifies the fundamental group with a subgroup
of the right-angled Artin group of the crossing graph that has finitely many orbits on a convex
set of elements. Quasiconvex subgroups are then virtual retracts by taking hulls in this set and
completing them canonically.
-/

noncomputable section

universe u w

open SimpleGraph.RightAngledArtinGroup (Between)

namespace CubeComplex

variable {X : Type u} [TopologicalSpace X] {K : CubeComplex X}

namespace Labelling

variable {G : Type w} [Group G] (Λ : K.Labelling G)

/-- Edge paths from a vertex end at vertices. -/
theorem Reach.exists_vertexPoint {v₀ : K.cell 0} {v : X} {g : G}
    (h : Λ.Reach (K.vertexPoint v₀) v g) : ∃ w, K.vertexPoint w = v := by
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨p, -, a, -, ha, -⟩
  · exact ⟨v₀, (congrArg Prod.fst h).symm⟩
  · obtain ⟨w, hw⟩ := K.exists_vertexPoint_eq a.1 fun _ => !a.2
    exact ⟨w, hw.trans ha⟩

/-- The reached labels fall into finitely many orbits of the labels of closed edge paths. -/
theorem exists_finite_orbits [CompactSpace X] (v₀ : K.cell 0) :
    ∃ F : Set G, F.Finite ∧ ∀ g ∈ {g | ∃ v, Λ.Reach (K.vertexPoint v₀) v g},
      ∃ k, Λ.Reach (K.vertexPoint v₀) (K.vertexPoint v₀) k ∧ ∃ c ∈ F, g = k * c := by
  classical
  have := K.finite_cells_of_compactSpace
  have : Finite (K.cell 0) :=
    Finite.of_injective (fun e => (⟨0, e⟩ : Σ k, K.cell k)) sigma_mk_injective
  let c : K.cell 0 → G := fun w =>
    if h : ∃ g, Λ.Reach (K.vertexPoint v₀) (K.vertexPoint w) g then h.choose else 1
  refine ⟨Set.range c, Set.finite_range c, fun g ⟨v, hg⟩ => ?_⟩
  obtain ⟨w, rfl⟩ := Reach.exists_vertexPoint Λ hg
  have hc : Λ.Reach (K.vertexPoint v₀) (K.vertexPoint w) (c w) := by
    simp only [c, dif_pos (⟨g, hg⟩ : ∃ g, _)]
    exact Exists.choose_spec _
  refine ⟨g * (c w)⁻¹, ?_, c w, ⟨w, rfl⟩, by simp⟩
  have h := Λ.reflTransGen_step_translate (g * (c w)⁻¹) (Λ.reflTransGen_step_symm hc)
  simp only [inv_mul_cancel_right, mul_one] at h
  exact Relation.ReflTransGen.trans hg h

end Labelling

/-- The theorem of Haglund and Wise.

Route: Haglund–Wise Theorem 4.2 (the typing map is a local isometry):
`CubeComplex.IsSpecial.labelling`, `CubeComplex.IsSpecial.isDeveloping`. Lemma 2.11 (the lift to
universal covers is an isometry onto a convex subcomplex, so injective on fundamental groups):
`CubeComplex.IsSpecial.exists_reach_of_between`,
`CubeComplex.Labelling.IsDeveloping.exists_injective_hom`. Invariance of quasiconvexity under
quasi-isometry: `Subgroup.IsQuasiconvex.exists_near_orbit`. Haglund's cocompact convex core:
`SimpleGraph.RightAngledArtinGroup.exists_bound_of_forall_mem_sep`. Canonical completion and
retraction: `SimpleGraph.RightAngledArtinGroup.isVirtualRetract_of_square_closed`.
Departures: the Salvetti complex is not used, its universal cover being replaced by the word
metric on the group, and the completion is carried out on a set of group elements. -/
theorem IsSpecial.exists_injective_toRightAngledArtinGroup_and_isVirtualRetract_proved
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X] {K : CubeComplex X}
    (hK : K.IsSpecial) (x : X) :
    (∃ (n : ℕ) (Γ : SimpleGraph (Fin n))
        (f : FundamentalGroup X x →* Γ.RightAngledArtinGroup), Function.Injective f) ∧
      (Group.IsWordHyperbolic (FundamentalGroup X x) →
        ∀ S : Set (FundamentalGroup X x), S.Finite → Subgroup.closure S = ⊤ →
          ∀ H : Subgroup (FundamentalGroup X x), H.IsQuasiconvex S → H.IsVirtualRetract) := by
  obtain ⟨m, e, y, -, -⟩ := K.exists_interior x
  obtain ⟨v₀, -⟩ := K.exists_vertexPoint_eq e fun _ => false
  obtain ⟨n, Γ, Λ, hdev, hconv⟩ := hK.exists_labelling
  obtain ⟨f, hf, hrange⟩ := (hdev (K.vertexPoint v₀)).exists_injective_hom hK.1 x
  refine ⟨⟨n, Γ, f, hf⟩, fun hyp S hS hgen H hH => ?_⟩
  obtain ⟨F, hF, horb⟩ := Λ.exists_finite_orbits v₀
  refine SimpleGraph.RightAngledArtinGroup.isVirtualRetract_of_convex hf
    (C := {g | ∃ v, Λ.Reach (K.vertexPoint v₀) v g})
    (fun p => ⟨_, (hrange _).1 ⟨p, rfl⟩⟩) (fun a ⟨_, ha⟩ b ⟨_, hb⟩ m hm => hconv _ _ _ _ _ m ha hb hm) hF
    (fun g hg => ?_) hyp hS hgen hH
  obtain ⟨k, hk, c, hc, rfl⟩ := horb g hg
  obtain ⟨p, rfl⟩ := (hrange k).2 hk
  exact ⟨p, c, hc, rfl⟩

end CubeComplex
