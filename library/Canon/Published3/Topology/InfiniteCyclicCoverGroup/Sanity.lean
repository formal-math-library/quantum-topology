/-
Tests for the fundamental group of an infinite cyclic covering.
-/
import Canon.Lemmas.FundamentalGroup.CircleProduct
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Links3.Covering.TorusCover
import Canon.Lemmas.Links3.Knot.GreatCircleCrossing
import Canon.Published3.Topology.InfiniteCyclicCoverGroup

/-!
# Tests for `Published3.infiniteCyclicCoverGroupEquiv`

* The isomorphism sends the class of a loop to the class of its image; so every element of the
  commutator subgroup is the class of a loop that lifts to a loop, for one class only.
* The infinite cyclic covering of a knot complement; an example is that of the complement of a great
  circle.
* Non-example: the covering `ℝ × S¹ → S¹ × S¹`.  The first homology group of the torus is not
  cyclic, and the fundamental group of the covering is not isomorphic to the commutator subgroup.
-/

namespace Published3.InfiniteCyclicCoverGroupSanity

open scoped Manifold

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X} {t : E ≃ₜ E}

/-- The class of a loop goes to the class of its image. -/
theorem coe_infiniteCyclicCoverGroupEquiv (h : IsInfiniteCyclicCovering p t) (e : E)
    [IsCyclic (Abelianization (FundamentalGroup X (p e)))] (γ : FundamentalGroup E e) :
    (infiniteCyclicCoverGroupEquiv h e γ : FundamentalGroup X (p e)) =
      FundamentalGroup.map ⟨p, h.1.continuous⟩ e γ :=
  rfl

/-- The inverse isomorphism lifts an element of the commutator subgroup. -/
theorem map_infiniteCyclicCoverGroupEquiv_symm (h : IsInfiniteCyclicCovering p t) (e : E)
    [IsCyclic (Abelianization (FundamentalGroup X (p e)))]
    (g : commutator (FundamentalGroup X (p e))) :
    FundamentalGroup.map ⟨p, h.1.continuous⟩ e ((infiniteCyclicCoverGroupEquiv h e).symm g) = g :=
  congrArg Subtype.val ((infiniteCyclicCoverGroupEquiv h e).apply_symm_apply g)

/-- An element of the commutator subgroup is the image of exactly one class of loops. -/
theorem existsUnique_map_eq (h : IsInfiniteCyclicCovering p t) (e : E)
    [IsCyclic (Abelianization (FundamentalGroup X (p e)))] (g : FundamentalGroup X (p e))
    (hg : g ∈ commutator (FundamentalGroup X (p e))) :
    ∃! γ : FundamentalGroup E e, FundamentalGroup.map ⟨p, h.1.continuous⟩ e γ = g := by
  exact ⟨(infiniteCyclicCoverGroupEquiv h e).symm ⟨g, hg⟩,
    map_infiniteCyclicCoverGroupEquiv_symm h e ⟨g, hg⟩, fun γ hγ =>
      ((infiniteCyclicCoverGroupEquiv h e).symm_apply_eq.2 (Subtype.ext hγ.symm)).symm⟩

/-- The fundamental group of the infinite cyclic covering of the complement of a knot in the
`3`-sphere is the commutator subgroup of the knot group. -/
theorem nonempty_mulEquiv_of_knot
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    {E : Type} [TopologicalSpace E] {p : E → ↥K.complement} {t : E ≃ₜ E}
    (h : IsInfiniteCyclicCovering p t) (e : E) :
    Nonempty (FundamentalGroup E e ≃* commutator (FundamentalGroup ↥K.complement (p e))) :=
  have := K.isCyclic_abelianization_fundamentalGroup_complement (p e)
  ⟨infiniteCyclicCoverGroupEquiv h e⟩

/-- Example: the points of the complement of a great circle with a value of their angle around it
form the infinite cyclic covering of the complement.  Its fundamental group is the commutator
subgroup of the group of the unknot. -/
theorem nonempty_mulEquiv_of_greatCircle (e : Knot.GreatCircleCover.Cover) :
    Nonempty (FundamentalGroup Knot.GreatCircleCover.Cover e ≃* commutator
      (FundamentalGroup ↥Knot.SphereTube.greatCircle.complement
        (Knot.GreatCircleCover.coverMap e))) :=
  nonempty_mulEquiv_of_knot _ GreatCircleCrossing.isInfiniteCyclicCovering e

/-- Non-example: the torus has the infinite cyclic covering `ℝ × S¹`, whose fundamental group is not
isomorphic to the commutator subgroup of that of the torus. -/
theorem torus :
    IsInfiniteCyclicCovering (Prod.map Circle.exp id : ℝ × Circle → Circle × Circle)
        ((Homeomorph.addRight (2 * Real.pi)).prodCongr (Homeomorph.refl Circle)) ∧
      ¬ Nonempty (FundamentalGroup (ℝ × Circle) (0, 1) ≃*
        commutator (FundamentalGroup (Circle × Circle) (1, 1))) := by
  refine ⟨isInfiniteCyclicCovering_torus, ?_⟩
  rintro ⟨φ⟩
  -- the group of the torus is commutative
  have hbot : ∀ g ∈ commutator (FundamentalGroup (Circle × Circle) (1, 1)), g = 1 := by
    intro g hg
    have hf : ∀ f : C(Circle × Circle, Circle), FundamentalGroup.map f (1, 1) g = 1 := fun f =>
      (Circle.fundamentalGroupEquiv (f (1, 1))).map_eq_one_iff.1
        (Abelianization.commutator_subset_ker
          ((Circle.fundamentalGroupEquiv (f (1, 1))).toMonoidHom.comp
            (FundamentalGroup.map f (1, 1))) hg)
    have h1 := hf ContinuousMap.fst
    have h2 := hf ContinuousMap.snd
    refine (Path.Homotopic.prod_projLeft_projRight g).symm.trans ?_
    exact congrArg₂ Path.Homotopic.prod h1 h2
  -- that of `ℝ × S¹` is not trivial
  have hone : ∀ a : FundamentalGroup (ℝ × Circle) (0, 1), a = 1 := fun a =>
    φ.map_eq_one_iff.1 (Subtype.ext (hbot _ (φ a).2))
  obtain ⟨b, hb⟩ := (Circle.fundamentalGroupEquiv 1).surjective (Multiplicative.ofAdd 1)
  have hb1 : b = 1 := by
    have h := congrArg (FundamentalGroup.map (ContinuousMap.snd : C(ℝ × Circle, Circle)) (0, 1))
      (hone (FundamentalGroup.map ⟨fun z => ((0 : ℝ), z), by fun_prop⟩ (1 : Circle) b))
    refine Eq.trans ?_ (h.trans (MonoidHom.map_one _))
    induction b using Path.Homotopic.Quotient.ind with | mk γ => rfl
  rw [hb1, map_one] at hb
  exact absurd (congrArg Multiplicative.toAdd hb) (by simp)

end Published3.InfiniteCyclicCoverGroupSanity
