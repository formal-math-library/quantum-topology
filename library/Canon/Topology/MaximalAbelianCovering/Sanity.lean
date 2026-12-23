/-
Tests for maximal abelian coverings.
-/
import Canon.Topology.MaximalAbelianCovering
import Canon.Lemmas.EulerStructure.CellPath
import Canon.Lemmas.CWComplex.CircleCovering
import Canon.Lemmas.CWComplex.LocallyPathConnected
import Canon.Lemmas.Covering.MaximalAbelianBasic
import Canon.Lemmas.Covering.MaximalAbelianExistence
import Canon.Lemmas.Covering.MaximalAbelianUnique

/-!
# Tests for maximal abelian coverings

* A maximal abelian covering is a covering map onto a path-connected space; the group `H₁(X)`
  acts freely, and its orbits are the fibres.
* A loop of the total space projects to a null-homologous loop, the lift of a loop of the base
  ends at the translate of its starting point by the homology class of the loop, and every
  homology class of the base is the class of a loop.
* The action is determined by the map: two actions for which one map is a maximal abelian
  covering coincide.
* The maximal abelian covering of a CW complex is unique: two maximal abelian coverings are
  isomorphic by a homeomorphism over the base that commutes with the translations by the
  classes of `H₁(X)`, and there is exactly one homeomorphism over the base with a prescribed
  value at one point.
* Every finite connected CW complex has a maximal abelian covering, and every maximal abelian
  covering of the complex is isomorphic to it.
* The identity of a path-connected space with vanishing first homology is a maximal abelian
  covering, and an injective maximal abelian covering exists only when `H₁(X) = 0`.
* The projection of the line onto the circle `ℝ / ℤ` is a maximal abelian covering, for the
  action of `H₁(S¹)` in which the class of the projection of a path from `a` to `a + k`
  translates by `k`; such an action exists, every action making the projection a maximal
  abelian covering is this one, and for the action by the opposite translations the projection
  is not a maximal abelian covering.  The identity of the circle is not one.

The first properties and the uniqueness of the action are proved in the lemma file
`Canon.Lemmas.Covering.MaximalAbelianBasic` and are restated here.
-/

namespace IsMaximalAbelianCovering

universe u

open CategoryTheory AlgebraicTopology

namespace Sanity

section General

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X]
  [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E] {p : C(E, X)}

/-- A maximal abelian covering is a covering map. -/
theorem isCoveringMap (h : IsMaximalAbelianCovering p) : IsCoveringMap p :=
  IsMaximalAbelianCovering.isCoveringMap h

/-- A maximal abelian covering is onto. -/
theorem surjective (h : IsMaximalAbelianCovering p) : Function.Surjective p :=
  IsMaximalAbelianCovering.surjective h

/-- The translations by homology classes are covering transformations. -/
theorem apply_vadd (h : IsMaximalAbelianCovering p)
    (c : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) (x : E) : p (c +ᵥ x) = p x :=
  IsMaximalAbelianCovering.apply_vadd h c x

/-- Two points of the total space over the same point differ by the translation by a homology
class. -/
theorem exists_vadd_eq (h : IsMaximalAbelianCovering p) {x y : E} (hxy : p x = p y) :
    ∃ c : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X), c +ᵥ x = y :=
  IsMaximalAbelianCovering.exists_vadd_eq h hxy

/-- The group `H₁(X)` acts freely on the total space. -/
theorem eq_zero_of_vadd_eq (h : IsMaximalAbelianCovering p)
    {c : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)} {x : E} (hc : c +ᵥ x = x) : c = 0 :=
  IsMaximalAbelianCovering.eq_zero_of_vadd_eq h hc

/-- The base of a maximal abelian covering is path connected. -/
theorem pathConnectedSpace_base (h : IsMaximalAbelianCovering p) : PathConnectedSpace X :=
  IsMaximalAbelianCovering.pathConnectedSpace_base h

/-- A loop of the total space projects to a null-homologous loop of the base. -/
theorem exists_cycles_of_loop (h : IsMaximalAbelianCovering p)
    (σ : C(stdSimplex ℝ (Fin 2), E))
    (hσ : σ (stdSimplex.vertex 1) = σ (stdSimplex.vertex 0)) :
    ∃ z : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles 1,
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles 1).hom z =
          simplexChain (p.comp σ) ∧
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ 1).hom z = 0 :=
  IsMaximalAbelianCovering.exists_cycles_of_loop h σ hσ

/-- The lift of a loop of the base ends at the translate of its starting point by the homology
class of the loop. -/
theorem vadd_eq_of_loop (h : IsMaximalAbelianCovering p) (σ : C(stdSimplex ℝ (Fin 2), E))
    (hσ : p (σ (stdSimplex.vertex 1)) = p (σ (stdSimplex.vertex 0)))
    (z : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles 1)
    (hz : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles 1).hom z =
          simplexChain (p.comp σ))
    (c : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))
    (hc : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ 1).hom z = c) :
    c +ᵥ σ (stdSimplex.vertex 0) = σ (stdSimplex.vertex 1) :=
  IsMaximalAbelianCovering.vadd_eq_of_loop h σ hσ z hz c hc

/-- Every homology class of the base of a maximal abelian covering is the class of a loop: the
projection of a path from any given point of the total space to its translate. -/
theorem exists_loop (h : IsMaximalAbelianCovering p)
    (c : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) (x : E) :
    ∃ σ : C(stdSimplex ℝ (Fin 2), E), σ (stdSimplex.vertex 0) = x ∧
      σ (stdSimplex.vertex 1) = c +ᵥ x ∧
      ∃ z : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles 1,
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles 1).hom z =
          simplexChain (p.comp σ) ∧
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ 1).hom z = c :=
  IsMaximalAbelianCovering.exists_loop h c x

/-- An injective maximal abelian covering exists only when the first homology of the base
vanishes. -/
theorem subsingleton_of_injective (h : IsMaximalAbelianCovering p)
    (hp : Function.Injective p) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) :=
  IsMaximalAbelianCovering.subsingleton_of_injective h hp

end General

section Uniqueness

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] {p : C(E, X)}

/-- The action of `H₁(X)` is determined by the map: two actions for which the same map is a
maximal abelian covering coincide. -/
theorem addAction_eq
    (a₁ a₂ : AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E)
    (h₁ : @IsMaximalAbelianCovering E X _ _ a₁ p)
    (h₂ : @IsMaximalAbelianCovering E X _ _ a₂ p) : a₁ = a₂ :=
  IsMaximalAbelianCovering.addAction_eq a₁ a₂ h₁ h₂

end Uniqueness

end Sanity

section Identity

variable {X : Type u} [TopologicalSpace X]
  [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) X]

/-- The identity of a path-connected space whose first homology vanishes is a maximal abelian
covering. -/
theorem isMaximalAbelianCovering_id [PathConnectedSpace X]
    [Subsingleton (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))] :
    IsMaximalAbelianCovering (ContinuousMap.id X) := by
  have hv : ∀ (c : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) (x : X), c +ᵥ x = x := fun c x => by
    rw [Subsingleton.elim c 0, zero_vadd]
  refine ⟨{ toIsQuotientMap := (Homeomorph.refl X).isQuotientMap
            continuous_const_vadd := ?_
            apply_eq_iff_mem_orbit := ?_
            disjoint := ?_ }, inferInstance, ?_⟩
  · intro c
    simp_rw [hv]
    exact continuous_id
  · intro e₁ e₂
    rw [AddAction.mem_orbit_iff]
    constructor
    · intro h
      exact ⟨0, by rw [zero_vadd]; exact h.symm⟩
    · rintro ⟨c, hc⟩
      rw [hv] at hc
      exact hc.symm
  · intro e
    exact ⟨Set.univ, Filter.univ_mem, fun g _ => Subsingleton.elim g 0⟩
  · intro σ c hc
    rw [hv] at hc
    rw [ContinuousMap.id_comp]
    have hd : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 1 0).hom (simplexChain σ) = 0 := by
      rw [d_simplexChain_one, hc, sub_self]
    obtain ⟨z, hz⟩ := Torsion.exists_cycle_of_d_eq_zero _ 0 _ hd
    exact ⟨z, hz, Subsingleton.elim (α := ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) _ _⟩

end Identity

section Line

variable [AddAction (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of ℝ)) ℝ]

/-- The identity of the real line is a maximal abelian covering. -/
theorem isMaximalAbelianCovering_id_real : IsMaximalAbelianCovering (ContinuousMap.id ℝ) := by
  have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of ℝ)) :=
    subsingleton_singularHomology_of_contractibleSpace
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (n := 1) one_ne_zero ℝ
  exact isMaximalAbelianCovering_id

end Line

section Circle

/-- The projection of the line onto the circle `ℝ / ℤ` is a maximal abelian covering of the
circle, for every action of `H₁(S¹)` on the line in which the homology class of the projection of
a path from `a` to `a + k`, with `k` an integer, is the translation by `k`. -/
theorem isMaximalAbelianCovering_circle
    [AddAction (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)) ℝ]
    (ha : ∀ (σ : C(stdSimplex ℝ (Fin 2), ℝ)) (k : ℤ),
      σ (stdSimplex.vertex 1) = σ (stdSimplex.vertex 0) + k →
      ∀ (z : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).cycles 1)
        (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)),
        ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).iCycles 1).hom z =
            simplexChain ((⟨fun x : ℝ => (x : UnitAddCircle), AddCircle.continuous_mk' 1⟩ :
              C(ℝ, UnitAddCircle)).comp σ) →
        ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).homologyπ 1).hom z = c →
        ∀ x : ℝ, c +ᵥ x = x + k) :
    IsMaximalAbelianCovering
      (⟨fun x : ℝ => (x : UnitAddCircle), AddCircle.continuous_mk' 1⟩ : C(ℝ, UnitAddCircle)) := by
  have hv : ∀ (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)) (x : ℝ),
      c +ᵥ x = x + (UnitAddCircle.homologyOneEquiv c : ℤ) := by
    intro c x
    obtain ⟨z, hz, hzc⟩ := UnitAddCircle.exists_cycles_homologyπ_eq c 0
    exact ha _ _ (by rw [UnitAddCircle.segment_vertex_zero, UnitAddCircle.segment_vertex_one])
      z c hz hzc x
  refine ⟨{ toIsQuotientMap := (AddCircle.isAddQuotientCoveringMap_coe 1).toIsQuotientMap
            continuous_const_vadd := ?_
            apply_eq_iff_mem_orbit := ?_
            disjoint := ?_ }, inferInstance, ?_⟩
  · intro c
    simp_rw [hv]
    fun_prop
  · intro e₁ e₂
    rw [AddAction.mem_orbit_iff]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := UnitAddCircle.exists_eq_add_intCast h
      refine ⟨UnitAddCircle.homologyOneEquiv.symm k, ?_⟩
      rw [hv, LinearEquiv.apply_symm_apply, hk]
    · rintro ⟨c, hc⟩
      rw [hv] at hc
      rw [← hc]
      exact UnitAddCircle.coeMap_add_intCast e₂ _
  · intro e
    refine ⟨Metric.ball e 2⁻¹, Metric.ball_mem_nhds e (by norm_num), ?_⟩
    rintro c ⟨_, ⟨y, hy, rfl⟩, hy'⟩
    simp only [hv] at hy'
    rw [Metric.mem_ball, Real.dist_eq] at hy hy'
    have h1 : |((UnitAddCircle.homologyOneEquiv c : ℤ) : ℝ)| < 1 := by
      have h2 : ((UnitAddCircle.homologyOneEquiv c : ℤ) : ℝ) =
          (y + (UnitAddCircle.homologyOneEquiv c : ℤ) - e) - (y - e) := by ring
      rw [h2]
      calc |(y + ((UnitAddCircle.homologyOneEquiv c : ℤ) : ℝ) - e) - (y - e)|
          ≤ |y + ((UnitAddCircle.homologyOneEquiv c : ℤ) : ℝ) - e| + |y - e| := abs_sub _ _
        _ < 2⁻¹ + 2⁻¹ := add_lt_add hy' hy
        _ = 1 := by norm_num
    have h3 : |UnitAddCircle.homologyOneEquiv c| < 1 := by exact_mod_cast h1
    have h4 : UnitAddCircle.homologyOneEquiv c = 0 := Int.abs_lt_one_iff.1 h3
    exact UnitAddCircle.homologyOneEquiv.injective (h4.trans (map_zero _).symm)
  · intro σ c hc
    rw [hv] at hc
    obtain ⟨z, hz, hk⟩ := UnitAddCircle.exists_cycles_coeMap_comp σ _ hc
    exact ⟨z, hz, UnitAddCircle.homologyOneEquiv.injective hk⟩

/-- There is an action of `H₁(S¹)` on the line for which the projection of the line onto the
circle `ℝ / ℤ` is a maximal abelian covering. -/
theorem exists_addAction_circle :
    ∃ a : AddAction (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)) ℝ,
      @IsMaximalAbelianCovering ℝ UnitAddCircle _ _ a
        (⟨fun x : ℝ => (x : UnitAddCircle), AddCircle.continuous_mk' 1⟩ : C(ℝ, UnitAddCircle)) := by
  refine ⟨UnitAddCircle.homologyAddAction,
    @isMaximalAbelianCovering_circle UnitAddCircle.homologyAddAction ?_⟩
  intro σ k h z c hz hzc x
  show x + ((UnitAddCircle.homologyOneEquiv c : ℤ) : ℝ) = x + k
  rw [← hzc, UnitAddCircle.homologyOneEquiv_homologyπ σ k h z hz]

/-- In every action of `H₁(S¹)` on the line for which the projection onto the circle `ℝ / ℤ` is
a maximal abelian covering, the homology class of the projection of a path from `a` to `a + k`,
with `k` an integer, is the translation by `k`. -/
theorem vadd_circle
    [AddAction (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)) ℝ]
    (h : IsMaximalAbelianCovering
      (⟨fun x : ℝ => (x : UnitAddCircle), AddCircle.continuous_mk' 1⟩ : C(ℝ, UnitAddCircle)))
    (σ : C(stdSimplex ℝ (Fin 2), ℝ)) (k : ℤ)
    (hσ : σ (stdSimplex.vertex 1) = σ (stdSimplex.vertex 0) + k)
    (z : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).cycles 1)
    (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle))
    (hz : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).iCycles 1).hom z =
        simplexChain ((⟨fun x : ℝ => (x : UnitAddCircle), AddCircle.continuous_mk' 1⟩ :
          C(ℝ, UnitAddCircle)).comp σ))
    (hzc : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).homologyπ 1).hom z = c)
    (x : ℝ) : c +ᵥ x = x + k := by
  have hk : UnitAddCircle.homologyOneEquiv c = k := by
    rw [← hzc]
    exact UnitAddCircle.homologyOneEquiv_homologyπ σ k hσ z hz
  obtain ⟨z', hz', hc'⟩ := UnitAddCircle.exists_cycles_coeMap_comp
    (UnitAddCircle.segment x (x + k)) k
    (by rw [UnitAddCircle.segment_vertex_zero, UnitAddCircle.segment_vertex_one])
  have h1 := h.vadd_eq_of_loop (UnitAddCircle.segment x (x + k))
    (by
      rw [UnitAddCircle.segment_vertex_zero, UnitAddCircle.segment_vertex_one]
      exact UnitAddCircle.coeMap_add_intCast x k) z' hz' c
    (UnitAddCircle.homologyOneEquiv.injective (hc'.trans hk.symm))
  rw [UnitAddCircle.segment_vertex_zero, UnitAddCircle.segment_vertex_one] at h1
  exact h1

/-- For an action of `H₁(S¹)` on the line in which the homology class of the projection of a
path from `a` to `a + k` is the translation by `-k`, the projection of the line onto the circle
is not a maximal abelian covering: the direction of the translations matters. -/
theorem not_isMaximalAbelianCovering_circle_of_neg
    [AddAction (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)) ℝ]
    (ha : ∀ (σ : C(stdSimplex ℝ (Fin 2), ℝ)) (k : ℤ),
      σ (stdSimplex.vertex 1) = σ (stdSimplex.vertex 0) + k →
      ∀ (z : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).cycles 1)
        (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)),
        ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).iCycles 1).hom z =
            simplexChain ((⟨fun x : ℝ => (x : UnitAddCircle), AddCircle.continuous_mk' 1⟩ :
              C(ℝ, UnitAddCircle)).comp σ) →
        ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)).homologyπ 1).hom z = c →
        ∀ x : ℝ, c +ᵥ x = x - k) :
    ¬ IsMaximalAbelianCovering
      (⟨fun x : ℝ => (x : UnitAddCircle), AddCircle.continuous_mk' 1⟩ : C(ℝ, UnitAddCircle)) := by
  intro h
  have h01 : UnitAddCircle.segment 0 1 (stdSimplex.vertex 1) =
      UnitAddCircle.segment 0 1 (stdSimplex.vertex 0) + ((1 : ℤ) : ℝ) := by
    rw [UnitAddCircle.segment_vertex_zero, UnitAddCircle.segment_vertex_one]
    norm_num
  obtain ⟨z, hz, -⟩ := UnitAddCircle.exists_cycles_coeMap_comp (UnitAddCircle.segment 0 1) 1 h01
  have h1 := h.vadd_circle (UnitAddCircle.segment 0 1) 1 h01 z _ hz rfl 0
  have h2 := ha (UnitAddCircle.segment 0 1) 1 h01 z _ hz rfl 0
  rw [h1] at h2
  norm_num at h2

/-- The identity of the circle is not a maximal abelian covering, whatever the action. -/
theorem not_isMaximalAbelianCovering_id_circle
    [AddAction (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)) UnitAddCircle] :
    ¬ IsMaximalAbelianCovering (ContinuousMap.id UnitAddCircle) := by
  intro h
  have hs := h.subsingleton_of_injective Function.injective_id
  have h1 : UnitAddCircle.homologyOneEquiv.symm 1 = UnitAddCircle.homologyOneEquiv.symm 0 :=
    Subsingleton.elim _ _
  have h2 := UnitAddCircle.homologyOneEquiv.symm.injective h1
  exact one_ne_zero h2

/-- A point of the circle `ℝ / ℤ` whose double vanishes is `0` or the class of `1 / 2`. -/
theorem eq_zero_or_eq_half_of_two_nsmul (y : UnitAddCircle) (hy : 2 • y = 0) :
    y = 0 ∨ y = ((2⁻¹ : ℝ) : UnitAddCircle) := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  have h1 : ((2 • x : ℝ) : UnitAddCircle) = 0 := hy
  rw [AddCircle.coe_eq_zero_iff] at h1
  obtain ⟨n, hn⟩ := h1
  simp only [zsmul_eq_mul, mul_one, nsmul_eq_mul, Nat.cast_ofNat] at hn
  rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
  · left
    show ((x : ℝ) : UnitAddCircle) = 0
    rw [AddCircle.coe_eq_zero_iff]
    refine ⟨m, ?_⟩
    push_cast at hn
    simp only [zsmul_eq_mul, mul_one]
    linarith
  · right
    show ((x : ℝ) : UnitAddCircle) = ((2⁻¹ : ℝ) : UnitAddCircle)
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    refine ⟨-m, ?_⟩
    push_cast at hn
    simp only [zsmul_eq_mul, mul_one]
    push_cast
    linarith

/-- The double covering of the circle `ℝ / ℤ` by itself is connected and abelian, but it is not
a maximal abelian covering, whatever the action: a fibre has two points, and `H₁(S¹)` would act
simply transitively on it. -/
theorem not_isMaximalAbelianCovering_double
    [AddAction (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle)) UnitAddCircle]
    (hc : Continuous fun x : UnitAddCircle => 2 • x) :
    ¬ IsMaximalAbelianCovering (⟨fun x : UnitAddCircle => 2 • x, hc⟩ :
      C(UnitAddCircle, UnitAddCircle)) := by
  intro hp
  have hfib : ∀ c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle),
      c +ᵥ (0 : UnitAddCircle) = 0 ∨
        c +ᵥ (0 : UnitAddCircle) = ((2⁻¹ : ℝ) : UnitAddCircle) := by
    intro c
    apply eq_zero_or_eq_half_of_two_nsmul
    exact (hp.apply_vadd c 0).trans (smul_zero 2)
  have hinj : ∀ c d : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of UnitAddCircle),
      c +ᵥ (0 : UnitAddCircle) = d +ᵥ (0 : UnitAddCircle) → c = d := by
    intro c d hcd
    have := hp.1.isCancelVAdd
    exact IsCancelVAdd.right_cancel c d 0 hcd
  have hne : ∀ m n : ℤ, m ≠ n →
      UnitAddCircle.homologyOneEquiv.symm m ≠ UnitAddCircle.homologyOneEquiv.symm n :=
    fun m n hmn h => hmn (UnitAddCircle.homologyOneEquiv.symm.injective h)
  rcases hfib (UnitAddCircle.homologyOneEquiv.symm 0) with h0 | h0 <;>
  rcases hfib (UnitAddCircle.homologyOneEquiv.symm 1) with h1 | h1 <;>
  rcases hfib (UnitAddCircle.homologyOneEquiv.symm 2) with h2 | h2
  · exact hne 0 1 (by decide) (hinj _ _ (h0.trans h1.symm))
  · exact hne 0 1 (by decide) (hinj _ _ (h0.trans h1.symm))
  · exact hne 0 2 (by decide) (hinj _ _ (h0.trans h2.symm))
  · exact hne 1 2 (by decide) (hinj _ _ (h1.trans h2.symm))
  · exact hne 1 2 (by decide) (hinj _ _ (h1.trans h2.symm))
  · exact hne 0 2 (by decide) (hinj _ _ (h0.trans h2.symm))
  · exact hne 0 1 (by decide) (hinj _ _ (h0.trans h1.symm))
  · exact hne 0 1 (by decide) (hinj _ _ (h0.trans h1.symm))

end Circle

section Isomorphism

variable {E E' X : Type u} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace X]
  [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
  [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E]
  [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E']
  {p : C(E, X)} {p' : C(E', X)}

/-- **Two maximal abelian coverings of a CW complex are isomorphic.** For points `a`, `a'` of
the total spaces over one point of the base, there is a homeomorphism of the total spaces over
the base that commutes with the translations by the classes of `H₁(X)` and sends `a` to `a'`:
the lifts of a loop to the two coverings end at the translates of their starting points by the
same class, that of the loop. -/
theorem exists_homeomorph_of_cwComplex (hp : IsMaximalAbelianCovering p)
    (hp' : IsMaximalAbelianCovering p') {a : E} {a' : E'} (ha : p a = p' a') :
    ∃ Φ : E ≃ₜ E', (∀ y, p' (Φ y) = p y) ∧
      (∀ (h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) (y : E),
        Φ (h +ᵥ y) = h +ᵥ Φ y) ∧
      Φ a = a' := by
  have := Topology.CWComplex.locallyPathConnectedSpace X
  exact hp.exists_homeomorph hp' ha

/-- Between two maximal abelian coverings of a CW complex there is exactly one homeomorphism
over the base that sends a given point `a` to a given point `a'` over the same point of the
base. -/
theorem existsUnique_homeomorph_of_cwComplex (hp : IsMaximalAbelianCovering p)
    (hp' : IsMaximalAbelianCovering p') {a : E} {a' : E'} (ha : p a = p' a') :
    ∃! Φ : E ≃ₜ E', (∀ y, p' (Φ y) = p y) ∧ Φ a = a' := by
  obtain ⟨Φ, hΦ, -, hΦa⟩ := exists_homeomorph_of_cwComplex hp hp' ha
  exact ⟨Φ, ⟨hΦ, hΦa⟩,
    fun Ψ hΨ => hp.homeomorph_ext hp' hΨ.1 hΦ (hΨ.2.trans hΦa.symm)⟩

end Isomorphism

section Existence

variable {X : Type u} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
  [Topology.RelCWComplex.Finite (Set.univ : Set X)] [ConnectedSpace X]

/-- **Every finite connected CW complex has a maximal abelian covering**: a space with an action
of `H₁(X)` and a map onto the complex that is a maximal abelian covering.  It is the covering
whose holonomy sends a loop to its homology class. -/
theorem exists_of_cwComplex :
    ∃ (E : Type u) (_ : TopologicalSpace E)
      (_ : AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E) (p : C(E, X)),
      IsMaximalAbelianCovering p :=
  Topology.CWComplex.exists_isMaximalAbelianCovering

/-- **The maximal abelian covering of a finite connected CW complex exists and is unique**:
there is a maximal abelian covering `p : E → X` such that every maximal abelian covering
`p' : E' → X` is isomorphic to it, by a homeomorphism over `X` that commutes with the
translations by the classes of `H₁(X)`. -/
theorem exists_forall_exists_homeomorph_of_cwComplex :
    ∃ (E : Type u) (_ : TopologicalSpace E)
      (_ : AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E) (p : C(E, X)),
      IsMaximalAbelianCovering p ∧
      ∀ (E' : Type u) [TopologicalSpace E']
        [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E'] (p' : C(E', X)),
        IsMaximalAbelianCovering p' →
        ∃ Φ : E ≃ₜ E', (∀ y, p' (Φ y) = p y) ∧
          ∀ (h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) (y : E),
            Φ (h +ᵥ y) = h +ᵥ Φ y := by
  obtain ⟨E, tE, act, p, hp⟩ := exists_of_cwComplex (X := X)
  refine ⟨E, tE, act, p, hp, fun E' _ _ p' hp' => ?_⟩
  have := hp.2.1
  obtain ⟨a⟩ := (inferInstance : Nonempty E)
  obtain ⟨a', ha'⟩ := hp'.surjective (p a)
  obtain ⟨Φ, hΦ, hΦh, -⟩ := exists_homeomorph_of_cwComplex hp hp' ha'.symm
  exact ⟨Φ, hΦ, hΦh⟩

end Existence

end IsMaximalAbelianCovering
