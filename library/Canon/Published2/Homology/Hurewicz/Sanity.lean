/-
Tests for the Hurewicz map from the fundamental group to the first homology group.
-/
import Canon.Lemmas.EulerStructure.CellPath
import Canon.Lemmas.Links2.Homology.Hurewicz
import Canon.Lemmas.Links2.Homology.HurewiczGeneral
import Canon.Lemmas.SingularHomology.LoopChain
import Canon.Published2.Homology.Hurewicz
import Canon.StandardForms.Blanchfield

/-!
# Tests for the Hurewicz map in degree one

* The circle: the Hurewicz map sends the class of a loop to its winding number.
* Let `[S¹]` be the generator of `H₁(S¹; ℤ) = ℤ` of winding number one.  For every map `f` from the
  circle to a space `X`, the Hurewicz map sends the class of the loop `f` to `f_* [S¹]`.
* An element of the fundamental group that represents a closed curve is sent to the class of the
  curve.
* The Hurewicz theorem: on a path-connected space the Hurewicz map is surjective, and its kernel is
  the commutator subgroup.
* The Hurewicz map is natural in the space and does not depend on the base point.
* It is the case `n = 1` of the Hurewicz map of the homotopy groups.
-/

namespace Published2.Homology.HurewiczSanity

universe u

open AlgebraicTopology

section Circle

/-- **Winding numbers.** A loop in the circle `ℝ / ℤ` that lifts to a path `σ` in the line with
`σ 1 = σ 0 + k` is sent to the class of number `k` in `H₁(S¹; ℤ) = ℤ`. -/
theorem homologyOneEquiv_hurewiczMap (σ : C(unitInterval, ℝ)) (k : ℤ) (h : σ 1 = σ 0 + k)
    {x : UnitAddCircle} (γ : Path x x) (hγ : ∀ t, (σ t : UnitAddCircle) = γ t) :
    UnitAddCircle.homologyOneEquiv
      (hurewiczMap x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).toAdd = k := by
  rw [toAdd_hurewiczMap]
  refine (Hurewicz.addCircleHomologyOneEquiv_loopClass _ 1 x _).trans ?_
  rw [(AddCircle.fundamentalGroupEquiv_apply_eq_iff 1 γ σ hγ k).2 (by rw [h, mul_one])]
  rfl

/-- **The image of the fundamental class of the circle.** Let `f` be a continuous map from the
circle `ℝ / ℤ` to a space `X`.  The Hurewicz map sends the class of the loop `t ↦ f t` to
`f_* [S¹]`, where `[S¹]` is the generator of `H₁(S¹; ℤ)` of winding number one. -/
theorem hurewiczMap_eq_map_circle {X : Type} [TopologicalSpace X] (f : C(UnitAddCircle, X))
    (γ : Path (f 0) (f 0)) (hγ : ∀ t : unitInterval, γ t = f ((t : ℝ) : UnitAddCircle)) :
    (hurewiczMap (f 0) (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).toAdd =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom f)).hom (UnitAddCircle.homologyOneEquiv.symm 1) := by
  let l : Path (0 : UnitAddCircle) 0 :=
    { toFun := fun t => ((t : ℝ) : UnitAddCircle)
      continuous_toFun := (AddCircle.continuous_mk' 1).comp continuous_subtype_val
      source' := by simp
      target' := by simp }
  have hl := homologyOneEquiv_hurewiczMap ⟨fun t => (t : ℝ), continuous_subtype_val⟩ 1 (by simp) l
    fun _ => rfl
  have hf : γ = l.map f.continuous := Path.ext (funext hγ)
  rw [← (LinearEquiv.eq_symm_apply _).2 hl, toAdd_hurewiczMap, toAdd_hurewiczMap,
    Hurewicz.loopClass_map, hf]
  rfl

/-- **Closed curves.** An element of the fundamental group that represents the closed curve `c` is
sent to the homology class of `c`. -/
theorem hurewiczMap_of_representsLoop {X : Type} [TopologicalSpace X] {x : X}
    {p : FundamentalGroup X x} {c : C(Circle, X)} (h : FundamentalGroup.RepresentsLoop p c) :
    (hurewiczMap x p).toAdd = StandardForms.Blanchfield.curveClass c := by
  refine (toAdd_hurewiczMap x p).trans ?_
  rw [show (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) = coeffEquiv.{0} ℤ from rfl,
    ← cycleClass_loopChain h, symm_loopChain]
  rfl

end Circle

section Theorem

variable {X : Type u} [TopologicalSpace X]

/-- **The Hurewicz theorem in degree one.** On a path-connected space the Hurewicz map is
surjective, and its kernel is the commutator subgroup of the fundamental group. -/
theorem surjective_and_ker_eq_commutator [PathConnectedSpace X] (x : X) :
    Function.Surjective (hurewiczMap x) ∧
      (hurewiczMap x).ker = commutator (FundamentalGroup X x) := by
  refine ⟨fun c => ?_, Subgroup.ext fun p => ?_⟩
  · obtain ⟨p, hp⟩ := Hurewicz.loopClass_surjective (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ) x
      c.toAdd
    exact ⟨p.toMul, Multiplicative.toAdd.injective ((toAdd_hurewiczMap x _).trans hp)⟩
  · rw [MonoidHom.mem_ker, ← Hurewicz.loopClass_eq_zero_iff (B₀ := ModuleCat.of ℤ (ULift.{u} ℤ))
      ULift.moduleEquiv x p, ← toAdd_hurewiczMap]
    rfl

/-- **Naturality.** For a continuous map `f : X → Y`, the Hurewicz map of `Y` at `f x` after the
map of fundamental groups is the map of homology groups after the Hurewicz map of `X` at `x`. -/
theorem hurewiczMap_map {Y : Type u} [TopologicalSpace Y] (f : C(X, Y)) (x : X)
    (p : FundamentalGroup X x) :
    (hurewiczMap (f x) (FundamentalGroup.map f x p)).toAdd =
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
        (TopCat.ofHom f)).hom (hurewiczMap x p).toAdd := by
  rw [toAdd_hurewiczMap, toAdd_hurewiczMap, Hurewicz.loopClass_map]
  rfl

/-- **Independence of the base point.** Carrying an element of the fundamental group along a path
to another base point does not change its image under the Hurewicz map. -/
theorem hurewiczMap_fundamentalGroupMulEquivOfPath {x y : X} (δ : Path x y)
    (p : FundamentalGroup X x) :
    hurewiczMap y (FundamentalGroup.fundamentalGroupMulEquivOfPath δ p) = hurewiczMap x p := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_hurewiczMap, toAdd_hurewiczMap]
  exact Hurewicz.loopClass_fundamentalGroupMulEquivOfPath _ δ (Additive.ofMul p)

/-- **The homotopy groups.** Under the identification of the first homotopy group with the
fundamental group, the Hurewicz map is the library's Hurewicz map of the first homotopy group. -/
theorem hurewiczMap_pi1 (x : X) (p : HomotopyGroup (Fin 1) X x) :
    (hurewiczMap x (HomotopyGroup.pi1EquivFundamentalGroup p)).toAdd =
      HomotopyGroup.hurewicz 1 x p :=
  hurewiczMap_pi1EquivFundamentalGroup x p

end Theorem

end Published2.Homology.HurewiczSanity
