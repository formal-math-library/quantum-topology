/-
Tests for stably contractible spaces.
-/
import Canon.Published3.Topology.StablyContractible
import Canon.Lemmas.Topology.FormalSuspensionCohomology
import Canon.Lemmas.Topology.FormalSuspensionContraction

/-!
# Tests for stably contractible spaces

* A space is stably contractible exactly if some iterated reduced suspension of it can be contracted
  to the base point.
* The property depends on the pointed homotopy type only, and it is that of the suspension.
* The reduced cohomology of a stably contractible well-pointed space vanishes.
* Contractible spaces are stably contractible, spheres are not.
-/

namespace Published3.StablyContractibleSanity

universe u v w

open Topology Topology.FormalSuspension PointedTopCat unitInterval

/-- The one-point space. -/
abbrev point : PointedTopCat.{u} :=
  PointedTopCat.of PUnit.{u + 1} PUnit.unit

instance : Subsingleton point.{u}.right :=
  inferInstanceAs (Subsingleton PUnit)

/-- **Some suspension is contractible** to its base point. -/
theorem isStablyContractible_iff (X : PointedTopCat.{u}) :
    IsStablyContractible X ↔ ∃ n : ℕ,
      (ContinuousMap.id ((iteratedSuspension n).obj X).right).HomotopicRel
        (ContinuousMap.const _ ((iteratedSuspension n).obj X).pt)
        {((iteratedSuspension n).obj X).pt} := by
  constructor
  · rintro ⟨p, q, -, ⟨e⟩⟩
    have := subsingleton_iteratedSuspension point.{u} q
    obtain ⟨H⟩ := e.left_inv
    have h (x) : (e.invFun.1.comp e.toFun.1) x = ((iteratedSuspension p).obj X).pt :=
      (congrArg e.invFun.1 (Subsingleton.elim _ _)).trans e.invFun.2
    refine ⟨p, ⟨⟨H.symm.toHomotopy.cast rfl (ContinuousMap.ext h), fun t x hx => ?_⟩⟩⟩
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact H.symm.prop t rfl
  · rintro ⟨n, ⟨H⟩⟩
    have := subsingleton_iteratedSuspension point.{u} n
    exact ⟨n, n, rfl, ContinuousMap.nonempty_basedHomotopyEquiv_of_contraction _ _ H.toContinuousMap
      H.map_zero_left H.map_one_left fun t => H.eq_fst t rfl⟩

/-- The property depends on the pointed homotopy type only. -/
theorem isStablyContractible_congr {X : PointedTopCat.{u}} {Y : PointedTopCat.{u}}
    (e : ContinuousMap.BasedHomotopyEquiv X.pt Y.pt) :
    IsStablyContractible X ↔ IsStablyContractible Y :=
  have h : StablyEquivalent ⟨X, 0⟩ ⟨Y, 0⟩ := stablyEquivalent_of_basedHomotopyEquiv rfl ⟨e⟩
  ⟨h.symm.trans, h.trans⟩

/-- The suspension is stably contractible exactly if the space is. -/
theorem isStablyContractible_suspension_iff (X : PointedTopCat.{u}) :
    IsStablyContractible (suspension.obj X) ↔ IsStablyContractible X := by
  have h1 : StablyEquivalent ⟨suspension.obj X, 0⟩ ⟨X, 0 + 1⟩ := stablyEquivalent_suspension X 0
  have h2 : StablyEquivalent ⟨point.{u}, 0⟩ ⟨point.{u}, 0 + 1⟩ :=
    stablyEquivalent_of_subsingleton _ _ _ _
  exact ⟨fun h => stablyEquivalent_of_suspend (m := 1) (h1.symm.trans (h.trans h2)),
    fun h => h1.trans ((h.suspend 1).trans h2.symm)⟩

/-- A space that can be contracted to its base point is stably contractible. -/
theorem isStablyContractible_of_homotopicRel (X : PointedTopCat.{u})
    (h : (ContinuousMap.id X.right).HomotopicRel (ContinuousMap.const _ X.pt) {X.pt}) :
    IsStablyContractible X :=
  (isStablyContractible_iff X).2 ⟨0, h⟩

/-- The real line is stably contractible. -/
theorem isStablyContractible_real : IsStablyContractible (PointedTopCat.of ℝ 0) := by
  have hc : Continuous fun p : I × ℝ => (1 - p.1 : ℝ) * p.2 := by fun_prop
  refine isStablyContractible_of_homotopicRel _ ⟨⟨⟨⟨_, hc⟩, fun (x : ℝ) => ?_, fun (x : ℝ) => ?_⟩,
    fun t (x : ℝ) (hx : x = 0) => ?_⟩⟩
  · change (1 - 0 : ℝ) * x = x
    rw [sub_zero, one_mul]
  · change (1 - 1 : ℝ) * x = 0
    rw [sub_self, zero_mul]
  · change (1 - t : ℝ) * x = x
    rw [hx, mul_zero]

/-- The reduced cohomology of a well-pointed stably contractible space vanishes. -/
theorem subsingleton_reducedCohomology (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A]
    [Module R A] {X : PointedTopCat.{u}} (hX : X.IsWellPointed) (h : IsStablyContractible X)
    (i : ℤ) : Subsingleton ((⟨X, 0⟩ : FormalSuspension).reducedCohomology R A i) := by
  have : DiscreteTopology point.{u}.right := inferInstanceAs (DiscreteTopology PUnit)
  obtain ⟨e⟩ := h.nonempty_reducedCohomology_linearEquiv R A hX
    (isWellPointed_of_discreteTopology _) i
  have := subsingleton_reducedCohomology_of_contraction R A ⟨point.{u}, 0⟩ ⟨Prod.snd, by fun_prop⟩
    (fun _ => rfl) (fun _ => Subsingleton.elim _ _) (fun _ => rfl) i
  exact e.toEquiv.subsingleton

/-- **No sphere is stably contractible.** -/
theorem not_isStablyContractible_sphere (n : ℕ) :
    ¬ IsStablyContractible ((iteratedSuspension n).obj (PointedTopCat.of Bool true)) := by
  induction n with
  | zero =>
    have : DiscreteTopology (PointedTopCat.of Bool true).right :=
      inferInstanceAs (DiscreteTopology Bool)
    exact not_stablyEquivalent_of_subsingleton (PointedTopCat.of Bool true) (b := (false : Bool))
      Bool.noConfusion (fun (x : Bool) => match x with
        | true => Or.inl rfl
        | false => Or.inr rfl) point 0 0
  | succ n ih => exact fun h => ih ((isStablyContractible_suspension_iff _).1 h)

end Published3.StablyContractibleSanity
