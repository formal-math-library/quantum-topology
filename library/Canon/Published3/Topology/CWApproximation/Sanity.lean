import Canon.Published3.Topology.CWApproximation
import Canon.AlgebraicTopology.LoopSpace.Recognition.Sanity
import Canon.Lemmas.Topology.WeakHomotopyEquivComponents
import Canon.Lemmas.Topology.WeakHomotopyEquivContractible
import Canon.Topology.CWComplex.Classical.CellularApproximation
import Canon.Topology.CWComplex.Classical.Skeleton

/-!
# Tests for `Published3.IsCWApproximation`

* `isCWApproximation_id`: a CW complex approximates itself.
* `isCWApproximation_of_bijective`: a totally disconnected space is approximated by its set of
  points with the discrete topology. So the rational numbers are approximated by a countable
  discrete space (`isCWApproximation_rat`), but not by themselves (`not_isCWApproximation_id_rat`):
  they are not a CW complex, as a totally disconnected CW complex is discrete
  (`discreteTopology_of_cwSpace`).
* `isCWApproximation_const`: a contractible space is approximated by each of its points. One such
  space is the Sierpiński space, which does not approximate itself, as it is not Hausdorff
  (`not_isCWApproximation_id_prop`).
* `not_isCWApproximation_circle`: the map from the circle to a point is no approximation.
* `isCWApproximation_iff`, `isCWApproximation_map`: comparison with the condition
  `ContinuousMap.IsCWApproximation` on maps from a CW complex and with the structure
  `Topology.CWApproximation`.
-/

namespace Published3.CWApproximationTests

universe u v

open Set Metric Topology

variable {Z : Type u} {X : Type v} [TopologicalSpace Z] [TopologicalSpace X]

/-- For maps from a CW complex this is `ContinuousMap.IsCWApproximation`. -/
theorem isCWApproximation_iff [CWSpace Z] (f : C(Z, X)) :
    IsCWApproximation f ↔ f.IsCWApproximation :=
  ⟨fun h => h.2, fun h => ⟨⟨inferInstance⟩, h⟩⟩

/-- The map of a `Topology.CWApproximation` is a CW approximation. -/
theorem isCWApproximation_map {X : Type u} [TopologicalSpace X] (a : Topology.CWApproximation X) :
    IsCWApproximation a.map :=
  ⟨⟨inferInstance⟩, a.bijective_zerothHomotopy, a.bijective_homotopyGroup⟩

/-- A discrete space is a CW complex. -/
theorem nonempty_cwSpace [DiscreteTopology Z] : Nonempty (CWSpace Z) :=
  ⟨{ toCWComplex := CWComplex.ofDiscreteTopology }⟩

/-- A CW complex is a CW approximation of itself. -/
theorem isCWApproximation_id [CWSpace X] : IsCWApproximation (ContinuousMap.id X) :=
  ⟨⟨inferInstance⟩, WeakHomotopyEquivSanity.id⟩

/-- The homotopy groups of positive dimension of a totally disconnected space are trivial. -/
theorem subsingleton_homotopyGroup [TotallyDisconnectedSpace X] {n : ℕ} (hn : 1 ≤ n) (x : X) :
    Subsingleton (HomotopyGroup (Fin n) X x) := by
  have key (γ : GenLoop (Fin n) X x) (t : Fin n → unitInterval) : γ t = x := by
    have h := (isPreconnected_range (map_continuous γ.1)).subsingleton
    have h0 : γ (fun _ => 0) = x := γ.2 _ ⟨⟨0, hn⟩, Or.inl rfl⟩
    exact (h ⟨t, rfl⟩ ⟨fun _ => 0, rfl⟩).trans h0
  refine ⟨fun a b => Quotient.inductionOn₂ (s₁ := GenLoop.Homotopic.setoid (Fin n) x)
    (s₂ := GenLoop.Homotopic.setoid (Fin n) x) a b fun γ δ => congrArg _ ?_⟩
  exact Subtype.ext (ContinuousMap.ext fun t => (key γ t).trans (key δ t).symm)

/-- A totally disconnected space is approximated by its points with the discrete topology. -/
theorem isCWApproximation_of_bijective [DiscreteTopology Z] [TotallyDisconnectedSpace X]
    (f : C(Z, X)) (hf : Function.Bijective f) : IsCWApproximation f := by
  refine ⟨nonempty_cwSpace, (WeakHomotopyEquivSanity.iff_forall_pos f).2
    ⟨⟨?_, ?_⟩, fun n z hn => ?_⟩⟩
  · intro a b
    induction a using ZerothHomotopy.rec with
    | mk a =>
      induction b using ZerothHomotopy.rec with
      | mk b =>
        intro h
        have h' : Joined (f a) (f b) := Quotient.exact h
        exact congrArg _ (hf.1 h'.eq_in_totallyDisconnectedSpace)
  · intro c
    induction c using ZerothHomotopy.rec with
    | mk x =>
      obtain ⟨z, rfl⟩ := hf.2 x
      exact ⟨ZerothHomotopy.mk z, rfl⟩
  · have := subsingleton_homotopyGroup hn z
    have := subsingleton_homotopyGroup hn (f z)
    exact ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨default, Subsingleton.elim _ _⟩⟩

/-- The rational numbers are approximated by a countable discrete space. -/
theorem isCWApproximation_rat (f : C(ℕ, ℚ)) (hf : Function.Bijective f) : IsCWApproximation f :=
  isCWApproximation_of_bijective f hf

/-- A totally disconnected CW complex is discrete. -/
theorem discreteTopology_of_cwSpace [CWSpace X] [TotallyDisconnectedSpace X] :
    DiscreteTopology X := by
  refine discreteTopology_iff_forall_isClosed.2 fun A => ?_
  refine CWComplex.closed' A (subset_univ A) fun n i => ?_
  have hc : (Topology.CWComplex.map n i '' closedBall 0 1).Subsingleton :=
    ((convex_closedBall _ _).isPreconnected.image _
      (Topology.CWComplex.continuousOn n i)).subsingleton
  exact (hc.anti inter_subset_right).isClosed

/-- The identity of the rational numbers is not a CW approximation: they are not a CW complex. -/
theorem not_isCWApproximation_id_rat : ¬ IsCWApproximation (ContinuousMap.id ℚ) := by
  rintro ⟨⟨_⟩, _⟩
  have := discreteTopology_of_cwSpace (X := ℚ)
  exact not_isOpen_singleton (0 : ℚ) (isOpen_discrete _)

/-- A contractible space is approximated by each of its points. -/
theorem isCWApproximation_const [ContractibleSpace X] (x : X) :
    IsCWApproximation (ContinuousMap.const Unit x) :=
  ⟨nonempty_cwSpace, ContinuousMap.isWeakHomotopyEquiv_of_contractibleSpace _⟩

/-- The Sierpiński space is approximated by its open point. -/
theorem isCWApproximation_prop : IsCWApproximation (ContinuousMap.const Unit True) := by
  have : ContractibleSpace Prop := (contractible_iff_id_nullhomotopic _).2 ⟨True, ⟨{
    toFun := fun q => 0 < q.1 ∨ q.2
    continuous_toFun := continuous_Prop.2 <|
      (isOpen_lt continuous_const continuous_fst).union (continuous_Prop.1 continuous_snd)
    map_zero_left := fun p => by simp
    map_one_left := fun p => by simp }⟩⟩
  exact isCWApproximation_const True

/-- The identity of the Sierpiński space is not a CW approximation: the space is not Hausdorff. -/
theorem not_isCWApproximation_id_prop : ¬ IsCWApproximation (ContinuousMap.id Prop) := by
  rintro ⟨⟨_⟩, -⟩
  have h' : Disjoint (𝓝 True) (𝓝 False) := disjoint_nhds_nhds.2 true_ne_false
  rw [nhds_false, disjoint_top] at h'
  exact Filter.NeBot.ne inferInstance h'

/-- The map from the circle to a point is not a CW approximation. -/
theorem not_isCWApproximation_circle : ¬ IsCWApproximation (ContinuousMap.const Circle ()) :=
  fun h => WeakHomotopyEquivSanity.not_const_circle_unit h.2

end Published3.CWApproximationTests
