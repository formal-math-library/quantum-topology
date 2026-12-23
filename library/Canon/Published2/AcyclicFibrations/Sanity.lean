import Canon.Lemmas.Topology.CubeGauge
import Canon.Published2.AcyclicFibrations
import Mathlib.Topology.TietzeExtension

/-!
# Tests for the acyclic fibrations of topological spaces

Cubes can stand for the discs.  An acyclic fibration is surjective, the projection of a product with
the real line is an acyclic fibration, and the map from two points to one point is none.
-/

namespace Published2

universe u

open CategoryTheory Metric
open scoped unitInterval

section Cube

variable {X Y : TopCat.{u}} (p : X ⟶ Y)

/-- The lifting property in terms of continuous maps of balls. -/
theorem acyclicFibrations_iff : acyclicFibrations p ↔
    ∀ (n : ℕ) (g : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, X))
      (h : C(closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, Y)),
      (∀ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        p (g x) = h ⟨x, sphere_subset_closedBall x.2⟩) →
        ∃ G : C(closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, X),
          (∀ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            G ⟨x, sphere_subset_closedBall x.2⟩ = g x) ∧ ∀ x, p (G x) = h x := by
  refine ⟨fun H n g h e => ?_, fun H => ?_⟩
  · have := H _ (.mk n)
    let g' : TopCat.diskBoundary.{u} n ⟶ X := TopCat.ofHom (g.comp ⟨ULift.down, continuous_uliftDown⟩)
    let h' : TopCat.disk.{u} n ⟶ Y := TopCat.ofHom (h.comp ⟨ULift.down, continuous_uliftDown⟩)
    have sq : CommSq g' (TopCat.diskBoundaryInclusion n) p h' := ⟨by
      ext x
      exact e x.down⟩
    refine ⟨sq.lift.hom.comp ⟨ULift.up, continuous_uliftUp⟩, fun x => ?_, fun x => ?_⟩
    · exact congrArg (fun k : TopCat.diskBoundary.{u} n ⟶ X => k (ULift.up x)) sq.fac_left
    · exact congrArg (fun k : TopCat.disk.{u} n ⟶ Y => k (ULift.up x)) sq.fac_right
  · rintro _ _ _ ⟨n⟩
    refine ⟨fun {g h} sq => ?_⟩
    obtain ⟨G, h₁, h₂⟩ := H n (g.hom.comp ⟨ULift.up, continuous_uliftUp⟩)
      (h.hom.comp ⟨ULift.up, continuous_uliftUp⟩) fun x =>
        ConcreteCategory.congr_hom sq.w (ULift.up x)
    exact ⟨⟨⟨TopCat.ofHom (G.comp ⟨ULift.down, continuous_uliftDown⟩), by
      ext x; exact h₁ x.down, by ext x; exact h₂ x.down⟩⟩⟩

/-- The lifting property against the inclusions of the boundaries of cubes is the same. -/
theorem acyclicFibrations_iff_cube : acyclicFibrations p ↔
    ∀ (n : ℕ) (g : C(Cube.boundary (Fin n), X)) (h : C(Fin n → I, Y)), (∀ x, p (g x) = h x) →
      ∃ G : C(Fin n → I, X), (∀ x : Cube.boundary (Fin n), G x = g x) ∧ ∀ x, p (G x) = h x := by
  rw [acyclicFibrations_iff]
  refine forall_congr' fun n => ?_
  obtain ⟨e, he⟩ := Cube.exists_homeomorph_closedBall (N := Fin n)
    (EuclideanSpace.equiv (Fin n) ℝ).symm
  let b : Cube.boundary (Fin n) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    { toFun := fun x => ⟨e x, by simpa using (he x).1 x.2⟩
      invFun := fun x => ⟨e.symm ⟨x, sphere_subset_closedBall x.2⟩, by simp [he]⟩
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨fun H g h hgh => ?_, fun H g h hgh => ?_⟩
  · obtain ⟨G, h₁, h₂⟩ := H (g.comp b.symm) (h.comp e.symm) fun x => hgh (b.symm x)
    exact ⟨G.comp e, fun x => (h₁ (b x)).trans (congrArg g (b.symm_apply_apply x)),
      fun x => (h₂ (e x)).trans (congrArg h (e.symm_apply_apply x))⟩
  · obtain ⟨G, h₁, h₂⟩ := H (g.comp b) (h.comp e) fun x => hgh (b x)
    exact ⟨G.comp e.symm, fun x => (h₁ (b.symm x)).trans (congrArg g (b.apply_symm_apply x)),
      fun x => (h₂ (e.symm x)).trans (congrArg h (e.apply_symm_apply x))⟩

/-- An acyclic fibration is surjective. -/
theorem surjective_of_acyclicFibrations (hp : acyclicFibrations p) : Function.Surjective p := by
  intro y
  obtain ⟨G, -, h⟩ := (acyclicFibrations_iff_cube p).1 hp 0
    ⟨fun x => (x.2.choose).elim0, continuous_of_const fun x => (x.2.choose).elim0⟩
    (.const _ y) fun x => (x.2.choose).elim0
  exact ⟨G 0, h 0⟩

end Cube

section Examples

/-- The projection of a product with the real line is an acyclic fibration. -/
theorem acyclicFibrations_fst (Y : Type) [TopologicalSpace Y] :
    acyclicFibrations (TopCat.ofHom (⟨Prod.fst, continuous_fst⟩ : C(Y × ℝ, Y))) := by
  rw [acyclicFibrations_iff]
  intro n g h e
  let i : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    fun x => ⟨x, sphere_subset_closedBall x.2⟩
  have hi : Topology.IsClosedEmbedding i :=
    Continuous.isClosedEmbedding (by fun_prop) fun x y h => Subtype.ext (congrArg (·.1) h)
  obtain ⟨v, hv⟩ := ContinuousMap.exists_extension hi (ContinuousMap.snd.comp g)
  exact ⟨h.prodMk v, fun x => Prod.ext (e x).symm (congrArg (fun k => k x) hv), fun x => rfl⟩

/-- The map from two points to one point is not an acyclic fibration. -/
theorem not_acyclicFibrations_bool :
    ¬ acyclicFibrations (TopCat.ofHom (.const Bool ())) := by
  rw [acyclicFibrations_iff_cube]
  intro H
  have hf : Function.Injective fun x : Cube.boundary (Fin 1) => decide ((x : Fin 1 → I) 0 = 1) := by
    rintro ⟨x, i, hx⟩ ⟨y, j, hy⟩ h
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    refine Subtype.ext (funext fun k => ?_)
    obtain rfl := Subsingleton.elim k 0
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp_all
  have := Finite.of_injective _ hf
  obtain ⟨G, hG, -⟩ := H 1 ⟨fun x => decide ((x : Fin 1 → I) 0 = 1), continuous_of_discreteTopology⟩
    (.const _ ()) fun _ => rfl
  have h : G 0 = G 1 := PreconnectedSpace.constant inferInstance G.continuous
  have h₀ : G 0 = false := (hG ⟨0, 0, Or.inl rfl⟩).trans (by simp)
  have h₁ : G 1 = true := (hG ⟨1, 0, Or.inr rfl⟩).trans (by simp)
  exact Bool.false_ne_true (h₀.symm.trans (h.trans h₁))

end Examples

end Published2
