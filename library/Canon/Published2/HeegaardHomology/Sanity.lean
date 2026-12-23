/-
Sanity checks for the first homology group of a Heegaard diagram.
-/
import Canon.Lemmas.Links2.HeegaardHomology.Splitting
import Canon.Lemmas.Links2.HeegaardHomology.Torus
import Canon.Published2.HeegaardHomology

/-!
# The first homology group of a Heegaard diagram: sanity checks

* The diagrams of genus one: `ℤ / q` for the lens spaces, trivial for the sphere and infinite
  cyclic for `S² × S¹`.
* Without circles the group is the first homology of the surface.
* For a Heegaard diagram of a three-manifold the group is the first homology of the manifold.
-/

namespace Published2.HeegaardHomology.Tests

universe u

open AlgebraicTopology Manifold3

/-- The circles of slopes `(1, 0)` and `(0, 1)` on the torus span its first homology, as the
diagram is one of the three-sphere. -/
theorem subsingleton_of_sphere :
    Subsingleton (diagramHomology
      (fun _ : Unit => (⟨_, Torus.continuous_slopeMap 1 0⟩ : C(Circle, Circle × Circle)))
      fun _ : Unit => ⟨_, Torus.continuous_slopeMap 0 1⟩) := by
  obtain ⟨e⟩ := nonempty_torusQuotient_equiv (Sum.elim
    (fun _ : Unit => (⟨_, Torus.continuous_slopeMap 1 0⟩ : C(Circle, Circle × Circle)))
    fun _ : Unit => ⟨_, Torus.continuous_slopeMap 0 1⟩) (Sum.elim (fun _ => (1, 0)) fun _ => (0, 1))
    (by rintro (_ | _) <;> exact Torus.loopClass_slopeMap _ _)
  obtain ⟨e'⟩ := nonempty_quotient_equiv_zmod
    (Sum.elim (fun _ : Unit => (1, 0)) fun _ : Unit => (0, 1)) 0 1
    (by rw [Set.Sum.elim_range, Set.range_const, Set.range_const]; rfl)
  exact (e.trans (e'.trans (ZMod.ringEquivCongr Int.natAbs_one).toAddEquiv)).toEquiv.subsingleton

/-- The circles of slopes `(1, 0)` and `(p, q)` on the torus are a diagram of a lens space, whose
first homology is cyclic of order `q`. -/
theorem nonempty_equiv_of_lensSpace (p q : ℤ) :
    Nonempty (diagramHomology
      (fun _ : Unit => (⟨_, Torus.continuous_slopeMap 1 0⟩ : C(Circle, Circle × Circle)))
      (fun _ : Unit => ⟨_, Torus.continuous_slopeMap p q⟩) ≃+ ZMod q.natAbs) := by
  obtain ⟨e⟩ := nonempty_torusQuotient_equiv (Sum.elim
    (fun _ : Unit => (⟨_, Torus.continuous_slopeMap 1 0⟩ : C(Circle, Circle × Circle)))
    fun _ : Unit => ⟨_, Torus.continuous_slopeMap p q⟩) (Sum.elim (fun _ => (1, 0)) fun _ => (p, q))
    (by rintro (_ | _) <;> exact Torus.loopClass_slopeMap _ _)
  obtain ⟨e'⟩ := nonempty_quotient_equiv_zmod
    (Sum.elim (fun _ : Unit => (1, 0)) fun _ : Unit => (p, q)) p q
    (by rw [Set.Sum.elim_range, Set.range_const, Set.range_const]; rfl)
  exact ⟨e.trans e'⟩

/-- Twice the circle of slope `(1, 0)` on the torus is a diagram of `S² × S¹`: the circles do not
span, and the group is infinite. -/
theorem infinite_of_sphere_times_circle :
    Infinite (diagramHomology
      (fun _ : Unit => (⟨_, Torus.continuous_slopeMap 1 0⟩ : C(Circle, Circle × Circle)))
      fun _ : Unit => ⟨_, Torus.continuous_slopeMap 1 0⟩) := by
  obtain ⟨e⟩ := nonempty_equiv_of_lensSpace 1 0
  have : Infinite (ZMod (Int.natAbs 0)) := inferInstanceAs (Infinite ℤ)
  exact Infinite.of_injective _ e.symm.injective

/-- Without circles the group is the first homology group of the surface. -/
theorem nonempty_equiv_of_isEmpty (S : Type u) [TopologicalSpace S] :
    Nonempty (diagramHomology (Empty.elim : Empty → C(Circle, S))
      (Empty.elim : Empty → C(Circle, S)) ≃+
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
        (TopCat.of S) : ModuleCat ℤ)) := by
  refine ⟨(QuotientAddGroup.quotientAddEquivOfEq ?_).trans QuotientAddGroup.quotientBot⟩
  rw [Set.range_eq_empty, AddSubgroup.closure_empty]

/-- **The first homology of the three-manifold.**  For a Heegaard diagram of `M` whose circles have
dual maps to the circle, the group is `H₁(M; ℤ)`. -/
theorem nonempty_equiv_of_isHeegaardDiagram {M : Type u} [TopologicalSpace M] [T2Space M] {g : ℕ}
    {H₁ H₂ : Set M} {α β : Fin g → Circle → M} (h : IsHeegaardDiagram g H₁ H₂ α β)
    (a b : Fin g → C(Circle, ↥(H₁ ∩ H₂))) (ha : ∀ i z, (a i z : M) = α i z)
    (hb : ∀ i z, (b i z : M) = β i z) (v w : Fin g → C(↥(H₁ ∩ H₂), Circle))
    (hv : ∀ i k, Circle.degree ((v i).comp (a k)) = if i = k then 1 else 0)
    (hw : ∀ i k, Circle.degree ((w i).comp (b k)) = if i = k then 1 else 0) :
    Nonempty (diagramHomology a b ≃+
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
        (TopCat.of M) : ModuleCat ℤ)) :=
  nonempty_diagramHomology_equiv h a b ha hb v w hv hw

end Published2.HeegaardHomology.Tests
