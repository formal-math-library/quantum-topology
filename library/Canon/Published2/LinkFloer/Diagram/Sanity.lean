/-
Tests for Heegaard diagrams of links and for the components of the link of a diagram.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.GenusOneDiagrams
import Canon.Lemmas.Links2.LinkFloer.Basepoints
import Canon.Lemmas.Links2.LinkFloer.OfManifold
import Canon.Lemmas.Links2.LinkFloer.SphereDiagrams
import Canon.Published2.LinkFloer.Diagram
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Tests for Heegaard diagrams of links

* Examples: a diagram of the unknot of genus one with one basepoint of each kind; on the sphere, a
  diagram of the unknot and one of the unlink with two components, with the same circles and two
  basepoints of each kind.  Their links have one, one and two components.
* No diagram: two basepoints of the second kind on the same side of a circle.
* Properties: `2 k` basepoints, no two of one kind in a component of the surface cut along one
  family; the basepoints of the second kind are numbered in two ways by those of the first kind,
  and the components of the link are the cycles of the permutation relating the two.
* Recovery: a Heegaard diagram in a three-manifold compatible with an oriented link, with a complex
  structure on its surface, is a diagram, and its components are those of the link.
-/

namespace Published2.LinkFloer.DiagramSanity

open Set FloerAnalysis HeegaardFloer HeegaardFloer.SphereMaslov
open Canon.Models.RiemannSphereOnePoint
open scoped Real Manifold ContDiff

/-! ### Properties of every diagram -/

section Properties

variable (D : LinkDiagram)

/-- Two different points of `z` never share a component of the surface without the lower circles,
nor one of the surface without the upper circles. -/
theorem z_notMem_component {m n : Fin D.k} (h : m ≠ n) :
    D.z n ∉ connectedComponentIn (⋃ i, range (D.lower i))ᶜ (D.z m) ∧
      D.z n ∉ connectedComponentIn (⋃ j, range (D.upper j))ᶜ (D.z m) := by
  constructor <;> intro hn
  · exact h ((D.lower_component_z _ fun hl => D.z_notMem m (Or.inl hl)).unique
      (mem_connectedComponentIn fun hl => D.z_notMem m (Or.inl hl)) hn)
  · exact h ((D.upper_component_z _ fun hl => D.z_notMem m (Or.inr hl)).unique
      (mem_connectedComponentIn fun hl => D.z_notMem m (Or.inr hl)) hn)

/-- The diagram has exactly `2 k` basepoints. -/
theorem ncard_basepoints : (range D.w ∪ range D.z).ncard = 2 * D.k := by
  have h : Disjoint (range D.w) (range D.z) := by
    rw [disjoint_left]
    rintro _ ⟨m, rfl⟩ ⟨n, hn⟩
    exact D.w_ne_z m n hn.symm
  rw [ncard_union_eq h, ← image_univ, ← image_univ, ncard_image_of_injective _ D.w_injective,
    ncard_image_of_injective _ D.z_injective, ncard_univ, Nat.card_fin, two_mul]

/-- The points of the second kind are numbered by those of the first kind in the same component of
the surface cut along the lower circles, and also by those in the same component of the surface cut
along the upper circles. -/
theorem exists_perm : ∃ σ τ : Equiv.Perm (Fin D.k),
    (∀ j, D.z j ∈ connectedComponentIn (⋃ l, range (D.lower l))ᶜ (D.w (σ j))) ∧
      ∀ j, D.z j ∈ connectedComponentIn (⋃ l, range (D.upper l))ᶜ (D.w (τ j)) := by
  have key : ∀ F : Set D.Surface, (∀ j, D.z j ∈ F) → (∀ p ∈ F, ∃! m, D.w m ∈ connectedComponentIn F p) →
      (∀ p ∈ F, ∃! m, D.z m ∈ connectedComponentIn F p) →
      ∃ σ : Equiv.Perm (Fin D.k), ∀ j, D.z j ∈ connectedComponentIn F (D.w (σ j)) := by
    intro F hz h₁ h₂
    choose σ hσ using fun j => (h₁ _ (hz j)).exists
    have hσ' : ∀ j, D.z j ∈ connectedComponentIn F (D.w (σ j)) := fun j => by
      rw [← connectedComponentIn_eq (hσ j)]
      exact mem_connectedComponentIn (hz j)
    refine ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.1 fun j j' h => ?_), hσ'⟩
    refine (h₂ _ (hz j)).unique (mem_connectedComponentIn (hz j)) ?_
    rw [connectedComponentIn_eq (hσ j), h]
    exact hσ' j'
  obtain ⟨σ, hσ⟩ := key (⋃ l, range (D.lower l))ᶜ (fun j h => D.z_notMem j (Or.inl h))
    D.lower_component D.lower_component_z
  obtain ⟨τ, hτ⟩ := key (⋃ l, range (D.upper l))ᶜ (fun j h => D.z_notMem j (Or.inr h))
    D.upper_component D.upper_component_z
  exact ⟨σ, τ, hσ, hτ⟩

variable {D} {σ τ : Equiv.Perm (Fin D.k)}
  (hσ : ∀ j, D.z j ∈ connectedComponentIn (⋃ l, range (D.lower l))ᶜ (D.w (σ j)))
  (hτ : ∀ j, D.z j ∈ connectedComponentIn (⋃ l, range (D.upper l))ᶜ (D.w (τ j)))

include hσ hτ

/-- Every point of `z` is joined to exactly the two points of `w` that share a component with it. -/
theorem isJoined_iff {i j : Fin D.k} : D.IsJoined i j ↔ i = σ j ∨ i = τ j := by
  constructor
  · rintro (h | h)
    · refine Or.inl ((D.lower_component (D.w i) fun h => D.w_notMem i (Or.inl h)).unique
        (mem_connectedComponentIn fun h => D.w_notMem i (Or.inl h)) ?_)
      rw [connectedComponentIn_eq h, ← connectedComponentIn_eq (hσ j)]
      exact mem_connectedComponentIn fun h => D.w_notMem _ (Or.inl h)
    · refine Or.inr ((D.upper_component (D.w i) fun h => D.w_notMem i (Or.inr h)).unique
        (mem_connectedComponentIn fun h => D.w_notMem i (Or.inr h)) ?_)
      rw [connectedComponentIn_eq h, ← connectedComponentIn_eq (hτ j)]
      exact mem_connectedComponentIn fun h => D.w_notMem _ (Or.inr h)
  · rintro (rfl | rfl)
    exacts [Or.inl (hσ j), Or.inr (hτ j)]

/-- A point of `z` lies on the same component of the link as the two points of `w` that share a
component of the surface with it. -/
theorem componentOfW_eq (j : Fin D.k) :
    D.componentOfW (σ j) = D.componentOfZ j ∧ D.componentOfW (τ j) = D.componentOfZ j :=
  ⟨Quot.sound ⟨_, _, rfl, rfl, (isJoined_iff hσ hτ).2 (Or.inl rfl)⟩,
    Quot.sound ⟨_, _, rfl, rfl, (isJoined_iff hσ hτ).2 (Or.inr rfl)⟩⟩

/-- The components of the link are the cycles of the permutation of the points of `w` that goes from
such a point to the point of `z` with the same component of the surface cut along the lower circles,
and from there to the next point of `w` through the surface cut along the upper circles. -/
theorem componentOfW_eq_iff {i i' : Fin D.k} :
    D.componentOfW i = D.componentOfW i' ↔ (τ * σ⁻¹).SameCycle i i' := by
  constructor
  · let f : D.Component → Quotient (Equiv.Perm.SameCycle.setoid (τ * σ⁻¹)) :=
      Quot.lift (Sum.elim (fun i => ⟦i⟧) fun j => ⟦σ j⟧) (by
        rintro _ _ ⟨i, j, rfl, rfl, h⟩
        rcases (isJoined_iff hσ hτ).1 h with rfl | rfl
        · rfl
        · refine Quotient.sound (s := Equiv.Perm.SameCycle.setoid (τ * σ⁻¹)) ?_
          exact Equiv.Perm.SameCycle.symm ⟨1, by simp⟩)
    exact fun h => Quotient.exact (s := Equiv.Perm.SameCycle.setoid (τ * σ⁻¹)) (congrArg f h)
  · have step : ∀ i, D.componentOfW ((τ * σ⁻¹) i) = D.componentOfW i := fun i => by
      have h := componentOfW_eq hσ hτ (σ⁻¹ i)
      rw [← Equiv.Perm.mul_apply σ, mul_inv_cancel, Equiv.Perm.one_apply] at h
      exact h.2.trans h.1.symm
    have pow : ∀ (n : ℕ) (i : Fin D.k), D.componentOfW (((τ * σ⁻¹) ^ n) i) = D.componentOfW i := by
      intro n
      induction n with
      | zero => exact fun i => rfl
      | succ n ih => exact fun i => by rw [pow_succ, Equiv.Perm.mul_apply, ih, step]
    intro h
    obtain ⟨n, -, -, rfl⟩ := h.exists_pow_eq
    exact (pow n i).symm

end Properties

/-- Every component of the link runs through a point of `w`. -/
theorem surjective_componentOfW (D : LinkDiagram) : Function.Surjective D.componentOfW := by
  obtain ⟨σ, τ, hσ, hτ⟩ := exists_perm D
  rintro ⟨i | j⟩
  exacts [⟨i, rfl⟩, ⟨σ j, (componentOfW_eq hσ hτ j).1⟩]

/-! ### Examples -/

/-- Example. A diagram of the unknot of genus one, with one basepoint of each kind. -/
@[reducible] noncomputable def torusUnknot : LinkDiagram where
  toPointedDiagram := GenusOneDiagrams.crossDiagram π GenusOneDiagrams.exp_pi_ne_one
  z _ := GenusOneDiagrams.secondPoint
  basepoint_injective := Function.Injective.sumElim (fun m n _ => Subsingleton.elim m n)
    (fun m n _ => Subsingleton.elim m n)
    fun _ _ h => GenusOneDiagrams.secondPoint_ne_one (congrArg Prod.fst h).symm
  lower_component_z _ hp := ⟨0, TorusCircles.mem_compl_meridian
    (p := GenusOneDiagrams.secondPoint) (fun h => GenusOneDiagrams.exp_pi_ne_one h.symm)
    (fun h => hp (TorusCircles.mem_meridian.2 h)), fun _ _ => Subsingleton.elim _ _⟩
  upper_component_z _ hp := ⟨0, TorusCircles.mem_compl_longitude
    (p := GenusOneDiagrams.secondPoint) GenusOneDiagrams.secondPoint_ne_exp_pi
    (fun h => hp (TorusCircles.mem_longitude.2 h)), fun _ _ => Subsingleton.elim _ _⟩

/-- The link of the diagram of genus one has one component. -/
theorem card_component_torusUnknot : Nat.card torusUnknot.Component = 1 := by
  refine (Nat.card_eq_of_bijective _ ⟨fun i j _ => ?_, surjective_componentOfW _⟩).symm.trans
    (Nat.card_fin _)
  exact Subsingleton.elim (α := Fin 1) i j

/-- On the sphere with two circles, with the basepoints of the two kinds in different regions, the
link has one component. -/
theorem card_component_unknot : Nat.card Sphere.unknot.Component = 1 := by
  obtain ⟨hσ, hτ⟩ : _ ∧ _ := Sphere.linkDiagram_mem (hσ := _) (hτ := _)
  have h := componentOfW_eq (D := Sphere.unknot) hσ hτ (0 : Fin 2)
  have h0 : ∀ i : Fin 2, Sphere.unknot.componentOfW i = Sphere.unknot.componentOfZ (0 : Fin 2) := by
    intro i
    fin_cases i
    exacts [h.1, h.2]
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun κ κ' => ?_⟩, ⟨Sphere.unknot.componentOfW (0 : Fin 2)⟩⟩
  obtain ⟨i, rfl⟩ := surjective_componentOfW Sphere.unknot κ
  obtain ⟨i', rfl⟩ := surjective_componentOfW Sphere.unknot κ'
  exact (h0 i).trans (h0 i').symm

/-- With the basepoints of the two kinds next to each other the link has two components. -/
theorem card_component_unlink : Nat.card Sphere.unlink.Component = 2 := by
  obtain ⟨hσ, hτ⟩ := Sphere.linkDiagram_mem (hσ := _) (hτ := _)
  have key : ∀ i j : Fin 2, ((1 : Equiv.Perm (Fin 2)) * 1⁻¹).SameCycle i j → i = j := fun i j h => by
    simpa using h
  exact (Nat.card_eq_of_bijective _
    ⟨fun i j h => key i j ((componentOfW_eq_iff (D := Sphere.unlink) hσ hτ).1 h),
      surjective_componentOfW Sphere.unlink⟩).symm.trans (Nat.card_fin _)

/-- No diagram of a link has two basepoints of the second kind on the same side of a circle that
separates the surface: `2 i` and `i / 3` are both in the upper half plane. -/
theorem not_exists_linkDiagram : ¬ ∃ D : LinkDiagram, D.toPointedDiagram = SpherePair.diagram ∧
    HEq D.z fun m : Fin 2 =>
      ((![2 * Complex.I, Complex.I / 3] m : ℂ) : OnePoint ℂ) := by
  rintro ⟨⟨P, z, hinj, hl, hu⟩, rfl, h⟩
  obtain rfl := eq_of_heq h
  have hp : ((2 * Complex.I : ℂ) : OnePoint ℂ) ∉ realCircle 0 := fun h => by
    simpa using coe_mem_realCircle.1 h
  rw [Sphere.iUnion_lower_upper.1] at hl
  have h01 := (hl _ hp).unique (y₁ := (0 : Fin 2)) (y₂ := (1 : Fin 2))
    (mem_connectedComponentIn hp) (Sphere.mem_component_real (by simp))
  exact absurd h01 (zero_ne_one (α := Fin 2))

/-- A Heegaard diagram in a three-manifold that is compatible with an oriented link, with a complex
structure on its surface and at least one circle of each kind, is a diagram of a link on that
surface.  Its components are those of the link in the manifold: a component runs through the same
basepoints on both sides. -/
theorem exists_linkDiagram_of_isLinkDiagram {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {g k l : ℕ} {H₁ H₂ : Set M}
    {α β : Fin (g + k - 1) → Circle → M} {w z : Fin k → M} {L : Knot.Link (𝓡 3) M l}
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → M}
    (h : IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι) (hd : 0 < g + k - 1)
    (hL : Manifold3.IsLinkDiagram g k H₁ H₂ α β w z L) :
    ∃ (D : LinkDiagram) (e : D.Component ≃ Fin l) (ι' : D.Surface → M) (r : Fin D.k ≃ Fin k),
      D.genus = g ∧ range ι' = H₁ ∩ H₂ ∧ ∀ i, ι' (D.w i) = w (r i) ∧ ι' (D.z i) = z (r i) ∧
        w (r i) ∈ range (L (e (D.componentOfW i))) ∧ z (r i) ∈ range (L (e (D.componentOfZ i))) := by
  obtain ⟨a, b, w', hab, hw⟩ := PointedDiagram.exists_lifts_of_isComplex h
  have hr := h.complexStructure.range_eq
  choose z' hz using fun i => (hr.symm ▸ (hL.isPointed.2.basepoint_mem i).1 : z i ∈ range ι)
  obtain ⟨e, hew, hez⟩ := LinkDiagram.exists_component_equiv h hd hab hw hz hL
  exact ⟨LinkDiagram.ofComplex h hd hab hw hz hL, e, ι, Equiv.refl _, rfl, hr,
    fun i => ⟨hw i, hz i, hew i, hez i⟩⟩

end Published2.LinkFloer.DiagramSanity
