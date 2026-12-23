import Canon.Lemmas.Links2.Graph.EdgePath
import Canon.Published2.Graph.BassSerre.Sanity
import Canon.Published2.Graph.Quotient

/-!
# Tests for quotient graphs

* An orbit of edges starts at the orbit of the starts and ends at the orbit of the ends.
* Edge paths go to edge paths of the quotient, and every edge path of the quotient comes from one
  with a given start.
* The quotient by the trivial group is the graph itself.
* The free product `A ∗ B` has a single edge with two ends as the quotient of its tree, and as an
  HNN extension it has a loop.
-/

namespace Published2.Graph.QuotientSanity

open MulAction

variable {V L G : Type*} [Group G] [MulAction G V] [MulAction G L] {Γ : LinkGraph V L}
  (h : ActsWithoutInversions G Γ)

/-- An element and its image under the group lie in one orbit. -/
theorem mk_smul {X : Type*} [MulAction G X] (g : G) (x : X) :
    (Quotient.mk'' (g • x) : orbitRel.Quotient G X) = Quotient.mk'' x :=
  Quotient.sound ⟨g, rfl⟩

/-- The orbits of the trivial group are the elements. -/
theorem bijective_mk (G : Type*) [Group G] [Subsingleton G] (X : Type*) [MulAction G X] :
    Function.Bijective (Quotient.mk'' : X → orbitRel.Quotient G X) :=
  ⟨fun x y hxy => by
    obtain ⟨g, hg⟩ := Quotient.exact hxy
    rw [← hg, Subsingleton.elim g 1]
    exact one_smul G y, Quotient.mk''_surjective⟩

/-- The orbit of an edge ends at the orbit of the end of the edge. -/
theorem target_quotient (e : L) :
    (quotient h).target (Quotient.mk'' e) = Quotient.mk'' (Γ.target e) :=
  rfl

/-- The orbit of an edge starts at the orbit of the start of the edge. -/
theorem source_quotient (e : L) :
    (quotient h).source (Quotient.mk'' e) = Quotient.mk'' (Γ.source e) :=
  rfl

/-- The orbits of the edges of an edge path form an edge path of the quotient graph. -/
theorem isEdgePath_map {x y : V} {p : List L} (hp : IsEdgePath Γ x p y) :
    IsEdgePath (quotient h) (Quotient.mk'' x) (p.map Quotient.mk'') (Quotient.mk'' y) := by
  induction p generalizing x with
  | nil => exact congrArg _ hp
  | cons e p ih => exact ⟨congrArg _ hp.1, ih hp.2⟩

/-- An edge path of the quotient graph is the image of an edge path, which may start at any vertex
of the orbit where it starts. -/
theorem exists_isEdgePath_map {x : V} {c : List (orbitRel.Quotient G L)} {z : orbitRel.Quotient G V}
    (hc : IsEdgePath (quotient h) (Quotient.mk'' x) c z) :
    ∃ p y, IsEdgePath Γ x p y ∧ p.map Quotient.mk'' = c ∧ Quotient.mk'' y = z := by
  induction c generalizing x with
  | nil => exact ⟨[], x, rfl, rfl, hc⟩
  | cons e c ih =>
    obtain ⟨hx, hc⟩ := hc
    obtain ⟨e, rfl⟩ := Quotient.mk''_surjective e
    obtain ⟨g, hg⟩ := Quotient.exact hx
    have hs : Γ.source (g⁻¹ • e) = x := by
      rw [LinkGraph.source, h.reverse_smul, h.target_smul]
      exact inv_smul_eq_iff.2 hg.symm
    have ht : (quotient h).target (Quotient.mk'' e) = Quotient.mk'' (Γ.target (g⁻¹ • e)) := by
      rw [h.target_smul, mk_smul, target_quotient]
    obtain ⟨p, y, hp, rfl, hy⟩ := ih (ht ▸ hc)
    exact ⟨g⁻¹ • e :: p, y, ⟨hs, hp⟩, congrArg (· :: _) (mk_smul g⁻¹ e), hy⟩

/-- The quotient by the trivial group is the graph itself. -/
theorem exists_equiv_of_subsingleton [Subsingleton G] :
    ∃ (v : V ≃ orbitRel.Quotient G V) (l : L ≃ orbitRel.Quotient G L),
      (∀ e, (quotient h).target (l e) = v (Γ.target e)) ∧
      ∀ e, (quotient h).reverse (l e) = l (Γ.reverse e) :=
  ⟨.ofBijective _ (bijective_mk G V), .ofBijective _ (bijective_mk G L), fun _ => rfl, fun _ => rfl⟩

section BassSerre

open BassSerreTree BassSerreTree.Tests Monoid.Coprod
open scoped Monoid.Coprod

variable (A B : Type*) [Group A] [Group B]

/-- The quotient of the tree of a free product `A ∗ B` has one edge, with its two orientations, and
this edge joins two different vertices, which are all vertices. -/
theorem quotient_tree :
    ∃ e, (∀ f, f = e ∨ f = (quotient (actsWithoutInversions_tree A B)).reverse e) ∧
      (quotient (actsWithoutInversions_tree A B)).source e ≠
        (quotient (actsWithoutInversions_tree A B)).target e ∧
      ∀ x, x = (quotient (actsWithoutInversions_tree A B)).source e ∨
        x = (quotient (actsWithoutInversions_tree A B)).target e := by
  refine ⟨Quotient.mk'' (.inl 1), ?_, fun h => ?_, ?_⟩
  · rintro ⟨g | g⟩
    · exact Or.inl (Quotient.sound ⟨g, congrArg Sum.inl (mul_one g)⟩)
    · exact Or.inr (Quotient.sound ⟨g, congrArg Sum.inr (mul_one g)⟩)
  · obtain ⟨g, hg⟩ := Quotient.exact h
    exact Sum.inr_ne_inl hg
  · rintro ⟨x⟩
    obtain ⟨g, hg | hg⟩ := exists_smul_eq x
    · exact Or.inl (Quotient.sound ⟨g, hg⟩)
    · exact Or.inr (Quotient.sound ⟨g, hg⟩)

/-- The quotient of the tree of an HNN extension has one vertex and one edge, with its two
orientations. -/
theorem quotient_hnnTree :
    ∃ e, (∀ f, f = e ∨ f = (quotient (actsWithoutInversions_hnnTree A)).reverse e) ∧
      ∀ x, x = (quotient (actsWithoutInversions_hnnTree A)).target e := by
  refine ⟨Quotient.mk'' (.inl 1), ?_, ?_⟩
  · rintro ⟨g | g⟩
    · exact Or.inl (Quotient.sound ⟨g, congrArg Sum.inl (mul_one g)⟩)
    · exact Or.inr (Quotient.sound ⟨g, congrArg Sum.inr (mul_one g)⟩)
  · rintro ⟨x⟩
    exact Quotient.sound (MulAction.exists_smul_eq (A ∗ Multiplicative ℤ) _ x)

end BassSerre

end Published2.Graph.QuotientSanity
