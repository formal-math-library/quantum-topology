/-
Tests for sublinks of links with integer framings.
-/
import Canon.Published2.FramedSublink
import Canon.Knot.IntFramed.Sanity

/-!
# Tests for sublinks of framed links

* A framed link is a sublink of itself, a sublink of a sublink is a sublink, and the empty framed
  link is a sublink of every framed link.
* The components and the framings are those of the link, so the linking matrix of a sublink is the
  matrix formed by the chosen rows and columns of the linking matrix.
* Renumbering the components gives an isotopic framed link.
* The second component of the Hopf link with framings `1`, `2` is a knot with framing `2`; the same
  knot with framing `1` is no sublink.
* The sublinks of isotopic framed links correspond, up to isotopy.
-/

namespace Published2.IntFramedLink.SublinkSanity

open scoped Manifold

variable {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))} {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [Fact (Knot.IsSphereOrSpace I M)]
  {l m n : ℕ}

/-- Property. A framed link `K` is the sublink of `L` picked out by `f` exactly when the `j`-th
component of `K` is the `f j`-th component of `L`, with the same framing. -/
theorem eq_sublink_iff (K : Knot.IntFramedLink I M m) (L : Knot.IntFramedLink I M n)
    (f : Fin m ↪ Fin n) :
    K = sublink L f ↔
      ∀ j, (∀ t, K.toLink j t = L.toLink (f j) t) ∧ K.framing j = L.framing (f j) := by
  constructor
  · rintro rfl j
    exact ⟨fun t => rfl, rfl⟩
  · intro h
    exact (Knot.IntFramedLink.Sanity.eq_iff _ _).2
      ⟨Knot.Link.ext fun j t => (h j).1 t, funext fun j => (h j).2⟩

/-- Property. A framed link is a sublink of itself. -/
theorem sublink_refl (L : Knot.IntFramedLink I M n) :
    sublink L (Function.Embedding.refl _) = L :=
  ((eq_sublink_iff L L _).2 fun _ => ⟨fun _ => rfl, rfl⟩).symm

/-- Property. A sublink of a sublink is a sublink. -/
theorem sublink_sublink (L : Knot.IntFramedLink I M n) (f : Fin m ↪ Fin n) (g : Fin l ↪ Fin m) :
    sublink (sublink L f) g = sublink L (g.trans f) :=
  ((eq_sublink_iff _ _ _).2 fun _ => ⟨fun _ => rfl, rfl⟩)

/-- Property. The empty framed link is a sublink of every framed link. -/
theorem empty_eq_sublink (K : Knot.IntFramedLink I M 0) (L : Knot.IntFramedLink I M n) :
    K = sublink L ⟨Fin.elim0, fun i => i.elim0⟩ :=
  Knot.IntFramedLink.Sanity.eq_of_zero _ _

/-- Property. A framed link with its components numbered anew is a sublink that is isotopic to the
whole link. -/
theorem isotopic_sublink_perm (L : Knot.IntFramedLink I M n) (σ : Equiv.Perm (Fin n)) :
    L.IsotopicB (sublink L σ.toEmbedding) :=
  Knot.IntFramedLink.Sanity.isotopic_reindex L σ

/-- Property. When two framed links are isotopic, every sublink of the one is isotopic to a sublink of
the other. -/
theorem exists_isotopic_sublink {L : Knot.IntFramedLink I M m} {L' : Knot.IntFramedLink I M n}
    (h : L.IsotopicB L') (f : Fin l ↪ Fin n) :
    ∃ g : Fin l ↪ Fin m, (sublink L g).IsotopicB (sublink L' f) := by
  obtain ⟨e, ε, h₁, h₂⟩ := h
  exact ⟨f.trans e.toEmbedding, Equiv.refl _, fun j => ε (f j), h₁.sublink f, fun j => h₂ (f j)⟩

/-- Property. In the 3-sphere the linking matrix of a sublink consists of the chosen rows and
columns of the linking matrix of the link; the framings are on the diagonal. -/
theorem linkingMatrix_sublink
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (f : Fin m ↪ Fin n) :
    (sublink L f).toLink.linkingMatrix (sublink L f).framing =
      (L.toLink.linkingMatrix L.framing).submatrix f f := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [Knot.Link.linkingMatrix, sublink]
  · have h' : f i ≠ f j := fun h' => h (f.injective h')
    simp [Knot.Link.linkingMatrix, sublink, h, Knot.Link.sphereLinkingNumber_sublink]

/-- Value. The sublink of the Hopf link with the framings `1` and `2` that is formed by the second
component is this component, with its orientation and with the framing `2`. -/
theorem sublink_hopfLink :
    sublink (⟨Knot.hopfLink, ![1, 2]⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2)
        ⟨fun _ : Fin 1 => 1, fun _ _ _ => Subsingleton.elim _ _⟩ =
      ⟨Knot.hopfLink.component 1, fun _ => 2⟩ :=
  ((eq_sublink_iff _ _ _).2 fun _ => ⟨fun _ => rfl, rfl⟩).symm

/-- Non-example. The second component of the Hopf link with the framings `1` and `2` is no sublink
when it is given the framing `1` of the other component. -/
theorem component_ne_sublink_hopfLink (f : Fin 1 ↪ Fin 2) :
    (⟨Knot.hopfLink.component 1, fun _ => 1⟩ :
        Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) ≠
      sublink ⟨Knot.hopfLink, ![1, 2]⟩ f := by
  intro h
  obtain ⟨h1, h2⟩ := (eq_sublink_iff _ _ _).1 h 0
  have h3 : Knot.hopfLink 1 0 = Knot.hopfLink (f 0) 0 := h1 0
  have h4 : (1 : ℤ) = ![1, 2] (f 0) := h2
  rw [← (Knot.hopfLink.injective h3).1] at h4
  norm_num at h4

end Published2.IntFramedLink.SublinkSanity
