/-
The diffeomorphisms of a surface with marked points, and the permutation of the marked points
that a mapping class induces.
-/
import Canon.Surface.MarkedMappingClassGroup

/-!
# Marked points and mapping classes

Let `S` be an oriented smooth manifold (a surface in the sources) with a set `P` of marked points.

## Main definitions

* `Published2.MarkedPoints.diffeoGroup o P`: the group of the orientation-preserving
  diffeomorphisms of `S` that map `P` onto itself.
* `Published2.MarkedPoints.permutation o hP`: the homomorphism from the mapping class group of `S`
  with the marked points `P` to the group of permutations of `P`.
-/

open scoped Manifold ContDiff

namespace Published2.MarkedPoints

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The group of the diffeomorphisms of an oriented manifold `S` that preserve the orientation and
map the set `P` of marked points onto itself: the marked points may be permuted.  The group
underlies the mapping class group `Surface.MarkedMod o P`.

See more: amm-lie-group-valued p.24
See more: fock-goncharov-moduli-local-systems p.47
See more: fock-goncharov-moduli-local-systems p.16
Convention: stated for an oriented smooth manifold of any dimension and any set of marked points; a diffeomorphism is a homeomorphism that is smooth with smooth inverse, and nothing is asked of it at the boundary. -/
abbrev diffeoGroup (o : Manifold.Orientation I S) (P : Set S) : Subgroup (S ≃ₜ S) :=
  Surface.markedDiffeoGroup o P

variable (o : Manifold.Orientation I S) {P : Set S}

/-- A member of `Surface.markedDiffeoGroup o P` restricts to a permutation of `P`. -/
private def restrict : Surface.markedDiffeoGroup o P →* Equiv.Perm P where
  toFun f := ((f : S ≃ₜ S).toEquiv.image P).trans (Equiv.setCongr f.2.2)
  map_one' := by
    ext x
    rfl
  map_mul' f g := by
    ext x
    rfl

/-- A diffeomorphism isotopic to the identity through diffeomorphisms that map the totally
disconnected set `P` onto itself fixes every point of `P`. -/
private theorem restrict_eq_one (hP : IsTotallyDisconnected P) {g : Surface.markedDiffeoGroup o P}
    (hg : g ∈ Surface.markedIsotopicToOne o P) : restrict o g = 1 := by
  obtain ⟨F, hF, hs, h0, h1⟩ := hg
  ext x
  have hc : Continuous fun t : ℝ => F t x :=
    hs.continuous.comp (Continuous.prodMk continuous_id continuous_const)
  have h := hP (Set.range fun t : ℝ => F t x) (by
    rintro _ ⟨t, rfl⟩
    have h2 : F t '' P = P := (hF t).2
    exact h2.subset (Set.mem_image_of_mem _ x.2)) (isPreconnected_range hc) ⟨0, rfl⟩ ⟨1, rfl⟩
  change F 0 x = F 1 x at h
  rw [h0, h1] at h
  exact h

/-- The homomorphism from the mapping class group of an oriented manifold `S` with the marked
points `P` to the symmetric group on `P`: the class of a diffeomorphism `f` acts on the marked
points by `x ↦ f x`.  Its kernel is the pure mapping class group.

See more: alekseev-schomerus-representation-theory-chern p.39
Convention: the punctures of the source are marked points; their set `P` is totally disconnected, for instance finite, so that an isotopy cannot move a marked point. -/
def permutation (hP : IsTotallyDisconnected P) : Surface.MarkedMod o P →* Equiv.Perm P :=
  QuotientGroup.lift (Surface.markedIsotopicToOne o P) (restrict o) fun _ => restrict_eq_one o hP

end Published2.MarkedPoints
