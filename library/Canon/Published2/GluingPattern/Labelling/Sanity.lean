import Canon.Lemmas.Links2.GluingPattern.Labelling
import Canon.Published2.GluingPattern.Labelling
import Canon.Published2.GluingPattern.Stellar

/-!
# Tests for labelled gluing patterns

The two patterns of the 2-3 move have labellings with the vertices of a bipyramid, which agree on
the boundary. The labels determine the pattern. A pattern has no labelling if one of its tetrahedra
is glued to itself or two of them are glued at two faces. The tetrahedra of a labelled pattern form
a pseudomanifold with boundary, and its boundary consists of the boundary triangles.
-/

namespace Published2.GluingPattern.LabellingSanity

private theorem range_injective {τ V : Type*} {v : τ → Fin 4 → V}
    (h : ∀ t t', (∀ c, ∃ c', v t' c' = v t c) → t = t') :
    Function.Injective fun t => Set.range (v t) :=
  fun t t' e => h t t' fun c => e.subset ⟨c, rfl⟩

/-- Example. Two tetrahedra with the common triangle `0, 1, 2` and the apexes `3` and `4`. -/
theorem isLabelling_two : IsLabelling twoBipyramid ![![0, 1, 2, 3], ![0, 1, 2, 4]]
    fun b c => if c = b.2 then b.1.natAdd 3 else c.castLE (by decide) :=
  ⟨range_injective (by decide), by decide +kernel, by decide⟩

/-- Example. Three tetrahedra with the common edge `3, 4` and the same boundary. -/
theorem isLabelling_three : IsLabelling threeBipyramid
    ![![4, 1, 2, 3], ![0, 4, 2, 3], ![0, 1, 4, 3]]
    fun b c => if c = b.2 then b.1.natAdd 3 else c.castLE (by decide) :=
  ⟨range_injective (by decide), by decide +kernel, by decide⟩

variable {τ β V : Type*} {P Q : GluingPattern τ β} {v : τ → Fin 4 → V} {w : β → Fin 3 → V}

/-- Property. The labels determine the gluing pattern. -/
theorem eq_of_isLabelling (hP : IsLabelling P v w) (hQ : IsLabelling Q v w) : P = Q :=
  hP.unique hQ

/-- Non-example. If a tetrahedron is glued to itself, the pattern has no labelling. -/
theorem not_isLabelling_self {t : τ} {a b : Fin 4} (h : P.partner (.inl (t, a)) = .inl (t, b)) :
    ¬ IsLabelling P v w :=
  fun hP => hP.fst_ne h rfl

/-- Non-example. If two tetrahedra are glued at two faces, the pattern has no labelling. -/
theorem not_isLabelling_twice {t t' : τ} {a b a' b' : Fin 4} (hab : a ≠ b)
    (ha : P.partner (.inl (t, a)) = .inl (t', a')) (hb : P.partner (.inl (t, b)) = .inl (t', b')) :
    ¬ IsLabelling P v w :=
  fun hP => hab (hP.eq_of_partner ha hb)

/-- Property. The tetrahedra of a labelled gluing pattern form a pseudomanifold with boundary, and
the triangles of its boundary are the boundary triangles of the pattern. -/
theorem isPseudomanifoldWithBoundary [DecidableEq V] {K : PreAbstractSimplicialComplex V}
    (h : IsLabelling P v w)
    (hK : K = SimplicialComplex.generatedBy (Set.range fun t => Finset.univ.image (v t))) :
    Pseudomanifold.IsPseudomanifoldWithBoundary K 3 ∧ Pseudomanifold.boundary K 3 =
      SimplicialComplex.generatedBy (Set.range fun b => Finset.univ.image (w b)) :=
  hK ▸ ⟨h.isPseudomanifoldWithBoundary, h.boundary_eq⟩

end Published2.GluingPattern.LabellingSanity
