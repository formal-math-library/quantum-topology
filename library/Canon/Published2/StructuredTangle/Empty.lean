import Canon.Published2.StructuredTangle.Space
import Canon.Tangle.Higher.Empty

/-!
# Empty tangles with a tangential structure

The empty set has exactly one structure, whatever the structure is.  So every family of intervals
carries one empty tangle, and these are the base point of the space of tangles with a structure.

## Main definitions

* `Published2.StructuredTangle.Simplex.empty θ I`: the empty tangle with the intervals `I`.
* `Published2.StructuredTangle.empty θ`: the inclusion of the empty tangles.
-/

open CategoryTheory HigherBord HigherTangle

namespace Published2.StructuredTangle

variable {r e n : ℕ} {P : Type} [TopologicalSpace P]
  (θ : C(P, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)))))

/-- The **empty tangle** with the intervals `I` over the extended `l`-simplex, with its only
`(P, θ)`-structure.

See more: ayala-francis-cobordism-hypothesis p.22
See more: lurie-classification-tft-cobordism-hypothesis p.109
Convention: the first source has the framed tangles, the second allows any structure; as every tangle, the empty one carries its intervals. -/
noncomputable def Simplex.empty {l : ℕ} {k : Fin (e + n) → ℕ}
    (I : ∀ i : Fin (e + n), IntSimplex (k i) l) : Simplex θ k l where
  toPBordSimplex := (TangSimplex.empty r I).toPBordSimplex
  struct _ :=
    { isSubmanifold _ h := h.elim
      lift := ⟨fun x => x.2.elim, continuous_of_const fun x => x.2.elim⟩
      lift_gauss x := x.2.elim }
  continuous_struct := continuous_of_const fun p => p.2.elim

/-- The **inclusion of the empty tangles** into the space of tangles with a `(P, θ)`-structure: the
map of `(e+n)`-uple simplicial spaces that sends a family of intervals to the empty tangle with
these intervals.  It is the base point of this space, for the levels of the space of intervals are
weakly contractible.

See more: ayala-francis-cobordism-hypothesis p.22
See more: lurie-classification-tft-cobordism-hypothesis p.109
Convention: the first source has the framed tangles, the second allows any structure; the base point is a map from the space of families of intervals, as for the framed tangles of the library. -/
noncomputable def empty : IntN (e + n) ⟶ space θ where
  app K :=
    { app L := TypeCat.ofHom fun I => Simplex.empty θ I
      naturality L L' f := by
        ext I : 3
        exact Simplex.ext_lift (PBordSimplex.ext rfl rfl) fun _ _ hv => hv.elim }
  naturality K K' g := by
    ext L I : 4
    exact Simplex.ext_lift (PBordSimplex.ext rfl (Set.empty_inter _).symm) fun _ _ hv => hv.elim

end Published2.StructuredTangle
