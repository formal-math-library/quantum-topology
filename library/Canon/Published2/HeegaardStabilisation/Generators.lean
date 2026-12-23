/-
The generators of a stabilisation of a pointed Heegaard diagram.
-/
import Canon.Lemmas.Links2.HeegaardStabilisation.Generators

/-!
# Generators of a stabilisation

The generators of the Floer complex of a Heegaard diagram are the common points of the two tori of
its circles.  Those of a stabilisation are the products `x × {c}` of the old generators with the
point `c` where the two new circles meet.

## Main definitions

* `Published2.HeegaardStabilisation.crossing hf`: the common point of the new circles;
* `Published2.HeegaardStabilisation.generatorEquiv hf`: the bijection `x ↦ x × {c}` of the
  generators.
-/

open Set FloerAnalysis

namespace Published2.HeegaardStabilisation

variable {D : PointedDiagram} {z : Set D.Surface} {D' : PointedDiagram} {z' : Set D'.Surface}
  {p : D.Surface} {f : OpenPartialHomeomorph D.Surface D'.Surface}

/-- The **crossing** of the two new circles of a stabilisation: the only common point of a lower and
an upper circle that does not come from the old surface.

See more: ozsvath-szabo-holomorphic-disks p.91 -/
noncomputable def crossing (hf : IsSumMap D z D' z' p f) : D'.Surface :=
  hf.exists_crossing.choose

/-- The **generators of a stabilisation**: the bijection of the generators of the diagram `D` with
those of its stabilisation `D'` that sends `x` to `x × {c}`, the images of the points of `x` and the
crossing `c` of the two new circles.

See more: ozsvath-szabo-holomorphic-disks p.91 -/
noncomputable def generatorEquiv (hf : IsSumMap D z D' z' p f) : D.Generator ≃ D'.Generator :=
  .ofBijective
    (fun x => ⟨⟨crossing hf ::ₘ (SymmetricProductSpace.points x.1).map f, by
        rw [Multiset.card_cons, Multiset.card_map, SymmetricProductSpace.card_points, hf.d_eq]⟩,
      hf.mem_of_cons hf.exists_crossing.choose_spec x rfl⟩)
    ⟨fun _ _ h => hf.eq_of_cons_eq
        (congrArg (fun x : D'.Generator => SymmetricProductSpace.points x.1) h),
      fun x' => (hf.exists_cons_eq hf.exists_crossing.choose_spec x').imp fun _ h =>
        Subtype.ext (SymmetricProductSpace.ext h.symm)⟩

end Published2.HeegaardStabilisation
