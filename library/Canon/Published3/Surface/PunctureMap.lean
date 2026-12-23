/-
Removing the marked points of a surface: the homomorphism between the mapping class groups.
-/
import Canon.Surface.MappingClassGroup
import Canon.Lemmas.QuantumRep.Thickened

/-!
# From marked points to punctures

Marked points of a surface `S` may be treated in two ways: one keeps them and asks maps and
isotopies to preserve them, or one removes them and studies the punctured surface.  A
diffeomorphism that maps the set `P` of marked points onto itself restricts to the surface
without `P`, and so does an isotopy through such diffeomorphisms.  This gives a homomorphism from
the mapping class group of `(S, P)` to the mapping class group of the punctured surface.

## Main definition

* `Published3.Surface.punctureMap o P`: the homomorphism from `Surface.Mod o P` to the mapping
  class group of the surface punctured at `P`.
-/

open scoped Manifold ContDiff

namespace Published3.Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S)

/-- The restriction to the punctured surface of the diffeomorphisms of `S` that map the set `P`
of marked points onto itself, as a homomorphism of groups. -/
noncomputable def punctureDiffeo : Surface.diffeoGroup o P →*
    Surface.diffeoGroup (o.restrictOpens (QuantumRep.punctured P))
      (∅ : Set (QuantumRep.punctured P)) where
  toFun f := ⟨QuantumRep.puncturedHomeo f f.2.2,
    ⟨⟨QuantumRep.contMDiff_puncturedHomeo _ f.2.2 f.2.1.1.1,
      QuantumRep.contMDiff_puncturedHomeo _ (f⁻¹).2.2 f.2.1.1.2.1,
      QuantumRep.preserves_puncturedHomeo o _ f.2.2 f.2.1.1.1 f.2.1.1.2.2⟩,
      fun x hx => Subtype.ext
        (f.2.1.2 x (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.1 hx))⟩,
    Set.image_empty _⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The homomorphism from the mapping class group of the surface `S` with the marked points `P`
to the mapping class group of the surface punctured at `P`: the class of `f` goes to the class of
the restriction of `f` to the complement of the marked points.

Original citation: Farb, Margalit, A Primer on Mapping Class Groups.
See more: standard notion (Massuyeau, Lectures on mapping class groups, braid groups and formality, Definition
3.11: punctures and marked points)
Convention: the punctured surface is the complement of the closure of `P`, which is the complement of `P` itself when `P` is finite; it has no marked points left. -/
noncomputable def punctureMap : Surface.Mod o P →*
    Surface.Mod (o.restrictOpens (QuantumRep.punctured P)) (∅ : Set (QuantumRep.punctured P)) :=
  QuotientGroup.map _ _ (punctureDiffeo o P) <| by
    rintro f ⟨F, hF, hs, h0, h1⟩
    refine ⟨fun t => punctureDiffeo o P ⟨F t, hF t⟩, fun t => (punctureDiffeo o P ⟨F t, hF t⟩).2,
      ?_, ?_, ?_⟩
    · rw [← ContMDiff.subtypeVal_comp_iff]
      exact hs.comp (contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd))
    · exact Homeomorph.ext fun x => Subtype.ext (DFunLike.congr_fun h0 (x : S))
    · exact Homeomorph.ext fun x => Subtype.ext (DFunLike.congr_fun h1 (x : S))

end Published3.Surface
