/-
Tests for the generators of a stabilisation.
-/
import Canon.FloerAnalysis.Naturality.Stabilisation
import Canon.Published2.HeegaardStabilisation.Generators
import Canon.Published2.HeegaardStabilisation.Sanity

/-!
# Tests for the generators of a stabilisation

* The crossing is the common point of any lower and any upper circle that meet off the old surface;
  for the torus as a stabilisation of the sphere it is the common point of the two coordinate
  circles.
* For an ordered tuple the bijection is the one of the library's `FloerAnalysis.joinTuple`, which
  describes the generators of stretched stabilisations; here numberings of the points do not matter.
* The points of a generator that come from the old surface are those of the old generator, and the
  crossing is the only other point.
-/

namespace Published2.HeegaardStabilisation.GeneratorsSanity

open Set FloerAnalysis HeegaardFloer

open SymmetricProductSpace (points)

variable {D : PointedDiagram} {z : Set D.Surface} {D' : PointedDiagram} {z' : Set D'.Surface}
  {p : D.Surface} {f : OpenPartialHomeomorph D.Surface D'.Surface} (hf : IsSumMap D z D' z' p f)

/-- The crossing is on the new circles. -/
theorem eq_crossing {a b : Fin D'.d} {c : D'.Surface} (ha : c ∈ range (D'.lower a))
    (hb : c ∈ range (D'.upper b)) (hc : c ∉ f.target) : c = crossing hf :=
  hf.exists_crossing.choose_spec.subset ⟨⟨mem_iUnion.2 ⟨a, ha⟩, mem_iUnion.2 ⟨b, hb⟩⟩, hc⟩

/-- The crossing does not come from the old surface. -/
theorem crossing_notMem : crossing hf ∉ f.target :=
  (hf.exists_crossing.choose_spec.symm.subset rfl).2

/-- For an ordered tuple the bijection adds the crossing, at any place. -/
theorem generatorEquiv_mk (q : Fin D.d → D.Surface) (x : D.Generator)
    (hq : SymmetricProductSpace.mk q = x.1) (σ : Fin D'.d ≃ Option (Fin D.d)) :
    (generatorEquiv hf x).1 = SymmetricProductSpace.mk (joinTuple f id σ (q, crossing hf)) := by
  refine SymmetricProductSpace.ext ?_
  change crossing hf ::ₘ (points x.1).map f = _
  let g (o : Option (Fin D.d)) : D'.Surface := o.elim (crossing hf) (f ∘ q)
  have h : (Finset.univ.val : Multiset (Fin D'.d)).map (g ∘ σ) =
      crossing hf ::ₘ ((Finset.univ.val : Multiset (Fin D.d)).map q).map f := by
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv, univ_option, Finset.insertNone]
    simp [g, Function.comp_def]
  rw [← hq, SymmetricProductSpace.points_mk, SymmetricProductSpace.points_mk, ← Fin.univ_val_map,
    ← Fin.univ_val_map, ← h]
  rfl

/-- The points of the new generator. -/
theorem mem_generatorEquiv (x : D.Generator) {u : D'.Surface} :
    u ∈ points (generatorEquiv hf x).1 ↔ u = crossing hf ∨ ∃ v ∈ points x.1, f v = u :=
  Multiset.mem_cons.trans (or_congr Iff.rfl Multiset.mem_map)

/-- The points of the old generator are the points of the new one that come from the old surface. -/
theorem mem_iff_of_mem_source (x : D.Generator) {v : D.Surface} (hv : v ∈ f.source) :
    f v ∈ points (generatorEquiv hf x).1 ↔ v ∈ points x.1 := by
  rw [mem_generatorEquiv]
  constructor
  · rintro (h | ⟨u, hu, huv⟩)
    · exact absurd (h ▸ f.map_source hv) (crossing_notMem hf)
    · obtain ⟨q, hq, hqx⟩ := x.2.1
      obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 (hqx ▸ hu)
      exact f.injOn (hf.lower_subset k (hq k)) hv huv ▸ hu
  · exact fun h => .inr ⟨v, h, rfl⟩

/-- **Example.** The sphere with two circles, stabilised at `∞`: the crossing is the common point of
the two coordinate circles of the torus. -/
theorem crossing_sphere
    (hf : IsSumMap StabilisedSphere.baseDiagram ∅ StabilisedSphere.stabilisedDiagram ∅ OnePoint.infty
      StabilisedSphere.sumMap) :
    crossing hf = AngleTorus.mk (Circle.exp Real.pi) (Circle.exp Real.pi) := by
  have h := StabilisedSphere.range_firstCircle_inter.symm.subset rfl
  have hc : AngleTorus.mk (Circle.exp Real.pi) (Circle.exp Real.pi) ∉ StabilisedSphere.sumMap.target :=
    fun hc => hc (.inl h.1)
  exact (eq_crossing (a := (1 : Fin 2)) (b := (1 : Fin 2)) _ h.1 h.2 hc).symm

/-- The stabilised sphere has as many generators as the sphere. -/
theorem card_sphere : Nat.card StabilisedSphere.stabilisedDiagram.Generator =
    Nat.card StabilisedSphere.baseDiagram.Generator :=
  (Nat.card_congr (generatorEquiv
    (image_empty StabilisedSphere.sumMap ▸ Sanity.isSumMap_sphere (notMem_empty _)))).symm

end Published2.HeegaardStabilisation.GeneratorsSanity
