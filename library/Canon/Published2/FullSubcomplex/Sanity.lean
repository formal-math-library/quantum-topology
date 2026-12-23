/-
Tests for full subcomplexes.
-/
import Canon.Lemmas.Links2.OrderedComplex
import Canon.Published2.FullSubcomplex
import Canon.Published2.SimplicialRealization

/-!
# Tests for full subcomplexes

The simplices of the full subcomplex are the simplices of the complex with vertices in the given
set, and a map to it is simplicial exactly when it is so as a map to the whole complex.  Its
geometric realisation consists of the points whose weights vanish at all other vertices.  In a
square the full subcomplex on two opposite corners has no edge.
-/

namespace Published2.FullSubcomplex.Sanity

variable {U V W : Type*}

/-- The images of the simplices of the full subcomplex are the simplices of `K` all of whose
vertices are of the form `f v`. -/
theorem image_faces (K : OrderedSimplicialComplex W) (f : V ↪ W) :
    Finset.map f '' (fullSubcomplex K f).faces = {t | t ∈ K.faces ∧ (t : Set W) ⊆ Set.range f} := by
  ext t
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨hs, by simp⟩
  · rintro ⟨ht, h⟩
    have e : (t.preimage f f.injective.injOn).map f = t := by
      ext w
      rw [Finset.mem_map]
      refine ⟨?_, fun hw => ?_⟩
      · rintro ⟨v, hv, rfl⟩
        exact Finset.mem_preimage.1 hv
      · obtain ⟨v, rfl⟩ := h hw
        exact ⟨v, Finset.mem_preimage.2 hw, rfl⟩
    exact ⟨_, show _ ∈ K.faces from e.symm ▸ ht, e⟩

/-- An ordered complex is determined by its simplices and the relation that orders them. -/
theorem eq_of_faces_eq {K L : OrderedSimplicialComplex V} (h : K.faces = L.faces)
    (h' : ∀ v w, K.lt v w ↔ L.lt v w) : K = L := by
  obtain ⟨K, r, _, _, _, _⟩ := K
  obtain ⟨L, s, _, _, _, _⟩ := L
  obtain rfl : K = L := PreAbstractSimplicialComplex.ext h
  obtain rfl : r = s := funext fun v => funext fun w => propext (h' v w)
  rfl

/-- The full subcomplex on all vertices is the whole complex. -/
theorem fullSubcomplex_refl (K : OrderedSimplicialComplex W) :
    fullSubcomplex K (Function.Embedding.refl W) = K :=
  eq_of_faces_eq (Set.ext fun s => by simp [fullSubcomplex]) fun _ _ => Iff.rfl

/-- The full subcomplex on some of the vertices of a full subcomplex is a full subcomplex. -/
theorem fullSubcomplex_fullSubcomplex (K : OrderedSimplicialComplex W) (f : V ↪ W) (g : U ↪ V) :
    fullSubcomplex (fullSubcomplex K f) g = fullSubcomplex K (g.trans f) :=
  eq_of_faces_eq (Set.ext fun s => by simp [fullSubcomplex, Finset.map_map]) fun _ _ => Iff.rfl

/-- A map to the full subcomplex is simplicial exactly when it is so as a map to `K`. -/
theorem isSimplicialMap_iff [DecidableEq V] [DecidableEq W] (L : OrderedSimplicialComplex U)
    (K : OrderedSimplicialComplex W) (f : V ↪ W) (g : U → V) :
    L.IsSimplicialMap (fullSubcomplex K f) g ↔ L.IsSimplicialMap K (f ∘ g) := by
  refine and_congr (forall₂_congr fun s _ => ?_) (forall₃_congr fun v w _ => ?_)
  · change (s.image g).map f ∈ K.faces ↔ _
    rw [Finset.map_eq_image, Finset.image_image]
  · exact or_congr f.injective.eq_iff.symm Iff.rfl

/-- The inclusion of the full subcomplex. -/
theorem isCombinatorial [DecidableEq W] (K : OrderedSimplicialComplex W) (f : V ↪ W) :
    (fullSubcomplex K f).IsCombinatorial K.toPreAbstractSimplicialComplex f := fun s hs => by
  rw [← Finset.map_eq_image]
  exact hs

/-- The geometric realisation of the inclusion is injective, and its image consists of the points
whose weights vanish at all vertices that are not of the form `f v`. -/
theorem range_map [DecidableEq W] (K : OrderedSimplicialComplex W) (f : V ↪ W) :
    Function.Injective (SimplicialRealization.map f (isCombinatorial K f)) ∧
      Set.range (SimplicialRealization.map f (isCombinatorial K f)) =
        {x | ∀ w, x.1.weights w ≠ 0 → w ∈ Set.range f} := by
  refine ⟨fun x y h => Subtype.ext (Convexity.StdSimplex.ext ?_), Set.ext fun x => ⟨?_, ?_⟩⟩
  · exact Finsupp.mapDomain_injective f.injective (congrArg (fun x => x.1.weights) h)
  · rintro ⟨x, rfl⟩ w hw
    by_contra h
    exact hw (Finsupp.mapDomain_of_notMem_range _ _ h)
  · intro hx
    let y := x.1.weights.comapDomain f f.injective.injOn
    have hy : y.mapDomain f = x.1.weights :=
      Finsupp.mapDomain_comapDomain f f.injective _ fun w hw => hx w (Finsupp.mem_support_iff.1 hw)
    have hmem : y.support.map f ∈ K.faces := by
      rw [Finset.map_eq_image, ← Finsupp.mapDomain_support_of_injective f.injective, hy]
      exact x.2
    refine ⟨⟨⟨y, fun v => x.1.nonneg (f v), ?_⟩, hmem⟩, Subtype.ext (Convexity.StdSimplex.ext hy)⟩
    rw [← x.1.total, ← hy, Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl]

/-- In the square with the corners `0`, `1`, `2`, `3` the full subcomplex on two opposite corners
consists of two points. -/
theorem faces_square {K : OrderedSimplicialComplex (ZMod 4)}
    (hK : K.faces = {s | ∃ i, s = {i} ∨ s = {i, i + 1}}) (f : Fin 2 ↪ ZMod 4) (h₀ : f 0 = 0)
    (h₁ : f 1 = 2) : (fullSubcomplex K f).faces = {{0}, {1}} := by
  obtain rfl : f = ⟨![0, 2], by decide⟩ := by
    ext i
    fin_cases i
    exacts [h₀, h₁]
  ext s
  change s.map _ ∈ K.faces ↔ s = {0} ∨ s = {1}
  rw [hK]
  revert s
  decide

end Published2.FullSubcomplex.Sanity
