import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Supported.Agrees
import Canon.Other.Proofs.LinkHomology.BarNatan.TangleCobordismMaps

/-!
# Morphisms from the canopoly of cobordisms between tangle diagrams

Cobordisms between tangle diagrams up to isotopy form a canopoly: they are stacked in time and
inserted into planar pictures. A morphism to formal complexes up to homotopy and sign gives every
cobordism a class of chain maps that respects both; Bar-Natan's extends the maps of movies.

## Main definitions

* `Canon.TangleCobordism.IsCanopolyMorphism`: such a morphism;
* `Canon.TangleCobordism.RestrictsToMovieMaps`: its values at link diagrams are the maps of movies.
-/

noncomputable section

open CategoryTheory Set

namespace Canon.TangleCobordism

open BarNatan LinkHomology

/-- Chain maps that are one morphism up to homotopy and sign. -/
abbrev SameClass {b : ℕ} {W W' : DrawnTangle b} (f g : W.MapTo W') : Prop :=
  Nonempty (Homotopy f g) ∨ Nonempty (Homotopy f (-g))

/-- A morphism of canopolies from cobordisms between tangle diagrams up to isotopy to formal
complexes up to homotopy and sign, on objects the bracket: identities go to identities, the class
at a cobordism depends only on the isotopy class of its part over the disc, composites go to
composites, and cobordisms inserted into a bigger picture to the planar arc diagram applied to
their maps.


-/
structure IsCanopolyMorphism
    (K : ∀ ⦃X Y : DrawnDiagram⦄ ⦃c : ℝ × ℝ⦄ ⦃r : ℝ⦄ ⦃b : ℕ⦄ ⦃W W' : DrawnTangle b⦄,
    TangleCobordism X Y c r W W' → (W.code.bracket ℤ W.isPlanar ⟶ W'.code.bracket ℤ W'.isPlanar)) :
    Prop where
  product : ∀ {X : DrawnDiagram} {c : ℝ × ℝ} {r : ℝ} {b : ℕ} {W : DrawnTangle b}
    (hW : W.IsOver X.link c r), SameClass (K (product X W hW)) (𝟙 _)
  isotopic : ∀ {X₀ Y₀ X Y : DrawnDiagram} {c : ℝ × ℝ} {r : ℝ} {b : ℕ} {W W' : DrawnTangle b}
    (C₀ : TangleCobordism X₀ Y₀ c r W W') (C C' : TangleCobordism X Y c r W W'),
    C₀.toLinkCobordism.AgreesOver C.toLinkCobordism c r → C.IsIsotopic C' →
    SameClass (K C₀) (K C')
  stack : ∀ {X Y Y' : DrawnDiagram} {c : ℝ × ℝ} {r : ℝ} {b : ℕ} {W W' W'' : DrawnTangle b}
    (C : TangleCobordism X Y c r W W') (C' : TangleCobordism Y Y' c r W' W''),
    SameClass (K (C.stack C')) (K C ≫ K C')
  insertion : ∀ {X Y : DrawnDiagram} {c c' : ℝ × ℝ} {r r' : ℝ} {b l : ℕ} {W W' : DrawnTangle b}
    {Z Z' : DrawnTangle l} (C : TangleCobordism X Y c r W W')
    (I : DrawnTangle.Insertion X Y c c' r r' W W' Z Z'),
    SameClass (K (C.widen I)) (I.map (K C))

/-- An assignment extends the functor `Kh` of link diagrams to which the maps of movies descend:
at cobordisms between link diagrams its values are the maps of their movies in `Kob/±h` of no ends.


-/
def RestrictsToMovieMaps
    (K : ∀ ⦃X Y : DrawnDiagram⦄ ⦃c : ℝ × ℝ⦄ ⦃r : ℝ⦄ ⦃b : ℕ⦄ ⦃W W' : DrawnTangle b⦄,
    TangleCobordism X Y c r W W' → (W.code.bracket ℤ W.isPlanar ⟶ W'.code.bracket ℤ W'.isPlanar)) :
    Prop :=
  ∀ {X Y : DrawnDiagram} {c : ℝ × ℝ} {r : ℝ} (C : TangleCobordism X Y c r X.asTangle Y.asTangle),
    (∀ i s, X.link.shadow i s ∈ openRoundDisc c r) →
    ∀ (T : LinkCobordism X.link Y.link), C.toLinkCobordism.IsIsotopicRelBoundary T →
      ∀ (J : X.MovieBetween Y T) (φ : _), J.IsFormalMovieMap ℤ X.drawing.isPlanar_ofLinkDiagram
          Y.drawing.isPlanar_ofLinkDiagram φ →
        (toKobUpToSign ℤ).map (K C) = (toKobUpToSign ℤ).map φ

end Canon.TangleCobordism

end
