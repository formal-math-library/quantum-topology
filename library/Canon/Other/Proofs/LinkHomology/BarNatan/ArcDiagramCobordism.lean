import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.HorizontalGluing

/-!
# Cobordisms in the holes of an arc diagram

The cylinder over an arc diagram, with cobordisms placed in its cylindrical holes, is a cobordism
between the filled diagrams of the sources and of the targets.
-/

namespace Canon.ArcCode

open BarNatan

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} (D : ArcCode k l) {S T : ∀ i, Smoothing (k i)}

/-- An arc diagram applied to cobordisms in its holes: they are glued along the vertical segments
to the curtains over the arcs, beside the cylinders over the closed arcs. This is the value of the
operation on generators, the cobordisms that represent morphisms of `Cob³/l`.



-/
def fillCobordism (f : ∀ i, Cobordism (S i) (T i)) :
    Cobordism (D.fillSmoothing S) (D.fillSmoothing T) where
  components :=
    (amalgamate (D.holePieces S T (fun i => (f i).components) + D.joiningPieces S T)).map
      (ComponentData.comap Sum.inl)
  countP_eq_one := D.countP_fillComponents f
  isSurface _ hp := D.isSurface_fillComponents f hp

theorem fillCobordism_components (f : ∀ i, Cobordism (S i) (T i)) :
    (D.fillCobordism f).components = D.fillComponents S T fun i => (f i).components :=
  rfl

end Canon.ArcCode
