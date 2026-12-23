import Canon.Skein.Teichmuller.Higher.Coordinates

namespace WideningProbe.GluedCorners
open TrivalentRibbonGraph

/-- The once-punctured torus: two vertices, the half-edge `(v, i)` paired with `(1 - v, i)`; three
inner edges, no legs, one face. -/
abbrev torusGraph : TrivalentRibbonGraph where
  Vertex := Fin 2
  pair p := (1 - p.1, p.2)
  pair_involutive _ := Prod.ext (sub_sub_cancel _ _) rfl

/-- The instance: at the inner edge `(0, 0)` of the once-punctured torus the two vertices of `Q_E`
opposite the edge are glued: the face path from the corner `(0, 1)` reaches the corner `(1, 1)` in
three steps, each across an inner edge. -/
theorem torusGraph_oppositeCornersGlued :
    torusGraph.OppositeCornersGlued ((0 : Fin 2), (0 : Fin 3)) :=
  ⟨by decide, _, _, Or.inl ⟨rfl, rfl⟩, 3, by decide, fun k hk => by
    interval_cases k <;> decide⟩

/-- The dropped assumption fails here: the once-punctured torus has a single face (every corner
lies on the face path of every other), so the surface has one hole. An edge of an eye asks for
two holes, since an eye separates the surface into two domains each containing a hole (the
source, §3.8, proof of Lemma 1.3). The eye is not in the library: this statement negates that
necessary condition of the source's assumption, not a formalised notion of an eye. -/
theorem torusGraph_one_face :
    ∀ c c' : torusGraph.Vertex × Fin 3, ∃ n, n < 6 ∧ torusGraph.faceSucc^[n] c = c' := by
  decide

end WideningProbe.GluedCorners
