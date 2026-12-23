import Canon.Lemmas.Links2.ManifoldSpace.Raise
import Canon.Published2.ManifoldSpace.Loops

/-!
# Structure maps of the spectra of spaces of submanifolds

The spaces of the submanifolds of `ℝ^N`, for growing `N`, form a spectrum: a submanifold of `ℝ^N`
can be placed in `ℝ^(N + 1)` at any height, and it disappears when the height tends to `±∞`. The
affine planes form a part of it, which is a Madsen–Tillmann spectrum. This file has the structure
maps on the loop spaces, whose colimit is the infinite loop space of the spectrum.

## Main definition

* `Published2.ManifoldSpace.structureMap`: the map `Ω^q X_N → Ω^(q + 1) X_(N + 1)`.
-/

open CategoryTheory Set
open scoped unitInterval

universe v

noncomputable section

namespace Published2.ManifoldSpace

variable {Y Y' : Type v} [TopologicalSpace Y] [TopologicalSpace Y'] {N : ℕ}

/-- The **structure map** `Ω^q X_N → Ω^(q + 1) X_(N + 1)` of a spectrum of spaces of submanifolds,
on loop spaces. The space `X_N` consists of the `d`-dimensional submanifolds of `ℝ^N` with a
`ξ`-structure that belong to the set `S`. A family `W` of `q`-fold loops goes to the family whose
member at the point `(t₁, …, t_(q + 1))` of the cube is the manifold `W(t₁, …, t_q) × {x}` in
`ℝ^N × ℝ`, at the height `x` given by the last coordinate, and the empty manifold when this
coordinate is an end of the interval. The map `j` carries the structures along.

See more: schommer-pries-invertible-tft p.51
See more: gmtw-homotopy-type-cobordism p.12
Convention: for S the set of affine planes this is the Madsen–Tillmann spectrum of the sources, for S everything the spectrum of all closed submanifolds. The last coordinate is stretched to the line as in scanning. -/
def structureMap (n : ℕ∞) (d : ℕ) {ξ : Y → Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    {ξ' : Y' → Submodule ℝ (EuclideanSpace ℝ (Fin (N + 1)))} (j : C(Y, Y'))
    (hj : ∀ y, ξ' (j y) = (ξ y).map (EuclideanSpace.stageInclusion N).toLinearMap)
    {S : Set (Set (EuclideanSpace ℝ (Fin N) × Y))}
    {S' : Set (Set (EuclideanSpace ℝ (Fin (N + 1)) × Y'))} (hS : ∅ ∈ S) (hS' : ∅ ∈ S')
    (h : ∀ W ∈ S, ∀ t : Fin 1 → I,
      scanned le_rfl (Prod.map (EuclideanSpace.stageInclusion N) j '' W) t ∈ S') (q : ℕ) :
    loopSpace (subspace n d univ ξ S) (fun _ => hS) q ⟶
      loopSpace (subspace n d univ ξ' S') (fun _ => hS') (q + 1) :=
  Functor.whiskerLeft _
    { app := fun P => ↾fun W =>
        { family := ⟨⟨fun p => scanned le_rfl (Prod.map (EuclideanSpace.stageInclusion N) j ''
              W.family.1.member (p.1, fun i => p.2 i.castSucc)) fun _ : Fin 1 => p.2 (Fin.last q),
              (W.family.1.isStructuredFamily.scanned_image j hj).comp
                (g := fun p : P.unop × (Fin (q + 1) → I) =>
                  ((p.1, fun i : Fin q => p.2 i.castSucc), fun _ => p.2 (Fin.last q)))
                (by fun_prop)⟩, fun p => h _ (W.family.2 _) _⟩
          restrict_boundary := Subtype.ext <| StructuredFamily.ext <| funext fun p => by
            obtain ⟨i, hi⟩ := p.2.2
            refine eq_empty_of_forall_notMem fun z hz => Fin.lastCases (fun hi => hz.1 ⟨0, hi⟩)
              (fun i hi => ?_) i hi
            have h0 : W.family.1.member (p.1, fun i => p.2.1 i.castSucc) = ∅ :=
              congrFun (congrArg (fun W => StructuredFamily.member W.1) W.restrict_boundary)
                (p.1, ⟨_, i, hi⟩)
            simpa [h0] using hz.2 } }

end Published2.ManifoldSpace
