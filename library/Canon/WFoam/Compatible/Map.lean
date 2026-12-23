import Canon.WFoam.Compatible
import Canon.Lemmas.WFoam.SKTG.ToFoamIsotopy

/-!
# The map from knotted trivalent graphs to w-tangled foams

The map `a : sKTG → wTFᵒ` of Bar-Natan and Dancso, *Finite type invariants of w-knotted
objects II*, Section 4.8, on the classes of knotted graphs, and the compatibility of two families
of maps as the commuting square `Zʷ ∘ a = α ∘ Zᵘ`. The map is well defined because isotopic
diagrams of knotted graphs are read as congruent foam diagrams
(`WFoamB.SKTG.cong_toFoam_of_isotopic`).

## Main definitions

* `WFoamB.foamMap`: the map `a`.
* `WFoamB.IsSquareCompatible K Zu Zw`: the square `Zʷ ∘ a = α ∘ Zᵘ` commutes.
-/

namespace WFoamB

/-- The class of foams read off a knotted graph is made of the generators of foams. -/
theorem foamMap.isGen (x : Σ β : sKTGSig.Kind, sKTG.Obj β) :
    IsGenerated ORel ofoamAux (fun g => foamGen (Sum.inl g))
      (Quot.map IsFoamOf.toFoam (fun _ _ h => SKTG.cong_toFoam_of_isotopic h) x.2.1) := by
  obtain ⟨d, hd, hx⟩ := x.2.2.1
  rw [← hx]
  exact SKTG.isGenerated_toFoam hd

/-- **The map `a : sKTG → wTFᵒ`**: a signed knotted trivalent graph, given by any of its diagrams,
goes to the orientable w-tangled foam of the same diagram. The crossings and the edges stay; a
positive vertex whose two edges that are not distinguished point towards it becomes the foam
vertex at which two edges merge, and a negative vertex whose two other edges point away from it
the foam vertex at which an edge splits; for the other directions of the edges the vertex is the
one that the orientation switches make of these.

See more: bar-natan-dancso-w-knotted-ii p.52
Convention: with all edges up, the left of two merging or splitting edges is the outer edge of the foam vertex, as for the right twist V⁻¹RV²¹; isotopic diagrams have congruent foams (proved), so the map is defined on classes. -/
def foamMap (x : Σ β, sKTG.Obj β) : Σ β, wTFo.Obj β :=
  let y : FoamClass ORel ofoamAux :=
    Quot.map IsFoamOf.toFoam (@SKTG.cong_toFoam_of_isotopic) x.2.1
  ⟨⟨_, y, foamMap.isGen x, rfl⟩, y, foamMap.isGen x, rfl⟩

/-- A family `Zʷ` of maps on the orientable w-tangled foams is **compatible** with a family `Zᵘ` on
the signed knotted trivalent graphs when the square `Zʷ ∘ a = α ∘ Zᵘ` commutes: for every knotted
graph `x` and every degree, the value of `Zʷ` on `a(x)` is the image of the value of `Zᵘ` on `x`
under `α : 𝒜ᵘ → 𝒜ˢʷ`, which sends each chord to the sum of its two orientations as an arrow, on
the skeleton read as a skeleton of foams.

See more: bar-natan-dancso-w-knotted-ii p.52
Convention: Zᵘ and Zʷ are any families of maps, in the source homomorphic expansions; α is given on combinations of chord diagrams and sends relations to relations, so it is enough that some combination representing the term of Zᵘ goes to one representing that of Zʷ. -/
def IsSquareCompatible (K : Type*) [Field K]
    (Zu : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m)
    (Zw : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m) : Prop :=
  ∀ (x : Σ β : sKTGSig.Kind, sKTG.Obj β) (m : ℕ), ∃ c : ChordRel.Diag →₀ K,
    ChordSpace.mk K c = (Zu x.1 x.2 m).1 ∧
      ArrowSpace.mk K true (IsCompatible.alphaLin K c) =
        (Zw (foamMap x).1 (foamMap x).2 m).1

end WFoamB
