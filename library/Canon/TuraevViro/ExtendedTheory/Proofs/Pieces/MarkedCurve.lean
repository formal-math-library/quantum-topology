/-
Triangulated closed curves with one marked vertex on each component.
-/
import Canon.Bordism.Bend
import Canon.DefectTQFT.Orbifold.Proofs.Family.Extension
import Canon.DefectTQFT.Orbifold.Proofs.Family.Sum
import Canon.Lemmas.BordismPresentation.Surfaces.Words
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.SumSurface
import Canon.Lemmas.Triangulation.SimplexBoundaryChain
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Existence

/-!
# Marked curves

A marked curve is a closed oriented curve with a triangulation of class `C¹`, one label for each
component and a marked vertex on it.  Marked curves add and can be reversed, so every binary word
in the circle has one, whose labels are the letters from left to right.

## Main definitions

* `ShortProofs.TuraevViroExtended.Pieces.MarkedCurve`: the curves.
* `MarkedCurve.sum`, `MarkedCurve.reverse`: sums and reversal.
* `markedEmpty`, `wordCurve`: the curves of binary words over a marked circle.
-/

open Set Function Relation CategoryTheory BordismB DefectTQFT TuraevViro
open AbstractSimplicialComplex
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

/-- A triangulation of class `C¹` of a closed oriented curve, labels that tell its components apart
and a marked vertex on each of them. -/
structure MarkedCurve (M : BordismB.ClosedOrientedManifold 1) where
  /-- The triangulation. -/
  triangulation : TriangulationB M.carrier
  isOfClass : triangulation.IsOfClass (𝓡 1) 1
  /-- The labels of the components. -/
  Letter : Type
  [fintype : Fintype Letter]
  /-- The marked point of a component. -/
  point : Letter → M.carrier
  /-- The vertex at the marked point. -/
  mark : Letter → Fin triangulation.numVertices
  simplex_mark : ∀ j, triangulation.simplex {mark j} = {point j}
  /-- The component of a vertex. -/
  letter : Fin triangulation.numVertices → Letter
  letter_mark : ∀ j, letter (mark j) = j
  letter_eq : ∀ u x, {u, x} ∈ triangulation.faces → letter u = letter x
  connected : ∀ u x, letter u = letter x →
    ReflTransGen (fun a b => {a, b} ∈ triangulation.faces) u x

instance {M : BordismB.ClosedOrientedManifold 1} (A : MarkedCurve M) : Fintype A.Letter := A.fintype

/-- The disjoint union of two triangulations is a union of them. -/
theorem isSumTriangulation_sum {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (T : TriangulationB X) (T' : TriangulationB Y) :
    ShortProofs.TuraevViro.IsSumTriangulation (T.sum T') T T' (Homeomorph.refl (X ⊕ Y))
      inlV inrV where
  strictMono_left := strictMono_inlV
  strictMono_right := strictMono_inrV
  ne := inlV_ne_inrV
  cover v := exists_inlV_or_inrV v
  faces_iff _ := mem_sum_faces
  point_left x hx hy := sum_apply_inlV ⟨_, hx⟩ ⟨_, hy⟩ fun v => by
    show (stdSimplex.map inlV x : Fin (T.sum T').numVertices → ℝ) (inlV v) = x v
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_eq_single v
      (fun w hw hne => absurd (strictMono_inlV.injective (Finset.mem_filter.1 hw).2) hne) (by simp)]
  point_right x hx hy := sum_apply_inrV ⟨_, hx⟩ ⟨_, hy⟩ fun v => by
    show (stdSimplex.map inrV x : Fin (T.sum T').numVertices → ℝ) (inrV v) = x v
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_eq_single v
      (fun w hw hne => absurd (strictMono_inrV.injective (Finset.mem_filter.1 hw).2) hne) (by simp)]

namespace MarkedCurve

variable {M N : BordismB.ClosedOrientedManifold 1}

/-- The same curve with the opposite orientation. -/
def reverse (A : MarkedCurve M) : MarkedCurve M.reverse where
  triangulation := A.triangulation
  isOfClass := A.isOfClass
  Letter := A.Letter
  fintype := A.fintype
  point := A.point
  mark := A.mark
  simplex_mark := A.simplex_mark
  letter := A.letter
  letter_mark := A.letter_mark
  letter_eq := A.letter_eq
  connected := A.connected

/-- The disjoint union of two marked curves, the vertices of the first before those of the
second. -/
def sum (A : MarkedCurve M) (B : MarkedCurve N) : MarkedCurve (M.sum N) where
  triangulation := A.triangulation.sum B.triangulation
  isOfClass := isOfClass_sum A.isOfClass B.isOfClass
  Letter := A.Letter ⊕ B.Letter
  fintype := @instFintypeSum _ _ A.fintype B.fintype
  point := Sum.map A.point B.point
  mark := Sum.elim (fun j => inlV (A.mark j)) fun j => inrV (B.mark j)
  simplex_mark := by
    rintro (j | j)
    · exact (isSumTriangulation_sum _ _).simplex_left_singleton (A.mark j) (A.simplex_mark j)
    · exact (isSumTriangulation_sum _ _).simplex_right_singleton (B.mark j) (B.simplex_mark j)
  letter := sumCasesV (fun v => Sum.inl (A.letter v)) fun v => Sum.inr (B.letter v)
  letter_mark := by rintro (j | j) <;> simp [A.letter_mark, B.letter_mark]
  letter_eq u x h := by
    rcases exists_inlV_or_inrV u with ⟨u, rfl⟩ | ⟨u, rfl⟩ <;>
      rcases exists_inlV_or_inrV x with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
      simp only [sumCasesV_inlV, sumCasesV_inrV]
    · exact congrArg Sum.inl (A.letter_eq u x
        (image_inlV_mem.1 (by simpa [Finset.image_insert] using h)))
    · exact absurd (by simp) (inrV_notMem_of_inlV_mem h (a := u) (b := x) (by simp))
    · exact absurd (by simp) (inrV_notMem_of_inlV_mem h (a := x) (b := u) (by simp))
    · exact congrArg Sum.inr (B.letter_eq u x
        (image_inrV_mem.1 (by simpa [Finset.image_insert] using h)))
  connected u x h := by
    rcases exists_inlV_or_inrV u with ⟨u, rfl⟩ | ⟨u, rfl⟩ <;>
      rcases exists_inlV_or_inrV x with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
      simp only [sumCasesV_inlV, sumCasesV_inrV, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
    · exact (A.connected u x h).lift inlV fun a b hab => by
        simpa [Finset.image_insert] using image_inlV_mem (T₂ := B.triangulation).2 hab
    · exact (B.connected u x h).lift inrV fun a b hab => by
        simpa [Finset.image_insert] using image_inrV_mem (T₁ := A.triangulation).2 hab

end MarkedCurve

/-- The circle has a triangulation of class `C¹` with a vertex at `1`. -/
theorem nonempty_markedCircle :
    ∃ A : MarkedCurve circle, Nonempty (A.Letter ≃ PUnit.{1}) ∧ ∀ j, A.point j = (1 : Circle) := by
  classical
  obtain ⟨Tb, v, hv⟩ := Surfaces.exists_triangulation_circle
  obtain ⟨h, eb, hSb, heb, hC1⟩ := Surfaces.exists_straightening Surfaces.hasRegularArcs_circle Tb
  have hvert : eb.symm (Tb.complex.vertex v) = Tb.complex.vertex v := by
    refine eb.symm_apply_eq.2 (Subtype.ext ?_)
    rw [heb, hSb.map_eq_self (s := {v})
      (by rw [coe_vertex]; exact single_mem_closedFace (Finset.mem_singleton_self v))
      fun p hp h₁ h₂ => hSb.ne p hp (by rw [Finset.mem_singleton.1 h₁, Finset.mem_singleton.1 h₂])]
  let T : TriangulationB circle.carrier := Surfaces.reparametrise Tb eb.symm
  have hpt : T.simplex {v} = {(1 : Circle)} := by
    ext z
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, rfl⟩
      have : y = Tb.complex.vertex v := Subtype.ext (funext fun w => by
        rw [vertex_apply]
        split_ifs with hw
        · subst hw
          have h1 := hy.1.2
          rwa [Fintype.sum_eq_single w fun i hi => hy.2 i (by simpa using hi)] at h1
        · exact hy.2 w (by simpa using hw))
      subst this
      exact (congrArg Tb.toHomeomorph hvert).trans hv
    · rintro rfl
      exact ⟨Tb.complex.vertex v, by
        rw [mem_preimage, coe_vertex]; exact single_mem_closedFace (Finset.mem_singleton_self v),
        (congrArg Tb.toHomeomorph hvert).trans hv⟩
  exact ⟨{
    triangulation := T
    isOfClass := hC1
    Letter := PUnit.{1}
    fintype := inferInstance
    point := fun _ => (1 : Circle)
    mark := fun _ => v
    simplex_mark := fun _ => hpt
    letter := fun _ => PUnit.unit.{1}
    letter_mark := fun _ => rfl
    letter_eq := fun _ _ _ => rfl
    connected := fun u x _ => Surfaces.reflTransGen_of_colour_eq (c := fun _ => PUnit.unit.{1}) T
      (fun _ => by
        have : _root_.IsPreconnected (univ : Set Circle) := by
          rw [← Circle.exp_surjective.range_eq, ← image_univ]
          exact isPreconnected_univ.image _ Circle.exp.continuous.continuousOn
        exact (congrArg _root_.IsPreconnected (Set.eq_univ_of_forall fun _ => rfl).symm).mp this)
      rfl }, ⟨Equiv.refl _⟩, fun _ => rfl⟩

/-- The empty curve, without labels. -/
def markedEmpty : MarkedCurve (BordismB.ClosedOrientedManifold.empty 1) where
  triangulation := TriangulationB.ofIsEmpty _
  isOfClass := ⟨le_rfl, fun _ hs => absurd hs (notMem_empty _)⟩
  Letter := PEmpty
  fintype := inferInstance
  point := PEmpty.elim
  mark := PEmpty.elim
  simplex_mark j := j.elim
  letter v := v.elim0
  letter_mark j := j.elim
  letter_eq u := u.elim0
  connected u := u.elim0

/-- The marked curve of a binary word in the circle over a marked circle `A₀`, its labels the
letters from left to right. -/
def wordCurve (A₀ : MarkedCurve circle) : ∀ w : FreeMonoidalCategory PUnit.{1},
    MarkedCurve (BordismPresentation.Surfaces.circles w)
  | .of _ => A₀
  | .unit => markedEmpty
  | .tensor a b => (wordCurve A₀ a).sum (wordCurve A₀ b)

end ShortProofs.TuraevViroExtended.Pieces

end
