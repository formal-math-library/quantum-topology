/-
Cut systems of a surface and the moves of Hatcher and Thurston.
-/
import Canon.Surface.Basic
import Canon.Surface.CurveClass
import Mathlib.Data.Set.Card
import Mathlib.Topology.Connected.Basic

/-!
# Cut systems

A cut system of a closed surface of genus `g` is a set of `g` disjoint curves, up to isotopy,
that do not disconnect the surface; cutting along them leaves a sphere with `2 g` holes.
Two cut systems differ by a simple move when one curve is replaced by a curve crossing it once.
Three, four or five simple moves that close up in certain ways make triangles, squares and
pentagons.  `Canon/Surface/CutSystem/MoveGraph.lean` makes complexes of all this.

## Main definitions

* `Surface.CutSystem X g`: the cut systems.
* `Surface.CutSystem.IsSimpleMove`: the simple moves.
* `Surface.CutSystem.IsTriangle`, `Surface.CutSystem.IsSquare`, `Surface.CutSystem.IsPentagon`:
  the three kinds of closed edge paths.
* `Surface.CutSystem.map`: the image of a cut system under a homeomorphism.
-/

open Function

namespace Surface

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {g : ℕ}

/-- A *cut system* of a closed connected orientable surface of genus `g`, as defined by Hatcher
and Thurston: `g` isotopy classes of simple closed curves, without order, having pairwise
disjoint representatives whose complement is connected.  Cutting along the representatives thus
leaves a sphere with `2 g` holes.  These are the minimal cut systems among the families of cuts
whose pieces have genus zero.  A space that is no such surface has no cut systems.

See more: standard textbooks
See more: A. Hatcher and W. Thurston, A presentation for the mapping class group of a closed orientable surface, Topology 19 (1980), 221-237, §1
See more: bakalov-kirillov-lego-teichmuller-game p.25
Convention: cut systems in the sense of Hatcher and Thurston, which are Bakalov and Kirillov's minimal ones (general ones, with removable cuts: `Surface.ESurface.CutSystem`); the surface is closed, connected, of genus g, so minimality amounts to g curves with connected complement. -/
@[ext]
structure CutSystem (X : Type*) [TopologicalSpace X] (g : ℕ) where
  /-- The classes of the curves. -/
  curves : Set (CurveClass X)
  /-- The space is a closed connected orientable surface of genus `g`. -/
  isOfType : IsOfType X g 0 0
  /-- There are `g` of them. -/
  ncard_curves : curves.ncard = g
  /-- They have disjoint representatives that together do not separate. -/
  exists_curves : ∃ (c : Fin g → Set X) (hc : ∀ i, IsSimpleClosedCurve (c i)),
    Pairwise (Disjoint on c) ∧ IsConnected (⋃ i, c i)ᶜ ∧
      curves = Set.range fun i => CurveClass.mk (c i) (hc i)

namespace CutSystem

theorem finite_curves (s : CutSystem X g) : s.curves.Finite := by
  obtain ⟨c, hc, -, -, h⟩ := s.exists_curves
  exact h ▸ Set.finite_range _

/-- Two cut systems differ by a *simple move*: they have `g - 1` curves in common, and the two
remaining curves have intersection number one.  It is the generalised S̄-move between minimal cut
systems.

See more: standard textbooks
See more: bakalov-kirillov-lego-teichmuller-game p.25
See more: A. Hatcher and W. Thurston, A presentation for the mapping class group of a closed orientable surface, Topology 19 (1980), 221-237, §1
Convention: moves between minimal cut systems of a closed surface, so the replaced curves meet once; the moves of a handlebody complex, between disjoint meridians, are another notion. -/
def IsSimpleMove (s t : CutSystem X g) : Prop :=
  ∃ (A : Set (CurveClass X)) (a b : CurveClass X), a ∉ A ∧ b ∉ A ∧ a ≠ b ∧
    s.curves = insert a A ∧ t.curves = insert b A ∧ a.intersection b = 1

theorem IsSimpleMove.symm {s t : CutSystem X g} (h : s.IsSimpleMove t) : t.IsSimpleMove s := by
  obtain ⟨A, a, b, ha, hb, hab, hs, ht, h1⟩ := h
  refine ⟨A, b, a, hb, ha, hab.symm, ht, hs, ?_⟩
  obtain ⟨C, hC, rfl⟩ := a.exists_mk
  obtain ⟨D, hD, rfl⟩ := b.exists_mk
  simpa [geometricIntersection_comm] using h1

theorem not_isSimpleMove_self (s : CutSystem X g) : ¬ s.IsSimpleMove s := by
  rintro ⟨A, a, b, ha, -, hab, hs, ht, -⟩
  rcases (ht ▸ hs ▸ Set.mem_insert a A : a ∈ insert b A) with h | h
  exacts [hab h, ha h]

/-- The cut systems `s`, `t`, `u` form a *triangle*: they are `⟨A, x⟩`, `⟨A, y⟩`, `⟨A, z⟩` with
`g - 1` common curves `A` and `i(x, y) = i(y, z) = i(z, x) = 1`, so that three simple moves close
up; this is Harer's first relation.

See more: standard textbooks
See more: bakalov-kirillov-lego-teichmuller-game p.26
See more: Wajnryb, An elementary approach to the mapping class group of a surface, arXiv:math/9912248,
Section 2, (C3) (after Wajnryb, 1983); Aramayona and Souto, Homomorphisms between mapping class
groups, arXiv:1011.1855
Convention: the three curves meet pairwise once; a triangle of three disjoint meridians in the complex of a handlebody is another notion. -/
def IsTriangle (s t u : CutSystem X g) : Prop :=
  ∃ (A : Set (CurveClass X)) (x y z : CurveClass X), A.ncard + 1 = g ∧
    s.curves = insert x A ∧ t.curves = insert y A ∧ u.curves = insert z A ∧
    x.intersection y = 1 ∧ y.intersection z = 1 ∧ z.intersection x = 1

/-- The cut systems `s`, `t`, `u`, `v` form a *square*: they are `⟨A, x, y⟩`, `⟨A, x', y⟩`,
`⟨A, x', y'⟩`, `⟨A, x, y'⟩` with `g - 2` common curves `A`, `i(x, x') = i(y, y') = 1`, and each
of `x`, `x'` disjoint from each of `y`, `y'`.

See more: standard textbooks -/
def IsSquare (s t u v : CutSystem X g) : Prop :=
  ∃ (A : Set (CurveClass X)) (x x' y y' : CurveClass X), A.ncard + 2 = g ∧
    s.curves = insert x (insert y A) ∧ t.curves = insert x' (insert y A) ∧
    u.curves = insert x' (insert y' A) ∧ v.curves = insert x (insert y' A) ∧
    x.intersection x' = 1 ∧ y.intersection y' = 1 ∧ x.intersection y = 0 ∧
    x.intersection y' = 0 ∧ x'.intersection y = 0 ∧ x'.intersection y' = 0

/-- The cut systems `s 0`, …, `s 4` form a *pentagon*: they are `⟨A, x₁, x₃⟩`, `⟨A, x₁, x₄⟩`,
`⟨A, x₂, x₄⟩`, `⟨A, x₂, x₅⟩`, `⟨A, x₃, x₅⟩` with `g - 2` common curves `A`, where cyclically
consecutive curves among `x₁, …, x₅` have intersection number one and the others are disjoint.

See more: standard textbooks -/
def IsPentagon (s : Fin 5 → CutSystem X g) : Prop :=
  ∃ (A : Set (CurveClass X)) (x : Fin 5 → CurveClass X), A.ncard + 2 = g ∧
    (s 0).curves = insert (x 0) (insert (x 2) A) ∧ (s 1).curves = insert (x 0) (insert (x 3) A) ∧
    (s 2).curves = insert (x 1) (insert (x 3) A) ∧ (s 3).curves = insert (x 1) (insert (x 4) A) ∧
    (s 4).curves = insert (x 2) (insert (x 4) A) ∧
    (∀ j, (x j).intersection (x (j + 1)) = 1) ∧ ∀ j, (x j).intersection (x (j + 2)) = 0

/-- The image of a cut system under a homeomorphism. -/
def map (h : X ≃ₜ Y) (s : CutSystem X g) : CutSystem Y g where
  curves := CurveClass.map h '' s.curves
  isOfType := by
    obtain ⟨D, P, hD, hdisj, hDP, hP, ⟨e⟩⟩ := s.isOfType
    exact ⟨D, P, hD, hdisj, hDP, hP, ⟨h.symm.trans e⟩⟩
  ncard_curves := by
    rw [Set.ncard_image_of_injective _ (CurveClass.map_injective h), s.ncard_curves]
  exists_curves := by
    obtain ⟨c, hc, hd, hconn, hs⟩ := s.exists_curves
    refine ⟨fun i => h '' c i, fun i => (hc i).image h.isEmbedding,
      fun i j hij => (Set.disjoint_image_iff h.injective).2 (hd hij), ?_, ?_⟩
    · rw [← Set.image_iUnion, ← h.image_compl]
      exact hconn.image h h.continuous.continuousOn
    · rw [hs, ← Set.range_comp]
      rfl

theorem map_refl (s : CutSystem X g) : s.map (Homeomorph.refl X) = s :=
  CutSystem.ext <| by simp [map, CurveClass.map_refl]

theorem map_trans (h : X ≃ₜ Y) (k : Y ≃ₜ Z) (s : CutSystem X g) :
    s.map (h.trans k) = (s.map h).map k :=
  CutSystem.ext <| by simp [map, Set.image_image, CurveClass.map_trans]

/-- Homeomorphisms of `X` act on its cut systems. -/
instance : MulAction (X ≃ₜ X) (CutSystem X g) where
  smul h s := s.map h
  one_smul := map_refl
  mul_smul h k := map_trans k h

theorem smul_def (h : X ≃ₜ X) (s : CutSystem X g) : h • s = s.map h :=
  rfl

end CutSystem

end Surface
