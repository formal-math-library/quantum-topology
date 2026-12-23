/-
Temperley–Lieb diagrams as isotopy classes of 1-manifolds embedded in the square.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Set.Card
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Temperley–Lieb diagrams as isotopy classes of embedded curves

For every `m` the points `(j + 1) / (m + 1)`, `j < m`, of the unit interval are chosen once and
for all.  A compact smooth 1-manifold in the square with the chosen `m` points of the bottom edge
and the chosen `n` points of the top edge as boundary is a finite family of arcs and circles.
Its isotopy class is a Temperley–Lieb diagram from `m` to `n`; the number of its circles and the
diagram left when the circles are discarded depend on the class alone.

## Main definitions

* `TemperleyLieb.SmoothDiagram m n`: the diagrams with source `m` and target `n`.
* `TemperleyLieb.SmoothDiagram.numCircles`: the number of circle components.
* `TemperleyLieb.SmoothDiagram.withoutCircles`: the diagram without its circle components.
-/

open Set
open scoped ContDiff

namespace TemperleyLieb

/-- The chosen set of `m` points of the unit interval: the points `(j + 1) / (m + 1)`, `j < m`. -/
def endPoints (m : ℕ) : Set ℝ :=
  range fun j : Fin m => ((j : ℝ) + 1) / (m + 1)

/-- The boundary of a diagram from `m` to `n`: the chosen `m` points on the bottom edge of the
square and the chosen `n` points on its top edge. -/
def diagramBoundary (m n : ℕ) : Set (ℝ × ℝ) :=
  endPoints m ×ˢ {0} ∪ endPoints n ×ˢ {1}

variable {m n : ℕ} {a c : ℕ}

/-- The picture of a family of arcs, each run through on `[0, 1]`, and of closed curves. -/
def picture (arc : Fin a → ℝ → ℝ × ℝ) (circle : Fin c → ℝ → ℝ × ℝ) : Set (ℝ × ℝ) :=
  (⋃ i, arc i '' Icc 0 1) ∪ ⋃ j, range (circle j)

/-- The arcs and the circles parametrise a compact smooth 1-manifold embedded in the unit square
with boundary `diagramBoundary m n`: they are smooth immersions, pairwise disjoint and without
self-intersections, the interior of every arc and every circle lie in the interior of the
square, and the ends of the arcs are the points of the boundary. -/
def IsParametrisation (m n : ℕ) (arc : Fin a → ℝ → ℝ × ℝ) (circle : Fin c → ℝ → ℝ × ℝ) : Prop :=
  (∀ i, ContDiff ℝ ∞ (arc i) ∧ (∀ t ∈ Icc (0 : ℝ) 1, deriv (arc i) t ≠ 0) ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, arc i t ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ∧
  (∀ j, ContDiff ℝ ∞ (circle j) ∧ Function.Periodic (circle j) 1 ∧ (∀ t, deriv (circle j) t ≠ 0) ∧
    ∀ t, circle j t ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ∧
  (∀ i i', ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, arc i s = arc i' t → i = i' ∧ s = t) ∧
  (∀ j j' s t, circle j s = circle j' t → j = j' ∧ ∃ k : ℤ, t = s + k) ∧
  (∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, arc i s ≠ circle j t) ∧
  (⋃ i, ({arc i 0, arc i 1} : Set (ℝ × ℝ))) = diagramBoundary m n

/-- A subset of the plane is an embedded diagram from `m` to `n` if it is a compact smooth
1-manifold in the square with boundary `diagramBoundary m n`. -/
def IsEmbeddedDiagram (m n : ℕ) (C : Set (ℝ × ℝ)) : Prop :=
  ∃ (a c : ℕ) (arc : Fin a → ℝ → ℝ × ℝ) (circle : Fin c → ℝ → ℝ × ℝ),
    IsParametrisation m n arc circle ∧ picture arc circle = C

/-- Two subsets are isotopic embedded diagrams from `m` to `n`: a smooth one-parameter family of
parametrised diagrams runs from the one to the other, its end points staying in place. -/
def IsIsotopic (m n : ℕ) (C C' : Set (ℝ × ℝ)) : Prop :=
  ∃ (a c : ℕ) (H : Fin a → ℝ × ℝ → ℝ × ℝ) (G : Fin c → ℝ × ℝ → ℝ × ℝ),
    (∀ i, ContDiff ℝ ∞ (H i)) ∧ (∀ j, ContDiff ℝ ∞ (G j)) ∧
    (∀ s ∈ Icc (0 : ℝ) 1,
      IsParametrisation m n (fun i t => H i (s, t)) (fun j t => G j (s, t))) ∧
    picture (fun i t => H i (0, t)) (fun j t => G j (0, t)) = C ∧
    picture (fun i t => H i (1, t)) (fun j t => G j (1, t)) = C'

/-- The circle components of a subset of the plane: those that avoid the boundary points. -/
def circleComponents (m n : ℕ) (C : Set (ℝ × ℝ)) : Set (Set (ℝ × ℝ)) :=
  connectedComponentIn C '' C ∩ {K | Disjoint K (diagramBoundary m n)}

/-- What is left of a subset of the plane when its circle components are discarded. -/
def arcPart (m n : ℕ) (C : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {x ∈ C | ¬ Disjoint (connectedComponentIn C x) (diagramBoundary m n)}

/-! ### The components of a parametrised diagram -/

theorem isCompact_range_of_periodic {f : ℝ → ℝ × ℝ} (hf : Continuous f)
    (hp : Function.Periodic f 1) : IsCompact (range f) :=
  hp.compact_of_continuous one_ne_zero hf

theorem IsParametrisation.isCompact_range {arc : Fin a → ℝ → ℝ × ℝ}
    {circle : Fin c → ℝ → ℝ × ℝ} (h : IsParametrisation m n arc circle) (j : Fin c) :
    IsCompact (range (circle j)) :=
  isCompact_range_of_periodic (h.2.1 j).1.continuous (h.2.1 j).2.1

theorem IsParametrisation.disjoint_range {arc : Fin a → ℝ → ℝ × ℝ}
    {circle : Fin c → ℝ → ℝ × ℝ} (h : IsParametrisation m n arc circle) (j : Fin c) :
    Disjoint (range (circle j)) (diagramBoundary m n) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨t, rfl⟩ (⟨-, h0⟩ | ⟨-, h1⟩)
  · exact ((h.2.1 j).2.2.2 t).2.1.ne' h0
  · exact ((h.2.1 j).2.2.2 t).2.2.ne h1

/-- The component of a point of a circle is that circle. -/
theorem IsParametrisation.connectedComponentIn_circle {arc : Fin a → ℝ → ℝ × ℝ}
    {circle : Fin c → ℝ → ℝ × ℝ} (h : IsParametrisation m n arc circle) (j : Fin c) (s : ℝ) :
    connectedComponentIn (picture arc circle) (circle j s) = range (circle j) := by
  refine Subset.antisymm ?_ ((isPreconnected_range (h.2.1 j).1.continuous).subset_connectedComponentIn
    (mem_range_self s) ?_)
  · set rest : Set (ℝ × ℝ) := (⋃ i, arc i '' Icc 0 1) ∪ ⋃ j' ∈ ({j}ᶜ : Set (Fin c)), range (circle j')
    have hrest : IsClosed rest :=
      ((isCompact_iUnion fun i => isCompact_Icc.image (h.1 i).1.continuous).union
        ((toFinite _).isCompact_biUnion fun j' _ => h.isCompact_range j')).isClosed
    have hmeet : range (circle j) ∩ rest = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      rintro _ ⟨⟨t, rfl⟩, hz | hz⟩
      · obtain ⟨i, s', hs', he⟩ := mem_iUnion.1 hz
        exact h.2.2.2.2.1 i j s' hs' t he
      · obtain ⟨j', hj', t', he⟩ := mem_iUnion₂.1 hz
        exact hj' (h.2.2.2.1 j' j t' t he).1
    have hcover : connectedComponentIn (picture arc circle) (circle j s) ⊆
        range (circle j) ∪ rest := by
      intro z hz
      rcases connectedComponentIn_subset _ _ hz with hz | hz
      · exact Or.inr (Or.inl hz)
      · obtain ⟨j', hj'⟩ := mem_iUnion.1 hz
        rcases eq_or_ne j' j with rfl | hne
        · exact Or.inl hj'
        · exact Or.inr (Or.inr (mem_biUnion hne hj'))
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn
      _ _ (h.isCompact_range j).isClosed hrest hcover (by rw [hmeet, inter_empty]) with h' | h'
    · exact h'
    · have hmem : circle j s ∈ range (circle j) ∩ rest :=
        ⟨mem_range_self s, h' (mem_connectedComponentIn (Or.inr (mem_iUnion.2 ⟨j, s, rfl⟩)))⟩
      rw [hmeet] at hmem
      exact hmem.elim
  · exact fun z hz => Or.inr (mem_iUnion.2 ⟨j, hz⟩)

theorem IsParametrisation.not_disjoint_arc {arc : Fin a → ℝ → ℝ × ℝ}
    {circle : Fin c → ℝ → ℝ × ℝ} (h : IsParametrisation m n arc circle) (i : Fin a) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ¬ Disjoint (connectedComponentIn (picture arc circle) (arc i s)) (diagramBoundary m n) := by
  refine not_disjoint_iff.2 ⟨arc i 0, ?_, h.2.2.2.2.2 ▸ mem_iUnion.2 ⟨i, Or.inl rfl⟩⟩
  exact (isPreconnected_Icc.image _ (h.1 i).1.continuous.continuousOn).subset_connectedComponentIn
    ⟨s, hs, rfl⟩ (fun z hz => Or.inl (mem_iUnion.2 ⟨i, hz⟩)) ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩

/-- The circle components of a parametrised diagram are the images of its circles. -/
theorem IsParametrisation.circleComponents_picture {arc : Fin a → ℝ → ℝ × ℝ}
    {circle : Fin c → ℝ → ℝ × ℝ} (h : IsParametrisation m n arc circle) :
    circleComponents m n (picture arc circle) = range fun j => range (circle j) := by
  ext K
  constructor
  · rintro ⟨⟨x, hx | hx, rfl⟩, hK⟩
    · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hx
      exact (h.not_disjoint_arc i hs hK).elim
    · obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hx
      exact ⟨j, (h.connectedComponentIn_circle j s).symm⟩
  · rintro ⟨j, rfl⟩
    exact ⟨⟨circle j 0, Or.inr (mem_iUnion.2 ⟨j, 0, rfl⟩), h.connectedComponentIn_circle j 0⟩,
      h.disjoint_range j⟩

/-- A parametrised diagram has as many circle components as circles. -/
theorem IsParametrisation.ncard_circleComponents {arc : Fin a → ℝ → ℝ × ℝ}
    {circle : Fin c → ℝ → ℝ × ℝ} (h : IsParametrisation m n arc circle) :
    (circleComponents m n (picture arc circle)).ncard = c := by
  rw [h.circleComponents_picture, ← image_univ, ncard_image_of_injective, ncard_univ, Nat.card_fin]
  intro j j' hjj
  obtain ⟨t, ht⟩ := (Set.ext_iff.1 hjj (circle j 0)).1 (mem_range_self 0)
  exact (h.2.2.2.1 j' j t 0 ht).1.symm

/-- Without its circles a parametrised diagram is the picture of its arcs. -/
theorem IsParametrisation.arcPart_picture {arc : Fin a → ℝ → ℝ × ℝ}
    {circle : Fin c → ℝ → ℝ × ℝ} (h : IsParametrisation m n arc circle) :
    arcPart m n (picture arc circle) = picture arc (Fin.elim0 : Fin 0 → ℝ → ℝ × ℝ) := by
  ext x
  constructor
  · rintro ⟨hx | hx, hK⟩
    · exact Or.inl hx
    · obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hx
      exact (hK (h.connectedComponentIn_circle j s ▸ h.disjoint_range j)).elim
  · rintro (hx | hx)
    · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hx
      exact ⟨Or.inl (mem_iUnion.2 ⟨i, s, hs, rfl⟩), h.not_disjoint_arc i hs⟩
    · exact (mem_iUnion.1 hx).choose.elim0

/-- The arcs of a parametrised diagram form a parametrised diagram without circles. -/
theorem IsParametrisation.arcsOnly {arc : Fin a → ℝ → ℝ × ℝ} {circle : Fin c → ℝ → ℝ × ℝ}
    (h : IsParametrisation m n arc circle) :
    IsParametrisation m n arc (Fin.elim0 : Fin 0 → ℝ → ℝ × ℝ) :=
  ⟨h.1, fun j => j.elim0, h.2.2.1, fun j => j.elim0, fun _ j => j.elim0, h.2.2.2.2.2⟩

theorem IsEmbeddedDiagram.arcPart {C : Set (ℝ × ℝ)} (hC : IsEmbeddedDiagram m n C) :
    IsEmbeddedDiagram m n (TemperleyLieb.arcPart m n C) := by
  obtain ⟨a, c, arc, circle, h, rfl⟩ := hC
  exact ⟨a, 0, arc, Fin.elim0, h.arcsOnly, h.arcPart_picture.symm⟩

theorem IsIsotopic.ncard_circleComponents_eq {C C' : Set (ℝ × ℝ)} (h : IsIsotopic m n C C') :
    (circleComponents m n C).ncard = (circleComponents m n C').ncard := by
  obtain ⟨a, c, H, G, -, -, hp, rfl, rfl⟩ := h
  rw [(hp 0 (left_mem_Icc.2 zero_le_one)).ncard_circleComponents,
    (hp 1 (right_mem_Icc.2 zero_le_one)).ncard_circleComponents]

theorem IsIsotopic.arcPart {C C' : Set (ℝ × ℝ)} (h : IsIsotopic m n C C') :
    IsIsotopic m n (TemperleyLieb.arcPart m n C) (TemperleyLieb.arcPart m n C') := by
  obtain ⟨a, c, H, G, hH, -, hp, rfl, rfl⟩ := h
  refine ⟨a, 0, H, Fin.elim0, hH, fun j => j.elim0, fun s hs => ?_, ?_, ?_⟩
  · convert (hp s hs).arcsOnly using 2
  all_goals
    rw [IsParametrisation.arcPart_picture (hp _ (by norm_num))]
    exact congrArg (picture _) (funext fun j => j.elim0)

/-! ### Diagrams -/

/-- A **Temperley–Lieb diagram** with source `[m]` and target `[n]`: an isotopy class of compact
1-manifolds smoothly embedded in the square `I × I` whose boundary consists of the `m` chosen
points of the bottom edge and the `n` chosen points of the top edge.  The manifolds are the
subsets of the square satisfying `TemperleyLieb.IsEmbeddedDiagram`, and isotopy is
`TemperleyLieb.IsIsotopic`.

See more: gjs-finiteness-skein-modules p.16
See more: gjs-finiteness-skein-modules p.16
Convention: the chosen points are `(j + 1) / (m + 1)`, `j < m`; the bottom edge carries the source; the manifolds meet the edges of the square in their boundary alone, as proper submanifolds do. -/
def SmoothDiagram (m n : ℕ) : Type :=
  Quot fun C C' : {C : Set (ℝ × ℝ) // IsEmbeddedDiagram m n C} => IsIsotopic m n C.1 C'.1

/-- The diagram of an embedded 1-manifold. -/
def SmoothDiagram.mk (C : Set (ℝ × ℝ)) (hC : IsEmbeddedDiagram m n C) : SmoothDiagram m n :=
  Quot.mk _ ⟨C, hC⟩

/-- The number `u(C)` of the components of a Temperley–Lieb diagram `C` that are circles: the
components of a representing 1-manifold that contain no boundary point.

See more: gjs-finiteness-skein-modules p.16
Convention: the part defined is the number `u(C)` attached to a diagram `C`; the diagrams themselves are `TemperleyLieb.SmoothDiagram`. Being an invariant of isotopy, it is read from any representing 1-manifold. -/
noncomputable def SmoothDiagram.numCircles (D : SmoothDiagram m n) : ℕ :=
  Quot.lift (fun C => (circleComponents m n C.1).ncard)
    (fun _ _ h => h.ncard_circleComponents_eq) D

/-- The diagram `C'` obtained from a Temperley–Lieb diagram `C` by discarding every circle
component: it is represented by the components with boundary of a representing 1-manifold.

See more: gjs-finiteness-skein-modules p.16
Convention: the part defined is the diagram `C'` attached to a diagram `C`; the diagrams themselves are `TemperleyLieb.SmoothDiagram`. Being compatible with isotopy, it is read from any representing 1-manifold. -/
def SmoothDiagram.withoutCircles (D : SmoothDiagram m n) : SmoothDiagram m n :=
  Quot.lift (fun C => SmoothDiagram.mk (arcPart m n C.1) C.2.arcPart)
    (fun _ _ h => Quot.sound h.arcPart) D

end TemperleyLieb
