/-
Chord diagrams on a q-tangle diagram and their stacking product, after Le–Murakami, The universal
Vassiliev–Kontsevich invariant for framed oriented links, §5, on the tangles in a box of
`Canon.Tangle.Basic`.
-/
import Canon.Tangle.QTangleProduct
import Canon.Lemmas.Tangle.Product
import Canon.Lemmas.Tangle.ProductWords
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Chord diagrams on a q-tangle diagram

A chord diagram with support a compact oriented one-dimensional manifold is a finite set of
chords, a chord being a pair of two different points of the manifold that are not boundary points,
no point lying on two chords; diagrams that differ by a homeomorphism of the manifold which keeps
every component and its direction are the same.  The space of chord diagrams is spanned by them,
subject to the four-term relations.

Here the manifold is a tangle in its box, as a q-tangle diagram is recorded by a tangle in generic
position.  The chords join points of the tangle itself; sliding a foot of a chord along the
tangle, without meeting another foot or an end point of the tangle, gives the same diagram, and
these slides generate the homeomorphisms above.  When one tangle is put on top of another, the
chords on the two pieces together are a chord diagram on the product, and this gives a bilinear
product of the spaces.

## Main definitions

* `TangleB.ChordDiagram T`: the chord diagrams with support the tangle `T`, as sets of chords.
* `TangleB.ChordSpace R T`: the space that they span, modulo slides and four-term relations.
* `TangleB.QDiagram.ChordSpace R D`: the space `A(D)` of a q-tangle diagram `D`.
* `TangleB.QDiagram.chordProduct R h`: the stacking product `A(D₁) × A(D₂) → A(D₁ × D₂)`.
-/

noncomputable section

open Set Finsupp

namespace TangleB

variable {a c a₁ c₁ a₂ c₂ : ℕ}

/-- The points of the tangle `T` that are not end points of its arcs: the points of its image
strictly between the bottom face and the top face of the box. -/
def innerPoints (T : TangleB a c) : Set (ℝ × ℝ × ℝ) :=
  {p | p ∈ T.carrier ∧ 0 < p.2.2 ∧ p.2.2 < T.height}

/-- The finite set `C` of unordered pairs of points of space is a chord diagram with support the
tangle `T`: every pair, a chord, consists of two different points of `T` that are not end points
of `T`, and no point lies on two chords. -/
def IsChordDiagram (T : TangleB a c) (C : Finset (Sym2 (ℝ × ℝ × ℝ))) : Prop :=
  (∀ s ∈ C, ¬ s.IsDiag ∧ ∀ p ∈ s, p ∈ T.innerPoints) ∧
    ∀ s ∈ C, ∀ s' ∈ C, ∀ p, p ∈ s → p ∈ s' → s = s'

/-- The chord diagrams with support the tangle `T`, as finite sets of chords in the sense of
`TangleB.IsChordDiagram`, before any identification. -/
def ChordDiagram (T : TangleB a c) : Type :=
  {C : Finset (Sym2 (ℝ × ℝ × ℝ)) // T.IsChordDiagram C}

/-- The set of chords `C'` is obtained from `C` by sliding a foot along the tangle `T`: one foot
`p` of a chord of `C` is moved to `p'` along a continuous path in `T` that avoids the end points
of `T` and meets no foot of `C` other than `p`, while the other foot of the chord and all other
chords stay. -/
def IsSlide (T : TangleB a c) (C C' : Finset (Sym2 (ℝ × ℝ × ℝ))) : Prop :=
  ∃ (p q p' : ℝ × ℝ × ℝ) (γ : ℝ → ℝ × ℝ × ℝ), s(p, q) ∈ C ∧
    C' = insert s(p', q) (C.erase s(p, q)) ∧ ContinuousOn γ (Icc 0 1) ∧ γ 0 = p ∧ γ 1 = p' ∧
    ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ T.innerPoints ∧ ∀ s ∈ C, γ t ∈ s → γ t = p

/-- The path `γ`, for the times in `[0, 1]`, runs along the tangle `T` in the direction of `T`:
at each time it is at a point of `T` and its velocity is a positive multiple of the velocity of
`T` there. -/
def RunsAlong (T : TangleB a c) (γ : ℝ → ℝ × ℝ × ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ γ t ∧ (γ t, deriv γ t) ∈ T.orientedCarrier

/-- The point `x` lies just before the point `p` of the tangle `T` and the point `y` just after
it, relative to the set `F` of marked points: a path that runs along `T` in its direction, through
each of its points once, leads from `x` through `p` to `y` and meets no point of `F` other than
`p`. -/
def IsAround (T : TangleB a c) (F : Set (ℝ × ℝ × ℝ)) (x p y : ℝ × ℝ × ℝ) : Prop :=
  ∃ γ : ℝ → ℝ × ℝ × ℝ, T.RunsAlong γ ∧ InjOn γ (Icc 0 1) ∧ γ 0 = x ∧ γ (1 / 2) = p ∧ γ 1 = y ∧
    ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ F → γ t = p

/-- The four-term combinations of chord diagrams with support the tangle `T`, in the free module
on these diagrams over `R`: the elements `D₁ - D₂ + D₃ - D₄` in which the four diagrams have the
chords of a set `E` in common, among them a chord with feet `p` and `q`, and one more chord from a
point `r`, which ends just before `p` in `D₁`, just after `p` in `D₂`, just before `q` in `D₃`
and just after `q` in `D₄`; before and after refer to the direction of `T`, and no foot of `E`
and not `r` lies in between. -/
def fourTerm (R : Type*) [CommRing R] (T : TangleB a c) : Set (T.ChordDiagram →₀ R) :=
  {z | ∃ (E : Finset (Sym2 (ℝ × ℝ × ℝ))) (p q r x₁ x₂ x₃ x₄ : ℝ × ℝ × ℝ)
      (D₁ D₂ D₃ D₄ : T.ChordDiagram), s(p, q) ∈ E ∧
      T.IsAround {u | u = r ∨ ∃ s ∈ E, u ∈ s} x₁ p x₂ ∧
      T.IsAround {u | u = r ∨ ∃ s ∈ E, u ∈ s} x₃ q x₄ ∧
      D₁.1 = insert s(r, x₁) E ∧ D₂.1 = insert s(r, x₂) E ∧
      D₃.1 = insert s(r, x₃) E ∧ D₄.1 = insert s(r, x₄) E ∧
      z = single D₁ 1 - single D₂ 1 + single D₃ 1 - single D₄ 1}

/-- The relations of the space of chord diagrams with support the tangle `T`, a submodule of the
free module on the diagrams: it is spanned by the differences of two diagrams of which one is
obtained from the other by sliding a foot along `T`, and by the four-term combinations. -/
def chordRelations (R : Type*) [CommRing R] (T : TangleB a c) :
    Submodule R (T.ChordDiagram →₀ R) :=
  Submodule.span R
    ({z | ∃ D D' : T.ChordDiagram, T.IsSlide D.1 D'.1 ∧ z = single D 1 - single D' 1} ∪
      T.fourTerm R)

/-- The space of chord diagrams with support the tangle `T` over `R`: the free module on the
chord diagrams with support `T`, modulo sliding feet along `T` and modulo the four-term
relations. -/
def ChordSpace (R : Type*) [CommRing R] (T : TangleB a c) : Type _ :=
  (T.ChordDiagram →₀ R) ⧸ T.chordRelations R
deriving AddCommGroup, Module R

/-- The class of a chord diagram in the space of chord diagrams with support `T`. -/
def ChordSpace.of (R : Type*) [CommRing R] {T : TangleB a c} (D : T.ChordDiagram) :
    T.ChordSpace R :=
  Submodule.Quotient.mk (single D 1)

/-- The chords of two sets put together, the first set moved up by `h`. -/
def stackChords (h : ℝ) (C₁ C₂ : Finset (Sym2 (ℝ × ℝ × ℝ))) : Finset (Sym2 (ℝ × ℝ × ℝ)) :=
  C₂ ∪ C₁.image (Sym2.map fun p => p + (0, 0, h))


section Stack

variable {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂} {T : TangleB a c}

/-- A chord belongs to the stacked set when it is a chord of the lower set or a chord of the upper
set moved up. -/
theorem mem_stackChords {h : ℝ} {C₁ C₂ : Finset (Sym2 (ℝ × ℝ × ℝ))} {s : Sym2 (ℝ × ℝ × ℝ)} :
    s ∈ stackChords h C₁ C₂ ↔
      s ∈ C₂ ∨ ∃ s₁ ∈ C₁, Sym2.map (fun p : ℝ × ℝ × ℝ => p + (0, 0, h)) s₁ = s := by
  rw [stackChords, Finset.mem_union, Finset.mem_image]

/-- A point moved up by `h` does not lie lower than `h` above its former height. -/
theorem not_add_height_lt (p : ℝ × ℝ × ℝ) (h : ℝ) : ¬ (p + (0, 0, h)).2.2 < p.2.2 + h := by
  simp

/-- The inner points of the lower factor of a product are inner points of the product. -/
theorem IsProduct.innerPoints_right (h : IsProduct T₁ T₂ T) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ T₂.innerPoints) : p ∈ T.innerPoints := by
  refine ⟨?_, hp.2.1, ?_⟩
  · rw [h.carrier_eq]
    exact Or.inl hp.1
  · rw [h.height_eq]
    linarith [hp.2.2, T₁.height_pos]

/-- The inner points of the upper factor of a product, moved up by the height of the lower
factor, are inner points of the product. -/
theorem IsProduct.innerPoints_left (h : IsProduct T₁ T₂ T) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ T₁.innerPoints) : p + (0, 0, T₂.height) ∈ T.innerPoints := by
  refine ⟨?_, ?_, ?_⟩
  · rw [h.carrier_eq]
    exact Or.inr ⟨p, hp.1, rfl⟩
  · show 0 < p.2.2 + T₂.height
    linarith [hp.2.1, T₂.height_pos]
  · show p.2.2 + T₂.height < T.height
    rw [h.height_eq]
    linarith [hp.2.2]

/-- Chord diagrams on the two factors of a product of tangles, put together, form a chord diagram
on the product. -/
theorem IsChordDiagram.stack (h : IsProduct T₁ T₂ T) {C₁ C₂ : Finset (Sym2 (ℝ × ℝ × ℝ))}
    (h₁ : T₁.IsChordDiagram C₁) (h₂ : T₂.IsChordDiagram C₂) :
    T.IsChordDiagram (stackChords T₂.height C₁ C₂) := by
  have hinj : Function.Injective fun p : ℝ × ℝ × ℝ => p + (0, 0, T₂.height) :=
    add_left_injective _
  have hsep : ∀ s ∈ C₂, ∀ s₁ ∈ C₁, ∀ p, p ∈ s →
      p ∈ Sym2.map (fun p : ℝ × ℝ × ℝ => p + (0, 0, T₂.height)) s₁ → False := by
    intro s hs s₁ hs₁ p hp hp'
    obtain ⟨p₁, hp₁, rfl⟩ := Sym2.mem_map.1 hp'
    refine not_add_height_lt p₁ T₂.height ?_
    linarith [((h₂.1 s hs).2 _ hp).2.2, ((h₁.1 s₁ hs₁).2 p₁ hp₁).2.1]
  refine ⟨fun s hs => ?_, fun s hs s' hs' p hp hp' => ?_⟩
  · rcases mem_stackChords.1 hs with hs | ⟨s₁, hs₁, rfl⟩
    · exact ⟨(h₂.1 s hs).1, fun p hp => h.innerPoints_right ((h₂.1 s hs).2 p hp)⟩
    · refine ⟨fun hd => (h₁.1 s₁ hs₁).1 ((Sym2.isDiag_map hinj).1 hd), fun p hp => ?_⟩
      obtain ⟨p₁, hp₁, rfl⟩ := Sym2.mem_map.1 hp
      exact h.innerPoints_left ((h₁.1 s₁ hs₁).2 p₁ hp₁)
  · rcases mem_stackChords.1 hs with hs | ⟨s₁, hs₁, rfl⟩ <;>
      rcases mem_stackChords.1 hs' with hs' | ⟨s₁', hs₁', rfl⟩
    · exact h₂.2 s hs s' hs' p hp hp'
    · exact (hsep s hs s₁' hs₁' p hp hp').elim
    · exact (hsep s' hs' s₁ hs₁ p hp' hp).elim
    · obtain ⟨p₁, hp₁, rfl⟩ := Sym2.mem_map.1 hp
      obtain ⟨p₁', hp₁', e⟩ := Sym2.mem_map.1 hp'
      rw [hinj e] at hp₁'
      rw [h₁.2 s₁ hs₁ s₁' hs₁' p₁ hp₁ hp₁']

/-- A slide of a foot on the upper factor of a product is a slide on the product. -/
theorem IsSlide.stack_left (h : IsProduct T₁ T₂ T) {C C' C₂ : Finset (Sym2 (ℝ × ℝ × ℝ))}
    (hs : T₁.IsSlide C C') (h₂ : T₂.IsChordDiagram C₂) :
    T.IsSlide (stackChords T₂.height C C₂) (stackChords T₂.height C' C₂) := by
  obtain ⟨p, q, p', γ, hpq, rfl, hγ, h0, h1, hmem⟩ := hs
  have hinj : Function.Injective fun u : ℝ × ℝ × ℝ => u + (0, 0, T₂.height) :=
    add_left_injective _
  have hp : p ∈ T₁.innerPoints := h0 ▸ (hmem 0 (left_mem_Icc.2 zero_le_one)).1
  have hnot : s(p + (0, 0, T₂.height), q + (0, 0, T₂.height)) ∉ C₂ := fun hm =>
    not_add_height_lt p T₂.height
      (by linarith [((h₂.1 _ hm).2 _ (Sym2.mem_mk_left _ _)).2.2, hp.2.1])
  refine ⟨p + (0, 0, T₂.height), q + (0, 0, T₂.height), p' + (0, 0, T₂.height),
    fun t => γ t + (0, 0, T₂.height), mem_stackChords.2 (Or.inr ⟨s(p, q), hpq, rfl⟩), ?_,
    (continuous_add_const _).comp_continuousOn hγ, congrArg (· + (0, 0, T₂.height)) h0,
    congrArg (· + (0, 0, T₂.height)) h1, fun t ht => ⟨?_, ?_⟩⟩
  · rw [stackChords, stackChords, Finset.image_insert,
      Finset.image_erase (Sym2.map.injective hinj), Finset.union_insert,
      Finset.erase_union_distrib, Finset.erase_eq_of_notMem hnot]
    rfl
  · exact h.innerPoints_left (hmem t ht).1
  · intro s hs hin
    rcases mem_stackChords.1 hs with hs | ⟨s₁, hs₁, rfl⟩
    · exact (not_add_height_lt (γ t) T₂.height
        (by linarith [((h₂.1 s hs).2 _ hin).2.2, (hmem t ht).1.2.1])).elim
    · obtain ⟨u, hu, e⟩ := Sym2.mem_map.1 hin
      rw [hinj e] at hu
      exact congrArg (· + (0, 0, T₂.height)) ((hmem t ht).2 s₁ hs₁ hu)

/-- A slide of a foot on the lower factor of a product is a slide on the product. -/
theorem IsSlide.stack_right (h : IsProduct T₁ T₂ T) {C C' C₁ : Finset (Sym2 (ℝ × ℝ × ℝ))}
    (hs : T₂.IsSlide C C') (h₁ : T₁.IsChordDiagram C₁) :
    T.IsSlide (stackChords T₂.height C₁ C) (stackChords T₂.height C₁ C') := by
  obtain ⟨p, q, p', γ, hpq, rfl, hγ, h0, h1, hmem⟩ := hs
  have hp : p ∈ T₂.innerPoints := h0 ▸ (hmem 0 (left_mem_Icc.2 zero_le_one)).1
  have hsep : ∀ s₁ ∈ C₁, ∀ u ∈ T₂.innerPoints,
      u ∉ Sym2.map (fun p : ℝ × ℝ × ℝ => p + (0, 0, T₂.height)) s₁ := by
    intro s₁ hs₁ u hu hin
    obtain ⟨u₁, hu₁, rfl⟩ := Sym2.mem_map.1 hin
    exact not_add_height_lt u₁ T₂.height (by linarith [hu.2.2, ((h₁.1 s₁ hs₁).2 u₁ hu₁).2.1])
  have hnot : s(p, q) ∉ C₁.image (Sym2.map fun p : ℝ × ℝ × ℝ => p + (0, 0, T₂.height)) := by
    intro hm
    obtain ⟨s₁, hs₁, e⟩ := Finset.mem_image.1 hm
    exact hsep s₁ hs₁ p hp (e ▸ Sym2.mem_mk_left p q)
  refine ⟨p, q, p', γ, mem_stackChords.2 (Or.inl hpq), ?_, hγ, h0, h1, fun t ht =>
    ⟨h.innerPoints_right (hmem t ht).1, fun s hs hin => ?_⟩⟩
  · rw [stackChords, stackChords, Finset.insert_union, Finset.erase_union_distrib,
      Finset.erase_eq_of_notMem hnot]
  · rcases mem_stackChords.1 hs with hs | ⟨s₁, hs₁, rfl⟩
    · exact (hmem t ht).2 s hs hin
    · exact (hsep s₁ hs₁ _ (hmem t ht).1 hin).elim

/-- A point just before and a point just after a point of the upper factor of a product, all
moved up, are just before and just after it on the product, relative to any set of marked points
that has no more points on the moved upper factor. -/
theorem IsAround.stack_left (h : IsProduct T₁ T₂ T) {F F' : Set (ℝ × ℝ × ℝ)} {x p y : ℝ × ℝ × ℝ}
    (hA : T₁.IsAround F x p y)
    (hF : ∀ u ∈ T₁.carrier, u + (0, 0, T₂.height) ∈ F' → u ∈ F) :
    T.IsAround F' (x + (0, 0, T₂.height)) (p + (0, 0, T₂.height)) (y + (0, 0, T₂.height)) := by
  obtain ⟨γ, hγ, hinj, h0, h2, h1, hav⟩ := hA
  refine ⟨fun t => γ t + (0, 0, T₂.height), fun t ht => ⟨(hγ t ht).1.add_const _, ?_⟩,
    fun t ht t' ht' e => hinj ht ht' (add_left_injective _ e),
    congrArg (· + (0, 0, T₂.height)) h0, congrArg (· + (0, 0, T₂.height)) h2,
    congrArg (· + (0, 0, T₂.height)) h1, fun t ht hin => ?_⟩
  · rw [deriv_add_const, h.orientedCarrier_eq_union]
    exact Or.inr ⟨(γ t, deriv γ t), (hγ t ht).2, rfl⟩
  · have hc : γ t ∈ T₁.carrier := by
      rw [← image_fst_orientedCarrier]
      exact ⟨_, (hγ t ht).2, rfl⟩
    exact congrArg (· + (0, 0, T₂.height)) (hav t ht (hF _ hc hin))

/-- A point just before and a point just after a point of the lower factor of a product are just
before and just after it on the product, relative to any set of marked points that has no more
points on the lower factor. -/
theorem IsAround.stack_right (h : IsProduct T₁ T₂ T) {F F' : Set (ℝ × ℝ × ℝ)}
    {x p y : ℝ × ℝ × ℝ} (hA : T₂.IsAround F x p y) (hF : ∀ u ∈ T₂.carrier, u ∈ F' → u ∈ F) :
    T.IsAround F' x p y := by
  obtain ⟨γ, hγ, hinj, h0, h2, h1, hav⟩ := hA
  refine ⟨γ, fun t ht => ⟨(hγ t ht).1, ?_⟩, hinj, h0, h2, h1, fun t ht hin => ?_⟩
  · rw [h.orientedCarrier_eq_union]
    exact Or.inl (hγ t ht).2
  · have hc : γ t ∈ T₂.carrier := by
      rw [← image_fst_orientedCarrier]
      exact ⟨_, (hγ t ht).2, rfl⟩
    exact hav t ht (hF _ hc hin)

/-- The chord diagram on a product of tangles that consists of the chords of a diagram on the
lower factor and of the chords of a diagram on the upper factor, moved up with it. -/
def ChordDiagram.stack (h : IsProduct T₁ T₂ T) (D₁ : T₁.ChordDiagram) (D₂ : T₂.ChordDiagram) :
    T.ChordDiagram :=
  ⟨stackChords T₂.height D₁.1 D₂.1, D₁.2.stack h D₂.2⟩

/-- Stacking of chord diagrams, extended bilinearly to the free modules on the diagrams. -/
def stackFree (R : Type*) [CommRing R] (h : IsProduct T₁ T₂ T) :
    (T₁.ChordDiagram →₀ R) →ₗ[R] (T₂.ChordDiagram →₀ R) →ₗ[R] (T.ChordDiagram →₀ R) :=
  Finsupp.lift _ R _ fun D₁ => Finsupp.lift _ R _ fun D₂ => single (D₁.stack h D₂) 1

/-- The stacking of two basis vectors is the basis vector of the stacked diagram. -/
theorem stackFree_single_single (R : Type*) [CommRing R] (h : IsProduct T₁ T₂ T)
    (D₁ : T₁.ChordDiagram) (D₂ : T₂.ChordDiagram) (r₁ r₂ : R) :
    stackFree R h (single D₁ r₁) (single D₂ r₂) = single (D₁.stack h D₂) (r₁ * r₂) := by
  simp [stackFree, Finsupp.lift_apply]

/-- Adding a chord to the upper set adds the moved chord to the stacked set. -/
theorem stackChords_insert_left (h : ℝ) (s : Sym2 (ℝ × ℝ × ℝ))
    (C₁ C₂ : Finset (Sym2 (ℝ × ℝ × ℝ))) :
    stackChords h (insert s C₁) C₂ =
      insert (Sym2.map (fun p : ℝ × ℝ × ℝ => p + (0, 0, h)) s) (stackChords h C₁ C₂) := by
  rw [stackChords, stackChords, Finset.image_insert, Finset.union_insert]

/-- Adding a chord to the lower set adds it to the stacked set. -/
theorem stackChords_insert_right (h : ℝ) (s : Sym2 (ℝ × ℝ × ℝ))
    (C₁ C₂ : Finset (Sym2 (ℝ × ℝ × ℝ))) :
    stackChords h C₁ (insert s C₂) = insert s (stackChords h C₁ C₂) := by
  rw [stackChords, stackChords, Finset.insert_union]

/-- Stacking the difference of two diagrams on the upper factor that differ by a slide on a
diagram on the lower factor gives a relation among the diagrams on the product. -/
theorem stackFree_slide_left (R : Type*) [CommRing R] (h : IsProduct T₁ T₂ T)
    {D D₀ : T₁.ChordDiagram} (hs : T₁.IsSlide D.1 D₀.1) (D' : T₂.ChordDiagram) (r : R) :
    stackFree R h (single D 1 - single D₀ 1) (single D' r) ∈ T.chordRelations R := by
  have e : stackFree R h (single D 1 - single D₀ 1) (single D' r) =
      r • (single (D.stack h D') 1 - single (D₀.stack h D') 1) := by
    simp [stackFree_single_single, smul_sub]
  rw [e]
  exact Submodule.smul_mem _ _
    (Submodule.subset_span (Or.inl ⟨_, _, hs.stack_left h D'.2, rfl⟩))

/-- Stacking a diagram on the upper factor on the difference of two diagrams on the lower factor
that differ by a slide gives a relation among the diagrams on the product. -/
theorem stackFree_slide_right (R : Type*) [CommRing R] (h : IsProduct T₁ T₂ T)
    (D' : T₁.ChordDiagram) (r : R) {D D₀ : T₂.ChordDiagram} (hs : T₂.IsSlide D.1 D₀.1) :
    stackFree R h (single D' r) (single D 1 - single D₀ 1) ∈ T.chordRelations R := by
  have e : stackFree R h (single D' r) (single D 1 - single D₀ 1) =
      r • (single (D'.stack h D) 1 - single (D'.stack h D₀) 1) := by
    simp [stackFree_single_single, smul_sub]
  rw [e]
  exact Submodule.smul_mem _ _
    (Submodule.subset_span (Or.inl ⟨_, _, hs.stack_right h D'.2, rfl⟩))

/-- Stacking a four-term combination of diagrams on the upper factor on a diagram on the lower
factor gives a relation among the diagrams on the product. -/
theorem stackFree_fourTerm_left (R : Type*) [CommRing R] (h : IsProduct T₁ T₂ T)
    {x : T₁.ChordDiagram →₀ R} (hx : x ∈ T₁.fourTerm R) (D' : T₂.ChordDiagram) (r : R) :
    stackFree R h x (single D' r) ∈ T.chordRelations R := by
  obtain ⟨E, p, q, u, x₁, x₂, x₃, x₄, D₁, D₂, D₃, D₄, hpq, hA, hB, e₁, e₂, e₃, e₄, rfl⟩ := hx
  have e : stackFree R h (single D₁ 1 - single D₂ 1 + single D₃ 1 - single D₄ 1)
        (single D' r) =
      r • (single (D₁.stack h D') 1 - single (D₂.stack h D') 1 +
        single (D₃.stack h D') 1 - single (D₄.stack h D') 1) := by
    simp [stackFree_single_single, smul_sub, smul_add]
  have hF : ∀ w ∈ T₁.carrier, w + (0, 0, T₂.height) ∈
      {w | w = u + (0, 0, T₂.height) ∨ ∃ s ∈ stackChords T₂.height E D'.1, w ∈ s} →
      w ∈ {w | w = u ∨ ∃ s ∈ E, w ∈ s} := by
    rintro w hw (e | ⟨s, hs, hin⟩)
    · exact Or.inl (add_left_injective _ e)
    · rcases mem_stackChords.1 hs with hs | ⟨s₁, hs₁, rfl⟩
      · exact (not_add_height_lt w T₂.height (by
          linarith [((D'.2.1 s hs).2 _ hin).2.2,
            (snd_snd_mem_Icc_of_mem_carrier T₁ hw).1])).elim
      · obtain ⟨w', hw', e⟩ := Sym2.mem_map.1 hin
        rw [add_left_injective _ e] at hw'
        exact Or.inr ⟨s₁, hs₁, hw'⟩
  rw [e]
  refine Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr
    ⟨stackChords T₂.height E D'.1, p + (0, 0, T₂.height), q + (0, 0, T₂.height),
      u + (0, 0, T₂.height), x₁ + (0, 0, T₂.height), x₂ + (0, 0, T₂.height),
      x₃ + (0, 0, T₂.height), x₄ + (0, 0, T₂.height), D₁.stack h D', D₂.stack h D',
      D₃.stack h D', D₄.stack h D', mem_stackChords.2 (Or.inr ⟨s(p, q), hpq, rfl⟩),
      hA.stack_left h hF, hB.stack_left h hF, ?_, ?_, ?_, ?_, rfl⟩))
  · show stackChords T₂.height D₁.1 D'.1 = _
    rw [e₁, stackChords_insert_left]
    rfl
  · show stackChords T₂.height D₂.1 D'.1 = _
    rw [e₂, stackChords_insert_left]
    rfl
  · show stackChords T₂.height D₃.1 D'.1 = _
    rw [e₃, stackChords_insert_left]
    rfl
  · show stackChords T₂.height D₄.1 D'.1 = _
    rw [e₄, stackChords_insert_left]
    rfl

/-- Stacking a diagram on the upper factor on a four-term combination of diagrams on the lower
factor gives a relation among the diagrams on the product. -/
theorem stackFree_fourTerm_right (R : Type*) [CommRing R] (h : IsProduct T₁ T₂ T)
    (D' : T₁.ChordDiagram) (r : R) {y : T₂.ChordDiagram →₀ R} (hy : y ∈ T₂.fourTerm R) :
    stackFree R h (single D' r) y ∈ T.chordRelations R := by
  obtain ⟨E, p, q, u, x₁, x₂, x₃, x₄, D₁, D₂, D₃, D₄, hpq, hA, hB, e₁, e₂, e₃, e₄, rfl⟩ := hy
  have e : stackFree R h (single D' r)
        (single D₁ 1 - single D₂ 1 + single D₃ 1 - single D₄ 1) =
      r • (single (D'.stack h D₁) 1 - single (D'.stack h D₂) 1 +
        single (D'.stack h D₃) 1 - single (D'.stack h D₄) 1) := by
    simp [stackFree_single_single, smul_sub, smul_add]
  have hF : ∀ w ∈ T₂.carrier,
      w ∈ {w | w = u ∨ ∃ s ∈ stackChords T₂.height D'.1 E, w ∈ s} →
      w ∈ {w | w = u ∨ ∃ s ∈ E, w ∈ s} := by
    rintro w hw (e | ⟨s, hs, hin⟩)
    · exact Or.inl e
    · rcases mem_stackChords.1 hs with hs | ⟨s₁, hs₁, rfl⟩
      · exact Or.inr ⟨s, hs, hin⟩
      · obtain ⟨w', hw', rfl⟩ := Sym2.mem_map.1 hin
        exact (not_add_height_lt w' T₂.height (by
          linarith [(snd_snd_mem_Icc_of_mem_carrier T₂ hw).2,
            ((D'.2.1 s₁ hs₁).2 w' hw').2.1])).elim
  rw [e]
  refine Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr
    ⟨stackChords T₂.height D'.1 E, p, q, u, x₁, x₂, x₃, x₄, D'.stack h D₁, D'.stack h D₂,
      D'.stack h D₃, D'.stack h D₄, mem_stackChords.2 (Or.inl hpq), hA.stack_right h hF,
      hB.stack_right h hF, ?_, ?_, ?_, ?_, rfl⟩))
  · show stackChords T₂.height D'.1 D₁.1 = _
    rw [e₁, stackChords_insert_right]
  · show stackChords T₂.height D'.1 D₂.1 = _
    rw [e₂, stackChords_insert_right]
  · show stackChords T₂.height D'.1 D₃.1 = _
    rw [e₃, stackChords_insert_right]
  · show stackChords T₂.height D'.1 D₄.1 = _
    rw [e₄, stackChords_insert_right]

/-- Stacking a relation among the diagrams on the upper factor on anything gives a relation among
the diagrams on the product. -/
theorem stackFree_mem_left (R : Type*) [CommRing R] (h : IsProduct T₁ T₂ T)
    {x : T₁.ChordDiagram →₀ R} (hx : x ∈ T₁.chordRelations R) (y : T₂.ChordDiagram →₀ R) :
    stackFree R h x y ∈ T.chordRelations R := by
  induction y using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y y' hy hy' => rw [map_add]; exact Submodule.add_mem _ hy hy'
  | single D' r =>
    refine Submodule.span_induction
      (p := fun x _ => stackFree R h x (single D' r) ∈ T.chordRelations R) ?_ ?_ ?_ ?_ hx
    · rintro x (⟨D, D₀, hs, rfl⟩ | hx)
      · exact stackFree_slide_left R h hs D' r
      · exact stackFree_fourTerm_left R h hx D' r
    · rw [map_zero, LinearMap.zero_apply]
      exact Submodule.zero_mem _
    · intro x x' _ _ hx hx'
      rw [map_add, LinearMap.add_apply]
      exact Submodule.add_mem _ hx hx'
    · intro r' x _ hx
      rw [map_smul, LinearMap.smul_apply]
      exact Submodule.smul_mem _ _ hx

/-- Stacking anything on a relation among the diagrams on the lower factor gives a relation among
the diagrams on the product. -/
theorem stackFree_mem_right (R : Type*) [CommRing R] (h : IsProduct T₁ T₂ T)
    (x : T₁.ChordDiagram →₀ R) {y : T₂.ChordDiagram →₀ R} (hy : y ∈ T₂.chordRelations R) :
    stackFree R h x y ∈ T.chordRelations R := by
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
  | add x x' hx hx' => rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ hx hx'
  | single D' r =>
    refine Submodule.span_induction
      (p := fun y _ => stackFree R h (single D' r) y ∈ T.chordRelations R) ?_ ?_ ?_ ?_ hy
    · rintro y (⟨D, D₀, hs, rfl⟩ | hy)
      · exact stackFree_slide_right R h D' r hs
      · exact stackFree_fourTerm_right R h D' r hy
    · rw [map_zero]
      exact Submodule.zero_mem _
    · intro y y' _ _ hy hy'
      rw [map_add]
      exact Submodule.add_mem _ hy hy'
    · intro r' y _ hy
      rw [map_smul]
      exact Submodule.smul_mem _ _ hy

/-- The stacking product of the spaces of chord diagrams of the factors of a product of tangles:
the bilinear map that sends the classes of a diagram on the upper factor and of a diagram on the
lower factor to the class of the diagram on the product formed by their chords together. -/
def ChordSpace.stack (R : Type*) [CommRing R] (h : IsProduct T₁ T₂ T) :
    T₁.ChordSpace R →ₗ[R] T₂.ChordSpace R →ₗ[R] T.ChordSpace R :=
  LinearMap.flip <| (T₂.chordRelations R).liftQ
    (LinearMap.flip <| (T₁.chordRelations R).liftQ
      ((stackFree R h).compr₂ (T.chordRelations R).mkQ)
      fun x hx => LinearMap.mem_ker.2 <| LinearMap.ext fun y =>
        (Submodule.Quotient.mk_eq_zero _).2 (stackFree_mem_left R h hx y))
    fun y hy => LinearMap.mem_ker.2 <| LinearMap.ext fun z => by
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ z
      exact (Submodule.Quotient.mk_eq_zero _).2 (stackFree_mem_right R h x hy)

/-- The stacking product of the classes of two chord diagrams is the class of the stacked
diagram. -/
theorem ChordSpace.stack_of_of (R : Type*) [CommRing R] (h : IsProduct T₁ T₂ T)
    (D₁ : T₁.ChordDiagram) (D₂ : T₂.ChordDiagram) :
    ChordSpace.stack R h (ChordSpace.of R D₁) (ChordSpace.of R D₂) =
      ChordSpace.of R (D₁.stack h D₂) := by
  show (T.chordRelations R).mkQ (stackFree R h (single D₁ 1) (single D₂ 1)) = _
  rw [stackFree_single_single, mul_one]
  rfl

end Stack

namespace QDiagram

variable {D₁ : QDiagram a₁ c₁} {D₂ : QDiagram a₂ c₂} {D : QDiagram a c}

/-- The space `A(D)` of chord diagrams of the q-tangle diagram `D` over `R`: the space of chord
diagrams with support the one-dimensional manifold of `D`, that is, the free module on the finite
sets of chords on the tangle that records `D`, two diagrams being identified when the feet of one
slide along the tangle to the feet of the other, modulo the four-term relations.  It is the same
for all q-tangle diagrams with this tangle, whatever their non-associative words.

See more: le-murakami-universal-vk p.9
Convention: of the two notions of the page this is the space `A(T)`; chords join points of the tangle that records the diagram, off its end points; diagrams that differ by sliding a foot along the tangle, meeting no other foot, are identified: these are the diagrams up to homeomorphism; any commutative ring. -/
def ChordSpace (R : Type*) [CommRing R] (D : QDiagram a c) : Type _ :=
  D.tangle.ChordSpace R
deriving AddCommGroup, Module R

/-- The class in `A(D)` of a chord diagram on the tangle of the q-tangle diagram `D`. -/
def ChordSpace.of (R : Type*) [CommRing R] (D : QDiagram a c) (C : D.tangle.ChordDiagram) :
    D.ChordSpace R :=
  TangleB.ChordSpace.of R C

/-- The stacking product `A(D₁) × A(D₂) → A(D)` for a product `D = D₁ × D₂` of q-tangle diagrams,
in which `D₁` is placed above `D₂`: the bilinear map that sends the classes of a chord diagram on
`D₁` and of a chord diagram on `D₂` to the class of the chord diagram on `D` formed by the chords
of the two pieces together, those on `D₁` moved up with it.

See more: le-murakami-universal-vk p.9
Convention: of the two notions of the page this is the stacking product; the product q-tangle diagram is given by the relation `TangleB.QDiagram.IsProduct`, so the map depends on a proof that `D` is a product of `D₁` and `D₂`, with `D₁` above; it is bilinear over the ring of coefficients. -/
def chordProduct (R : Type*) [CommRing R] (h : IsProduct D₁ D₂ D) :
    D₁.ChordSpace R →ₗ[R] D₂.ChordSpace R →ₗ[R] D.ChordSpace R :=
  TangleB.ChordSpace.stack R h.2.1

end QDiagram

end TangleB

end
