/-
Tests for the gluing map of stated skein algebras.
-/
import Canon.Skein.GluingMap
import Canon.Skein.Splitting.Sanity
import Canon.Lemmas.Skein.CutProduct
import Canon.Lemmas.Surface.EdgeGluingLifts

/-!
# Tests for `Skein.IsGluingMap`

That a gluing map exists for a real gluing is the splitting theorem itself, so the tests look at
what the relation says.

* **The cuts.**  The cuts of a tangle are its lifts to the cut surface in the sense of the
  splitting homomorphism (`Skein.IsSplittingHom.lifts`), and the tangles which glue to it
  (`Skein.StatedTangle.IsSelfGluing`).  The new ends lie over the two glued arcs.  A tangle has
  finitely many cuts; the empty tangle has one; a tangle transverse to the arc has exactly one
  cut for every state of its crossing points.
* **The map.**  A gluing map carries its gluing: there is none along the identity, none for the
  reversed orientation, and the two arcs play the same role.  A homomorphism of algebras is a
  gluing map exactly when it is a splitting homomorphism (`Skein.IsSplittingHom`).  A gluing map
  is fixed on the classes of the transverse tangles, sends the empty tangle to the empty tangle
  and a stack of two transverse tangles to the product of their images; when every class has a
  transverse representative it is unique and a homomorphism of algebras.
* **Values.**  A tangle which stays away from the arc goes to itself, seen in the cut surface.
  For the strip cut along its middle line, the arc across the strip has two cuts, and its class
  goes to the sum of the two; two arcs stacked on each other have four cuts.
-/

namespace Skein.GluingMapSanity

open Set
open scoped Manifold ContDiff TensorProduct

universe u

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S S₀ : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [TopologicalSpace S₀] [ChartedSpace H S₀] [IsManifold I ∞ S₀]
  {o : Manifold.Orientation I S} {o₀ : Manifold.Orientation I S₀}
  {R : Type*} [CommRing R] {r : Rˣ}
  {a b : Set S₀} {pr : S₀ → S} {i i' : StatedSkein o R r → StatedSkein o₀ R r}

/-! ### The cuts of a tangle -/

omit [FiniteDimensional ℝ E] in
/-- **The cuts are the lifts.**  The cuts of a stated tangle along the projection are its lifts
to the cut surface, the terms of the state sum of the splitting homomorphism. -/
theorem cuts_eq_lifts (pr : S₀ → S) (T : StatedSurfaceTangle I S) :
    IsGluingMap.cuts pr T = IsSplittingHom.lifts pr T :=
  Set.ext fun _ => SplittingSanity.mem_lifts_iff.symm

omit [FiniteDimensional ℝ E] in
/-- Along a map which glues two boundary components in the sense used for tangles, the cuts of a
stated tangle are the stated tangles which glue to it (`Skein.StatedTangle.IsSelfGluing`). -/
theorem mem_cuts_iff_isSelfGluing (hpr : IsBoundarySelfGluing I pr)
    {T : StatedSurfaceTangle I S} {T₀ : StatedSurfaceTangle I S₀} :
    T₀ ∈ IsGluingMap.cuts pr T ↔ StatedTangle.IsSelfGluing pr T T₀ := by
  rw [cuts_eq_lifts]
  exact SplittingSanity.mem_lifts_iff_isSelfGluing hpr

omit [FiniteDimensional ℝ E] in
/-- The empty tangle has one cut, the empty tangle. -/
theorem cuts_empty (pr : S₀ → S) :
    IsGluingMap.cuts pr (StatedTangle.empty I (I.boundary S) ℤˣ) =
      {StatedTangle.empty I (I.boundary S₀) ℤˣ} := by
  rw [cuts_eq_lifts, SplittingSanity.lifts_empty]

omit [FiniteDimensional ℝ E] in
/-- **Finitely many cuts.**  A stated tangle has finitely many cuts: they have the same bands
and differ only in the states of their ends.  So the sum over the cuts is a finite sum. -/
theorem finite_cuts (pr : S₀ → S) (T : StatedSurfaceTangle I S) :
    (IsGluingMap.cuts pr T).Finite :=
  (StatedTangle.finite_setOf_fst_eq (Prod.map pr id ⁻¹' T.1.1)).subset fun _ h => h.1

omit [FiniteDimensional ℝ E] in
/-- A cut of `T` stacked above a cut of `U` is a cut of `T` stacked above `U`. -/
theorem stack_mem_cuts {T U : StatedSurfaceTangle I S} {T₀ U₀ : StatedSurfaceTangle I S₀}
    (hT : T₀ ∈ IsGluingMap.cuts pr T) (hU : U₀ ∈ IsGluingMap.cuts pr U) :
    T₀.stack U₀ ∈ IsGluingMap.cuts pr (T.stack U) := by
  rw [cuts_eq_lifts] at hT hU ⊢
  exact SplittingSanity.stack_mem_lifts hT hU

omit [FiniteDimensional ℝ E] in
/-- **Two cuts differ only at the new ends.**  Two cuts of one stated tangle which have the same
states at the ends that are not over the boundary of the glued surface are equal. -/
theorem eq_of_mem_cuts_of_forall {T : StatedSurfaceTangle I S}
    {K K' : StatedSurfaceTangle I S₀} (hK : K ∈ IsGluingMap.cuts pr T)
    (hK' : K' ∈ IsGluingMap.cuts pr T)
    (h : ∀ l, ∀ p ∈ K.1.2 l, pr p.1 ∉ I.boundary S → p ∈ K'.1.2 l) : K = K' := by
  rw [cuts_eq_lifts] at hK hK'
  exact SplittingSanity.eq_of_mem_lifts_of_forall hK hK' h

omit [FiniteDimensional ℝ E] in
/-- **The new ends are the ends over the two glued arcs.**  For the projection of a gluing of
the boundary arcs `a` and `b`, a stated tangle `T₀` of the cut surface is a cut of `T` exactly
when its bands are the preimage of those of `T`, its ends over the boundary of the glued surface
keep their states, and an end over the arc `a` has the same state as the end over the arc `b`
which is glued to it: the state `(s, s₀, s)` of the source. -/
theorem mem_cuts_iff_of_isEdgeGluing (h : Surface.IsEdgeGluing o₀ o a b pr)
    {T : StatedSurfaceTangle I S} {T₀ : StatedSurfaceTangle I S₀} :
    T₀ ∈ IsGluingMap.cuts pr T ↔
      T₀.1.1 = Prod.map pr id ⁻¹' T.1.1 ∧
      (∀ l, ∀ p : S₀ × ℝ, pr p.1 ∈ I.boundary S → (p ∈ T₀.1.2 l ↔ (pr p.1, p.2) ∈ T.1.2 l)) ∧
      ∀ l, ∀ p p' : S₀ × ℝ, p.1 ∈ a → p'.1 ∈ b → pr p.1 = pr p'.1 → p.2 = p'.2 →
        (p ∈ T₀.1.2 l ↔ p' ∈ T₀.1.2 l) := by
  rw [cuts_eq_lifts]
  exact SplittingSanity.mem_lifts_iff_of_isEdgeGluing h

/-! ### The gluing map carries its gluing -/

/-- A gluing map carries the gluing of the two boundary arcs. -/
theorem isEdgeGluing_of_isGluingMap (h : IsGluingMap a b pr i) :
    Surface.IsEdgeGluing o₀ o a b pr :=
  h.1

/-- A gluing map is linear. -/
theorem isLinearMap_of_isGluingMap (h : IsGluingMap a b pr i) : IsLinearMap R i :=
  h.2.1

/-- The projection of a gluing map is onto, and it is not injective: it glues the two arcs. -/
theorem surjective_and_not_injective_of_isGluingMap (h : IsGluingMap a b pr i) :
    Function.Surjective pr ∧ ¬ Function.Injective pr := by
  obtain ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, hne, -, -, hq, him, -, -, -⟩ := h.1
  refine ⟨hq.surjective, fun hinj => hne ?_⟩
  rw [← hinj.preimage_image (connectedComponentIn _ x), him, hinj.preimage_image]

/-- The orientations matter: if there is a gluing map for a projection, there is none for the
same projection when the orientation of the glued surface is reversed. -/
theorem not_isGluingMap_neg (h : IsGluingMap a b pr i)
    (j : StatedSkein (-o) R r → StatedSkein o₀ R r) : ¬ IsGluingMap a b pr j :=
  fun h' => Surface.EdgeGluingSanity.not_isEdgeGluing_neg h.1 h'.1

/-- The identity map glues nothing: no map is a gluing map along it. -/
theorem not_isGluingMap_id (a b : Set S) (i : StatedSkein o R r → StatedSkein o R r) :
    ¬ IsGluingMap a b (id : S → S) i := by
  rintro ⟨⟨-, -, hab, -, -, -, himg, -⟩, -⟩
  exact hab (by simpa using himg)

/-- The same on the closed half-plane, over every ring of coefficients. -/
theorem not_isGluingMap_halfPlane_id (R : Type*) [CommRing R] (r : Rˣ)
    (a b : Set (EuclideanHalfSpace 2))
    (i : StatedSkein halfPlaneOrientation R r → StatedSkein halfPlaneOrientation R r) :
    ¬ IsGluingMap a b (id : EuclideanHalfSpace 2 → EuclideanHalfSpace 2) i :=
  not_isGluingMap_id a b i

/-- There is no gluing map with the two arcs equal: the source asks for two distinct boundary
arcs. -/
theorem not_isGluingMap_self (a : Set S₀) (pr : S₀ → S)
    (i : StatedSkein o R r → StatedSkein o₀ R r) : ¬ IsGluingMap a a pr i :=
  fun h => h.1.2.2.1 rfl

/-- The two arcs play the same role: a gluing map for the arcs `a` and `b` is one for the arcs
`b` and `a`. -/
theorem isGluingMap_comm : IsGluingMap a b pr i ↔ IsGluingMap b a pr i := by
  have key : ∀ {a b : Set S₀}, IsGluingMap a b pr i → IsGluingMap b a pr i := by
    rintro a b ⟨h, hlin, hT⟩
    refine ⟨Surface.EdgeGluingSanity.isEdgeGluing_comm.1 h, hlin, fun T hT' => hT T ?_⟩
    rw [h.2.2.2.2.2.2.1]
    exact hT'
  exact ⟨key, key⟩

/-! ### Gluing maps and splitting homomorphisms -/

/-- **The splitting homomorphism.**  A homomorphism of algebras is a gluing map exactly when it
is a splitting homomorphism for the same gluing (`Skein.IsSplittingHom`). -/
theorem isGluingMap_algHom_iff (θ : StatedSkein o R r →ₐ[R] StatedSkein o₀ R r) :
    IsGluingMap a b pr θ ↔ IsSplittingHom a b pr θ := by
  constructor
  · rintro ⟨h, -, hT⟩
    exact ⟨h, fun T hT' => by rw [hT T hT', cuts_eq_lifts]⟩
  · rintro ⟨h, hT⟩
    exact ⟨h, θ.toLinearMap.isLinear, fun T hT' => by rw [cuts_eq_lifts]; exact hT T hT'⟩

/-- **A gluing map is a homomorphism of algebras.**  If every class of stated tangles has a
representative which is transverse to the arc, a gluing map is a homomorphism of algebras, the
splitting homomorphism of the cut. -/
theorem exists_algHom_of_isGluingMap (h : IsGluingMap a b pr i)
    (hrep : ∀ T : StatedSurfaceTangle I S, ∃ T' : StatedSurfaceTangle I S,
      T'.IsVerticallyTransverse (pr '' a) ∧ StatedSkein.mk o R r T' = StatedSkein.mk o R r T) :
    ∃ θ : StatedSkein o R r →ₐ[R] StatedSkein o₀ R r, IsSplittingHom a b pr θ ∧ ⇑θ = i := by
  obtain ⟨θ, hθ, he⟩ := IsSplittingHom.exists_algHom_of_linearMap h.1 (h.2.1.mk' i) hrep
    (fun T hT => by rw [IsLinearMap.mk'_apply, h.2.2 T hT, cuts_eq_lifts])
  exact ⟨θ, hθ, funext he⟩

/-- Two gluing maps of the same gluing agree on the class of every stated tangle which is
transverse to the arc. -/
theorem apply_eq_of_isGluingMap (h : IsGluingMap a b pr i) (h' : IsGluingMap a b pr i')
    (T : StatedSurfaceTangle I S) (hT : T.IsVerticallyTransverse (pr '' a)) :
    i (StatedSkein.mk o R r T) = i' (StatedSkein.mk o R r T) := by
  rw [h.2.2 T hT, h'.2.2 T hT]

/-- **Uniqueness.**  If every class of stated tangles has a representative which is transverse
to the arc, a gluing has at most one gluing map. -/
theorem eq_of_isGluingMap (h : IsGluingMap a b pr i) (h' : IsGluingMap a b pr i')
    (hrep : ∀ T : StatedSurfaceTangle I S, ∃ T' : StatedSurfaceTangle I S,
      T'.IsVerticallyTransverse (pr '' a) ∧ StatedSkein.mk o R r T' = StatedSkein.mk o R r T) :
    i = i' := by
  have key : h.2.1.mk' i = h'.2.1.mk' i' := StatedSkein.linearMap_ext o R r fun T => by
    obtain ⟨T', hT', e⟩ := hrep T
    rw [← e, IsLinearMap.mk'_apply, IsLinearMap.mk'_apply]
    exact apply_eq_of_isGluingMap h h' T' hT'
  funext x
  exact congrArg (fun f : StatedSkein o R r →ₗ[R] StatedSkein o₀ R r => f x) key

/-! ### Values -/

/-- A gluing map sends the class of the empty tangle to the class of the empty tangle: the
empty tangle is transverse to the arc and has one cut. -/
theorem map_empty_of_isGluingMap (h : IsGluingMap a b pr i) :
    i (StatedSkein.mk o R r (StatedTangle.empty I (I.boundary S) ℤˣ)) =
      StatedSkein.mk o₀ R r (StatedTangle.empty I (I.boundary S₀) ℤˣ) := by
  rw [h.2.2 _ (StatedTangle.isVerticallyTransverse_empty _), cuts_empty, finsum_mem_singleton]

/-- A gluing map sends the unit to the unit. -/
theorem map_one_of_isGluingMap (h : IsGluingMap a b pr i) : i 1 = 1 :=
  map_empty_of_isGluingMap h

/-- The sum over the cuts is the finite sum, when the cuts of a transverse tangle are listed. -/
theorem apply_mk_eq_sum_of_isGluingMap (h : IsGluingMap a b pr i)
    {T : StatedSurfaceTangle I S} (hT : T.IsVerticallyTransverse (pr '' a))
    (s : Finset (StatedSurfaceTangle I S₀)) (hs : IsGluingMap.cuts pr T = s) :
    i (StatedSkein.mk o R r T) = ∑ T₀ ∈ s, StatedSkein.mk o₀ R r T₀ := by
  rw [h.2.2 T hT, hs, finsum_mem_coe_finset]

/-- The sum over the cuts is a finite sum and never the junk value of `finsum`: a gluing map
sends the class of a transverse tangle to the sum of the classes of its cuts over the finite set
of all of them. -/
theorem exists_finset_apply_mk_eq_sum_of_isGluingMap (h : IsGluingMap a b pr i)
    {T : StatedSurfaceTangle I S} (hT : T.IsVerticallyTransverse (pr '' a)) :
    ∃ s : Finset (StatedSurfaceTangle I S₀), IsGluingMap.cuts pr T = s ∧
      i (StatedSkein.mk o R r T) = ∑ T₀ ∈ s, StatedSkein.mk o₀ R r T₀ := by
  have hs : IsGluingMap.cuts pr T = (finite_cuts pr T).toFinset :=
    (finite_cuts pr T).coe_toFinset.symm
  exact ⟨_, hs, apply_mk_eq_sum_of_isGluingMap h hT _ hs⟩

/-- **A tangle which stays away from the arc is not cut.**  A gluing map sends its class to the
class of its cut, the same tangle seen in the cut surface (when the projection sends the
boundary points outside the two arcs to boundary points). -/
theorem apply_mk_eq_of_forall_notMem (h : IsGluingMap a b pr i)
    (hb : ∀ x ∈ I.boundary S₀, x ∉ a → x ∉ b → pr x ∈ I.boundary S)
    {T : StatedSurfaceTangle I S} (hT : ∀ p ∈ T.1.1, p.1 ∉ pr '' a)
    {T₀ : StatedSurfaceTangle I S₀} (h0 : T₀ ∈ IsGluingMap.cuts pr T) :
    i (StatedSkein.mk o R r T) = StatedSkein.mk o₀ R r T₀ := by
  classical
  rw [apply_mk_eq_sum_of_isGluingMap h
    (SplittingSanity.isVerticallyTransverse_of_forall_notMem _ T hT) {T₀} ?_,
    Finset.sum_singleton]
  rw [Finset.coe_singleton]
  refine Set.eq_singleton_iff_unique_mem.2 ⟨h0, fun T₁ h1 => ?_⟩
  rw [cuts_eq_lifts] at h0 h1
  exact SplittingSanity.eq_of_mem_lifts_of_forall_notMem h.1 hb hT h1 h0

/-- **Stacks go to products.**  A gluing map sends the class of a stack of two transverse
tangles, which is the product of their classes, to the product of their images: the cuts of the
stack are the stacks of the cuts. -/
theorem apply_mk_stack_of_isGluingMap (h : IsGluingMap a b pr i)
    {T U : StatedSurfaceTangle I S} (hT : T.IsVerticallyTransverse (pr '' a))
    (hU : U.IsVerticallyTransverse (pr '' a)) :
    i (StatedSkein.mk o R r (T.stack U)) =
      i (StatedSkein.mk o R r T) * i (StatedSkein.mk o R r U) := by
  rw [h.2.2 _ (hT.stack hU), h.2.2 T hT, h.2.2 U hU, cuts_eq_lifts, cuts_eq_lifts, cuts_eq_lifts,
    IsSplittingHom.finsum_lifts_stack]

end General

/-! ### One cut for every state of the crossing points -/

section States

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}
  {o : Manifold.Orientation (𝓡∂ 2) S} {a b : Set S₀} {pr : S₀ → S}
  {T : StatedSurfaceTangle (𝓡∂ 2) S}

/-- **A transverse tangle has a cut.**  For surfaces charted over the half-plane, a stated
tangle which is transverse to the arc of an edge gluing has a cut: the sum of the gluing map is
not an empty sum. -/
theorem cuts_nonempty_of_isEdgeGluing (h : Surface.IsEdgeGluing o₀ o a b pr)
    (hT : T.IsVerticallyTransverse (pr '' a)) : (IsGluingMap.cuts pr T).Nonempty := by
  rw [cuts_eq_lifts]
  exact h.lifts_nonempty hT

/-- **The cuts are the states of the crossing points.**  For surfaces charted over the
half-plane, let `T` be a stated tangle transverse to the arc `c` of an edge gluing.  The points
of `T` over `c` are its crossing points; a state of them is a partition `Λ` of these points
into two closed sets, the points with the state `+` and those with the state `-`.  For every
such state exactly one cut of `T` carries it at its new ends: the sum over the cuts is the sum
over the states of the crossing points of the source. -/
theorem existsUnique_mem_cuts_of_isEdgeGluing (h : Surface.IsEdgeGluing o₀ o a b pr)
    (hT : T.IsVerticallyTransverse (pr '' a)) {Λ : ℤˣ → Set (S × ℝ)}
    (hΛ : IsWallLabelling (wallEnds (pr '' a) T) Λ) :
    ∃! T₀ : StatedSurfaceTangle (𝓡∂ 2) S₀, T₀ ∈ IsGluingMap.cuts pr T ∧
      wallLabels (S₀ := fun _ : Unit => S₀) (fun _ => pr) (pr '' a) (fun _ => T₀) = Λ := by
  rw [cuts_eq_lifts]
  exact h.existsUnique_mem_lifts hT hΛ

end States

/-! ### The strip cut along its middle line -/

section Strip

/-- **The cuts of an arc which crosses the arc of the gluing once.**  The map of two strips
`[0, 1] × ℝ` onto the left and the right half of one strip glues the line `x = 1` of the first
strip to the line `x = 0` of the second.  The arc across the strip, from height `h₀` with state
`ε₀` to height `h₁` with state `ε₁`, crosses the middle line once.  It has exactly two cuts:
the pair of its two halves with the state `+1` at both new ends, and the pair with the state
`-1` at both new ends.  The pairs of halves with different states at the two new ends are no
cuts, and the states `ε₀`, `ε₁` of the old ends are kept. -/
theorem cuts_stripTangle (h₀ h₁ w : ℝ) (hw : 0 < w) (ε₀ ε₁ : ℤˣ) :
    IsGluingMap.cuts (Sum.elim stripLeft stripRight) (stripTangle h₀ h₁ w hw ε₀ ε₁) =
      {sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ w hw ε₀ 1 1 ε₁,
        sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ w hw ε₀ (-1) (-1) ε₁} := by
  rw [cuts_eq_lifts, SplittingSanity.lifts_stripTangle]

/-- **The cuts of two arcs which cross the arc of the gluing.**  The arc across the strip from
height `h₀` with state `ε₀` to height `h₁` with state `ε₁`, stacked above the arc from height
`k₀` with state `δ₀` to height `k₁` with state `δ₁`, crosses the middle line twice.  Its cuts
are the pairs of halves of the upper arc with a state `μ` at both new ends, stacked above the
pairs of halves of the lower arc with a state `ν` at both new ends, for all states `μ` and `ν`:
the states of the two crossing points are chosen independently of each other. -/
theorem cuts_stack_stripTangle (h₀ h₁ k₀ k₁ w : ℝ) (hw : 0 < w) (ε₀ ε₁ δ₀ δ₁ : ℤˣ) :
    IsGluingMap.cuts (Sum.elim stripLeft stripRight)
        ((stripTangle h₀ h₁ w hw ε₀ ε₁).stack (stripTangle k₀ k₁ w hw δ₀ δ₁)) =
      range fun μ : ℤˣ × ℤˣ =>
        (sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ w hw ε₀ μ.1 μ.1 ε₁).stack
          (sumStripTangle k₀ ((k₀ + k₁) / 2) ((k₀ + k₁) / 2) k₁ w hw δ₀ μ.2 μ.2 δ₁) := by
  rw [cuts_eq_lifts, SplittingSanity.lifts_stack_stripTangle]

/-- **Two crossing points, four cuts.**  The two arcs across the strip, one stacked above the
other, have exactly four cuts: two states at each of the two crossing points. -/
theorem ncard_cuts_stack_stripTangle (h₀ h₁ k₀ k₁ w : ℝ) (hw : 0 < w) (ε₀ ε₁ δ₀ δ₁ : ℤˣ) :
    (IsGluingMap.cuts (Sum.elim stripLeft stripRight)
      ((stripTangle h₀ h₁ w hw ε₀ ε₁).stack (stripTangle k₀ k₁ w hw δ₀ δ₁))).ncard = 4 := by
  rw [cuts_eq_lifts, SplittingSanity.ncard_lifts_stack_stripTangle]

variable {R : Type*} [CommRing R] {r : Rˣ}
  {o : Manifold.Orientation ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}
  {o₀ : Manifold.Orientation ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ))}
  {i : StatedSkein o R r → StatedSkein o₀ R r}

/-- **The value on an arc which crosses the arc of the gluing once.**  Every gluing map for the
gluing of two strips to one, along the line `x = 1` of the first and the line `x = 0` of the
second, sends the class of the arc across the strip to the sum of the classes of its two cuts:
the two halves with the state `+1` at both new ends, plus the two halves with the state `-1` at
both new ends. -/
theorem apply_mk_stripTangle_of_isGluingMap
    (h : IsGluingMap (Sum.inl '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 1})
      (Sum.inr '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 0}) (Sum.elim stripLeft stripRight) i)
    (h₀ h₁ w : ℝ) (hw : 0 < w) (ε₀ ε₁ : ℤˣ) :
    i (StatedSkein.mk o R r (stripTangle h₀ h₁ w hw ε₀ ε₁)) =
      StatedSkein.mk o₀ R r
          (sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ w hw ε₀ 1 1 ε₁) +
        StatedSkein.mk o₀ R r
          (sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ w hw ε₀ (-1) (-1) ε₁) := by
  have hT : (stripTangle h₀ h₁ w hw ε₀ ε₁).IsVerticallyTransverse
      (Sum.elim stripLeft stripRight '' (Sum.inl '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 1})) := by
    rw [image_image]
    show (stripTangle h₀ h₁ w hw ε₀ ε₁).IsVerticallyTransverse
      (stripLeft '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 1})
    rw [stripLeft_image_line_one]
    exact stripTangle_isVerticallyTransverse ⟨by norm_num, by norm_num⟩ hw ε₀ ε₁
  rw [h.2.2 _ hT, cuts_stripTangle,
    finsum_mem_pair (SplittingSanity.sumStripTangle_one_ne_neg_one h₀ h₁ w hw ε₀ ε₁)]

/-- **The value on two arcs which cross the arc of the gluing.**  Every gluing map for the
gluing of two strips to one sends the class of two arcs across the strip, one stacked above the
other, to the sum over the states `μ` and `ν` of the two crossing points of the class of the cut
with these states.  There are four terms, the states of the two crossing points being
independent. -/
theorem apply_mk_stack_stripTangle_of_isGluingMap
    (h : IsGluingMap (Sum.inl '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 1})
      (Sum.inr '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 0}) (Sum.elim stripLeft stripRight) i)
    (h₀ h₁ k₀ k₁ w : ℝ) (hw : 0 < w) (ε₀ ε₁ δ₀ δ₁ : ℤˣ) :
    i (StatedSkein.mk o R r
        ((stripTangle h₀ h₁ w hw ε₀ ε₁).stack (stripTangle k₀ k₁ w hw δ₀ δ₁))) =
      ∑ μ : ℤˣ, ∑ ν : ℤˣ, StatedSkein.mk o₀ R r
        ((sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ w hw ε₀ μ μ ε₁).stack
          (sumStripTangle k₀ ((k₀ + k₁) / 2) ((k₀ + k₁) / 2) k₁ w hw δ₀ ν ν δ₁)) := by
  have hc : Sum.elim stripLeft stripRight ''
      (Sum.inl '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 1}) = {z | (z.1 : ℝ) = 1 / 2} := by
    rw [image_image]
    exact stripLeft_image_line_one
  have hT : ((stripTangle h₀ h₁ w hw ε₀ ε₁).stack
      (stripTangle k₀ k₁ w hw δ₀ δ₁)).IsVerticallyTransverse
      (Sum.elim stripLeft stripRight '' (Sum.inl '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 1})) := by
    rw [hc]
    exact SplittingSanity.isVerticallyTransverse_stack
      (stripTangle_isVerticallyTransverse ⟨by norm_num, by norm_num⟩ hw ε₀ ε₁)
      (stripTangle_isVerticallyTransverse ⟨by norm_num, by norm_num⟩ hw δ₀ δ₁)
  rw [h.2.2 _ hT, cuts_stack_stripTangle,
    finsum_mem_range
      (SplittingSanity.injective_stack_sumStripTangle h₀ h₁ k₀ k₁ w hw ε₀ ε₁ δ₀ δ₁),
    finsum_eq_sum_of_fintype, Fintype.sum_prod_type]

end Strip

end Skein.GluingMapSanity

/-! ### A gluing map exists, and only one -/

namespace Skein.GluingMapSanity

open Set
open scoped Manifold ContDiff

universe u

section Existence

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}
  {o : Manifold.Orientation (𝓡∂ 2) S} {R : Type*} [CommRing R] {r : Rˣ} {a b : Set S₀}
  {pr : S₀ → S}

/-- **Every gluing has exactly one gluing map.**  For surfaces charted over the half-plane and
every gluing of two boundary arcs, there is exactly one gluing map: the state sum over the cuts
does not depend on the transverse tangle in its class, every class has a transverse
representative, and so the formula defines one linear map.  It is the splitting homomorphism of
the cut. -/
theorem existsUnique_isGluingMap_of_isEdgeGluing (h : Surface.IsEdgeGluing o₀ o a b pr) :
    ∃! i : StatedSkein o R r → StatedSkein o₀ R r, IsGluingMap a b pr i := by
  have := h.t2Space
  have := h.secondCountableTopology
  have hrep : ∀ T : StatedSurfaceTangle (𝓡∂ 2) S, ∃ T' : StatedSurfaceTangle (𝓡∂ 2) S,
      T'.IsVerticallyTransverse (pr '' a) ∧
        StatedSkein.mk o R r T' = StatedSkein.mk o R r T := by
    intro T
    obtain ⟨T', hiso, hT'⟩ :=
      StatedTangle.exists_isotopicB_isWallTransverse (by simp) o h.isWallCurve T
    refine ⟨T', (StatedTangle.isWallTransverse_iff h.isPreconnected_image T').1 hT', ?_⟩
    unfold StatedSkein.mk
    rw [Quot.sound hiso]
  obtain ⟨θ, hθ, -⟩ := h.existsUnique_isSplittingHom (R := R) (r := r)
  have hi : IsGluingMap a b pr θ := (isGluingMap_algHom_iff θ).2 hθ
  exact ⟨θ, hi, fun i' hi' => eq_of_isGluingMap hi' hi hrep⟩

/-- **The plane cut along a line has its gluing map.**  Two closed half-planes are glued along
their boundary lines to the plane, the second one after a half turn.  For this gluing a gluing
map exists, from the stated skein algebra of the plane to that of the two half-planes, and it is
the only one: the relation holds for a real gluing, with nothing assumed. -/
theorem existsUnique_isGluingMap_halfPlanes
    (w : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))))) :
    ∃! i : StatedSkein
          (Manifold.OverHalfSpace.orientation 2 (Manifold.Orientation.ofModel (𝓡 2) w)) R r →
        StatedSkein ((Manifold.Orientation.ofModel (𝓡∂ 2) w).sum
          (Manifold.Orientation.ofModel (𝓡∂ 2) w)) R r,
      IsGluingMap (Sum.inl '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
        (Sum.inr '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
        (Manifold.OverHalfSpace.diffeomorph 2 (EuclideanSpace ℝ (Fin 2)) ∞ ∘
          Sum.elim (fun x : EuclideanHalfSpace 2 => (x.val : EuclideanSpace ℝ (Fin 2)))
            (fun x : EuclideanHalfSpace 2 => -(x.val : EuclideanSpace ℝ (Fin 2)))) i :=
  existsUnique_isGluingMap_of_isEdgeGluing
    (Surface.EdgeGluingSanity.isEdgeGluing_halfPlanes_overHalfSpace w)

end Existence

end Skein.GluingMapSanity
