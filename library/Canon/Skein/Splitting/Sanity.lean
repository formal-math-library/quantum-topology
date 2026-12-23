/-
Tests for the splitting homomorphism and the decomposition of stated skein algebras.
-/
import Canon.Skein.Splitting
import Canon.Skein.TangleMonoid
import Canon.Lemmas.Skein.StripGluing
import Canon.Lemmas.Skein.HalfPlaneBand
import Canon.Lemmas.Skein.StatedAlgebra
import Canon.Lemmas.Skein.StripCut
import Canon.Lemmas.Skein.JointTransverse
import Canon.Lemmas.Skein.StripJointTransverse
import Canon.Lemmas.Skein.MixedBand
import Canon.Lemmas.Skein.TriangleCut
import Canon.Lemmas.Skein.TurnedBand
import Canon.Lemmas.Surface.IdealRealization.SmoothTriangulation
import Canon.Surface.IdealTriangulation.Smooth.Sanity
import Canon.QuantumTrace.Trace.Sanity
import Canon.Skein.Splitting.Witnesses.Square
import Canon.Skein.Splitting.Witnesses.StripHalves
import Canon.Lemmas.Skein.Cut.SplittingHom
import Canon.Lemmas.Skein.Cut.CommuteCuts
import Canon.Lemmas.Skein.Cut.LiftCount
import Canon.Lemmas.QuantumTrace.StatedTraceExists

/-!
# Tests for `Skein.IsSplittingHom` and `Skein.IsTriangularDecomposition`

The tests first look at what the two notions say.  A splitting homomorphism carries its gluing,
so there is none along the identity map; it is determined on the tangles that are vertically
transverse to the arc; and its formula gives the right value on the empty tangle, whose only lift
is the empty tangle.  The existence of a splitting homomorphism for a real cut is the splitting
theorem of the sources; it is in the last section.

For the decomposition into pieces the same is done, and one case is worked out in full: for the
trivial cut of a surface into one piece, itself, the decomposition homomorphism is the
identification of the stated skein algebra with its one-fold tensor power, and nothing else.

For the cut of the strip along its middle line the lifts are worked out: the arc across the
strip has two lifts, one for each state of its crossing point, and two arcs stacked on each other
have four, the states of the two crossing points being independent; a splitting homomorphism
sends their classes to the sums of these lifts.  Stacking is compatible with lifts and with
vertical transversality.

The state sum of the decomposition is tested for any family of pieces that cuts a surface
(`Skein.IsTriangularDecomposition.StateSum`), where examples are at hand: the trivial cut, the
cut of the strip along its middle line, a surface with two boundary edges glued.  The state sum
is asked of the tangles that are vertically transverse to all the cuts at once, in one
parametrisation of their bands (`Skein.StatedTangle.IsJointlyVerticallyTransverse`); where there
is one cut, as in these examples, in the folded triangle and in the square, this is vertical
transversality to that cut, and the tests say it so.  Parallel arcs across the strip are
vertically transverse to any number of vertical lines at once.  Transversality to each cut
separately is a weaker condition on a tangle: a closed band can be vertically transverse to each
of two cuts and not to both at once.  Such a band need not have a lift: the strip is cut into
three strips along two vertical lines, and a closed band that is turned over between the two
lines is vertically transverse to each of them and has no lift to the three strips, so the
formula of the state sum, asked of this band, would be the empty sum.

Then comes the case of the sources: the characteristic maps of the faces of an ideal
triangulation cut the surface into ideal triangles along its interior edges, and the triangular
decomposition for the triangulation is the map given by the state sum on the stated tangles that
are vertically transverse to all the interior edges at once; for one triangle it is the
identification of the stated skein algebra with its one-fold tensor power.

Real triangulations with glued faces follow.  Every finite gluing pattern of triangles gives a
smooth oriented surface with an ideal triangulation; the characteristic maps of its faces exist,
and the triangular decomposition is the state sum across the glued edges, while for the reversed
orientation there is none.  In every lift of a tangle the two sides of a glued edge carry the
same states.  The folded triangle, one triangle with two of its sides glued to each other, is
written out: its face is not embedded, and it is cut along the glued edge.

The last section is a triangulation with two faces glued to each other, the square cut by its
diagonal.  The characteristic maps of its two faces both send a side of the triangle onto the
diagonal and meet exactly there, and the triangular decomposition of the square is the state sum
on the stated tangles that are vertically transverse to the diagonal.  The arc across the
diagonal has two lifts to the faces, one for each state at the diagonal, and every triangular
decomposition of the square sends its class to the sum of the two tensor products of the classes
of its pieces; an arc that stays in one face has one lift, and its class goes to the class of
its copy in that face, tensor the unit.  With the reversed orientation the square has no
triangular decomposition.

The last section is the theorems of the sources, as far as they are proved.  Every gluing of two
boundary edges has exactly one splitting homomorphism, and the splitting homomorphisms of cuts
along two disjoint arcs commute; every smooth ideal triangulation with finitely many faces has
exactly one triangular decomposition, and so has the square, with the value above on the arc
across its diagonal.  For every gluing of
two boundary edges the lifts are counted: a stated tangle that is vertically transverse to the
glued arc meets it in `k` vertical segments and has exactly `2 ^ k` lifts, so that the sum over
its lifts has `2 ^ k` terms and is never the empty sum.  The plane cut along a line into two
half-planes is an instance.

One cut is worked out with nothing assumed: the bigon cut along its middle line into two bigons.
The strip is a punctured bordered surface, the half-plane without the origin in polar
coordinates, and its two halves glue two boundary edges of two strips.  This cut has exactly one
splitting homomorphism; its values on one arc and on two arcs across the strip are the sums of
two and of four lifts found before; it is injective; and, followed by the identification of the
stated skein module of two strips with the tensor square, it is the coproduct of the stated
skein algebra of the bigon.  That the splitting homomorphism of every cut and the triangular
decomposition are injective is not shown.
-/

namespace Skein.SplittingSanity

open Set
open scoped Manifold ContDiff TensorProduct

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S S₀ : Type u} [TopologicalSpace S] [ChartedSpace H S] [TopologicalSpace S₀] [ChartedSpace H S₀]

/-! ### Tangles without points, and the ends of a tangle -/

/-- A stated tangle without points is the empty tangle. -/
theorem eq_empty_of_bandSet_eq_empty {X : Set S} {L : Type*} (T : StatedTangle I X L)
    (h : T.1.1 = ∅) : T = StatedTangle.empty I X L := by
  obtain ⟨n, m, c, a, σ, -, hB, he⟩ := T.2
  rw [hB] at h
  obtain ⟨rfl, rfl⟩ := (HalfPlaneBand.bandSystemSet_eq_empty_iff c a).1 h
  have he' : T.1.2 = fun _ => ∅ := by
    rw [he]
    funext l
    ext p
    simp only [bandEnds, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨j, -⟩
    exact j.elim0
  exact Subtype.ext (Prod.ext (hB.trans h) he')

/-- The ends of a stated tangle lie over its end locus. -/
theorem fst_mem_of_mem_label {X : Set S} {L : Type*} (T : StatedTangle I X L) {l : L}
    {p : S × ℝ} (hp : p ∈ T.1.2 l) : p.1 ∈ X := by
  obtain ⟨n, m, c, a, σ, h, -, he⟩ := T.2
  rw [he] at hp
  obtain ⟨j, s, hs, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := hp
  · exact (h.2.1 j 0 (by simp) s hs).1
  · exact (h.2.1 j 1 (by simp) s hs).1

/-- The empty tangle is vertically transverse to every subset of the surface. -/
theorem isVerticallyTransverse_empty [IsManifold I ∞ S] (c : Set S) :
    (StatedTangle.empty I (I.boundary S) ℤˣ).IsVerticallyTransverse c := by
  obtain ⟨n, m, cl, a, σ, ht, hB, he⟩ := (StatedTangle.empty I (I.boundary S) ℤˣ).2
  have h0 : bandSystemSet cl a = ∅ := hB.symm
  refine ⟨n, m, cl, a, σ, ht, Prod.ext hB he, fun i p hp _ => ?_, fun j p hp _ => ?_,
    fun p hp => (hp : p ∈ (∅ : Set (S × ℝ))).elim⟩
  · have : cl i p ∈ bandSystemSet cl a := Or.inl ⟨i, p.1, p.2, abs_le.2 hp, rfl⟩
    rw [h0] at this
    exact this.elim
  · have : a j p ∈ bandSystemSet cl a := Or.inr (mem_iUnion.2 ⟨j, p, hp, rfl⟩)
    rw [h0] at this
    exact this.elim

omit [ChartedSpace H S] in
/-- The pieces of a cut cover the surface. -/
theorem exists_eq_of_isCutFamily {F : Type*} {χ : F → S₀ → S} (h : IsCutFamily I χ) (s : S) :
    ∃ f x, χ f x = s := by
  obtain ⟨p, hp⟩ := h.1.surjective s
  exact ⟨p.1, p.2, hp⟩

/-- The identity map cuts a surface into one piece, itself. -/
theorem isCutFamily_unit_id : IsCutFamily I (fun _ : Unit => (id : S → S)) := by
  refine ⟨?_, fun f g x y h => Or.inl ⟨Subsingleton.elim _ _, h⟩⟩
  refine IsOpenMap.isQuotientMap ?_ ?_ ?_
  · exact isOpenMap_sigma.2 fun _ => IsOpenMap.id
  · exact continuous_sigma fun _ => continuous_id
  · exact fun s => ⟨⟨(), s⟩, rfl⟩

/-- For the trivial cut, the only lift of a stated tangle is the tangle itself. -/
theorem isFaceLift_unit_id_iff {X : Set S} {L : Type*} (T : StatedTangle I X L)
    (T₀ : Unit → StatedTangle I X L) :
    StatedTangle.IsFaceLift (fun _ : Unit => (id : S → S)) T T₀ ↔ T₀ = fun _ => T := by
  constructor
  · rintro ⟨h1, h2, -⟩
    funext u
    refine Subtype.ext (Prod.ext ?_ (funext fun l => Set.ext fun p => ?_))
    · rw [h1 u, Prod.map_id, preimage_id]
    · by_cases hp : p.1 ∈ X
      · exact h2 u l p hp
      · exact ⟨fun h => absurd (fst_mem_of_mem_label _ h) hp,
          fun h => absurd (fst_mem_of_mem_label _ h) hp⟩
  · rintro rfl
    refine ⟨fun _ => ?_, fun _ l p _ => Iff.rfl, fun _ _ l p q hpq hh => ?_⟩
    · rw [Prod.map_id, preimage_id]
    · have : p = q := Prod.ext hpq hh
      rw [this]

/-! ### Stacked tangles: products, their lifts and vertical transversality -/

/-- A point lies in the image of a set under a change of heights `g` exactly when it is
`(x, g t)` for a point `(x, t)` of the set. -/
theorem mem_image_prodMap_id {M : Type*} {g : ℝ → ℝ} {B : Set (M × ℝ)} {p : M × ℝ} :
    p ∈ Prod.map (id : M → M) g '' B ↔ ∃ t, g t = p.2 ∧ (p.1, t) ∈ B := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.2, rfl, hq⟩
  · rintro ⟨t, ht, hB⟩
    exact ⟨(p.1, t), hB, Prod.ext rfl ht⟩

/-- **Cutting a product.**  If the family `T₀` is a lift of the tangle `T` to the pieces of a
cut and the family `U₀` is a lift of the tangle `U`, then the family of the `T₀ f` stacked above
the `U₀ f` is a lift of `T` stacked above `U`. -/
theorem isFaceLift_stack {L F : Type*} {X : Set S} {X₀ : Set S₀} {χ : F → S₀ → S}
    {T U : StatedTangle I X L} {T₀ U₀ : F → StatedTangle I X₀ L}
    (hT : StatedTangle.IsFaceLift χ T T₀) (hU : StatedTangle.IsFaceLift χ U U₀) :
    StatedTangle.IsFaceLift χ (T.stack U) fun f => (T₀ f).stack (U₀ f) := by
  refine ⟨fun f => ?_, fun f l p hp => ?_, fun f g l p q hj hh => ?_⟩
  · ext p
    show p ∈ Prod.map id Height.up '' (T₀ f).1.1 ∪ Prod.map id Height.down '' (U₀ f).1.1 ↔
      (χ f p.1, p.2) ∈ Prod.map id Height.up '' T.1.1 ∪ Prod.map id Height.down '' U.1.1
    rw [mem_union, mem_union, mem_image_prodMap_id, mem_image_prodMap_id, mem_image_prodMap_id,
      mem_image_prodMap_id, hT.1 f, hU.1 f]
    rfl
  · show p ∈ Prod.map id Height.up '' (T₀ f).1.2 l ∪ Prod.map id Height.down '' (U₀ f).1.2 l ↔
      (χ f p.1, p.2) ∈ Prod.map id Height.up '' T.1.2 l ∪ Prod.map id Height.down '' U.1.2 l
    rw [mem_union, mem_union, mem_image_prodMap_id, mem_image_prodMap_id, mem_image_prodMap_id,
      mem_image_prodMap_id]
    exact or_congr (exists_congr fun t => and_congr_right fun _ => hT.2.1 f l (p.1, t) hp)
      (exists_congr fun t => and_congr_right fun _ => hU.2.1 f l (p.1, t) hp)
  · show p ∈ Prod.map id Height.up '' (T₀ f).1.2 l ∪ Prod.map id Height.down '' (U₀ f).1.2 l ↔
      q ∈ Prod.map id Height.up '' (T₀ g).1.2 l ∪ Prod.map id Height.down '' (U₀ g).1.2 l
    rw [mem_union, mem_union, mem_image_prodMap_id, mem_image_prodMap_id, mem_image_prodMap_id,
      mem_image_prodMap_id, hh]
    exact or_congr
      (exists_congr fun t => and_congr_right fun _ => hT.2.2 f g l (p.1, t) (q.1, t) hj rfl)
      (exists_congr fun t => and_congr_right fun _ => hU.2.2 f g l (p.1, t) (q.1, t) hj rfl)

/-- A band that crosses `c × ℝ` vertically and transversally still does so after an increasing
change of heights. -/
theorem isVerticalCrossing_push {c : Set S} {b : ℝ × ℝ → S × ℝ} {p : ℝ × ℝ} {g : ℝ → ℝ}
    (hg : StrictMono g) (h : IsVerticalCrossing I c b p) :
    IsVerticalCrossing I c (Prod.map (id : S → S) g ∘ b) p :=
  ⟨h.1, fun _ hs _ hs' hss' => hg (h.2.1 hs hs' hss'), h.2.2⟩

/-- **Vertical transversality passes to products.**  If two stated tangles are vertically
transverse to `c`, so is the first stacked above the second: the two layers keep their vertical
framing over `c`, and no height of the upper layer is a height of the lower one. -/
theorem isVerticallyTransverse_stack [IsManifold I ∞ S] {c : Set S}
    {T U : StatedSurfaceTangle I S}
    (hT : T.IsVerticallyTransverse c) (hU : U.IsVerticallyTransverse c) :
    (T.stack U).IsVerticallyTransverse c := by
  obtain ⟨n₁, m₁, cl₁, a₁, σ₁, hp₁, e₁, hc₁, ha₁, hd₁⟩ := hT
  obtain ⟨n₂, m₂, cl₂, a₂, σ₂, hp₂, e₂, hc₂, ha₂, hd₂⟩ := hU
  have eT1 : T.1.1 = bandSystemSet cl₁ a₁ := congrArg Prod.fst e₁
  have eT2 : T.1.2 = bandEnds a₁ σ₁ := congrArg Prod.snd e₁
  have eU1 : U.1.1 = bandSystemSet cl₂ a₂ := congrArg Prod.fst e₂
  have eU2 : U.1.2 = bandEnds a₂ σ₂ := congrArg Prod.snd e₂
  refine ⟨n₁ + n₂, m₁ + m₂,
    Fin.append (fun i => Prod.map (id : S → S) Height.up ∘ cl₁ i)
      (fun i => Prod.map (id : S → S) Height.down ∘ cl₂ i),
    Fin.append (fun j => Prod.map (id : S → S) Height.up ∘ a₁ j)
      (fun j => Prod.map (id : S → S) Height.down ∘ a₂ j), Fin.append σ₁ σ₂,
    TangleStack.isTangleParam_layers hp₁ hp₂ Height.contDiff_up Height.deriv_up_pos
      Height.contDiff_down Height.deriv_down_pos (fun p _ q _ => Height.up_ne_down p.2 q.2),
    ?_, ?_, ?_, ?_⟩
  · refine Prod.ext ?_ (funext fun l => ?_)
    · show Prod.map id Height.up '' T.1.1 ∪ Prod.map id Height.down '' U.1.1 = _
      rw [TangleStack.bandSystemSet_append, TangleStack.bandSystemSet_comp,
        TangleStack.bandSystemSet_comp, eT1, eU1]
    · show Prod.map id Height.up '' T.1.2 l ∪ Prod.map id Height.down '' U.1.2 l =
        bandEnds (Fin.append _ _) (Fin.append σ₁ σ₂) l
      rw [TangleStack.bandEnds_append, TangleStack.bandEnds_comp, TangleStack.bandEnds_comp,
        eT2, eU2]
  · intro i
    induction i using Fin.addCases with
    | left i =>
      intro p hp hc
      rw [Fin.append_left] at hc ⊢
      exact isVerticalCrossing_push Height.strictMono_up (hc₁ i p hp hc)
    | right i =>
      intro p hp hc
      rw [Fin.append_right] at hc ⊢
      exact isVerticalCrossing_push Height.strictMono_down (hc₂ i p hp hc)
  · intro j
    induction j using Fin.addCases with
    | left j =>
      intro p hp hc
      rw [Fin.append_left] at hc ⊢
      exact isVerticalCrossing_push Height.strictMono_up (ha₁ j p hp hc)
    | right j =>
      intro p hp hc
      rw [Fin.append_right] at hc ⊢
      exact isVerticalCrossing_push Height.strictMono_down (ha₂ j p hp hc)
  · intro p hp q hq hpc hqc hh
    have hp' : p ∈ Prod.map id Height.up '' T.1.1 ∪ Prod.map id Height.down '' U.1.1 := hp
    have hq' : q ∈ Prod.map id Height.up '' T.1.1 ∪ Prod.map id Height.down '' U.1.1 := hq
    rcases hp' with hp' | hp' <;> rcases hq' with hq' | hq'
    · obtain ⟨t, ht, hpT⟩ := mem_image_prodMap_id.1 hp'
      obtain ⟨t', ht', hqT⟩ := mem_image_prodMap_id.1 hq'
      obtain rfl : t = t' := Height.injective_up (ht.trans (hh.trans ht'.symm))
      exact Prod.ext (Prod.mk.inj (hd₁ _ hpT _ hqT hpc hqc rfl)).1 hh
    · obtain ⟨t, ht, -⟩ := mem_image_prodMap_id.1 hp'
      obtain ⟨t', ht', -⟩ := mem_image_prodMap_id.1 hq'
      exact absurd (ht.trans (hh.trans ht'.symm)) (Height.up_ne_down t t')
    · obtain ⟨t, ht, -⟩ := mem_image_prodMap_id.1 hp'
      obtain ⟨t', ht', -⟩ := mem_image_prodMap_id.1 hq'
      exact absurd (ht'.trans (hh.symm.trans ht.symm)) (Height.up_ne_down t' t)
    · obtain ⟨t, ht, hpT⟩ := mem_image_prodMap_id.1 hp'
      obtain ⟨t', ht', hqT⟩ := mem_image_prodMap_id.1 hq'
      obtain rfl : t = t' := Height.injective_down (ht.trans (hh.trans ht'.symm))
      exact Prod.ext (Prod.mk.inj (hd₂ _ hpT _ hqT hpc hqc rfl)).1 hh

omit [ChartedSpace H S] [TopologicalSpace S] in
/-- **One label along a vertical segment of ends.**  If the points `(x, g s)`, for `s` within
`w` of `m` and a continuous change of heights `g`, are boundary points of the bands of a stated
tangle, they all carry the label of the point `(x, g m)`. -/
theorem eq_label_of_segment {L : Type*} [T2Space S₀] {X : Set S₀} (K : StatedTangle I X L)
    {x : S₀}
    (hx : x ∈ I.boundary S₀) {g : ℝ → ℝ} (hg : Continuous g) {m w : ℝ}
    (hV : ∀ s, |s - m| ≤ w → (x, g s) ∈ K.1.1) {μ : L} (hμ : (x, g m) ∈ K.1.2 μ)
    {t : ℝ} (ht : |t - m| ≤ w) {l : L} (hl : (x, g t) ∈ K.1.2 l) : l = μ := by
  have hw : 0 ≤ w := (abs_nonneg _).trans ht
  have hpre : IsPreconnected ((fun s => (x, g s)) '' Icc (m - w) (m + w)) :=
    isPreconnected_Icc.image _ (continuous_const.prodMk hg).continuousOn
  have hsub : (fun s => (x, g s)) '' Icc (m - w) (m + w) ⊆
      K.1.1 ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S₀ × ℝ) := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨hV s (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩),
      TangleStack.mem_boundary_prod_real_iff.2 hx⟩
  have hm : (x, g m) ∈ (fun s => (x, g s)) '' Icc (m - w) (m + w) :=
    ⟨m, ⟨by linarith, by linarith⟩, rfl⟩
  have ht' : (x, g t) ∈ (fun s => (x, g s)) '' Icc (m - w) (m + w) :=
    ⟨t, ⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩, rfl⟩
  have hl' : (x, g m) ∈ K.1.2 l := (K.mem_ends_iff_of_isPreconnected hpre hsub hm ht' l).2 hl
  exact (K.existsUnique_mem_ends (hsub hm).1 (hsub hm).2).unique hl' hμ

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] [IsManifold I ∞ S₀]
  {o : Manifold.Orientation I S} {o₀ : Manifold.Orientation I S₀}
  {R : Type*} [CommRing R] {r : Rˣ}

/-! ### The lifts of a tangle -/

omit [FiniteDimensional ℝ E] in
/-- **What a lift is.**  A stated tangle `T₀` of the cut surface is a lift of the stated tangle
`T` along `pr` exactly when its band set is the preimage of that of `T`, its ends over the
boundary of `S` keep their states, and two of its ends that `pr` glues to each other have the
same state. -/
theorem mem_lifts_iff {pr : S₀ → S} {T : StatedSurfaceTangle I S}
    {T₀ : StatedSurfaceTangle I S₀} :
    T₀ ∈ IsSplittingHom.lifts pr T ↔
      T₀.1.1 = Prod.map pr id ⁻¹' T.1.1 ∧
      (∀ l, ∀ p : S₀ × ℝ, pr p.1 ∈ I.boundary S → (p ∈ T₀.1.2 l ↔ (pr p.1, p.2) ∈ T.1.2 l)) ∧
      ∀ l, ∀ p p' : S₀ × ℝ, pr p.1 = pr p'.1 → p.2 = p'.2 → (p ∈ T₀.1.2 l ↔ p' ∈ T₀.1.2 l) :=
  ⟨fun h => ⟨h.1 (), h.2.1 (), h.2.2 () ()⟩,
    fun h => ⟨fun _ => h.1, fun _ => h.2.1, fun _ _ => h.2.2⟩⟩

omit [FiniteDimensional ℝ E] in
/-- The lifts along one map are the lifts to the pieces of the cut with this one piece. -/
theorem mem_lifts_iff_unit {pr : S₀ → S} {T : StatedSurfaceTangle I S}
    {T₀ : Unit → StatedSurfaceTangle I S₀} :
    T₀ ∈ IsTriangularDecomposition.lifts (fun _ : Unit => pr) T ↔
      T₀ () ∈ IsSplittingHom.lifts pr T :=
  Iff.rfl

omit [FiniteDimensional ℝ E] in
/-- Along a map that glues two boundary components in the sense used for tangles, the lifts of a
stated tangle are the stated tangles that glue to it (`Skein.StatedTangle.IsSelfGluing`). -/
theorem mem_lifts_iff_isSelfGluing {pr : S₀ → S} (hpr : IsBoundarySelfGluing I pr)
    {T : StatedSurfaceTangle I S} {T₀ : StatedSurfaceTangle I S₀} :
    T₀ ∈ IsSplittingHom.lifts pr T ↔ StatedTangle.IsSelfGluing pr T T₀ :=
  mem_lifts_iff.trans ⟨fun h => ⟨hpr, h⟩, fun h => h.2⟩

omit [FiniteDimensional ℝ E] in
/-- The empty tangle has one lift along any map, the empty tangle. -/
theorem lifts_empty (pr : S₀ → S) :
    IsSplittingHom.lifts pr (StatedTangle.empty I (I.boundary S) ℤˣ) =
      {StatedTangle.empty I (I.boundary S₀) ℤˣ} := by
  ext T₀
  constructor
  · intro h
    exact eq_empty_of_bandSet_eq_empty T₀ (by rw [(mem_lifts_iff.1 h).1]; rfl)
  · rintro rfl
    exact mem_lifts_iff.2 ⟨rfl, fun _ _ _ => Iff.rfl, fun _ _ _ _ _ => Iff.rfl⟩

omit [FiniteDimensional ℝ E] in
/-- **The lifts of a product.**  A lift of `T` stacked above a lift of `U` is a lift of `T`
stacked above `U`: the products of the lifts of two stated tangles are lifts of their product,
as they must be for a sum over lifts that is multiplicative. -/
theorem stack_mem_lifts {pr : S₀ → S} {T U : StatedSurfaceTangle I S}
    {T₀ U₀ : StatedSurfaceTangle I S₀} (hT : T₀ ∈ IsSplittingHom.lifts pr T)
    (hU : U₀ ∈ IsSplittingHom.lifts pr U) :
    T₀.stack U₀ ∈ IsSplittingHom.lifts pr (T.stack U) :=
  isFaceLift_stack hT hU

omit [FiniteDimensional ℝ E] in
/-- The same for the lifts to the pieces of a cut: the families of lifts of two stated tangles,
stacked piece by piece, are lifts of the product. -/
theorem stack_mem_faceLifts {F : Type*} {χ : F → S₀ → S} {T U : StatedSurfaceTangle I S}
    {T₀ U₀ : F → StatedSurfaceTangle I S₀} (hT : T₀ ∈ IsTriangularDecomposition.lifts χ T)
    (hU : U₀ ∈ IsTriangularDecomposition.lifts χ U) :
    (fun f => (T₀ f).stack (U₀ f)) ∈ IsTriangularDecomposition.lifts χ (T.stack U) :=
  isFaceLift_stack hT hU

omit [FiniteDimensional ℝ E] in
/-- **Two lifts differ only at the new ends.**  Two lifts of one stated tangle that have the same
states at the ends that are not over the boundary of the glued surface are equal. -/
theorem eq_of_mem_lifts_of_forall {pr : S₀ → S} {T : StatedSurfaceTangle I S}
    {K K' : StatedSurfaceTangle I S₀} (hK : K ∈ IsSplittingHom.lifts pr T)
    (hK' : K' ∈ IsSplittingHom.lifts pr T)
    (h : ∀ l, ∀ p ∈ K.1.2 l, pr p.1 ∉ I.boundary S → p ∈ K'.1.2 l) : K = K' := by
  obtain ⟨hB₁, hb₁, -⟩ := mem_lifts_iff.1 hK
  obtain ⟨hB₂, hb₂, -⟩ := mem_lifts_iff.1 hK'
  have hB : K.1.1 = K'.1.1 := hB₁.trans hB₂.symm
  have key : ∀ l, K.1.2 l ⊆ K'.1.2 l := by
    intro l p hp
    by_cases hb : pr p.1 ∈ I.boundary S
    · exact (hb₂ l p hb).2 ((hb₁ l p hb).1 hp)
    · exact h l p hp hb
  refine Subtype.ext (Prod.ext hB (funext fun l => Subset.antisymm (key l) fun p hp => ?_))
  have hp' := K'.ends_subset_inter_boundary l hp
  obtain ⟨l', hl', -⟩ := K.existsUnique_mem_ends (hB ▸ hp'.1) hp'.2
  have e : l' = l := (K'.existsUnique_mem_ends hp'.1 hp'.2).unique (key l' hl') hp
  rwa [← e]

/-! ### The splitting homomorphism -/

/-- A splitting homomorphism carries the gluing of the two boundary edges. -/
theorem isEdgeGluing_of_isSplittingHom {a b : Set S₀} {pr : S₀ → S}
    {θ : StatedSkein o R r →ₐ[R] StatedSkein o₀ R r} (h : IsSplittingHom a b pr θ) :
    Surface.IsEdgeGluing o₀ o a b pr :=
  h.1

/-- A splitting homomorphism is for an oriented gluing: the differential of its projection
carries the orientation of the cut surface to the orientation of the glued surface. -/
theorem preserves_of_isSplittingHom {a b : Set S₀} {pr : S₀ → S}
    {θ : StatedSkein o R r →ₐ[R] StatedSkein o₀ R r} (h : IsSplittingHom a b pr θ) :
    o₀.Preserves o pr :=
  h.1.2.2.2.2.1

/-- The orientations matter: if there is a splitting homomorphism for a projection, there is none
for the same projection when the orientation of the glued surface is reversed. -/
theorem not_isSplittingHom_neg {a b : Set S₀} {pr : S₀ → S}
    {θ : StatedSkein o R r →ₐ[R] StatedSkein o₀ R r} (h : IsSplittingHom a b pr θ)
    (θ' : StatedSkein (-o) R r →ₐ[R] StatedSkein o₀ R r) : ¬ IsSplittingHom a b pr θ' :=
  fun h' => Surface.EdgeGluingSanity.not_isEdgeGluing_neg h.1 h'.1

/-- The identity map glues nothing: no homomorphism is a splitting homomorphism along it. -/
theorem not_isSplittingHom_id (a b : Set S) (θ : StatedSkein o R r →ₐ[R] StatedSkein o R r) :
    ¬ IsSplittingHom a b (id : S → S) θ := by
  rintro ⟨⟨-, -, hab, -, -, -, himg, -⟩, -⟩
  exact hab (by simpa using himg)

/-- The same on the closed half-plane, over every ring of coefficients. -/
theorem not_isSplittingHom_halfPlane_id (R : Type*) [CommRing R] (r : Rˣ)
    (a b : Set (EuclideanHalfSpace 2))
    (θ : StatedSkein halfPlaneOrientation R r →ₐ[R] StatedSkein halfPlaneOrientation R r) :
    ¬ IsSplittingHom a b (id : EuclideanHalfSpace 2 → EuclideanHalfSpace 2) θ :=
  not_isSplittingHom_id a b θ

/-- Two splitting homomorphisms of the same cut agree on the class of every stated tangle that
is vertically transverse to the arc. -/
theorem apply_eq_of_isSplittingHom {a b : Set S₀} {pr : S₀ → S}
    {θ θ' : StatedSkein o R r →ₐ[R] StatedSkein o₀ R r} (h : IsSplittingHom a b pr θ)
    (h' : IsSplittingHom a b pr θ') (T : StatedTangle I (I.boundary S) ℤˣ)
    (hT : T.IsVerticallyTransverse (pr '' a)) :
    θ (StatedSkein.mk o R r T) = θ' (StatedSkein.mk o R r T) := by
  rw [h.2 T hT, h'.2 T hT]

/-- The formula of a splitting homomorphism on the empty tangle: the sum over the lifts of the
empty tangle is the class of the empty tangle, the unit of the stated skein algebra, as it must
be for a homomorphism of algebras. -/
theorem sum_lifts_empty (pr : S₀ → S) :
    ∑ᶠ T₀ ∈ IsSplittingHom.lifts pr (StatedTangle.empty I (I.boundary S) ℤˣ),
      StatedSkein.mk o₀ R r T₀ = 1 := by
  rw [lifts_empty, finsum_mem_singleton]
  rfl

/-- A splitting homomorphism sends the class of the empty tangle to the class of the empty
tangle, by its formula. -/
theorem map_empty_of_isSplittingHom {a b : Set S₀} {pr : S₀ → S}
    {θ : StatedSkein o R r →ₐ[R] StatedSkein o₀ R r} (h : IsSplittingHom a b pr θ) :
    θ (StatedSkein.mk o R r (StatedTangle.empty I (I.boundary S) ℤˣ)) =
      StatedSkein.mk o₀ R r (StatedTangle.empty I (I.boundary S₀) ℤˣ) := by
  rw [h.2 _ (isVerticallyTransverse_empty _), sum_lifts_empty pr]
  rfl

/-! ### The decomposition into pieces -/

/-- A decomposition homomorphism carries the cut of the surface into pieces. -/
theorem isCutFamily_of_isTriangularDecomposition {F : Type*} {χ : F → S₀ → S}
    {ρ : StatedSkein o R r →ₐ[R] ⨂[R] _ : F, StatedSkein o₀ R r}
    (h : IsTriangularDecomposition.StateSum χ ρ) : IsCutFamily I χ :=
  h.1

/-- A surface with a point is not cut into no pieces: there is no decomposition homomorphism
for the empty family. -/
theorem not_isTriangularDecomposition_empty [Nonempty S] (χ : Empty → S₀ → S)
    (ρ : StatedSkein o R r →ₐ[R] ⨂[R] _ : Empty, StatedSkein o₀ R r) :
    ¬ IsTriangularDecomposition.StateSum χ ρ := by
  intro h
  obtain ⟨f, -, -⟩ := exists_eq_of_isCutFamily h.1 (Classical.arbitrary S)
  exact f.elim

/-- The same on the closed half-plane, over every ring of coefficients. -/
theorem not_isTriangularDecomposition_halfPlane_empty (R : Type*) [CommRing R] (r : Rˣ)
    (χ : Empty → EuclideanHalfSpace 2 → EuclideanHalfSpace 2)
    (ρ : StatedSkein halfPlaneOrientation R r →ₐ[R]
      ⨂[R] _ : Empty, StatedSkein halfPlaneOrientation R r) :
    ¬ IsTriangularDecomposition.StateSum χ ρ :=
  haveI : Nonempty (EuclideanHalfSpace 2) := ⟨⟨0, by simp⟩⟩
  not_isTriangularDecomposition_empty χ ρ

/-- Two decomposition homomorphisms of the same cut agree on the class of every stated tangle
that is vertically transverse to all the cuts at once, in one parametrisation. -/
theorem apply_eq_of_isTriangularDecomposition {F : Type*} {χ : F → S₀ → S}
    {ρ ρ' : StatedSkein o R r →ₐ[R] ⨂[R] _ : F, StatedSkein o₀ R r}
    (h : IsTriangularDecomposition.StateSum χ ρ) (h' : IsTriangularDecomposition.StateSum χ ρ')
    (T : StatedTangle I (I.boundary S) ℤˣ)
    (hT : T.IsJointlyVerticallyTransverse
      (fun e : {e : F × S₀ // e.2 ∈ I.boundary S₀ ∧ χ e.1 e.2 ∉ I.boundary S} =>
        χ e.1.1 '' connectedComponentIn (I.boundary S₀) e.1.2)) :
    ρ (StatedSkein.mk o R r T) = ρ' (StatedSkein.mk o R r T) := by
  rw [h.2 T hT, h'.2 T hT]

/-! ### Transversality to all the cuts at once -/

/-- **One cut.**  Let all the cuts of a family of pieces be one and the same subset `c₀` of the
surface, and let there be one.  Then `ρ` has the state sum of the family exactly when the maps
cut the surface and `ρ` sends the class of every stated tangle that is vertically transverse to
`c₀`, as in the sources for one arc, to the sum over its lifts: transversality to all the cuts
at once is then vertical transversality to the one cut. -/
theorem stateSum_iff_of_forall_cut_eq {F : Type*} {χ : F → S₀ → S}
    {ρ : StatedSkein o R r →ₐ[R] ⨂[R] _ : F, StatedSkein o₀ R r} {c₀ : Set S}
    (hne : ∃ f, ∃ x ∈ I.boundary S₀, χ f x ∉ I.boundary S)
    (hc : ∀ f, ∀ x ∈ I.boundary S₀, χ f x ∉ I.boundary S →
      χ f '' connectedComponentIn (I.boundary S₀) x = c₀) :
    IsTriangularDecomposition.StateSum χ ρ ↔
      IsCutFamily I χ ∧ ∀ T : StatedSurfaceTangle I S, T.IsVerticallyTransverse c₀ →
        ρ (StatedSkein.mk o R r T) =
          ∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts χ T,
            PiTensorProduct.tprod R fun f => StatedSkein.mk o₀ R r (T₀ f) := by
  obtain ⟨f, x, hx, hf⟩ := hne
  have : Nonempty {e : F × S₀ // e.2 ∈ I.boundary S₀ ∧ χ e.1 e.2 ∉ I.boundary S} :=
    ⟨⟨(f, x), hx, hf⟩⟩
  have hiff : ∀ T : StatedSurfaceTangle I S,
      T.IsJointlyVerticallyTransverse
          (fun e : {e : F × S₀ // e.2 ∈ I.boundary S₀ ∧ χ e.1 e.2 ∉ I.boundary S} =>
            χ e.1.1 '' connectedComponentIn (I.boundary S₀) e.1.2) ↔
        T.IsVerticallyTransverse c₀ := fun T =>
    StatedTangle.isJointlyVerticallyTransverse_iff_of_forall_eq
      fun e => hc e.1.1 e.1.2 e.2.1 e.2.2
  exact ⟨fun h => ⟨h.1, fun T hT => h.2 T ((hiff T).2 hT)⟩,
    fun h => ⟨h.1, fun T hT => h.2 T ((hiff T).1 hT)⟩⟩

/-- **Cut by cut is not the same.**  Vertical transversality to all the cuts at once, which the
state sum asks of a tangle, is stronger than vertical transversality to each cut, which lets the
parametrisation of the tangle by bands change with the cut.  So a homomorphism that satisfies
the formula of the state sum on every tangle that is vertically transverse to each cut has the
state sum; and the two conditions on a tangle differ: in the plane there is a closed band, once
turned over along the unit circle, that is vertically transverse to each of two subsets, the
two open halves of the horizontal axis, and not to both at once. -/
theorem stateSum_of_forall_cut_and_exists_not_jointly {F : Type*} {χ : F → S₀ → S}
    {ρ : StatedSkein o R r →ₐ[R] ⨂[R] _ : F, StatedSkein o₀ R r} :
    (IsCutFamily I χ →
      (∀ T : StatedSurfaceTangle I S,
        (∀ f, ∀ x ∈ I.boundary S₀, χ f x ∉ I.boundary S →
          T.IsVerticallyTransverse (χ f '' connectedComponentIn (I.boundary S₀) x)) →
        ρ (StatedSkein.mk o R r T) =
          ∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts χ T,
            PiTensorProduct.tprod R fun f => StatedSkein.mk o₀ R r (T₀ f)) →
      IsTriangularDecomposition.StateSum χ ρ) ∧
    ∃ (T : StatedSurfaceTangle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) (c : Fin 2 → Set (ℝ × ℝ)),
      (∀ k, T.IsVerticallyTransverse (c k)) ∧ ¬ T.IsJointlyVerticallyTransverse c :=
  ⟨fun hχ hρ => ⟨hχ, fun T hT => hρ T fun f x hx hf =>
      hT.isVerticallyTransverse ⟨(f, x), hx, hf⟩⟩,
    MixedBand.exists_isVerticallyTransverse_and_not_isJointlyVerticallyTransverse⟩

/-- **Cut by cut, the sum can be empty.**  The maps `(x, y) ↦ ((x + i) / 3, y)`, for
`i = 0, 1, 2`, cut the strip `[0, 1] × ℝ` into three strips along the vertical lines at `1 / 3`
and `2 / 3`.  A closed band of the thickened strip that is turned over between the two lines is
a stated tangle that is vertically transverse to each of the two cuts, the parametrisation by
bands changing with the cut, and is not vertically transverse to both at once; and it has no
lift to the three pieces.  So the state sum of this cut asks nothing of the band, while a
homomorphism that satisfied the formula of the state sum on every tangle that is vertically
transverse to each cut would send the class of the band to the empty sum, zero. -/
theorem apply_mk_turnedBand_of_forall_cut {R : Type*} [CommRing R] {r : Rˣ}
    {o o₀ : Manifold.Orientation ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}
    (ρ : StatedSkein o R r →ₐ[R] ⨂[R] _ : Fin 3, StatedSkein o₀ R r) :
    IsCutFamily ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) Bigon.stripThird ∧
    (∀ f, ∀ x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ),
      Bigon.stripThird f x ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) →
      TurnedBand.tangle.IsVerticallyTransverse (Bigon.stripThird f '' connectedComponentIn
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) x)) ∧
    ¬ TurnedBand.tangle.IsJointlyVerticallyTransverse
      (fun e : {e : Fin 3 × (Icc (0 : ℝ) 1 × ℝ) //
          e.2 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) ∧
            Bigon.stripThird e.1 e.2 ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)} =>
        Bigon.stripThird e.1.1 '' connectedComponentIn
          (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) e.1.2) ∧
    IsTriangularDecomposition.lifts Bigon.stripThird TurnedBand.tangle = ∅ ∧
    ((∀ T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ),
        (∀ f, ∀ x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ),
          Bigon.stripThird f x ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) →
          T.IsVerticallyTransverse (Bigon.stripThird f '' connectedComponentIn
            (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) x)) →
        ρ (StatedSkein.mk o R r T) =
          ∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts Bigon.stripThird T,
            PiTensorProduct.tprod R fun f => StatedSkein.mk o₀ R r (T₀ f)) →
      ρ (StatedSkein.mk o R r TurnedBand.tangle) = 0) := by
  refine ⟨Bigon.isCutFamily_stripThird,
    fun f _ hx hf => TurnedBand.isVerticallyTransverse_cut f hx hf,
    TurnedBand.not_isJointlyVerticallyTransverse_cut, TurnedBand.lifts_eq_empty, fun h => ?_⟩
  rw [h _ fun f _ hx hf => TurnedBand.isVerticallyTransverse_cut f hx hf,
    TurnedBand.lifts_eq_empty]
  simp

/-! ### The trivial cut -/

/-- A family indexed by the one-point type with a given member is the constant family. -/
theorem mulSingle_unit {A : Type*} [Monoid A] (x : A) :
    (MonoidHom.mulSingle (fun _ : Unit => A) (() : Unit) x : Unit → A) = fun _ => x := by
  funext u
  exact Pi.mulSingle_eq_same (M := fun _ : Unit => A) () x

omit [FiniteDimensional ℝ E] in
/-- **The lifts for the trivial cut.**  For the cut of a surface into one piece by the identity
map, a stated tangle has one lift, the tangle itself: nothing is cut, no end is new, and the
states of its ends are kept. -/
theorem faceLifts_id (T : StatedSurfaceTangle I S) :
    IsTriangularDecomposition.lifts (fun _ : Unit => (id : S → S)) T = {fun _ => T} := by
  ext T₀
  exact isFaceLift_unit_id_iff T T₀

/-- A real decomposition: for the trivial cut of a surface into one piece, the identification of
the stated skein algebra with its one-fold tensor power is a decomposition homomorphism.  Every
stated tangle is vertically transverse to the cuts, there being none, and it is its only lift. -/
theorem isTriangularDecomposition_unit_id :
    IsTriangularDecomposition.StateSum (fun _ : Unit => (id : S → S))
      (PiTensorProduct.singleAlgHom (R := R) (A := fun _ : Unit => StatedSkein o R r) ()) := by
  refine ⟨isCutFamily_unit_id, fun T _ => ?_⟩
  rw [faceLifts_id, finsum_mem_singleton, PiTensorProduct.singleAlgHom_apply, mulSingle_unit]

/-- For the trivial cut the decomposition homomorphism is unique: it is the identification of
the stated skein algebra with its one-fold tensor power. -/
theorem isTriangularDecomposition_unit_id_iff
    (ρ : StatedSkein o R r →ₐ[R] ⨂[R] _ : Unit, StatedSkein o R r) :
    IsTriangularDecomposition.StateSum (fun _ : Unit => (id : S → S)) ρ ↔
      ρ = PiTensorProduct.singleAlgHom (R := R) (A := fun _ : Unit => StatedSkein o R r) () := by
  constructor
  · intro h
    refine StatedSkein.algHom_ext _ _ _ fun T => ?_
    have : IsEmpty {e : Unit × S // e.2 ∈ I.boundary S ∧
        (fun _ : Unit => (id : S → S)) e.1 e.2 ∉ I.boundary S} := ⟨fun e => e.2.2 e.2.1⟩
    exact apply_eq_of_isTriangularDecomposition h isTriangularDecomposition_unit_id T
      StatedTangle.isJointlyVerticallyTransverse_of_isEmpty
  · rintro rfl
    exact isTriangularDecomposition_unit_id

/-- In the trivial cut, the class of a stated tangle goes to the class of the same tangle in the
one tensor factor. -/
theorem apply_mk_of_isTriangularDecomposition_unit_id
    {ρ : StatedSkein o R r →ₐ[R] ⨂[R] _ : Unit, StatedSkein o R r}
    (h : IsTriangularDecomposition.StateSum (fun _ : Unit => (id : S → S)) ρ)
    (T : StatedTangle I (I.boundary S) ℤˣ) :
    ρ (StatedSkein.mk o R r T) = PiTensorProduct.tprod R fun _ => StatedSkein.mk o R r T := by
  rw [(isTriangularDecomposition_unit_id_iff ρ).1 h, PiTensorProduct.singleAlgHom_apply,
    mulSingle_unit]

/-! ### More on families of cuts -/

section MoreCuts

omit [ChartedSpace H S] [FiniteDimensional ℝ E] [IsManifold I ∞ S] [IsManifold I ∞ S₀] in
/-- In a family of cuts the pieces overlap only along their boundaries: a point of a piece that
is not a boundary point is the only point of all the pieces with its image. -/
theorem eq_of_isCutFamily {F : Type*} {χ : F → S₀ → S} (h : IsCutFamily I χ) {f g : F}
    {x y : S₀} (hx : x ∉ I.boundary S₀) (hxy : χ f x = χ g y) : f = g ∧ x = y := by
  rcases h.2 f g x y hxy with h' | h'
  · exact h'
  · exact absurd h'.1 hx

omit [FiniteDimensional ℝ E] in
/-- The projection of a gluing of two boundary edges of a surface is a family of cuts with one
piece: the glued surface is cut open along the arc into the surface one started from. -/
theorem isCutFamily_of_isEdgeGluing {a b : Set S₀} {pr : S₀ → S}
    (h : Surface.IsEdgeGluing o₀ o a b pr) : IsCutFamily I (fun _ : Unit => pr) := by
  obtain ⟨⟨x, -, ha⟩, ⟨y, -, hb⟩, -, -, -, hq, -, -, -, hfib, -⟩ := h
  have h2 : Topology.IsQuotientMap fun p : (_ : Unit) × S₀ => p.2 :=
    IsOpenMap.isQuotientMap (isOpenMap_sigma.2 fun _ => IsOpenMap.id)
      (continuous_sigma fun _ => continuous_id) fun x => ⟨⟨(), x⟩, rfl⟩
  refine ⟨hq.comp h2, fun _ _ x' y' hxy => ?_⟩
  have ha' : a ⊆ I.boundary S₀ := ha ▸ connectedComponentIn_subset _ _
  have hb' : b ⊆ I.boundary S₀ := hb ▸ connectedComponentIn_subset _ _
  rcases hfib x' y' hxy with h' | h' | h'
  · exact Or.inl ⟨rfl, h'⟩
  · exact Or.inr ⟨ha' h'.1, hb' h'.2⟩
  · exact Or.inr ⟨hb' h'.1, ha' h'.2⟩

omit [ChartedSpace H S] [FiniteDimensional ℝ E] [IsManifold I ∞ S] [IsManifold I ∞ S₀] in
/-- Two copies of a surface glued along a boundary component of each, by two closed embeddings
that cover the glued surface, are a family of cuts with two pieces. -/
theorem isCutFamily_of_isBoundaryGluing {j₁ j₂ : S₀ → S} (h : IsBoundaryGluing I j₁ j₂) :
    IsCutFamily I (fun i : Bool => bif i then j₂ else j₁) := by
  obtain ⟨h1, h2, hcov, x₁, -, x₂, -, e1, e2⟩ := h
  refine ⟨IsClosedMap.isQuotientMap ?_ ?_ ?_, ?_⟩
  · intro C hC
    have hC' := isClosed_sigma_iff.1 hC
    have himg : (fun p : (_ : Bool) × S₀ => (bif p.1 then j₂ else j₁) p.2) '' C =
        j₁ '' (Sigma.mk (β := fun _ : Bool => S₀) false ⁻¹' C) ∪
          j₂ '' (Sigma.mk (β := fun _ : Bool => S₀) true ⁻¹' C) := by
      ext z
      constructor
      · rintro ⟨⟨i, x⟩, hx, rfl⟩
        cases i
        · exact Or.inl ⟨x, hx, rfl⟩
        · exact Or.inr ⟨x, hx, rfl⟩
      · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
        · exact ⟨⟨false, x⟩, hx, rfl⟩
        · exact ⟨⟨true, x⟩, hx, rfl⟩
    show IsClosed ((fun p : (_ : Bool) × S₀ => (bif p.1 then j₂ else j₁) p.2) '' C)
    rw [himg]
    exact (h1.isClosedMap _ (hC' false)).union (h2.isClosedMap _ (hC' true))
  · refine continuous_sigma fun i => ?_
    cases i
    · exact h1.continuous
    · exact h2.continuous
  · intro z
    rcases (hcov ▸ mem_univ z : z ∈ range j₁ ∪ range j₂) with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact ⟨⟨false, x⟩, rfl⟩
    · exact ⟨⟨true, x⟩, rfl⟩
  · have key : ∀ x y, j₁ x = j₂ y → x ∈ I.boundary S₀ ∧ y ∈ I.boundary S₀ := by
      intro x y hxy
      have hmem : j₁ x ∈ range j₁ ∩ range j₂ := ⟨⟨x, rfl⟩, ⟨y, hxy.symm⟩⟩
      obtain ⟨x', hx', hxx'⟩ := e1 ▸ hmem
      have hmem' : j₂ y ∈ range j₁ ∩ range j₂ := ⟨⟨x, hxy⟩, ⟨y, rfl⟩⟩
      obtain ⟨y', hy', hyy'⟩ := e2 ▸ hmem'
      rw [← h1.injective hxx', ← h2.injective hyy']
      exact ⟨connectedComponentIn_subset _ _ hx', connectedComponentIn_subset _ _ hy'⟩
    intro f g x y hxy
    cases f <;> cases g
    · exact Or.inl ⟨rfl, h1.injective hxy⟩
    · exact Or.inr (key x y hxy)
    · exact Or.inr (key y x hxy.symm).symm
    · exact Or.inl ⟨rfl, h2.injective hxy⟩

/-- A real family of cuts with two pieces: the maps `(x, y) ↦ (x / 2, y)` and
`(x, y) ↦ ((x + 1) / 2, y)` of the strip `[0, 1] × ℝ` onto its left and right halves cut the strip
along its middle line into two strips. -/
theorem isCutFamily_stripHalves :
    IsCutFamily ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (fun i : Bool => bif i then stripRight else stripLeft) :=
  isCutFamily_of_isBoundaryGluing stripHalves_boundaryGluing

/-- The map onto the left half of the strip alone is not a family of cuts of the strip: the
pieces of a cut cover the surface. -/
theorem not_isCutFamily_stripLeft :
    ¬ IsCutFamily ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (fun _ : Unit => stripLeft) := by
  intro h
  obtain ⟨-, x, hx⟩ := exists_eq_of_isCutFamily h
    ((⟨1, right_mem_Icc.2 zero_le_one⟩, 0) : Icc (0 : ℝ) 1 × ℝ)
  have h1 : (stripLeft x : Icc (0 : ℝ) 1 × ℝ) ∈ range stripLeft := ⟨x, rfl⟩
  rw [range_stripLeft, hx] at h1
  norm_num at h1

/-- Two copies of the closed half-plane laid on top of each other are not a family of cuts of
the half-plane: the pieces of a cut overlap only along their boundaries. -/
theorem not_isCutFamily_bool_id_halfPlane :
    ¬ IsCutFamily (𝓡∂ 2)
      (fun _ : Bool => (id : EuclideanHalfSpace 2 → EuclideanHalfSpace 2)) := by
  intro h
  have hx : HalfPlaneBand.pt 1 0 ∉ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
    rw [HalfPlaneBand.pt_mem_boundary_iff]
    norm_num
  exact Bool.false_ne_true (eq_of_isCutFamily h (f := false) (g := true) hx rfl).1

/-- The pieces of a decomposition cover the surface, and they overlap only along their
boundaries: a point of a piece that is not a boundary point is the only point of all the pieces
with its image. -/
theorem cover_and_eq_of_isTriangularDecomposition {F : Type*} {χ : F → S₀ → S}
    {ρ : StatedSkein o R r →ₐ[R] ⨂[R] _ : F, StatedSkein o₀ R r}
    (h : IsTriangularDecomposition.StateSum χ ρ) :
    (∀ z, ∃ f x, χ f x = z) ∧
      ∀ f g x y, x ∉ I.boundary S₀ → χ f x = χ g y → f = g ∧ x = y :=
  ⟨exists_eq_of_isCutFamily h.1, fun _ _ _ _ hx hxy => eq_of_isCutFamily h.1 hx hxy⟩

/-- Two copies of the closed half-plane laid on top of each other carry no decomposition of the
stated skein algebra of the half-plane, over any ring: they are not a family of cuts. -/
theorem not_isTriangularDecomposition_bool_id_halfPlane (R : Type*) [CommRing R] (r : Rˣ)
    (ρ : StatedSkein halfPlaneOrientation R r →ₐ[R]
      ⨂[R] _ : Bool, StatedSkein halfPlaneOrientation R r) :
    ¬ IsTriangularDecomposition.StateSum
      (fun _ : Bool => (id : EuclideanHalfSpace 2 → EuclideanHalfSpace 2)) ρ :=
  fun h => not_isCutFamily_bool_id_halfPlane h.1

end MoreCuts

/-! ### More on splitting homomorphisms -/

section MoreSplitting

variable {a b : Set S₀} {pr : S₀ → S} {θ : StatedSkein o R r →ₐ[R] StatedSkein o₀ R r}

/-- The projection of a splitting homomorphism is onto, and it is not injective: it glues the two
edges. -/
theorem surjective_and_not_injective_of_isSplittingHom (h : IsSplittingHom a b pr θ) :
    Function.Surjective pr ∧ ¬ Function.Injective pr := by
  obtain ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, hne, -, -, hq, him, -, -, -⟩ := h.1
  refine ⟨hq.surjective, fun hinj => hne ?_⟩
  rw [← hinj.preimage_image (connectedComponentIn _ x), him, hinj.preimage_image]

/-- There is no splitting homomorphism with the two edges equal: a surface is cut along an arc
into a surface with two new boundary edges. -/
theorem not_isSplittingHom_self (a : Set S₀) (pr : S₀ → S)
    (θ : StatedSkein o R r →ₐ[R] StatedSkein o₀ R r) : ¬ IsSplittingHom a a pr θ :=
  fun h => h.1.2.2.1 rfl

/-- The two edges of the cut play the same role: a splitting homomorphism for the edges `a` and
`b` is one for the edges `b` and `a`. -/
theorem isSplittingHom_comm : IsSplittingHom a b pr θ ↔ IsSplittingHom b a pr θ := by
  have key : ∀ {a b : Set S₀}, IsSplittingHom a b pr θ → IsSplittingHom b a pr θ := by
    rintro a b ⟨⟨ha, hb, hne, hsm, hor, hq, him, hia, hib, hfib, hpb⟩, hT⟩
    refine ⟨⟨hb, ha, hne.symm, hsm, hor, hq, him.symm, hib, hia,
      fun x y e => (hfib x y e).imp id Or.symm, hpb⟩, fun T hT' => hT T ?_⟩
    rw [him]
    exact hT'
  exact ⟨key, key⟩

omit [FiniteDimensional ℝ E] in
/-- **The new ends are the ends over the two glued edges.**  For the projection of a gluing of
the boundary edges `a` and `b`, a stated tangle `T₀` of the cut surface is a lift of `T` exactly
when its band set is the preimage of that of `T`, its ends over the boundary of the glued surface
keep their states, and an end over the edge `a` has the same state as the end over the edge `b`
that is glued to it.  So the lifts are tied to the two edges of the gluing, and to nothing
else. -/
theorem mem_lifts_iff_of_isEdgeGluing (h : Surface.IsEdgeGluing o₀ o a b pr)
    {T : StatedTangle I (I.boundary S) ℤˣ} {T₀ : StatedTangle I (I.boundary S₀) ℤˣ} :
    T₀ ∈ IsSplittingHom.lifts pr T ↔
      T₀.1.1 = Prod.map pr id ⁻¹' T.1.1 ∧
      (∀ l, ∀ p : S₀ × ℝ, pr p.1 ∈ I.boundary S → (p ∈ T₀.1.2 l ↔ (pr p.1, p.2) ∈ T.1.2 l)) ∧
      ∀ l, ∀ p p' : S₀ × ℝ, p.1 ∈ a → p'.1 ∈ b → pr p.1 = pr p'.1 → p.2 = p'.2 →
        (p ∈ T₀.1.2 l ↔ p' ∈ T₀.1.2 l) := by
  rw [mem_lifts_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun l p p' _ _ e e' => h3 l p p' e e'⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun l p p' e e' => ?_⟩
    rcases h.2.2.2.2.2.2.2.2.2.1 p.1 p'.1 e with hpp | ⟨ha, hb⟩ | ⟨hb, ha⟩
    · rw [show p = p' from Prod.ext hpp e']
    · exact h3 l p p' ha hb e e'
    · exact (h3 l p' p ha hb e.symm e'.symm).symm

/-- For a splitting homomorphism, the lifts in its state sum are tied to its two edges: the new
ends are the ends over the edges `a` and `b`, and two of them that are glued to each other have
the same state. -/
theorem mem_lifts_iff_of_isSplittingHom (h : IsSplittingHom a b pr θ)
    {T : StatedTangle I (I.boundary S) ℤˣ} {T₀ : StatedTangle I (I.boundary S₀) ℤˣ} :
    T₀ ∈ IsSplittingHom.lifts pr T ↔
      T₀.1.1 = Prod.map pr id ⁻¹' T.1.1 ∧
      (∀ l, ∀ p : S₀ × ℝ, pr p.1 ∈ I.boundary S → (p ∈ T₀.1.2 l ↔ (pr p.1, p.2) ∈ T.1.2 l)) ∧
      ∀ l, ∀ p p' : S₀ × ℝ, p.1 ∈ a → p'.1 ∈ b → pr p.1 = pr p'.1 → p.2 = p'.2 →
        (p ∈ T₀.1.2 l ↔ p' ∈ T₀.1.2 l) :=
  mem_lifts_iff_of_isEdgeGluing h.1

/-- The sum over the lifts is the finite sum, when the lifts of a vertically transverse tangle
are listed: the image of its class under a splitting homomorphism is the sum of the classes of
its lifts. -/
theorem apply_mk_eq_sum (h : IsSplittingHom a b pr θ) {T : StatedTangle I (I.boundary S) ℤˣ}
    (hT : T.IsVerticallyTransverse (pr '' a)) (s : Finset (StatedTangle I (I.boundary S₀) ℤˣ))
    (hs : IsSplittingHom.lifts pr T = s) :
    θ (StatedSkein.mk o R r T) = ∑ T₀ ∈ s, StatedSkein.mk o₀ R r T₀ := by
  rw [h.2 T hT, hs, finsum_mem_coe_finset]

/-- The sum over the lifts is a finite sum and never the junk value of `finsum`: a stated tangle
has finitely many lifts, because its lifts have the same bands and differ only in the states of
their ends.  So a splitting homomorphism sends the class of a vertically transverse tangle to the
sum of the classes of its lifts over the finite set of all of them. -/
theorem exists_finset_apply_mk_eq_sum (h : IsSplittingHom a b pr θ)
    {T : StatedTangle I (I.boundary S) ℤˣ} (hT : T.IsVerticallyTransverse (pr '' a)) :
    ∃ s : Finset (StatedTangle I (I.boundary S₀) ℤˣ),
      IsSplittingHom.lifts pr T = s ∧
        θ (StatedSkein.mk o R r T) = ∑ T₀ ∈ s, StatedSkein.mk o₀ R r T₀ := by
  have hfin : (IsSplittingHom.lifts pr T).Finite :=
    (StatedTangle.finite_setOf_fst_eq (Prod.map pr id ⁻¹' T.1.1)).subset fun _ h =>
      (mem_lifts_iff.1 h).1
  have hs : IsSplittingHom.lifts pr T = hfin.toFinset := hfin.coe_toFinset.symm
  exact ⟨hfin.toFinset, hs, apply_mk_eq_sum h hT _ hs⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [IsManifold I ∞ S₀] in
/-- The ends of a stated tangle are points of its bands. -/
theorem ends_subset_bands {X : Set S} {L : Type*} (T : StatedTangle I X L) (l : L) :
    T.1.2 l ⊆ T.1.1 := by
  obtain ⟨n, m, c, a, σ, -, hB, he⟩ := T.2
  rw [he, hB]
  rintro p ⟨j, s, hs, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
  · exact Or.inr (mem_iUnion.2 ⟨j, (0, s), ⟨left_mem_Icc.2 zero_le_one, hs⟩, rfl⟩)
  · exact Or.inr (mem_iUnion.2 ⟨j, (1, s), ⟨right_mem_Icc.2 zero_le_one, hs⟩, rfl⟩)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S₀] in
/-- A tangle that does not pass over a subset of the surface is vertically transverse to it. -/
theorem isVerticallyTransverse_of_forall_notMem (c : Set S)
    (T : StatedSurfaceTangle I S) (h : ∀ p ∈ T.1.1, p.1 ∉ c) : T.IsVerticallyTransverse c := by
  obtain ⟨n, m, cl, a, σ, ht, hB, he⟩ := T.2
  refine ⟨n, m, cl, a, σ, ht, Prod.ext hB he, fun i p hp hc => ?_, fun j p hp hc => ?_,
    fun p hp _ _ hpc _ _ => absurd hpc (h p hp)⟩
  · exact absurd hc (h _ (by rw [hB]; exact Or.inl ⟨i, p.1, p.2, abs_le.2 hp, rfl⟩))
  · exact absurd hc (h _ (by rw [hB]; exact Or.inr (mem_iUnion.2 ⟨j, p, hp, rfl⟩)))

omit [FiniteDimensional ℝ E] in
/-- A tangle that stays away from the arc of the cut has at most one lift, when the projection
sends the boundary points outside the two edges to boundary points: no new end appears, and the
old ends keep their states. -/
theorem eq_of_mem_lifts_of_forall_notMem (h : Surface.IsEdgeGluing o₀ o a b pr)
    (hb : ∀ x ∈ I.boundary S₀, x ∉ a → x ∉ b → pr x ∈ I.boundary S)
    {T : StatedSurfaceTangle I S} (hT : ∀ p ∈ T.1.1, p.1 ∉ pr '' a)
    {T₀ T₀' : StatedSurfaceTangle I S₀} (h0 : T₀ ∈ IsSplittingHom.lifts pr T)
    (h0' : T₀' ∈ IsSplittingHom.lifts pr T) : T₀ = T₀' := by
  refine eq_of_mem_lifts_of_forall h0 h0' fun l p hp hnb => absurd ?_ hnb
  have hpB : p ∈ T₀.1.1 := ends_subset_bands T₀ l hp
  rw [(mem_lifts_iff.1 h0).1] at hpB
  have hx : p.1 ∈ I.boundary S₀ := fst_mem_of_mem_label T₀ hp
  have hna : p.1 ∉ a := fun ha => hT _ hpB ⟨p.1, ha, rfl⟩
  have hnb' : p.1 ∉ b := fun hb' => hT _ hpB (h.2.2.2.2.2.2.1 ▸ ⟨p.1, hb', rfl⟩)
  exact hb p.1 hx hna hnb'

/-- A tangle that stays away from the arc of the cut is not cut: a splitting homomorphism sends
its class to the class of its lift, the same tangle seen in the cut surface (when the projection
sends the boundary points outside the two edges to boundary points). -/
theorem apply_mk_eq_of_forall_notMem (h : IsSplittingHom a b pr θ)
    (hb : ∀ x ∈ I.boundary S₀, x ∉ a → x ∉ b → pr x ∈ I.boundary S)
    {T : StatedTangle I (I.boundary S) ℤˣ} (hT : ∀ p ∈ T.1.1, p.1 ∉ pr '' a)
    {T₀ : StatedTangle I (I.boundary S₀) ℤˣ} (h0 : T₀ ∈ IsSplittingHom.lifts pr T) :
    θ (StatedSkein.mk o R r T) = StatedSkein.mk o₀ R r T₀ := by
  classical
  rw [apply_mk_eq_sum h (isVerticallyTransverse_of_forall_notMem _ T hT) {T₀} ?_,
    Finset.sum_singleton]
  rw [Finset.coe_singleton]
  exact Set.eq_singleton_iff_unique_mem.2
    ⟨h0, fun T₁ h1 => eq_of_mem_lifts_of_forall_notMem h.1 hb hT h1 h0⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [IsManifold I ∞ S₀] [ChartedSpace H S]
  [ChartedSpace H S₀] [TopologicalSpace S] [TopologicalSpace S₀] in
/-- The canonical homomorphism of an algebra into its tensor product over one index is
injective. -/
theorem injective_singleAlgHom {A : Type*} [Ring A] [Algebra R A] :
    Function.Injective (PiTensorProduct.singleAlgHom (R := R) (A := fun _ : Unit => A) ()) := by
  intro x y hxy
  have h := congrArg (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Unit => A) ()) hxy
  rwa [PiTensorProduct.singleAlgHom_apply, PiTensorProduct.singleAlgHom_apply, mulSingle_unit,
    mulSingle_unit, PiTensorProduct.subsingletonEquiv_apply_tprod,
    PiTensorProduct.subsingletonEquiv_apply_tprod] at h

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [IsManifold I ∞ S₀] [ChartedSpace H S]
  [ChartedSpace H S₀] [TopologicalSpace S] [TopologicalSpace S₀] in
/-- The canonical homomorphism of an algebra into its tensor product over one index commutes
with sums over any index, finite or not: it is injective, so that the terms that do not vanish
are the same on both sides. -/
theorem singleAlgHom_finsum {A : Type*} [Ring A] [Algebra R A] {p : Sort*} (f : p → A) :
    PiTensorProduct.singleAlgHom (R := R) (A := fun _ : Unit => A) () (∑ᶠ i, f i) =
      ∑ᶠ i, PiTensorProduct.singleAlgHom (R := R) (A := fun _ : Unit => A) () (f i) :=
  AddMonoidHom.map_finsum_of_injective
    (PiTensorProduct.singleAlgHom (R := R) (A := fun _ : Unit => A) ()).toRingHom.toAddMonoidHom
    injective_singleAlgHom f

/-- **One piece, glued to itself along two of its edges.**  For the cut of `S` into the one
piece `S₀` by the projection of an edge gluing, the decomposition is the splitting homomorphism,
read in the tensor product over one index.  Here the projection is taken to send exactly the
points of the two edges, among the boundary points, to points that are not on the boundary. -/
theorem isTriangularDecomposition_unit_of_isSplittingHom (h : IsSplittingHom a b pr θ)
    (hb : ∀ x ∈ I.boundary S₀, (pr x ∉ I.boundary S ↔ x ∈ a ∪ b)) :
    IsTriangularDecomposition.StateSum (fun _ : Unit => pr)
      ((PiTensorProduct.singleAlgHom (A := fun _ : Unit => StatedSkein o₀ R r) ()).comp θ) := by
  refine ⟨isCutFamily_of_isEdgeGluing h.1, fun T hT => ?_⟩
  obtain ⟨x, hx, ha⟩ := h.1.1
  have hxa : x ∈ a := ha ▸ mem_connectedComponentIn hx
  have hTa : T.IsVerticallyTransverse (pr '' a) := by
    have := hT.isVerticallyTransverse ⟨((), x), hx, (hb x hx).2 (Or.inl hxa)⟩
    rwa [← ha] at this
  rw [AlgHom.comp_apply, h.2 T hTa, singleAlgHom_finsum,
    ← finsum_comp_equiv (Equiv.funUnique Unit (StatedTangle I (I.boundary S₀) ℤˣ))]
  refine finsum_congr fun T₀ => ?_
  rw [singleAlgHom_finsum]
  refine finsum_congr_Prop (propext ⟨?_, ?_⟩) fun _ => ?_
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun _ => h1 (), fun _ => h2 (), fun _ _ => h3 () ()⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun _ => h1 (), fun _ => h2 (), fun _ _ => h3 () ()⟩
  · rw [PiTensorProduct.singleAlgHom_apply, mulSingle_unit]
    rfl

/-- For finitely many pieces the sum over the lifts in the decomposition is a finite sum and
never the junk value of `finsum`: a stated tangle has finitely many lifts to the pieces, because
the bands of the pieces are given and only the states of their ends vary. -/
theorem exists_finset_apply_mk_eq_sum_of_isTriangularDecomposition {F : Type*} [Finite F]
    {χ : F → S₀ → S} {ρ : StatedSkein o R r →ₐ[R] ⨂[R] _ : F, StatedSkein o₀ R r}
    (h : IsTriangularDecomposition.StateSum χ ρ) {T : StatedTangle I (I.boundary S) ℤˣ}
    (hT : T.IsJointlyVerticallyTransverse
      (fun e : {e : F × S₀ // e.2 ∈ I.boundary S₀ ∧ χ e.1 e.2 ∉ I.boundary S} =>
        χ e.1.1 '' connectedComponentIn (I.boundary S₀) e.1.2)) :
    ∃ s : Finset (F → StatedTangle I (I.boundary S₀) ℤˣ),
      IsTriangularDecomposition.lifts χ T = s ∧
        ρ (StatedSkein.mk o R r T) =
          ∑ T₀ ∈ s, PiTensorProduct.tprod R fun f => StatedSkein.mk o₀ R r (T₀ f) := by
  have hfin : (IsTriangularDecomposition.lifts χ T).Finite := by
    refine (Set.Finite.pi fun f : F => StatedTangle.finite_setOf_fst_eq
      (I := I) (X := I.boundary S₀) (L := ℤˣ) (Prod.map (χ f) id ⁻¹' T.1.1)).subset ?_
    intro T₀ hT₀ f _
    exact hT₀.1 f
  refine ⟨hfin.toFinset, hfin.coe_toFinset.symm, ?_⟩
  rw [h.2 T hT, ← finsum_mem_coe_finset, hfin.coe_toFinset]

end MoreSplitting

/-! ### A real cut into two pieces: the arc across the strip -/

section StripCut

variable {R : Type*} [CommRing R] {r : Rˣ}
  {o o₀ : Manifold.Orientation ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}

/-- **The lifts of an arc to the two halves of the strip.**  The maps `(x, y) ↦ (x / 2, y)` and
`(x, y) ↦ ((x + 1) / 2, y)` cut the strip `[0, 1] × ℝ` along its middle line into two strips.
The arc across the strip, from height `h₀` with state `ε₀` to height `h₁` with state `ε₁`, crosses
the middle line once, at the middle height.  It has exactly two lifts to the two pieces: its left
half with states `ε₀`, `μ` together with its right half with states `μ`, `ε₁`, for `μ = 1` and
for `μ = -1`.  The state of the new end is the same on both sides of the cut, and the states
`ε₀`, `ε₁` of the old ends are kept. -/
theorem faceLifts_stripTangle (h₀ h₁ w : ℝ) (hw : 0 < w) (ε₀ ε₁ : ℤˣ) :
    IsTriangularDecomposition.lifts (fun i : Bool => bif i then stripRight else stripLeft)
        (stripTangle h₀ h₁ w hw ε₀ ε₁) =
      {(fun i : Bool => bif i then stripTangle ((h₀ + h₁) / 2) h₁ w hw 1 ε₁
          else stripTangle h₀ ((h₀ + h₁) / 2) w hw ε₀ 1),
        fun i : Bool => bif i then stripTangle ((h₀ + h₁) / 2) h₁ w hw (-1) ε₁
          else stripTangle h₀ ((h₀ + h₁) / 2) w hw ε₀ (-1)} := by
  ext T₀
  rw [mem_insert_iff, mem_singleton_iff]
  refine (isFaceLift_stripHalves_iff hw ε₀ ε₁ T₀).trans ⟨?_, ?_⟩
  · rintro ⟨μ, rfl⟩
    rcases Int.units_eq_one_or μ with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    exacts [⟨1, rfl⟩, ⟨-1, rfl⟩]

/-- **The value on an arc that crosses the cut once.**  The maps `(x, y) ↦ (x / 2, y)` and
`(x, y) ↦ ((x + 1) / 2, y)` cut the strip `[0, 1] × ℝ` along its middle line into two strips.
The arc across the strip, from height `h₀` with state `ε₀` to height `h₁` with state `ε₁`, crosses
the middle line once, at the middle height.  Every decomposition homomorphism for this cut sends
its class to the sum over the two states `μ` of the crossing point of the tensor product of the
classes of its two halves, the left half with states `ε₀`, `μ` and the right half with states
`μ`, `ε₁`: the sum over the states of the new ends, the same state on both sides of the cut. -/
theorem apply_mk_stripTangle_of_isTriangularDecomposition
    {ρ : StatedSkein o R r →ₐ[R] ⨂[R] _ : Bool, StatedSkein o₀ R r}
    (h : IsTriangularDecomposition.StateSum
      (fun i : Bool => bif i then stripRight else stripLeft) ρ)
    (h₀ h₁ w : ℝ) (hw : 0 < w) (ε₀ ε₁ : ℤˣ) :
    ρ (StatedSkein.mk o R r (stripTangle h₀ h₁ w hw ε₀ ε₁)) =
      (PiTensorProduct.tprod R fun i : Bool => StatedSkein.mk o₀ R r
        (bif i then stripTangle ((h₀ + h₁) / 2) h₁ w hw 1 ε₁
          else stripTangle h₀ ((h₀ + h₁) / 2) w hw ε₀ 1)) +
      PiTensorProduct.tprod R fun i : Bool => StatedSkein.mk o₀ R r
        (bif i then stripTangle ((h₀ + h₁) / 2) h₁ w hw (-1) ε₁
          else stripTangle h₀ ((h₀ + h₁) / 2) w hw ε₀ (-1)) := by
  rw [h.2 _ ((stripTangle_isVerticallyTransverse ⟨by norm_num, by norm_num⟩ hw ε₀
    ε₁).isJointlyVerticallyTransverse fun e =>
      stripHalves_image_connectedComponentIn e.1.1 e.2.1 e.2.2)]
  show ∑ᶠ (T₀ : Bool → StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ))
      (_ : StatedTangle.IsFaceLift (fun i : Bool => bif i then stripRight else stripLeft)
        (stripTangle h₀ h₁ w hw ε₀ ε₁) T₀),
      PiTensorProduct.tprod R (fun f => StatedSkein.mk o₀ R r (T₀ f)) = _
  rw [finsum_isFaceLift_stripHalves hw ε₀ ε₁ fun T₀ =>
      PiTensorProduct.tprod R fun f => StatedSkein.mk o₀ R r (T₀ f),
    UnitsInt.univ, Finset.sum_pair (by decide)]

/-- **Several cuts at once.**  Let a family of pieces cut the strip `[0, 1] × ℝ` along vertical
lines `{a} × ℝ` with `0 < a < 1`, any number of them.  Parallel arcs across the strip, at
constant heights that differ by at least `1`, are vertically transverse to all these lines at
once: every arc crosses every line, over one line the arcs have different heights, and one arc
has the same height over all the lines, the heights being compared cut by cut.  So every
homomorphism with the state sum of the family sends the class of these arcs to the sum, over
their lifts to the pieces, of the tensor product of the classes of the pieces. -/
theorem apply_mk_levelTangle_of_stateSum {F : Type*}
    {χ : F → Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ}
    {ρ : StatedSkein o R r →ₐ[R] ⨂[R] _ : F, StatedSkein o₀ R r}
    (h : IsTriangularDecomposition.StateSum χ ρ)
    (hcut : ∀ f, ∀ x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ),
      χ f x ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) →
      ∃ a ∈ Ioo (0 : ℝ) 1, χ f '' connectedComponentIn
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) x = Bigon.vLine a)
    {n : ℕ} {y k : Fin n → ℝ} (hy : Function.Injective y)
    (hk : ∀ i j, i ≠ j → 1 ≤ |k i - k j|) (σ : Fin n → Bool → ℤˣ) :
    ρ (StatedSkein.mk o R r (Bigon.levelTangle y k k hy hk hk σ)) =
      ∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts χ (Bigon.levelTangle y k k hy hk hk σ),
        PiTensorProduct.tprod R fun f => StatedSkein.mk o₀ R r (T₀ f) := by
  refine h.2 _ ((Bigon.isJointlyVerticallyTransverse_vLine_levelTangle hy hk σ).of_range_subset ?_)
  rintro _ ⟨e, rfl⟩
  obtain ⟨a, ha, hea⟩ := hcut e.1.1 e.1.2 e.2.1 e.2.2
  exact ⟨⟨a, ha⟩, hea.symm⟩

end StripCut

/-! ### The lifts of a tangle that crosses the cut: two strips glued to one -/

section StripLifts

open QuantumTraceSanity TangleGluingSanity

/-- **The lifts of an arc that crosses the cut once.**  The map of two strips `[0, 1] × ℝ` onto
the left and the right half of one strip glues the line `x = 1` of the first strip to the line
`x = 0` of the second.  The arc across the strip, from height `h₀` with state `ε₀` to height `h₁`
with state `ε₁`, crosses the middle line once, at the middle height.  It has exactly two lifts:
the pair of its two halves with the state `+1` at both new ends, and the pair with the state `-1`
at both new ends.  The pairs of halves with different states at the two new ends are no lifts,
and the states `ε₀`, `ε₁` of the old ends are kept. -/
theorem lifts_stripTangle (h₀ h₁ w : ℝ) (hw : 0 < w) (ε₀ ε₁ : ℤˣ) :
    IsSplittingHom.lifts (Sum.elim stripLeft stripRight) (stripTangle h₀ h₁ w hw ε₀ ε₁) =
      {sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ w hw ε₀ 1 1 ε₁,
        sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ w hw ε₀ (-1) (-1) ε₁} := by
  ext K
  have key := isSelfGluing_strip_iff_exists (j := Sum.elim stripLeft stripRight)
    (T := stripTangle h₀ h₁ w hw ε₀ ε₁)
    (T₁₂ := fun μ => sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ w hw ε₀ μ μ ε₁)
    (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) hw (isStripArc_stripTangle _ _ w hw ε₀ ε₁)
    (fun μ => (isStripArc_sumStripTangle _ _ _ _ hw ε₀ μ μ ε₁).1)
    (fun μ => (isStripArc_sumStripTangle _ _ _ _ hw ε₀ μ μ ε₁).2) K
  rw [mem_insert_iff, mem_singleton_iff]
  refine ((mem_lifts_iff_isSelfGluing
    (sumElim_boundarySelfGluing stripHalves_boundaryGluing)).trans key).trans ⟨?_, ?_⟩
  · rintro ⟨μ, rfl⟩
    rcases Int.units_eq_one_or μ with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨1, rfl⟩
    · exact ⟨-1, rfl⟩

/-- The two lifts of the arc across the strip are different tangles. -/
theorem sumStripTangle_one_ne_neg_one (h₀ h₁ w : ℝ) (hw : 0 < w) (ε₀ ε₁ : ℤˣ) :
    sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ w hw ε₀ 1 1 ε₁ ≠
      sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ w hw ε₀ (-1) (-1) ε₁ := by
  intro h
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hm : (Sum.inl (⟨1, z1⟩, 0), (h₀ + h₁) / 2) ∈
      (sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ w hw ε₀ (1 : ℤˣ) 1 ε₁).1.2 1 := by
    rw [mem_sumStripTangle_ends_inl, mem_stripTangle_ends]
    exact ⟨rfl, Or.inr ⟨rfl, rfl, by simp [hw.le]⟩⟩
  rw [h, mem_sumStripTangle_ends_inl, mem_stripTangle_ends] at hm
  rcases hm.2 with ⟨-, e, -⟩ | ⟨e, -, -⟩
  · simp at e
  · exact absurd e (by decide)

variable {R : Type*} [CommRing R] {r : Rˣ}
  {o : Manifold.Orientation ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}
  {o₀ : Manifold.Orientation ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ))}

/-- **The value on an arc that crosses the cut once.**  Every splitting homomorphism for the cut
of the strip along its middle line, into the two strips glued along the line `x = 1` of the first
and the line `x = 0` of the second, sends the class of the arc across the strip to the sum of the
classes of its two lifts: the two halves with the state `+1` at both new ends, plus the two
halves with the state `-1` at both new ends. -/
theorem apply_mk_stripTangle_of_isSplittingHom
    {θ : StatedSkein o R r →ₐ[R] StatedSkein o₀ R r}
    (h : IsSplittingHom (Sum.inl '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 1})
      (Sum.inr '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 0}) (Sum.elim stripLeft stripRight) θ)
    (h₀ h₁ w : ℝ) (hw : 0 < w) (ε₀ ε₁ : ℤˣ) :
    θ (StatedSkein.mk o R r (stripTangle h₀ h₁ w hw ε₀ ε₁)) =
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
  rw [h.2 _ hT, lifts_stripTangle,
    finsum_mem_pair (sumStripTangle_one_ne_neg_one h₀ h₁ w hw ε₀ ε₁)]

end StripLifts

/-! ### Two arcs across the cut: the states of the two crossing points are independent -/

section TwoArcs

open QuantumTraceSanity TangleGluingSanity

/-- Each of the two pairs of half arcs with one state at the two new ends is a lift of the arc
across the strip. -/
theorem sumStripTangle_mem_lifts (h₀ h₁ w : ℝ) (hw : 0 < w) (ε₀ μ ε₁ : ℤˣ) :
    sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ w hw ε₀ μ μ ε₁ ∈
      IsSplittingHom.lifts (Sum.elim stripLeft stripRight) (stripTangle h₀ h₁ w hw ε₀ ε₁) := by
  rw [lifts_stripTangle]
  rcases Int.units_eq_one_or μ with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The point `(1, 0)` of the strip, on its right boundary line. -/
def stripRightPoint : Icc (0 : ℝ) 1 × ℝ := (⟨1, right_mem_Icc.2 zero_le_one⟩, 0)

/-- The point `(0, 0)` of the strip, on its left boundary line. -/
def stripLeftPoint : Icc (0 : ℝ) 1 × ℝ := (⟨0, left_mem_Icc.2 zero_le_one⟩, 0)

/-- **The new ends over one crossing point carry one label.**  Let `K` be a stated tangle of two
strips in which ends glued by the map onto the two halves of one strip have the same label, and
let `g` be a continuous change of heights.  Suppose that `K` contains the points over the
crossing point of the arc across the strip from height `a₀` to height `a₁`, after the change of
heights, and let `μ` be its label at the middle height.  Then every end of `K` over the cut that
lies over this arc is an end, with the same label, of the pair of half arcs with the label `μ`
at the two new ends. -/
theorem mem_sumStripTangle_ends_of_crossing {L : Type*}
    {K : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ))) L}
    (hglue : ∀ l, ∀ p p' : ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ)) × ℝ,
      Sum.elim stripLeft stripRight p.1 = Sum.elim stripLeft stripRight p'.1 → p.2 = p'.2 →
        (p ∈ K.1.2 l ↔ p' ∈ K.1.2 l))
    {g : ℝ → ℝ} (hg : Continuous g) {a₀ a₁ w : ℝ} (hw : 0 < w) (e₀ e₁ : L)
    (hV : ∀ s, |s - (a₀ + a₁) / 2| ≤ w → (Sum.inl stripRightPoint, g s) ∈ K.1.1)
    {μ : L} (hμ : (Sum.inl stripRightPoint, g ((a₀ + a₁) / 2)) ∈ K.1.2 μ)
    {l : L} {x : (Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ)} {s : ℝ}
    (hp : (x, g s) ∈ K.1.2 l)
    (hb : Sum.elim stripLeft stripRight x ∉
      ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
    (hB : (Sum.elim stripLeft stripRight x, s) ∈ (stripTangle a₀ a₁ w hw e₀ e₁).1.1) :
    (x, s) ∈ (sumStripTangle a₀ ((a₀ + a₁) / 2) ((a₀ + a₁) / 2) a₁ w hw e₀ μ μ e₁).1.2 l := by
  have hx₁ : (Sum.inl stripRightPoint : (Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ)) ∈
      ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ)) := by
    rw [ModelWithCorners.boundary_disjointUnion]
    exact Or.inl ⟨_, (mem_boundary_strip_iff stripRightPoint).2 (Or.inr rfl), rfl⟩
  have hx := fst_mem_of_mem_label K hp
  rw [ModelWithCorners.boundary_disjointUnion] at hx
  rw [mem_stripTangle_bands] at hB
  rcases hx with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
  · have hz1 : (z.1 : ℝ) = 1 := ((mem_boundary_strip_iff z).1 hz).resolve_left
      fun h0 => hb ((stripLeft_mem_boundary_iff z).2 h0)
    obtain rfl : z = stripRightPoint := Prod.ext (Subtype.ext hz1) hB.1
    have hs : |s - (a₀ + a₁) / 2| ≤ w := by
      have e : a₀ + (a₁ - a₀) * (1 / 2) = (a₀ + a₁) / 2 := by ring
      rw [← e]
      exact hB.2
    obtain rfl : l = μ := eq_label_of_segment K hx₁ hg hV hμ hs hp
    rw [mem_sumStripTangle_ends_inl, mem_stripTangle_ends]
    exact ⟨rfl, Or.inr ⟨rfl, rfl, hs⟩⟩
  · have hz0 : (z.1 : ℝ) = 0 := ((mem_boundary_strip_iff z).1 hz).resolve_right
      fun h1 => hb ((stripRight_mem_boundary_iff z).2 h1)
    obtain rfl : z = stripLeftPoint := Prod.ext (Subtype.ext hz0) hB.1
    have hs : |s - (a₀ + a₁) / 2| ≤ w := by
      have e : a₀ + (a₁ - a₀) * ((0 + 1) / 2) = (a₀ + a₁) / 2 := by ring
      rw [← e]
      exact hB.2
    have hp' : (Sum.inl stripRightPoint, g s) ∈ K.1.2 l :=
      (hglue l (Sum.inr stripLeftPoint, g s) (Sum.inl stripRightPoint, g s)
        ((stripLeft_eq_stripRight_iff stripRightPoint stripLeftPoint).2 ⟨rfl, rfl, rfl⟩).symm
        rfl).1 hp
    obtain rfl : l = μ := eq_label_of_segment K hx₁ hg hV hμ hs hp'
    rw [mem_sumStripTangle_ends_inr, mem_stripTangle_ends]
    exact ⟨rfl, Or.inl ⟨rfl, rfl, hs⟩⟩

/-- **The lifts of two arcs that cross the cut.**  The map of two strips onto the left and the
right half of one strip glues the line `x = 1` of the first strip to the line `x = 0` of the
second.  The arc across the strip from height `h₀` with state `ε₀` to height `h₁` with state
`ε₁`, stacked above the arc from height `k₀` with state `δ₀` to height `k₁` with state `δ₁`,
crosses the middle line twice.  Its lifts are the pairs of halves of the upper arc with a state
`μ` at both new ends, stacked above the pairs of halves of the lower arc with a state `ν` at
both new ends, for all states `μ` and `ν`: the states of the two crossing points are chosen
independently of each other. -/
theorem lifts_stack_stripTangle (h₀ h₁ k₀ k₁ w : ℝ) (hw : 0 < w) (ε₀ ε₁ δ₀ δ₁ : ℤˣ) :
    IsSplittingHom.lifts (Sum.elim stripLeft stripRight)
        ((stripTangle h₀ h₁ w hw ε₀ ε₁).stack (stripTangle k₀ k₁ w hw δ₀ δ₁)) =
      range fun μ : ℤˣ × ℤˣ =>
        (sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ w hw ε₀ μ.1 μ.1 ε₁).stack
          (sumStripTangle k₀ ((k₀ + k₁) / 2) ((k₀ + k₁) / 2) k₁ w hw δ₀ μ.2 μ.2 δ₁) := by
  refine Subset.antisymm (fun K hK => ?_) ?_
  swap
  · rintro _ ⟨μ, rfl⟩
    exact stack_mem_lifts (sumStripTangle_mem_lifts h₀ h₁ w hw ε₀ μ.1 ε₁)
      (sumStripTangle_mem_lifts k₀ k₁ w hw δ₀ μ.2 δ₁)
  obtain ⟨hKB, -, hglue⟩ := mem_lifts_iff.1 hK
  have hx₁ : (Sum.inl stripRightPoint : (Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ)) ∈
      ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ)) := by
    rw [ModelWithCorners.boundary_disjointUnion]
    exact Or.inl ⟨_, (mem_boundary_strip_iff stripRightPoint).2 (Or.inr rfl), rfl⟩
  have hmem : ∀ q : ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ)) × ℝ, q ∈ K.1.1 ↔
      (Sum.elim stripLeft stripRight q.1, q.2) ∈
        Prod.map id Height.up '' (stripTangle h₀ h₁ w hw ε₀ ε₁).1.1 ∪
          Prod.map id Height.down '' (stripTangle k₀ k₁ w hw δ₀ δ₁).1.1 := by
    intro q
    rw [hKB]
    rfl
  have hup : ∀ s, |s - (h₀ + h₁) / 2| ≤ w → (Sum.inl stripRightPoint, Height.up s) ∈ K.1.1 := by
    intro s hs
    refine (hmem _).2 (Or.inl (mem_image_prodMap_id.2 ⟨s, rfl, ?_⟩))
    rw [mem_stripTangle_bands]
    have e : h₀ + (h₁ - h₀) * (1 / 2) = (h₀ + h₁) / 2 := by ring
    exact ⟨rfl, by rw [← e] at hs; exact hs⟩
  have hdown : ∀ s, |s - (k₀ + k₁) / 2| ≤ w →
      (Sum.inl stripRightPoint, Height.down s) ∈ K.1.1 := by
    intro s hs
    refine (hmem _).2 (Or.inr (mem_image_prodMap_id.2 ⟨s, rfl, ?_⟩))
    rw [mem_stripTangle_bands]
    have e : k₀ + (k₁ - k₀) * (1 / 2) = (k₀ + k₁) / 2 := by ring
    exact ⟨rfl, by rw [← e] at hs; exact hs⟩
  obtain ⟨μ, hμ, -⟩ := K.existsUnique_mem_ends (hup ((h₀ + h₁) / 2) (by simp [hw.le]))
    (TangleStack.mem_boundary_prod_real_iff.2 hx₁)
  obtain ⟨ν, hν, -⟩ := K.existsUnique_mem_ends (hdown ((k₀ + k₁) / 2) (by simp [hw.le]))
    (TangleStack.mem_boundary_prod_real_iff.2 hx₁)
  refine ⟨(μ, ν), (eq_of_mem_lifts_of_forall hK (stack_mem_lifts
    (sumStripTangle_mem_lifts h₀ h₁ w hw ε₀ μ ε₁) (sumStripTangle_mem_lifts k₀ k₁ w hw δ₀ ν δ₁))
    fun l p hp hb => ?_).symm⟩
  obtain ⟨x, t⟩ := p
  rcases (hmem _).1 (ends_subset_bands K l hp) with hB | hB
  · obtain ⟨s, rfl, hsB⟩ := mem_image_prodMap_id.1 hB
    exact Or.inl (mem_image_prodMap_id.2 ⟨s, rfl, mem_sumStripTangle_ends_of_crossing hglue
      Height.contDiff_up.continuous hw ε₀ ε₁ hup hμ hp hb hsB⟩)
  · obtain ⟨s, rfl, hsB⟩ := mem_image_prodMap_id.1 hB
    exact Or.inr (mem_image_prodMap_id.2 ⟨s, rfl, mem_sumStripTangle_ends_of_crossing hglue
      Height.contDiff_down.continuous hw δ₀ δ₁ hdown hν hp hb hsB⟩)

/-- The lifts of the two arcs are different tangles for different pairs of states: the pair of
states is read off at the two new ends over the first strip. -/
theorem injective_stack_sumStripTangle (h₀ h₁ k₀ k₁ w : ℝ) (hw : 0 < w) (ε₀ ε₁ δ₀ δ₁ : ℤˣ) :
    Function.Injective fun μ : ℤˣ × ℤˣ =>
      (sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ w hw ε₀ μ.1 μ.1 ε₁).stack
        (sumStripTangle k₀ ((k₀ + k₁) / 2) ((k₀ + k₁) / 2) k₁ w hw δ₀ μ.2 μ.2 δ₁) := by
  have hup : ∀ μ : ℤˣ × ℤˣ, (Sum.inl stripRightPoint, Height.up ((h₀ + h₁) / 2)) ∈
      ((sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ w hw ε₀ μ.1 μ.1 ε₁).stack
        (sumStripTangle k₀ ((k₀ + k₁) / 2) ((k₀ + k₁) / 2) k₁ w hw δ₀ μ.2 μ.2 δ₁)).1.2 μ.1 := by
    intro μ
    refine Or.inl (mem_image_prodMap_id.2 ⟨(h₀ + h₁) / 2, rfl, ?_⟩)
    rw [mem_sumStripTangle_ends_inl, mem_stripTangle_ends]
    exact ⟨rfl, Or.inr ⟨rfl, rfl, by simp [hw.le]⟩⟩
  have hdown : ∀ μ : ℤˣ × ℤˣ, (Sum.inl stripRightPoint, Height.down ((k₀ + k₁) / 2)) ∈
      ((sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ w hw ε₀ μ.1 μ.1 ε₁).stack
        (sumStripTangle k₀ ((k₀ + k₁) / 2) ((k₀ + k₁) / 2) k₁ w hw δ₀ μ.2 μ.2 δ₁)).1.2 μ.2 := by
    intro μ
    refine Or.inr (mem_image_prodMap_id.2 ⟨(k₀ + k₁) / 2, rfl, ?_⟩)
    rw [mem_sumStripTangle_ends_inl, mem_stripTangle_ends]
    exact ⟨rfl, Or.inr ⟨rfl, rfl, by simp [hw.le]⟩⟩
  have key : ∀ {T : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ))) ℤˣ}
      {p : ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ)) × ℝ} {l l' : ℤˣ},
      p ∈ T.1.2 l → p ∈ T.1.2 l' → l = l' := by
    intro T p l l' hl hl'
    have hp := T.ends_subset_inter_boundary l hl
    exact (T.existsUnique_mem_ends hp.1 hp.2).unique hl hl'
  intro μ μ' h
  have h' : (sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ w hw ε₀ μ.1 μ.1 ε₁).stack
      (sumStripTangle k₀ ((k₀ + k₁) / 2) ((k₀ + k₁) / 2) k₁ w hw δ₀ μ.2 μ.2 δ₁) =
    (sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ w hw ε₀ μ'.1 μ'.1 ε₁).stack
      (sumStripTangle k₀ ((k₀ + k₁) / 2) ((k₀ + k₁) / 2) k₁ w hw δ₀ μ'.2 μ'.2 δ₁) := h
  have h1 := hup μ'
  have h2 := hdown μ'
  rw [← h'] at h1 h2
  exact Prod.ext (key (hup μ) h1) (key (hdown μ) h2)

/-- **Two crossing points, four lifts.**  The two arcs across the strip, one stacked above the
other, have exactly four lifts to the two strips glued along the middle line: two states at each
of the two crossing points. -/
theorem ncard_lifts_stack_stripTangle (h₀ h₁ k₀ k₁ w : ℝ) (hw : 0 < w) (ε₀ ε₁ δ₀ δ₁ : ℤˣ) :
    (IsSplittingHom.lifts (Sum.elim stripLeft stripRight)
      ((stripTangle h₀ h₁ w hw ε₀ ε₁).stack (stripTangle k₀ k₁ w hw δ₀ δ₁))).ncard = 4 := by
  rw [lifts_stack_stripTangle, ← image_univ,
    ncard_image_of_injective _ (injective_stack_sumStripTangle h₀ h₁ k₀ k₁ w hw ε₀ ε₁ δ₀ δ₁),
    ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_units_int]

variable {R : Type*} [CommRing R] {r : Rˣ}
  {o : Manifold.Orientation ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}
  {o₀ : Manifold.Orientation ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
    ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ))}

/-- **The value on two arcs that cross the cut.**  Every splitting homomorphism for the cut of
the strip along its middle line sends the class of two arcs across the strip, one stacked above
the other, to the sum over the states `μ` and `ν` of the two crossing points of the class of the
lift with these states: the halves of the upper arc with the state `μ` at both new ends, stacked
above the halves of the lower arc with the state `ν` at both new ends.  There are four terms,
the states of the two crossing points being independent. -/
theorem apply_mk_stack_stripTangle_of_isSplittingHom
    {θ : StatedSkein o R r →ₐ[R] StatedSkein o₀ R r}
    (h : IsSplittingHom (Sum.inl '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 1})
      (Sum.inr '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 0}) (Sum.elim stripLeft stripRight) θ)
    (h₀ h₁ k₀ k₁ w : ℝ) (hw : 0 < w) (ε₀ ε₁ δ₀ δ₁ : ℤˣ) :
    θ (StatedSkein.mk o R r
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
    exact isVerticallyTransverse_stack
      (stripTangle_isVerticallyTransverse ⟨by norm_num, by norm_num⟩ hw ε₀ ε₁)
      (stripTangle_isVerticallyTransverse ⟨by norm_num, by norm_num⟩ hw δ₀ δ₁)
  rw [h.2 _ hT, lifts_stack_stripTangle,
    finsum_mem_range (injective_stack_sumStripTangle h₀ h₁ k₀ k₁ w hw ε₀ ε₁ δ₀ δ₁),
    finsum_eq_sum_of_fintype, Fintype.sum_prod_type]

end TwoArcs

/-! ### The faces of an ideal triangulation -/

section FaceMaps

variable {S D : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {o : Manifold.Orientation (𝓡∂ 2) S}
  {o' : Manifold.Orientation (𝓡∂ 2) D} {R : Type*} [CommRing R] {r : Rˣ} {F₀ E₀ : Type*}
  {Δ : Surface.IdealTriangulation S F₀ E₀} {τ : Surface.IdealTriangulation D Unit (Fin 3)}
  {χ : F₀ → D → S}

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡∂ 2) ∞ D] in
/-- The case of the sources.  Let `Δ` be an ideal triangulation of a surface and let `χ f` be
the characteristic maps of its faces, read on one ideal triangle `D`.  Then the maps `χ f` cut
the surface into copies of the triangle: the surface is the quotient of the disjoint union of
the faces, and only points of the sides of the triangles are identified. -/
theorem isCutFamily_of_isFaceMapFamily (h : Δ.IsFaceMapFamily τ χ) :
    IsCutFamily (𝓡∂ 2) χ :=
  ⟨h.isQuotientMap, fun _ _ _ _ hxy => h.eq_or_mem_boundary hxy⟩

omit [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡∂ 2) ∞ D] in
/-- The cuts of a triangulated surface into its faces are its interior edges: the boundary
components of the triangle are its three sides, the characteristic map of the face `f` sends the
side `k` onto the edge on which the side `k` of `f` lies, and the points of this side go to the
boundary of the surface exactly when that edge is a boundary edge. -/
theorem cuts_of_isFaceMapFamily (h : Δ.IsFaceMapFamily τ χ) (f : F₀) {x : D}
    (hx : x ∈ (𝓡∂ 2).boundary D) :
    ∃ k : Fin 3, χ f '' connectedComponentIn ((𝓡∂ 2).boundary D) x = Δ.edgeSet (Δ.side f k) ∧
      (χ f x ∈ (𝓡∂ 2).boundary S ↔ Δ.IsBoundaryEdge (Δ.side f k)) := by
  obtain ⟨k, y, hy, rfl⟩ := (Surface.IdealTriangulation.mem_boundary_unit_iff τ).1 hx
  exact ⟨k, by rw [Surface.IdealTriangulation.connectedComponentIn_boundary_unit τ hy,
    h.image_edgeSet f k], h.mem_boundary_iff_isBoundaryEdge f hy⟩

/-- **The triangular decomposition of the sources.**  For the characteristic maps `χ f` of the
faces of an ideal triangulation `Δ`, read on one ideal triangle, the notion says what the
sources say and nothing more: `ρ` is the decomposition homomorphism exactly when it sends the
class of every stated tangle that is vertically transverse to all the interior edges of `Δ` at
once, in one parametrisation of its bands, to the sum, over the lifts of the tangle to the faces,
of the tensor product over the faces of the classes of the pieces. -/
theorem stateSum_iff_of_isFaceMapFamily (h : Δ.IsFaceMapFamily τ χ)
    (ρ : StatedSkein o R r →ₐ[R] ⨂[R] _ : F₀, StatedSkein o' R r) :
    IsTriangularDecomposition.StateSum χ ρ ↔
      ∀ K : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ,
        K.IsJointlyVerticallyTransverse
            (fun e : {e : E₀ // ¬ Δ.IsBoundaryEdge e} => Δ.edgeSet e) →
        ρ (StatedSkein.mk o R r K) =
          ∑ᶠ (K₀ : F₀ → StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary D) ℤˣ)
            (_ : StatedTangle.IsFaceLift χ K K₀),
            PiTensorProduct.tprod R fun f => StatedSkein.mk o' R r (K₀ f) := by
  constructor
  · rintro ⟨-, hρ⟩ K hK
    exact hρ K ((StatedTangle.isJointlyVerticallyTransverse_congr h.range_cut).2 hK)
  · intro hρ
    exact ⟨isCutFamily_of_isFaceMapFamily h, fun K hK =>
      hρ K ((StatedTangle.isJointlyVerticallyTransverse_congr h.range_cut).1 hK)⟩

/-- The characteristic maps of the faces exist and are unique, so the triangular decomposition
for the smooth triangulation `Δ` is the state sum for the cut of the surface by these maps,
whether or not the faces are embedded: two sides of one face may be glued to each other. -/
theorem isTriangularDecomposition_iff_stateSum (h : Δ.IsFaceMapFamily τ χ)
    (hΔ : Δ.IsSmooth (𝓡∂ 2) o) (hτ : τ.IsSmooth (𝓡∂ 2) o')
    (ρ : StatedSkein o R r →ₐ[R] ⨂[R] _ : F₀, StatedSkein o' R r) :
    IsTriangularDecomposition Δ τ ρ ↔ IsTriangularDecomposition.StateSum χ ρ := by
  constructor
  · rintro ⟨-, -, χ', h', hρ⟩
    rwa [h.eq h']
  · exact fun hρ => ⟨hΔ, hτ, χ, h, hρ⟩

/-- **The triangular decomposition of the sources.**  Let `Δ` be a smooth ideal triangulation of
an oriented surface, with the characteristic maps `χ f` of its faces read on one smooth ideal
triangle.  Then `ρ` is
the triangular decomposition for `Δ` exactly when it sends the class of every stated tangle that
is vertically transverse to all the interior edges of `Δ` at once, in one parametrisation of its
bands, to the sum, over the lifts of the tangle to the faces, of the tensor product over the
faces of the classes of the pieces. -/
theorem isTriangularDecomposition_iff_of_isFaceMapFamily (h : Δ.IsFaceMapFamily τ χ)
    (hΔ : Δ.IsSmooth (𝓡∂ 2) o) (hτ : τ.IsSmooth (𝓡∂ 2) o')
    (ρ : StatedSkein o R r →ₐ[R] ⨂[R] _ : F₀, StatedSkein o' R r) :
    IsTriangularDecomposition Δ τ ρ ↔
      ∀ K : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ,
        K.IsJointlyVerticallyTransverse
            (fun e : {e : E₀ // ¬ Δ.IsBoundaryEdge e} => Δ.edgeSet e) →
        ρ (StatedSkein.mk o R r K) =
          ∑ᶠ (K₀ : F₀ → StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary D) ℤˣ)
            (_ : StatedTangle.IsFaceLift χ K K₀),
            PiTensorProduct.tprod R fun f => StatedSkein.mk o' R r (K₀ f) :=
  (isTriangularDecomposition_iff_stateSum h hΔ hτ ρ).trans (stateSum_iff_of_isFaceMapFamily h ρ)

/-- The triangular decomposition for `Δ` is determined on the stated tangles that are vertically
transverse to all the interior edges of `Δ` at once: two of them take the same value on the
class of such a tangle. -/
theorem apply_eq_of_isTriangularDecomposition_of_forall_edge
    {ρ ρ' : StatedSkein o R r →ₐ[R] ⨂[R] _ : F₀, StatedSkein o' R r}
    (h : IsTriangularDecomposition Δ τ ρ) (h' : IsTriangularDecomposition Δ τ ρ')
    (K : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ)
    (hK : K.IsJointlyVerticallyTransverse
      (fun e : {e : E₀ // ¬ Δ.IsBoundaryEdge e} => Δ.edgeSet e)) :
    ρ (StatedSkein.mk o R r K) = ρ' (StatedSkein.mk o R r K) := by
  obtain ⟨hΔ, hτ, χ, hχ, -⟩ := id h
  rw [(isTriangularDecomposition_iff_of_isFaceMapFamily hχ hΔ hτ ρ).1 h K hK,
    (isTriangularDecomposition_iff_of_isFaceMapFamily hχ hΔ hτ ρ').1 h' K hK]

/-- **One triangle.**  For a smooth ideal triangle `D`, triangulated by its single face, there
are no interior edges and nothing is cut: the triangular decomposition is the identification of
the stated skein algebra of `D` with its one-fold tensor power, and nothing else. -/
theorem isTriangularDecomposition_self_iff (hτ : τ.IsSmooth (𝓡∂ 2) o')
    (ρ : StatedSkein o' R r →ₐ[R] ⨂[R] _ : Unit, StatedSkein o' R r) :
    IsTriangularDecomposition τ τ ρ ↔
      ρ = PiTensorProduct.singleAlgHom (R := R) (A := fun _ : Unit => StatedSkein o' R r) () :=
  (isTriangularDecomposition_iff_stateSum (Surface.IdealTriangulation.IsFaceMapFamily.self τ)
    hτ hτ ρ).trans (isTriangularDecomposition_unit_id_iff ρ)

/-- In one triangle the class of a stated tangle goes to the class of the same tangle. -/
theorem apply_mk_of_isTriangularDecomposition_self
    {ρ : StatedSkein o' R r →ₐ[R] ⨂[R] _ : Unit, StatedSkein o' R r}
    (h : IsTriangularDecomposition τ τ ρ)
    (K : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary D) ℤˣ) :
    ρ (StatedSkein.mk o' R r K) = PiTensorProduct.tprod R fun _ => StatedSkein.mk o' R r K :=
  apply_mk_of_isTriangularDecomposition_unit_id
    ((isTriangularDecomposition_iff_stateSum
      (Surface.IdealTriangulation.IsFaceMapFamily.self τ) h.1 h.1 ρ).1 h) K

/-- A triangular decomposition is one for smooth triangulations compatible with the
orientations: the faces of `Δ` and the triangle are smoothly immersed, with their sides in
counterclockwise order. -/
theorem isSmooth_of_isTriangularDecomposition
    {ρ : StatedSkein o R r →ₐ[R] ⨂[R] _ : F₀, StatedSkein o' R r}
    (h : IsTriangularDecomposition Δ τ ρ) : Δ.IsSmooth (𝓡∂ 2) o ∧ τ.IsSmooth (𝓡∂ 2) o' :=
  ⟨h.1, h.2.1⟩

/-- The orientation of the surface matters: if `ρ` is a triangular decomposition for `Δ` on the
surface oriented by `o`, and `Δ` has a face, then no homomorphism is a triangular decomposition
for `Δ` on the surface with the reversed orientation, for which the sides of the faces follow
each other clockwise. -/
theorem not_isTriangularDecomposition_neg [Nonempty F₀]
    {ρ : StatedSkein o R r →ₐ[R] ⨂[R] _ : F₀, StatedSkein o' R r}
    (h : IsTriangularDecomposition Δ τ ρ)
    (ρ' : StatedSkein (-o) R r →ₐ[R] ⨂[R] _ : F₀, StatedSkein o' R r) :
    ¬ IsTriangularDecomposition Δ τ ρ' := fun h' =>
  Surface.IdealTriangulationSmoothSanity.not_isSmooth_neg h.1 h'.1

open Surface Surface.IdealTriangulation in
/-- A real example: the ideal triangle glued from one triangle with no sides identified, with
its smooth structure and orientation, has a triangular decomposition for its single face, the
identification of its stated skein algebra with the one-fold tensor power. -/
theorem isTriangularDecomposition_triangle [hs : Fact (SideLeTwo triangleSide)]
    (R : Type*) [CommRing R] (r : Rˣ) :
    IsTriangularDecomposition
      (o := IdealRealization.orientation (side := triangleSide))
      (o₀ := IdealRealization.orientation (side := triangleSide)) (R := R) (r := r)
      (ofSide triangleSide (fun e => ⟨(), e, rfl⟩) hs.out)
      (ofSide triangleSide (fun e => ⟨(), e, rfl⟩) hs.out)
      (PiTensorProduct.singleAlgHom (R := R) (A := fun _ : Unit => StatedSkein
        (IdealRealization.orientation (side := triangleSide)) R r) ()) :=
  (isTriangularDecomposition_self_iff
    (Surface.IdealTriangulationSmoothSanity.ofSide_isSmooth _) _).2 rfl

open Surface Surface.IdealTriangulation in
/-- The example without hypotheses: there is a smooth oriented surface with an ideal
triangulation by one triangle, no two sides of which are glued, and on it the identification of
the stated skein algebra with its one-fold tensor power is a triangular decomposition. -/
theorem exists_isTriangularDecomposition_triangle (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ (D : Type) (_ : TopologicalSpace D) (_ : ChartedSpace (EuclideanHalfSpace 2) D)
      (_ : IsManifold (𝓡∂ 2) ∞ D) (o : Manifold.Orientation (𝓡∂ 2) D)
      (τ : Surface.IdealTriangulation D Unit (Fin 3)),
      τ.side = triangleSide ∧
      IsTriangularDecomposition τ τ (PiTensorProduct.singleAlgHom (R := R)
        (A := fun _ : Unit => StatedSkein o R r) ()) := by
  have hs : Fact (SideLeTwo triangleSide) := ⟨fun p q r hpq _ => Or.inl (Prod.ext rfl hpq)⟩
  exact ⟨IdealRealization triangleSide, inferInstance, inferInstance, inferInstance,
    IdealRealization.orientation, ofSide triangleSide (fun e => ⟨(), e, rfl⟩) hs.out, rfl,
    isTriangularDecomposition_triangle R r⟩

end FaceMaps

/-! ### Real triangulations: glued faces -/

section Glued

open Surface Surface.IdealTriangulation

variable {R : Type*} [CommRing R] {r : Rˣ}

/-- The characteristic maps of the faces of an ideal triangulation, read on a copy of the ideal
triangle, exist. -/
theorem exists_isFaceMapFamily {S D : Type*} [TopologicalSpace S] [TopologicalSpace D]
    {F E : Type*} (Δ : IdealTriangulation S F E) (τ : IdealTriangulation D Unit (Fin 3)) :
    ∃ χ : F → D → S, Δ.IsFaceMapFamily τ χ := by
  have hτ := isHomeomorph_faceMap_unit τ
  exact ⟨fun f d => Δ.faceMap f (Function.surjInv hτ.surjective d), fun f x =>
    congrArg (Δ.faceMap f) (hτ.injective (Function.surjInv_eq hτ.surjective _))⟩

/-- **Glued points.**  Let two different sides, the side `k` of the face `f` and the side `k'`
of the face `f'`, lie on one edge of a triangulation; they may be two sides of one face.  The
characteristic maps of the two faces send the point of the first side at the parameter `t` and
the point of the second side at the parameter `1 - t` to one point of the surface. -/
theorem apply_sideAt_eq_of_side_eq {S D : Type*} [TopologicalSpace S] [TopologicalSpace D]
    {F E : Type*} {Δ : IdealTriangulation S F E} {τ : IdealTriangulation D Unit (Fin 3)}
    {χ : F → D → S} (hχ : Δ.IsFaceMapFamily τ χ) {f f' : F} {k k' : Fin 3}
    (hne : (f, k) ≠ (f', k')) (hside : Δ.side f k = Δ.side f' k') {t : ℝ} (h0 : 0 < t)
    (h1 : t < 1) :
    χ f (τ.faceMap () ⟨sideAt k t, sideAt_mem k h0 h1⟩) =
      χ f' (τ.faceMap () ⟨sideAt k' (1 - t), sideAt_mem k' (sub_pos.2 h1) (sub_lt_self 1 h0)⟩) := by
  rw [hχ f, hχ f', Δ.faceMap_eq_faceMap_iff]
  refine Or.inr ⟨k, k', hne, hside, sideAt_add_two k t, sideAt_add_two k' (1 - t), ?_, ?_⟩
  · show sideAt k' (1 - t) k' = sideAt k t (k + 1)
    rw [sideAt_self, sideAt_add_one]; ring
  · show sideAt k' (1 - t) (k' + 1) = sideAt k t k
    rw [sideAt_self, sideAt_add_one]

/-- **Real triangulations, with glued faces.**  Take any finite gluing pattern of triangles in
which every edge is one or two sides: a square from two triangles, a triangle with two of its
sides glued, a punctured torus.  The glued surface has its smooth structure, its orientation and
its triangulation by the faces of the pattern.  The characteristic maps `χ f` of the faces, read
on the ideal triangle, exist, and a homomorphism `ρ` is the triangular decomposition exactly
when it sends the class of every stated tangle that is vertically transverse to the interior
edges, the glued ones, all at once in one parametrisation of its bands, to the sum over the lifts
of the tangle to the faces. -/
theorem isTriangularDecomposition_ofSide_iff {F E : Type} [Finite F] {side : F → Fin 3 → E}
    [hs : Fact (SideLeTwo side)] [ht : Fact (SideLeTwo triangleSide)]
    (hsurj : ∀ e : E, ∃ f k, side f k = e) :
    ∃ χ : F → IdealRealization triangleSide → IdealRealization side,
      (ofSide side hsurj hs.out).IsFaceMapFamily
        (ofSide triangleSide (fun e => ⟨(), e, rfl⟩) ht.out) χ ∧
      ∀ ρ : StatedSkein (IdealRealization.orientation (side := side)) R r →ₐ[R]
          ⨂[R] _ : F, StatedSkein (IdealRealization.orientation (side := triangleSide)) R r,
        IsTriangularDecomposition (ofSide side hsurj hs.out)
            (ofSide triangleSide (fun e => ⟨(), e, rfl⟩) ht.out) ρ ↔
          ∀ K : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side)) ℤˣ,
            K.IsJointlyVerticallyTransverse
                (fun e : {e : E // ¬ (ofSide side hsurj hs.out).IsBoundaryEdge e} =>
                  (ofSide side hsurj hs.out).edgeSet e) →
            ρ (StatedSkein.mk _ R r K) =
              ∑ᶠ (K₀ : F → StatedTangle (𝓡∂ 2)
                  ((𝓡∂ 2).boundary (IdealRealization triangleSide)) ℤˣ)
                (_ : StatedTangle.IsFaceLift χ K K₀),
                PiTensorProduct.tprod R fun f => StatedSkein.mk _ R r (K₀ f) := by
  obtain ⟨χ, hχ⟩ := exists_isFaceMapFamily (ofSide side hsurj hs.out)
    (ofSide triangleSide (fun e => ⟨(), e, rfl⟩) ht.out)
  exact ⟨χ, hχ, fun ρ => isTriangularDecomposition_iff_of_isFaceMapFamily hχ
    (Surface.IdealTriangulationSmoothSanity.ofSide_isSmooth hsurj)
    (Surface.IdealTriangulationSmoothSanity.ofSide_isSmooth _) ρ⟩

/-- The orientation matters on every glued surface: for the reversed orientation, for which the
sides of the faces follow each other clockwise, no homomorphism is a triangular decomposition. -/
theorem not_isTriangularDecomposition_ofSide_neg {F E : Type} [Finite F] [Nonempty F]
    {side : F → Fin 3 → E} [hs : Fact (SideLeTwo side)] [ht : Fact (SideLeTwo triangleSide)]
    (hsurj : ∀ e : E, ∃ f k, side f k = e)
    (ρ : StatedSkein (-IdealRealization.orientation (side := side)) R r →ₐ[R]
      ⨂[R] _ : F, StatedSkein (IdealRealization.orientation (side := triangleSide)) R r) :
    ¬ IsTriangularDecomposition (ofSide side hsurj hs.out)
        (ofSide triangleSide (fun e => ⟨(), e, rfl⟩) ht.out) ρ :=
  fun h => Surface.IdealTriangulationSmoothSanity.not_isSmooth_neg_ofSide hsurj h.1

omit [CommRing R] in
/-- **Glued sides carry the same states.**  Let two different sides, the side `k` of the face `f`
and the side `k'` of the face `f'`, lie on one edge of a triangulation `Δ`; they may be two
sides of one face.  The point of the first side at the parameter `t` and the point of the second
side at the parameter `1 - t` are one point of the surface, and in every lift of a stated tangle
to the faces the ends of the pieces over these two points have the same states: at every height,
one of them has the state `l` exactly when the other one has. -/
theorem mem_ends_iff_of_mem_lifts_of_side_eq {S D : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace D]
    [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D] {F E : Type*}
    {Δ : IdealTriangulation S F E}
    {τ : IdealTriangulation D Unit (Fin 3)} {χ : F → D → S} (hχ : Δ.IsFaceMapFamily τ χ)
    {K : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ}
    {K₀ : F → StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary D) ℤˣ}
    (h : K₀ ∈ IsTriangularDecomposition.lifts χ K) {f f' : F} {k k' : Fin 3}
    (hne : (f, k) ≠ (f', k')) (hside : Δ.side f k = Δ.side f' k') {t : ℝ} (h0 : 0 < t)
    (h1 : t < 1) (l : ℤˣ) (z : ℝ) :
    (τ.faceMap () ⟨sideAt k t, sideAt_mem k h0 h1⟩, z) ∈ (K₀ f).1.2 l ↔
      (τ.faceMap () ⟨sideAt k' (1 - t), sideAt_mem k' (sub_pos.2 h1) (sub_lt_self 1 h0)⟩, z) ∈
        (K₀ f').1.2 l :=
  h.2.2 f f' l _ _ (apply_sideAt_eq_of_side_eq hχ hne hside h0 h1) rfl

/-- **A triangle with two sides glued.**  The pattern with the one face `![0, 0, 1]` is one
triangle whose sides `0` and `1` lie on the edge `0` and are glued to each other, a disc with a
puncture inside and one on its boundary; the glued edge is its only interior edge.  The
characteristic map of its face exists and is not injective, the face is not embedded; and on
this surface, with its smooth structure and orientation, `ρ` is the triangular decomposition
exactly when it sends the class of every stated tangle that is vertically transverse to the
glued edge to the sum over its lifts to the triangle, a tangle being cut where it crosses the
glued edge. -/
theorem isTriangularDecomposition_folded_iff {side : Unit → Fin 3 → Fin 2}
    (hside : side = fun _ => ![0, 0, 1]) [hs : Fact (SideLeTwo side)]
    [ht : Fact (SideLeTwo triangleSide)] (hsurj : ∀ e, ∃ f k, side f k = e) :
    ∃ χ : Unit → IdealRealization triangleSide → IdealRealization side,
      (ofSide side hsurj hs.out).IsFaceMapFamily
        (ofSide triangleSide (fun e => ⟨(), e, rfl⟩) ht.out) χ ∧
      ¬ Function.Injective (χ ()) ∧
      ∀ ρ : StatedSkein (IdealRealization.orientation (side := side)) R r →ₐ[R]
          ⨂[R] _ : Unit, StatedSkein (IdealRealization.orientation (side := triangleSide)) R r,
        IsTriangularDecomposition (ofSide side hsurj hs.out)
            (ofSide triangleSide (fun e => ⟨(), e, rfl⟩) ht.out) ρ ↔
          ∀ K : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side)) ℤˣ,
            K.IsVerticallyTransverse ((ofSide side hsurj hs.out).edgeSet 0) →
            ρ (StatedSkein.mk _ R r K) =
              ∑ᶠ (K₀ : Unit → StatedTangle (𝓡∂ 2)
                  ((𝓡∂ 2).boundary (IdealRealization triangleSide)) ℤˣ)
                (_ : StatedTangle.IsFaceLift χ K K₀),
                PiTensorProduct.tprod R fun f => StatedSkein.mk _ R r (K₀ f) := by
  subst hside
  obtain ⟨χ, hχ, hiff⟩ := isTriangularDecomposition_ofSide_iff (R := R) (r := r) hsurj
  have hb : ∀ e : Fin 2, (ofSide (fun _ : Unit => (![0, 0, 1] : Fin 3 → Fin 2)) hsurj
      hs.out).IsBoundaryEdge e ↔ e ≠ 0 := by
    intro e
    show (∃ p : Unit × Fin 3, (![0, 0, 1] : Fin 3 → Fin 2) p.2 = e ∧
      ∀ q : Unit × Fin 3, (![0, 0, 1] : Fin 3 → Fin 2) q.2 = e → q = p) ↔ e ≠ 0
    revert e
    decide
  -- the glued edge is the only interior edge
  have : Nonempty {e : Fin 2 // ¬ (ofSide (fun _ : Unit => (![0, 0, 1] : Fin 3 → Fin 2)) hsurj
      hs.out).IsBoundaryEdge e} := ⟨⟨0, fun h0 => (hb 0).1 h0 rfl⟩⟩
  have hc : ∀ e : {e : Fin 2 // ¬ (ofSide (fun _ : Unit => (![0, 0, 1] : Fin 3 → Fin 2)) hsurj
      hs.out).IsBoundaryEdge e}, (ofSide (fun _ : Unit => (![0, 0, 1] : Fin 3 → Fin 2)) hsurj
        hs.out).edgeSet e.1 = (ofSide (fun _ : Unit => (![0, 0, 1] : Fin 3 → Fin 2)) hsurj
          hs.out).edgeSet 0 := fun e => by
    rw [show e.1 = 0 from not_not.1 fun hne => e.2 ((hb e.1).2 hne)]
  refine ⟨χ, hχ, fun hinj => ?_, fun ρ => (hiff ρ).trans (forall_congr' fun K => by
    rw [StatedTangle.isJointlyVerticallyTransverse_iff_of_forall_eq hc])⟩
  · -- the points of the sides `0` and `1` at the parameter `1 / 2` have the same image
    have h0 : (0 : ℝ) < 1 / 2 := by norm_num
    have h1 : (1 / 2 : ℝ) < 1 := by norm_num
    have h3 := (isHomeomorph_faceMap_unit _).injective
      (hinj (apply_sideAt_eq_of_side_eq hχ (f := ()) (f' := ()) (k := 0) (k' := 1) (by decide)
        rfl h0 h1))
    have h4 := congrArg (fun x : idealTriangle => (x : Fin 3 → ℝ) 2) h3
    simp [sideAt] at h4
    norm_num at h4

end Glued

/-! ### A triangulation with two glued faces: the square cut by its diagonal -/

section Square

open Surface Surface.IdealTriangulation Surface.IdealRealization QuantumTraceSanity SquareCut
open GluingSanity (squareSide square)

variable {R : Type*} [CommRing R] {r : Rˣ}
  {ρ : StatedSkein (IdealRealization.orientation (side := squareSide)) R r →ₐ[R]
    ⨂[R] _ : Fin 2, StatedSkein (IdealRealization.orientation (side := triangleSide)) R r}

/-- **The two faces of the square are glued along the diagonal.**  The characteristic maps of
the two faces of the square, read on the ideal triangle, both send the side `0` of the triangle
onto the diagonal, the edge `0` of the square, and the two faces meet exactly in the
diagonal. -/
theorem squareFace_diagonal :
    squareFace 0 '' triangle.edgeSet 0 = square.edgeSet 0 ∧
      squareFace 1 '' triangle.edgeSet 0 = square.edgeSet 0 ∧
      range (squareFace 0) ∩ range (squareFace 1) = square.edgeSet 0 :=
  ⟨squareCut.image_edgeSet₁ 0, squareCut.image_edgeSet₂ 0, squareCut.range_map₁_inter_range_map₂⟩

/-- The maps that cut the square into its two faces are not injective taken together: a point
of one triangle and a point of the other one have the same image, on the diagonal. -/
theorem exists_squareFace_eq : ∃ x y, squareFace 0 x = squareFace 1 y := by
  have h : (square.edgeSet 0).Nonempty :=
    ⟨_, (square.isSidePoint_faceMap_sideAt 0 0 (t := 1 / 2) (by norm_num)
      (by norm_num)).mem_edgeSet⟩
  obtain ⟨z, hz⟩ := h
  rw [← squareFace_diagonal.2.2] at hz
  obtain ⟨⟨x, hx⟩, y, hy⟩ := hz
  exact ⟨x, y, hx.trans hy.symm⟩

/-- The characteristic maps of the faces of the square are determined by the triangulation: the
triangular decomposition of the square does not rest on a choice of the maps that cut it. -/
theorem eq_squareFace_of_isFaceMapFamily
    {χ : Fin 2 → IdealRealization triangleSide → IdealRealization squareSide}
    (h : square.IsFaceMapFamily triangle χ) : χ = squareFace :=
  h.eq isFaceMapFamily_squareFace

/-- **The triangular decomposition of the square.**  The square, with its smooth structure and
its orientation, is triangulated by its diagonal into two ideal triangles, glued along the side
`0` of each.  A homomorphism `ρ` from its stated skein algebra to the tensor square of the
stated skein algebra of the ideal triangle is the triangular decomposition exactly when it sends
the class of every stated tangle that is vertically transverse to the diagonal to the sum, over
the lifts of the tangle to the two faces, of the tensor product of the classes of the two
pieces. -/
theorem isTriangularDecomposition_square_iff
    (ρ : StatedSkein (IdealRealization.orientation (side := squareSide)) R r →ₐ[R]
      ⨂[R] _ : Fin 2, StatedSkein (IdealRealization.orientation (side := triangleSide)) R r) :
    IsTriangularDecomposition square triangle ρ ↔
      ∀ K : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization squareSide),
        K.IsVerticallyTransverse (square.edgeSet 0) →
        ρ (StatedSkein.mk IdealRealization.orientation R r K) =
          ∑ᶠ K₀ ∈ IsTriangularDecomposition.lifts squareFace K,
            PiTensorProduct.tprod R fun f =>
              StatedSkein.mk IdealRealization.orientation R r (K₀ f) := by
  -- the diagonal is the only interior edge
  have : Nonempty {e : Fin 5 // ¬ square.IsBoundaryEdge e} :=
    ⟨⟨0, fun h0 => (GluingSanity.square_isBoundaryEdge_iff 0).1 h0 rfl⟩⟩
  have hc : ∀ e : {e : Fin 5 // ¬ square.IsBoundaryEdge e},
      square.edgeSet e.1 = square.edgeSet 0 := fun e => by
    rw [show e.1 = 0 from
      not_not.1 fun hne => e.2 ((GluingSanity.square_isBoundaryEdge_iff e.1).2 hne)]
  exact (isTriangularDecomposition_iff_of_isFaceMapFamily isFaceMapFamily_squareFace
    square_isSmooth triangle_isSmooth ρ).trans (forall_congr' fun K => by
      rw [StatedTangle.isJointlyVerticallyTransverse_iff_of_forall_eq hc]
      exact Iff.rfl)

/-- The orientation of the square matters: with the reversed orientation, for which the sides
of its two faces follow each other clockwise, the square has no triangular decomposition. -/
theorem not_isTriangularDecomposition_square_neg
    (ρ : StatedSkein (-IdealRealization.orientation (side := squareSide)) R r →ₐ[R]
      ⨂[R] _ : Fin 2, StatedSkein (IdealRealization.orientation (side := triangleSide)) R r) :
    ¬ IsTriangularDecomposition square triangle ρ := fun h =>
  IdealTriangulationSmoothSanity.not_isSmooth_neg square_isSmooth h.1

/-- The arc of the thickened square around a corner of its face `0` does not pass over the
diagonal, so it is vertically transverse to the interior edge of the square. -/
theorem squareCornerArc_isVerticallyTransverse (ε₁ ε₂ : ℤˣ) (e : Fin 5)
    (he : ¬ square.IsBoundaryEdge e) :
    (squareCornerArc ε₁ ε₂).IsVerticallyTransverse (square.edgeSet e) := by
  obtain rfl : e = 0 := not_not.1 fun h => he ((GluingSanity.square_isBoundaryEdge_iff e).2 h)
  exact isVerticallyTransverse_of_forall_notMem _ _ (squareCornerArc_notMem_edgeSet ε₁ ε₂)

/-- **The lifts of an arc that stays in one face.**  The arc of the thickened square around a
corner of its face `0`, between two sides of the square, has exactly one lift to the two faces:
the same arc of the triangle, with the same states, for the face `0`, and the empty tangle for
the face `1`. -/
theorem faceLifts_squareCornerArc (ε₁ ε₂ : ℤˣ) :
    IsTriangularDecomposition.lifts squareFace (squareCornerArc ε₁ ε₂) =
      {![SquareCut.cornerArc ε₁ ε₂, StatedTangle.empty (𝓡∂ 2) _ ℤˣ]} := by
  ext K₀
  exact isFaceLift_squareCornerArc_iff ε₁ ε₂ K₀

/-- **The lifts of the arc across the diagonal.**  The arc of the thickened square that goes
from a side of the face `0`, with state `ε₁`, across the diagonal to a side of the face `1`,
with state `ε₂`, has exactly two lifts to the two faces, one for each state `μ` at the point
where it crosses the diagonal: its piece in the face `0`, with the states `ε₁` and `μ`, and its
piece in the face `1`, with the states `ε₂` and `μ`.  The state at the diagonal is the same in
the two faces, and the states of the two ends on the sides of the square are kept. -/
theorem faceLifts_squareArc (ε₁ ε₂ : ℤˣ) :
    IsTriangularDecomposition.lifts squareFace (squareArc ε₁ ε₂) =
      {![lowerPiece ε₁ 1, upperPiece ε₂ 1], ![lowerPiece ε₁ (-1), upperPiece ε₂ (-1)]} := by
  ext K₀
  rw [mem_insert_iff, mem_singleton_iff]
  refine (isFaceLift_squareArc_iff ε₁ ε₂ K₀).trans ⟨?_, ?_⟩
  · rintro ⟨μ, rfl⟩
    rcases Int.units_eq_one_or μ with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    exacts [⟨1, rfl⟩, ⟨-1, rfl⟩]

/-- Two pieces with different states at the diagonal are not a lift of the arc across the
diagonal: the two ends that are glued to each other have the same state. -/
theorem notMem_faceLifts_squareArc (ε₁ ε₂ : ℤˣ) :
    ![lowerPiece ε₁ 1, upperPiece ε₂ (-1)] ∉
      IsTriangularDecomposition.lifts squareFace (squareArc ε₁ ε₂) := by
  rw [faceLifts_squareArc, mem_insert_iff, mem_singleton_iff]
  rintro (e | e)
  · exact upperPiece_ne ε₂ (congrFun e 1).symm
  · exact lowerPiece_ne ε₁ (congrFun e 0)

/-- **The value on an arc that stays in one face.**  Every triangular decomposition of the
square sends the class of the arc around a corner of the face `0`, which does not meet the
diagonal, to the class of the same arc of the triangle in the factor of the face `0`, tensor
the unit, the class of the empty tangle, in the factor of the face `1`: nothing is summed. -/
theorem apply_mk_squareCornerArc_of_isTriangularDecomposition
    (h : IsTriangularDecomposition square triangle ρ) (ε₁ ε₂ : ℤˣ) :
    ρ (StatedSkein.mk IdealRealization.orientation R r (squareCornerArc ε₁ ε₂)) =
      PiTensorProduct.tprod R
        ![StatedSkein.mk IdealRealization.orientation R r (SquareCut.cornerArc ε₁ ε₂), 1] := by
  rw [(isTriangularDecomposition_square_iff ρ).1 h _ (squareCornerArc_isVerticallyTransverse
    ε₁ ε₂ 0 fun h0 => (GluingSanity.square_isBoundaryEdge_iff 0).1 h0 rfl),
    faceLifts_squareCornerArc, finsum_mem_singleton]
  refine congrArg _ (funext fun f => ?_)
  fin_cases f <;> rfl

/-- **The value on the arc across the diagonal.**  Every triangular decomposition of the square
sends the class of the arc across the diagonal, with the states `ε₁` and `ε₂` at its ends, to
the sum over the two states `μ` at the diagonal of the tensor product of the classes of its two
pieces: the piece in the face `0` with the states `ε₁`, `μ`, and the piece in the face `1` with
the states `ε₂`, `μ`.  This is the state sum of the sources across a glued edge. -/
theorem apply_mk_squareArc_of_isTriangularDecomposition
    (h : IsTriangularDecomposition square triangle ρ) (ε₁ ε₂ : ℤˣ) :
    ρ (StatedSkein.mk IdealRealization.orientation R r (squareArc ε₁ ε₂)) =
      PiTensorProduct.tprod R
          ![StatedSkein.mk IdealRealization.orientation R r (lowerPiece ε₁ 1),
            StatedSkein.mk IdealRealization.orientation R r (upperPiece ε₂ 1)] +
        PiTensorProduct.tprod R
          ![StatedSkein.mk IdealRealization.orientation R r (lowerPiece ε₁ (-1)),
            StatedSkein.mk IdealRealization.orientation R r (upperPiece ε₂ (-1))] := by
  have hne : (![lowerPiece ε₁ 1, upperPiece ε₂ 1] :
      Fin 2 → StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide)) ≠
        ![lowerPiece ε₁ (-1), upperPiece ε₂ (-1)] :=
    fun e => lowerPiece_ne ε₁ (congrFun e 0)
  rw [(isTriangularDecomposition_square_iff ρ).1 h _ (squareArc_isVerticallyTransverse ε₁ ε₂ 0
    fun h0 => (GluingSanity.square_isBoundaryEdge_iff 0).1 h0 rfl),
    faceLifts_squareArc, finsum_mem_pair hne]
  congr 1 <;> exact congrArg _ (funext fun f => by fin_cases f <;> rfl)

/-- **A real arc in one face of the square, with its value.**  For all states `ε₁`, `ε₂` there
are a vertical arc of the thickened square from a point of the edge `2`, with state `ε₁`, to a
point of the edge `1`, with state `ε₂`, two sides of the face `0`, and a vertical arc of the
thickened triangle from its side `2` to its side `1` with the same states, such that every
triangular decomposition of the square sends the class of the first to the class of the second
in the factor of the face `0`, tensor the unit in the factor of the face `1`. -/
theorem exists_cornerArc_forall_isTriangularDecomposition (R : Type*) [CommRing R] (r : Rˣ)
    (ε₁ ε₂ : ℤˣ) :
    ∃ (K : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization squareSide))
      (C : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization triangleSide))
      (p₁ p₂ : IdealRealization squareSide × ℝ) (q₁ q₂ : IdealRealization triangleSide × ℝ),
      K.IsVerticalArc p₁ p₂ ε₁ ε₂ ∧ p₁.1 ∈ square.edgeSet 2 ∧ p₂.1 ∈ square.edgeSet 1 ∧
      C.IsVerticalArc q₁ q₂ ε₁ ε₂ ∧ q₁.1 ∈ triangle.edgeSet 2 ∧ q₂.1 ∈ triangle.edgeSet 1 ∧
      ∀ ρ : StatedSkein (IdealRealization.orientation (side := squareSide)) R r →ₐ[R]
          ⨂[R] _ : Fin 2, StatedSkein (IdealRealization.orientation (side := triangleSide)) R r,
        IsTriangularDecomposition square triangle ρ →
          ρ (StatedSkein.mk IdealRealization.orientation R r K) =
            PiTensorProduct.tprod R ![StatedSkein.mk IdealRealization.orientation R r C, 1] := by
  obtain ⟨q₁, q₂, hC, h₁, h₂⟩ := cornerArc_isVerticalArc ε₁ ε₂
  exact ⟨squareCornerArc ε₁ ε₂, SquareCut.cornerArc ε₁ ε₂, _, _, q₁, q₂,
    squareCornerArc_isVerticalArc ε₁ ε₂,
    (square.isSidePoint_faceMap_sideAt 0 2 (t := 1 / 2) (by norm_num) (by norm_num)).mem_edgeSet,
    (square.isSidePoint_faceMap_sideAt 0 1 (t := 1 / 2) (by norm_num) (by norm_num)).mem_edgeSet,
    hC, h₁, h₂,
    fun _ h => apply_mk_squareCornerArc_of_isTriangularDecomposition h ε₁ ε₂⟩

/-- **A real arc across the diagonal of the square, its pieces and its lifts.**  For all states
`ε₁`, `ε₂` the tangle `squareArc ε₁ ε₂` is a vertical arc of the thickened square from a point of
the edge `1`, a side of the face `0`, with state `ε₁`, to a point of the edge `3`, a side of the
face `1`, with state `ε₂`.  For each state `μ` the tangles `lowerPiece ε₁ μ` and
`upperPiece ε₂ μ` are vertical arcs of the thickened triangle from its side `1` to its side `0`,
the side that is glued to the diagonal, with the states `ε₁`, `μ` and `ε₂`, `μ`.  The lifts of
the arc to the two faces are the two pairs of these pieces with one state `μ` at the diagonal;
the value of every triangular decomposition on the arc is the sum over these two lifts
(`apply_mk_squareArc_of_isTriangularDecomposition`). -/
theorem squareArc_isVerticalArc_and_faceLifts (ε₁ ε₂ : ℤˣ) :
    (∃ p₁ p₂ : IdealRealization squareSide × ℝ, (squareArc ε₁ ε₂).IsVerticalArc p₁ p₂ ε₁ ε₂ ∧
      p₁.1 ∈ square.edgeSet 1 ∧ p₂.1 ∈ square.edgeSet 3) ∧
    (∀ μ : ℤˣ, ∃ q₁ q₂ : IdealRealization triangleSide × ℝ,
      (lowerPiece ε₁ μ).IsVerticalArc q₁ q₂ ε₁ μ ∧ q₁.1 ∈ triangle.edgeSet 1 ∧
        q₂.1 ∈ triangle.edgeSet 0) ∧
    (∀ μ : ℤˣ, ∃ q₁ q₂ : IdealRealization triangleSide × ℝ,
      (upperPiece ε₂ μ).IsVerticalArc q₁ q₂ ε₂ μ ∧ q₁.1 ∈ triangle.edgeSet 1 ∧
        q₂.1 ∈ triangle.edgeSet 0) ∧
    IsTriangularDecomposition.lifts squareFace (squareArc ε₁ ε₂) =
      {![lowerPiece ε₁ 1, upperPiece ε₂ 1], ![lowerPiece ε₁ (-1), upperPiece ε₂ (-1)]} := by
  refine ⟨⟨_, _, squareArc_isVerticalArc ε₁ ε₂,
    (square.isSidePoint_faceMap_sideAt 0 1 (t := 1 / 2) (by norm_num) (by norm_num)).mem_edgeSet,
    (square.isSidePoint_faceMap_sideAt 1 1 (t := 1 / 2) (by norm_num) (by norm_num)).mem_edgeSet⟩,
    fun μ => ?_, fun μ => ?_, faceLifts_squareArc ε₁ ε₂⟩
  · obtain ⟨q₁, q₂, -, -, hL, h₁, h₂⟩ := lowerPiece_isVerticalArc ε₁ μ
    exact ⟨q₁, q₂, hL, h₁, h₂⟩
  · obtain ⟨q₁, q₂, -, -, hU, h₁, h₂⟩ := upperPiece_isVerticalArc ε₂ μ
    exact ⟨q₁, q₂, hU, h₁, h₂⟩

end Square

/-! ### The theorems of the sources: existence, uniqueness, cuts in either order -/

section SplittingTheorem

variable {S S₁ S₂ S₁₂ : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S₂] [ChartedSpace (EuclideanHalfSpace 2) S₂]
  [IsManifold (𝓡∂ 2) ∞ S₂] [TopologicalSpace S₁₂] [ChartedSpace (EuclideanHalfSpace 2) S₁₂]
  [IsManifold (𝓡∂ 2) ∞ S₁₂] {o : Manifold.Orientation (𝓡∂ 2) S}
  {o₁ : Manifold.Orientation (𝓡∂ 2) S₁} {o₂ : Manifold.Orientation (𝓡∂ 2) S₂}
  {o₁₂ : Manifold.Orientation (𝓡∂ 2) S₁₂} {R : Type*} [CommRing R] {r : Rˣ}

/-- **The splitting homomorphism exists and is unique.**  Every gluing of two boundary edges of
an oriented surface `S`, with the glued surface `S₁`, has exactly one splitting homomorphism:
the sum of the lifts is well defined on the classes of the stated tangles that are vertically
transverse to the glued arc, these classes span, and the map is multiplicative. -/
theorem existsUnique_isSplittingHom_of_isEdgeGluing {a b : Set S} {pr : S → S₁}
    (h : Surface.IsEdgeGluing o o₁ a b pr) :
    ∃! θ : StatedSkein o₁ R r →ₐ[R] StatedSkein o R r, IsSplittingHom a b pr θ :=
  h.existsUnique_isSplittingHom

/-- **The lifts are the choices of a state at each crossing.**  For every gluing of two boundary
edges of an oriented surface `S`, with the glued surface `S₁`, let `T` be a stated tangle of `S₁`
that is vertically transverse to the glued arc.  Then the points of `T` over the arc form `k`
pairwise disjoint vertical segments, each over a point of the arc, and `T` has exactly `2 ^ k`
lifts to `S`: two for a tangle that crosses the arc once, four for two crossings, one for a
tangle that does not meet the arc. -/
theorem exists_ncard_lifts_eq_two_pow_of_isEdgeGluing {a b : Set S} {pr : S → S₁}
    (h : Surface.IsEdgeGluing o o₁ a b pr) {T : StatedSurfaceTangle (𝓡∂ 2) S₁}
    (hT : T.IsVerticallyTransverse (pr '' a)) :
    ∃ (k : ℕ) (x : Fin k → S₁) (lo hi : Fin k → ℝ), (∀ i, x i ∈ pr '' a ∧ lo i < hi i) ∧
      {p | p ∈ T.1.1 ∧ p.1 ∈ pr '' a} = ⋃ i, {x i} ×ˢ Icc (lo i) (hi i) ∧
      (Pairwise fun i i' =>
        Disjoint ({x i} ×ˢ Icc (lo i) (hi i)) ({x i'} ×ˢ Icc (lo i') (hi i'))) ∧
      (IsSplittingHom.lifts pr T).Finite ∧ (IsSplittingHom.lifts pr T).ncard = 2 ^ k := by
  have := h.t2Space
  have := h.secondCountableTopology
  have := h.t2Space_source
  exact h.isCutMap.exists_ncard_lifts_eq
    ((StatedTangle.isWallTransverse_iff h.isPreconnected_image T).2 hT)

/-- **The sum over the lifts has `2 ^ k` terms.**  A splitting homomorphism sends the class of a
stated tangle that is vertically transverse to the glued arc, and meets it in `k` vertical
segments, to the sum of the classes of `2 ^ k` different stated tangles of the cut surface, its
lifts.  The sum is never empty. -/
theorem exists_card_eq_two_pow_and_apply_mk_eq_sum {a b : Set S} {pr : S → S₁}
    {θ : StatedSkein o₁ R r →ₐ[R] StatedSkein o R r} (h : IsSplittingHom a b pr θ)
    {T : StatedSurfaceTangle (𝓡∂ 2) S₁} (hT : T.IsVerticallyTransverse (pr '' a)) :
    ∃ (k : ℕ) (x : Fin k → S₁) (lo hi : Fin k → ℝ)
      (s : Finset (StatedSurfaceTangle (𝓡∂ 2) S)), (∀ i, x i ∈ pr '' a ∧ lo i < hi i) ∧
      {p | p ∈ T.1.1 ∧ p.1 ∈ pr '' a} = ⋃ i, {x i} ×ˢ Icc (lo i) (hi i) ∧
      (Pairwise fun i i' =>
        Disjoint ({x i} ×ˢ Icc (lo i) (hi i)) ({x i'} ×ˢ Icc (lo i') (hi i'))) ∧
      IsSplittingHom.lifts pr T = s ∧ s.card = 2 ^ k ∧
      θ (StatedSkein.mk o₁ R r T) = ∑ T₀ ∈ s, StatedSkein.mk o R r T₀ := by
  obtain ⟨k, x, lo, hi, hx, hseg, hdis, hfin, hcard⟩ :=
    exists_ncard_lifts_eq_two_pow_of_isEdgeGluing h.1 hT
  have hs : IsSplittingHom.lifts pr T = hfin.toFinset := hfin.coe_toFinset.symm
  refine ⟨k, x, lo, hi, hfin.toFinset, hx, hseg, hdis, hs, ?_, apply_mk_eq_sum h hT _ hs⟩
  rw [← hcard, Set.ncard_eq_toFinset_card _ hfin]

/-- **The plane cut along a line has its splitting homomorphism.**  Two closed half-planes are
glued along their boundary lines to the plane, the second one after a half turn; both surfaces
are charted over the half-plane.  This cut of the plane along a line has exactly one splitting
homomorphism, from the stated skein algebra of the plane to that of the two half-planes. -/
theorem existsUnique_isSplittingHom_halfPlanes
    (w : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))))) :
    ∃! θ : StatedSkein
          (Manifold.OverHalfSpace.orientation 2 (Manifold.Orientation.ofModel (𝓡 2) w)) R r →ₐ[R]
        StatedSkein ((Manifold.Orientation.ofModel (𝓡∂ 2) w).sum
          (Manifold.Orientation.ofModel (𝓡∂ 2) w)) R r,
      IsSplittingHom (Sum.inl '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
        (Sum.inr '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
        (Manifold.OverHalfSpace.diffeomorph 2 (EuclideanSpace ℝ (Fin 2)) ∞ ∘
          Sum.elim (fun x : EuclideanHalfSpace 2 => (x.val : EuclideanSpace ℝ (Fin 2)))
            (fun x : EuclideanHalfSpace 2 => -(x.val : EuclideanSpace ℝ (Fin 2)))) θ :=
  existsUnique_isSplittingHom_of_isEdgeGluing
    (Surface.EdgeGluingSanity.isEdgeGluing_halfPlanes_overHalfSpace w)

/-- **Cuts along two disjoint arcs can be done in either order.**  For two pairs of boundary
edges of `S`, glued one after the other in the two orders with the same composite projection,
the two composites of splitting homomorphisms from the stated skein algebra of the doubly glued
surface to that of `S` are equal. -/
theorem comp_eq_comp_of_isSplittingHom {a₁ b₁ a₂ b₂ : Set S} {p₁ : S → S₁} {p₂ : S → S₂}
    {q₁ : S₁ → S₁₂} {q₂ : S₂ → S₁₂} {θ₁ : StatedSkein o₁ R r →ₐ[R] StatedSkein o R r}
    {θ₂ : StatedSkein o₂ R r →ₐ[R] StatedSkein o R r}
    {η₁ : StatedSkein o₁₂ R r →ₐ[R] StatedSkein o₁ R r}
    {η₂ : StatedSkein o₁₂ R r →ₐ[R] StatedSkein o₂ R r}
    (hθ₁ : IsSplittingHom a₁ b₁ p₁ θ₁) (hθ₂ : IsSplittingHom a₂ b₂ p₂ θ₂)
    (hη₁ : IsSplittingHom (p₁ '' a₂) (p₁ '' b₂) q₁ η₁)
    (hη₂ : IsSplittingHom (p₂ '' a₁) (p₂ '' b₁) q₂ η₂) (hq : q₁ ∘ p₁ = q₂ ∘ p₂) :
    θ₁.comp η₁ = θ₂.comp η₂ :=
  hθ₁.comp_eq_comp hθ₂ hη₁ hη₂ hq

end SplittingTheorem

/-! ### The bigon cut into two bigons, with nothing assumed -/

section BigonCut

variable {R : Type*} [CommRing R] {r : Rˣ}

/-- **The bigon cut into two bigons has exactly one splitting homomorphism.**  The strip
`[0, 1] × ℝ`, with the orientation of the bigon, is a punctured bordered surface: the closed
half-plane without the origin, in polar coordinates.  The maps onto its left and its right half
glue the boundary edge `x = 1` of one copy of the strip to the boundary edge `x = 0` of a second
copy, compatibly with the orientations, and this cut of the bigon along its middle line has
exactly one splitting homomorphism.  No hypothesis. -/
theorem isEdgeGluing_strip_and_existsUnique_isSplittingHom :
    Surface.IsEdgeGluing (Bigon.orientation.sum Bigon.orientation) Bigon.orientation
        (Sum.inl '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 1})
        (Sum.inr '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 0}) (Sum.elim stripLeft stripRight) ∧
      ∃! θ : StatedSkein Bigon.orientation R r →ₐ[R]
          StatedSkein (Bigon.orientation.sum Bigon.orientation) R r,
        IsSplittingHom (Sum.inl '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 1})
          (Sum.inr '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 0})
          (Sum.elim stripLeft stripRight) θ :=
  ⟨StripHalves.isEdgeGluing, StripHalves.existsUnique_isSplittingHom R r⟩

/-- **The splitting homomorphism of the bigon, computed.**  The cut of the strip along its
middle line has a splitting homomorphism `θ`, and `θ` sends the class of the arc across the
strip, with the states `ε₀` and `ε₁` at its ends, to the sum of the classes of its two halves
with the state `+1` at both new ends and with the state `-1` at both new ends; it sends the
class of two such arcs, one stacked above the other, to the sum of the four classes of their
halves with the states `μ`, `μ` at the new ends of the first and `ν`, `ν` at those of the
second.  No hypothesis. -/
theorem exists_isSplittingHom_strip_and_apply :
    ∃ θ : StatedSkein Bigon.orientation R r →ₐ[R]
        StatedSkein (Bigon.orientation.sum Bigon.orientation) R r,
      IsSplittingHom (Sum.inl '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 1})
        (Sum.inr '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 0}) (Sum.elim stripLeft stripRight) θ ∧
      (∀ (h₀ h₁ w : ℝ) (hw : 0 < w) (ε₀ ε₁ : ℤˣ),
        θ (StatedSkein.mk Bigon.orientation R r (stripTangle h₀ h₁ w hw ε₀ ε₁)) =
          StatedSkein.mk (Bigon.orientation.sum Bigon.orientation) R r
              (sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ w hw ε₀ 1 1 ε₁) +
            StatedSkein.mk (Bigon.orientation.sum Bigon.orientation) R r
              (sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ w hw ε₀ (-1) (-1) ε₁)) ∧
      ∀ (h₀ h₁ k₀ k₁ w : ℝ) (hw : 0 < w) (ε₀ ε₁ δ₀ δ₁ : ℤˣ),
        θ (StatedSkein.mk Bigon.orientation R r
            ((stripTangle h₀ h₁ w hw ε₀ ε₁).stack (stripTangle k₀ k₁ w hw δ₀ δ₁))) =
          ∑ μ : ℤˣ, ∑ ν : ℤˣ, StatedSkein.mk (Bigon.orientation.sum Bigon.orientation) R r
            ((sumStripTangle h₀ ((h₀ + h₁) / 2) ((h₀ + h₁) / 2) h₁ w hw ε₀ μ μ ε₁).stack
              (sumStripTangle k₀ ((k₀ + k₁) / 2) ((k₀ + k₁) / 2) k₁ w hw δ₀ ν ν δ₁)) := by
  obtain ⟨θ, hθ, -⟩ := StripHalves.existsUnique_isSplittingHom R r
  exact ⟨θ, hθ, fun h₀ h₁ w hw ε₀ ε₁ => apply_mk_stripTangle_of_isSplittingHom hθ h₀ h₁ w hw ε₀ ε₁,
    fun h₀ h₁ k₀ k₁ w hw ε₀ ε₁ δ₀ δ₁ =>
      apply_mk_stack_stripTangle_of_isSplittingHom hθ h₀ h₁ k₀ k₁ w hw ε₀ ε₁ δ₀ δ₁⟩

/-- **The splitting homomorphism of the bigon is injective**: the second part of the splitting
theorem of the sources, for the bigon cut along its middle line into two bigons. -/
theorem injective_of_isSplittingHom_strip
    {θ : StatedSkein Bigon.orientation R r →ₐ[R]
      StatedSkein (Bigon.orientation.sum Bigon.orientation) R r}
    (h : IsSplittingHom (Sum.inl '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 1})
      (Sum.inr '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 0}) (Sum.elim stripLeft stripRight) θ) :
    Function.Injective θ :=
  StripHalves.injective_of_isSplittingHom h

/-- **The splitting homomorphism of the bigon is its coproduct.**  For every splitting
homomorphism `θ` of the cut of the strip along its middle line there are a coproduct `Δ` of the
stated skein algebra of the bigon (`Skein.Bigon.IsCoproduct`), with values in the tensor square,
and a linear map `g` from the stated skein module of two strips to the tensor square such that
`Δ = g ∘ θ`; here `g` sends the class of two arcs, one across each strip, to the tensor product
of the classes of the two arcs. -/
theorem exists_isCoproduct_of_isSplittingHom_strip
    {θ : StatedSkein Bigon.orientation R r →ₐ[R]
      StatedSkein (Bigon.orientation.sum Bigon.orientation) R r}
    (h : IsSplittingHom (Sum.inl '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 1})
      (Sum.inr '' {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 0}) (Sum.elim stripLeft stripRight) θ) :
    ∃ (Δ : StatedSkein Bigon.orientation R r →ₐ[R]
        ⨂[R] _ : Fin 2, StatedSkein Bigon.orientation R r)
      (g : StatedSkein (Bigon.orientation.sum Bigon.orientation) R r →ₗ[R]
        ⨂[R] _ : Fin 2, StatedSkein Bigon.orientation R r),
      Bigon.IsCoproduct R r Δ ∧ (∀ x, Δ x = g (θ x)) ∧
        ∀ (a₀ a₁ b₀ b₁ w : ℝ) (hw : 0 < w) (ε₀ ε₁ δ₀ δ₁ : ℤˣ),
          g (StatedSkein.mk (Bigon.orientation.sum Bigon.orientation) R r
              (sumStripTangle a₀ a₁ b₀ b₁ w hw ε₀ ε₁ δ₀ δ₁)) =
            PiTensorProduct.tprod R
              ![StatedSkein.mk Bigon.orientation R r (stripTangle a₀ a₁ w hw ε₀ ε₁),
                StatedSkein.mk Bigon.orientation R r (stripTangle b₀ b₁ w hw δ₀ δ₁)] :=
  StripHalves.exists_isCoproduct_of_isSplittingHom h

end BigonCut

section DecompositionTheorem

open Surface Surface.IdealTriangulation Surface.IdealRealization QuantumTraceSanity SquareCut
open GluingSanity (squareSide square)

variable {R : Type*} [CommRing R] {r : Rˣ}

/-- **The triangular decomposition exists and is unique.**  Every smooth ideal triangulation of
an oriented surface, with finitely many faces, has exactly one triangular decomposition, the
faces being read on a smooth triangle. -/
theorem existsUnique_isTriangularDecomposition_of_isSmooth {S D : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace D]
    [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
    {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡∂ 2) D} {F E : Type*}
    [Fintype F] {Δ : IdealTriangulation S F E} {τ : IdealTriangulation D Unit (Fin 3)}
    (hΔ : Δ.IsSmooth (𝓡∂ 2) o) (hτ : τ.IsSmooth (𝓡∂ 2) o') :
    ∃! ρ : StatedSkein o R r →ₐ[R] ⨂[R] _ : F, StatedSkein o' R r,
      IsTriangularDecomposition Δ τ ρ := by
  obtain ⟨ρ, hρ⟩ := exists_isTriangularDecomposition_of_isSmooth R r hτ hΔ
  exact ⟨ρ, hρ, fun ρ' hρ' => hρ'.eq hρ⟩

/-- **The square has its triangular decomposition**, and only one: the homomorphism from the
stated skein algebra of the square to the tensor square of that of the ideal triangle which
sends the class of the arc across the diagonal, with the states `ε₁` and `ε₂` at its ends, to
the sum over the two states at the diagonal of the tensor products of the classes of its two
pieces. -/
theorem existsUnique_isTriangularDecomposition_square :
    ∃! ρ : StatedSkein (IdealRealization.orientation (side := squareSide)) R r →ₐ[R]
        ⨂[R] _ : Fin 2, StatedSkein (IdealRealization.orientation (side := triangleSide)) R r,
      IsTriangularDecomposition square triangle ρ ∧
        ∀ ε₁ ε₂ : ℤˣ, ρ (StatedSkein.mk IdealRealization.orientation R r (squareArc ε₁ ε₂)) =
          PiTensorProduct.tprod R
              ![StatedSkein.mk IdealRealization.orientation R r (lowerPiece ε₁ 1),
                StatedSkein.mk IdealRealization.orientation R r (upperPiece ε₂ 1)] +
            PiTensorProduct.tprod R
              ![StatedSkein.mk IdealRealization.orientation R r (lowerPiece ε₁ (-1)),
                StatedSkein.mk IdealRealization.orientation R r (upperPiece ε₂ (-1))] := by
  obtain ⟨ρ, hρ⟩ :=
    exists_isTriangularDecomposition_of_isSmooth R r triangle_isSmooth square_isSmooth
  exact ⟨ρ, ⟨hρ, apply_mk_squareArc_of_isTriangularDecomposition hρ⟩, fun ρ' hρ' =>
    hρ'.1.eq hρ⟩

end DecompositionTheorem

end Skein.SplittingSanity
