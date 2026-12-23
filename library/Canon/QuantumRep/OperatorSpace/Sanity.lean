/-
Tests for the operator space of a coloured surface.
-/
import Canon.QuantumRep.OperatorSpace
import Canon.Lemmas.QuantumRep.Colour
import Canon.Lemmas.QuantumRep.Radical
import Canon.Lemmas.QuantumRep.Induced
import Canon.Lemmas.QuantumRep.TorusRank
import Canon.Lemmas.QuantumRep.SurgeryRadical
import Canon.Lemmas.QuantumRep.SurgeryValue
import Canon.Lemmas.QuantumRep.LevelTwo
import Canon.Lemmas.QuantumRep.TorusDimension
import Canon.Lemmas.QuantumRep.OperatorAlgebra
import Canon.Lemmas.QuantumRep.CableRadical
import Canon.Lemmas.QuantumRep.TorusMatrixModel
import Canon.QuantumRep.Models.Disc
import Canon.Lemmas.QuantumRep.HalfCylinder
import Canon.Lemmas.QuantumRep.HalfCylinderCap
import Canon.Lemmas.QuantumRep.Annulus
import Canon.Lemmas.QuantumRep.SixthRootRadical
import Canon.Lemmas.QuantumRep.StandardLine
import Canon.Surface.ClosedOriented
import Canon.Lemmas.QuantumRep.InfiniteImage.Range
import Canon.Lemmas.QuantumRep.InfiniteImage.Standard
import Canon.Lemmas.QuantumRep.InfiniteImage.Transport
import Canon.Lemmas.Surface.SmoothClassification
import Canon.Lemmas.QuantumRep.Homomorphism
import Canon.Lemmas.QuantumRep.OtherDimension
import Canon.Lemmas.QuantumRep.EmbeddedSurface
import Canon.Lemmas.QuantumRep.ColourOne
import Canon.Lemmas.QuantumRep.HalfCylinderLinked
import Canon.Lemmas.QuantumRep.DiscBand
import Canon.Lemmas.QuantumRep.HalfCylinderDisc
import Canon.Lemmas.QuantumRep.HalfCylinderPlane
import Canon.QuantumRep.Models.DiscColourOne
import Canon.QuantumRep.Models.DiscRank

/-!
# Tests for `QuantumRep.OperatorSpace`

The level is read off the order of the parameter: it is `r` at a primitive `4r`-th root of
unity, and at a primitive `2r`-th root of unity with `r` odd.  The surgery bracket is the class
of the link when there is no surgery link; at the level `2` the Kirby colour is `1` and the
surgery link is forgotten, at the level `3` it is `1 - z` and a surgery component contributes
the link without it minus the link with one copy of it.

The operator space is spanned by the classes of framed links, and these satisfy the relations of
the Kauffman bracket skein module: isotopic links have one class, a crossing is resolved with the
coefficients `A` and `A⁻¹`, a trivial component is the scalar `-(A² + A⁻²)`.  A band around a
marked point or along a boundary component is the scalar of the colour there; on the plane with
the marked point `0` the band over the unit circle is computed, and a marked point of colour `0`
is seen to be invisible.

On a surface without boundary and without marked points a combination of link classes is zero
exactly when all its surgery brackets vanish, and exactly when it is zero in every embedding of
the thickened surface into `ℝ³`, whatever framed link is put in the complement: the conditions
with a surgery link follow from those without, and nothing else is divided out.  Stacking links
makes the operator space an algebra with the empty link as unit, and a mapping class preserving
the colours moves the classes of links by a unique linear automorphism.  The stated default is
tested on the real line, which has no thickening in `ℝ³`.

At the level `2`, that is for `A⁴ = -1`, every non-empty link is the zero operator and the
operator space of the torus is a line.  At a primitive twelfth root of unity, the parameter of
the level `r = 3`, the operator space of the torus has dimension `4 = (r - 1)²`, with the basis
of the identity operator and the curve operators of the slopes `(0, 1)`, `(1, 0)` and `(1, 1)`;
a curve operator squares to the identity and is not a scalar.  At both levels the dimension is
`(r - 1)²` for the level `r` read off the parameter.  On the plane with a marked point
of even colour the class of the empty link is not zero when `A⁴ = -1`; there a band around the
marked point is zero, so it differs from the empty link.  With a marked point of odd colour,
which the level `2` does not admit, the operator space of the plane is zero.

At the level `3` the relation of a marked point is not vacuous: for the colour `0` the band
around the marked point is the opposite of the identity operator, and the identity operator is
not zero.

For the colour `1`, the other colour of the level `3`, the band around the marked point is the
identity operator itself, and the identity operator is again not zero: a linking functional of
`ℝ³`, applied to a link together with an unknot threaded through the hole of the punctured
plane, vanishes on all relations.  Were the marked point not removed from the plane, the band
would bound a disc, the two values `1` and `-1` would agree, and the operator space would be
zero.

With a second marked point, of colour `0`, beside the one of colour `1`, the identity operator
is still not zero: the disc of a relation contains one marked point only, so no disc is a disc
around both.

A boundary circle of colour `1` behaves like that marked point: on the half-cylinder the band
parallel to the boundary is the identity operator, which is not zero.  Here the collar of the
relation has to start on the boundary circle.  Could it start on any circle, the band over a
small circle that bounds a disc would have both values `1` and `-1`, and the operator space
would be zero.

A band that goes around no marked point and no boundary circle is a trivial component: at a
twelfth root of unity the band around a disc is the scalar `-(A² + A⁻²)`, whatever the colours.
At the level `3`, next to a marked point or a boundary circle of colour `1`, it is the opposite
of the identity operator, while the band around the marked point or along the boundary is the
identity operator.

A collar of a boundary circle holds no marked point.  On the closed disc whose boundary circle
and one marked point of the open disc have the colour `1`, the identity operator is not zero at
the level `3`.  A collar through the marked point would end on a circle that bounds a disc
without marked point; the band over it would have both values `1` and `-1`, and the operator
space would be zero.

On the torus the curve operator of the slope `(1, 0)` stacked above that of the slope `(0, 1)`
is given by the product-to-sum formula, with the coefficient `A` at the slope `(1, 1)` and `A⁻¹`
at the slope `(1, -1)`, for every parameter.  At the level `3` the formula with the two
coefficients exchanged fails: the parameter `A` is told from `A⁻¹`.

At the level `3` the operator space of the closed disc whose boundary circle has the colour `0`
is a line, as at the level `2`: the bands over disjoint curves of the disc span the skein
module of the thickened disc, and each of them is removed as a trivial component, an innermost
curve first.  When the boundary circle has the colour `1` and no point is marked, the operator
space of the disc is zero.
-/

namespace QuantumRep.OperatorSpace

open scoped Manifold ContDiff

/-! ### The level and the surgery bracket -/

section Surgery

/-- The level at a primitive `4r`-th root of unity, the parameter of the SU(2) theory of level
`r`, is `r`. -/
theorem level_eq_of_isPrimitiveRoot {A : ℂˣ} {r : ℕ} (hA : IsPrimitiveRoot A (4 * r)) :
    level A = r :=
  level_of_isPrimitiveRoot_four_mul (IsPrimitiveRoot.coe_units_iff.2 hA)

/-- The level at a primitive `2r`-th root of unity with `r` odd, the parameter of the SO(3)
theory, is `r` as well: the Kirby colour has the terms `e_i` with `i ≤ r - 2` in both cases. -/
theorem level_eq_of_isPrimitiveRoot_two_mul {A : ℂˣ} {r : ℕ}
    (hA : IsPrimitiveRoot A (2 * r)) (hr : Odd r) : level A = r :=
  level_of_isPrimitiveRoot_two_mul (IsPrimitiveRoot.coe_units_iff.2 hA) hr

/-- A parameter that is not a root of unity has level `0`. -/
theorem level_eq_zero_of_not_isOfFinOrder {A : ℂˣ} (hA : ¬IsOfFinOrder A) : level A = 0 := by
  unfold level
  rw [orderOf_eq_zero_iff]
  exact fun h => hA (h.of_pow four_ne_zero)

/-- Without a surgery link the surgery bracket is the class of the framed link. -/
theorem surgeryBracket_fin_zero (A : ℂˣ)
    (N : (Fin 0 → ℕ) → Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    surgeryBracket A N =
      Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ A (N fun i => i.elim0) := by
  unfold surgeryBracket
  rw [Finset.sum_eq_single (fun i : Fin 0 => i.elim0)]
  · simp
  · intro k _ hk
    exact absurd (Subsingleton.elim _ _) hk
  · intro h
    exact absurd (Fintype.mem_piFinset.2 fun i => i.elim0) h

/-- At the level `2`, where the vector spaces of the theory are lines, the Kirby colour is `1`
and the surgery bracket forgets the surgery link: it is the class of the framed link with no
copy of any surgery component. -/
theorem surgeryBracket_of_level_two {A : ℂˣ} (hA : IsPrimitiveRoot A (4 * 2)) {m : ℕ}
    (N : (Fin m → ℕ) → Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    surgeryBracket A N =
      Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ A (N fun _ => 0) := by
  have hk : WRT.kirbyColor A (level A) = 1 := by
    rw [level_eq_of_isPrimitiveRoot hA]
    simp [WRT.kirbyColor]
  rw [surgeryBracket_eq_threadSum, hk]
  exact Skein.threadSum_one _

/-- At the level `3` the Kirby colour is `1 - z`: the surgery bracket for a surgery link with
one component is the class of the framed link without the surgery component minus the class
of the framed link with one copy of it. -/
theorem surgeryBracket_of_level_three {A : ℂˣ} (hA : IsPrimitiveRoot A (4 * 3))
    (N : (Fin 1 → ℕ) → Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    surgeryBracket A N =
      Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ A (N fun _ => 0) -
        Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ A (N fun _ => 1) :=
  surgeryBracket_of_isPrimitiveRoot_twelve (IsPrimitiveRoot.coe_units_iff.2 hA) N

/-- When `A` is not a root of unity the Kirby colour is zero, and the surgery bracket of a
surgery link with at least one component vanishes: only the conditions without surgery are
left in the radical. -/
theorem surgeryBracket_eq_zero_of_not_isOfFinOrder {A : ℂˣ} (hA : ¬IsOfFinOrder A) {m : ℕ}
    (N : (Fin (m + 1) → ℕ) → Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    surgeryBracket A N = 0 := by
  have hk : WRT.kirbyColor A (level A) = 0 := by
    rw [level_eq_zero_of_not_isOfFinOrder hA]
    simp [WRT.kirbyColor]
  rw [surgeryBracket_eq_threadSum]
  exact Skein.threadSum_eq_zero _ _ (i := 0) hk

/-- Surgery on the flat unknot.  For the surgery link consisting of the flat unknot with its
framing of linking number zero, a band of heights `[-1, 1]` over a round circle of the plane, and
no other link, the surgery bracket is the value of the Kirby colour of the level of `A` at the
value `-A² - A⁻²` of a loop, times the class of the empty link: the cable with `k` parallel
copies is an unlink of `k` components. -/
theorem surgeryBracket_flatUnknot (A : ℂˣ) :
    surgeryBracket A (fun k => Skein.cable (𝓡 3) Skein.flatUnknotBand k) =
      (WRT.kirbyColor A (level A)).eval (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) •
        Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ A ∅ :=
  surgeryBracket_cable_flatUnknotBand A

/-- Surgery on the flat unknot at the level `3`: the surgery bracket is twice the class of the
empty link.  The Kirby colour `1 - z` takes the value `2 = 1² + (-1)²`, the sum of the squares
of the values of the unknot coloured `0` and `1`, at the value `-1` of a loop. -/
theorem surgeryBracket_flatUnknot_of_level_three {A : ℂˣ} (hA : IsPrimitiveRoot A (4 * 3)) :
    surgeryBracket A (fun k => Skein.cable (𝓡 3) Skein.flatUnknotBand k) =
      (2 : ℂ) • Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ A ∅ :=
  surgeryBracket_cable_flatUnknotBand_of_isPrimitiveRoot_twelve (IsPrimitiveRoot.coe_units_iff.2 hA)

/-- Surgery on the flat unknot is not degenerate at the roots of unity of the theory: at a
primitive `4r`-th root of unity with `r ≥ 2` the surgery bracket of the flat unknot is not
zero. -/
theorem surgeryBracket_flatUnknot_ne_zero {A : ℂˣ} {r : ℕ} (hA : IsPrimitiveRoot A (4 * r))
    (hr : 2 ≤ r) :
    surgeryBracket A (fun k => Skein.cable (𝓡 3) Skein.flatUnknotBand k) ≠ 0 :=
  surgeryBracket_cable_flatUnknotBand_ne_zero (IsPrimitiveRoot.coe_units_iff.2 hA) hr

/-- Surgery on the flat unknot is not degenerate at the roots of unity of the SO(3) theory
either: at a primitive `2r`-th root of unity with `r ≥ 3` odd the surgery bracket of the flat
unknot is not zero. -/
theorem surgeryBracket_flatUnknot_ne_zero_of_odd {A : ℂˣ} {r : ℕ}
    (hA : IsPrimitiveRoot A (2 * r)) (hr : Odd r) (hr3 : 3 ≤ r) :
    surgeryBracket A (fun k => Skein.cable (𝓡 3) Skein.flatUnknotBand k) ≠ 0 :=
  surgeryBracket_cable_flatUnknotBand_ne_zero_of_odd (IsPrimitiveRoot.coe_units_iff.2 hA) hr hr3

end Surgery

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S) (A : ℂˣ)
  (c : ConnectedComponents (I.boundary S) → ℕ) (d : S → ℕ)

/-- The classes of framed links span the operator space. -/
theorem span_range_mk [T2Space S] : Submodule.span ℂ (Set.range (mk o P A c d)) = ⊤ :=
  span_range_operatorSpace_mk o P A c d

/-- Isotopic framed links have the same class. -/
theorem mk_eq_mk_of_isotopic {L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ)}
    (h : L.IsotopicB L') : mk o P A c d L = mk o P A c d L' :=
  congrArg Submodule.Quotient.mk (Skein.SkeinModule.mk_eq_of_isotopic _ ℂ A h)

/-- The Kauffman bracket relation: a crossing is `A` times one smoothing plus `A⁻¹` times the
other. -/
theorem mk_skeinTriple {Lp L0 Li : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ)}
    (h : Skein.IsSkeinTriple (Skein.thickenedOrientation (o.restrictOpens (punctured P)))
      Lp L0 Li) :
    mk o P A c d Lp = (A : ℂ) • mk o P A c d L0 + ((A⁻¹ : ℂˣ) : ℂ) • mk o P A c d Li :=
  congrArg Submodule.Quotient.mk (Skein.SkeinModule.mk_skeinTriple _ ℂ A h)

/-- A trivial component is the scalar `-(A² + A⁻²)`. -/
theorem mk_trivialUnion {L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ)}
    (h : Skein.IsTrivialUnion (Skein.thickenedOrientation (o.restrictOpens (punctured P)))
      L L') :
    mk o P A c d L' =
      -(((A : ℂ) * (A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ) * ((A⁻¹ : ℂˣ) : ℂ)) • mk o P A c d L) :=
  congrArg Submodule.Quotient.mk (Skein.SkeinModule.mk_trivialUnion _ ℂ A h)

/-- A band around a marked point is the scalar of the colour of the point.  Here `e` maps the
closed unit disc of `ℂ` onto a closed disc of the surface that meets the closure of the marked
points in its centre only, `L` has no point above this disc, and `L'` is `L` with the band of
height `[-1, 1]` above the boundary circle of the disc. -/
theorem mk_band_markedPoint {L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ)}
    {e : ℂ → S} (he0 : e 0 ∈ P) (hec : ContinuousOn e (Metric.closedBall 0 1))
    (hei : Set.InjOn e (Metric.closedBall 0 1))
    (heP : e '' Metric.closedBall 0 1 ∩ closure P = {e 0})
    (hL : Disjoint (shadow L) ((e '' Metric.closedBall 0 1) ×ˢ Set.univ))
    (hL' : shadow L' = shadow L ∪ (e '' Metric.sphere 0 1) ×ˢ Set.Icc (-1) 1) :
    mk o P A c d L' = peripheralValue (A : ℂ) (d (e 0)) • mk o P A c d L := by
  have hmem : Skein.SkeinModule.mk (Skein.thickenedOrientation (o.restrictOpens (punctured P)))
        ℂ A L' - peripheralValue (A : ℂ) (d (e 0)) • Skein.SkeinModule.mk
          (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A L ∈
      relations (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A c d :=
    Submodule.mem_sup_right (Submodule.subset_span
      (Or.inl ⟨L, L', e, he0, hec, hei, heP, hL, hL', rfl⟩))
  have h0 := (Submodule.Quotient.mk_eq_zero _).2 hmem
  rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, sub_eq_zero] at h0
  exact h0

/-- A band along a boundary component is the scalar of the colour of the component.  Here `e`
maps the cylinder `Circle × [0, 1]` onto a closed collar of the boundary component `b` that
misses the closure of the marked points, the circle at level `0` going onto `b`; `L` has no point
above the collar, and `L'` is `L` with the band of height `[-1, 1]` above the circle at level
`1`. -/
theorem mk_band_boundary {L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ)}
    {e : Circle × ℝ → S} {b : ConnectedComponents (I.boundary S)}
    (hec : ContinuousOn e (Set.univ ×ˢ Set.Icc 0 1))
    (hei : Set.InjOn e (Set.univ ×ˢ Set.Icc 0 1))
    (heb : e '' (Set.univ ×ˢ {0}) = Subtype.val '' (ConnectedComponents.mk ⁻¹' {b}))
    (heP : Disjoint (e '' (Set.univ ×ˢ Set.Icc 0 1)) (closure P))
    (hL : Disjoint (shadow L) ((e '' (Set.univ ×ˢ Set.Icc 0 1)) ×ˢ Set.univ))
    (hL' : shadow L' = shadow L ∪ (e '' (Set.univ ×ˢ {1})) ×ˢ Set.Icc (-1) 1) :
    mk o P A c d L' = peripheralValue (A : ℂ) (c b) • mk o P A c d L := by
  have hmem : Skein.SkeinModule.mk (Skein.thickenedOrientation (o.restrictOpens (punctured P)))
        ℂ A L' - peripheralValue (A : ℂ) (c b) • Skein.SkeinModule.mk
          (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A L ∈
      relations (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A c d :=
    Submodule.mem_sup_right (Submodule.subset_span
      (Or.inr ⟨L, L', e, b, hec, hei, heb, heP, hL, hL', rfl⟩))
  have h0 := (Submodule.Quotient.mk_eq_zero _).2 hmem
  rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, sub_eq_zero] at h0
  exact h0

/-- The stated default.  When the thickened punctured surface has no smooth injective
orientation-preserving map into `ℝ³`, the operator space is zero. -/
theorem subsingleton_of_forall_not_preserves
    (h : ∀ j : punctured P × ℝ → EuclideanSpace ℝ (Fin 3),
      ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j → Function.Injective j →
        ¬(Skein.thickenedOrientation (o.restrictOpens (punctured P))).Preserves
          (Manifold.Orientation.euclidean 3) j) :
    Subsingleton (OperatorSpace o P A c d) := by
  have htop : relations (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A c d = ⊤ :=
    eq_top_iff.2 ((radical_eq_top h).ge.trans le_sup_left)
  exact Submodule.Quotient.subsingleton_iff.2 htop

/-- The stated default in every dimension.  When the dimension of the manifold `S` is not two
and the punctured manifold is not empty, the thickening has no orientation-preserving map into
`ℝ³`, whose differential would be a linear isomorphism of a space of dimension `dim S + 1` onto
`ℝ³`, and the operator space is zero. -/
theorem subsingleton_of_dimension_ne_two [Nonempty (punctured P)]
    (h : Module.finrank ℝ E ≠ 2) : Subsingleton (OperatorSpace o P A c d) :=
  subsingleton_of_finrank_ne_two o P A c d h

/-- The default needs a point.  When the punctured manifold is empty, as when every point of
`S` is marked, the only framed link is the empty one and nothing is divided out: the class of
the empty link is not zero, the Kauffman bracket of `ℝ³` being `1` on it.  This holds in every
dimension; it is the line of operators of the empty surface. -/
theorem mk_empty_ne_zero_of_isEmpty [T2Space S] [IsEmpty (punctured P)] : mk o P A c d ∅ ≠ 0 := by
  have hsh : ∀ L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ), shadow L = ∅ := by
    intro L
    refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro _ ⟨q, -, rfl⟩
    exact isEmptyElim q.1
  have hm : markedPointRelators (Skein.thickenedOrientation (o.restrictOpens (punctured P)))
      A d = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro x ⟨L, L', e, -, -, -, -, -, h, -⟩
    rw [hsh, hsh, Set.empty_union] at h
    have hmem : ((e 1, (0 : ℝ)) : S × ℝ) ∈ (e '' Metric.sphere (0 : ℂ) 1) ×ˢ Set.Icc (-1 : ℝ) 1 :=
      ⟨⟨1, by simp, rfl⟩, by norm_num⟩
    rw [← h] at hmem
    exact hmem
  have hb : boundaryRelators (Skein.thickenedOrientation (o.restrictOpens (punctured P)))
      A c = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro x ⟨L, L', e, b, -, -, -, -, -, h, -⟩
    rw [hsh, hsh, Set.empty_union] at h
    have hmem : ((e (1, 1), (0 : ℝ)) : S × ℝ) ∈
        (e '' (Set.univ ×ˢ {(1 : ℝ)})) ×ˢ Set.Icc (-1 : ℝ) 1 :=
      ⟨⟨(1, 1), by simp, rfl⟩, by norm_num⟩
    rw [← h] at hmem
    exact hmem
  rw [Ne, OperatorSpace.mk_eq_zero_iff]
  unfold relations
  rw [hm, hb, Set.union_empty, Submodule.span_empty, sup_bot_eq]
  refine mk_empty_notMem_radical_of_functional (Skein.SkeinModule.bracket A) ?_
    (j := fun q => isEmptyElim q.1) (fun q => isEmptyElim q.1) (fun q => isEmptyElim q.1)
    (fun q => isEmptyElim q.1)
  rw [Skein.SkeinModule.bracket_mk, Skein.FramedLink.bracket_empty]
  exact one_ne_zero

/-- The kernel, on a surface without boundary and without marked points: a combination of
classes of framed links is zero in the operator space exactly when, for every smooth injective
orientation-preserving map `j` of the thickened surface into `ℝ³` and every framed link `L'`
outside its range, the combination of the classes of the links `j(Lᵢ) ∪ L'` is zero in the skein
module of `ℝ³`.  So nothing but the radical is divided out. -/
theorem sum_smul_mk_eq_zero_iff [T2Space S] [IsEmpty (I.boundary S)] {n : ℕ} (a : Fin n → ℂ)
    (L : Fin n → Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set S) × ℝ)) :
    ∑ i, a i • mk o ∅ A c d (L i) = 0 ↔
      ∀ (j : punctured (∅ : Set S) × ℝ → EuclideanSpace ℝ (Fin 3))
        (L' : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
        (N : Fin n → Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))),
        ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j → Function.Injective j →
        (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S)))).Preserves
          (Manifold.Orientation.euclidean 3) j →
        Disjoint (Set.range j) (L' : Set (EuclideanSpace ℝ (Fin 3))) →
        (∀ i, (N i : Set (EuclideanSpace ℝ (Fin 3))) =
          j '' (L i : Set (punctured (∅ : Set S) × ℝ)) ∪ L') →
        ∑ i, a i • Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ A (N i) = 0 := by
  have hq : ∑ i, a i • mk o ∅ A c d (L i) = 0 ↔
      ∑ i, a i • Skein.SkeinModule.mk
        (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S)))) ℂ A (L i) ∈
        radical (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S)))) A := by
    rw [← relations_eq_radical o A c d, ← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply,
      map_sum]
    rfl
  rw [hq, mem_radical_iff]
  constructor
  · intro h j L' N hj hinj ho hdisj hN
    have h0 := h j L' hj hinj ho hdisj
    rw [map_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Skein.SkeinModule.unionRight_mk hj hinj ho hdisj]
    refine congrArg (fun K => a i • Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ A K)
      (Skein.FramedLink.ext ?_)
    rw [hN i, Skein.FramedLink.coe_map_union hj hinj ho (L i) hdisj]
  · intro h j L' hj hinj ho hdisj
    rw [map_sum]
    rw [← h j L' (fun i => ((L i).map j).union L') hj hinj ho hdisj
      (fun i => Skein.FramedLink.coe_map_union hj hinj ho (L i) hdisj)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Skein.SkeinModule.unionRight_mk hj hinj ho hdisj]

/-- The data of a surgery pairing for an oriented manifold `M`: a smooth injective
orientation-preserving map `j` of `M` into `ℝ³`, a surgery link of `ℝ³` given by bands `K` that
miss the range of `j`, and a framed link `L'` of `ℝ³` that misses the range of `j` and the
bands. -/
def IsSurgeryPairing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (o : Manifold.Orientation I M)
    (j : M → EuclideanSpace ℝ (Fin 3)) {m : ℕ} (K : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (L' : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ContMDiff I (𝓡 3) ∞ j ∧ Function.Injective j ∧
    o.Preserves (Manifold.Orientation.euclidean 3) j ∧ Skein.IsBandFamily (𝓡 3) K ∧
    Disjoint (Set.range j) (Skein.bandSet K) ∧
    Disjoint (Set.range j) (L' : Set (EuclideanSpace ℝ (Fin 3))) ∧
    Disjoint (Skein.bandSet K) (L' : Set (EuclideanSpace ℝ (Fin 3)))

/-- The framed links that enter a surgery pairing of a framed link `L` of `M`: for every choice
`k` of multiplicities, `N k` is a framed link of `ℝ³` whose underlying set is made of the image
of `L` under `j`, of the framed link `L'`, and of the parallel cable of the bands `K` with the
multiplicities `k`. -/
def IsCabledFamily {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (j : M → EuclideanSpace ℝ (Fin 3)) {m : ℕ}
    (K : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (L' : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (L : Skein.FramedLink I M)
    (N : (Fin m → ℕ) → Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ k, (N k : Set (EuclideanSpace ℝ (Fin 3))) =
    j '' (L : Set M) ∪ L' ∪ Skein.cable (𝓡 3) K k

/-- The kernel in terms of surgery brackets, on a surface without boundary and without marked
points: a combination of classes of framed links is zero in the operator space exactly when all
its surgery brackets vanish, for every smooth injective orientation-preserving map `j` of the
thickened surface into `ℝ³`, every surgery link `K` outside its range and every framed link
`L'` outside its range and `K`.  So the span in the definition of the radical adds nothing to
the combinations that generate it. -/
theorem sum_smul_mk_eq_zero_iff_forall_surgeryBracket [T2Space S] [IsEmpty (I.boundary S)] {n : ℕ}
    (a : Fin n → ℂ)
    (L : Fin n → Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set S) × ℝ)) :
    ∑ i, a i • mk o ∅ A c d (L i) = 0 ↔
      ∀ (j : punctured (∅ : Set S) × ℝ → EuclideanSpace ℝ (Fin 3)) (m : ℕ)
        (K : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
        (L' : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
        (N : Fin n → (Fin m → ℕ) → Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))),
        IsSurgeryPairing
          (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S)))) j K L' →
        (∀ i, IsCabledFamily j K L' (L i) (N i)) →
        ∑ i, a i • surgeryBracket A (N i) = 0 := by
  have hq : ∑ i, a i • mk o ∅ A c d (L i) = 0 ↔
      ∑ i, a i • Skein.SkeinModule.mk
        (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S)))) ℂ A (L i) ∈
        radical (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S)))) A := by
    rw [← relations_eq_radical o A c d, ← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply,
      map_sum]
    rfl
  rw [hq, sum_smul_mk_mem_radical_iff]
  exact ⟨fun h j m K L' N hp hN =>
      h j m K L' N hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2
        fun i k => hN i k,
    fun h j m K L' N h1 h2 h3 h4 h5 h6 h7 hN =>
      h j m K L' N ⟨h1, h2, h3, h4, h5, h6, h7⟩ fun i k => hN i k⟩

/-- A surgery pairing at the level `r = 3`.  Let `A` be a primitive `4r`-th root of unity with
`r = 3`, where the Kirby colour is `1 - z`.  If a combination `∑ aᵢ [Lᵢ]` is zero in the
operator space of a surface without boundary and without marked points, then for every surgery
link `K` with one component, in every embedding `j` and with every framed link `L'` in the
complement, the combination of the classes of the links `j(Lᵢ) ∪ L'` equals the combination of
the classes of the links `j(Lᵢ) ∪ L' ∪ K` in the skein module of `ℝ³`: the pairing with what is
glued in after surgery on `K` is the difference of the two, and it vanishes.  Here `Nᵢ 0` and
`Nᵢ 1` are the links with no copy and with one copy of `K`. -/
theorem sum_smul_mk_sub_mk_eq_zero_of_level_three [T2Space S] [IsEmpty (I.boundary S)]
    (hA : IsPrimitiveRoot A (4 * 3)) {n : ℕ} (a : Fin n → ℂ)
    (L : Fin n → Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set S) × ℝ))
    (h0 : ∑ i, a i • mk o ∅ A c d (L i) = 0)
    (j : punctured (∅ : Set S) × ℝ → EuclideanSpace ℝ (Fin 3))
    (K : Fin 1 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (L' : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (N : Fin n → (Fin 1 → ℕ) → Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hp : IsSurgeryPairing
      (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S)))) j K L')
    (hN : ∀ i, IsCabledFamily j K L' (L i) (N i)) :
    ∑ i, a i • (Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ A (N i 0) -
      Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ A (N i 1)) = 0 := by
  have h := (sum_smul_mk_eq_zero_iff_forall_surgeryBracket o A c d a L).1 h0 j 1 K L' N hp hN
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => by
    rw [surgeryBracket_of_level_three hA]
    rfl

/-- At the level `2`, that is for `A⁴ = -1`, every non-empty framed link is the zero operator:
the vector spaces of the theory are lines and the loop has the value `0`. -/
theorem mk_eq_zero_of_level_two [T2Space S] {A : ℂˣ} (hA : (A : ℂ) ^ 4 = -1)
    {L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ)} (hL : L ≠ ∅) :
    mk o P A c d L = 0 :=
  mk_eq_zero_of_pow_four o P c d hA hL

/-- The algebra of operators.  On a surface without boundary and without marked points the
operator space has a bilinear associative product for which the class of the framed link `L₁`
stacked above `L₂` is the product of the classes of `L₁` and `L₂`, and the class of the empty
link is a unit: operators are composed by stacking links. -/
theorem exists_mul_mk_stack [T2Space S] [IsEmpty (I.boundary S)] :
    ∃ μ : OperatorSpace o (∅ : Set S) A c d →ₗ[ℂ] OperatorSpace o (∅ : Set S) A c d →ₗ[ℂ]
        OperatorSpace o (∅ : Set S) A c d,
      (∀ L₁ L₂ : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set S) × ℝ),
        μ (mk o ∅ A c d L₁) (mk o ∅ A c d L₂) = mk o ∅ A c d (L₁.stack L₂)) ∧
      (∀ x y z, μ (μ x y) z = μ x (μ y z)) ∧
      (∀ x, μ (mk o ∅ A c d ∅) x = x) ∧ ∀ x, μ x (mk o ∅ A c d ∅) = x :=
  OperatorSpace.exists_mul o A c d

/-- The mapping classes act on the operators.  Let `φ` be a mapping class of the marked surface
all of whose representatives preserve the colours of the marked points.  Exactly one linear
automorphism of the operator space sends, for every representative `f` of `φ`, the class of
every framed link to the class of its image under `f × id`: the radical and the relations of the
colours are carried to themselves, and isotopic diffeomorphisms move the classes alike. -/
theorem existsUnique_linearEquiv_apply_mk [T2Space S] (φ : Surface.Mod o P)
    (hφ : ∀ f : Surface.diffeoGroup o P, (QuotientGroup.mk f : Surface.Mod o P) = φ →
      ∀ p ∈ P, d ((f : S ≃ₜ S) p) = d p) :
    ∃! T : OperatorSpace o P A c d ≃ₗ[ℂ] OperatorSpace o P A c d,
      ∀ f : Surface.diffeoGroup o P, (QuotientGroup.mk f : Surface.Mod o P) = φ →
        ∀ L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ),
          shadow L' = Prod.map (f : S ≃ₜ S) id '' shadow L →
            T (mk o P A c d L) = mk o P A c d L' :=
  existsUnique_linearEquiv_operatorSpace o P A c d φ hφ

end General

/-! ### The torus -/

section Torus

variable {A : ℂˣ} (c : ConnectedComponents (((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle)) → ℕ)
  (d : Circle × Circle → ℕ)

/-- On the torus without marked points the class of the empty link, which is the identity
operator, is not zero when `A⁴ = -1` or `A³ = -1`. -/
theorem mk_empty_torus_ne_zero (hA : (A : ℂ) ^ 4 = -1 ∨ (A : ℂ) ^ 3 = -1) :
    mk Surface.torusOrientation (∅ : Set (Circle × Circle)) A c d ∅ ≠ 0 :=
  mk_empty_ne_zero_torus hA c d

/-- The operator space of the torus is not the zero space when `A⁴ = -1` or `A³ = -1`. -/
theorem nontrivial_operatorSpace_torus (hA : (A : ℂ) ^ 4 = -1 ∨ (A : ℂ) ^ 3 = -1) :
    Nontrivial (OperatorSpace Surface.torusOrientation (∅ : Set (Circle × Circle)) A c d) :=
  nontrivial_torus hA c d

/-- The framed links of the thickened torus without marked points. -/
abbrev TorusLink : Type :=
  Skein.FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set (Circle × Circle)) × ℝ)

/-- For coprime `p` and `q` the thickened torus has a framed link lying over the curve of slope
`(p, q)`: the band of height `[-1, 1]` above it. -/
theorem exists_shadow_eq_torusCurve {p q : ℤ} (h : IsCoprime p q) :
    ∃ K : TorusLink, shadow K = Skein.torusCurve p q ×ˢ Set.Icc (-1 : ℝ) 1 :=
  exists_framedLink_shadow_eq_torusCurve_prod_Icc h (by norm_num)

/-- Four independent operators at the level `r = 3`.  Let `A` be a primitive `4r`-th root of
unity with `r = 3`.  On the torus the classes of the empty link, which is the identity operator,
and of the bands over the curves of slopes `(0, 1)`, `(1, 0)` and `(1, 1)` are linearly
independent: a linear functional on the skein module of `ℝ³`, applied after mapping classes of
the torus, tells them apart. -/
theorem linearIndependent_mk_torus (hA : IsPrimitiveRoot A (4 * 3))
    {K₁ K₂ K₃ : Skein.FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (punctured (∅ : Set (Circle × Circle)) × ℝ)}
    (hK₁ : shadow K₁ = Skein.torusCurve 0 1 ×ˢ Set.Icc (-1 : ℝ) 1)
    (hK₂ : shadow K₂ = Skein.torusCurve 1 0 ×ˢ Set.Icc (-1 : ℝ) 1)
    (hK₃ : shadow K₃ = Skein.torusCurve 1 1 ×ˢ Set.Icc (-1 : ℝ) 1) :
    LinearIndependent ℂ ![mk Surface.torusOrientation ∅ A c d ∅,
      mk Surface.torusOrientation ∅ A c d K₁, mk Surface.torusOrientation ∅ A c d K₂,
      mk Surface.torusOrientation ∅ A c d K₃] := by
  have h12 : (A : ℂ) ^ 12 = 1 := by
    rw [← Units.val_pow_eq_pow_val, hA.pow_eq_one, Units.val_one]
  have h6 : (A : ℂ) ^ 6 ≠ 1 := fun h => by
    have h' : A ^ 6 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, h, Units.val_one])
    have := hA.dvd_of_pow_eq_one 6 h'
    omega
  have hsq : ((A : ℂ) ^ 6 - 1) * ((A : ℂ) ^ 6 + 1) = 0 := by linear_combination h12
  rcases mul_eq_zero.1 hsq with h | h
  · exact absurd (sub_eq_zero.1 h) h6
  · exact linearIndependent_operatorSpace_torus c d (eq_neg_of_add_eq_zero_left h) hK₁ hK₂ hK₃

/-- The dimension at the level `r = 3`.  At a primitive `4r`-th root of unity with `r = 3` the
operator space of the torus has dimension at least `4`.  The vector space of the torus has
dimension `r - 1 = 2` at this level, and `4 = (r - 1)²` is the dimension of its space of
operators. -/
theorem four_le_rank_torus (hA : IsPrimitiveRoot A (4 * 3)) :
    4 ≤ Module.rank ℂ
      (OperatorSpace Surface.torusOrientation (∅ : Set (Circle × Circle)) A c d) := by
  obtain ⟨K₁, hK₁⟩ := exists_shadow_eq_torusCurve
    (isCoprime_zero_left.2 isUnit_one : IsCoprime (0 : ℤ) 1)
  obtain ⟨K₂, hK₂⟩ := exists_shadow_eq_torusCurve (isCoprime_one_left : IsCoprime (1 : ℤ) 0)
  obtain ⟨K₃, hK₃⟩ := exists_shadow_eq_torusCurve (isCoprime_one_left : IsCoprime (1 : ℤ) 1)
  simpa using (linearIndependent_mk_torus c d hA hK₁ hK₂ hK₃).cardinal_le_rank

/-- A curve operator that is not a scalar.  At a primitive `4r`-th root of unity with `r = 3`
the class of the band over the curve of slope `(0, 1)` of the torus is not a multiple of the
class of the empty link, the identity operator. -/
theorem mk_torusCurve_ne_smul_mk_empty (hA : IsPrimitiveRoot A (4 * 3))
    {K : Skein.FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (punctured (∅ : Set (Circle × Circle)) × ℝ)}
    (hK : shadow K = Skein.torusCurve 0 1 ×ˢ Set.Icc (-1 : ℝ) 1) (a : ℂ) :
    mk Surface.torusOrientation ∅ A c d K ≠ a • mk Surface.torusOrientation ∅ A c d ∅ := by
  obtain ⟨K₂, hK₂⟩ := exists_shadow_eq_torusCurve (isCoprime_one_left : IsCoprime (1 : ℤ) 0)
  obtain ⟨K₃, hK₃⟩ := exists_shadow_eq_torusCurve (isCoprime_one_left : IsCoprime (1 : ℤ) 1)
  intro h
  have h0 := Fintype.linearIndependent_iff.1 (linearIndependent_mk_torus c d hA hK hK₂ hK₃)
    ![-a, 1, 0, 0] (by simp [Fin.sum_univ_four, h]) 1
  simp at h0

/-- The dimension at the level `2`.  For `A⁴ = -1` the operator space of the torus is a line,
spanned by the identity operator: the vector space of the torus is a line at this level. -/
theorem finrank_torus_of_level_two (hA : (A : ℂ) ^ 4 = -1) :
    Module.finrank ℂ
      (OperatorSpace Surface.torusOrientation (∅ : Set (Circle × Circle)) A c d) = 1 :=
  finrank_torus_of_pow_four hA c d

/-- The dimension at the level `r = 3`.  At a primitive `4r`-th root of unity with `r = 3` the
operator space of the torus has dimension `4 = (r - 1)²`: the vector space of the torus has
dimension `r - 1 = 2` at this level, and its space of operators has dimension `4`. -/
theorem finrank_torus_of_level_three (hA : IsPrimitiveRoot A (4 * 3)) :
    Module.finrank ℂ
      (OperatorSpace Surface.torusOrientation (∅ : Set (Circle × Circle)) A c d) = 4 :=
  finrank_operatorSpace_torus A c d (((isPrimitiveRoot_twelve_iff_sq_add_sq A).1 hA))

/-- The dimension in terms of the level.  At a primitive `4r`-th root of unity with `r = 2` or
`r = 3` the operator space of the torus has dimension `(r - 1)²`, where `r` is the level read
off the parameter.  It is the dimension of `End(V(S¹ × S¹))`: the vector space `V(S¹ × S¹)` of
the theory of level `r` has one basis vector for each of the `r - 1` colours `0, …, r - 2`. -/
theorem finrank_torus_eq_level_sub_one_sq {r : ℕ} (hr : r = 2 ∨ r = 3)
    (hA : IsPrimitiveRoot A (4 * r)) :
    Module.finrank ℂ
      (OperatorSpace Surface.torusOrientation (∅ : Set (Circle × Circle)) A c d) =
      (level A - 1) ^ 2 := by
  rw [level_eq_of_isPrimitiveRoot hA]
  rcases hr with rfl | rfl
  · refine finrank_torus_of_level_two c d ?_
    have h8 : ((A : ℂ) ^ 4) ^ 2 = 1 := by
      rw [← pow_mul, ← Units.val_pow_eq_pow_val, hA.pow_eq_one, Units.val_one]
    have h4 : (A : ℂ) ^ 4 ≠ 1 := by
      rw [← Units.val_pow_eq_pow_val, Ne, Units.val_eq_one]
      exact hA.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    have h0 : ((A : ℂ) ^ 4 - 1) * ((A : ℂ) ^ 4 + 1) = 0 := by linear_combination h8
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 h4))
  · exact finrank_torus_of_level_three c d hA

/-- A basis at the level `r = 3`: the classes of the empty link and of the bands over the curves
of slopes `(0, 1)`, `(1, 0)` and `(1, 1)` span the operator space of the torus. -/
theorem span_mk_torus (hA : IsPrimitiveRoot A (4 * 3))
    {K₁ K₂ K₃ : Skein.FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (punctured (∅ : Set (Circle × Circle)) × ℝ)}
    (hK₁ : shadow K₁ = Skein.torusCurve 0 1 ×ˢ Set.Icc (-1 : ℝ) 1)
    (hK₂ : shadow K₂ = Skein.torusCurve 1 0 ×ˢ Set.Icc (-1 : ℝ) 1)
    (hK₃ : shadow K₃ = Skein.torusCurve 1 1 ×ˢ Set.Icc (-1 : ℝ) 1) :
    Submodule.span ℂ (Set.range ![mk Surface.torusOrientation ∅ A c d ∅,
      mk Surface.torusOrientation ∅ A c d K₁, mk Surface.torusOrientation ∅ A c d K₂,
      mk Surface.torusOrientation ∅ A c d K₃]) = ⊤ :=
  span_operatorSpace_torus A c d (((isPrimitiveRoot_twelve_iff_sq_add_sq A).1 hA)) hK₁ hK₂ hK₃

/-- A curve operator of order two.  At a primitive `4r`-th root of unity with `r = 3` the band
over the curve of a coprime slope `(p, q)` of the torus, stacked above itself, is the identity
operator: the curve operator has the eigenvalues `1` and `-1`. -/
theorem mk_stack_self_torus (hA : IsPrimitiveRoot A (4 * 3)) {p q : ℤ} (h : IsCoprime p q)
    {K : Skein.FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (punctured (∅ : Set (Circle × Circle)) × ℝ)}
    (hK : shadow K = Skein.torusCurve p q ×ˢ Set.Icc (-1 : ℝ) 1) :
    mk Surface.torusOrientation ∅ A c d (K.stack K) =
      mk Surface.torusOrientation ∅ A c d ∅ := by
  have h1 := ((isPrimitiveRoot_twelve_iff_sq_add_sq A).1 hA)
  have h12 : A ^ 12 = 1 := hA.pow_eq_one
  have hδ : (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 = 1 := by
    rw [show -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = -1 by linear_combination -h1]
    norm_num
  have hmem := mk_mul_mk_sub_one_mem_radical_torus h12 hδ h Surface.torusOrientation hK
  rw [Skein.SkeinAlgebra.mk_mul_mk, Skein.SkeinAlgebra.one_def] at hmem
  have h0 := (Submodule.Quotient.mk_eq_zero
    (relations (Skein.thickenedOrientation
      (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle))))) A c d)).2
    (Submodule.mem_sup_left hmem)
  rw [Submodule.Quotient.mk_sub, sub_eq_zero] at h0
  exact h0

/-- The matrix model at the level `r = 3`.  At a primitive `4r`-th root of unity with `r = 3`
the operator space of the torus is the algebra of endomorphisms of the vector space of the
torus, which has one basis vector for each of the colours `0` and `1`: there is a linear
isomorphism onto the `2 × 2` matrices which sends the empty link to the identity matrix and a
stack of two links to the product of their matrices, the curve operator of the slope `(1, 0)` to
the diagonal matrix with its eigenvalues `-1` and `1`, of which the first is the value
`-(A² + A⁻²)` of a loop, and the curve operator of the slope `(0, 1)` to the matrix exchanging
the two basis vectors. -/
theorem exists_linearEquiv_matrix_torus_of_level_three (hA : IsPrimitiveRoot A (4 * 3)) :
    ∃ Θ : OperatorSpace Surface.torusOrientation (∅ : Set (Circle × Circle)) A c d ≃ₗ[ℂ]
        Matrix (Fin 2) (Fin 2) ℂ,
      Θ (mk Surface.torusOrientation ∅ A c d ∅) = 1 ∧
      (∀ L₁ L₂ : TorusLink, Θ (mk Surface.torusOrientation ∅ A c d (L₁.stack L₂)) =
        Θ (mk Surface.torusOrientation ∅ A c d L₁) * Θ (mk Surface.torusOrientation ∅ A c d L₂)) ∧
      (∀ K : TorusLink, shadow K = Skein.torusCurve 1 0 ×ˢ Set.Icc (-1 : ℝ) 1 →
        Θ (mk Surface.torusOrientation ∅ A c d K) = !![-1, 0; 0, 1]) ∧
      ∀ K : TorusLink, shadow K = Skein.torusCurve 0 1 ×ˢ Set.Icc (-1 : ℝ) 1 →
        Θ (mk Surface.torusOrientation ∅ A c d K) = !![0, 1; 1, 0] := by
  obtain ⟨Θ, h1, h2, h3, h4, -, -⟩ := OperatorSpace.exists_linearEquiv_matrix_torus A
    ((isPrimitiveRoot_twelve_iff_sq_add_sq A).1 hA) c d
  exact ⟨Θ, h1, h2, h3, h4⟩

/-- The product-to-sum formula.  For every parameter `A`, on the torus the band over the curve
of slope `(1, 0)` stacked above the band over the curve of slope `(0, 1)` is `A` times the band
over the curve of slope `(1, 1)` plus `A⁻¹` times the band over the curve of slope `(1, -1)`:
the two curves cross once, and the crossing is resolved with the coefficients `A` and `A⁻¹`. -/
theorem mk_stack_torus {K₁ K₂ K₃ K₄ : TorusLink}
    (hK₁ : shadow K₁ = Skein.torusCurve 1 0 ×ˢ Set.Icc (-1 : ℝ) 1)
    (hK₂ : shadow K₂ = Skein.torusCurve 0 1 ×ˢ Set.Icc (-1 : ℝ) 1)
    (hK₃ : shadow K₃ = Skein.torusCurve 1 1 ×ˢ Set.Icc (-1 : ℝ) 1)
    (hK₄ : shadow K₄ = Skein.torusCurve 1 (-1) ×ˢ Set.Icc (-1 : ℝ) 1) :
    mk Surface.torusOrientation ∅ A c d (K₁.stack K₂) =
      (A : ℂ) • mk Surface.torusOrientation ∅ A c d K₃ +
        ((A⁻¹ : ℂˣ) : ℂ) • mk Surface.torusOrientation ∅ A c d K₄ := by
  have h := puncturedSlopeClass_mul_of_det_eq_one A (p := 1) (q := 0) (r := 0) (s := 1)
    (by norm_num)
  simp only [add_zero, zero_add, sub_zero, zero_sub] at h
  rw [← mk_eq_puncturedSlopeClass A hK₁, ← mk_eq_puncturedSlopeClass A hK₂,
    ← mk_eq_puncturedSlopeClass A hK₃, ← mk_eq_puncturedSlopeClass A hK₄,
    Skein.SkeinAlgebra.mk_mul_mk] at h
  have h' := congrArg (Submodule.mkQ (relations (Skein.thickenedOrientation
    (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle))))) A c d)) h
  rw [map_add, map_smul, map_smul] at h'
  exact h'

/-- The product-to-sum formula tells `A` from `A⁻¹`.  At a primitive `4r`-th root of unity with
`r = 3` the band over the curve of slope `(1, 0)` stacked above the band over the curve of slope
`(0, 1)` is not `A⁻¹` times the band over the curve of slope `(1, 1)` plus `A` times the band
over the curve of slope `(1, -1)`: with the two coefficients exchanged the two curve operators
would commute, and their matrices, the diagonal matrix with the entries `-1` and `1` and the
matrix exchanging the two basis vectors, do not. -/
theorem mk_stack_torus_ne_of_level_three (hA : IsPrimitiveRoot A (4 * 3))
    {K₁ K₂ K₃ K₄ : TorusLink}
    (hK₁ : shadow K₁ = Skein.torusCurve 1 0 ×ˢ Set.Icc (-1 : ℝ) 1)
    (hK₂ : shadow K₂ = Skein.torusCurve 0 1 ×ˢ Set.Icc (-1 : ℝ) 1)
    (hK₃ : shadow K₃ = Skein.torusCurve 1 1 ×ˢ Set.Icc (-1 : ℝ) 1)
    (hK₄ : shadow K₄ = Skein.torusCurve 1 (-1) ×ˢ Set.Icc (-1 : ℝ) 1) :
    mk Surface.torusOrientation ∅ A c d (K₁.stack K₂) ≠
      ((A⁻¹ : ℂˣ) : ℂ) • mk Surface.torusOrientation ∅ A c d K₃ +
        (A : ℂ) • mk Surface.torusOrientation ∅ A c d K₄ := by
  intro hne
  -- the product in the other order, by the formula for the slopes `(0, 1)` and `(-1, 0)`
  have h2 : mk Surface.torusOrientation ∅ A c d (K₂.stack K₁) =
      (A : ℂ) • mk Surface.torusOrientation ∅ A c d K₄ +
        ((A⁻¹ : ℂˣ) : ℂ) • mk Surface.torusOrientation ∅ A c d K₃ := by
    have h := puncturedSlopeClass_mul_of_det_eq_one A (p := 0) (q := 1) (r := -1) (s := 0)
      (by norm_num)
    have e1 : puncturedSlopeClass A (-1) 0 = puncturedSlopeClass A 1 0 := by
      have h := puncturedSlopeClass_neg A 1 0
      rwa [neg_zero] at h
    have e2 : puncturedSlopeClass A (-1) 1 = puncturedSlopeClass A 1 (-1) := by
      have h := puncturedSlopeClass_neg A 1 (-1)
      rwa [neg_neg] at h
    simp only [add_zero, zero_add, sub_zero, sub_neg_eq_add] at h
    rw [e1, e2, ← mk_eq_puncturedSlopeClass A hK₁, ← mk_eq_puncturedSlopeClass A hK₂,
      ← mk_eq_puncturedSlopeClass A hK₃, ← mk_eq_puncturedSlopeClass A hK₄,
      Skein.SkeinAlgebra.mk_mul_mk] at h
    have h' := congrArg (Submodule.mkQ (relations (Skein.thickenedOrientation
      (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle))))) A c d)) h
    rw [map_add, map_smul, map_smul] at h'
    exact h'
  -- so the two curve operators would commute
  have h3 : mk Surface.torusOrientation ∅ A c d (K₁.stack K₂) =
      mk Surface.torusOrientation ∅ A c d (K₂.stack K₁) := by
    rw [h2, hne, add_comm]
  obtain ⟨Θ, -, hmul, hΘ₁, hΘ₂⟩ := exists_linearEquiv_matrix_torus_of_level_three c d hA
  have h4 := congrArg Θ h3
  rw [hmul, hmul, hΘ₁ K₁ hK₁, hΘ₂ K₂ hK₂] at h4
  have h5 := congrFun (congrFun h4 0) 1
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h5

end Torus

/-! ### The real line -/

/-- The real line is not a surface: its thickening has dimension two and no
orientation-preserving map into `ℝ³`.  Its operator space is zero, the stated default. -/
theorem subsingleton_realLine (A : ℂˣ) (c : ConnectedComponents (𝓘(ℝ, ℝ).boundary ℝ) → ℕ)
    (d : ℝ → ℕ) : Subsingleton (OperatorSpace Manifold3.realLine (∅ : Set ℝ) A c d) := by
  refine subsingleton_of_forall_not_preserves _ _ A c d fun j _ _ hpres => ?_
  obtain ⟨T, -⟩ := hpres (⟨0, by simp [mem_punctured]⟩, 0)
  have h := T.finrank_eq
  have h2 : Module.finrank ℝ (TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      ((⟨0, by simp [mem_punctured]⟩, 0) : punctured (∅ : Set ℝ) × ℝ)) = 2 := by
    change Module.finrank ℝ (ℝ × ℝ) = 2
    simp
  have h3 : Module.finrank ℝ (TangentSpace (𝓡 3)
      (j ((⟨0, by simp [mem_punctured]⟩, 0) : punctured (∅ : Set ℝ) × ℝ))) = 3 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
    simp
  omega

/-- On the real line with every point marked nothing is left to thicken: the punctured line is
empty and the class of the empty link is not zero, at every parameter.  Compare
`subsingleton_realLine`: with no marked point the thickened line is a plane, which has no
orientation-preserving map into `ℝ³`, and the operator space is zero. -/
theorem mk_empty_realLine_univ_ne_zero (A : ℂˣ)
    (c : ConnectedComponents (𝓘(ℝ, ℝ).boundary ℝ) → ℕ) (d : ℝ → ℕ) :
    mk Manifold3.realLine (Set.univ : Set ℝ) A c d ∅ ≠ 0 := by
  have : IsEmpty (punctured (Set.univ : Set ℝ)) :=
    ⟨fun x => (mem_punctured.1 x.2) (by simp)⟩
  exact mk_empty_ne_zero_of_isEmpty _ _ A c d


/-! ### The plane with one marked point -/

section Plane

variable (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) (A : ℂˣ)
  (c : ConnectedComponents (𝓘(ℝ, ℂ).boundary ℂ) → ℕ) (d : ℂ → ℕ)

/-- The framed links of the thickened plane punctured at the marked point `0`. -/
abbrev PlaneLink : Type :=
  Skein.FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (punctured ({0} : Set ℂ) × ℝ)

/-- In the thickened plane punctured at `0` there is a framed link lying over the unit circle:
the band of height `[-1, 1]` above it. -/
theorem exists_shadow_eq_unitCircle :
    ∃ K : PlaneLink, shadow K = Metric.sphere 0 1 ×ˢ Set.Icc (-1) 1 := by
  refine exists_framedLink_unitCircle (punctured ({0} : Set ℂ)) fun z hz => ?_
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
  simpa [mem_punctured] using hz0

/-- Value.  On the plane with the marked point `0`, the band over the unit circle is the scalar
`peripheralValue A (d 0)` of the colour of the marked point, times the empty link. -/
theorem mk_unitCircle (K : Skein.FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (punctured ({0} : Set ℂ) × ℝ))
    (hK : shadow K = Metric.sphere 0 1 ×ˢ Set.Icc (-1) 1) :
    mk o {0} A c d K = peripheralValue (A : ℂ) (d 0) • mk o {0} A c d ∅ := by
  have hempty : shadow (∅ : Skein.FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))
      (punctured ({0} : Set ℂ) × ℝ)) = ∅ := by
    simp [shadow, Skein.FramedLink.coe_empty]
  refine mk_band_markedPoint o {0} A c d (e := id) rfl continuousOn_id (Set.injOn_id _) ?_ ?_ ?_
  · rw [Set.image_id, closure_singleton, id]
    exact Set.inter_eq_right.2 (Set.singleton_subset_iff.2 (Metric.mem_closedBall_self zero_le_one))
  · rw [hempty]
    exact Set.empty_disjoint _
  · rw [hempty, hK, Set.image_id, Set.empty_union]

/-- A marked point of colour `0` is invisible: the band around it has the value
`-(A² + A⁻²)` of a trivial component. -/
theorem mk_unitCircle_of_colour_zero (hd : d 0 = 0)
    (K : Skein.FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (punctured ({0} : Set ℂ) × ℝ))
    (hK : shadow K = Metric.sphere 0 1 ×ˢ Set.Icc (-1) 1) :
    mk o {0} A c d K = -((A : ℂ) ^ 2 + (A : ℂ)⁻¹ ^ 2) • mk o {0} A c d ∅ := by
  rw [mk_unitCircle o A c d K hK, hd]
  rfl

/-- On the plane with the marked point `0` of even colour, the class of the empty link is not
zero when `A⁴ = -1`. -/
theorem mk_empty_plane_ne_zero (hA : (A : ℂ) ^ 4 = -1) (hd : Even (d 0)) :
    mk o {0} A c d ∅ ≠ 0 :=
  mk_empty_ne_zero_plane Complex.finrank_real_complex o {0} hA c d
    fun p hp => by rwa [Set.mem_singleton_iff.1 hp]

/-- A link that is not the identity operator: when `A⁴ = -1`, the band around a marked point of
even colour is zero in the operator space, and the empty link is not. -/
theorem mk_unitCircle_ne_mk_empty (hA : (A : ℂ) ^ 4 = -1) (hd : Even (d 0))
    (K : Skein.FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (punctured ({0} : Set ℂ) × ℝ))
    (hK : shadow K = Metric.sphere 0 1 ×ˢ Set.Icc (-1) 1) :
    mk o {0} A c d K ≠ mk o {0} A c d ∅ := by
  rw [mk_unitCircle o A c d K hK, peripheralValue_eq_zero_of_pow_four hA hd, zero_smul]
  exact (mk_empty_plane_ne_zero o A c d hA hd).symm

/-- A colour that the level does not admit.  For `A⁴ = -1`, the level `2`, the only colour of
the theory is `0`.  On the plane with the marked point `0` of odd colour the operator space is
zero: the band around the marked point is a non-empty link, hence the zero operator, and it is
also the scalar of the colour, which is `2` or `-2`, times the identity operator. -/
theorem subsingleton_plane_of_odd_colour (hA : (A : ℂ) ^ 4 = -1) (hd : Odd (d 0)) :
    Subsingleton (OperatorSpace o ({0} : Set ℂ) A c d) := by
  obtain ⟨K, hK⟩ := exists_shadow_eq_unitCircle
  have hKne : K ≠ ∅ := by
    rintro rfl
    have hmem : ((1 : ℂ), (0 : ℝ)) ∈ Metric.sphere (0 : ℂ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by simp
    rw [← hK] at hmem
    simp [shadow, Skein.FramedLink.coe_empty] at hmem
  have hval : peripheralValue (A : ℂ) (d 0) ≠ 0 := by
    obtain ⟨m, hm⟩ := hd
    have hAinv : (A : ℂ)⁻¹ ^ 4 = -1 := by
      rw [inv_pow, hA]
      norm_num
    rw [hm, peripheralValue, show 2 * (2 * m + 1) + 2 = 4 * (m + 1) by ring, pow_mul, pow_mul,
      hA, hAinv, ← two_mul, neg_ne_zero]
    exact mul_ne_zero two_ne_zero (pow_ne_zero _ (by norm_num))
  have h1 := mk_unitCircle o A c d K hK
  rw [mk_eq_zero_of_level_two o {0} c d hA hKne] at h1
  have h0 : mk o {0} A c d ∅ = 0 := (smul_eq_zero.1 h1.symm).resolve_left hval
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := exists_eq_smul_mk_empty_of_pow_four o {0} c d hA x
  obtain ⟨b, rfl⟩ := exists_eq_smul_mk_empty_of_pow_four o {0} c d hA y
  rw [h0, smul_zero, smul_zero]

/-- The level three, where the relation of a marked point is not vacuous.  When `A ^ 12 = 1`,
as at the primitive `4r`-th roots of unity with `r = 3`, on the plane with the marked point `0`
of colour `0` the class of the empty link is not zero: the linking functional of `ℝ³` vanishes
on the radical and on the relation of every disc around the marked point that the definition
allows, whatever continuous injective map the disc is the image of. -/
theorem mk_empty_plane_ne_zero_of_pow_twelve (hA : A ^ 12 = 1) (hd : d 0 = 0) :
    mk o {0} A c d ∅ ≠ 0 := by
  obtain ⟨j, hj, hinj, ho⟩ := exists_embedding_thickened_plane Complex.finrank_real_complex o
  have : IsEmpty (𝓘(ℝ, ℂ).boundary ℂ) := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
    exact Set.isEmpty_coe_sort.2 rfl
  exact mk_empty_ne_zero_of_pow_twelve hA c d
    (fun p hp => by rw [Set.mem_singleton_iff.1 hp, hd]) hj hinj ho

/-- A labelled value at the level three.  At a primitive `4r`-th root of unity with `r = 3`
the band around a marked point of colour `0` is the opposite of the identity operator, the
scalar of the colour `0` being `-1`, and it is not the identity operator. -/
theorem mk_unitCircle_of_level_three (hA : IsPrimitiveRoot A (4 * 3)) (hd : d 0 = 0)
    (K : PlaneLink) (hK : shadow K = Metric.sphere 0 1 ×ˢ Set.Icc (-1) 1) :
    mk o {0} A c d K = -mk o {0} A c d ∅ ∧ mk o {0} A c d K ≠ mk o {0} A c d ∅ := by
  have hpv : peripheralValue (A : ℂ) 0 = -1 := by
    have h := loopValue_of_isPrimitiveRoot_twelve (IsPrimitiveRoot.coe_units_iff.2 hA)
    rw [← loopValue_eq] at h
    rw [peripheralValue, ← h]
    simp only [Nat.mul_zero, Nat.zero_add, Units.val_inv_eq_inv_val]
    ring
  have h1 : mk o {0} A c d K = -mk o {0} A c d ∅ := by
    rw [mk_unitCircle o A c d K hK, hd, hpv, neg_one_smul]
  refine ⟨h1, fun h2 => mk_empty_plane_ne_zero_of_pow_twelve o A c d hA.pow_eq_one hd ?_⟩
  have h3 : (2 : ℂ) • mk o {0} A c d ∅ = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h2]
    rw [h1, neg_add_cancel]
  exact (smul_eq_zero.1 h3).resolve_left two_ne_zero

/-- A marked point of a colour other than zero.  At a primitive `4r`-th root of unity with
`r = 3`, the level whose colours are `0` and `1`, the class of the empty link is not zero on the
plane with the marked point `0` of colour `1`.  Here the marked point has to be removed from the
plane: if the band over the unit circle bounded a disc of the surface, it would be
`-(A² + A⁻²) = -1` times the empty link, while the relation of the colour `1` makes it
`-(A⁴ + A⁻⁴) = 1` times the empty link, and the empty link would be zero. -/
theorem mk_empty_plane_ne_zero_of_colour_one (hA : IsPrimitiveRoot A (4 * 3)) (hd : d 0 = 1) :
    mk o {0} A c d ∅ ≠ 0 :=
  mk_empty_ne_zero_plane_of_colour_one o
    (WRT.pow_two_mul_eq_neg_one (r := 3) (IsPrimitiveRoot.coe_units_iff.2 hA) (by norm_num))
    c d hd

/-- A labelled value at the colour `1`.  At a primitive `4r`-th root of unity with `r = 3` the
band around a marked point of colour `1` is the identity operator, the scalar of the colour `1`
being `1`, and it is not zero; around a marked point of colour `0` it is the opposite of the
identity operator. -/
theorem mk_unitCircle_of_colour_one (hA : IsPrimitiveRoot A (4 * 3)) (hd : d 0 = 1)
    (K : PlaneLink) (hK : shadow K = Metric.sphere 0 1 ×ˢ Set.Icc (-1) 1) :
    mk o {0} A c d K = mk o {0} A c d ∅ ∧ mk o {0} A c d K ≠ 0 := by
  have hA' : IsPrimitiveRoot (A : ℂ) (4 * 3) := IsPrimitiveRoot.coe_units_iff.2 hA
  have h6 : (A : ℂ) ^ 6 = -1 := WRT.pow_two_mul_eq_neg_one (r := 3) hA' (by norm_num)
  have h4 : (A : ℂ) ^ 4 ≠ 1 := hA'.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have hcyc : (A : ℂ) ^ 4 - (A : ℂ) ^ 2 + 1 = 0 := by
    have hfac : ((A : ℂ) ^ 2 + 1) * ((A : ℂ) ^ 4 - (A : ℂ) ^ 2 + 1) = 0 := by
      linear_combination h6
    rcases mul_eq_zero.1 hfac with h | h
    · exact absurd (by linear_combination ((A : ℂ) ^ 2 - 1) * h) h4
    · exact h
  have hinv : (A : ℂ) * (A : ℂ)⁻¹ = 1 := mul_inv_cancel₀ A.ne_zero
  have hval : peripheralValue (A : ℂ) 1 = 1 := by
    rw [peripheralValue]
    linear_combination (-1 : ℂ) * hcyc - (A : ℂ)⁻¹ ^ 4 * h6 +
      (A : ℂ) ^ 2 * ((A : ℂ) * (A : ℂ)⁻¹ + 1) * ((A : ℂ) ^ 2 * (A : ℂ)⁻¹ ^ 2 + 1) * hinv
  have h := mk_unitCircle o A c d K hK
  rw [hd, hval, one_smul] at h
  exact ⟨h, h ▸ mk_empty_plane_ne_zero_of_colour_one o A c d hA hd⟩

/-- Two marked points.  At a primitive `4r`-th root of unity with `r = 3`, on the plane with the
marked points `0` of colour `1` and `1/2` of colour `0`, the class of the empty link is not
zero.  Here it matters that the disc of a relation contains no second marked point: the closed
unit disc would otherwise be a disc around each of the two points, and the band over the unit
circle would be the identity operator, by the colour `1`, and its opposite, by the colour
`0`. -/
theorem mk_empty_plane_two_points_ne_zero (hA : IsPrimitiveRoot A (4 * 3)) (hd : d 0 = 1)
    (hd' : d (1 / 2) = 0) : mk o {0, 1 / 2} A c d ∅ ≠ 0 :=
  mk_empty_ne_zero_plane_of_colour_one_zero o (Set.mem_insert 0 _)
    (WRT.pow_two_mul_eq_neg_one (r := 3) (IsPrimitiveRoot.coe_units_iff.2 hA) (by norm_num))
    c d hd fun p hp hp0 => by
      rcases hp with rfl | hp
      · exact absurd rfl hp0
      · rw [Set.mem_singleton_iff.1 hp, hd']

/-- In the thickened plane punctured at `0` there is a framed link lying over the circle of
radius `1` around `3`, a circle that does not go around the marked point. -/
theorem exists_shadow_eq_circle_three :
    ∃ K : PlaneLink, shadow K = Metric.sphere 3 1 ×ˢ Set.Icc (-1) 1 := by
  refine exists_framedLink_circle 3 (punctured ({0} : Set ℂ)) fun z hz => ?_
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [mem_sphere_iff_norm, zero_sub, norm_neg] at hz
    norm_num at hz
  simpa [mem_punctured] using hz0

/-- Value.  A band that does not go around the marked point is a trivial component: when
`A ^ 12 = 1`, the band over the circle of radius `1` around `3` is the scalar `-(A² + A⁻²)`
times the empty link, whatever the colour of the marked point `0`. -/
theorem mk_circle_three (hA : A ^ 12 = 1) (K : PlaneLink)
    (hK : shadow K = Metric.sphere 3 1 ×ˢ Set.Icc (-1) 1) :
    mk o {0} A c d K =
      -(((A : ℂ) * (A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ) * ((A⁻¹ : ℂˣ) : ℂ)) • mk o {0} A c d ∅) := by
  have hempty : shadow (∅ : PlaneLink) = ∅ := by
    simp [shadow, Skein.FramedLink.coe_empty]
  have himg : ∀ r : Set ℂ, (fun z : ℂ => 3 + z) '' r = {w | w - 3 ∈ r} := fun r => by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa using hz
    · intro hw
      exact ⟨w - 3, hw, by ring⟩
  refine mk_band_disc_of_pow_twelve o hA c d (e := fun z => 3 + z)
    (continuous_const.add continuous_id).continuousOn (fun z _ w _ h => add_left_cancel h)
    ?_ ?_ ?_
  · rw [closure_singleton, Set.disjoint_singleton_right, himg]
    intro h0
    have h1 : (0 : ℂ) - 3 ∈ Metric.closedBall (0 : ℂ) 1 := h0
    rw [mem_closedBall_zero_iff, zero_sub, norm_neg] at h1
    norm_num at h1
  · rw [hempty]
    exact Set.empty_disjoint _
  · rw [hempty, hK, Set.empty_union, himg]
    congr 1
    ext w
    simp [mem_sphere_iff_norm]

/-- The marked point is seen.  At a primitive twelfth root of unity, with the marked point `0`
of colour `1`, the band that does not go around the marked point is the opposite of the class of
the empty link, the value of a trivial component, and it is not zero; the band around the marked
point is the class of the empty link itself (`mk_unitCircle_of_colour_one`). -/
theorem mk_circle_three_of_colour_one (hA : IsPrimitiveRoot A (4 * 3)) (hd : d 0 = 1)
    (K : PlaneLink) (hK : shadow K = Metric.sphere 3 1 ×ˢ Set.Icc (-1) 1) :
    mk o {0} A c d K = -mk o {0} A c d ∅ ∧ mk o {0} A c d K ≠ 0 := by
  have hδ : (A : ℂ) * (A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := by
    have h := loopValue_of_isPrimitiveRoot_twelve (IsPrimitiveRoot.coe_units_iff.2 hA)
    rw [← loopValue_eq] at h
    linear_combination -h
  have h := mk_circle_three o A c d (hA.pow_eq_one) K hK
  rw [hδ, one_smul] at h
  refine ⟨h, ?_⟩
  rw [h, neg_ne_zero]
  exact mk_empty_plane_ne_zero_of_colour_one o A c d hA hd

end Plane

/-! ### The closed disc with a coloured boundary circle

The closed unit disc is a surface with one boundary circle and no marked point.  The band over
the circle of radius `1 / 2` is parallel to the boundary circle, so it is the scalar of the
colour of the boundary.  At `A⁴ = -1`, the level `2`, the operator space of the disc is a line
when this colour is even, as for the colour `0` of the theory, where the vector space of the
disc is a line; it is zero when the colour is odd.
-/

section Disc

variable (o : Manifold.Orientation (𝓡∂ 2) (Manifold.ClosedBall 2)) (A : ℂˣ)
  (c : ConnectedComponents ((𝓡∂ 2).boundary (Manifold.ClosedBall 2)) → ℕ)
  (d : Manifold.ClosedBall 2 → ℕ)

/-- The framed links of the thickened closed unit disc, a surface whose boundary is a circle. -/
abbrev DiscLink : Type :=
  Skein.FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set (Manifold.ClosedBall 2)) × ℝ)

/-- In the thickened closed unit disc there is a framed link lying over the circle of radius
`1 / 2`, which is parallel to the boundary circle: the band of height `[-1, 1]` above it. -/
theorem exists_shadow_eq_halfCircle :
    ∃ K : DiscLink,
      shadow K = {x : Manifold.ClosedBall 2 | ‖x.val‖ = 1 / 2} ×ˢ Set.Icc (-1) 1 :=
  exists_framedLink_disc_halfCircle

/-- Value.  On the closed unit disc, the band over the circle of radius `1 / 2` is the scalar
`peripheralValue A (c b)` of the colour of the boundary circle `b`, times the empty link: the
annulus between the two circles is a collar of the boundary. -/
theorem mk_halfCircle (b : ConnectedComponents ((𝓡∂ 2).boundary (Manifold.ClosedBall 2)))
    (K : DiscLink)
    (hK : shadow K = {x : Manifold.ClosedBall 2 | ‖x.val‖ = 1 / 2} ×ˢ Set.Icc (-1) 1) :
    mk o ∅ A c d K = peripheralValue (A : ℂ) (c b) • mk o ∅ A c d ∅ := by
  have hempty : shadow (∅ : DiscLink) = ∅ := by
    simp [shadow, Skein.FramedLink.coe_empty]
  refine mk_band_boundary o ∅ A c d (e := discCollar) (b := b)
    continuous_discCollar.continuousOn injOn_discCollar ?_ ?_ ?_ ?_
  · rw [image_discCollar_zero, val_image_mk_preimage_boundary_disc]
  · rw [closure_empty]
    exact Set.disjoint_empty _
  · rw [hempty]
    exact Set.empty_disjoint _
  · rw [hempty, hK, image_discCollar_one, Set.empty_union]

/-- On the closed unit disc with a boundary circle of even colour, the class of the empty link
is not zero when `A⁴ = -1`, whatever the colours `d` of the points, none of which is marked. -/
theorem mk_empty_disc_ne_zero (hA : (A : ℂ) ^ 4 = -1) (hc : ∀ b, Even (c b)) :
    mk o ∅ A c d ∅ ≠ 0 := by
  obtain ⟨j, hj, hinj, ho⟩ := exists_embedding_thickened_disc o
  exact mk_empty_ne_zero_of_peripheralValue_eq_zero hA c d
    (fun b => peripheralValue_eq_zero_of_pow_four hA (hc b))
    (fun p hp => absurd hp (Set.notMem_empty p)) hj hinj ho

/-- Value.  At `A⁴ = -1`, the level `2`, the operator space of the closed unit disc with a
boundary circle of even colour has dimension `1`: it is spanned by the class of the empty link,
the identity operator of the line that the theory gives the disc with boundary colour `0`. -/
theorem finrank_disc_of_even_colour (hA : (A : ℂ) ^ 4 = -1) (hc : ∀ b, Even (c b)) :
    Module.finrank ℂ (OperatorSpace o (∅ : Set (Manifold.ClosedBall 2)) A c d) = 1 :=
  finrank_eq_one _ (mk_empty_disc_ne_zero o A c d hA hc) fun w =>
    (exists_eq_smul_mk_empty_of_pow_four o ∅ c d hA w).imp fun _ h => h.symm

/-- A band that is not the identity operator: when `A⁴ = -1` and the boundary circle has an
even colour, the band parallel to the boundary is zero in the operator space, and the empty
link is not. -/
theorem mk_halfCircle_ne_mk_empty (hA : (A : ℂ) ^ 4 = -1) (hc : ∀ b, Even (c b)) (K : DiscLink)
    (hK : shadow K = {x : Manifold.ClosedBall 2 | ‖x.val‖ = 1 / 2} ×ˢ Set.Icc (-1) 1) :
    mk o ∅ A c d K ≠ mk o ∅ A c d ∅ := by
  obtain ⟨b⟩ : Nonempty (ConnectedComponents ((𝓡∂ 2).boundary (Manifold.ClosedBall 2))) :=
    ⟨ConnectedComponents.mk ⟨discCollar (1, 0), by
      rw [← image_discCollar_zero]
      exact ⟨(1, 0), by simp, rfl⟩⟩⟩
  rw [mk_halfCircle o A c d b K hK, peripheralValue_eq_zero_of_pow_four hA (hc b), zero_smul]
  exact (mk_empty_disc_ne_zero o A c d hA hc).symm

/-- A boundary colour that the level does not admit.  For `A⁴ = -1`, the level `2`, the only
colour of the theory is `0`.  On the closed unit disc whose boundary circle `b` has an odd
colour the operator space is zero: the band parallel to the boundary is a non-empty link, hence
the zero operator, and it is also the scalar of the colour of `b`, which is `2` or `-2`, times
the identity operator.  So the operator space depends on the colours of the boundary. -/
theorem subsingleton_disc_of_odd_colour (hA : (A : ℂ) ^ 4 = -1)
    (b : ConnectedComponents ((𝓡∂ 2).boundary (Manifold.ClosedBall 2))) (hc : Odd (c b)) :
    Subsingleton (OperatorSpace o (∅ : Set (Manifold.ClosedBall 2)) A c d) := by
  obtain ⟨K, hK⟩ := exists_shadow_eq_halfCircle
  have hKne : K ≠ ∅ := by
    rintro rfl
    have hmem : (discCollar (1, 1), (0 : ℝ)) ∈
        {x : Manifold.ClosedBall 2 | ‖x.val‖ = 1 / 2} ×ˢ Set.Icc (-1 : ℝ) 1 := by
      refine ⟨?_, by simp⟩
      rw [← image_discCollar_one]
      exact ⟨(1, 1), by simp, rfl⟩
    rw [← hK] at hmem
    simp [shadow, Skein.FramedLink.coe_empty] at hmem
  have h1 := mk_halfCircle o A c d b K hK
  rw [mk_eq_zero_of_level_two o ∅ c d hA hKne] at h1
  have h0 : mk o ∅ A c d ∅ = 0 :=
    (smul_eq_zero.1 h1.symm).resolve_left (peripheralValue_ne_zero_of_pow_four_of_odd hA hc)
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := exists_eq_smul_mk_empty_of_pow_four o ∅ c d hA x
  obtain ⟨a', rfl⟩ := exists_eq_smul_mk_empty_of_pow_four o ∅ c d hA y
  rw [h0, smul_zero, smul_zero]

/-- The level three on a compact surface with boundary.  When `A ^ 12 = 1`, as at the primitive
`4r`-th roots of unity with `r = 3`, on the closed unit disc whose boundary has the colour `0`
the class of the empty link is not zero.  The thickened disc fills a whole vertical cylinder of
`ℝ³`, so its boundary circle has no cap outside it; but the link of a relation has no point
above the collar, and the band over the inner circle of the collar is the side of a solid
cylinder whose discs leave the thickened disc through the collar, pass around it and close
above the link.  The linking functional of `ℝ³` then vanishes on the relation of every collar
that the definition allows, as it does on the radical. -/
theorem mk_empty_disc_ne_zero_of_pow_twelve (hA : A ^ 12 = 1) (hc : ∀ b, c b = 0) :
    mk o ∅ A c d ∅ ≠ 0 := by
  obtain ⟨j, hj, hinj, ho, hcyl⟩ := exists_embedding_thickened_disc_solidCylinder o ∅
  exact mk_empty_ne_zero_of_pow_twelve_of_solidCylinder hA c d hc
    (fun p hp => absurd hp (Set.notMem_empty p)) hj hinj ho hcyl

/-- A labelled value at the level three on the closed disc.  At a primitive `4r`-th root of
unity with `r = 3` the band over the circle of radius `1 / 2`, parallel to a boundary of colour
`0`, is the opposite of the identity operator, the scalar of the colour `0` being `-1`, and it
is not the identity operator. -/
theorem mk_halfCircle_of_level_three (hA : IsPrimitiveRoot A (4 * 3)) (hc : ∀ b, c b = 0)
    (K : DiscLink)
    (hK : shadow K = {x : Manifold.ClosedBall 2 | ‖x.val‖ = 1 / 2} ×ˢ Set.Icc (-1) 1) :
    mk o ∅ A c d K = -mk o ∅ A c d ∅ ∧ mk o ∅ A c d K ≠ mk o ∅ A c d ∅ := by
  obtain ⟨b⟩ : Nonempty (ConnectedComponents ((𝓡∂ 2).boundary (Manifold.ClosedBall 2))) :=
    ⟨ConnectedComponents.mk ⟨discCollar (1, 0), by
      rw [← image_discCollar_zero]
      exact ⟨(1, 0), by simp, rfl⟩⟩⟩
  have hpv : peripheralValue (A : ℂ) 0 = -1 := by
    have h := loopValue_of_isPrimitiveRoot_twelve (IsPrimitiveRoot.coe_units_iff.2 hA)
    rw [← loopValue_eq] at h
    rw [peripheralValue, ← h]
    simp only [Nat.mul_zero, Nat.zero_add, Units.val_inv_eq_inv_val]
    ring
  have h1 : mk o ∅ A c d K = -mk o ∅ A c d ∅ := by
    rw [mk_halfCircle o A c d b K hK, hc b, hpv, neg_one_smul]
  refine ⟨h1, fun h2 => mk_empty_disc_ne_zero_of_pow_twelve o A c d hA.pow_eq_one hc ?_⟩
  have h3 : (2 : ℂ) • mk o ∅ A c d ∅ = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h2]
    rw [h1, neg_add_cancel]
  exact (smul_eq_zero.1 h3).resolve_left two_ne_zero

/-- Value.  At a primitive `4r`-th root of unity with `r = 3` the operator space of the closed
unit disc whose boundary circle has the colour `0` has dimension `1`: it is spanned by the class
of the empty link, the identity operator of the line that the theory gives the disc with
boundary colour `0`.  Every framed link of the thickened disc is a combination of bands over
disjoint simple closed curves of the disc; an innermost curve bounds a disc that the other
bands do not meet, so that its band is a trivial component, and the bands go one by one. -/
theorem finrank_disc_of_level_three (hA : IsPrimitiveRoot A (4 * 3)) (hc : ∀ b, c b = 0) :
    Module.finrank ℂ (OperatorSpace o (∅ : Set (Manifold.ClosedBall 2)) A c d) = 1 :=
  finrank_eq_one _ (mk_empty_disc_ne_zero_of_pow_twelve o A c d hA.pow_eq_one hc) fun w =>
    exists_smul_mk_empty_disc_of_pow_twelve o c d hA.pow_eq_one w

/-- A boundary colour with no partner.  At a primitive `4r`-th root of unity with `r = 3`, on
the closed unit disc whose boundary circle has the colour `1`, without marked point, the
operator space is zero, as the space that the theory gives the sphere with one point of colour
`1`.  The band over the circle of radius `1 / 2` is parallel to the boundary, hence the scalar
`-(A⁴ + A⁻⁴) = 1` of the colour `1` times the empty link; it also bounds a disc, hence it is
`-(A² + A⁻²) = -1` times the empty link.  So the empty link is zero, and it spans.  With a
marked point of colour `1` in the disc the operator space is not zero
(`mk_empty_disc_ne_zero_of_colours_one`). -/
theorem subsingleton_disc_of_colour_one (hA : IsPrimitiveRoot A (4 * 3))
    (b : ConnectedComponents ((𝓡∂ 2).boundary (Manifold.ClosedBall 2))) (hc : c b = 1) :
    Subsingleton (OperatorSpace o (∅ : Set (Manifold.ClosedBall 2)) A c d) := by
  obtain ⟨K, hK⟩ := exists_shadow_eq_halfCircle
  have hA' : IsPrimitiveRoot (A : ℂ) (4 * 3) := IsPrimitiveRoot.coe_units_iff.2 hA
  have h6 : (A : ℂ) ^ 6 = -1 := WRT.pow_two_mul_eq_neg_one (r := 3) hA' (by norm_num)
  have h4 : (A : ℂ) ^ 4 ≠ 1 := hA'.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have hcyc : (A : ℂ) ^ 4 - (A : ℂ) ^ 2 + 1 = 0 := by
    have hfac : ((A : ℂ) ^ 2 + 1) * ((A : ℂ) ^ 4 - (A : ℂ) ^ 2 + 1) = 0 := by
      linear_combination h6
    rcases mul_eq_zero.1 hfac with h | h
    · exact absurd (by linear_combination ((A : ℂ) ^ 2 - 1) * h) h4
    · exact h
  have hinv : (A : ℂ) * (A : ℂ)⁻¹ = 1 := mul_inv_cancel₀ A.ne_zero
  have hval : peripheralValue (A : ℂ) 1 = 1 := by
    rw [peripheralValue]
    linear_combination (-1 : ℂ) * hcyc - (A : ℂ)⁻¹ ^ 4 * h6 +
      (A : ℂ) ^ 2 * ((A : ℂ) * (A : ℂ)⁻¹ + 1) * ((A : ℂ) ^ 2 * (A : ℂ)⁻¹ ^ 2 + 1) * hinv
  have hδ : (A : ℂ) * (A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := by
    have h := loopValue_of_isPrimitiveRoot_twelve hA'
    rw [← loopValue_eq] at h
    linear_combination -h
  have h1 := mk_halfCircle o A c d b K hK
  rw [hc, hval, one_smul] at h1
  have h2 := mk_halfCircle_disc_of_pow_twelve o c d hA.pow_eq_one hK
  rw [hδ, one_smul] at h2
  have h0 : mk o ∅ A c d ∅ = 0 := by
    have h3 : (2 : ℂ) • mk o ∅ A c d ∅ = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h1]
      rw [h2, neg_add_cancel]
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := exists_smul_mk_empty_disc_of_pow_twelve o c d hA.pow_eq_one x
  obtain ⟨a', rfl⟩ := exists_smul_mk_empty_disc_of_pow_twelve o c d hA.pow_eq_one y
  rw [h0, smul_zero, smul_zero]

end Disc

/-! ### The closed disc with a marked point beside the boundary circle

The closed unit disc with one marked point in the open disc.  The relations of the boundary
circle use the collars that contain no marked point.  At the level `3`, with the colour `1` on
the boundary circle and at the marked point, the identity operator is not zero, as on the line
that the theory gives the sphere with two points of colour `1`.
-/

section DiscPoint

variable (o : Manifold.Orientation (𝓡∂ 2) (Manifold.ClosedBall 2)) (A : ℂˣ)
  (c : ConnectedComponents ((𝓡∂ 2).boundary (Manifold.ClosedBall 2)) → ℕ)
  (d : Manifold.ClosedBall 2 → ℕ)

/-- A marked point beside a coloured boundary circle.  At a primitive `4r`-th root of unity with
`r = 3`, on the closed unit disc whose boundary circle has the colour `1`, with one marked point
`q` of colour `1` in the open disc, the class of the empty link is not zero.  Here the collar of
a relation has to contain no marked point: if a collar of the boundary circle could hold `q`, as
the ring of the radii from `1 / 2` to `1` does when `‖q‖ = 3 / 4`, the band over its inner
circle would be the scalar of the boundary colour, `-(A⁴ + A⁻⁴) = 1`, times the empty link.
That circle bounds a disc without marked point, so the band is also `-(A² + A⁻²) = -1` times the
empty link, and the empty link would be zero. -/
theorem mk_empty_disc_ne_zero_of_colours_one (hA : IsPrimitiveRoot A (4 * 3))
    (q : Manifold.ClosedBall 2) (hq : ‖q.val‖ < 1) (hc : ∀ b, c b = 1) (hd : d q = 1) :
    mk o {q} A c d ∅ ≠ 0 :=
  mk_empty_ne_zero_disc_of_colour_one o hq
    (WRT.pow_two_mul_eq_neg_one (r := 3) (IsPrimitiveRoot.coe_units_iff.2 hA) (by norm_num))
    c d hc hd

end DiscPoint

/-! ### The half-cylinder with a coloured boundary circle

The half-cylinder `[0, ∞) × S¹`, with any orientation and no marked point, is a surface with one
boundary component, the circle of the points with coordinate `0` in the half line.  The band
over its level circle of height `1`, which is parallel to the boundary with the collar
`(z, t) ↦ (t, z)` between them, is the scalar of the colour of the boundary times the empty
link.  When `A⁴ = -1` and that colour is even, the empty link is not zero and differs from the
band; when the colour is odd, the operator space of the half-cylinder is zero.
-/

section HalfCylinder

variable (o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡 1)) (EuclideanHalfSpace 1 × Circle)) (A : ℂˣ)
  (c : ConnectedComponents (((𝓡∂ 1).prod (𝓡 1)).boundary (EuclideanHalfSpace 1 × Circle)) → ℕ)
  (d : EuclideanHalfSpace 1 × Circle → ℕ)

/-- The framed links of the thickened half-cylinder `[0, ∞) × S¹`, which has no marked point. -/
abbrev HalfCylinderLink : Type :=
  Skein.FramedLink (((𝓡∂ 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
    (punctured (∅ : Set (EuclideanHalfSpace 1 × Circle)) × ℝ)

/-- In the thickened half-cylinder there is a framed link lying over the level circle of height
`1`, the circle of the points with coordinate `1` in the half line: the band of height `[-1, 1]`
above it. -/
theorem exists_shadow_eq_levelCircle :
    ∃ K : HalfCylinderLink,
      shadow K = {p : EuclideanHalfSpace 1 × Circle | p.1.val 0 = 1} ×ˢ Set.Icc (-1) 1 :=
  exists_framedLink_halfCylinder (punctured (∅ : Set (EuclideanHalfSpace 1 × Circle)))
    fun x _ => by simp [mem_punctured]

/-- Value.  The half-cylinder has one boundary component, the level circle of height `0`, and
the level circle of height `1` is parallel to it: the collar `(z, t) ↦ (t, z)` has the boundary
circle at the level `0` and the level circle of height `1` at the level `1`.  So the band over
the level circle of height `1` is the scalar `peripheralValue A (c b)` of the colour of the
boundary, times the empty link. -/
theorem mk_levelCircle
    (b : ConnectedComponents (((𝓡∂ 1).prod (𝓡 1)).boundary (EuclideanHalfSpace 1 × Circle)))
    (K : Skein.FramedLink (((𝓡∂ 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (punctured (∅ : Set (EuclideanHalfSpace 1 × Circle)) × ℝ))
    (hK : shadow K = {p : EuclideanHalfSpace 1 × Circle | p.1.val 0 = 1} ×ˢ Set.Icc (-1) 1) :
    mk o ∅ A c d K = peripheralValue (A : ℂ) (c b) • mk o ∅ A c d ∅ := by
  have hempty : shadow (∅ : HalfCylinderLink) = ∅ := by
    simp [shadow, Skein.FramedLink.coe_empty]
  refine mk_band_boundary o ∅ A c d (e := halfCylinderCollar) (b := b)
    continuous_halfCylinderCollar.continuousOn injOn_halfCylinderCollar ?_ ?_ ?_ ?_
  · rw [image_halfCylinderCollar_level le_rfl, val_image_boundaryComponent_halfCylinder]
  · rw [closure_empty]
    exact Set.disjoint_empty _
  · rw [hempty]
    exact Set.empty_disjoint _
  · rw [hempty, hK, image_halfCylinderCollar_level zero_le_one, Set.empty_union]
    rfl

/-- A boundary of colour `0` is invisible: the band parallel to it has the value
`-(A² + A⁻²)` of a trivial component, as if a disc filled the boundary circle. -/
theorem mk_levelCircle_of_colour_zero (hc : ∀ b, c b = 0)
    (K : Skein.FramedLink (((𝓡∂ 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (punctured (∅ : Set (EuclideanHalfSpace 1 × Circle)) × ℝ))
    (hK : shadow K = {p : EuclideanHalfSpace 1 × Circle | p.1.val 0 = 1} ×ˢ Set.Icc (-1) 1) :
    mk o ∅ A c d K = -((A : ℂ) ^ 2 + (A : ℂ)⁻¹ ^ 2) • mk o ∅ A c d ∅ := by
  obtain ⟨x⟩ : Nonempty (((𝓡∂ 1).prod (𝓡 1)).boundary (EuclideanHalfSpace 1 × Circle)) :=
    ⟨⟨halfCylinderCollar (1, 0), by
      rw [boundary_halfCylinder, ← image_halfCylinderCollar_level le_rfl]
      exact ⟨(1, 0), ⟨Set.mem_univ _, Set.mem_singleton _⟩, rfl⟩⟩⟩
  rw [mk_levelCircle o A c d (ConnectedComponents.mk x) K hK, hc]
  rfl

/-- On the half-cylinder whose boundary has an even colour, the class of the empty link is not
zero when `A⁴ = -1`. -/
theorem mk_empty_halfCylinder_ne_zero (hA : (A : ℂ) ^ 4 = -1) (hc : ∀ b, Even (c b)) :
    mk o ∅ A c d ∅ ≠ 0 := by
  obtain ⟨j, hj, hinj, ho⟩ := exists_embedding_thickened_halfCylinder o
  exact mk_empty_ne_zero_of_peripheralValue_eq_zero hA c d
    (fun b => peripheralValue_eq_zero_of_pow_four hA (hc b))
    (fun p hp => absurd hp (Set.notMem_empty p)) hj hinj ho

/-- The half-cylinder is orientable: for `A⁴ = -1` and an even colour of the boundary it has an
orientation for which the class of the empty link is not zero. -/
theorem exists_orientation_mk_empty_ne_zero (hA : (A : ℂ) ^ 4 = -1) (hc : ∀ b, Even (c b)) :
    ∃ o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡 1)) (EuclideanHalfSpace 1 × Circle),
      mk o ∅ A c d ∅ ≠ 0 := by
  obtain ⟨o⟩ := nonempty_orientation_halfCylinder
  exact ⟨o, mk_empty_halfCylinder_ne_zero o A c d hA hc⟩

/-- A link that is not the identity operator: when `A⁴ = -1`, the band parallel to a boundary of
even colour is zero in the operator space, and the empty link is not. -/
theorem mk_levelCircle_ne_mk_empty (hA : (A : ℂ) ^ 4 = -1) (hc : ∀ b, Even (c b))
    (K : Skein.FramedLink (((𝓡∂ 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (punctured (∅ : Set (EuclideanHalfSpace 1 × Circle)) × ℝ))
    (hK : shadow K = {p : EuclideanHalfSpace 1 × Circle | p.1.val 0 = 1} ×ˢ Set.Icc (-1) 1) :
    mk o ∅ A c d K ≠ mk o ∅ A c d ∅ := by
  obtain ⟨x⟩ : Nonempty (((𝓡∂ 1).prod (𝓡 1)).boundary (EuclideanHalfSpace 1 × Circle)) :=
    ⟨⟨halfCylinderCollar (1, 0), by
      rw [boundary_halfCylinder, ← image_halfCylinderCollar_level le_rfl]
      exact ⟨(1, 0), ⟨Set.mem_univ _, Set.mem_singleton _⟩, rfl⟩⟩⟩
  rw [mk_levelCircle o A c d (ConnectedComponents.mk x) K hK,
    peripheralValue_eq_zero_of_pow_four hA (hc _), zero_smul]
  exact (mk_empty_halfCylinder_ne_zero o A c d hA hc).symm

/-- A boundary colour that the level does not admit.  For `A⁴ = -1`, the level `2`, the only
colour of the theory is `0`.  On the half-cylinder whose boundary has an odd colour the operator
space is zero: the band parallel to the boundary is a non-empty link, hence the zero operator,
and it is also the scalar of the colour, which is `2` or `-2`, times the identity operator. -/
theorem subsingleton_halfCylinder_of_odd_colour (hA : (A : ℂ) ^ 4 = -1)
    (b : ConnectedComponents (((𝓡∂ 1).prod (𝓡 1)).boundary (EuclideanHalfSpace 1 × Circle)))
    (hc : Odd (c b)) :
    Subsingleton (OperatorSpace o (∅ : Set (EuclideanHalfSpace 1 × Circle)) A c d) := by
  obtain ⟨K, hK⟩ := exists_shadow_eq_levelCircle
  have hKne : K ≠ ∅ := by
    rintro rfl
    have hmem : (halfCylinderCollar ((1 : Circle), (1 : ℝ)), (0 : ℝ)) ∈
        {p : EuclideanHalfSpace 1 × Circle | p.1.val 0 = 1} ×ˢ Set.Icc (-1 : ℝ) 1 := by
      refine ⟨?_, by simp⟩
      have h1 := image_halfCylinderCollar_level zero_le_one
      exact h1.subset ⟨((1 : Circle), (1 : ℝ)), ⟨Set.mem_univ _, Set.mem_singleton _⟩, rfl⟩
    rw [← hK] at hmem
    simp [shadow, Skein.FramedLink.coe_empty] at hmem
  have hval : peripheralValue (A : ℂ) (c b) ≠ 0 := by
    obtain ⟨m, hm⟩ := hc
    have hAinv : (A : ℂ)⁻¹ ^ 4 = -1 := by
      rw [inv_pow, hA]
      norm_num
    rw [hm, peripheralValue, show 2 * (2 * m + 1) + 2 = 4 * (m + 1) by ring, pow_mul, pow_mul,
      hA, hAinv, ← two_mul, neg_ne_zero]
    exact mul_ne_zero two_ne_zero (pow_ne_zero _ (by norm_num))
  have h1 := mk_levelCircle o A c d b K hK
  rw [mk_eq_zero_of_level_two o ∅ c d hA hKne] at h1
  have h0 : mk o ∅ A c d ∅ = 0 := (smul_eq_zero.1 h1.symm).resolve_left hval
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := exists_eq_smul_mk_empty_of_pow_four o ∅ c d hA x
  obtain ⟨a', rfl⟩ := exists_eq_smul_mk_empty_of_pow_four o ∅ c d hA y
  rw [h0, smul_zero, smul_zero]

/-- The level three, where the relation of a boundary component is not vacuous.  When
`A ^ 12 = 1`, as at the primitive `4r`-th roots of unity with `r = 3`, on the half-cylinder
whose boundary has the colour `0` the class of the empty link is not zero.  In `ℝ³` the
boundary circle of the thickened half-cylinder bounds a cap outside it, so the band of the
relation of every collar that the definition allows lies on the side of a solid cylinder, the
thickened collar with the cap, that misses the link of the relation; the linking functional of
`ℝ³` then vanishes on the relation, as it does on the radical. -/
theorem mk_empty_halfCylinder_ne_zero_of_pow_twelve (hA : A ^ 12 = 1) (hc : ∀ b, c b = 0) :
    mk o ∅ A c d ∅ ≠ 0 := by
  obtain ⟨j, hj, hinj, ho, hcap⟩ := exists_embedding_thickened_halfCylinder_cap o
  exact mk_empty_ne_zero_of_pow_twelve_of_cap hA c d hc
    (fun p hp => absurd hp (Set.notMem_empty p)) hj hinj ho hcap

/-- A labelled value at the level three on a surface with boundary.  At a primitive `4r`-th
root of unity with `r = 3` the band parallel to a boundary of colour `0` is the opposite of the
identity operator, the scalar of the colour `0` being `-1`, and it is not the identity
operator. -/
theorem mk_levelCircle_of_level_three (hA : IsPrimitiveRoot A (4 * 3)) (hc : ∀ b, c b = 0)
    (K : HalfCylinderLink)
    (hK : shadow K = {p : EuclideanHalfSpace 1 × Circle | p.1.val 0 = 1} ×ˢ Set.Icc (-1) 1) :
    mk o ∅ A c d K = -mk o ∅ A c d ∅ ∧ mk o ∅ A c d K ≠ mk o ∅ A c d ∅ := by
  have hpv : -((A : ℂ) ^ 2 + (A : ℂ)⁻¹ ^ 2) = -1 := by
    have h := loopValue_of_isPrimitiveRoot_twelve (IsPrimitiveRoot.coe_units_iff.2 hA)
    rw [← loopValue_eq] at h
    rw [← h]
    simp only [Units.val_inv_eq_inv_val]
    ring
  have h1 : mk o ∅ A c d K = -mk o ∅ A c d ∅ := by
    rw [mk_levelCircle_of_colour_zero o A c d hc K hK, hpv, neg_one_smul]
  refine ⟨h1, fun h2 => mk_empty_halfCylinder_ne_zero_of_pow_twelve o A c d hA.pow_eq_one hc ?_⟩
  have h3 : (2 : ℂ) • mk o ∅ A c d ∅ = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h2]
    rw [h1, neg_add_cancel]
  exact (smul_eq_zero.1 h3).resolve_left two_ne_zero

/-- A boundary circle of a colour other than zero.  At a primitive `4r`-th root of unity with
`r = 3`, the level whose colours are `0` and `1`, the class of the empty link is not zero on the
half-cylinder whose boundary has the colour `1`.  Here the collar of the relation has to start
on the boundary circle: in `ℝ³` the thickened collar with the cap of that circle is a solid
cylinder through which an unknot outside the thickened half-cylinder runs once, and the linking
functional of `ℝ³`, applied to a link together with that unknot, vanishes on the relation.  If
the collar could start on a small circle that bounds a disc of the half-cylinder, the band over
such a circle would be both `-(A² + A⁻²) = -1` and `-(A⁴ + A⁻⁴) = 1` times the empty link, and
the empty link would be zero. -/
theorem mk_empty_halfCylinder_ne_zero_of_colour_one (hA : IsPrimitiveRoot A (4 * 3))
    (hc : ∀ b, c b = 1) : mk o ∅ A c d ∅ ≠ 0 :=
  mk_empty_ne_zero_halfCylinder_of_colour_one o hA.pow_eq_one c d hc

/-- A labelled value at the colour `1` on a surface with boundary.  At a primitive `4r`-th root
of unity with `r = 3` the band parallel to a boundary of colour `1` is the identity operator,
the scalar of the colour `1` being `1`, and it is not zero; parallel to a boundary of colour `0`
it is the opposite of the identity operator. -/
theorem mk_levelCircle_of_colour_one (hA : IsPrimitiveRoot A (4 * 3)) (hc : ∀ b, c b = 1)
    (K : HalfCylinderLink)
    (hK : shadow K = {p : EuclideanHalfSpace 1 × Circle | p.1.val 0 = 1} ×ˢ Set.Icc (-1) 1) :
    mk o ∅ A c d K = mk o ∅ A c d ∅ ∧ mk o ∅ A c d K ≠ 0 := by
  have hA' : IsPrimitiveRoot (A : ℂ) (4 * 3) := IsPrimitiveRoot.coe_units_iff.2 hA
  have h6 : (A : ℂ) ^ 6 = -1 := WRT.pow_two_mul_eq_neg_one (r := 3) hA' (by norm_num)
  have h4 : (A : ℂ) ^ 4 ≠ 1 := hA'.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have hcyc : (A : ℂ) ^ 4 - (A : ℂ) ^ 2 + 1 = 0 := by
    have hfac : ((A : ℂ) ^ 2 + 1) * ((A : ℂ) ^ 4 - (A : ℂ) ^ 2 + 1) = 0 := by
      linear_combination h6
    rcases mul_eq_zero.1 hfac with h | h
    · exact absurd (by linear_combination ((A : ℂ) ^ 2 - 1) * h) h4
    · exact h
  have hinv : (A : ℂ) * (A : ℂ)⁻¹ = 1 := mul_inv_cancel₀ A.ne_zero
  have hval : peripheralValue (A : ℂ) 1 = 1 := by
    rw [peripheralValue]
    linear_combination (-1 : ℂ) * hcyc - (A : ℂ)⁻¹ ^ 4 * h6 +
      (A : ℂ) ^ 2 * ((A : ℂ) * (A : ℂ)⁻¹ + 1) * ((A : ℂ) ^ 2 * (A : ℂ)⁻¹ ^ 2 + 1) * hinv
  obtain ⟨x⟩ : Nonempty (((𝓡∂ 1).prod (𝓡 1)).boundary (EuclideanHalfSpace 1 × Circle)) :=
    ⟨⟨halfCylinderCollar (1, 0), by
      rw [boundary_halfCylinder, ← image_halfCylinderCollar_level le_rfl]
      exact ⟨(1, 0), ⟨Set.mem_univ _, Set.mem_singleton _⟩, rfl⟩⟩⟩
  have h := mk_levelCircle o A c d (ConnectedComponents.mk x) K hK
  rw [hc, hval, one_smul] at h
  exact ⟨h, h ▸ mk_empty_halfCylinder_ne_zero_of_colour_one o A c d hA hc⟩

/-- In the thickened half-cylinder there is a framed link lying over the circle of the points
`(3 + re z, exp (i im z))` with `‖z‖ = 1`, a circle that bounds a disc of the half-cylinder and
does not go around it. -/
theorem exists_shadow_eq_discCircle :
    ∃ K : HalfCylinderLink,
      shadow K = {p : EuclideanHalfSpace 1 × Circle |
        ∃ z : ℂ, ‖z‖ = 1 ∧ p.1.val 0 = 3 + z.re ∧ p.2 = Circle.exp z.im} ×ˢ Set.Icc (-1) 1 := by
  rw [← image_halfCylinderDisc_sphere]
  exact exists_framedLink_halfCylinder_disc
    (punctured (∅ : Set (EuclideanHalfSpace 1 × Circle))) fun x _ => by simp [mem_punctured]

/-- Value.  A band around a disc of the half-cylinder is a trivial component: when `A ^ 12 = 1`
it is the scalar `-(A² + A⁻²)` times the empty link, whatever the colour of the boundary. -/
theorem mk_discCircle (hA : A ^ 12 = 1) (K : HalfCylinderLink)
    (hK : shadow K = {p : EuclideanHalfSpace 1 × Circle |
      ∃ z : ℂ, ‖z‖ = 1 ∧ p.1.val 0 = 3 + z.re ∧ p.2 = Circle.exp z.im} ×ˢ Set.Icc (-1) 1) :
    mk o ∅ A c d K =
      -(((A : ℂ) * (A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ) * ((A⁻¹ : ℂˣ) : ℂ)) • mk o ∅ A c d ∅) := by
  have hempty : shadow (∅ : HalfCylinderLink) = ∅ := by
    simp [shadow, Skein.FramedLink.coe_empty]
  refine mk_band_disc_of_pow_twelve o hA c d (e := halfCylinderDisc)
    continuous_halfCylinderDisc.continuousOn injOn_halfCylinderDisc ?_ ?_ ?_
  · rw [closure_empty]
    exact Set.disjoint_empty _
  · rw [hempty]
    exact Set.empty_disjoint _
  · rw [hempty, hK, Set.empty_union, image_halfCylinderDisc_sphere]

/-- The boundary is seen.  At a primitive twelfth root of unity, with the boundary circle of
colour `1`, the band around a disc is the opposite of the class of the empty link, the value of
a trivial component, and it is not zero; the band along the boundary is the class of the empty
link itself (`mk_levelCircle_of_colour_one`). -/
theorem mk_discCircle_of_colour_one (hA : IsPrimitiveRoot A (4 * 3)) (hc : ∀ b, c b = 1)
    (K : HalfCylinderLink)
    (hK : shadow K = {p : EuclideanHalfSpace 1 × Circle |
      ∃ z : ℂ, ‖z‖ = 1 ∧ p.1.val 0 = 3 + z.re ∧ p.2 = Circle.exp z.im} ×ˢ Set.Icc (-1) 1) :
    mk o ∅ A c d K = -mk o ∅ A c d ∅ ∧ mk o ∅ A c d K ≠ 0 := by
  have hδ : (A : ℂ) * (A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := by
    have h := loopValue_of_isPrimitiveRoot_twelve (IsPrimitiveRoot.coe_units_iff.2 hA)
    rw [← loopValue_eq] at h
    linear_combination -h
  have h := mk_discCircle o A c d hA.pow_eq_one K hK
  rw [hδ, one_smul] at h
  refine ⟨h, ?_⟩
  rw [h, neg_ne_zero]
  exact mk_empty_halfCylinder_ne_zero_of_colour_one o A c d hA hc

/-- The framed links of the thickened half-cylinder with the marked point `(1 / 2, 1)`, a point
of height `1 / 2`: it lies between the boundary circle and the level circle of height `1`. -/
abbrev HalfCylinderPointLink : Type :=
  Skein.FramedLink (((𝓡∂ 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
    (punctured ({halfCylinderPoint} : Set (EuclideanHalfSpace 1 × Circle)) × ℝ)

/-- In the thickened half-cylinder punctured at the point `(1 / 2, 1)` there is a framed link
lying over the level circle of height `1`, which does not pass through the point. -/
theorem exists_shadow_eq_levelCircle_of_point :
    ∃ K : HalfCylinderPointLink,
      shadow K = {p : EuclideanHalfSpace 1 × Circle | p.1.val 0 = 1} ×ˢ Set.Icc (-1) 1 :=
  exists_framedLink_halfCylinder_point

/-- Example with a coloured boundary circle and a marked point.  At a primitive `4r`-th root of
unity with `r = 3`, on the half-cylinder whose boundary circle has the colour `0`, with the
marked point `(1 / 2, 1)` of colour `1`, the class of the empty link is not zero: the colour `0`
of the boundary and the colour `1` of the marked point fit together, the end of the
half-cylinder being free. -/
theorem mk_empty_halfCylinder_ne_zero_of_point_colour_one (hA : IsPrimitiveRoot A (4 * 3))
    (hc : ∀ b, c b = 0) (hd : d halfCylinderPoint = 1) :
    mk o {halfCylinderPoint} A c d ∅ ≠ 0 :=
  mk_empty_ne_zero_halfCylinder_of_point_colour_one o
    (WRT.pow_two_mul_eq_neg_one (r := 3) (IsPrimitiveRoot.coe_units_iff.2 hA) (by norm_num))
    c d hc hd

/-- Value.  A collar of the boundary has to miss the marked points.  The level circle of height
`1` of the half-cylinder runs around the boundary circle and around the marked point
`(1 / 2, 1)` together: the collar `(z, t) ↦ (t, z)`, `0 ≤ t ≤ 1`, between the boundary circle
and this level circle holds the marked point, and gives no relation.  At a primitive `4r`-th
root of unity with `r = 3`, when the boundary circle has the colour `0` and the marked point the
colour `1`, the band over the level circle is not the scalar of the colour `0` times the empty
link, the value it has on the half-cylinder without marked point (`mk_levelCircle`). -/
theorem mk_levelCircle_ne_of_point_colour_one (hA : IsPrimitiveRoot A (4 * 3))
    (hc : ∀ b, c b = 0) (hd : d halfCylinderPoint = 1) (K : HalfCylinderPointLink)
    (hK : shadow K = {p : EuclideanHalfSpace 1 × Circle | p.1.val 0 = 1} ×ˢ Set.Icc (-1) 1) :
    mk o {halfCylinderPoint} A c d K ≠
      peripheralValue (A : ℂ) 0 • mk o {halfCylinderPoint} A c d ∅ :=
  mk_levelCircle_ne_halfCylinder_of_point_colour_one o
    (WRT.pow_two_mul_eq_neg_one (r := 3) (IsPrimitiveRoot.coe_units_iff.2 hA) (by norm_num))
    c d hc hd K hK

end HalfCylinder

/-! ### The annulus with two coloured boundary circles

The annulus `Circle × [0, 1]` has two boundary circles, and its middle circle is parallel to
both.  So the band over the middle circle is the scalar of the colour of each of them, and the
class of the empty link, the identity operator, is zero when these two scalars differ: the
theory gives the annulus with two different colours the zero vector space; at a primitive
`4r`-th root of unity any two different colours of the level `r` have different scalars.  At
`A⁴ = -1`, the level `2`, the operator space of the annulus is a line when both colours are even
and zero when one of them is odd.
-/

section Annulus

variable (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Set.Icc (0 : ℝ) 1)) (A : ℂˣ)
  (c : ConnectedComponents (((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Set.Icc (0 : ℝ) 1)) → ℕ)
  (d : Circle × Set.Icc (0 : ℝ) 1 → ℕ)

/-- The framed links of the thickened annulus, a surface whose boundary is two circles. -/
abbrev AnnulusLink : Type :=
  Skein.FramedLink (((𝓡 1).prod (𝓡∂ 1)).prod 𝓘(ℝ, ℝ))
    (punctured (∅ : Set (Circle × Set.Icc (0 : ℝ) 1)) × ℝ)

/-- In the thickened annulus there is a framed link lying over the middle circle: the band of
height `[-1, 1]` above it. -/
theorem exists_shadow_eq_middleCircle :
    ∃ K : AnnulusLink, shadow K =
      {p : Circle × Set.Icc (0 : ℝ) 1 | (p.2 : ℝ) = 1 / 2} ×ˢ Set.Icc (-1) 1 :=
  exists_framedLink_annulus_middleCircle

/-- Value.  On the annulus, the band over the middle circle is the scalar
`peripheralValue A (c b)` of the colour of the boundary circle `b`, times the empty link, and
this for each of the two boundary circles: the lower half of the annulus is a collar of the
bottom circle and the upper half a collar of the top circle. -/
theorem mk_middleCircle
    (b : ConnectedComponents (((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Set.Icc (0 : ℝ) 1)))
    (K : AnnulusLink)
    (hK : shadow K = {p : Circle × Set.Icc (0 : ℝ) 1 | (p.2 : ℝ) = 1 / 2} ×ˢ Set.Icc (-1) 1) :
    mk o ∅ A c d K = peripheralValue (A : ℂ) (c b) • mk o ∅ A c d ∅ := by
  have hempty : shadow (∅ : AnnulusLink) = ∅ := by
    simp [shadow, Skein.FramedLink.coe_empty]
  rcases eq_annulusBoundaryBot_or_eq_annulusBoundaryTop b with rfl | rfl
  · refine mk_band_boundary o ∅ A c d (e := annulusCollar) (b := annulusBoundaryBot)
      continuous_annulusCollar.continuousOn injOn_annulusCollar ?_ ?_ ?_ ?_
    · rw [image_annulusCollar_level ⟨le_rfl, zero_le_one⟩,
        val_image_mk_preimage_annulusBoundaryBot, zero_div]
    · rw [closure_empty]
      exact Set.disjoint_empty _
    · rw [hempty]
      exact Set.empty_disjoint _
    · rw [hempty, hK, image_annulusCollar_level ⟨zero_le_one, le_rfl⟩, Set.empty_union]
  · refine mk_band_boundary o ∅ A c d (e := annulusFlip ∘ annulusCollar)
      (b := annulusBoundaryTop) continuous_annulusFlip_comp_annulusCollar.continuousOn
      injOn_annulusFlip_comp_annulusCollar ?_ ?_ ?_ ?_
    · rw [image_annulusFlip_comp_annulusCollar_level ⟨le_rfl, zero_le_one⟩,
        val_image_mk_preimage_annulusBoundaryTop, zero_div, sub_zero]
    · rw [closure_empty]
      exact Set.disjoint_empty _
    · rw [hempty]
      exact Set.empty_disjoint _
    · rw [hempty, hK, image_annulusFlip_comp_annulusCollar_level ⟨zero_le_one, le_rfl⟩,
        Set.empty_union]
      norm_num

/-- The two boundary circles of the annulus must carry colours with the same scalar: if the
scalars of the colours of two boundary components differ, the class of the empty link, the
identity operator, is zero.  In the theory the vector space of an annulus whose two boundary
circles have different colours is zero. -/
theorem mk_empty_annulus_eq_zero
    (b b' : ConnectedComponents (((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Set.Icc (0 : ℝ) 1)))
    (h : peripheralValue (A : ℂ) (c b) ≠ peripheralValue (A : ℂ) (c b')) :
    mk o ∅ A c d ∅ = 0 := by
  obtain ⟨K, hK⟩ := exists_shadow_eq_middleCircle
  have h1 := mk_middleCircle o A c d b K hK
  rw [mk_middleCircle o A c d b' K hK] at h1
  have h2 : (peripheralValue (A : ℂ) (c b') - peripheralValue (A : ℂ) (c b)) •
      mk o ∅ A c d ∅ = 0 := by
    rw [sub_smul, h1, sub_self]
  exact (smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 h.symm)

/-- The colours of a level are told apart.  At a primitive `4r`-th root of unity the scalars of
the colours `0, …, r - 2` of the level `r` are pairwise distinct, so the relation along a
boundary circle selects its colour: when the two boundary circles of the annulus carry two
different colours of the level, the identity operator is zero.  In the theory of level `r` the
vector space of an annulus with two different boundary colours is zero. -/
theorem mk_empty_annulus_eq_zero_of_colours_ne {r : ℕ} (hA : IsPrimitiveRoot A (4 * r))
    (b b' : ConnectedComponents (((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Set.Icc (0 : ℝ) 1)))
    (hb : c b ∈ colours r) (hb' : c b' ∈ colours r) (hne : c b ≠ c b') :
    mk o ∅ A c d ∅ = 0 :=
  mk_empty_annulus_eq_zero o A c d b b' fun h =>
    hne (peripheralValue_injOn_colours (IsPrimitiveRoot.coe_units_iff.2 hA) hb hb' h)

/-- The same in the SO(3) theory.  At a primitive `2r`-th root of unity with `r` odd the scalars
of the even colours `0, 2, …, r - 3` are pairwise distinct: when the two boundary circles of the
annulus carry two different even colours of the level, the identity operator is zero. -/
theorem mk_empty_annulus_eq_zero_of_evenColours_ne {r : ℕ} (hr : Odd r)
    (hA : IsPrimitiveRoot A (2 * r))
    (b b' : ConnectedComponents (((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Set.Icc (0 : ℝ) 1)))
    (hb : c b ∈ evenColours r) (hb' : c b' ∈ evenColours r) (hne : c b ≠ c b') :
    mk o ∅ A c d ∅ = 0 :=
  mk_empty_annulus_eq_zero o A c d b b' fun h =>
    hne (peripheralValue_injOn_evenColours hr (IsPrimitiveRoot.coe_units_iff.2 hA) hb hb' h)

/-- Value.  The annulus has two different boundary circles `b` and `b'`, and when `b` has the
colour `0` and `b'` the colour `1` the identity operator is zero unless `A⁶ = 1`: the scalars
`-(A² + A⁻²)` and `-(A⁴ + A⁻⁴)` of these two colours agree only then. -/
theorem exists_boundary_ne_and_mk_empty_annulus_eq_zero (hA : (A : ℂ) ^ 6 ≠ 1) :
    ∃ b b' : ConnectedComponents
        (((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Set.Icc (0 : ℝ) 1)),
      b ≠ b' ∧ ∀ c : ConnectedComponents
        (((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Set.Icc (0 : ℝ) 1)) → ℕ,
        c b = 0 → c b' = 1 → mk o ∅ A c d ∅ = 0 := by
  refine ⟨annulusBoundaryBot, annulusBoundaryTop, annulusBoundaryBot_ne_annulusBoundaryTop,
    fun c hb hb' => ?_⟩
  refine mk_empty_annulus_eq_zero o A c d annulusBoundaryBot annulusBoundaryTop fun h => hA ?_
  have hA0 : (A : ℂ) ≠ 0 := A.ne_zero
  rw [hb, hb'] at h
  unfold peripheralValue at h
  have h' : (A : ℂ) ^ 2 + (A : ℂ)⁻¹ ^ 2 = (A : ℂ) ^ 4 + (A : ℂ)⁻¹ ^ 4 := by
    have := neg_injective h
    simpa using this
  have hinv : (A : ℂ) * (A : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hA0
  have h3 : ((A : ℂ) ^ 2 - 1) * ((A : ℂ) ^ 6 - 1) = 0 := by
    linear_combination (-(A : ℂ) ^ 4) * h' +
      ((A : ℂ) ^ 3 * (A : ℂ)⁻¹ + (A : ℂ) ^ 2 - (A : ℂ) ^ 3 * (A : ℂ)⁻¹ ^ 3 -
        (A : ℂ) ^ 2 * (A : ℂ)⁻¹ ^ 2 - (A : ℂ) * (A : ℂ)⁻¹ - 1) * hinv
  rcases mul_eq_zero.1 h3 with h4 | h4
  · have h5 : (A : ℂ) ^ 2 = 1 := sub_eq_zero.1 h4
    calc (A : ℂ) ^ 6 = ((A : ℂ) ^ 2) ^ 3 := by ring
      _ = 1 := by rw [h5, one_pow]
  · exact sub_eq_zero.1 h4

/-- On the annulus with two boundary circles of even colours, the class of the empty link is
not zero when `A⁴ = -1`, whatever the colours `d` of the points, none of which is marked. -/
theorem mk_empty_annulus_ne_zero (hA : (A : ℂ) ^ 4 = -1) (hc : ∀ b, Even (c b)) :
    mk o ∅ A c d ∅ ≠ 0 := by
  obtain ⟨j, hj, hinj, ho⟩ := exists_embedding_thickened_annulus o
  exact mk_empty_ne_zero_of_peripheralValue_eq_zero hA c d
    (fun b => peripheralValue_eq_zero_of_pow_four hA (hc b))
    (fun p hp => absurd hp (Set.notMem_empty p)) hj hinj ho

/-- Value.  At `A⁴ = -1`, the level `2`, the operator space of the annulus with two boundary
circles of even colours has dimension `1`: the theory gives the annulus with both boundary
colours `0` a line, and the class of the empty link is its identity operator. -/
theorem finrank_annulus_of_even_colour (hA : (A : ℂ) ^ 4 = -1) (hc : ∀ b, Even (c b)) :
    Module.finrank ℂ (OperatorSpace o (∅ : Set (Circle × Set.Icc (0 : ℝ) 1)) A c d) = 1 :=
  finrank_eq_one _ (mk_empty_annulus_ne_zero o A c d hA hc) fun w =>
    (exists_eq_smul_mk_empty_of_pow_four o ∅ c d hA w).imp fun _ h => h.symm

/-- One colour that the level does not admit is enough.  For `A⁴ = -1`, the level `2`, the
operator space of the annulus is zero as soon as one of its two boundary circles has an odd
colour, whatever the colour of the other. -/
theorem subsingleton_annulus_of_odd_colour (hA : (A : ℂ) ^ 4 = -1)
    (b : ConnectedComponents (((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Set.Icc (0 : ℝ) 1)))
    (hc : Odd (c b)) :
    Subsingleton (OperatorSpace o (∅ : Set (Circle × Set.Icc (0 : ℝ) 1)) A c d) := by
  obtain ⟨K, hK⟩ := exists_shadow_eq_middleCircle
  have hKne : K ≠ ∅ := by
    rintro rfl
    have hmem : (((1 : Circle), (⟨1 / 2, by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) 1)),
        (0 : ℝ)) ∈ {p : Circle × Set.Icc (0 : ℝ) 1 | (p.2 : ℝ) = 1 / 2} ×ˢ
          Set.Icc (-1 : ℝ) 1 :=
      ⟨rfl, by simp⟩
    rw [← hK] at hmem
    simp [shadow, Skein.FramedLink.coe_empty] at hmem
  have h1 := mk_middleCircle o A c d b K hK
  rw [mk_eq_zero_of_level_two o ∅ c d hA hKne] at h1
  have h0 : mk o ∅ A c d ∅ = 0 :=
    (smul_eq_zero.1 h1.symm).resolve_left (peripheralValue_ne_zero_of_pow_four_of_odd hA hc)
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := exists_eq_smul_mk_empty_of_pow_four o ∅ c d hA x
  obtain ⟨a', rfl⟩ := exists_eq_smul_mk_empty_of_pow_four o ∅ c d hA y
  rw [h0, smul_zero, smul_zero]

end Annulus

/-! ### A primitive sixth root of unity: a boundary scalar equal to one

For `A² = A - 1`, a primitive sixth root of unity and the parameter of the SO(3) theory at
`r = 3`, the Kauffman bracket of every framed link of `ℝ³` is `1`, and every framed link is the
identity operator.  The scalar of a colour is `1` when the colour is not `2` modulo `3`, as for
the only colour `0` of that theory, and `-2` when it is.  On the half-cylinder whose boundary
has a colour of scalar `1` the operator space is a line, and the band parallel to the boundary
is that scalar times an identity operator which is not zero; when the scalar is `-2` the
operator space is zero.  On the annulus the colours `0` and `1` of the two boundary circles
have the same scalar, and the identity operator is not zero.  The plane with a marked point
behaves as the half-cylinder does.
-/

section SixthRoot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  (o : Manifold.Orientation I S) (P : Set S)
  (c : ConnectedComponents (I.boundary S) → ℕ) (d : S → ℕ)

/-- Value.  At a primitive sixth root of unity, that is for `A² = A - 1`, every framed link is
the identity operator, on every coloured marked surface: the Kauffman bracket of every framed
link of `ℝ³` is `1` there. -/
theorem mk_eq_mk_empty_of_sixth_root {A : ℂˣ} (hA : (A : ℂ) ^ 2 = A - 1)
    (L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ)) :
    mk o P A c d L = mk o P A c d ∅ :=
  mk_eq_mk_empty_of_sq_eq_sub_one o P c d hA L

end SixthRoot

/-- Value.  At `A² = A - 1`, the parameter of the SO(3) theory at `r = 3`, the operator space of
the torus has dimension `1 = ((r - 1) / 2)²`: that theory gives the torus a line, and its only
operators are the scalars. -/
theorem finrank_torus_of_sixth_root {A : ℂˣ} (hA : (A : ℂ) ^ 2 = A - 1)
    (c : ConnectedComponents (((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle)) → ℕ)
    (d : Circle × Circle → ℕ) :
    Module.finrank ℂ
      (OperatorSpace Surface.torusOrientation (∅ : Set (Circle × Circle)) A c d) = 1 :=
  finrank_eq_one _
    (mk_empty_torus_ne_zero c d
      (Or.inr (Skein.SkeinModule.pow_three_eq_neg_one_of_sq_eq_sub_one hA))) fun w =>
    (exists_eq_smul_mk_empty_of_sq_eq_sub_one Surface.torusOrientation ∅ c d hA w).imp
      fun _ h => h.symm

section HalfCylinderSixthRoot

variable (o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡 1)) (EuclideanHalfSpace 1 × Circle)) (A : ℂˣ)
  (c : ConnectedComponents (((𝓡∂ 1).prod (𝓡 1)).boundary (EuclideanHalfSpace 1 × Circle)) → ℕ)
  (d : EuclideanHalfSpace 1 × Circle → ℕ)

/-- On the half-cylinder whose boundary has a colour that is not `2` modulo `3`, the class of
the empty link is not zero when `A² = A - 1`. -/
theorem mk_empty_halfCylinder_ne_zero_of_sixth_root (hA : (A : ℂ) ^ 2 = A - 1)
    (hc : ∀ b, c b % 3 ≠ 2) : mk o ∅ A c d ∅ ≠ 0 := by
  obtain ⟨j, hj, hinj, ho⟩ := exists_embedding_thickened_halfCylinder o
  exact mk_empty_ne_zero_of_peripheralValue_eq_one c d hA
    (fun b => peripheralValue_eq_one_of_sq_eq_sub_one hA (hc b))
    (fun p hp => absurd hp (Set.notMem_empty p)) hj hinj ho

/-- Value.  A boundary scalar that is not zero, on an operator space that is not zero.  For
`A² = A - 1` the scalar of a boundary colour that is not `2` modulo `3` is `1`: the band over
the level circle of height `1`, which is parallel to the boundary, equals the empty link, the
identity operator, and this operator is not zero. -/
theorem mk_levelCircle_eq_mk_empty (hA : (A : ℂ) ^ 2 = A - 1) (hc : ∀ b, c b % 3 ≠ 2)
    (K : HalfCylinderLink)
    (hK : shadow K = {p : EuclideanHalfSpace 1 × Circle | p.1.val 0 = 1} ×ˢ Set.Icc (-1) 1) :
    mk o ∅ A c d K = mk o ∅ A c d ∅ := by
  obtain ⟨x⟩ : Nonempty (((𝓡∂ 1).prod (𝓡 1)).boundary (EuclideanHalfSpace 1 × Circle)) :=
    ⟨⟨halfCylinderCollar (1, 0), by
      rw [boundary_halfCylinder, ← image_halfCylinderCollar_level le_rfl]
      exact ⟨(1, 0), ⟨Set.mem_univ _, Set.mem_singleton _⟩, rfl⟩⟩⟩
  rw [mk_levelCircle o A c d (ConnectedComponents.mk x) K hK,
    peripheralValue_eq_one_of_sq_eq_sub_one hA (hc _), one_smul]

/-- The scalar of the band is determined.  For `A² = A - 1` and a boundary colour that is not
`2` modulo `3`, the band over the level circle of height `1` is the multiple `a` of the identity
operator only when `a` is the scalar of the colour of the boundary. -/
theorem mk_levelCircle_eq_smul_mk_empty_iff (hA : (A : ℂ) ^ 2 = A - 1) (hc : ∀ b, c b % 3 ≠ 2)
    (b : ConnectedComponents (((𝓡∂ 1).prod (𝓡 1)).boundary (EuclideanHalfSpace 1 × Circle)))
    (K : HalfCylinderLink)
    (hK : shadow K = {p : EuclideanHalfSpace 1 × Circle | p.1.val 0 = 1} ×ˢ Set.Icc (-1) 1)
    (a : ℂ) : mk o ∅ A c d K = a • mk o ∅ A c d ∅ ↔ a = peripheralValue (A : ℂ) (c b) := by
  rw [mk_levelCircle o A c d b K hK]
  constructor
  · intro h
    exact (smul_left_injective ℂ (mk_empty_halfCylinder_ne_zero_of_sixth_root o A c d hA hc)
      h).symm
  · rintro rfl
    rfl

/-- Value.  At `A² = A - 1` the operator space of the half-cylinder whose boundary has a colour
that is not `2` modulo `3` has dimension `1`: it is spanned by the class of the empty link.  The
SO(3) theory at `r = 3` has the only colour `0` and gives every surface a line. -/
theorem finrank_halfCylinder_of_sixth_root (hA : (A : ℂ) ^ 2 = A - 1) (hc : ∀ b, c b % 3 ≠ 2) :
    Module.finrank ℂ (OperatorSpace o (∅ : Set (EuclideanHalfSpace 1 × Circle)) A c d) = 1 :=
  finrank_eq_one _ (mk_empty_halfCylinder_ne_zero_of_sixth_root o A c d hA hc) fun w =>
    (exists_eq_smul_mk_empty_of_sq_eq_sub_one o ∅ c d hA w).imp fun _ h => h.symm

/-- A boundary colour whose scalar is not the value of a link.  For `A² = A - 1` the scalar of
a colour that is `2` modulo `3` is `-2`.  On the half-cylinder whose boundary has such a colour
the operator space is zero: the band parallel to the boundary is the identity operator, as every
link is, and it is also `-2` times the identity operator. -/
theorem subsingleton_halfCylinder_of_sixth_root (hA : (A : ℂ) ^ 2 = A - 1)
    (b : ConnectedComponents (((𝓡∂ 1).prod (𝓡 1)).boundary (EuclideanHalfSpace 1 × Circle)))
    (hc : c b % 3 = 2) :
    Subsingleton (OperatorSpace o (∅ : Set (EuclideanHalfSpace 1 × Circle)) A c d) := by
  obtain ⟨K, hK⟩ := exists_shadow_eq_levelCircle
  have h1 := mk_levelCircle o A c d b K hK
  rw [mk_eq_mk_empty_of_sixth_root o ∅ c d hA K,
    peripheralValue_eq_neg_two_of_sq_eq_sub_one hA hc] at h1
  have h2 : (3 : ℂ) • mk o ∅ A c d ∅ = 0 := by
    have h3 : (3 : ℂ) • mk o ∅ A c d ∅ = mk o ∅ A c d ∅ - (-2 : ℂ) • mk o ∅ A c d ∅ := by
      module
    rw [h3, ← h1, sub_self]
  have h0 : mk o ∅ A c d ∅ = 0 := (smul_eq_zero.1 h2).resolve_left (by norm_num)
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := exists_eq_smul_mk_empty_of_sq_eq_sub_one o ∅ c d hA x
  obtain ⟨a', rfl⟩ := exists_eq_smul_mk_empty_of_sq_eq_sub_one o ∅ c d hA y
  rw [h0, smul_zero, smul_zero]

end HalfCylinderSixthRoot

section AnnulusSixthRoot

variable (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Set.Icc (0 : ℝ) 1)) (A : ℂˣ)
  (c : ConnectedComponents (((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Set.Icc (0 : ℝ) 1)) → ℕ)
  (d : Circle × Set.Icc (0 : ℝ) 1 → ℕ)

/-- On the annulus whose two boundary circles have colours that are not `2` modulo `3`, the
class of the empty link is not zero when `A² = A - 1`. -/
theorem mk_empty_annulus_ne_zero_of_sixth_root (hA : (A : ℂ) ^ 2 = A - 1)
    (hc : ∀ b, c b % 3 ≠ 2) : mk o ∅ A c d ∅ ≠ 0 := by
  obtain ⟨j, hj, hinj, ho⟩ := exists_embedding_thickened_annulus o
  exact mk_empty_ne_zero_of_peripheralValue_eq_one c d hA
    (fun b => peripheralValue_eq_one_of_sq_eq_sub_one hA (hc b))
    (fun p hp => absurd hp (Set.notMem_empty p)) hj hinj ho

/-- Two different colours with the same scalar.  The annulus has two different boundary circles
`b` and `b'`, and when `b` has the colour `0` and `b'` the colour `1` the identity operator is
not zero for `A² = A - 1`: there `A⁶ = 1`, the case in which the scalars of these two colours
agree. -/
theorem exists_boundary_ne_and_mk_empty_annulus_ne_zero (hA : (A : ℂ) ^ 2 = A - 1) :
    ∃ b b' : ConnectedComponents
        (((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Set.Icc (0 : ℝ) 1)),
      b ≠ b' ∧ ∀ c : ConnectedComponents
        (((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Set.Icc (0 : ℝ) 1)) → ℕ,
        c b = 0 → c b' = 1 → mk o ∅ A c d ∅ ≠ 0 := by
  refine ⟨annulusBoundaryBot, annulusBoundaryTop, annulusBoundaryBot_ne_annulusBoundaryTop,
    fun c hb hb' => mk_empty_annulus_ne_zero_of_sixth_root o A c d hA fun b => ?_⟩
  rcases eq_annulusBoundaryBot_or_eq_annulusBoundaryTop b with rfl | rfl
  · rw [hb]
    norm_num
  · rw [hb']
    norm_num

end AnnulusSixthRoot

section PlaneSixthRoot

variable (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) (A : ℂˣ)
  (c : ConnectedComponents (𝓘(ℝ, ℂ).boundary ℂ) → ℕ) (d : ℂ → ℕ)

/-- On the plane with the marked point `0` whose colour is not `2` modulo `3`, the class of the
empty link is not zero when `A² = A - 1`. -/
theorem mk_empty_plane_ne_zero_of_sixth_root (hA : (A : ℂ) ^ 2 = A - 1) (hd : d 0 % 3 ≠ 2) :
    mk o {0} A c d ∅ ≠ 0 :=
  mk_empty_ne_zero_plane_of_sq_eq_sub_one Complex.finrank_real_complex o {0} hA c d
    fun p hp => by rwa [Set.mem_singleton_iff.1 hp]

/-- A scalar of a marked point that is not zero, on an operator space that is not zero.  For
`A² = A - 1` and a marked point `0` whose colour is not `2` modulo `3`, the band over the unit
circle is the multiple `a` of the identity operator only when `a` is the scalar of the colour of
the marked point, which is `1`. -/
theorem mk_unitCircle_eq_smul_mk_empty_iff (hA : (A : ℂ) ^ 2 = A - 1) (hd : d 0 % 3 ≠ 2)
    (K : PlaneLink) (hK : shadow K = Metric.sphere 0 1 ×ˢ Set.Icc (-1) 1) (a : ℂ) :
    mk o {0} A c d K = a • mk o {0} A c d ∅ ↔ a = peripheralValue (A : ℂ) (d 0) := by
  rw [mk_unitCircle o A c d K hK]
  constructor
  · intro h
    exact (smul_left_injective ℂ (mk_empty_plane_ne_zero_of_sixth_root o A c d hA hd) h).symm
  · rintro rfl
    rfl

/-- A colour whose scalar is not the value of a link.  For `A² = A - 1` the scalar of a colour
that is `2` modulo `3` is `-2`.  On the plane with the marked point `0` of such a colour the
operator space is zero: the band around the marked point is the identity operator, as every link
is, and it is also `-2` times the identity operator. -/
theorem subsingleton_plane_of_sixth_root (hA : (A : ℂ) ^ 2 = A - 1) (hd : d 0 % 3 = 2) :
    Subsingleton (OperatorSpace o ({0} : Set ℂ) A c d) := by
  obtain ⟨K, hK⟩ := exists_shadow_eq_unitCircle
  have h1 := mk_unitCircle o A c d K hK
  rw [mk_eq_mk_empty_of_sixth_root o {0} c d hA K,
    peripheralValue_eq_neg_two_of_sq_eq_sub_one hA hd] at h1
  have h2 : (3 : ℂ) • mk o {0} A c d ∅ = 0 := by
    have h3 : (3 : ℂ) • mk o {0} A c d ∅ = mk o {0} A c d ∅ - (-2 : ℂ) • mk o {0} A c d ∅ := by
      module
    rw [h3, ← h1, sub_self]
  have h0 : mk o {0} A c d ∅ = 0 := (smul_eq_zero.1 h2).resolve_left (by norm_num)
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := exists_eq_smul_mk_empty_of_sq_eq_sub_one o {0} c d hA x
  obtain ⟨a', rfl⟩ := exists_eq_smul_mk_empty_of_sq_eq_sub_one o {0} c d hA y
  rw [h0, smul_zero, smul_zero]

end PlaneSixthRoot

/-! ### The closed surface of genus `g`

The standard closed surface of genus `g` in `ℝ³` is a surface without boundary whose thickening
has a smooth injective orientation-preserving map into `ℝ³`.  Without marked points its identity
operator is not zero at any parameter.  At `A⁴ = -1`, the level `2`, and at `A² = A - 1`, where
every framed link is a scalar, its operator space is a line, for every genus and every set of
marked points whose colours have the scalar of a trivial component.
-/

section Standard

variable (g : ℕ) (o : Manifold.Orientation (𝓡 2) (Surface.standard g)) (A : ℂˣ)
  (c : ConnectedComponents ((𝓡 2).boundary (Surface.standard g)) → ℕ)
  (d : Surface.standard g → ℕ)

/-- The operator space of a closed surface is never zero.  On the standard closed surface of
genus `g` without marked points the class of the empty link, the identity operator, is not zero
at any parameter `A`: the Kauffman bracket of the image of a link in `ℝ³` vanishes on all that
is divided out. -/
theorem mk_empty_standard_ne_zero : mk o (∅ : Set (Surface.standard g)) A c d ∅ ≠ 0 :=
  mk_empty_ne_zero_standard g o c d A

/-- The standard closed surface of genus `g` has an orientation, given by its outward normal,
and its operator space without marked points is a non-trivial vector space at every
parameter. -/
theorem nontrivial_operatorSpace_standard :
    Nontrivial (OperatorSpace (Surface.standardOrientation g) (∅ : Set (Surface.standard g))
      A c d) :=
  ⟨⟨_, _, mk_empty_standard_ne_zero g (Surface.standardOrientation g) A c d⟩⟩

/-- Value.  At `A⁴ = -1`, the level `2`, the operator space of the closed surface of genus `g`
with any set of marked points of even colours has dimension `1`: the theory of level `2` gives
every closed surface a line, whatever its genus. -/
theorem finrank_standard_of_level_two (P : Set (Surface.standard g)) (hA : (A : ℂ) ^ 4 = -1)
    (hd : ∀ p ∈ P, Even (d p)) : Module.finrank ℂ (OperatorSpace o P A c d) = 1 :=
  finrank_standard_of_pow_four g o c d P hA hd

/-- Value.  At `A² = A - 1`, the parameter of the SO(3) theory at `r = 3`, the operator space of
the closed surface of genus `g` with any set of marked points whose colours are not `2` modulo
`3` has dimension `1`. -/
theorem finrank_standard_of_sixth_root (P : Set (Surface.standard g))
    (hA : (A : ℂ) ^ 2 = A - 1) (hd : ∀ p ∈ P, d p % 3 ≠ 2) :
    Module.finrank ℂ (OperatorSpace o P A c d) = 1 :=
  finrank_standard_of_sq_eq_sub_one g o c d P hA hd

end Standard

/-! ### Closed surfaces of genus at least two -/

section GenusTwo

/-- Genus at least two.  On a closed oriented surface of genus `g ≥ 2`, at a primitive `4r`-th
root of unity with `r ≥ 5`, `r ≠ 6`, infinitely many automorphisms of the operator space move the
classes of framed links as a diffeomorphism of the surface moves the links: the operator space
of such a surface is far from a line. -/
theorem infinite_setOf_linearEquiv_moving_links
    {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] {g : ℕ} (Sg : Surface.ClosedOriented S g) (hg : 2 ≤ g)
    {r : ℕ} (hr : 5 ≤ r) (hr6 : r ≠ 6) {A : ℂˣ} (hA : IsPrimitiveRoot A (4 * r)) :
    {T : OperatorSpace Sg.orientation (∅ : Set S) A 0 0 ≃ₗ[ℂ]
        OperatorSpace Sg.orientation (∅ : Set S) A 0 0 |
      ∃ f : Surface.diffeoGroup Sg.orientation (∅ : Set S),
        ∀ L L' : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set S) × ℝ),
          shadow L' = Prod.map (f : S ≃ₜ S) id '' shadow L →
            T (OperatorSpace.mk Sg.orientation ∅ A 0 0 L) =
              OperatorSpace.mk Sg.orientation ∅ A 0 0 L'}.Infinite := by
  obtain ⟨e, he⟩ := Surface.exists_diffeomorph_standard_of_isOfType Sg.isOfType Sg.orientation
  have hA4 : IsPrimitiveRoot ((A : ℂ) ^ 4) r :=
    (IsPrimitiveRoot.coe_units_iff.2 hA).pow (by omega) rfl
  obtain ⟨f, hf⟩ := exists_actsWithInfiniteOrder_of_diffeomorph e he
    (exists_actsWithInfiniteOrder_standard hg hr hr6 hA4)
  refine (infinite_range_rep_of_actsWithInfiniteOrder hf).mono ?_
  rintro _ ⟨φ, rfl⟩
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  exact ⟨f, fun L L' h => rep_mk_of_shadow _ f rfl h⟩

end GenusTwo

end QuantumRep.OperatorSpace
