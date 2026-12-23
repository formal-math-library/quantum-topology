/-
Tests and examples for the Kauffman bracket skein module.
-/
import Canon.Skein.Module
import Canon.Lemmas.FurtherTheory.SkeinFinger.Triple
import Canon.Lemmas.Skein.Pictures
import Canon.Lemmas.Skein.AnnulusMeridian
import Canon.Lemmas.Skein.Augmentation
import Canon.Lemmas.Skein.Bracket.Free
import Canon.Lemmas.Skein.DisjointSum
import Canon.Lemmas.Skein.EmptyClass
import Canon.Lemmas.Skein.EuclideanLinkingFunctional
import Canon.Lemmas.Skein.FramingTwist
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.HopfTriple
import Canon.Lemmas.Skein.Kink.Triple
import Canon.Lemmas.Skein.Kink.Twist
import Canon.Lemmas.Skein.Mirror
import Canon.Lemmas.Skein.ModuleBaseChange
import Canon.Lemmas.Skein.OrientedBall
import Canon.Lemmas.Skein.SkeinTripleLinking
import Canon.Lemmas.Skein.TrivialKnot

/-!
# Tests for the Kauffman bracket skein module

* The standard pictures.  Points on and off the standard crossing, its two smoothings and the
  standard flat annulus; inside the standard ball the crossing is the union of an
  upper and a lower rectangle, the upper one passing over the lower one; each smoothing consists
  of two disjoint compact connected pieces, and the tests `zeroSmoothing_joins` and
  `inftySmoothing_joins` say which ends of the strands of the crossing each smoothing joins.
* Oriented coordinate balls.  The identity of `ℝ³` is one; a constant map is not; an oriented
  coordinate ball for an orientation is never one for the reversed orientation; there are none
  outside dimension three.
* Skein triples.  The three links are non-empty; in a Hausdorff manifold their numbers of
  components are `(k, k - 1, k - 1)`, `(k, k + 1, k)` or `(k, k, k + 1)`, so no link forms a skein
  triple with itself and the two smoothings are not both isotopic to the first link.  The
  coordinate ball of a skein triple is not one for the reversed orientation.  The
  convention read off in the manifold (`isSkeinTriple_joins`): in a suitable oriented coordinate
  ball the first link is the two rectangles of the standard crossing, the `0`-smoothing joins the
  end `(-3, 0, 0)` of the upper band to the end `(0, 3, 0)` of the lower band, and the
  `∞`-smoothing joins the end `(3, 0, 0)` to it.  Two real skein triples of `ℝ³`: the Hopf link
  drawn on a torus of revolution and its two smoothings, a crossing between two components; and
  a framed knot crossing itself once, whose smoothings are trivial.  The Hopf triple in its
  coordinate ball, point by point (`exists_isSkeinTriple_points_euclidean`): which images of
  points of the standard pictures lie on which of the three links.
* The framing relation.  If the `0`-smoothing of a skein triple is two unlinked trivial framed
  knots and its `∞`-smoothing a trivial framed knot `O`, then `[L₊] = -A³ [O]`; with the roles of
  the smoothings exchanged, `[L₊] = -A⁻³ [O]`.  On explicit framed knots of `ℝ³`
  (`exists_mk_twistedRibbon_euclidean`): the thin ribbon along the circle of radius `2` whose
  direction makes one positive full turn about the circle has the class `-A³ [O]`, where `O` is
  the standard flat annulus, and its mirror image has the class `-A⁻³ [O]`.  In general
  (`mk_framingTwist`): in every oriented Hausdorff 3-manifold one positive twist of the framing
  of a framed link multiplies its class by `-A³`.
* Trivial components.  The image of the standard flat annulus under an oriented coordinate ball
  is a framed link, the union of the empty link with a trivial framed knot; a trivial component
  raises the number of components by one.  In `ℝ³` the standard flat annulus itself is a framed
  link, through a point of its core circle and not through the origin, of class
  `-(A² + A⁻²) [∅]` (`exists_mk_standardAnnulus_euclidean`).  A Hopf link is not the union of one
  of its components with a trivial framed knot (`not_isTrivialUnion_annulusWithRing`).
* The module.  The relations hold for the classes of framed links, which span the module; a
  formal combination of framed links represents the same combination of their classes
  (`mkQ_combination_euclidean`); the module is universal for these relations; the trivial framed
  knot has the class `-(A² + A⁻²) [∅]`; for `A³ = -1` a linear form takes the value
  `(A + A⁻¹) ^ k` on links with `k` components, so the submodule of relations is proper; over
  Laurent polynomials the empty link is not zero and links with different numbers of components
  have different classes; for `A⁴ = -1` a linear form picks out the empty link.
* The skein modules of `ℝ³` and of the 3-sphere.  For every commutative ring and every unit `A`
  they are free of rank one on the class of the empty link (`exists_linearEquiv_euclidean`,
  `exists_linearEquiv_sphere`): a linear equivalence with the ring of scalars sends the class of
  the empty link to `1`.  Some smooth injective orientation-preserving map of `ℝ³` into the
  3-sphere induces a bijection of skein modules (`exists_bijective_linearMap_sphere`).
* Reversing the orientation exchanges the two smoothings of a skein triple, so the submodule of
  relations and the module for the reversed orientation at `A` are those for the orientation at
  `A⁻¹`.
* Skein triples of `ℝ³`.  The orientation decides which smoothing is which
  (`not_isSkeinTriple_neg_euclidean`): a skein triple for the standard orientation is not one for
  the reversed orientation, nor with its two smoothings exchanged.  Where both strands of the
  crossing lie on the same annulus of `L₊`, the same side of the annulus is up on both
  (`isSkeinTriple_same_side_up`).  A finger which a ring sends from its side over another ring is
  no strand of a crossing (`exists_not_isSkeinTriple_finger`).  The module tells `A` from `A⁻¹`
  (`mk_ne_of_isSkeinTriple_euclidean`): at a primitive twelfth root of unity the two smoothings
  of every skein triple have different classes and `[L₊] ≠ A⁻¹ [L₀] + A [L∞]`.
* The submodule of relations.  It is zero outside dimension three, where the module is free on
  the isotopy classes; it is not zero as soon as there is a skein triple, in particular in `ℝ³`;
  for `A³ = -1` it is not everything.  A linear map on the free module vanishes on it exactly
  when its values on the generators satisfy the two relations (`skeinSubmodule_le_ker_iff`).  In
  `ℝ³` it is a complement of the line spanned by the generator of the empty link
  (`isCompl_skeinSubmodule_euclidean`), and the generator of the trivial framed knot minus `c`
  times that of the empty link lies in it exactly for `c = -(A² + A⁻²)`.
* Embeddings, disjoint unions, change of coefficients.  A smooth injective orientation-preserving
  map sends skein triples to skein triples, carries the submodule of relations into the
  submodule of relations, and induces exactly one linear map of skein modules
  sending the class of every framed link to the class of its image; the skein module of a
  disjoint union is the tensor product of the skein modules of the two manifolds; for a
  homomorphism of commutative rings `R → R'` the skein module over `R'` is the skein module over
  `R` tensored with `R'`.
-/

namespace Skein.ModuleSanity

open scoped Manifold ContDiff
open Set

noncomputable section

/-! ### Abbreviations

Short names for the space `ℝ³`, its framed links, and the points, sets and conditions which recur
in the tests, so that every test is printed in full. -/

/-- The space `ℝ³` of the tests, `EuclideanSpace ℝ (Fin 3)`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The framed links of `ℝ³`. -/
abbrev Link3 : Type := FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))

/-- The point `(0, 0, 1)`, the middle of the upper strand of the standard crossing. -/
abbrev upperMid : E3 := !₂[0, 0, 1]

/-- The point `(0, 0, -1)`, the middle of the lower strand of the standard crossing. -/
abbrev lowerMid : E3 := !₂[0, 0, -1]

/-- The point `(0, 1, 1)` beside the upper strand of the standard crossing. -/
abbrev besideUpper : E3 := !₂[0, 1, 1]

/-- The point `(-3, 0, 0)`, an end of the upper strand of the standard crossing. -/
abbrev westEnd : E3 := !₂[-3, 0, 0]

/-- The point `(3, 0, 0)`, the other end of the upper strand of the standard crossing. -/
abbrev eastEnd : E3 := !₂[3, 0, 0]

/-- The rectangle `[-3, 3] × [-1, 1]` of parameters of the two bands of the standard crossing. -/
abbrev stripDomain : Set (ℝ × ℝ) := Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1

/-- The end `(-3, 0, 0)` of the upper band of the standard crossing, the point
`overStrip (-3, 0)`. -/
abbrev overWest : E3 := overStrip (-3, 0)

/-- The end `(3, 0, 0)` of the upper band of the standard crossing, the point
`overStrip (3, 0)`. -/
abbrev overEast : E3 := overStrip (3, 0)

/-- The end `(0, 3, 0)` of the lower band of the standard crossing, the point
`underStrip (3, 0)`. -/
abbrev underNorth : E3 := underStrip (3, 0)

/-- Inside the image of the standard ball under `φ` the set `L` is the image of the picture
`S`. -/
abbrev ShowsInBall {M : Type*} (L : Set M) (φ : E3 → M) (S : Set E3) : Prop :=
  L ∩ φ '' standardBall = φ '' (S ∩ standardBall)

/-- Outside the image of the standard ball under `φ` the sets `L` and `L'` are the same. -/
abbrev AgreeOutsideBall {M : Type*} (L L' : Set M) (φ : E3 → M) : Prop :=
  L \ φ '' standardBall = L' \ φ '' standardBall

/-- The band `β`, run from the parameter `t₀` at the speed `c` and turned over by the sign `e`,
is the strip `S` of the standard ball seen through `φ`: `β (t₀ + c t, e s) = φ (S (t, s))` for
`|t| ≤ 3` and `|s| ≤ 1`. -/
abbrev RunsAlong (β : ℝ × ℝ → E3) (t₀ c e : ℝ) (φ : E3 → E3) (S : ℝ × ℝ → E3) : Prop :=
  ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, β (t₀ + c * t, e * s) = φ (S (t, s))

/-- The set of the points `(2 cos θ, 2 sin θ, 0) + a • (σ (cos θ cos θ), σ (cos θ sin θ), sin θ)`
with `|a| ≤ w`: a ribbon of half-width `w` along the circle of radius `2` in the plane `z = 0`.
For `σ c = -c` its direction is the field `-cos θ • e_ρ + sin θ • e_z`, with
`e_ρ = (cos θ, sin θ, 0)`, which makes one positive full turn about the circle while the circle
is run through once; for `σ c = c` it is the field `cos θ • e_ρ + sin θ • e_z`, which turns the
other way. -/
abbrev twistedRibbon (σ : ℝ → ℝ) (w : ℝ) : Set E3 :=
  {x | ∃ θ a : ℝ, |a| ≤ w ∧
    (!₂[2 * Real.cos θ, 2 * Real.sin θ, 0] : EuclideanSpace ℝ (Fin 3)) +
      a • (!₂[σ (Real.cos θ * Real.cos θ), σ (Real.cos θ * Real.sin θ), Real.sin θ] :
        EuclideanSpace ℝ (Fin 3)) = x}

/-! ### The standard crossing -/

/-- The upper strand of the standard crossing passes through the point `(0, 0, 1)` above the
origin. -/
theorem top_mem_crossingTangle :
    (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ∈ crossingTangle := by
  refine Or.inl ⟨?_, ?_⟩
  · simp
  · simp [hill_zero]

/-- The lower strand of the standard crossing passes through the point `(0, 0, -1)` below the
origin. -/
theorem bottom_mem_crossingTangle :
    (!₂[0, 0, -1] : EuclideanSpace ℝ (Fin 3)) ∈ crossingTangle := by
  refine Or.inr ⟨?_, ?_⟩
  · simp
  · simp [hill_zero]

/-- The two strands of the standard crossing do not meet: the origin is not on it. -/
theorem zero_notMem_crossingTangle : (0 : EuclideanSpace ℝ (Fin 3)) ∉ crossingTangle := by
  rintro (⟨-, h⟩ | ⟨-, h⟩)
  · simp [hill_zero] at h
  · simp [hill_zero] at h

/-- The point `(0, 1, 1)` is not on the standard crossing: the upper strand has half-width
`1/4`. -/
theorem side_notMem_crossingTangle :
    (!₂[0, 1, 1] : EuclideanSpace ℝ (Fin 3)) ∉ crossingTangle := by
  rintro (⟨h, -⟩ | ⟨-, h⟩)
  · norm_num at h
  · have h1 : hill 1 = 0 := hill_eq_zero (by norm_num)
    simp [h1] at h

/-- Inside the standard ball the standard crossing consists of its upper band and its lower
band, each a rectangle. -/
theorem crossingTangle_inter_ball :
    crossingTangle ∩ standardBall =
      overStrip '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
        underStrip '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) :=
  crossingTangle_inter_standardBall

/-- The strand of the standard crossing along the first axis passes over the strand along the
second axis: a point of the lower band whose second coordinate is that of a point of the upper
band, in particular a point straight below or above it, is strictly lower. -/
theorem underStrip_lt_overStrip {p q : ℝ × ℝ} (hp : p.2 ∈ Icc (-1 : ℝ) 1)
    (h : overStrip p 1 = underStrip q 1) : underStrip q 2 < overStrip p 2 := by
  simp only [overStrip_apply_one, underStrip_apply_one, overStrip_apply_two,
    underStrip_apply_two] at h ⊢
  have hq : q.1 * q.1 < 1 := by
    rw [← h]
    nlinarith [hp.1, hp.2]
  linarith [hill_pos hq, hill_nonneg p.1]

/-! ### The two smoothings -/

/-- The origin is not on the `0`-smoothing: its two bands pass on either side of it. -/
theorem zero_notMem_zeroSmoothing : (0 : EuclideanSpace ℝ (Fin 3)) ∉ zeroSmoothing := by
  rintro ⟨-, h⟩
  have h1 : smoothAbs 0 = 1 := by simp [smoothAbs, Real.smoothTransition.one_of_one_le]
  simp [h1] at h
  norm_num at h

/-- The point `(-3, 0, 0)`, the middle of an end of the upper strand of the crossing, is on the
`0`-smoothing. -/
theorem west_mem_zeroSmoothing :
    (!₂[-3, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ zeroSmoothing := by
  have h1 : smoothAbs (-3) = 3 := by
    rw [smoothAbs_eq_abs (by norm_num)]
    norm_num
  refine ⟨by simp, ?_⟩
  simp [h1]

/-- The origin is not on the `∞`-smoothing: its two bands pass on either side of it. -/
theorem zero_notMem_inftySmoothing : (0 : EuclideanSpace ℝ (Fin 3)) ∉ inftySmoothing := by
  rintro ⟨-, h⟩
  have h1 : smoothAbs 0 = 1 := by simp [smoothAbs, Real.smoothTransition.one_of_one_le]
  simp [h1] at h
  norm_num at h

/-- The point `(3, 0, 0)`, the middle of an end of the upper strand of the crossing, is on the
`∞`-smoothing. -/
theorem east_mem_inftySmoothing :
    (!₂[3, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ inftySmoothing := by
  have h1 : smoothAbs (-3) = 3 := by
    rw [smoothAbs_eq_abs (by norm_num)]
    norm_num
  refine ⟨by simp, ?_⟩
  simp [h1]

/-- Inside the standard ball, the `0`-smoothing joins the end `x = -3` of the upper strand of
the crossing to the end `y = 3` of the lower strand, and the end `x = 3` to the end `y = -3`: the
middles of these ends lie in the same connected component, and the two ends of the upper strand
lie in different components. -/
theorem zeroSmoothing_joins :
    connectedComponentIn (zeroSmoothing ∩ standardBall) !₂[-3, 0, 0] =
        connectedComponentIn (zeroSmoothing ∩ standardBall) !₂[0, 3, 0] ∧
      connectedComponentIn (zeroSmoothing ∩ standardBall) !₂[3, 0, 0] =
        connectedComponentIn (zeroSmoothing ∩ standardBall) !₂[0, -3, 0] ∧
      connectedComponentIn (zeroSmoothing ∩ standardBall) !₂[-3, 0, 0] ≠
        connectedComponentIn (zeroSmoothing ∩ standardBall) !₂[3, 0, 0] := by
  have one : |(1 : ℝ)| = 1 := abs_one
  have mone : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  have a1 : (!₂[-3, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ smoothingArc (-1) 1 := by
    have h := fst_axis_mem_smoothingArc mone one
    norm_num at h
    exact h
  have a2 : (!₂[0, 3, 0] : EuclideanSpace ℝ (Fin 3)) ∈ smoothingArc (-1) 1 := by
    have h := snd_axis_mem_smoothingArc mone one
    norm_num at h
    exact h
  have b1 : (!₂[3, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ smoothingArc 1 (-1) := by
    have h := fst_axis_mem_smoothingArc one mone
    norm_num at h
    exact h
  have b2 : (!₂[0, -3, 0] : EuclideanSpace ℝ (Fin 3)) ∈ smoothingArc 1 (-1) := by
    have h := snd_axis_mem_smoothingArc one mone
    norm_num at h
    exact h
  have ea : ∀ x ∈ smoothingArc (-1) 1,
      connectedComponentIn (smoothingArc (-1) 1 ∪ smoothingArc 1 (-1)) x = smoothingArc (-1) 1 :=
    fun x hx => connectedComponentIn_smoothingArc mone one (by norm_num) rfl hx
  have eb : ∀ x ∈ smoothingArc 1 (-1),
      connectedComponentIn (smoothingArc (-1) 1 ∪ smoothingArc 1 (-1)) x = smoothingArc 1 (-1) := by
    intro x hx
    rw [union_comm]
    exact connectedComponentIn_smoothingArc one mone rfl (by norm_num) hx
  rw [zeroSmoothing_inter_standardBall, ea _ a1, ea _ a2, eb _ b1, eb _ b2]
  refine ⟨rfl, rfl, fun h => ?_⟩
  have hd := disjoint_smoothingArc (-1) 1
  rw [neg_neg] at hd
  exact Set.disjoint_left.mp hd a1 (h ▸ a1)

/-- Inside the standard ball, the `∞`-smoothing joins the end `x = 3` of the upper strand of the
crossing to the end `y = 3` of the lower strand, and the end `x = -3` to the end `y = -3`: the
middles of these ends lie in the same connected component, and the two ends of the upper strand
lie in different components. -/
theorem inftySmoothing_joins :
    connectedComponentIn (inftySmoothing ∩ standardBall) !₂[3, 0, 0] =
        connectedComponentIn (inftySmoothing ∩ standardBall) !₂[0, 3, 0] ∧
      connectedComponentIn (inftySmoothing ∩ standardBall) !₂[-3, 0, 0] =
        connectedComponentIn (inftySmoothing ∩ standardBall) !₂[0, -3, 0] ∧
      connectedComponentIn (inftySmoothing ∩ standardBall) !₂[3, 0, 0] ≠
        connectedComponentIn (inftySmoothing ∩ standardBall) !₂[-3, 0, 0] := by
  have one : |(1 : ℝ)| = 1 := abs_one
  have mone : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  have a1 : (!₂[3, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ smoothingArc 1 1 := by
    have h := fst_axis_mem_smoothingArc one one
    norm_num at h
    exact h
  have a2 : (!₂[0, 3, 0] : EuclideanSpace ℝ (Fin 3)) ∈ smoothingArc 1 1 := by
    have h := snd_axis_mem_smoothingArc one one
    norm_num at h
    exact h
  have b1 : (!₂[-3, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ smoothingArc (-1) (-1) := by
    have h := fst_axis_mem_smoothingArc mone mone
    norm_num at h
    exact h
  have b2 : (!₂[0, -3, 0] : EuclideanSpace ℝ (Fin 3)) ∈ smoothingArc (-1) (-1) := by
    have h := snd_axis_mem_smoothingArc mone mone
    norm_num at h
    exact h
  have ea : ∀ x ∈ smoothingArc 1 1,
      connectedComponentIn (smoothingArc 1 1 ∪ smoothingArc (-1) (-1)) x = smoothingArc 1 1 :=
    fun x hx => connectedComponentIn_smoothingArc one one rfl rfl hx
  have eb : ∀ x ∈ smoothingArc (-1) (-1),
      connectedComponentIn (smoothingArc 1 1 ∪ smoothingArc (-1) (-1)) x =
        smoothingArc (-1) (-1) := by
    intro x hx
    rw [union_comm]
    exact connectedComponentIn_smoothingArc mone mone (by norm_num) (by norm_num) hx
  rw [inftySmoothing_inter_standardBall, ea _ a1, ea _ a2, eb _ b1, eb _ b2]
  refine ⟨rfl, rfl, fun h => ?_⟩
  exact Set.disjoint_left.mp (disjoint_smoothingArc 1 1) a1 (h ▸ a1)

/-- Inside the standard ball each smoothing consists of two disjoint pieces, each of them compact
and connected. -/
theorem smoothings_inter_ball :
    ∃ S₁ S₂ T₁ T₂ : Set (EuclideanSpace ℝ (Fin 3)),
      zeroSmoothing ∩ standardBall = S₁ ∪ S₂ ∧ inftySmoothing ∩ standardBall = T₁ ∪ T₂ ∧
      Disjoint S₁ S₂ ∧ Disjoint T₁ T₂ ∧
      (IsCompact S₁ ∧ IsConnected S₁) ∧ (IsCompact S₂ ∧ IsConnected S₂) ∧
      (IsCompact T₁ ∧ IsConnected T₁) ∧ (IsCompact T₂ ∧ IsConnected T₂) := by
  have one : |(1 : ℝ)| = 1 := abs_one
  have mone : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  have hd := disjoint_smoothingArc (-1) 1
  rw [neg_neg] at hd
  exact ⟨_, _, _, _, zeroSmoothing_inter_standardBall, inftySmoothing_inter_standardBall, hd,
    disjoint_smoothingArc 1 1,
    ⟨isCompact_smoothingArc mone one, isConnected_smoothingArc mone one⟩,
    ⟨isCompact_smoothingArc one mone, isConnected_smoothingArc one mone⟩,
    ⟨isCompact_smoothingArc one one, isConnected_smoothingArc one one⟩,
    ⟨isCompact_smoothingArc mone mone, isConnected_smoothingArc mone mone⟩⟩

/-! ### The standard flat annulus and the standard ball -/

/-- The standard flat annulus has a hole: the origin is not on it. -/
theorem zero_notMem_standardAnnulus : (0 : EuclideanSpace ℝ (Fin 3)) ∉ standardAnnulus := by
  rintro ⟨-, h, -⟩
  norm_num at h

/-- The standard flat annulus contains the circle of radius `3/2` about the origin in the plane
`z = 0`. -/
theorem circle_mem_standardAnnulus (θ : ℝ) :
    (!₂[3 / 2 * Real.cos θ, 3 / 2 * Real.sin θ, 0] : EuclideanSpace ℝ (Fin 3)) ∈
      standardAnnulus := by
  have h := Real.cos_sq_add_sin_sq θ
  refine ⟨by simp, ?_, ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith

/-- The standard flat annulus is a compact connected subset of the standard ball. -/
theorem standardAnnulus_compact_connected :
    standardAnnulus ⊆ standardBall ∧ IsCompact standardAnnulus ∧ IsConnected standardAnnulus :=
  ⟨standardAnnulus_subset_standardBall, isCompact_standardAnnulus, isConnected_standardAnnulus⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-! ### Oriented coordinate balls -/

/-- The identity map is an oriented coordinate ball of `ℝ³` with its standard orientation. -/
theorem isOrientedBall_id_euclidean :
    IsOrientedBall (Manifold.Orientation.euclidean 3)
      (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :=
  isOrientedBall_id

/-- An oriented coordinate ball of an oriented manifold is not an oriented coordinate ball for the
reversed orientation: the orientation matters. -/
theorem not_isOrientedBall_neg {o : Manifold.Orientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M}
    (h : IsOrientedBall o φ) : ¬IsOrientedBall (-o) φ :=
  fun h' => (h.2.1 0).not_neg (h'.2.1 0)

/-- Oriented coordinate balls exist only in manifolds of dimension three. -/
theorem finrank_eq_three_of_isOrientedBall {o : Manifold.Orientation I M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} (h : IsOrientedBall o φ) : Module.finrank ℝ E = 3 := by
  obtain ⟨B, -, -⟩ := h.2.1 0
  have h1 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Module.finrank ℝ E := B.finrank_eq
  rw [← h1, finrank_euclideanSpace_fin]

/-- A constant map is not an oriented coordinate ball. -/
theorem not_isOrientedBall_const (o : Manifold.Orientation I M) (x : M) :
    ¬IsOrientedBall o fun _ : EuclideanSpace ℝ (Fin 3) => x := by
  intro h
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := fun k => by simp
  have h1 : (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := by
    intro k
    fin_cases k <;> simp
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) (h.2.2 h0 h1 rfl)
  simp at h2

/-- Smoothness and orientation do not suffice: the periodic torus chart, run twice as fast, is
smooth and preserves orientation, but wraps the standard cube around the torus, and so it is not
an oriented coordinate ball. -/
theorem not_forall_isOrientedBall_of_preserves :
    ¬∀ φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ φ →
        (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) φ →
          IsOrientedBall (Manifold.Orientation.euclidean 3) φ := by
  intro h
  have hd : ∀ p : EuclideanSpace ℝ (Fin 3),
      HasFDerivAt (fun q => TorusChart.torusChart ((2 : ℝ) • q))
        ((fderiv ℝ TorusChart.torusChart ((2 : ℝ) • p)).comp ((2 : ℝ) • ContinuousLinearMap.id ℝ _))
        p := fun p =>
    ((TorusChart.differentiableAt_torusChart ((2 : ℝ) • p)).hasFDerivAt).comp p
      ((hasFDerivAt_id p).const_smul (2 : ℝ))
  have hball := h (fun q => TorusChart.torusChart ((2 : ℝ) • q))
    (TorusChart.contDiff_torusChart.comp (contDiff_id.const_smul (2 : ℝ))).contMDiff
    (fun p => Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (by
      rw [(hd p).fderiv, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
        LinearMap.det_comp, ContinuousLinearMap.toLinearMap_smul,
        ContinuousLinearMap.coe_id,
        LinearMap.det_smul, LinearMap.det_id, mul_one]
      exact mul_pos (TorusChart.det_fderiv_torusChart_pos _) (by positivity)))
  have hmem : ∀ x : ℝ, |x| ≤ 3 → (!₂[x, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall :=
    fun x hx k => by fin_cases k <;> simp [hx]
  have he := hball.2.2 (hmem (-5 / 2) (by norm_num [abs_le])) (hmem (5 / 2) (by norm_num [abs_le]))
    (TorusChart.torusChart_eq_of_lattice (m := -1) (n := 0) (by norm_num) (by simp) (by simp))
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) he
  norm_num at h0

/-! ### Skein triples -/

/-- The three framed links of a skein triple are non-empty. -/
theorem isSkeinTriple_nonempty {o : Manifold.Orientation I M} {Lp L0 Li : FramedLink I M}
    (h : IsSkeinTriple o Lp L0 Li) :
    (Lp : Set M).Nonempty ∧ (L0 : Set M).Nonempty ∧ (Li : Set M).Nonempty :=
  h.nonempty

/-- The empty link is not the first link of a skein triple. -/
theorem not_isSkeinTriple_empty [T2Space M] (o : Manifold.Orientation I M) (L0 Li : FramedLink I M)
    :
    ¬IsSkeinTriple o ∅ L0 Li := by
  intro h
  simpa using h.nonempty.1

/-- Skein triples exist only in manifolds of dimension three. -/
theorem finrank_eq_three_of_isSkeinTriple {o : Manifold.Orientation I M}
    {Lp L0 Li : FramedLink I M} (h : IsSkeinTriple o Lp L0 Li) : Module.finrank ℝ E = 3 := by
  obtain ⟨φ, hφ, -⟩ := h
  exact finrank_eq_three_of_isOrientedBall hφ

/-- Smoothing a crossing changes the number of components as it must.  In a Hausdorff manifold,
if `L₊` has `k` components then either both smoothings have `k - 1` (the crossing is between two
components, which both smoothings merge), or one smoothing has `k + 1` components and the other
`k` (the crossing is of one component with itself). -/
theorem isSkeinTriple_card_connectedComponents [T2Space M] {o : Manifold.Orientation I M}
    {Lp L0 Li : FramedLink I M} (h : IsSkeinTriple o Lp L0 Li) :
    (Nat.card (ConnectedComponents (L0 : Set M)) + 1 =
          Nat.card (ConnectedComponents (Lp : Set M)) ∧
        Nat.card (ConnectedComponents (Li : Set M)) + 1 =
          Nat.card (ConnectedComponents (Lp : Set M))) ∨
      (Nat.card (ConnectedComponents (L0 : Set M)) =
          Nat.card (ConnectedComponents (Lp : Set M)) + 1 ∧
        Nat.card (ConnectedComponents (Li : Set M)) =
          Nat.card (ConnectedComponents (Lp : Set M))) ∨
      (Nat.card (ConnectedComponents (L0 : Set M)) =
          Nat.card (ConnectedComponents (Lp : Set M)) ∧
        Nat.card (ConnectedComponents (Li : Set M)) =
          Nat.card (ConnectedComponents (Lp : Set M)) + 1) :=
  h.numComponents_cases

/-- In a Hausdorff manifold no framed link forms a skein triple with itself. -/
theorem not_isSkeinTriple_self [T2Space M] (o : Manifold.Orientation I M) (L : FramedLink I M) :
    ¬IsSkeinTriple o L L L := by
  intro h
  rcases h.numComponents_cases with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨-, hi⟩ <;> omega

/-- In a Hausdorff manifold the two smoothings of a skein triple are not both isotopic to its
first link. -/
theorem not_isotopic_of_isSkeinTriple [T2Space M] {o : Manifold.Orientation I M}
    {Lp L0 Li : FramedLink I M} (h : IsSkeinTriple o Lp L0 Li) :
    ¬(L0.IsotopicB Lp ∧ Li.IsotopicB Lp) := by
  rintro ⟨h0, hi⟩
  have e0 := h0.numComponents_eq
  have ei := hi.numComponents_eq
  rcases h.numComponents_cases with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨-, hi⟩ <;> omega

/-- The convention of a skein triple, read off in the manifold.  For every skein triple in a
Hausdorff manifold there is an oriented coordinate ball `φ` such that inside the image of the
standard ball `L₊` is the image of the two rectangles of the standard crossing, the band along
the first axis passing above the band along the second; `L₀` joins the end `(-3, 0, 0)` of the
upper band, the point `overStrip (-3, 0)`, to the end `(0, 3, 0)` of the lower band, the point
`underStrip (3, 0)`, and not to the other end `(3, 0, 0)` of the upper band; and `L∞` joins the
end `(3, 0, 0)` of the upper band to the end `(0, 3, 0)` of the lower band and not to the other
end `(-3, 0, 0)` of the upper band. -/
theorem isSkeinTriple_joins [T2Space M] {o : Manifold.Orientation I M}
    {Lp L0 Li : FramedLink I M} (h : IsSkeinTriple o Lp L0 Li) :
    ∃ φ : E3 → M, IsOrientedBall o φ ∧
      (Lp : Set M) ∩ φ '' standardBall =
        φ '' (overStrip '' stripDomain ∪ underStrip '' stripDomain) ∧
      φ underNorth ∈ connectedComponentIn ((L0 : Set M) ∩ φ '' standardBall) (φ overWest) ∧
      φ overEast ∉ connectedComponentIn ((L0 : Set M) ∩ φ '' standardBall) (φ overWest) ∧
      φ underNorth ∈ connectedComponentIn ((Li : Set M) ∩ φ '' standardBall) (φ overEast) ∧
      φ overWest ∉ connectedComponentIn ((Li : Set M) ∩ φ '' standardBall) (φ overEast) := by
  show ∃ φ : EuclideanSpace ℝ (Fin 3) → M, IsOrientedBall o φ ∧
      (Lp : Set M) ∩ φ '' standardBall =
        φ '' (overStrip '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
          underStrip '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) ∧
      φ (underStrip (3, 0)) ∈
        connectedComponentIn ((L0 : Set M) ∩ φ '' standardBall) (φ (overStrip (-3, 0))) ∧
      φ (overStrip (3, 0)) ∉
        connectedComponentIn ((L0 : Set M) ∩ φ '' standardBall) (φ (overStrip (-3, 0))) ∧
      φ (underStrip (3, 0)) ∈
        connectedComponentIn ((Li : Set M) ∩ φ '' standardBall) (φ (overStrip (3, 0))) ∧
      φ (overStrip (-3, 0)) ∉
        connectedComponentIn ((Li : Set M) ∩ φ '' standardBall) (φ (overStrip (3, 0)))
  obtain ⟨φ, hφ, -, hp, h0, hi, -, -⟩ := h
  have hφc : Continuous φ := hφ.1.continuous
  have one : |(1 : ℝ)| = 1 := abs_one
  have mone : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  -- in the union of the images of the two bands of a smoothing, the component of a point of one
  -- band is that band
  have key : ∀ {α β α' β' : ℝ}, |α| = 1 → |β| = 1 → α' = -α → β' = -β →
      ∀ {x : EuclideanSpace ℝ (Fin 3)}, x ∈ smoothingArc α β →
        connectedComponentIn (φ '' smoothingArc α β ∪ φ '' smoothingArc α' β') (φ x) =
          φ '' smoothingArc α β := by
    intro α β α' β' hα hβ hα' hβ' x hx
    subst hα' hβ'
    have hclA := isClosed_image_smoothingArc hφc hα hβ
    have hclB := isClosed_image_smoothingArc hφc (α := -α) (β := -β) (by rwa [abs_neg])
      (by rwa [abs_neg])
    have hd := disjoint_image_smoothingArc hφ.2.2 α β
    have hxA : φ x ∈ φ '' smoothingArc α β := ⟨x, hx, rfl⟩
    apply Subset.antisymm
    · have hpre := isPreconnected_connectedComponentIn
        (F := φ '' smoothingArc α β ∪ φ '' smoothingArc (-α) (-β)) (x := φ x)
      have hsub := connectedComponentIn_subset
        (φ '' smoothingArc α β ∪ φ '' smoothingArc (-α) (-β)) (φ x)
      rcases isPreconnected_iff_subset_of_disjoint_closed.mp hpre _ _ hclA hclB hsub
        (by rw [hd.inter_eq, inter_empty]) with h | h
      · exact h
      · exact absurd (h (mem_connectedComponentIn (Or.inl hxA))) (Set.disjoint_left.mp hd hxA)
    · exact (isConnected_image_smoothingArc hφc hα hβ).isPreconnected.subset_connectedComponentIn
        hxA subset_union_left
  have w0 : (!₂[-3, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ smoothingArc (-1) 1 := by
    have h := fst_axis_mem_smoothingArc mone one
    norm_num at h
    exact h
  have n0 : (!₂[0, 3, 0] : EuclideanSpace ℝ (Fin 3)) ∈ smoothingArc (-1) 1 := by
    have h := snd_axis_mem_smoothingArc mone one
    norm_num at h
    exact h
  have e0 : (!₂[3, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ smoothingArc 1 (-1) := by
    have h := fst_axis_mem_smoothingArc one mone
    norm_num at h
    exact h
  have ei : (!₂[3, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ smoothingArc 1 1 := by
    have h := fst_axis_mem_smoothingArc one one
    norm_num at h
    exact h
  have ni : (!₂[0, 3, 0] : EuclideanSpace ℝ (Fin 3)) ∈ smoothingArc 1 1 := by
    have h := snd_axis_mem_smoothingArc one one
    norm_num at h
    exact h
  have wi : (!₂[-3, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ smoothingArc (-1) (-1) := by
    have h := fst_axis_mem_smoothingArc mone mone
    norm_num at h
    exact h
  have ow : overStrip (-3, 0) = (!₂[-3, 0, 0] : EuclideanSpace ℝ (Fin 3)) := by
    simp [overStrip, hill_eq_zero (x := -3) (by norm_num)]
  have oe : overStrip (3, 0) = (!₂[3, 0, 0] : EuclideanSpace ℝ (Fin 3)) := by
    simp [overStrip, hill_eq_zero (x := 3) (by norm_num)]
  have un : underStrip (3, 0) = (!₂[0, 3, 0] : EuclideanSpace ℝ (Fin 3)) := by
    simp [underStrip, hill_eq_zero (x := 3) (by norm_num)]
  refine ⟨φ, hφ, by rw [hp, crossingTangle_inter_standardBall], ?_, ?_, ?_, ?_⟩
  · rw [ow, un, h0, zeroSmoothing_inter_standardBall, image_union,
      key mone one (by norm_num) rfl w0]
    exact ⟨_, n0, rfl⟩
  · rw [ow, oe, h0, zeroSmoothing_inter_standardBall, image_union,
      key mone one (by norm_num) rfl w0]
    intro hmem
    have hd := disjoint_image_smoothingArc hφ.2.2 (-1) 1
    rw [neg_neg] at hd
    exact Set.disjoint_left.mp hd hmem ⟨_, e0, rfl⟩
  · rw [oe, un, hi, inftySmoothing_inter_standardBall, image_union, key one one rfl rfl ei]
    exact ⟨_, ni, rfl⟩
  · rw [ow, oe, hi, inftySmoothing_inter_standardBall, image_union, key one one rfl rfl ei]
    intro hmem
    exact Set.disjoint_left.mp (disjoint_image_smoothingArc hφ.2.2 1 1) hmem ⟨_, wi, rfl⟩

/-- The coordinate ball of a skein triple is oriented: a skein triple is seen in an oriented
coordinate ball of the manifold, and this ball is not an oriented coordinate ball for the
reversed orientation. -/
theorem isSkeinTriple_oriented {o : Manifold.Orientation I M} {Lp L0 Li : FramedLink I M}
    (h : IsSkeinTriple o Lp L0 Li) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → M, IsOrientedBall o φ ∧ ¬IsOrientedBall (-o) φ ∧
      (Lp : Set M) ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall) := by
  obtain ⟨φ, hφ, -, hp, -⟩ := h
  exact ⟨φ, hφ, not_isOrientedBall_neg hφ, hp⟩

/-! ### A skein triple in `ℝ³`: the Hopf link and its two smoothings -/

section Hopf

open Skein.HopfTriple Skein.TorusChart

/-- The Hopf link drawn on a torus of revolution in `ℝ³`, a band around a meridian crossing a
band around the outer equator, forms a skein triple with the two framed knots obtained by
smoothing the crossing: the coordinate ball is a chart of a thickened torus, in which the
meridian band is the upper band of the standard crossing and the equator band the lower one. -/
theorem isSkeinTriple_hopf :
    IsSkeinTriple (Manifold.Orientation.euclidean 3) plusLink zeroLink inftyLink :=
  ⟨torusChart, ⟨contMDiff_torusChart, preserves_torusChart, injOn_torusChart⟩,
    ⟨2, plusBands, isBandFamily_plusBands, rfl,
      ⟨0, 0, 1 / 10, 1, by norm_num, by norm_num, fun t ht s _ => by
        rw [zero_add, one_mul, one_div_mul_eq_div]
        exact plusBands_zero_apply (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) s⟩,
      ⟨1, 0, 1 / 10, 1, by norm_num, by norm_num, fun t ht s _ => by
        rw [zero_add, one_mul, one_div_mul_eq_div]
        exact plusBands_one_apply (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) s⟩⟩,
    bandSet_plusBands_inter, bandSet_zeroBands_inter, bandSet_inftyBands_inter,
    bandSet_plusBands_diff_eq_zeroBands, bandSet_plusBands_diff_eq_inftyBands⟩

/-- Skein triples exist: in `ℝ³` there is a skein triple whose first link has two components
and whose two smoothings are framed knots, a crossing between two different components. -/
theorem exists_isSkeinTriple_euclidean :
    ∃ Lp L0 Li : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      IsSkeinTriple (Manifold.Orientation.euclidean 3) Lp L0 Li ∧
        Nat.card (ConnectedComponents (Lp : Set (EuclideanSpace ℝ (Fin 3)))) = 2 ∧
        Nat.card (ConnectedComponents (L0 : Set (EuclideanSpace ℝ (Fin 3)))) = 1 ∧
        Nat.card (ConnectedComponents (Li : Set (EuclideanSpace ℝ (Fin 3)))) = 1 :=
  ⟨plusLink, zeroLink, inftyLink, isSkeinTriple_hopf,
    FramedLink.numComponents_eq isBandFamily_plusBands rfl,
    FramedLink.numComponents_eq isBandFamily_zeroBands rfl,
    FramedLink.numComponents_eq isBandFamily_inftyBands rfl⟩

/-- A skein triple of `ℝ³` seen in an oriented coordinate ball `φ` presenting it: the Hopf link
and its two smoothings, in the chart of the thickened torus.  The first link passes through the
images of the points `(0, 0, 1)` and `(0, 0, -1)`, the middles of the upper and of the lower
strand of the crossing, but neither through the image of the origin between them nor through the
image of the point `(0, 1, 1)` beside the upper strand.  Neither smoothing passes through the
image of the origin, and the `0`-smoothing, which lies flat, does not pass through the image of
`(0, 0, 1)`; the `0`-smoothing passes through the image of the end `(-3, 0, 0)` of the upper
strand and the `∞`-smoothing through the image of its other end `(3, 0, 0)`. -/
theorem exists_isSkeinTriple_points_euclidean :
    ∃ (Lp L0 Li : Link3) (φ : E3 → E3),
      IsSkeinTriple (Manifold.Orientation.euclidean 3) Lp L0 Li ∧
      IsOrientedBall (Manifold.Orientation.euclidean 3) φ ∧
      ShowsInBall (Lp : Set E3) φ crossingTangle ∧
      ShowsInBall (L0 : Set E3) φ zeroSmoothing ∧
      ShowsInBall (Li : Set E3) φ inftySmoothing ∧
      φ upperMid ∈ Lp ∧ φ lowerMid ∈ Lp ∧ φ 0 ∉ Lp ∧ φ besideUpper ∉ Lp ∧
      φ upperMid ∉ L0 ∧ φ 0 ∉ L0 ∧ φ westEnd ∈ L0 ∧
      φ 0 ∉ Li ∧ φ eastEnd ∈ Li := by
  have hφ : IsOrientedBall (Manifold.Orientation.euclidean 3) torusChart :=
    ⟨contMDiff_torusChart, preserves_torusChart, injOn_torusChart⟩
  have hp : (plusLink : Set (EuclideanSpace ℝ (Fin 3))) ∩ torusChart '' standardBall =
      torusChart '' (crossingTangle ∩ standardBall) := bandSet_plusBands_inter
  have h0 : (zeroLink : Set (EuclideanSpace ℝ (Fin 3))) ∩ torusChart '' standardBall =
      torusChart '' (zeroSmoothing ∩ standardBall) := bandSet_zeroBands_inter
  have hi : (inftyLink : Set (EuclideanSpace ℝ (Fin 3))) ∩ torusChart '' standardBall =
      torusChart '' (inftySmoothing ∩ standardBall) := bandSet_inftyBands_inter
  -- the image of a point of the ball lies on a link exactly when the point lies on its picture
  have key : ∀ {L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
      {S : Set (EuclideanSpace ℝ (Fin 3))},
      (L : Set (EuclideanSpace ℝ (Fin 3))) ∩ torusChart '' standardBall =
        torusChart '' (S ∩ standardBall) →
      ∀ p ∈ standardBall, (torusChart p ∈ L ↔ p ∈ S) := by
    intro L S h p hpB
    constructor
    · intro hpL
      have hmem : torusChart p ∈
          (L : Set (EuclideanSpace ℝ (Fin 3))) ∩ torusChart '' standardBall :=
        ⟨hpL, p, hpB, rfl⟩
      rw [h] at hmem
      obtain ⟨q, ⟨hqS, hqB⟩, hq⟩ := hmem
      rwa [← hφ.2.2 hqB hpB hq]
    · intro hpS
      have hmem : torusChart p ∈ torusChart '' (S ∩ standardBall) := ⟨p, ⟨hpS, hpB⟩, rfl⟩
      rw [← h] at hmem
      exact hmem.1
  have b0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := fun k => by simp
  have bmem : ∀ x y z : ℝ, |x| ≤ 3 → |y| ≤ 3 → |z| ≤ 3 →
      (!₂[x, y, z] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := by
    intro x y z hx hy hz k
    fin_cases k <;> simpa
  have btop : (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall :=
    bmem _ _ _ (by norm_num) (by norm_num) (by norm_num)
  have ztop : (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) ∉ zeroSmoothing := by
    rintro ⟨h, -⟩
    simp at h
  exact ⟨plusLink, zeroLink, inftyLink, torusChart, isSkeinTriple_hopf, hφ, hp, h0, hi,
    (key hp _ btop).2 top_mem_crossingTangle,
    (key hp _ (bmem _ _ _ (by norm_num) (by norm_num) (by norm_num))).2
      bottom_mem_crossingTangle,
    fun h => zero_notMem_crossingTangle ((key hp _ b0).1 h),
    fun h => side_notMem_crossingTangle
      ((key hp _ (bmem _ _ _ (by norm_num) (by norm_num) (by norm_num))).1 h),
    fun h => ztop ((key h0 _ btop).1 h),
    fun h => zero_notMem_zeroSmoothing ((key h0 _ b0).1 h),
    (key h0 _ (bmem _ _ _ (by norm_num) (by norm_num) (by norm_num))).2 west_mem_zeroSmoothing,
    fun h => zero_notMem_inftySmoothing ((key hi _ b0).1 h),
    (key hi _ (bmem _ _ _ (by norm_num) (by norm_num) (by norm_num))).2 east_mem_inftySmoothing⟩

/-- In the skein module of `ℝ³` the class of the Hopf link is `A` times the class of one of its
smoothings plus `A⁻¹` times the class of the other. -/
theorem mk_hopf (R : Type*) [CommRing R] (A : Rˣ) :
    SkeinModule.mk (Manifold.Orientation.euclidean 3) R A plusLink =
      (A : R) • SkeinModule.mk (Manifold.Orientation.euclidean 3) R A zeroLink +
        ((A⁻¹ : Rˣ) : R) • SkeinModule.mk (Manifold.Orientation.euclidean 3) R A inftyLink :=
  SkeinModule.mk_skeinTriple _ R A isSkeinTriple_hopf

/-- Over Laurent polynomials at `A = T`, the Hopf link and each of its two smoothings have
different classes in the skein module of `ℝ³`. -/
theorem mk_hopf_ne (A : (LaurentPolynomial ℤ)ˣ)
    (hA : (A : LaurentPolynomial ℤ) = LaurentPolynomial.T 1) :
    SkeinModule.mk (Manifold.Orientation.euclidean 3) (LaurentPolynomial ℤ) A plusLink ≠
        SkeinModule.mk (Manifold.Orientation.euclidean 3) (LaurentPolynomial ℤ) A zeroLink ∧
      SkeinModule.mk (Manifold.Orientation.euclidean 3) (LaurentPolynomial ℤ) A plusLink ≠
        SkeinModule.mk (Manifold.Orientation.euclidean 3) (LaurentPolynomial ℤ) A inftyLink := by
  have hp : plusLink.numComponentsB = 2 := FramedLink.numComponents_eq isBandFamily_plusBands rfl
  have h0 : zeroLink.numComponentsB = 1 := FramedLink.numComponents_eq isBandFamily_zeroBands rfl
  have hi : inftyLink.numComponentsB = 1 :=
    FramedLink.numComponents_eq isBandFamily_inftyBands rfl
  exact ⟨SkeinModule.mk_ne_mk_laurent _ A hA (by omega),
    SkeinModule.mk_ne_mk_laurent _ A hA (by omega)⟩

end Hopf

/-! ### A knot crossing itself, and the framing relation -/

section Kink

open Skein.Kink

/-- A crossing of a component with itself.  In `ℝ³` there is a skein triple whose first link is a
framed knot, whose `0`-smoothing has two components and is isotopic to a trivial framed knot
together with a second trivial framed knot, and whose `∞`-smoothing is isotopic to a trivial
framed knot. -/
theorem exists_isSkeinTriple_knot :
    ∃ K K0 Ki O O' O₂ : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      IsSkeinTriple (Manifold.Orientation.euclidean 3) K K0 Ki ∧
        Nat.card (ConnectedComponents (K : Set (EuclideanSpace ℝ (Fin 3)))) = 1 ∧
        Nat.card (ConnectedComponents (K0 : Set (EuclideanSpace ℝ (Fin 3)))) = 2 ∧
        Nat.card (ConnectedComponents (Ki : Set (EuclideanSpace ℝ (Fin 3)))) = 1 ∧
        IsTrivialUnion (Manifold.Orientation.euclidean 3) ∅ O ∧
        IsTrivialUnion (Manifold.Orientation.euclidean 3) ∅ O' ∧
        IsTrivialUnion (Manifold.Orientation.euclidean 3) O' O₂ ∧
        K0.IsotopicB O₂ ∧ Ki.IsotopicB O :=
  ⟨kink, kinkZero, kinkInfty, roundRing, bigAnnulus, twoAnnuli, isSkeinTriple_kink,
    FramedLink.numComponents_eq (isLatticeCover_cover.isBandFamily isBandFamilyMod_kinkBand)
      (bandSet_comp cover _).symm,
    FramedLink.numComponents_eq (isLatticeCover_cover.isBandFamily
      (isBandFamilyMod_zeroBands zeroWidth_pos zeroCentre_sep (u := 0) ⟨le_rfl, zero_le_one⟩))
      (bandSet_comp cover _).symm,
    FramedLink.numComponents_eq (isLatticeCover_cover.isBandFamily
      (isBandFamilyMod_ringBand (u := 0) ⟨le_rfl, zero_le_one⟩)) (bandSet_comp cover _).symm,
    isTrivialUnion_roundRing, isTrivialUnion_bigAnnulus, isTrivialUnion_twoAnnuli,
    isotopic_kinkZero, isotopic_kinkInfty⟩

variable (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ)

/-- The framing relation, a consequence of the two relations of the skein module.  If the
`0`-smoothing of a skein triple is isotopic to a trivial framed knot together with a second
trivial framed knot, and its `∞`-smoothing is isotopic to a trivial framed knot `O`, then
`[L₊] = -A³ [O]`. -/
theorem mk_eq_neg_pow_three_smul [T2Space M] {Lp L0 Li O O' O₂ : FramedLink I M}
    (h : IsSkeinTriple o Lp L0 Li) (hO : IsTrivialUnion o ∅ O) (hO' : IsTrivialUnion o ∅ O')
    (hO₂ : IsTrivialUnion o O' O₂) (h0 : L0.IsotopicB O₂) (hi : Li.IsotopicB O) :
    SkeinModule.mk o R A Lp = -((A : R) ^ 3 • SkeinModule.mk o R A O) := by
  have hA : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  rw [SkeinModule.mk_skeinTriple o R A h, SkeinModule.mk_eq_of_isotopic o R A h0,
    SkeinModule.mk_eq_of_isotopic o R A hi, SkeinModule.mk_trivialUnion o R A hO₂,
    SkeinModule.mk_trivialUnion o R A hO', SkeinModule.mk_trivialUnion o R A hO]
  simp only [smul_neg, neg_neg, smul_smul]
  rw [← sub_eq_add_neg, ← sub_smul]
  congr 1
  linear_combination
    (((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) * ((A⁻¹ : Rˣ) : R)) * hA

/-- The framing relation for the other twist.  If the `0`-smoothing of a skein triple is isotopic
to a trivial framed knot `O`, and its `∞`-smoothing is isotopic to a trivial framed knot together
with a second trivial framed knot, then `[L₊] = -A⁻³ [O]`. -/
theorem mk_eq_neg_inv_pow_three_smul [T2Space M] {Lp L0 Li O O' O₂ : FramedLink I M}
    (h : IsSkeinTriple o Lp L0 Li) (hO : IsTrivialUnion o ∅ O) (hO' : IsTrivialUnion o ∅ O')
    (hO₂ : IsTrivialUnion o O' O₂) (h0 : L0.IsotopicB O) (hi : Li.IsotopicB O₂) :
    SkeinModule.mk o R A Lp = -(((A⁻¹ : Rˣ) : R) ^ 3 • SkeinModule.mk o R A O) := by
  have hA : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  rw [SkeinModule.mk_skeinTriple o R A h, SkeinModule.mk_eq_of_isotopic o R A h0,
    SkeinModule.mk_eq_of_isotopic o R A hi, SkeinModule.mk_trivialUnion o R A hO₂,
    SkeinModule.mk_trivialUnion o R A hO', SkeinModule.mk_trivialUnion o R A hO]
  simp only [smul_neg, neg_neg, smul_smul]
  rw [neg_add_eq_sub, ← sub_smul]
  congr 1
  linear_combination
    (((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) * (A : R)) * hA

/-- The framing relation on a real knot.  In `ℝ³` there is a skein triple `(K, K₀, K∞)` in which
`K` is a framed knot crossing itself once, `K₀` has two components and `K∞` is isotopic to a
trivial framed knot `O`, such that over every commutative ring and at every unit `A` the class of
`K` is `-A³ [O]`, which is `A³ (A² + A⁻²) [∅]`. -/
theorem exists_mk_eq_neg_pow_three_smul :
    ∃ K K0 Ki O : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      IsSkeinTriple (Manifold.Orientation.euclidean 3) K K0 Ki ∧
        Nat.card (ConnectedComponents (K : Set (EuclideanSpace ℝ (Fin 3)))) = 1 ∧
        Nat.card (ConnectedComponents (K0 : Set (EuclideanSpace ℝ (Fin 3)))) = 2 ∧
        IsTrivialUnion (Manifold.Orientation.euclidean 3) ∅ O ∧ Ki.IsotopicB O ∧
        ∀ (R : Type*) [CommRing R] (A : Rˣ),
          SkeinModule.mk (Manifold.Orientation.euclidean 3) R A K =
              -((A : R) ^ 3 • SkeinModule.mk (Manifold.Orientation.euclidean 3) R A O) ∧
            SkeinModule.mk (Manifold.Orientation.euclidean 3) R A K =
              ((A : R) ^ 3 * ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) •
                SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅ :=
  ⟨kink, kinkZero, kinkInfty, roundRing, isSkeinTriple_kink,
    FramedLink.numComponents_eq (isLatticeCover_cover.isBandFamily isBandFamilyMod_kinkBand)
      (bandSet_comp cover _).symm,
    FramedLink.numComponents_eq (isLatticeCover_cover.isBandFamily
      (isBandFamilyMod_zeroBands zeroWidth_pos zeroCentre_sep (u := 0) ⟨le_rfl, zero_le_one⟩))
      (bandSet_comp cover _).symm,
    isTrivialUnion_roundRing, isotopic_kinkInfty,
    fun R _ A => ⟨mk_kink_eq_neg_smul R A isTrivialUnion_roundRing, mk_kink R A⟩⟩

/-- **The framing relation.**  In the skein module of an oriented Hausdorff 3-manifold, one
positive twist of the framing multiplies the class of a framed link by `-A³`: if the framed link
`L'` is obtained from the framed link `L` by one positive twist of the framing, then
`[L'] = -A³ [L]`. -/
theorem mk_framingTwist [T2Space M] {L L' : FramedLink I M} (h : IsFramingTwist o L L') :
    SkeinModule.mk o R A L' = -((A : R) ^ 3 • SkeinModule.mk o R A L) :=
  SkeinModule.mk_eq_neg_pow_three_smul_of_isFramingTwist o R A h

end Kink

/-! ### Trivial components -/

/-- The image of the standard flat annulus under an oriented coordinate ball is a framed link,
and it is the union of the empty link with a trivial framed knot. -/
theorem exists_isTrivialUnion_empty [T2Space M] {o : Manifold.Orientation I M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOrientedBall o φ) :
    ∃ L : FramedLink I M, (L : Set M) = φ '' standardAnnulus ∧ IsTrivialUnion o ∅ L := by
  have hset : bandSet (fun _ : Fin 1 => fun p => φ (tiltedBand 0 p)) = φ '' standardAnnulus := by
    rw [bandSet_comp φ fun _ : Fin 1 => tiltedBand 0, bandSet_tiltedBand_zero]
  refine ⟨⟨φ '' standardAnnulus, 1, _, SkeinModule.isBandFamily_comp_tiltedBand hφ 0,
    hset.symm⟩, rfl, φ, hφ, by simp, ?_⟩
  show φ '' standardAnnulus = (∅ : Set M) ∪ φ '' standardAnnulus
  rw [empty_union]

/-- The standard flat annulus is a framed link of `ℝ³`, the trivial framed knot: it is the union
of the empty link with a trivial framed knot, and so its class plus `A² + A⁻²` times the class of
the empty link lies in the submodule of skein relations. -/
theorem exists_isTrivialUnion_euclidean (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      (L : Set (EuclideanSpace ℝ (Fin 3))) = standardAnnulus ∧
        IsTrivialUnion (Manifold.Orientation.euclidean 3) ∅ L ∧
        Finsupp.single
            (Quotient.mk (FramedLink.isotopySetoid (𝓡 3) (EuclideanSpace ℝ (Fin 3))) L) 1 +
          ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
            Finsupp.single
              (Quotient.mk (FramedLink.isotopySetoid (𝓡 3) (EuclideanSpace ℝ (Fin 3))) ∅) 1 ∈
          skeinSubmodule (Manifold.Orientation.euclidean 3) R A := by
  obtain ⟨L, hL, h⟩ := exists_isTrivialUnion_empty isOrientedBall_id
  exact ⟨L, by rw [hL, image_id], h, Submodule.subset_span (Or.inr ⟨∅, L, h, rfl⟩)⟩

/-- In a Hausdorff manifold, a trivial component raises the number of components by one. -/
theorem isTrivialUnion_card_connectedComponents [T2Space M] {o : Manifold.Orientation I M}
    {L L' : FramedLink I M} (h : IsTrivialUnion o L L') :
    Nat.card (ConnectedComponents (L' : Set M)) =
      Nat.card (ConnectedComponents (L : Set M)) + 1 :=
  h.numComponentsB

/-- In a Hausdorff manifold no framed link is its own union with a trivial framed knot. -/
theorem not_isTrivialUnion_self [T2Space M] (o : Manifold.Orientation I M) (L : FramedLink I M) :
    ¬IsTrivialUnion o L L := by
  intro h
  have := h.numComponentsB
  omega

/-- The empty link is not a union with a trivial framed knot. -/
theorem not_isTrivialUnion_empty [T2Space M] (o : Manifold.Orientation I M) (L : FramedLink I M) :
    ¬IsTrivialUnion o L ∅ := by
  intro h
  simpa using h.nonempty

/-- **A trivial component is unlinked.**  The ring around the standard flat annulus misses it, and
the two form a Hopf link; this link is not the union of the ring with a trivial framed knot, for
any coordinate ball: along the core of the annulus a function which vanishes only on the ring
winds around `0`. -/
theorem not_isTrivialUnion_annulusWithRing :
    Disjoint (annulusRing : Set (EuclideanSpace ℝ (Fin 3))) standardAnnulus ∧
      ¬IsTrivialUnion (Manifold.Orientation.euclidean 3) annulusRing annulusWithRing := by
  refine ⟨disjoint_annulusRing, ?_⟩
  rintro ⟨φ, ⟨hφ, -, hinj⟩, hd, hL⟩
  have hann : standardAnnulus ⊆ φ '' standardAnnulus := fun x hx =>
    (hL.subset (coe_annulusWithRing.symm.subset (Or.inl hx))).resolve_left fun hxR =>
      disjoint_left.1 disjoint_annulusRing hxR hx
  exact not_disjoint_annulusRing_of_subset hφ.continuous hinj
    (hann.trans (image_mono annulus_subset_cube)) hd

/-! ### The skein relations in the module -/

section Relations

variable (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ)

/-- Isotopic framed links have the same class in the skein module. -/
theorem mk_eq_mk_of_isotopic {L L' : FramedLink I M} (h : L.IsotopicB L') :
    SkeinModule.mk o R A L = SkeinModule.mk o R A L' :=
  SkeinModule.mk_eq_of_isotopic o R A h

/-- The skein relation `L₊ = A L₀ + A⁻¹ L∞` holds in the skein module for every skein triple. -/
theorem mk_eq_of_isSkeinTriple {Lp L0 Li : FramedLink I M} (h : IsSkeinTriple o Lp L0 Li) :
    SkeinModule.mk o R A Lp =
      (A : R) • SkeinModule.mk o R A L0 + ((A⁻¹ : Rˣ) : R) • SkeinModule.mk o R A Li :=
  SkeinModule.mk_skeinTriple o R A h

/-- The relation `L ⊔ O = -(A² + A⁻²) L` holds in the skein module for every union with a
trivial framed knot. -/
theorem mk_eq_of_isTrivialUnion {L L' : FramedLink I M} (h : IsTrivialUnion o L L') :
    SkeinModule.mk o R A L' =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • SkeinModule.mk o R A L) :=
  SkeinModule.mk_trivialUnion o R A h

/-- The trivial framed knot, the image of the standard flat annulus under an oriented coordinate
ball, has the class `-(A² + A⁻²) [∅]`. -/
theorem mk_trivialKnot [T2Space M] {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOrientedBall o φ)
    {L : FramedLink I M} (hL : (L : Set M) = φ '' standardAnnulus) :
    SkeinModule.mk o R A L =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • SkeinModule.mk o R A ∅) :=
  SkeinModule.mk_trivialUnion o R A ⟨φ, hφ, by simp, by simp [hL]⟩

/-- The skein expressions of skein triples lie in the submodule of skein relations. -/
theorem skeinTriple_mem_skeinSubmodule {Lp L0 Li : FramedLink I M}
    (h : IsSkeinTriple o Lp L0 Li) :
    Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) Lp) 1 -
        (A : R) • Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) L0) 1 -
        ((A⁻¹ : Rˣ) : R) • Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) Li) 1 ∈
      skeinSubmodule o R A :=
  Submodule.subset_span (Or.inl ⟨Lp, L0, Li, h, rfl⟩)

/-- The classes of framed links span the skein module. -/
theorem span_range_mk_eq_top :
    Submodule.span R (Set.range (SkeinModule.mk o R A : FramedLink I M → SkeinModule o R A)) = ⊤ :=
  SkeinModule.span_range_mk o R A

/-- The skein module is the universal module with the skein relations.  A function on framed
links with values in an `R`-module which is constant on isotopy classes, satisfies the skein
relation for every skein triple and the relation for every union with a trivial framed knot, is
the composition of the class map with exactly one linear map on the skein module. -/
theorem existsUnique_linearMap {N : Type*} [AddCommGroup N] [Module R N]
    (f : FramedLink I M → N)
    (hiso : ∀ L L' : FramedLink I M, L.IsotopicB L' → f L = f L')
    (hskein : ∀ Lp L0 Li : FramedLink I M, IsSkeinTriple o Lp L0 Li →
      f Lp = (A : R) • f L0 + ((A⁻¹ : Rˣ) : R) • f Li)
    (htriv : ∀ L L' : FramedLink I M, IsTrivialUnion o L L' →
      f L' = -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • f L)) :
    ∃! g : SkeinModule o R A →ₗ[R] N, ∀ L, g (SkeinModule.mk o R A L) = f L :=
  ⟨SkeinModule.lift o R A f hiso hskein htriv, SkeinModule.lift_mk o R A f hiso hskein htriv,
    fun g hg => SkeinModule.hom_ext o R A fun L => by
      rw [hg L, SkeinModule.lift_mk o R A f hiso hskein htriv L]⟩

end Relations

/-- In `ℝ³`: a formal combination `r [L] + s [L']` of two framed links represents the combination
`r mk L + s mk L'` of their classes. -/
theorem mkQ_combination_euclidean (R : Type*) [CommRing R] (A : Rˣ)
    (L L' : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (r s : R) :
    (skeinSubmodule (Manifold.Orientation.euclidean 3) R A).mkQ
        (Finsupp.single (Quotient.mk (FramedLink.isotopySetoid _ _) L) r +
          Finsupp.single (Quotient.mk (FramedLink.isotopySetoid _ _) L') s) =
      r • SkeinModule.mk (Manifold.Orientation.euclidean 3) R A L +
        s • SkeinModule.mk (Manifold.Orientation.euclidean 3) R A L' := by
  have h (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (r : R) :
      (skeinSubmodule (Manifold.Orientation.euclidean 3) R A).mkQ
          (Finsupp.single (Quotient.mk (FramedLink.isotopySetoid _ _) L) r) =
        r • SkeinModule.mk (Manifold.Orientation.euclidean 3) R A L :=
    (congrArg _ (Finsupp.smul_single_one _ r).symm).trans (map_smul _ r _)
  exact (map_add _ _ _).trans (congrArg₂ (· + ·) (h L r) (h L' s))

/-! ### The skein module is not zero -/

section Values

variable (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ)

/-- If `A³ = -1`, there is a linear form on the skein module of a Hausdorff oriented manifold
taking the value `(A + A⁻¹) ^ k` on every framed link with `k` components. -/
theorem exists_linearMap_pow_card [T2Space M] (hA : (A : R) ^ 3 = -1) :
    ∃ ε : SkeinModule o R A →ₗ[R] R, ∀ L : FramedLink I M,
      ε (SkeinModule.mk o R A L) =
        ((A : R) + ((A⁻¹ : Rˣ) : R)) ^ Nat.card (ConnectedComponents (L : Set M)) :=
  ⟨SkeinModule.augmentation o R A hA, fun L => SkeinModule.augmentation_mk o R A hA L⟩

/-- At `A = -1`, over any commutative ring, there is a linear form on the skein module of a
Hausdorff oriented manifold taking the value `(-2) ^ k` on every framed link with `k`
components. -/
theorem exists_linearMap_neg_two_pow_card [T2Space M] :
    ∃ ε : SkeinModule o R (-1) →ₗ[R] R, ∀ L : FramedLink I M,
      ε (SkeinModule.mk o R (-1) L) = (-2) ^ Nat.card (ConnectedComponents (L : Set M)) := by
  have hA : ((-1 : Rˣ) : R) ^ 3 = -1 := by
    rw [Units.val_neg, Units.val_one]
    ring
  refine ⟨SkeinModule.augmentation o R (-1) hA, fun L => ?_⟩
  rw [SkeinModule.augmentation_mk, inv_neg_one, Units.val_neg, Units.val_one]
  norm_num
  rfl

/-- If `A + A⁻¹ = 1`, there is a linear form on the skein module of a Hausdorff oriented manifold
taking the value `1` on every framed link. -/
theorem exists_linearMap_eq_one [T2Space M] (h : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) :
    ∃ f : SkeinModule o R A →ₗ[R] R, ∀ L : FramedLink I M, f (SkeinModule.mk o R A L) = 1 := by
  have hab : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hA : (A : R) ^ 3 = -1 := by
    linear_combination ((A : R) ^ 2 + (A : R)) * h - ((A : R) + 1) * hab
  refine ⟨SkeinModule.augmentation o R A hA, fun L => ?_⟩
  rw [SkeinModule.augmentation_mk, h, one_pow]

/-- In `ℝ³`: if `A + A⁻¹ = 1`, there is a linear form on the skein module taking the value `1`
on every framed link. -/
theorem exists_linearMap_eq_one_euclidean (h : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) :
    ∃ f : SkeinModule (Manifold.Orientation.euclidean 3) R A →ₗ[R] R,
      ∀ L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
        f (SkeinModule.mk (Manifold.Orientation.euclidean 3) R A L) = 1 :=
  exists_linearMap_eq_one _ R A h

/-- If `A³ = -1` and the ring is not zero, the class of the empty link in the skein module of a
Hausdorff oriented manifold is not zero. -/
theorem mk_empty_ne_zero [T2Space M] [Nontrivial R] (hA : (A : R) ^ 3 = -1) :
    SkeinModule.mk o R A (∅ : FramedLink I M) ≠ 0 := by
  intro h0
  have h1 := SkeinModule.augmentation_mk_empty (I := I) (M := M) o R A hA
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

/-- In `ℝ³`: if `A³ = -1` and the ring is not zero, the class of the empty link in the skein
module is not zero. -/
theorem mk_empty_ne_zero_euclidean [Nontrivial R] (hA : (A : R) ^ 3 = -1) :
    SkeinModule.mk (Manifold.Orientation.euclidean 3) R A
      (∅ : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) ≠ 0 :=
  mk_empty_ne_zero _ R A hA

/-- If `A³ = -1` and the ring is not zero, the submodule of skein relations of a Hausdorff
oriented manifold is not everything: it does not contain the generator of the empty link. -/
theorem single_empty_notMem_skeinSubmodule [T2Space M] [Nontrivial R] (hA : (A : R) ^ 3 = -1) :
    Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) ∅) 1 ∉ skeinSubmodule o R A := by
  intro h
  have h0 : SkeinModule.mk o R A (∅ : FramedLink I M) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr h
  have h1 := SkeinModule.augmentation_mk_empty (I := I) (M := M) o R A hA
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

/-- Over Laurent polynomials, at `A = T`, the class of the empty link in the skein module of a
Hausdorff oriented manifold is not zero, and framed links with different numbers of components
have different classes. -/
theorem mk_ne_mk_laurentPolynomial [T2Space M] (A : (LaurentPolynomial ℤ)ˣ)
    (hA : (A : LaurentPolynomial ℤ) = LaurentPolynomial.T 1) :
    SkeinModule.mk o (LaurentPolynomial ℤ) A (∅ : FramedLink I M) ≠ 0 ∧
      ∀ L L' : FramedLink I M,
        Nat.card (ConnectedComponents (L : Set M)) ≠
            Nat.card (ConnectedComponents (L' : Set M)) →
          SkeinModule.mk o (LaurentPolynomial ℤ) A L ≠
            SkeinModule.mk o (LaurentPolynomial ℤ) A L' :=
  ⟨SkeinModule.mk_empty_ne_zero_laurent o ℤ A hA,
    fun _ _ h => SkeinModule.mk_ne_mk_laurent o A hA h⟩

/-- If `A⁴ = -1`, so that `A² + A⁻² = 0`, there is a linear form on the skein module taking the
value `1` on the empty link and `0` on every other framed link; and a trivial framed knot has
class zero. -/
theorem exists_linearMap_empty [T2Space M] (hA : (A : R) ^ 4 = -1) :
    (∃ ε : SkeinModule o R A →ₗ[R] R, ε (SkeinModule.mk o R A ∅) = 1 ∧
        ∀ L : FramedLink I M, (L : Set M).Nonempty → ε (SkeinModule.mk o R A L) = 0) ∧
      ∀ L : FramedLink I M, IsTrivialUnion o ∅ L → SkeinModule.mk o R A L = 0 := by
  refine ⟨⟨SkeinModule.emptyIndicator o R A hA, SkeinModule.emptyIndicator_mk_empty o R A hA,
    fun L hL => ?_⟩, fun L hL => ?_⟩
  · exact SkeinModule.emptyIndicator_mk_of_nonempty o R A hA hL
  · rw [SkeinModule.mk_trivialUnion o R A hL, SkeinModule.sq_add_inv_sq_eq_zero hA, zero_smul,
      neg_zero]

/-- In `ℝ³`, over Laurent polynomials at `A = T`, the trivial framed knot and the empty link have
different classes in the skein module. -/
theorem mk_trivialKnot_ne_mk_empty (A : (LaurentPolynomial ℤ)ˣ)
    (hA : (A : LaurentPolynomial ℤ) = LaurentPolynomial.T 1)
    {L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hL : (L : Set (EuclideanSpace ℝ (Fin 3))) = standardAnnulus) :
    SkeinModule.mk (Manifold.Orientation.euclidean 3) (LaurentPolynomial ℤ) A L ≠
      SkeinModule.mk (Manifold.Orientation.euclidean 3) (LaurentPolynomial ℤ) A ∅ := by
  have h : IsTrivialUnion (Manifold.Orientation.euclidean 3) ∅ L :=
    ⟨id, isOrientedBall_id, by simp, by simp [hL]⟩
  refine SkeinModule.mk_ne_mk_laurent _ A hA ?_
  rw [h.numComponentsB, FramedLink.numComponents_empty]
  omega

/-- The trivial framed knot of `ℝ³`: the standard flat annulus is a framed link, through the
point `(3/2, 0, 0)` of its core circle and not through the origin in its hole, and its class in
the skein module is `-(A² + A⁻²) [∅]`. -/
theorem exists_mk_standardAnnulus_euclidean :
    ∃ O : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      (O : Set (EuclideanSpace ℝ (Fin 3))) = standardAnnulus ∧
      (!₂[3 / 2, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ O ∧ (0 : EuclideanSpace ℝ (Fin 3)) ∉ O ∧
      SkeinModule.mk (Manifold.Orientation.euclidean 3) R A O =
        -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
          SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅) := by
  obtain ⟨O, hO, h, -⟩ := exists_isTrivialUnion_euclidean R A
  refine ⟨O, hO, ?_, ?_, SkeinModule.mk_trivialUnion _ R A h⟩
  · rw [← SetLike.mem_coe, hO]
    refine ⟨by simp, ?_, ?_⟩ <;> norm_num
  · rw [← SetLike.mem_coe, hO]
    exact zero_notMem_standardAnnulus

/-- The framing relation on explicit framed knots of `ℝ³`, with both signs of the twist.  For
every small `w > 0` the ribbon of half-width `w` along the circle of radius `2` in the plane
`z = 0`, in the direction of the field `-cos θ • e_ρ + sin θ • e_z` with `e_ρ = (cos θ, sin θ, 0)`,
is a framed knot `K`.  The field makes one full turn about the circle while the circle is run
through once, and each edge of the ribbon has linking number `+1` with the circle run through in
the same sense: `K` is a trivial knot with one positive full twist of the framing.  Its class is
`-A³` times the class of the standard flat annulus `O`, a trivial knot with the framing of the
plane.  The mirror image `K'` of `K`, the ribbon in the direction of the field
`cos θ • e_ρ + sin θ • e_z`, which turns the other way, has the class `-A⁻³ [O]`. -/
theorem exists_mk_twistedRibbon_euclidean :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, 0 < w → w ≤ ε →
      ∃ K K' O : Link3,
        (K : Set E3) = twistedRibbon (fun c => -c) w ∧
        (K' : Set E3) = twistedRibbon (fun c => c) w ∧
        (O : Set E3) = standardAnnulus ∧
        SkeinModule.mk (Manifold.Orientation.euclidean 3) R A K =
          -((A : R) ^ 3 • SkeinModule.mk (Manifold.Orientation.euclidean 3) R A O) ∧
        SkeinModule.mk (Manifold.Orientation.euclidean 3) R A K' =
          -(((A⁻¹ : Rˣ) : R) ^ 3 • SkeinModule.mk (Manifold.Orientation.euclidean 3) R A O) := by
  obtain ⟨ε, hε, hT⟩ := Kink.exists_pos_forall_isotopic_kink
  refine ⟨ε, hε, fun w hw hwε => ?_⟩
  obtain ⟨⟨K, hK⟩, hiso⟩ := hT w hw hwε
  obtain ⟨O, hO, hOt, -⟩ := exists_isTrivialUnion_euclidean R A
  -- the class of the ribbon at every unit
  have key : ∀ B : Rˣ, SkeinModule.mk (Manifold.Orientation.euclidean 3) R B K =
      -((B : R) ^ 3 • SkeinModule.mk (Manifold.Orientation.euclidean 3) R B O) := fun B => by
    rw [SkeinModule.mk_eq_of_isotopic _ R B (hiso K hK), Kink.mk_kink,
      SkeinModule.mk_trivialUnion _ R B hOt, smul_neg, neg_neg, smul_smul]
  -- the reflection in the plane `x = 0` and the ribbon reflected
  have hm : (-Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      crossingMirror := Manifold.Orientation.neg_preserves_iff.2 reverses_crossingMirror
  have hsm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      crossingMirror := (crossingMirror.contDiff (n := ∞)).contMDiff
  have hK' : (((K.map crossingMirror : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
      Set (EuclideanSpace ℝ (Fin 3)))) = crossingMirror '' (K : Set (EuclideanSpace ℝ (Fin 3))) :=
    FramedLink.coe_map hsm crossingMirror.injective hm K
  have hO' : (O : Set (EuclideanSpace ℝ (Fin 3))) =
      crossingMirror '' (O : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [hO, image_crossingMirror_standardAnnulus]
  refine ⟨K, K.map crossingMirror, O, hK, ?_, hO, key A, ?_⟩
  · show ((K.map crossingMirror : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
        Set (EuclideanSpace ℝ (Fin 3))) = {x | ∃ θ a : ℝ, |a| ≤ w ∧
      (!₂[2 * Real.cos θ, 2 * Real.sin θ, 0] : EuclideanSpace ℝ (Fin 3)) +
        a • (!₂[Real.cos θ * Real.cos θ, Real.cos θ * Real.sin θ, Real.sin θ] :
          EuclideanSpace ℝ (Fin 3)) = x}
    rw [hK', hK, image_crossingMirror]
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨θ, a, ha, h⟩
      refine ⟨Real.pi - θ, a, ha, ?_⟩
      have h0 := congrFun (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p.ofLp) h) 0
      have h1 := congrFun (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p.ofLp) h) 1
      have h2 := congrFun (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p.ofLp) h) 2
      simp at h0 h1 h2
      ext k
      fin_cases k
      · simp [Real.cos_pi_sub]
        linarith
      · simp [Real.cos_pi_sub, Real.sin_pi_sub]
        linarith
      · simp [Real.sin_pi_sub]
        linarith
    · rintro ⟨θ, a, ha, rfl⟩
      refine ⟨Real.pi - θ, a, ha, ?_⟩
      ext k
      fin_cases k
      · simp [Real.cos_pi_sub]
        ring
      · simp [Real.cos_pi_sub, Real.sin_pi_sub]
      · simp [Real.sin_pi_sub]
  · have h1 := congrArg (fun x => SkeinModule.map (-Manifold.Orientation.euclidean 3)
      (Manifold.Orientation.euclidean 3) R A crossingMirror
        ((SkeinModule.negEquiv (Manifold.Orientation.euclidean 3) R A).symm x)) (key A⁻¹)
    simp only [map_neg, map_smul, SkeinModule.negEquiv_symm_mk] at h1
    rwa [SkeinModule.map_mk_of_coe_eq hsm crossingMirror.injective hm hK',
      SkeinModule.map_mk_of_coe_eq hsm crossingMirror.injective hm hO'] at h1

end Values

/-! ### The skein modules of `ℝ³` and of the 3-sphere -/

section Sphere

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The skein module of `ℝ³` is the ring of scalars, for every commutative ring `R` and every
unit `A`: it is free of rank one on the class of the empty link.  There is a linear equivalence
of the skein module with `R` which sends the class of the empty link to `1`.  The proof takes
the Kauffman bracket of framed links (`Skein.SkeinModule.bracketEquiv`). -/
theorem exists_linearEquiv_euclidean :
    ∃ e : SkeinModule (Manifold.Orientation.euclidean 3) R A ≃ₗ[R] R,
      e (SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅) = 1 :=
  ⟨SkeinModule.bracketEquiv A, by rw [SkeinModule.bracketEquiv_mk, FramedLink.bracket_empty]⟩

/-- In the skein module of `ℝ³` every class is a multiple of the class of the empty link, which
is not zero as soon as the ring is not the zero ring, whatever the unit `A`. -/
theorem span_mk_empty_euclidean :
    Submodule.span R {SkeinModule.mk (Manifold.Orientation.euclidean 3) R A
      (∅ : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))} = ⊤ ∧
      (Nontrivial R → SkeinModule.mk (Manifold.Orientation.euclidean 3) R A
        (∅ : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) ≠ 0) := by
  refine ⟨SkeinModule.span_mk_empty A, fun _ h => ?_⟩
  have h1 := congrArg (SkeinModule.bracketEquiv A) h
  rw [SkeinModule.bracketEquiv_mk, FramedLink.bracket_empty, map_zero] at h1
  exact one_ne_zero h1

/-- The skein module of the 3-sphere, the unit sphere of `ℝ⁴` with either orientation, is the
ring of scalars, for every commutative ring `R` and every unit `A`: there is a linear
equivalence of the skein module with `R` which sends the class of the empty link to `1`. -/
theorem exists_linearEquiv_sphere
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ e : SkeinModule o R A ≃ₗ[R] R, e (SkeinModule.mk o R A ∅) = 1 := by
  obtain ⟨e, -, -, he, -⟩ := SkeinModule.exists_linearEquiv_sphere o A
  exact ⟨e, he⟩

/-- The 3-sphere has an orientation, so that the tests on its skein module are not empty. -/
theorem nonempty_orientation_sphere :
    Nonempty (Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
  ⟨Manifold.sphereOrientation 3⟩

/-- The skein module of the 3-sphere is that of `ℝ³`, through an embedding.  For either
orientation `o` of the 3-sphere there is a smooth injective orientation-preserving map `j` of
`ℝ³` into the sphere whose induced map of skein modules, the linear map which sends the class of
every framed link of `ℝ³` to the class of its image, is bijective.  The proof takes for `j` the
inverse of a stereographic projection or its mirror image. -/
theorem exists_bijective_linearMap_sphere
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ (j : EuclideanSpace ℝ (Fin 3) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (f : SkeinModule (Manifold.Orientation.euclidean 3) R A →ₗ[R] SkeinModule o R A),
      ContMDiff (𝓡 3) (𝓡 3) ∞ j ∧ Function.Injective j ∧
      (Manifold.Orientation.euclidean 3).Preserves o j ∧ Function.Bijective f ∧
      ∀ (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
        (L' : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
        (L' : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
            j '' (L : Set (EuclideanSpace ℝ (Fin 3))) →
          f (SkeinModule.mk (Manifold.Orientation.euclidean 3) R A L) =
            SkeinModule.mk o R A L' := by
  obtain ⟨ε, hε, hεo⟩ := exists_sign_preserves o
  exact ⟨signedStereoInv ε, SkeinModule.map _ o R A (signedStereoInv ε),
    contMDiff_signedStereoInv ε, signedStereoInv_injective hε, hεo,
    SkeinModule.bijective_map_signedStereoInv R A hε hεo, fun L L' hL' =>
      SkeinModule.map_mk_of_coe_eq (contMDiff_signedStereoInv ε) (signedStereoInv_injective hε)
        hεo hL'⟩

end Sphere

/-! ### Reversing the orientation -/

section Mirror

variable (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ)

/-- Reversing the orientation of the manifold exchanges the two smoothings: `(L₊, L₀, L∞)` is a
skein triple for the reversed orientation exactly when `(L₊, L∞, L₀)` is a skein triple for the
orientation.  So it is the orientation which decides which smoothing is the `0`-smoothing. -/
theorem isSkeinTriple_neg {Lp L0 Li : FramedLink I M} :
    IsSkeinTriple (-o) Lp L0 Li ↔ IsSkeinTriple o Lp Li L0 :=
  Skein.isSkeinTriple_neg_iff

/-- Unions with a trivial framed knot do not depend on the orientation of the manifold. -/
theorem isTrivialUnion_neg {L L' : FramedLink I M} :
    IsTrivialUnion (-o) L L' ↔ IsTrivialUnion o L L' :=
  Skein.isTrivialUnion_neg_iff

/-- The submodule of skein relations for the reversed orientation at `A` is the submodule of
skein relations for the orientation at `A⁻¹`. -/
theorem skeinSubmodule_neg_eq : skeinSubmodule (-o) R A = skeinSubmodule o R A⁻¹ :=
  Skein.skeinSubmodule_neg o R A

/-- The skein module for the reversed orientation at `A` is the skein module for the orientation
at `A⁻¹`: a linear equivalence carries the class of every framed link to the class of the same
framed link. -/
theorem exists_linearEquiv_neg :
    ∃ e : SkeinModule (-o) R A ≃ₗ[R] SkeinModule o R A⁻¹,
      ∀ L : FramedLink I M, e (SkeinModule.mk (-o) R A L) = SkeinModule.mk o R A⁻¹ L :=
  ⟨SkeinModule.negEquiv o R A, SkeinModule.negEquiv_mk o R A⟩

/-- The skein relation read in the manifold with the reversed orientation: for a skein triple
`(L₊, L₀, L∞)` of the manifold, `[L₊] = A [L∞] + A⁻¹ [L₀]` in the skein module for the reversed
orientation. -/
theorem mk_neg_eq_of_isSkeinTriple {Lp L0 Li : FramedLink I M} (h : IsSkeinTriple o Lp L0 Li) :
    SkeinModule.mk (-o) R A Lp =
      (A : R) • SkeinModule.mk (-o) R A Li + ((A⁻¹ : Rˣ) : R) • SkeinModule.mk (-o) R A L0 :=
  SkeinModule.mk_skeinTriple_neg o R A h

end Mirror

/-! ### Skein triples of `ℝ³`: the orientation, and the sides of the band -/

section Sides

/-- The orientation decides which smoothing is which.  A skein triple `(L₊, L₀, L∞)` of `ℝ³` with
its standard orientation is not a skein triple for the reversed orientation, and `(L₊, L∞, L₀)`
is not a skein triple: the two smoothings cannot be exchanged.  Indeed the total self-linking
numbers modulo `4` of the three links tell the two smoothings apart
(`Skein.IsSkeinTriple.selfLinking_cases_euclidean`). -/
theorem not_isSkeinTriple_neg_euclidean
    {Lp L0 Li : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (h : IsSkeinTriple (Manifold.Orientation.euclidean 3) Lp L0 Li) :
    ¬IsSkeinTriple (-Manifold.Orientation.euclidean 3) Lp L0 Li ∧
      ¬IsSkeinTriple (Manifold.Orientation.euclidean 3) Lp Li L0 := by
  have key : ¬IsSkeinTriple (Manifold.Orientation.euclidean 3) Lp Li L0 := by
    intro h'
    have two : (1 : ZMod 4) + 1 ≠ 0 := by decide
    have cancel : ∀ x : ZMod 4, x - 1 = x + 1 → False := fun x hx => two (by
      have := congrArg (fun y => y - x + 1) hx
      simpa using this.symm)
    rcases h.selfLinking_cases_euclidean with ⟨a0, ai, s0, si⟩ | ⟨a0, ai, s0, si⟩ |
      ⟨a0, ai, s0, si⟩ <;>
    rcases h'.selfLinking_cases_euclidean with ⟨b0, bi, t0, ti⟩ | ⟨b0, bi, t0, ti⟩ |
      ⟨b0, bi, t0, ti⟩ <;>
    first
      | omega
      | exact cancel _ (s0.symm.trans ti)
      | exact cancel _ (t0.symm.trans si)
  exact ⟨fun h' => key (Skein.isSkeinTriple_neg_iff.1 h'), key⟩

/-- The same side of the annulus is up.  Let three framed links of `ℝ³` be presented as a skein
triple by an oriented coordinate ball `φ` and a family of bands `b` sweeping out `L₊`, and let
both bands of the crossing be pieces of the same band `b i`: the upper band is
`(t, s) ↦ b i (t₁ + c₁ t, e₁ s)` and the lower band is `(t, s) ↦ b i (t₂ + c₂ t, e₂ s)`.  The
normal `∂ₜ × ∂ₛ` of `overStrip` points up and the normal of `underStrip` points down, so the side
of the band `b i` to which its normal `∂₁ × ∂₂` points is up on the upper strand exactly when
`0 < c₁ e₁`, and up on the lower strand exactly when `c₂ e₂ < 0`.  The two conditions are
equivalent: where both strands of a crossing lie on the same annulus, the same side of the
annulus is up on both.  Otherwise one of the two smoothings would contain a Möbius band, and
would not be a framed link. -/
theorem isSkeinTriple_same_side_up {o : Manifold.Orientation 𝓘(ℝ, E3) E3} {Lp L0 Li : Link3}
    {φ : E3 → E3} (hφ : IsOrientedBall o φ) {n : ℕ} {b : Fin n → ℝ × ℝ → E3}
    (hb : IsBandFamily 𝓘(ℝ, E3) b) (hLp : (Lp : Set E3) = bandSet b)
    {i : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (he₁ : |e₁| = 1)
    (he₂ : |e₂| = 1)
    (hover : RunsAlong (b i) t₁ c₁ e₁ φ overStrip)
    (hunder : RunsAlong (b i) t₂ c₂ e₂ φ underStrip)
    (hP : ShowsInBall (Lp : Set E3) φ crossingTangle)
    (h0 : ShowsInBall (L0 : Set E3) φ zeroSmoothing)
    (hi : ShowsInBall (Li : Set E3) φ inftySmoothing)
    (hout0 : AgreeOutsideBall (Lp : Set E3) (L0 : Set E3) φ)
    (houti : AgreeOutsideBall (Lp : Set E3) (Li : Set E3) φ) :
    IsSkeinTriple o Lp L0 Li ∧ (0 < c₁ * e₁ ↔ c₂ * e₂ < 0) := by
  refine ⟨⟨φ, hφ, ⟨n, b, hb, hLp, ⟨i, t₁, c₁, e₁, hc₁, he₁, hover⟩,
    ⟨i, t₂, c₂, e₂, hc₂, he₂, hunder⟩⟩, hP, h0, hi, hout0, houti⟩, ?_⟩
  obtain ⟨n₀, b₀, hb₀, hL0⟩ := L0.exists_bands
  obtain ⟨n₁, b₁, hb₁, hLi⟩ := Li.exists_bands
  have hL0' : (L0 : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b₀ := hL0
  have hLi' : (Li : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b₁ := hLi
  rw [hLp] at hP hout0 houti
  rw [hL0'] at h0 hout0
  rw [hLi'] at hi houti
  have key := mul_mul_mul_neg_of_crossing_of_eq hb hφ.1 hφ.2.2 hc₁ hc₂ he₁ he₂ hover
    hunder hP hb₀ hb₁ h0 hi hout0 houti
  constructor
  · intro hpos
    by_contra hneg
    nlinarith [mul_nonneg hpos.le (not_lt.1 hneg)]
  · intro hneg
    by_contra hpos
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.1 hpos) hneg.le]

open FurtherTheory.SkeinFinger in
/-- A finger is no crossing strand.  Two unlinked rings of `ℝ³`, one of which sends a finger from its
side over the other, look like the standard crossing in an oriented coordinate ball, where the lower
band is a lengthwise piece of the second ring.  Two planar framed knots agree with them outside the
ball and show the two smoothings in it.  The three links form no skein triple: the finger is no
lengthwise piece of the first ring. -/
theorem exists_not_isSkeinTriple_finger :
    ∃ (Lp L0 Li : Link3) (φ : E3 → E3),
      IsOrientedBall (Manifold.Orientation.euclidean 3) φ ∧
      (∃ b : Fin 2 → ℝ × ℝ → E3, IsBandFamily 𝓘(ℝ, E3) b ∧ (Lp : Set E3) = bandSet b ∧
        IsCrossStrip b φ underStrip) ∧
      ShowsInBall (Lp : Set E3) φ crossingTangle ∧
      ShowsInBall (L0 : Set E3) φ zeroSmoothing ∧
      ShowsInBall (Li : Set E3) φ inftySmoothing ∧
      AgreeOutsideBall (Lp : Set E3) (L0 : Set E3) φ ∧
      AgreeOutsideBall (Lp : Set E3) (Li : Set E3) φ ∧
      ¬IsSkeinTriple (Manifold.Orientation.euclidean 3) Lp L0 Li :=
  ⟨crossingLink, zeroLink, inftyLink, polar, isOrientedBall_polar, exists_bands_crossStrip_under,
    crossingLink_inter, zeroLink_inter, inftyLink_inter, crossingLink_diff_eq_zeroLink,
    crossingLink_diff_eq_inftyLink, fun h => selfLinking_cases_false h.selfLinking_cases_euclidean⟩

/-- The skein module of `ℝ³` tells the two smoothings apart.  Let `A` be a primitive twelfth root
of unity of the ring: `A⁴ - A² + 1 = 0` and `A⁶ ≠ 1`.  Then for every skein triple of `ℝ³` with
its standard orientation the two smoothings have different classes, and the skein relation with
`A` and `A⁻¹` exchanged fails: `[L₊] ≠ A⁻¹ [L₀] + A [L∞]`.  Indeed the linear functional
`[L] ↦ (-1) ^ c (-A³) ^ σ`, with `c` the number of components of `L` and `σ` its total
self-linking number modulo `4` (`Skein.linkingFunctional`), takes opposite values on `L₀` and
`L∞`. -/
theorem mk_ne_of_isSkeinTriple_euclidean (R : Type*) [CommRing R] (A : Rˣ)
    (hA : (A : R) ^ 4 - (A : R) ^ 2 + 1 = 0) (h6 : (A : R) ^ 6 ≠ 1)
    {Lp L0 Li : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (h : IsSkeinTriple (Manifold.Orientation.euclidean 3) Lp L0 Li) :
    SkeinModule.mk (Manifold.Orientation.euclidean 3) R A L0 ≠
        SkeinModule.mk (Manifold.Orientation.euclidean 3) R A Li ∧
      SkeinModule.mk (Manifold.Orientation.euclidean 3) R A Lp ≠
        ((A⁻¹ : Rˣ) : R) • SkeinModule.mk (Manifold.Orientation.euclidean 3) R A L0 +
          (A : R) • SkeinModule.mk (Manifold.Orientation.euclidean 3) R A Li := by
  set a : R := (A : R) with ha
  set b : R := ((A⁻¹ : Rˣ) : R) with hb
  have hab : a * b = 1 := by
    rw [ha, hb, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h6' : a ^ 6 = -1 := by linear_combination (a ^ 2 + 1) * hA
  have hA12 : A ^ 12 = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    linear_combination (a ^ 6 - 1) * h6'
  have hsq : a ^ 2 + b ^ 2 = 1 := by
    linear_combination b ^ 2 * hA + (-(a ^ 3 * b) - a ^ 2 + a * b + 1) * hab
  have hδ : -a ^ 2 - b ^ 2 = -1 := by linear_combination -hsq
  have hκ : ((linkingUnit R A 1 : Rˣ) : R) = -a ^ 3 := by
    simp [linkingUnit, ha]
  have hκ2 : ((linkingUnit R A 1 ^ (2 : ℤ) : Rˣ) : R) = -1 := by
    rw [zpow_ofNat, Units.val_pow_eq_pow_val, hκ]
    linear_combination h6'
  -- the values of the linking functional are units
  have hunit : ∀ L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      IsUnit (linkingValue R A 1 L) := by
    intro L
    unfold linkingValue
    rw [← ha, ← hb, hδ]
    exact ((isUnit_one.neg).pow _).mul ((linkingUnit R A 1).isUnit.pow _)
  have two : (2 : R) ≠ 0 := by
    intro h2
    apply h6
    rw [h6']
    linear_combination -h2
  -- the two smoothings have opposite values
  have hopp : linkingValue R A 1 Li = -linkingValue R A 1 L0 := by
    have tab := h.selfLinking_cases_euclidean
    unfold linkingValue
    rw [← ha, ← hb, hδ]
    rcases tab with ⟨c0, ci, s0, si⟩ | ⟨c0, ci, s0, si⟩ | ⟨c0, ci, s0, si⟩
    · have hs : Li.selfLinking = L0.selfLinking + ((2 : ℤ) : ZMod 4) := by
        rw [s0, si]
        push_cast
        ring
      rw [linkingUnit_pow_val hA12 1 hs, hκ2, show Li.numComponentsB = L0.numComponentsB by omega]
      ring
    · rw [si, ← s0, c0, ci, pow_succ]
      ring
    · rw [si, ← s0, c0, ci, pow_succ]
      ring
  have hne : SkeinModule.mk (Manifold.Orientation.euclidean 3) R A L0 ≠
      SkeinModule.mk (Manifold.Orientation.euclidean 3) R A Li := by
    intro heq
    have h1 := congrArg (linkingFunctional R A hA12) heq
    rw [linkingFunctional_mk, linkingFunctional_mk, hopp] at h1
    have h2 : (2 : R) * linkingValue R A 1 L0 = 0 := by linear_combination h1
    exact two ((hunit L0).mul_left_eq_zero.1 h2)
  refine ⟨hne, fun heq => hne ?_⟩
  -- with the skein relation: `(A - A⁻¹) ([L₀] - [L∞]) = 0`, and `A - A⁻¹` is a unit
  rw [SkeinModule.mk_skeinTriple (Manifold.Orientation.euclidean 3) R A h] at heq
  have hu : (a - b) * (b - a) = 1 := by linear_combination -hsq + 2 * hab
  have h3 : (a - b) • (SkeinModule.mk (Manifold.Orientation.euclidean 3) R A L0 -
      SkeinModule.mk (Manifold.Orientation.euclidean 3) R A Li) = 0 := by
    rw [sub_smul, smul_sub, smul_sub]
    rw [← sub_eq_zero] at heq
    rw [← heq]
    abel
  have h4 := congrArg (fun x => (b - a) • x) h3
  simp only [smul_smul, smul_zero] at h4
  rw [mul_comm, hu, one_smul] at h4
  exact sub_eq_zero.1 h4

end Sides

/-! ### The submodule of relations -/

section Submodule

open Skein.HopfTriple

variable (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ)

/-- The skein expressions of unions with a trivial framed knot lie in the submodule of skein
relations. -/
theorem trivialUnion_mem_skeinSubmodule {L L' : FramedLink I M} (h : IsTrivialUnion o L L') :
    Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) L') 1 +
        ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
          Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) L) 1 ∈
      skeinSubmodule o R A :=
  Submodule.subset_span (Or.inr ⟨L, L', h, rfl⟩)

/-- Outside dimension three there are no skein relations: the submodule of skein relations is
zero. -/
theorem skeinSubmodule_eq_bot_of_finrank_ne (h : Module.finrank ℝ E ≠ 3) :
    skeinSubmodule o R A = ⊥ := by
  refine Submodule.span_eq_bot.mpr fun x hx => ?_
  rcases hx with ⟨Lp, L0, Li, h', -⟩ | ⟨L, L', ⟨φ, hφ, -⟩, -⟩
  · obtain ⟨φ, hφ, -⟩ := h'
    obtain ⟨B, -, -⟩ := hφ.2.1 0
    have h1 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Module.finrank ℝ E := B.finrank_eq
    rw [finrank_euclideanSpace_fin] at h1
    exact absurd h1.symm h
  · obtain ⟨B, -, -⟩ := hφ.2.1 0
    have h1 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Module.finrank ℝ E := B.finrank_eq
    rw [finrank_euclideanSpace_fin] at h1
    exact absurd h1.symm h

/-- Outside dimension three the skein module is the free module on the isotopy classes of framed
links: over a ring which is not zero, two framed links with the same class are isotopic. -/
theorem isotopic_of_mk_eq_of_finrank_ne [Nontrivial R] (h : Module.finrank ℝ E ≠ 3)
    {L L' : FramedLink I M} (hL : SkeinModule.mk o R A L = SkeinModule.mk o R A L') :
    L.IsotopicB L' := by
  have h1 : Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) L) (1 : R) -
      Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) L') 1 ∈ skeinSubmodule o R A :=
    (Submodule.Quotient.eq _).mp hL
  rw [skeinSubmodule_eq_bot_of_finrank_ne o R A h, Submodule.mem_bot] at h1
  exact Quotient.exact (Finsupp.single_left_injective (one_ne_zero (α := R)) (sub_eq_zero.mp h1))

/-- In a Hausdorff manifold with a skein triple, over a ring which is not zero, the submodule of
skein relations is not zero: the skein expression of a skein triple is not zero in the free
module, because its three links do not all lie in one isotopy class. -/
theorem skeinSubmodule_ne_bot [T2Space M] [Nontrivial R] {Lp L0 Li : FramedLink I M}
    (h : IsSkeinTriple o Lp L0 Li) : skeinSubmodule o R A ≠ ⊥ := by
  classical
  intro hbot
  have hmem := skeinTriple_mem_skeinSubmodule o R A h
  rw [hbot, Submodule.mem_bot] at hmem
  -- the coefficients of an expression `a - x b - y c` which is zero in the free module
  have auxa : ∀ (a b c : LinkClass I M) (x y : R), b ≠ a → c ≠ a →
      Finsupp.single a (1 : R) - x • Finsupp.single b 1 - y • Finsupp.single c 1 = 0 →
        (1 : R) = 0 := by
    intro a b c x y hb hc hz
    have hd := DFunLike.congr_fun hz a
    simp [hb, hc] at hd
  have auxb : ∀ (a b c : LinkClass I M) (x y : R), a ≠ b → c ≠ b →
      Finsupp.single a (1 : R) - x • Finsupp.single b 1 - y • Finsupp.single c 1 = 0 →
        x = 0 := by
    intro a b c x y ha hc hz
    have hd := DFunLike.congr_fun hz b
    simpa [Finsupp.single_apply, ha, hc] using hd
  have auxc : ∀ (a b c : LinkClass I M) (x y : R), a ≠ c → b ≠ c →
      Finsupp.single a (1 : R) - x • Finsupp.single b 1 - y • Finsupp.single c 1 = 0 →
        y = 0 := by
    intro a b c x y ha hb hz
    have hd := DFunLike.congr_fun hz c
    simpa [Finsupp.single_apply, ha, hb] using hd
  have key : ∀ {L L' : FramedLink I M}, L.numComponentsB ≠ L'.numComponentsB →
      (Quotient.mk (FramedLink.isotopySetoid I M) L : LinkClass I M) ≠
        Quotient.mk (FramedLink.isotopySetoid I M) L' :=
    fun hne e => hne (Quotient.exact e : FramedLink.IsotopicB _ _).numComponents_eq
  rcases h.numComponents_cases with ⟨c0, ci⟩ | ⟨c0, ci⟩ | ⟨c0, ci⟩
  · exact one_ne_zero (auxa _ _ _ _ _ (key (L := L0) (L' := Lp) (by omega))
      (key (L := Li) (L' := Lp) (by omega)) hmem)
  · exact A.ne_zero (auxb _ _ _ _ _ (key (L := Lp) (L' := L0) (by omega))
      (key (L := Li) (L' := L0) (by omega)) hmem)
  · exact A⁻¹.ne_zero (auxc _ _ _ _ _ (key (L := Lp) (L' := Li) (by omega))
      (key (L := L0) (L' := Li) (by omega)) hmem)

/-- In `ℝ³`, over a ring which is not zero, the submodule of skein relations is not zero. -/
theorem skeinSubmodule_euclidean_ne_bot [Nontrivial R] :
    skeinSubmodule (Manifold.Orientation.euclidean 3) R A ≠ ⊥ :=
  skeinSubmodule_ne_bot _ R A isSkeinTriple_hopf

/-- If `A³ = -1` and the ring is not zero, the submodule of skein relations of a Hausdorff
oriented manifold is not everything. -/
theorem skeinSubmodule_ne_top [T2Space M] [Nontrivial R] (hA : (A : R) ^ 3 = -1) :
    skeinSubmodule o R A ≠ ⊤ := by
  intro htop
  have h0 : SkeinModule.mk o R A (∅ : FramedLink I M) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (htop ▸ Submodule.mem_top)
  have h1 := SkeinModule.augmentation_mk_empty (I := I) (M := M) o R A hA
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

/-- The submodule of skein relations is generated by the two kinds of skein expressions and by
nothing else: a linear map on the free module on the isotopy classes of framed links vanishes on
it if and only if its values on the generators satisfy the skein relation for every skein triple
and the relation for every union with a trivial framed knot. -/
theorem skeinSubmodule_le_ker_iff {N : Type*} [AddCommGroup N] [Module R N]
    (f : (LinkClass I M →₀ R) →ₗ[R] N) :
    skeinSubmodule o R A ≤ LinearMap.ker f ↔
      (∀ Lp L0 Li : FramedLink I M, IsSkeinTriple o Lp L0 Li →
        f (Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) Lp) 1) =
          (A : R) • f (Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) L0) 1) +
            ((A⁻¹ : Rˣ) : R) •
              f (Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) Li) 1)) ∧
      ∀ L L' : FramedLink I M, IsTrivialUnion o L L' →
        f (Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) L') 1) =
          -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
            f (Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) L) 1)) := by
  have auxT : ∀ (a b c : LinkClass I M) (x y : R),
      f (Finsupp.single a (1 : R) - x • Finsupp.single b 1 - y • Finsupp.single c 1) =
        f (Finsupp.single a 1) - x • f (Finsupp.single b 1) - y • f (Finsupp.single c 1) := by
    intro a b c x y
    rw [map_sub, map_sub, map_smul, map_smul]
  have auxU : ∀ (a b : LinkClass I M) (x : R),
      f (Finsupp.single a (1 : R) + x • Finsupp.single b 1) =
        f (Finsupp.single a 1) + x • f (Finsupp.single b 1) := by
    intro a b x
    rw [map_add, map_smul]
  constructor
  · intro h
    refine ⟨fun Lp L0 Li ht => ?_, fun L L' ht => ?_⟩
    · have h1 := (auxT _ _ _ _ _).symm.trans
        (LinearMap.mem_ker.1 (h (skeinTriple_mem_skeinSubmodule o R A ht)))
      rw [sub_sub, sub_eq_zero] at h1
      exact h1
    · have h1 := (auxU _ _ _).symm.trans
        (LinearMap.mem_ker.1 (h (trivialUnion_mem_skeinSubmodule o R A ht)))
      exact eq_neg_of_add_eq_zero_left h1
  · rintro ⟨hs, ht⟩
    refine Submodule.span_le.2 ?_
    rintro x (⟨Lp, L0, Li, h, rfl⟩ | ⟨L, L', h, rfl⟩)
    · refine LinearMap.mem_ker.2 ((auxT _ _ _ _ _).trans ?_)
      rw [hs Lp L0 Li h, sub_sub, sub_self]
    · refine LinearMap.mem_ker.2 ((auxU _ _ _).trans ?_)
      rw [ht L L' h, neg_add_cancel]

/-- The submodule of skein relations of `ℝ³`, for every commutative ring and every unit `A`: in
the free module on the isotopy classes of framed links it is a complement of the line spanned by
the generator of the empty link.  So every element of the free module is, in exactly one way, a
skein relation plus a multiple of the generator of the empty link. -/
theorem isCompl_skeinSubmodule_euclidean :
    IsCompl (skeinSubmodule (Manifold.Orientation.euclidean 3) R A)
      (Submodule.span R
        {Finsupp.single (Quotient.mk (FramedLink.isotopySetoid (𝓡 3) E3) ∅) (1 : R)}) := by
  -- the Kauffman bracket, as a linear form on the free module
  let π : (LinkClass (𝓡 3) E3 →₀ R) →ₗ[R] SkeinModule (Manifold.Orientation.euclidean 3) R A :=
    (skeinSubmodule (Manifold.Orientation.euclidean 3) R A).mkQ
  let g : (LinkClass (𝓡 3) E3 →₀ R) →ₗ[R] R := (SkeinModule.bracketEquiv A).toLinearMap ∘ₗ π
  have hker : ∀ x, x ∈ skeinSubmodule (Manifold.Orientation.euclidean 3) R A ↔ g x = 0 := by
    intro x
    constructor
    · intro hx
      have h0 : π x = 0 := (Submodule.Quotient.mk_eq_zero _).2 hx
      show (SkeinModule.bracketEquiv A) (π x) = 0
      rw [h0, map_zero]
    · intro hx
      have h0 : π x = 0 := (SkeinModule.bracketEquiv A).map_eq_zero_iff.1 hx
      exact (Submodule.Quotient.mk_eq_zero _).1 h0
  have hg : g (Finsupp.single (Quotient.mk (FramedLink.isotopySetoid (𝓡 3) E3) ∅) (1 : R)) = 1 :=
    (SkeinModule.bracketEquiv_mk A ∅).trans (FramedLink.bracket_empty A)
  suffices hsuff : ∀ v : LinkClass (𝓡 3) E3 →₀ R, g v = 1 →
      IsCompl (skeinSubmodule (Manifold.Orientation.euclidean 3) R A) (Submodule.span R {v}) from
    hsuff _ hg
  intro v hv
  refine IsCompl.of_eq ?_ ?_
  · refine (Submodule.eq_bot_iff _).2 ?_
    rintro x ⟨hxS, hxv⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hxv
    have h1 := (hker _).1 hxS
    rw [map_smul, hv, smul_eq_mul, mul_one] at h1
    rw [h1, zero_smul]
  · refine eq_top_iff.2 fun x _ => ?_
    refine Submodule.mem_sup.2 ⟨x - g x • v, (hker _).2 ?_, g x • v,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), sub_add_cancel _ _⟩
    rw [map_sub, map_smul, hv, smul_eq_mul, mul_one, sub_self]

/-- The value of the trivial framed knot modulo the skein relations of `ℝ³`.  For a framed link
`O` whose underlying set is the standard flat annulus and a scalar `c`, the generator of `O`
minus `c` times the generator of the empty link lies in the submodule of skein relations exactly
when `c = -(A² + A⁻²)`. -/
theorem single_annulus_sub_smul_mem_skeinSubmodule_iff {O : Link3}
    (hO : (O : Set E3) = standardAnnulus) (c : R) :
    Finsupp.single (Quotient.mk (FramedLink.isotopySetoid (𝓡 3) E3) O) 1 -
        c • Finsupp.single (Quotient.mk (FramedLink.isotopySetoid (𝓡 3) E3) ∅) 1 ∈
      skeinSubmodule (Manifold.Orientation.euclidean 3) R A ↔
    c = -((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) := by
  have h : IsTrivialUnion (Manifold.Orientation.euclidean 3) ∅ O :=
    ⟨id, isOrientedBall_id, by simp, by simp [hO]⟩
  have hrel := trivialUnion_mem_skeinSubmodule (Manifold.Orientation.euclidean 3) R A h
  have hdis := (isCompl_skeinSubmodule_euclidean R A).disjoint
  -- the same over arbitrary elements `u`, `v` of the free module
  suffices hsuff : ∀ (u : LinkClass (𝓡 3) E3 →₀ R) (e : LinkClass (𝓡 3) E3) (d : R),
      u + d • Finsupp.single e (1 : R) ∈ skeinSubmodule (Manifold.Orientation.euclidean 3) R A →
      Disjoint (skeinSubmodule (Manifold.Orientation.euclidean 3) R A)
        (Submodule.span R {Finsupp.single e (1 : R)}) →
      (u - c • Finsupp.single e (1 : R) ∈ skeinSubmodule (Manifold.Orientation.euclidean 3) R A ↔
        c = -d) from
    hsuff _ _ _ hrel hdis
  intro u e d hu hd
  constructor
  · intro hc
    have hmem : (d + c) • Finsupp.single e (1 : R) ∈
        skeinSubmodule (Manifold.Orientation.euclidean 3) R A := by
      have h3 := Submodule.sub_mem _ hu hc
      have h4 : u + d • Finsupp.single e (1 : R) - (u - c • Finsupp.single e (1 : R)) =
          (d + c) • Finsupp.single e (1 : R) := by
        rw [add_smul]
        abel
      rwa [h4] at h3
    have hzero := Submodule.disjoint_def.1 hd _ hmem
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_zero] at hzero
    exact eq_neg_of_add_eq_zero_right hzero
  · rintro rfl
    rwa [neg_smul, sub_neg_eq_add]

end Submodule

/-! ### Embeddings, disjoint unions and change of coefficients -/

section Functoriality

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}

/-- A smooth injective orientation-preserving map sends skein triples to skein triples: if three
framed links of `M` form a skein triple, so do three framed links of `M'` whose underlying sets
are their images. -/
theorem isSkeinTriple_image [T2Space M'] {j : M → M'} (hj : ContMDiff I I' ∞ j)
    (hinj : Function.Injective j)
    (ho : o.Preserves o' j) {Lp L0 Li : FramedLink I M} (h : IsSkeinTriple o Lp L0 Li)
    {Lp' L0' Li' : FramedLink I' M'} (hp : (Lp' : Set M') = j '' (Lp : Set M))
    (h0 : (L0' : Set M') = j '' (L0 : Set M)) (hi : (Li' : Set M') = j '' (Li : Set M)) :
    IsSkeinTriple o' Lp' L0' Li' := by
  obtain ⟨m, c, hc, hLc⟩ := (∅ : FramedLink I' M').exists_bands
  have hc0 : bandSet c = ∅ := hLc.symm
  exact h.of_image_union hj hinj ho hc (by rw [hc0]; exact disjoint_empty _)
    (by rw [hp, hc0, union_empty]) (by rw [h0, hc0, union_empty]) (by rw [hi, hc0, union_empty])

/-- Functoriality: a smooth injective orientation-preserving map `j : M → M'` induces exactly
one linear map of skein modules which sends the class of every framed link of `M` to the class
of its image, a framed link of `M'`. -/
theorem existsUnique_linearMap_image [T2Space M'] (R : Type*) [CommRing R] (A : Rˣ) {j : M → M'}
    (hj : ContMDiff I I' ∞ j) (hinj : Function.Injective j) (ho : o.Preserves o' j) :
    ∃! f : SkeinModule o R A →ₗ[R] SkeinModule o' R A,
      ∀ (L : FramedLink I M) (L' : FramedLink I' M'), (L' : Set M') = j '' (L : Set M) →
        f (SkeinModule.mk o R A L) = SkeinModule.mk o' R A L' := by
  refine ⟨SkeinModule.map o o' R A j, fun L L' hL' => SkeinModule.map_mk_of_coe_eq hj hinj ho hL',
    fun g hg => ?_⟩
  refine SkeinModule.hom_ext o R A fun L => ?_
  rw [hg L (L.map j) (FramedLink.coe_map hj hinj ho L), SkeinModule.map_mk hj hinj ho]

/-- The submodule of skein relations under an embedding.  A smooth injective
orientation-preserving map `j : M → M'` sends the isotopy class of every framed link `L` of `M`
to the isotopy class of the framed link of `M'` with underlying set `j '' L`, and the map of free
modules induced by this map of classes carries the skein relations of `M` into the skein
relations of `M'`. -/
theorem exists_map_skeinSubmodule_le [T2Space M'] (R : Type*) [CommRing R] (A : Rˣ) {j : M → M'}
    (hj : ContMDiff I I' ∞ j) (hinj : Function.Injective j) (ho : o.Preserves o' j) :
    ∃ g : LinkClass I M → LinkClass I' M',
      (∀ (L : FramedLink I M) (L' : FramedLink I' M'), (L' : Set M') = j '' (L : Set M) →
        g (Quotient.mk (FramedLink.isotopySetoid I M) L) =
          Quotient.mk (FramedLink.isotopySetoid I' M') L') ∧
      (skeinSubmodule o R A).map (Finsupp.lmapDomain R R g) ≤ skeinSubmodule o' R A := by
  classical
  let g : LinkClass I M → LinkClass I' M' :=
    Quotient.lift (fun L : FramedLink I M =>
        (Quotient.mk (FramedLink.isotopySetoid I' M') (L.map j) : LinkClass I' M'))
      (fun L L₁ h => Quotient.sound (FramedLink.IsotopicB.map hj hinj ho h))
  have hg : ∀ (L : FramedLink I M) (L' : FramedLink I' M'), (L' : Set M') = j '' (L : Set M) →
      g (Quotient.mk (FramedLink.isotopySetoid I M) L) =
        Quotient.mk (FramedLink.isotopySetoid I' M') L' := by
    intro L L' hL'
    have e : L.map j = L' := FramedLink.ext ((FramedLink.coe_map hj hinj ho L).trans hL'.symm)
    rw [← e]
    rfl
  -- the two kinds of relators, over arbitrary classes
  have auxT : ∀ (a b c : LinkClass I M) (x y : R),
      Finsupp.single (g a) (1 : R) - x • Finsupp.single (g b) 1 - y • Finsupp.single (g c) 1 ∈
        skeinSubmodule o' R A →
      Finsupp.single a (1 : R) - x • Finsupp.single b 1 - y • Finsupp.single c 1 ∈
        (skeinSubmodule o' R A).comap (Finsupp.lmapDomain R R g) := by
    intro a b c x y hmem
    rw [Submodule.mem_comap, map_sub, map_sub, map_smul, map_smul]
    simpa only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] using hmem
  have auxU : ∀ (a b : LinkClass I M) (x : R),
      Finsupp.single (g a) (1 : R) + x • Finsupp.single (g b) 1 ∈ skeinSubmodule o' R A →
      Finsupp.single a (1 : R) + x • Finsupp.single b 1 ∈
        (skeinSubmodule o' R A).comap (Finsupp.lmapDomain R R g) := by
    intro a b x hmem
    rw [Submodule.mem_comap, map_add, map_smul]
    simpa only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] using hmem
  refine ⟨g, hg, ?_⟩
  rw [Submodule.map_le_iff_le_comap]
  refine Submodule.span_le.mpr ?_
  rintro x (⟨Lp, L0, Li, h, rfl⟩ | ⟨L, L', h, rfl⟩)
  · have h' : IsSkeinTriple o' (Lp.map j) (L0.map j) (Li.map j) :=
      isSkeinTriple_image hj hinj ho h (FramedLink.coe_map hj hinj ho Lp)
        (FramedLink.coe_map hj hinj ho L0) (FramedLink.coe_map hj hinj ho Li)
    exact auxT _ _ _ _ _ (Submodule.subset_span (Or.inl ⟨_, _, _, h', rfl⟩))
  · have h' : IsTrivialUnion o' (L.map j) (L'.map j) :=
      h.of_image_union hj hinj ho (U := ∅) (disjoint_empty _)
        (by rw [FramedLink.coe_map hj hinj ho, union_empty])
        (by rw [FramedLink.coe_map hj hinj ho, union_empty])
    exact auxU _ _ _ (Submodule.subset_span (Or.inr ⟨_, _, h', rfl⟩))

/-- The universal coefficient property: for a homomorphism of commutative rings `R → R'`, the
skein module over `R'` at the image of `A` is the skein module over `R` at `A` tensored with
`R'`, by an isomorphism which is the identity on framed links. -/
theorem exists_linearEquiv_tensorProduct (o : Manifold.Orientation I M) (R : Type*) [CommRing R]
    (A : Rˣ) (R' : Type*) [CommRing R'] [Algebra R R'] :
    ∃ e : TensorProduct R R' (SkeinModule o R A) ≃ₗ[R']
        SkeinModule o R' (Units.map (algebraMap R R' : R →* R') A),
      ∀ (r : R') (L : FramedLink I M), e (r ⊗ₜ[R] SkeinModule.mk o R A L) =
        r • SkeinModule.mk o R' (Units.map (algebraMap R R' : R →* R') A) L :=
  ⟨SkeinModule.baseChangeEquiv o R A R', SkeinModule.baseChangeEquiv_tmul_mk o R A R'⟩

/-- The skein module of a disjoint union is the tensor product of the skein modules of the two
manifolds: the tensor product of the classes of two framed links corresponds to the class of
their union. -/
theorem exists_linearEquiv_sum [T2Space M] {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H M₂]
    [IsManifold I ∞ M₂] [T2Space M₂] (o₁ : Manifold.Orientation I M) (o₂ : Manifold.Orientation I M₂)
    (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ e : TensorProduct R (SkeinModule o₁ R A) (SkeinModule o₂ R A) ≃ₗ[R]
        SkeinModule (o₁.sum o₂) R A,
      ∀ (L₁ : FramedLink I M) (L₂ : FramedLink I M₂) (L : FramedLink I (M ⊕ M₂)),
        (L : Set (M ⊕ M₂)) = Sum.inl '' (L₁ : Set M) ∪ Sum.inr '' (L₂ : Set M₂) →
          e (SkeinModule.mk o₁ R A L₁ ⊗ₜ[R] SkeinModule.mk o₂ R A L₂) =
            SkeinModule.mk (o₁.sum o₂) R A L :=
  ⟨SkeinModule.sumEquiv o₁ o₂ R A, fun _ _ _ h => SkeinModule.sumEquiv_tmul_mk o₁ o₂ R A h⟩

end Functoriality

/-- Only trivial components give relations: the expression of every union with a trivial framed
knot lies in the submodule of skein relations, and the Hopf link of the standard flat annulus and
the ring around it is not the union of the ring with a trivial framed knot. -/
theorem skeinSubmodule_trivialUnion_hopf :
    (∀ (R : Type) [CommRing R] (A : Rˣ)
        (L L' : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))),
      IsTrivialUnion (Manifold.Orientation.euclidean 3) L L' →
        Finsupp.single (Quotient.mk (FramedLink.isotopySetoid _ _) L') 1 +
            ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
              Finsupp.single (Quotient.mk (FramedLink.isotopySetoid _ _) L) 1 ∈
          skeinSubmodule (Manifold.Orientation.euclidean 3) R A) ∧
      ¬IsTrivialUnion (Manifold.Orientation.euclidean 3) annulusRing annulusWithRing :=
  ⟨fun R _ A _ _ h => trivialUnion_mem_skeinSubmodule _ R A h,
    not_isTrivialUnion_annulusWithRing.2⟩

/-- Trivial components bound embedded balls: the expressions of unions with a trivial framed knot
lie in the submodule of skein relations, and the coordinate balls in which those knots lie are
embedded, not merely mapped smoothly and preserving the orientation. -/
theorem skeinSubmodule_trivialUnion_embedded_ball :
    (∀ (R : Type) [CommRing R] (A : Rˣ)
        (L L' : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))),
      IsTrivialUnion (Manifold.Orientation.euclidean 3) L L' →
        Finsupp.single (Quotient.mk (FramedLink.isotopySetoid _ _) L') 1 +
            ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
              Finsupp.single (Quotient.mk (FramedLink.isotopySetoid _ _) L) 1 ∈
          skeinSubmodule (Manifold.Orientation.euclidean 3) R A) ∧
      ¬∀ φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ φ →
          (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) φ →
            IsOrientedBall (Manifold.Orientation.euclidean 3) φ :=
  ⟨fun R _ A _ _ h => trivialUnion_mem_skeinSubmodule _ R A h,
    not_forall_isOrientedBall_of_preserves⟩

end

end Skein.ModuleSanity
