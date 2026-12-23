/-
Tests for decorated singular framed links.
-/
import Canon.Skein.DecoratedSingularLink
import Canon.Skein.Kauffman.Sanity
import Canon.Lemmas.Skein.DecoratedSingularLink
import Canon.Lemmas.Skein.DecoratedSingularLink.QuarterTurn
import Canon.Lemmas.Skein.SingularKinks

/-!
# Tests for decorated singular framed links

A decorated link without double points is a framed link and stands for its class; a decorated link
with a double point stands for the difference of the two decorated links in which that double point
is resolved, in the order that the dot fixes, and these two are the link itself outside the ball of
the double point; another decoration changes the element by a sign.  The singular kink in `ℝ³` is a
decorated link with one double point whose two resolutions, the two kinks, are not isotopic, so it
does not stand for zero; the two crossings of every Kauffman quadruple are the resolutions of a
decorated link, whose element becomes `A - A⁻¹` times the difference of the two smoothings in the
Kauffman bracket skein module, and such links exist in every oriented 3-manifold; the kink itself is
not a singular link with a double point in the cube of its crossing.  A double point lies on the
singular link and on none of its resolutions, different choices of crossings give different framed
links, the coefficients of the element of a decorated link with a double point add up to zero, and
double points exist only in dimension three.  There are decorated links with any number of double
points which do not stand for zero, and with two double points the element is the sum of the four
resolutions with the signs `+ - - +`.  Which band of a double point runs along the first axis of its
cube is immaterial: after a quarter turn of the cube, with the dot changed over, the link stands for
the same element.  In the cube the resolutions are the singular link with the two bands pushed off
their plane near the double point, the band along the first axis upwards if the choice is `true`.
-/

namespace Skein

namespace DecoratedSingularLink

namespace Sanity

open scoped Manifold ContDiff

open Set

open KauffmanSphere (E3)

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-! ### Isotopy classes -/

/-- Two framed links have the same isotopy class exactly when they are isotopic. -/
theorem isotopyClass_eq_iff (L L' : FramedLink I M) :
    L.isotopyClass = L'.isotopyClass ↔ L.IsotopicB L' :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound (s := FramedLink.isotopySetoid I M) h⟩

/-! ### No double points -/

/-- A decorated link without double points is a framed link, its only resolution, and it stands
for the class of that framed link, a basis vector. -/
theorem resolutionSum_of_zero [IsManifold I ∞ M] [T2Space M] (K : DecoratedSingularLink I M 0)
    (ε : Fin 0 → Bool) :
    (K.resolution ε : Set M) = K.carrier ∧
      K.resolutionSum = Finsupp.single (K.resolution ε).isotopyClass 1 :=
  ⟨K.coe_resolution_of_zero ε, K.resolutionSum_of_zero ε⟩

/-- Every framed link is a decorated link without double points, and stands for its class. -/
theorem exists_resolutionSum_eq_single [IsManifold I ∞ M] [T2Space M] (L : FramedLink I M) :
    ∃ K : DecoratedSingularLink I M 0, K.carrier = L ∧
      K.resolutionSum = Finsupp.single L.isotopyClass 1 :=
  ⟨ofFramedLink L, rfl, resolutionSum_ofFramedLink L⟩

/-! ### The recursion -/

/-- **The recursion of the source.**  Resolving the `j`-th double point of a decorated link `K`
with `n + 1` double points in the two ways gives two decorated links with `n` double points,
with the balls and the dots of the other double points unchanged.  Outside the ball of the
double point both are the link `K`; inside it the first is the standard crossing and the second
the crossing with the other strand on top.  The link `K` stands for the difference of the two:
the first minus the second if the dot is true, and the second minus the first if it is false. -/
theorem exists_resolutionSum_eq_sub [IsManifold I ∞ M] [T2Space M]
    (K : DecoratedSingularLink I M (n + 1)) (j : Fin (n + 1)) :
    ∃ Kp Km : DecoratedSingularLink I M n,
      (∀ i, Kp.ball i = K.ball (j.succAbove i) ∧ Km.ball i = K.ball (j.succAbove i)) ∧
      (∀ i, Kp.dot i = K.dot (j.succAbove i) ∧ Km.dot i = K.dot (j.succAbove i)) ∧
      Kp.carrier \ K.ball j '' standardBall = K.carrier \ K.ball j '' standardBall ∧
      Km.carrier \ K.ball j '' standardBall = K.carrier \ K.ball j '' standardBall ∧
      Kp.carrier ∩ K.ball j '' standardBall = K.ball j '' (crossingTangle ∩ standardBall) ∧
      Km.carrier ∩ K.ball j '' standardBall =
        K.ball j '' (oppositeCrossingTangle ∩ standardBall) ∧
      K.resolutionSum = (if K.dot j then (1 : ℂ) else -1) •
        (Kp.resolutionSum - Km.resolutionSum) :=
  ⟨K.resolveAt j true, K.resolveAt j false, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩,
    K.resolveAt_carrier_sdiff j true, K.resolveAt_carrier_sdiff j false,
    sdiff_union_inter_self (image_mono inter_subset_right),
    sdiff_union_inter_self (image_mono inter_subset_right), K.resolutionSum_eq_resolveAt j⟩

/-- A decorated link with one double point stands for the difference of its two resolutions:
the one with the strand along the first axis of the ball on top minus the other one if the dot
is true, and the other way round if the dot is false. -/
theorem resolutionSum_of_one [IsManifold I ∞ M] [T2Space M] (K : DecoratedSingularLink I M 1) :
    K.resolutionSum = (if K.dot 0 then (1 : ℂ) else -1) •
      (Finsupp.single (K.resolution fun _ => true).isotopyClass 1 -
        Finsupp.single (K.resolution fun _ => false).isotopyClass 1) :=
  K.resolutionSum_of_one

/-- A decorated link with two double points stands for the sum of its four resolutions with
the signs `+ - - +`, according as none, one or two of the double points are resolved against
the dots: here for two true dots, and in general up to the sign of the dots. -/
theorem resolutionSum_of_two [IsManifold I ∞ M] [T2Space M] (K : DecoratedSingularLink I M 2) :
    K.resolutionSum =
      ((if K.dot 0 then (1 : ℂ) else -1) * if K.dot 1 then (1 : ℂ) else -1) •
        (Finsupp.single (K.resolution ![true, true]).isotopyClass 1 -
          Finsupp.single (K.resolution ![true, false]).isotopyClass 1 -
          Finsupp.single (K.resolution ![false, true]).isotopyClass 1 +
          Finsupp.single (K.resolution ![false, false]).isotopyClass 1) :=
  K.resolutionSum_of_two

/-! ### The decoration -/

/-- Every choice of dots is a decoration of the singular link, with the same balls and the same
resolutions, and another decoration changes the element that the link stands for by the sign
`-1` for each double point where the dot has changed. -/
theorem exists_resolutionSum_eq_prod_smul [IsManifold I ∞ M] [T2Space M]
    (K : DecoratedSingularLink I M n) (d : Fin n → Bool) :
    ∃ K' : DecoratedSingularLink I M n, K'.carrier = K.carrier ∧ K'.ball = K.ball ∧ K'.dot = d ∧
      K'.resolution = K.resolution ∧
      K'.resolutionSum = (∏ j, if d j = K.dot j then (1 : ℂ) else -1) • K.resolutionSum :=
  ⟨K.withDot d, rfl, rfl, rfl, rfl, K.resolutionSum_withDot d⟩

/-! ### Double points and resolutions -/

/-- In the ball of a double point the singular link is two flat bands crossing in a plane: the
double point and the points `(1, 0, 0)` and `(0, 1, 0)` of the two bands lie on the link, the
point `(1, 1, 0)` of the plane and the point `(0, 0, 1)` above the double point do not. -/
theorem ball_mem_carrier [T2Space M] [IsManifold I ∞ M] (K : DecoratedSingularLink I M n)
    (j : Fin n) :
    K.ball j 0 ∈ K.carrier ∧ K.ball j !₂[1, 0, 0] ∈ K.carrier ∧
      K.ball j !₂[0, 1, 0] ∈ K.carrier ∧ K.ball j !₂[1, 1, 0] ∉ K.carrier ∧
      K.ball j !₂[0, 0, 1] ∉ K.carrier := by
  have hB : ∀ a b c : ℝ, |a| ≤ 3 → |b| ≤ 3 → |c| ≤ 3 → (!₂[a, b, c] : E3) ∈ standardBall := by
    intro a b c ha hb hc k
    fin_cases k <;> simpa
  refine ⟨K.ball_zero_mem_carrier j, ?_, ?_, ?_, ?_⟩
  · rw [K.ball_mem_carrier_iff j (hB 1 0 0 (by norm_num) (by norm_num) (by norm_num))]
    exact Or.inl ⟨by simp, by simp⟩
  · rw [K.ball_mem_carrier_iff j (hB 0 1 0 (by norm_num) (by norm_num) (by norm_num))]
    exact Or.inr ⟨by simp, by simp⟩
  · rw [K.ball_mem_carrier_iff j (hB 1 1 0 (by norm_num) (by norm_num) (by norm_num))]
    rintro (⟨h, -⟩ | ⟨h, -⟩) <;> norm_num at h
  · rw [K.ball_mem_carrier_iff j (hB 0 0 1 (by norm_num) (by norm_num) (by norm_num))]
    rintro (⟨-, h⟩ | ⟨-, h⟩) <;> simp at h

/-- A double point lies on none of the resolutions of the singular link: each of them pushes the
two strands off it. -/
theorem ball_zero_notMem_resolution [IsManifold I ∞ M] [T2Space M] (K : DecoratedSingularLink I M n)
    (ε : Fin n → Bool)
    (j : Fin n) : K.ball j 0 ∉ (K.resolution ε : Set M) :=
  K.ball_zero_notMem_resolution ε j

/-- In the ball of a double point a resolution is the crossing chosen there, and outside the
balls all resolutions are the singular link. -/
theorem resolution_inter_ball [IsManifold I ∞ M] [T2Space M] (K : DecoratedSingularLink I M n)
    (ε : Fin n → Bool) :
    (∀ j, (K.resolution ε : Set M) ∩ K.ball j '' standardBall =
        K.ball j '' ((if ε j then crossingTangle else oppositeCrossingTangle) ∩ standardBall)) ∧
      (K.resolution ε : Set M) \ ⋃ j, K.ball j '' standardBall =
        K.carrier \ ⋃ j, K.ball j '' standardBall :=
  ⟨K.resolution_inter_ball ε, K.resolution_sdiff_iUnion ε⟩

/-- The `2 ^ n` resolutions of a decorated link with `n` double points are different framed
links. -/
theorem resolution_injective [IsManifold I ∞ M] [T2Space M] (K : DecoratedSingularLink I M n) :
    Function.Injective K.resolution :=
  K.resolution_injective

/-- The coefficients of the element that a decorated link with at least one double point stands
for add up to zero; so it is not the class of a framed link. -/
theorem resolutionSum_ne_single [IsManifold I ∞ M] [T2Space M]
    (K : DecoratedSingularLink I M (n + 1)) (c : LinkClass I M) :
    Finsupp.linearCombination ℂ (fun _ : LinkClass I M => (1 : ℂ)) K.resolutionSum = 0 ∧
      K.resolutionSum ≠ Finsupp.single c 1 := by
  refine ⟨K.linearCombination_one_resolutionSum, fun h => ?_⟩
  have h0 := K.linearCombination_one_resolutionSum
  rw [h, Finsupp.linearCombination_single, one_smul] at h0
  exact one_ne_zero h0

/-! ### The cube of a double point -/

/-- The cubes of different double points are apart: the cube of a double point does not contain
another double point. -/
theorem ball_zero_notMem_ball [T2Space M] [IsManifold I ∞ M] (K : DecoratedSingularLink I M n)
    {i j : Fin n} (h : i ≠ j) :
    K.ball i 0 ∉ K.ball j '' standardBall :=
  K.ball_zero_notMem_ball h

/-- **Which band of a double point is called the first is immaterial.**  Turning the cube of the
`j`-th double point by a quarter turn about its third axis, `(x, y, z) ↦ (-y, x, z)`, exchanges
its two bands.  With the dot at that double point changed over, the same singular link becomes
a decorated link with the same resolutions, the two choices at that double point exchanged, and
it stands for the same element. -/
theorem exists_ball_quarterTurn [IsManifold I ∞ M] [T2Space M] (K : DecoratedSingularLink I M n)
    (j : Fin n) :
    ∃ K' : DecoratedSingularLink I M n, K'.carrier = K.carrier ∧
      (∀ p : E3, K'.ball j p = K.ball j !₂[-p 1, p 0, p 2]) ∧ K'.dot j = !K.dot j ∧
      (∀ i, i ≠ j → K'.ball i = K.ball i ∧ K'.dot i = K.dot i) ∧
      (∀ ε, K'.resolution ε = K.resolution (Function.update ε j (!ε j))) ∧
      K'.resolutionSum = K.resolutionSum := by
  refine ⟨K.turnAt j, rfl, fun p => ?_, Function.update_self .., fun i hi =>
    ⟨Function.update_of_ne hi .., Function.update_of_ne hi ..⟩, K.resolution_turnAt j,
    K.resolutionSum_turnAt j⟩
  show Function.update K.ball j (K.ball j ∘ quarterTurn) j p = _
  rw [Function.update_self, Function.comp_apply, quarterTurn_apply]

/-- **The bands are flat, and pushed off the plane only near the double point.**  In the cube of
a double point every resolution, pressed into the plane `z = 0` of the two bands, is the
singular link, and at the points of the cube with `1 ≤ |x|` or `1 ≤ |y|` it is the singular
link itself. -/
theorem resolution_flat [IsManifold I ∞ M] [T2Space M] (K : DecoratedSingularLink I M n)
    (ε : Fin n → Bool) (j : Fin n) :
    K.ball j '' ((fun p : E3 => !₂[p 0, p 1, 0]) ''
        ((if ε j then crossingTangle else oppositeCrossingTangle) ∩ standardBall)) =
      K.carrier ∩ K.ball j '' standardBall ∧
    ∀ p ∈ standardBall, 1 ≤ |p 0| ∨ 1 ≤ |p 1| →
      (K.ball j p ∈ (K.resolution ε : Set M) ↔ K.ball j p ∈ K.carrier) :=
  ⟨K.image_pressFlat_resolution ε j, fun _ hp h => K.ball_mem_resolution_iff_of_one_le ε j hp h⟩

/-- **Which band is on top.**  Over the point `(1/2, 0)` of the band along the first axis of
the cube of a double point, a resolution passes above the plane of the two bands exactly when
its choice at that double point is `true`, and below it exactly when the choice is `false`. -/
theorem exists_ball_half_mem_resolution_iff [IsManifold I ∞ M] [T2Space M]
    (K : DecoratedSingularLink I M n)
    (ε : Fin n → Bool) (j : Fin n) :
    ((∃ z : ℝ, 0 < z ∧ z ≤ 1 ∧ K.ball j !₂[1 / 2, 0, z] ∈ (K.resolution ε : Set M)) ↔
        ε j = true) ∧
      ((∃ z : ℝ, z < 0 ∧ -1 ≤ z ∧ K.ball j !₂[1 / 2, 0, z] ∈ (K.resolution ε : Set M)) ↔
        ε j = false) :=
  ⟨K.exists_pos_ball_mem_resolution_iff ε j, K.exists_neg_ball_mem_resolution_iff ε j⟩

/-! ### Dimension three -/

/-- Double points exist only in manifolds of dimension three. -/
theorem finrank_eq_three [T2Space M] [IsManifold I ∞ M] (K : DecoratedSingularLink I M (n + 1)) :
    Module.finrank ℝ E = 3 :=
  K.finrank_eq_three

/-- The two crossings of a Kauffman quadruple are the two resolutions of a decorated link with
one double point, which stands for their difference. -/
theorem exists_of_isKauffmanQuadruple [T2Space M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}
    {Lp Lm L0 Li : FramedLink I M} (h : IsKauffmanQuadruple o Lp Lm L0 Li) :
    ∃ K : DecoratedSingularLink I M 1, K.dot 0 = true ∧ K.resolution (fun _ => true) = Lp ∧
      K.resolution (fun _ => false) = Lm ∧
      K.resolutionSum = Finsupp.single Lp.isotopyClass 1 - Finsupp.single Lm.isotopyClass 1 :=
  h.exists_decoratedSingularLink

/-- **The double point in the Kauffman bracket skein module.**  At every complex value of `A`,
the element of the decorated link between the two crossings of a Kauffman quadruple is sent by
the quotient map onto the skein module to `A - A⁻¹` times the difference of the classes of the
two smoothings. -/
theorem exists_mkQ_resolutionSum_eq_smul_sub [T2Space M] [IsManifold I ∞ M]
    {o : Manifold.Orientation I M}
    (A : ℂˣ) {Lp Lm L0 Li : FramedLink I M} (h : IsKauffmanQuadruple o Lp Lm L0 Li) :
    ∃ K : DecoratedSingularLink I M 1, K.dot 0 = true ∧ K.resolution (fun _ => true) = Lp ∧
      K.resolution (fun _ => false) = Lm ∧
      ((skeinSubmodule o ℂ A).mkQ K.resolutionSum : SkeinModule o ℂ A) =
        ((A : ℂ) - ((A⁻¹ : ℂˣ) : ℂ)) • (SkeinModule.mk o ℂ A L0 - SkeinModule.mk o ℂ A Li) := by
  obtain ⟨K, hd, hp, hm, hsum⟩ := h.exists_decoratedSingularLink
  refine ⟨K, hd, hp, hm, ?_⟩
  rw [hsum, map_sub]
  show SkeinModule.mk o ℂ A Lp - SkeinModule.mk o ℂ A Lm = _
  rw [SkeinModule.mk_skeinTriple o ℂ A h.isSkeinTriple,
    SkeinModule.mk_skeinTriple o ℂ A h.isSkeinTriple_opposite]
  module

/-- **Decorated links with a double point exist in every oriented 3-manifold**, next to any
framed link: there is one whose two resolutions are different framed links containing the given
link. -/
theorem exists_of_finrank_eq_three [IsManifold I ∞ M] [T2Space M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (L : FramedLink I M) {x : M} (hx : I.IsInteriorPoint x) :
    ∃ K : DecoratedSingularLink I M 1,
      (L : Set M) ⊆ (K.resolution fun _ => true) ∧ (L : Set M) ⊆ (K.resolution fun _ => false) ∧
      K.resolution (fun _ => true) ≠ K.resolution (fun _ => false) := by
  obtain ⟨φ, Lp, Lm, L0, Li, -, -, hq, hp, hm, -, -⟩ :=
    exists_isKauffmanQuadruple_image_union o hE L hx Kink.isKauffmanQuadruple_kink
  obtain ⟨K, -, h1, h2, -⟩ := hq.exists_decoratedSingularLink
  refine ⟨K, ?_, ?_, ?_⟩
  · rw [h1, hp]
    exact subset_union_right
  · rw [h2, hm]
    exact subset_union_right
  · rw [h1, h2]
    exact hq.ne

end General

/-! ### Examples in `ℝ³` and in the plane -/

/-- **The singular kink.**  There is a decorated link with one double point in `ℝ³` whose dot is
true and whose two resolutions are the kink and the kink with the other strand on top.  It
stands for the difference of their classes, which is not zero: the two kinks are not isotopic,
their Kauffman brackets being `A³ (A² + A⁻²)` and `A⁻³ (A² + A⁻²)`. -/
theorem exists_singularKink :
    ∃ K : DecoratedSingularLink 𝓘(ℝ, E3) E3 1, K.dot 0 = true ∧
      K.resolution (fun _ => true) = Kink.kink ∧
      K.resolution (fun _ => false) = Kink.kinkMirror ∧
      K.resolutionSum = Finsupp.single Kink.kink.isotopyClass 1 -
        Finsupp.single Kink.kinkMirror.isotopyClass 1 ∧
      K.resolutionSum ≠ 0 :=
  ⟨Kink.singularKink, Kink.singularKink_dot, Kink.resolution_singularKink_true,
    Kink.resolution_singularKink_false, Kink.resolutionSum_singularKink,
    Kink.resolutionSum_singularKink_ne_zero⟩

/-- **Decorated links with any number of double points.**  For every `n` there is a decorated
link with `n` double points in `ℝ³` which does not stand for zero: `n` singular kinks side by
side, on whose element the linear extension of the Kauffman bracket at `A = 2` takes the value
`(1071 / 32) ^ n`. -/
theorem exists_resolutionSum_ne_zero (n : ℕ) :
    ∃ K : DecoratedSingularLink 𝓘(ℝ, E3) E3 n, K.resolutionSum ≠ 0 :=
  Skein.exists_resolutionSum_ne_zero n

/-- The kink itself, which has a crossing and no double point, is not a decorated singular link
with the cube of its crossing as the ball of a double point: it misses the centre of the
cube. -/
theorem not_exists_carrier_eq_kink :
    ¬ ∃ K : DecoratedSingularLink 𝓘(ℝ, E3) E3 1, K.carrier = Kink.kink ∧ K.ball 0 = Kink.cover := by
  rintro ⟨K, hc, hb⟩
  have h := K.ball_zero_mem_carrier 0
  rw [hc, hb] at h
  exact Kink.cover_zero_notMem_kink h

/-- There are no decorated links with double points in the plane. -/
theorem isEmpty_plane (n : ℕ) :
    IsEmpty (DecoratedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      (n + 1)) :=
  ⟨fun K => by
    have h := K.finrank_eq_three
    rw [finrank_euclideanSpace_fin] at h
    exact absurd h (by norm_num)⟩

end Sanity

end DecoratedSingularLink

end Skein
