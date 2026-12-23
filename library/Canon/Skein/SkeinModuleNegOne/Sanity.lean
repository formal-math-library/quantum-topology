/-
Tests and examples for the Kauffman bracket skein module at `A = -1`.
-/
import Canon.Skein.SkeinModuleNegOne
import Canon.Skein.Module.Sanity
import Canon.Skein.KauffmanBracketSkeinAlgebra.Sanity
import Canon.Lemmas.Skein.CoreTwist

/-!
# Tests for `Skein.SkeinModuleNegOne`

* The link with the skein module at a general parameter.  The underlying vector space of
  `K(M, -1)` is `Skein.SkeinModule` over `ℂ` at the unit `-1`, with the same classes of framed
  links and the same scalar multiplication.
* The relations.  Isotopic framed links have the same class; `[L] + [L₀] + [L∞] = 0`, that is
  `[L] = -[L₀] - [L∞]`, for every skein triple; `[L ⊔ O] = -2 [L]` for every union with a trivial
  framed knot; the classes of framed links span; and `K(M, -1)` is the universal vector space
  with these relations.
* The framing and the crossings do not matter.  A twist of the framing does not change the
  class; two families of bands with the same centre lines give the same class; the two crossings
  which have the same two smoothings give the same class.
* Values.  On a Hausdorff manifold there is a linear form with the value `(-2) ^ k` on every
  framed link with `k` components, so no framed link has class zero.  In `ℝ³` the class of a
  framed link with `k` components is `(-2) ^ k [∅]`: the Hopf link of the tests of the skein
  module is `4 [∅]` and the trivial framed knot is `-2 [∅]`.  The 3-sphere, a compact oriented
  3-manifold, has `K(S³, -1) = ℂ`, with the class of a framed link with `k` components sent to
  `(-2) ^ k`.  For the torus, the skein module at `-1` of the thickened torus carries the skein
  algebra of the torus at `-1`, in which the two curves crossing once have the product
  `-[(z, z)] - [(z, z⁻¹)]` in both orders.
* What fails.  The relations at `A = 1` fail: `[L] ≠ [L₀] + [L∞]` for every skein triple.  The
  relations with the loop value `2` fail: `[L ⊔ O] ≠ 2 [L]`.  Framed links with different numbers
  of components have different classes.
-/

namespace Skein.SkeinModuleNegOneSanity

open scoped Manifold ContDiff

noncomputable section

/-! ### On every manifold -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (o : Manifold.Orientation I M)

/-- The link with the skein module at a general parameter: the underlying type of `K(M, -1)` is
the skein module of `M` over `ℂ` at the unit `-1`, and the class of a framed link is its class
there. -/
theorem carrier_eq_and_mk_eq (L : FramedLink I M) :
    ∃ h : (SkeinModuleNegOne o : Type _) = SkeinModule o ℂ (-1),
      cast h (SkeinModuleNegOne.mk o L) = SkeinModule.mk o ℂ (-1) L :=
  ⟨rfl, rfl⟩

/-- The vector space structure of `K(M, -1)` is that of the skein module: sums and multiples by
complex numbers are the same. -/
theorem add_eq_and_smul_eq (r : ℂ) (x y : SkeinModule o ℂ (-1)) :
    (show SkeinModuleNegOne o from x) + (show SkeinModuleNegOne o from y) =
        (x + y : SkeinModule o ℂ (-1)) ∧
      r • (show SkeinModuleNegOne o from x) = (r • x : SkeinModule o ℂ (-1)) :=
  ⟨rfl, rfl⟩

/-- Isotopic framed links have the same class in `K(M, -1)`. -/
theorem mk_eq_mk_of_isotopic {L L' : FramedLink I M} (h : L.IsotopicB L') :
    SkeinModuleNegOne.mk o L = SkeinModuleNegOne.mk o L' :=
  SkeinModule.mk_eq_of_isotopic o ℂ (-1) h

/-- The crossing relation at `A = -1`: `[L] + [L₀] + [L∞] = 0` for every skein triple. -/
theorem mk_add_mk_add_mk_eq_zero {Lp L0 Li : FramedLink I M} (h : IsSkeinTriple o Lp L0 Li) :
    SkeinModuleNegOne.mk o Lp + SkeinModuleNegOne.mk o L0 + SkeinModuleNegOne.mk o Li = 0 := by
  have key := SkeinModule.mk_skeinTriple o ℂ (-1) h
  simp only [inv_neg_one, Units.val_neg, Units.val_one, neg_smul, one_smul] at key
  show SkeinModule.mk o ℂ (-1) Lp + SkeinModule.mk o ℂ (-1) L0 + SkeinModule.mk o ℂ (-1) Li = 0
  rw [key]
  abel

/-- The crossing relation in the form of the source: `[L] = -[L₀] - [L∞]` for every skein
triple. -/
theorem mk_eq_neg_sub {Lp L0 Li : FramedLink I M} (h : IsSkeinTriple o Lp L0 Li) :
    SkeinModuleNegOne.mk o Lp = -SkeinModuleNegOne.mk o L0 - SkeinModuleNegOne.mk o Li := by
  have key := mk_add_mk_add_mk_eq_zero o h
  rw [add_assoc, add_eq_zero_iff_eq_neg] at key
  rw [key]
  abel

/-- The trivial loop relation at `A = -1`: `[L ⊔ O] = -2 [L]` for every union of a framed link
with a trivial framed knot. -/
theorem mk_eq_neg_two_smul {L L' : FramedLink I M} (h : IsTrivialUnion o L L') :
    SkeinModuleNegOne.mk o L' = (-2 : ℂ) • SkeinModuleNegOne.mk o L := by
  have key := SkeinModule.mk_trivialUnion o ℂ (-1) h
  simp only [inv_neg_one, Units.val_neg, Units.val_one] at key
  show SkeinModule.mk o ℂ (-1) L' = (-2 : ℂ) • SkeinModule.mk o ℂ (-1) L
  rw [key, ← neg_smul]
  norm_num

/-- The classes of framed links span `K(M, -1)`. -/
theorem span_range_mk_eq_top :
    Submodule.span ℂ (Set.range (SkeinModuleNegOne.mk o)) = ⊤ :=
  SkeinModule.span_range_mk o ℂ (-1)

/-- `K(M, -1)` is the universal complex vector space with the two relations.  A function on
framed links with values in a complex vector space which is constant on isotopy classes, has
`f L + f L₀ + f L∞ = 0` for every skein triple and `f (L ⊔ O) = -2 f L` for every union with a
trivial framed knot, is the composition of the class map with exactly one linear map on
`K(M, -1)`. -/
theorem existsUnique_linearMap {N : Type*} [AddCommGroup N] [Module ℂ N]
    (f : FramedLink I M → N)
    (hiso : ∀ L L' : FramedLink I M, L.IsotopicB L' → f L = f L')
    (hskein : ∀ Lp L0 Li : FramedLink I M, IsSkeinTriple o Lp L0 Li → f Lp + f L0 + f Li = 0)
    (htriv : ∀ L L' : FramedLink I M, IsTrivialUnion o L L' → f L' = (-2 : ℂ) • f L) :
    ∃! g : SkeinModuleNegOne o →ₗ[ℂ] N, ∀ L, g (SkeinModuleNegOne.mk o L) = f L := by
  refine ModuleSanity.existsUnique_linearMap o ℂ (-1) f hiso (fun Lp L0 Li h => ?_)
    (fun L L' h => ?_)
  · have key := hskein Lp L0 Li h
    rw [add_assoc, add_eq_zero_iff_eq_neg] at key
    simp only [inv_neg_one, Units.val_neg, Units.val_one, neg_smul, one_smul]
    rw [key]
    abel
  · simp only [inv_neg_one, Units.val_neg, Units.val_one]
    rw [htriv L L' h, ← neg_smul]
    norm_num

/-- The framing does not matter at `A = -1`: a twist of the framing does not change the class of
a framed link. -/
theorem mk_eq_mk_of_isFramingTwist [T2Space M] {L L' : FramedLink I M}
    (h : IsFramingTwist o L L') :
    SkeinModuleNegOne.mk o L' = SkeinModuleNegOne.mk o L := by
  have key := ModuleSanity.mk_framingTwist o ℂ (-1) h
  simp only [Units.val_neg, Units.val_one] at key
  show SkeinModule.mk o ℂ (-1) L' = SkeinModule.mk o ℂ (-1) L
  rw [key, ← neg_smul]
  norm_num

/-- The class of a framed link of a 3-manifold depends only on the link which it frames: two
families of bands with the same centre lines sweep out framed links with the same class in
`K(M, -1)`. -/
theorem mk_eq_mk_of_core_eq [T2Space M] (hE : Module.finrank ℝ E = 3) {n : ℕ}
    {b b' : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (hcore : ∀ i s, b' i (s, 0) = b i (s, 0)) {L L' : FramedLink I M}
    (hL : (L : Set M) = bandSet b) (hL' : (L' : Set M) = bandSet b') :
    SkeinModuleNegOne.mk o L' = SkeinModuleNegOne.mk o L := by
  obtain ⟨k, hk⟩ := exists_zpow_smul_mk_eq_of_core_eq o hE ℂ (-1) hb hb' hcore hL hL'
  have h1 : -((-1 : ℂˣ) ^ 3) = 1 := by
    rw [show ((-1 : ℂˣ) ^ 3) = -1 from Odd.neg_one_pow (by decide), neg_neg]
  rw [h1, one_zpow, Units.val_one, one_smul] at hk
  exact hk

/-- The crossings do not matter at `A = -1`: two framed links which have a crossing in the same
ball with the same two smoothings, taken in the two orders, have the same class. -/
theorem mk_eq_mk_of_crossing_change {Lp Lm L0 Li : FramedLink I M}
    (h : IsSkeinTriple o Lp L0 Li) (h' : IsSkeinTriple o Lm Li L0) :
    SkeinModuleNegOne.mk o Lp = SkeinModuleNegOne.mk o Lm := by
  rw [mk_eq_neg_sub o h, mk_eq_neg_sub o h']
  abel

/-- On a Hausdorff manifold there is a linear form on `K(M, -1)` with the value `(-2) ^ k` on
every framed link with `k` components. -/
theorem exists_linearMap_neg_two_pow_card [T2Space M] :
    ∃ ε : SkeinModuleNegOne o →ₗ[ℂ] ℂ, ∀ L : FramedLink I M,
      ε (SkeinModuleNegOne.mk o L) = (-2) ^ Nat.card (ConnectedComponents (L : Set M)) :=
  ModuleSanity.exists_linearMap_neg_two_pow_card o ℂ

/-- On a Hausdorff manifold no framed link has class zero in `K(M, -1)`; in particular the class
of the empty link is not zero, and `K(M, -1)` is not the zero space. -/
theorem mk_ne_zero [T2Space M] (L : FramedLink I M) : SkeinModuleNegOne.mk o L ≠ 0 := by
  obtain ⟨ε, hε⟩ := exists_linearMap_neg_two_pow_card o
  intro h
  have h1 := hε L
  rw [h, map_zero] at h1
  exact pow_ne_zero _ (by norm_num) h1.symm

/-- On a Hausdorff manifold, framed links with different numbers of components have different
classes in `K(M, -1)`. -/
theorem mk_ne_mk_of_card_ne [T2Space M] {L L' : FramedLink I M}
    (h : Nat.card (ConnectedComponents (L : Set M)) ≠
      Nat.card (ConnectedComponents (L' : Set M))) :
    SkeinModuleNegOne.mk o L ≠ SkeinModuleNegOne.mk o L' := by
  obtain ⟨ε, hε⟩ := exists_linearMap_neg_two_pow_card o
  intro heq
  have h1 := hε L
  rw [heq, hε L'] at h1
  have h2 := congrArg (fun z : ℂ => ‖z‖) h1
  simp only [norm_pow, norm_neg, Complex.norm_ofNat] at h2
  exact h (pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) h2.symm)

/-- The relation of the parameter `A = 1` fails in `K(M, -1)`: on a Hausdorff manifold,
`[L] ≠ [L₀] + [L∞]` for every skein triple. -/
theorem mk_ne_add_of_isSkeinTriple [T2Space M] {Lp L0 Li : FramedLink I M}
    (h : IsSkeinTriple o Lp L0 Li) :
    SkeinModuleNegOne.mk o Lp ≠ SkeinModuleNegOne.mk o L0 + SkeinModuleNegOne.mk o Li := by
  obtain ⟨ε, hε⟩ := exists_linearMap_neg_two_pow_card o
  intro heq
  have key := mk_add_mk_add_mk_eq_zero o h
  rw [heq] at key
  have h1 := congrArg ε key
  rw [map_add, map_add, map_add, map_zero, hε L0, hε Li] at h1
  have hp : ((-2 : ℂ)) ^ Nat.card (ConnectedComponents (Lp : Set M)) ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  rcases h.numComponents_cases with ⟨h0, hi⟩ | ⟨h0, hi⟩ | ⟨h0, hi⟩
  · have e0 : Nat.card (ConnectedComponents (L0 : Set M)) =
        Nat.card (ConnectedComponents (Li : Set M)) := by
      unfold FramedLink.numComponentsB at h0 hi
      omega
    rw [e0] at h1
    exact pow_ne_zero (Nat.card (ConnectedComponents (Li : Set M))) (by norm_num : (-2 : ℂ) ≠ 0)
      (by linear_combination h1 / 4)
  · unfold FramedLink.numComponentsB at h0 hi
    rw [h0, hi, pow_succ] at h1
    exact hp (by linear_combination -h1 / 2)
  · unfold FramedLink.numComponentsB at h0 hi
    rw [h0, hi, pow_succ] at h1
    exact hp (by linear_combination -h1 / 2)

/-- The relation with the loop value `2` fails in `K(M, -1)`: on a Hausdorff manifold,
`[L ⊔ O] ≠ 2 [L]` for every union of a framed link with a trivial framed knot. -/
theorem mk_ne_two_smul_of_isTrivialUnion [T2Space M] {L L' : FramedLink I M}
    (h : IsTrivialUnion o L L') :
    SkeinModuleNegOne.mk o L' ≠ (2 : ℂ) • SkeinModuleNegOne.mk o L := by
  intro heq
  rw [mk_eq_neg_two_smul o h] at heq
  have h4 : (4 : ℂ) • SkeinModuleNegOne.mk o L = 0 := by
    have h5 : (2 : ℂ) • SkeinModuleNegOne.mk o L - (-2 : ℂ) • SkeinModuleNegOne.mk o L = 0 :=
      sub_eq_zero.2 heq.symm
    rw [← sub_smul] at h5
    norm_num at h5
    rw [h5, smul_zero]
  rcases smul_eq_zero.1 h4 with h0 | h0
  · norm_num at h0
  · exact mk_ne_zero o L h0

end General

/-! ### Values in `ℝ³`, in the 3-sphere and over the torus -/

section Values

open Skein.HopfTriple

/-- In `ℝ³` the class of a framed link with `k` components is `(-2) ^ k` times the class of the
empty link. -/
theorem mk_eq_pow_smul_mk_empty_euclidean
    (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    SkeinModuleNegOne.mk (Manifold.Orientation.euclidean 3) L =
      ((-2 : ℂ) ^ Nat.card (ConnectedComponents (L : Set (EuclideanSpace ℝ (Fin 3))))) •
        SkeinModuleNegOne.mk (Manifold.Orientation.euclidean 3) ∅ := by
  obtain ⟨ε, hε⟩ := exists_linearMap_neg_two_pow_card (Manifold.Orientation.euclidean 3)
  have hmem : SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ (-1) L ∈
      Submodule.span ℂ {SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ (-1) ∅} := by
    rw [SkeinModule.span_mk_empty]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
  have hc' : c • SkeinModuleNegOne.mk (Manifold.Orientation.euclidean 3) ∅ =
      SkeinModuleNegOne.mk (Manifold.Orientation.euclidean 3) L := hc
  have h1 := congrArg ε hc'
  have h0 := hε ∅
  rw [show Nat.card (ConnectedComponents
      ((∅ : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)))) = 0
      from FramedLink.numComponents_empty, pow_zero] at h0
  rw [map_smul, hε L, h0, smul_eq_mul, mul_one] at h1
  rw [← hc', h1]

/-- `K(ℝ³, -1)` is the field of complex numbers: there is a linear equivalence which sends the
class of a framed link with `k` components to `(-2) ^ k`. -/
theorem exists_linearEquiv_euclidean :
    ∃ e : SkeinModuleNegOne (Manifold.Orientation.euclidean 3) ≃ₗ[ℂ] ℂ,
      ∀ L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
        e (SkeinModuleNegOne.mk (Manifold.Orientation.euclidean 3) L) =
          (-2) ^ Nat.card (ConnectedComponents (L : Set (EuclideanSpace ℝ (Fin 3)))) := by
  obtain ⟨e, he⟩ : ∃ e : SkeinModuleNegOne (Manifold.Orientation.euclidean 3) ≃ₗ[ℂ] ℂ,
      e (SkeinModuleNegOne.mk (Manifold.Orientation.euclidean 3) ∅) = 1 :=
    ModuleSanity.exists_linearEquiv_euclidean ℂ (-1)
  refine ⟨e, fun L => ?_⟩
  rw [mk_eq_pow_smul_mk_empty_euclidean L, map_smul, he, smul_eq_mul, mul_one]

/-- The Hopf link of `ℝ³` and its two smoothings, a skein triple: in `K(ℝ³, -1)` the class of the
Hopf link is minus the sum of the classes of the two framed knots, and it is `4 [∅]`, while each
of the two framed knots has class `-2 [∅]`. -/
theorem mk_hopf :
    SkeinModuleNegOne.mk (Manifold.Orientation.euclidean 3) plusLink =
        -SkeinModuleNegOne.mk (Manifold.Orientation.euclidean 3) zeroLink -
          SkeinModuleNegOne.mk (Manifold.Orientation.euclidean 3) inftyLink ∧
      SkeinModuleNegOne.mk (Manifold.Orientation.euclidean 3) plusLink =
        (4 : ℂ) • SkeinModuleNegOne.mk (Manifold.Orientation.euclidean 3) ∅ ∧
      SkeinModuleNegOne.mk (Manifold.Orientation.euclidean 3) zeroLink =
        (-2 : ℂ) • SkeinModuleNegOne.mk (Manifold.Orientation.euclidean 3) ∅ ∧
      SkeinModuleNegOne.mk (Manifold.Orientation.euclidean 3) inftyLink =
        (-2 : ℂ) • SkeinModuleNegOne.mk (Manifold.Orientation.euclidean 3) ∅ := by
  have hp : Nat.card (ConnectedComponents (plusLink : Set (EuclideanSpace ℝ (Fin 3)))) = 2 :=
    FramedLink.numComponents_eq isBandFamily_plusBands rfl
  have h0 : Nat.card (ConnectedComponents (zeroLink : Set (EuclideanSpace ℝ (Fin 3)))) = 1 :=
    FramedLink.numComponents_eq isBandFamily_zeroBands rfl
  have hi : Nat.card (ConnectedComponents (inftyLink : Set (EuclideanSpace ℝ (Fin 3)))) = 1 :=
    FramedLink.numComponents_eq isBandFamily_inftyBands rfl
  refine ⟨mk_eq_neg_sub _ ModuleSanity.isSkeinTriple_hopf, ?_, ?_, ?_⟩
  · rw [mk_eq_pow_smul_mk_empty_euclidean plusLink, hp]
    norm_num
  · rw [mk_eq_pow_smul_mk_empty_euclidean zeroLink, h0, pow_one]
  · rw [mk_eq_pow_smul_mk_empty_euclidean inftyLink, hi, pow_one]

/-- The Hopf link and the framed knots obtained by smoothing its crossing have different classes
in `K(ℝ³, -1)`. -/
theorem mk_hopf_ne :
    SkeinModuleNegOne.mk (Manifold.Orientation.euclidean 3) plusLink ≠
        SkeinModuleNegOne.mk (Manifold.Orientation.euclidean 3) zeroLink ∧
      SkeinModuleNegOne.mk (Manifold.Orientation.euclidean 3) plusLink ≠
        SkeinModuleNegOne.mk (Manifold.Orientation.euclidean 3) inftyLink := by
  have hp : Nat.card (ConnectedComponents (plusLink : Set (EuclideanSpace ℝ (Fin 3)))) = 2 :=
    FramedLink.numComponents_eq isBandFamily_plusBands rfl
  have h0 : Nat.card (ConnectedComponents (zeroLink : Set (EuclideanSpace ℝ (Fin 3)))) = 1 :=
    FramedLink.numComponents_eq isBandFamily_zeroBands rfl
  have hi : Nat.card (ConnectedComponents (inftyLink : Set (EuclideanSpace ℝ (Fin 3)))) = 1 :=
    FramedLink.numComponents_eq isBandFamily_inftyBands rfl
  exact ⟨mk_ne_mk_of_card_ne _ (by rw [hp, h0]; norm_num),
    mk_ne_mk_of_card_ne _ (by rw [hp, hi]; norm_num)⟩

/-- The trivial framed knot of `ℝ³`, the standard flat annulus, has the class `-2 [∅]` in
`K(ℝ³, -1)`. -/
theorem mk_standardAnnulus {O : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hO : (O : Set (EuclideanSpace ℝ (Fin 3))) = standardAnnulus) :
    SkeinModuleNegOne.mk (Manifold.Orientation.euclidean 3) O =
      (-2 : ℂ) • SkeinModuleNegOne.mk (Manifold.Orientation.euclidean 3) ∅ :=
  mk_eq_neg_two_smul _ ⟨id, isOrientedBall_id, by simp, by simp [hO]⟩

/-- A compact oriented 3-manifold.  For the 3-sphere, the unit sphere of `ℝ⁴` with either
orientation, `K(S³, -1)` is the field of complex numbers: there is a linear equivalence which
sends the class of the empty link to `1` and the class of every framed link with `k` components
to `(-2) ^ k`. -/
theorem exists_linearEquiv_sphere
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ e : SkeinModuleNegOne o ≃ₗ[ℂ] ℂ, e (SkeinModuleNegOne.mk o ∅) = 1 ∧
      ∀ L : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        e (SkeinModuleNegOne.mk o L) = (-2) ^ Nat.card (ConnectedComponents
          (L : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) := by
  obtain ⟨e, he'⟩ : ∃ e : SkeinModuleNegOne o ≃ₗ[ℂ] ℂ, e (SkeinModuleNegOne.mk o ∅) = 1 :=
    ModuleSanity.exists_linearEquiv_sphere ℂ (-1) o
  obtain ⟨ε, hε⟩ := exists_linearMap_neg_two_pow_card o
  refine ⟨e, he', fun L => ?_⟩
  have h0 := hε ∅
  rw [show Nat.card (ConnectedComponents
      ((∅ : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
        Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) = 0
      from FramedLink.numComponents_empty, pow_zero] at h0
  have hx : SkeinModuleNegOne.mk o L =
      e (SkeinModuleNegOne.mk o L) • SkeinModuleNegOne.mk o ∅ := by
    apply e.injective
    rw [map_smul, he', smul_eq_mul, mul_one]
  have h1 := congrArg ε hx
  rw [map_smul, hε L, h0, smul_eq_mul, mul_one] at h1
  exact h1.symm

/-- The 3-sphere has an orientation, so that the test on `K(S³, -1)` is not empty. -/
theorem nonempty_orientation_sphere :
    Nonempty (Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
  ModuleSanity.nonempty_orientation_sphere

/-- A thickened surface: the skein module at `-1` of the thickening of an oriented surface is
the underlying vector space of the Kauffman bracket skein algebra of the surface at `-1`, with
the same classes of framed links, and so it is an algebra under stacking. -/
theorem carrier_eq_skeinAlgebra {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
    (o : Manifold.Orientation I F) (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    ∃ h : (SkeinModuleNegOne (thickenedOrientation o) : Type _) =
        (KauffmanBracketSkeinAlgebra o ℂ (-1) : Type _),
      cast h (SkeinModuleNegOne.mk (thickenedOrientation o) L) =
        KauffmanBracketSkeinAlgebra.mk o ℂ (-1) L :=
  ⟨rfl, rfl⟩

/-- The torus at `A = -1`.  In the skein algebra of the torus `Circle × Circle` at `-1`, whose
underlying vector space is the skein module at `-1` of the thickened torus, the classes of the
vertical annuli over the curves `{(z, 1)}` and `{(1, z)}`, which cross once, have the product
`-[(z, z)] - [(z, z⁻¹)]` in both orders; in particular they commute. -/
theorem mk_mul_mk_torus
    {L₁ L₂ Lp Lm : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)}
    (h₁ : (L₁ : Set ((Circle × Circle) × ℝ)) =
      (Set.range fun z : Circle => (z, (1 : Circle))) ×ˢ Set.Icc (-1 : ℝ) 1)
    (h₂ : (L₂ : Set ((Circle × Circle) × ℝ)) =
      (Set.range fun z : Circle => ((1 : Circle), z)) ×ˢ Set.Icc (-1 : ℝ) 1)
    (hp : (Lp : Set ((Circle × Circle) × ℝ)) =
      (Set.range fun z : Circle => (z, z)) ×ˢ Set.Icc (-1 : ℝ) 1)
    (hm : (Lm : Set ((Circle × Circle) × ℝ)) =
      (Set.range fun z : Circle => (z, z⁻¹)) ×ˢ Set.Icc (-1 : ℝ) 1) :
    KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation ℂ (-1) L₁ *
          KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation ℂ (-1) L₂ =
        -KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation ℂ (-1) Lp -
          KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation ℂ (-1) Lm ∧
      KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation ℂ (-1) L₂ *
          KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation ℂ (-1) L₁ =
        -KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation ℂ (-1) Lp -
          KauffmanBracketSkeinAlgebra.mk Surface.torusOrientation ℂ (-1) Lm := by
  have k₁ := KauffmanBracketSkeinAlgebraSanity.mk_mul_mk_torus ℂ (-1) h₁ h₂ hp hm
  have k₂ := KauffmanBracketSkeinAlgebraSanity.mk_mul_mk_torus_swap ℂ (-1) h₁ h₂ hp hm
  simp only [inv_neg_one, Units.val_neg, Units.val_one, neg_smul, one_smul] at k₁ k₂
  refine ⟨by rw [k₁]; abel, by rw [k₂]; abel⟩

/-- The torus at `A = -1`, with its framed links.  The thickened torus has framed links which are
the vertical annuli of heights `[-1, 1]` over the curves `{(z, 1)}`, `{(1, z)}`, `{(z, z)}` and
`{(z, z⁻¹)}`.  In `K((Circle × Circle) × ℝ, -1)`, read as the skein algebra of the torus at `-1`,
the class of the first times the class of the second is `-[(z, z)] - [(z, z⁻¹)]` in both orders,
and none of the four classes is zero. -/
theorem exists_torus_mk_mul_mk :
    ∃ (L₁ L₂ Lp Lm : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ))
      (h : (SkeinModuleNegOne (thickenedOrientation Surface.torusOrientation) : Type _) =
        (KauffmanBracketSkeinAlgebra Surface.torusOrientation ℂ (-1) : Type _)),
      (L₁ : Set ((Circle × Circle) × ℝ)) =
        (Set.range fun z : Circle => (z, (1 : Circle))) ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      (L₂ : Set ((Circle × Circle) × ℝ)) =
        (Set.range fun z : Circle => ((1 : Circle), z)) ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      (Lp : Set ((Circle × Circle) × ℝ)) =
        (Set.range fun z : Circle => (z, z)) ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      (Lm : Set ((Circle × Circle) × ℝ)) =
        (Set.range fun z : Circle => (z, z⁻¹)) ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      cast h (SkeinModuleNegOne.mk (thickenedOrientation Surface.torusOrientation) L₁) *
          cast h (SkeinModuleNegOne.mk (thickenedOrientation Surface.torusOrientation) L₂) =
        -cast h (SkeinModuleNegOne.mk (thickenedOrientation Surface.torusOrientation) Lp) -
          cast h (SkeinModuleNegOne.mk (thickenedOrientation Surface.torusOrientation) Lm) ∧
      cast h (SkeinModuleNegOne.mk (thickenedOrientation Surface.torusOrientation) L₂) *
          cast h (SkeinModuleNegOne.mk (thickenedOrientation Surface.torusOrientation) L₁) =
        -cast h (SkeinModuleNegOne.mk (thickenedOrientation Surface.torusOrientation) Lp) -
          cast h (SkeinModuleNegOne.mk (thickenedOrientation Surface.torusOrientation) Lm) ∧
      SkeinModuleNegOne.mk (thickenedOrientation Surface.torusOrientation) L₁ ≠ 0 ∧
      SkeinModuleNegOne.mk (thickenedOrientation Surface.torusOrientation) L₂ ≠ 0 ∧
      SkeinModuleNegOne.mk (thickenedOrientation Surface.torusOrientation) Lp ≠ 0 ∧
      SkeinModuleNegOne.mk (thickenedOrientation Surface.torusOrientation) Lm ≠ 0 := by
  obtain ⟨L₁, L₂, Lp, Lm, h₁, h₂, hp, hm⟩ := KauffmanBracketSkeinAlgebraSanity.exists_torus_links
  exact ⟨L₁, L₂, Lp, Lm, rfl, h₁, h₂, hp, hm, (mk_mul_mk_torus h₁ h₂ hp hm).1,
    (mk_mul_mk_torus h₁ h₂ hp hm).2, mk_ne_zero _ L₁, mk_ne_zero _ L₂, mk_ne_zero _ Lp,
    mk_ne_zero _ Lm⟩

/-- The 3-sphere, with an orientation: for some orientation of the unit sphere of `ℝ⁴` there is a
linear equivalence of `K(S³, -1)` with `ℂ` which sends the class of the empty link to `1`. -/
theorem exists_orientation_linearEquiv_sphere :
    ∃ (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (e : SkeinModuleNegOne o ≃ₗ[ℂ] ℂ), e (SkeinModuleNegOne.mk o ∅) = 1 := by
  obtain ⟨o⟩ := nonempty_orientation_sphere
  obtain ⟨e, he, -⟩ := exists_linearEquiv_sphere o
  exact ⟨o, e, he⟩

end Values

end

end Skein.SkeinModuleNegOneSanity
