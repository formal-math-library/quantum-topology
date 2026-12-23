import Canon.Published2.KauffmanBracket.Space
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.ComponentEquiv
import Canon.Lemmas.Diagram.LinkOfCode
import Canon.Lemmas.Diagram.Orientable
import Canon.Lemmas.Diagram.PlaneNatural
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Export.Skein.BlackboardBracket
import Canon.Lemmas.LinkPoly.JonesBridge
import Canon.Lemmas.Skein.Bracket.TwistedUnknot
import Canon.Published2.KauffmanBracket.Diagram
import Mathlib.Data.ZMod.Basic

/-!
# Tests of the Kauffman bracket of framed links of space

* The rules: the value `1` on the empty link, the skein relation, the value of a trivial component
  and the invariance under isotopy, and these determine the Kauffman bracket.
* A positive twist of the framing multiplies it by the curl factor.
* On a framed link with a blackboard diagram it is the Kauffman bracket of the diagram, and every
  code is such a diagram.
* Values: the trivial framed knot and its positive twist, which are told apart, and the two
  trefoils with their blackboard framings, told apart at `A = 2` modulo `101`.
* The 3-sphere: the inverse stereographic projection carries the one bracket to the other.
-/

namespace Published2.KauffmanBracket.SpaceSanity

open Skein _root_.Diagram
open scoped Manifold

variable {R : Type*} [CommRing R]

/-- Euclidean 3-space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-! ### The linear form -/

/-- Every element of the skein module of `ℝ³` is its value times the class of the empty link. -/
theorem spaceBracket_smul_empty (A : Rˣ)
    (x : SkeinModule (Manifold.Orientation.euclidean 3) R A) :
    spaceBracket A x • SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅ = x :=
  (LinearEquiv.ofBijective _ (bijective_toSpanSingleton_mk_empty A)).apply_symm_apply x

/-- The value at the class of the empty link is `1`. -/
theorem spaceBracket_mk_empty (A : Rˣ) :
    spaceBracket A (SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅) = 1 := by
  have h := (LinearEquiv.ofBijective _ (bijective_toSpanSingleton_mk_empty A)).symm_apply_apply 1
  rwa [LinearEquiv.ofBijective_apply, LinearMap.toSpanSingleton_apply, one_smul] at h

/-- A linear form with the value `1` at the class of the empty link is the Kauffman bracket. -/
theorem eq_spaceBracket (A : Rˣ) (f : SkeinModule (Manifold.Orientation.euclidean 3) R A →ₗ[R] R)
    (hf : f (SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅) = 1) :
    f = spaceBracket A := by
  ext x
  have h := congrArg f (spaceBracket_smul_empty A x)
  rwa [map_smul, hf, smul_eq_mul, mul_one, eq_comm] at h

/-- The Kauffman bracket is the linear form of the library that is given by state sums. -/
theorem spaceBracket_eq_bracket (A : Rˣ) : spaceBracket A = SkeinModule.bracket A :=
  (eq_spaceBracket A _ (by rw [SkeinModule.bracket_mk, FramedLink.bracket_empty])).symm

/-! ### The rules for framed links -/

/-- The value of a framed link is given by the state sum of a code, corrected by the framing. -/
theorem linkValue_eq_bracket (A : Rˣ) (L : FramedLink (𝓡 3) E3) : linkValue A L = L.bracket A := by
  rw [linkValue, spaceBracket_eq_bracket, SkeinModule.bracket_mk]

/-- The skein relation, the value of a further trivial component and the value of the empty
link. -/
theorem linkValue_rules (A : Rˣ) :
    (∀ Lp L0 Li : FramedLink (𝓡 3) E3, IsSkeinTriple (Manifold.Orientation.euclidean 3) Lp L0 Li →
      linkValue A Lp = A * linkValue A L0 + ((A⁻¹ : Rˣ) : R) * linkValue A Li) ∧
    (∀ L L' : FramedLink (𝓡 3) E3, IsTrivialUnion (Manifold.Orientation.euclidean 3) L L' →
      linkValue A L' = (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) * linkValue A L) ∧
    linkValue A (∅ : FramedLink (𝓡 3) E3) = 1 := by
  simp only [linkValue_eq_bracket]
  exact ⟨fun _ _ _ h => h.bracket_eq A, fun _ _ h => h.bracket_eq A, FramedLink.bracket_empty A⟩

/-- Isotopic framed links have the same value. -/
theorem linkValue_of_isotopic (A : Rˣ) {L L' : FramedLink (𝓡 3) E3} (h : L.IsotopicB L') :
    linkValue A L = linkValue A L' := by
  rw [linkValue_eq_bracket, linkValue_eq_bracket, h.bracket_eq A]

/-- An isotopy invariant of framed links with the three rules is the Kauffman bracket. -/
theorem eq_linkValue_of_rules (A : Rˣ) (f : FramedLink (𝓡 3) E3 → R)
    (hiso : ∀ L L', L.IsotopicB L' → f L = f L')
    (hskein : ∀ Lp L0 Li, IsSkeinTriple (Manifold.Orientation.euclidean 3) Lp L0 Li →
      f Lp = A * f L0 + ((A⁻¹ : Rˣ) : R) * f Li)
    (hunion : ∀ L L', IsTrivialUnion (Manifold.Orientation.euclidean 3) L L' →
      f L' = (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) * f L)
    (hempty : f ∅ = 1) : f = linkValue A := by
  have h3 : ∀ L L', IsTrivialUnion (Manifold.Orientation.euclidean 3) L L' →
      f L' = -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • f L) := by
    intro L L' h
    rw [hunion L L' h, smul_eq_mul]
    ring
  have h := eq_spaceBracket A
    (SkeinModule.lift (Manifold.Orientation.euclidean 3) R A f hiso hskein h3)
    (by rw [SkeinModule.lift_mk, hempty])
  funext L
  rw [linkValue, ← h, SkeinModule.lift_mk]

/-- A positive twist of the framing multiplies the value by the curl factor. -/
theorem linkValue_of_isFramingTwist (A : Rˣ) {L L' : FramedLink (𝓡 3) E3}
    (h : IsFramingTwist (Manifold.Orientation.euclidean 3) L L') :
    linkValue A L' = curlFactor A * linkValue A L := by
  rw [linkValue_eq_bracket, linkValue_eq_bracket, h.bracket_eq A, curlFactor, Units.val_neg,
    Units.val_pow_eq_pow_val]

/-! ### Blackboard diagrams -/

/-- **The value of a framed link is the bracket of its blackboard diagram.**  Let the code `P` be a
diagram of the framed link `K`, with components and fields, whose blackboard framing is that of `K`.
Then the framed link swept out by the bands of half-width `w` along `K` has the value of `P`. -/
theorem linkValue_eq_diagramValue (A : Rˣ) {n : ℕ} {K : Knot.FramedLink E3 n} {P : PD}
    {o : P.Orientation} {e : P.Component ≃ Fin n} (h : P.IsBlackboardDiagramOf o K e) {w : ℝ}
    (hw : 0 < w) (hb : IsBandFamily (𝓡 3) (K.bandOfWidth w)) {L : FramedLink (𝓡 3) E3}
    (hL : (L : Set E3) = bandSet (K.bandOfWidth w)) : linkValue A L = diagramValue A P := by
  have h1 := Export.bracket_thread_of_isBlackboardDiagramOf A h hw hb fun _ => 1
  simp only [Polynomial.Chebyshev.S_one] at h1
  have h2 : threadFamily (Manifold.Orientation.euclidean 3) A
      (fun _ => (Polynomial.X : Polynomial R)) (K.bandOfWidth w) =
        SkeinModule.mk (Manifold.Orientation.euclidean 3) R A L := by
    refine (threadSum_X _).trans ?_
    rw [← cable_one hb L hL]
    rfl
  have h3 : LinkPoly.multiBracket P (fun _ => Polynomial.X) = LinkPoly.kauffmanBracket P :=
    (LinkPoly.sum_piFinset_prod_coeff_mul_bracketAt_cable_X _ P).trans
      (LinkPoly.kauffmanBracket_eq_of_iso P.cable_one_iso)
  rw [h2, h3] at h1
  rw [linkValue, spaceBracket_eq_bracket, h1, diagramValue]

/-- Every code is such a diagram: there is a framed link of `ℝ³` which has, at every unit of every
commutative ring, the value of the code. -/
theorem exists_linkValue_eq_diagramValue (P : PD) :
    ∃ L : FramedLink (𝓡 3) E3, ∀ (R : Type) [CommRing R] (A : Rˣ),
      linkValue A L = diagramValue A P := by
  obtain ⟨o⟩ := P.nonempty_orientation
  obtain ⟨k, L, D, ⟨comp, par, hm⟩, K, -, hproj⟩ := P.exists_isDiagramOf o
  obtain ⟨e, he⟩ := hm.exists_componentEquiv
  obtain ⟨ε, hε, hfam⟩ := (horizontalFramed _ hproj.deriv_horizontal).exists_pos_isBandFamily
  refine ⟨⟨bandSet ((horizontalFramed _ hproj.deriv_horizontal).bandOfWidth ε), k, _,
    hfam ε hε le_rfl, rfl⟩, fun R _ A => ?_⟩
  exact linkValue_eq_diagramValue (e := e) A
    ⟨_, D, comp, par, Knot.FramedLink.IsotopicB.refl _,
      ⟨hproj, fun _ _ => ⟨rfl, inner_leftNormal_self _⟩⟩, hm, he⟩ hε (hfam ε hε le_rfl) rfl

/-! ### Values -/

/-- A trivial framed knot has the value `-A ^ 2 - A⁻¹ ^ 2`. -/
theorem linkValue_of_isTrivialKnot (A : Rˣ) {K : FramedLink (𝓡 3) E3}
    (h : IsTrivialKnot (Manifold.Orientation.euclidean 3) K) :
    linkValue A K = -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 := by
  rw [linkValue_eq_bracket, h.bracket_eq A]

/-- The unit `2` of the integers modulo `101`, with the inverse `51`. -/
def two : (ZMod 101)ˣ := ⟨2, 51, by decide, by decide⟩

/-- The value of the empty link at `A = 2` modulo `101`. -/
theorem linkValue_two_empty : linkValue two (∅ : FramedLink (𝓡 3) E3) = 1 :=
  (linkValue_rules two).2.2

/-- A positive twist of the framing multiplies the value at `A = 2` modulo `101` by `-8`. -/
theorem linkValue_two_of_isFramingTwist (L L' : FramedLink (𝓡 3) E3)
    (h : IsFramingTwist (Manifold.Orientation.euclidean 3) L L') :
    linkValue two L' = -8 * linkValue two L := by
  rw [linkValue_of_isFramingTwist two h, show (curlFactor two : ZMod 101) = -8 by decide]

/-- A framed link and its positive twist with the values `-17 / 4` and `34` at `A = 2` modulo
`101`: the value depends on the framing. -/
theorem exists_isFramingTwist_linkValue_two :
    ∃ L L' : FramedLink (𝓡 3) E3, IsFramingTwist (Manifold.Orientation.euclidean 3) L L' ∧
      linkValue two L = -17 * 51 ^ 2 ∧ linkValue two L' = 34 := by
  obtain ⟨L, L', h, hA⟩ := exists_isFramingTwist_bracket_eq
  refine ⟨L, L', h, ?_, ?_⟩
  · rw [linkValue_eq_bracket, (hA _ two).1]
    decide
  · rw [linkValue_eq_bracket, (hA _ two).2]
    decide

/-- Two framed links, drawn by the standard diagrams of the trefoils, with different values at
`A = 2` modulo `101`: the value tells mirror images apart. -/
theorem exists_linkValue_trefoils_ne :
    ∃ L L' : FramedLink (𝓡 3) E3, linkValue two L = diagramValue two Example.trefoilLeft ∧
      linkValue two L' = diagramValue two Example.trefoilRight ∧
      linkValue two L ≠ linkValue two L' := by
  obtain ⟨L, hL⟩ := exists_linkValue_eq_diagramValue Example.trefoilLeft
  obtain ⟨L', hL'⟩ := exists_linkValue_eq_diagramValue Example.trefoilRight
  refine ⟨L, L', hL _ two, hL' _ two, ?_⟩
  rw [hL _ two, hL' _ two, diagramValue, diagramValue, LinkPoly.eval₂_kauffmanBracket,
    LinkPoly.eval₂_kauffmanBracket]
  decide

/-! ### The 3-sphere -/

/-- Every element of the skein module of the 3-sphere is its value times the class of the empty
link. -/
theorem sphereBracket_smul_empty
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (A : Rˣ)
    (x : SkeinModule o R A) : sphereBracket o A x • SkeinModule.mk o R A ∅ = x :=
  (LinearEquiv.ofBijective _ (bijective_toSpanSingleton_mk_empty_sphere o A)).apply_symm_apply x

/-- The value at the class of the empty link of the 3-sphere is `1`. -/
theorem sphereBracket_mk_empty
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (A : Rˣ) :
    sphereBracket o A (SkeinModule.mk o R A ∅) = 1 := by
  have h := (LinearEquiv.ofBijective _
    (bijective_toSpanSingleton_mk_empty_sphere o A)).symm_apply_apply 1
  rwa [LinearEquiv.ofBijective_apply, LinearMap.toSpanSingleton_apply, one_smul] at h

/-- The value of the empty link of the 3-sphere at `A = 2` modulo `101`. -/
theorem sphereBracket_two_mk_empty
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    sphereBracket o two (SkeinModule.mk o (ZMod 101) two ∅) = 1 :=
  sphereBracket_mk_empty o two

/-- **Space in the sphere.**  For every orientation of the 3-sphere there is an inverse
stereographic projection, followed by a reflection of `ℝ³` if the sign `ε` is `-1`, which carries
every framed link of `ℝ³` to one of the 3-sphere with the same value. -/
theorem exists_sphereBracket_mk_map
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (A : Rˣ) :
    ∃ ε : ℝ, ε * ε = 1 ∧ ∀ L : FramedLink (𝓡 3) E3,
      sphereBracket o A (SkeinModule.mk o R A (L.map (signedStereoInv ε))) = linkValue A L := by
  obtain ⟨f, ε, hε, hf, h⟩ := SkeinModule.exists_linearEquiv_sphere (R := R) o A
  refine ⟨ε, hε, fun L => ?_⟩
  have h1 := congrArg f (sphereBracket_smul_empty o A (SkeinModule.mk o R A
    (L.map (signedStereoInv ε))))
  rw [map_smul, hf, h, smul_eq_mul, mul_one] at h1
  rw [h1, linkValue_eq_bracket]

end Published2.KauffmanBracket.SpaceSanity
