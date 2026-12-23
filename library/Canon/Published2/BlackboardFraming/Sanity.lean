import Canon.Published2.BlackboardFraming
import Canon.Lemmas.CGP.ZeroFramedClosure
import Canon.Lemmas.Diagram.BlackboardWrithe
import Canon.Lemmas.Knot.FramedSelfLinking
import Canon.Lemmas.Knot.FramedTwistLinking
import Canon.Lemmas.Skein.KauffmanFraming
import Canon.Published2.KauffmanBracket.Diagram.Sanity
import Canon.Published2.KauffmanBracket.Space.Sanity

/-!
# Tests of the blackboard framing

* The framed points of a framed link form the lift of its projection exactly when the link lies in
  the plane `z = 0` and has the blackboard framing.
* The number of twists against the blackboard framing exists for a link without vertical tangent
  lines, and for no other one, and it is unique.  It is `0` for the blackboard framing, full twists
  of the field add to it, and it is the sum of the self-linking numbers minus the writhes of the
  components of a diagram.
* The Kauffman bracket of a framed link is that of its diagram times the curl factor to this number.
-/

namespace Published2.BlackboardFraming.Sanity

open Set Knot _root_.Diagram
open scoped Manifold

/-- Euclidean 3-space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-! ### The lift of a planar set -/

/-- The framed points of the lift. -/
theorem mem_planarLift_iff (X : Set (EuclideanSpace ℝ (Fin 2))) (q : E3 × E3) :
    q ∈ planarLift X ↔ !₂[q.1 0, q.1 1] ∈ X ∧ q.1 2 = 0 ∧ q.2 = !₂[0, 0, 1] := by
  have he : (EuclideanSpace.single 2 1 : E3) = !₂[0, 0, 1] := by
    ext j
    fin_cases j <;> simp
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, rfl, he⟩
    convert hx using 1
    ext j
    fin_cases j <;> rfl
  · rintro ⟨hx, h0, h1⟩
    refine ⟨_, hx, Prod.ext ?_ (he.trans h1.symm)⟩
    ext j
    fin_cases j
    · rfl
    · rfl
    · exact h0.symm

/-- The set is recovered from its lift. -/
theorem planarLift_injective : Function.Injective planarLift := by
  intro X Y h
  ext x
  have hx : ∀ Z, x ∈ Z ↔ ((!₂[x 0, x 1, 0], !₂[0, 0, 1]) : E3 × E3) ∈ planarLift Z := by
    intro Z
    rw [mem_planarLift_iff]
    have : (!₂[x 0, x 1] : EuclideanSpace ℝ (Fin 2)) = x := by
      ext j
      fin_cases j <;> rfl
    simp [this]
  rw [hx X, hx Y, h]

/-- The framed points of the framed link `K` form the lift of its projection exactly when `K` lies
in the plane `z = 0` and carries the blackboard framing. -/
theorem framedPoints_eq_planarLift_iff {n : ℕ} (K : FramedLink E3 n) :
    {q : E3 × E3 | ∃ i t, q = (K.toFun i t, K.framing i t)} =
        planarLift {x | ∃ i t, x = !₂[K.toFun i t 0, K.toFun i t 1]} ↔
      K.IsBlackboard ∧ ∀ i t, K.toFun i t 2 = 0 := by
  have he : (EuclideanSpace.single 2 1 : E3) = !₂[0, 0, 1] := by
    ext j
    fin_cases j <;> simp
  constructor
  · intro h
    have h1 : ∀ i t, K.toFun i t 2 = 0 ∧ K.framing i t = !₂[0, 0, 1] := fun i t =>
      ((mem_planarLift_iff _ (K.toFun i t, K.framing i t)).1 (h.subset ⟨i, t, rfl⟩)).2
    exact ⟨fun i t => (h1 i t).2.trans he.symm, fun i t => (h1 i t).1⟩
  · rintro ⟨hb, h0⟩
    ext q
    rw [mem_planarLift_iff]
    constructor
    · rintro ⟨i, t, rfl⟩
      exact ⟨⟨i, t, rfl⟩, h0 i t, (hb i t).trans he⟩
    · rintro ⟨⟨i, t, hx⟩, hz, hv⟩
      refine ⟨i, t, Prod.ext ?_ (hv.trans (he.symm.trans (hb i t).symm))⟩
      ext j
      fin_cases j
      · exact congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) hx
      · exact congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) hx
      · exact hz.trans (h0 i t).symm

/-! ### The twists against the blackboard framing -/

variable {n : ℕ} {K : FramedLink E3 n}

/-- A framed knot has only one self-linking number. -/
theorem isSelfLinkingNumber_unique {J : FramedLink E3 1} {z z' : ℤ} (h : J.IsSelfLinkingNumber z)
    (h' : J.IsSelfLinkingNumber z') : z = z' := by
  obtain ⟨ε, hε, h⟩ := h.exists_linkingIntegral_pushoff_eq
  obtain ⟨ε', hε', h'⟩ := h'.exists_linkingIntegral_pushoff_eq
  have e := (h (min ε ε') (lt_min hε hε') (min_le_left _ _)).symm.trans
    (h' (min ε ε') (lt_min hε hε') (min_le_right _ _))
  have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  exact_mod_cast mul_left_cancel₀ hpi e

/-- The components of a framed link have self-linking numbers. -/
theorem exists_isSelfLinkingNumber (K : FramedLink E3 n) :
    ∃ k : Fin n → ℤ, ∀ i, (K.component i).IsSelfLinkingNumber (k i) := by
  obtain ⟨k, ε, hε, h⟩ := K.exists_int_forall_linkingIntegral_pushoff
  exact ⟨k, fun i => K.exists_pos_forall_link_pushoff i hε fun δ h0 h1 => (h δ h0 h1 i).1⟩

/-- There is at most one number of twists. -/
theorem isFramingShift_unique {t t' : ℤ} (h : IsFramingShift K t) (h' : IsFramingShift K t') :
    t = t' := by
  obtain ⟨B, k, b, hB, hBK, hk, hb, rfl⟩ := h
  obtain ⟨B', k', b', hB', hBK', hk', hb', rfl⟩ := h'
  obtain rfl := hB.eq hB' (hBK.trans hBK'.symm)
  exact Finset.sum_congr rfl fun i _ => by
    rw [isSelfLinkingNumber_unique (hk i) (hk' i), isSelfLinkingNumber_unique (hb i) (hb' i)]

/-- There is a number of twists exactly when no tangent line of the link is vertical. -/
theorem exists_isFramingShift_iff (K : FramedLink E3 n) :
    (∃ t, IsFramingShift K t) ↔
      ∀ i t (c : ℝ), EuclideanSpace.single 2 (1 : ℝ) ≠ c • deriv (K.toFun i) t := by
  constructor
  · rintro ⟨t, B, -, -, hB, hBK, -⟩ i s c
    have h := hB.not_tangent i s c
    rwa [show B.toFun i = K.toFun i from congrArg (fun L => L i) hBK] at h
  · intro h
    obtain ⟨k, hk⟩ := exists_isSelfLinkingNumber K
    obtain ⟨b, hb⟩ := exists_isSelfLinkingNumber (FramedLink.blackboard K.toLink _ h)
    exact ⟨_, _, k, b, FramedLink.isBlackboard_blackboard K.toLink h, rfl, hk, hb, rfl⟩

/-- The blackboard framing has no twists. -/
theorem isFramingShift_zero (hK : K.IsBlackboard) : IsFramingShift K 0 := by
  obtain ⟨k, hk⟩ := exists_isSelfLinkingNumber K
  exact ⟨K, k, k, hK, rfl, hk, hk, by simp⟩

/-- Adding `m i` positive full twists to the field about the component `i`, for every `i`, adds
their sum. -/
theorem isFramingShift_twist {t : ℤ} (h : IsFramingShift K t) (m : Fin n → ℤ) :
    IsFramingShift (K.twist m) (t + ∑ i, m i) := by
  obtain ⟨B, k, b, hB, hBK, hk, hb, rfl⟩ := h
  refine ⟨B, fun i => k i + m i, b, hB, hBK, fun i => ?_, hb, ?_⟩
  · obtain ⟨ε, hε, h⟩ := (hk i).exists_linkingIntegral_pushoff_eq
    obtain ⟨ε', hε', h'⟩ := K.exists_pos_forall_linkingIntegral_pushoff_twist m
    refine (K.twist m).exists_pos_forall_link_pushoff i (lt_min hε hε') fun δ h0 h1 => ?_
    have e := h' δ h0 (h1.trans (min_le_right _ _)) i
    have e' : linkingIntegral (K.toFun i) (K.pushoff i δ) = 4 * Real.pi * k i :=
      h δ h0 (h1.trans (min_le_left _ _))
    rw [e'] at e
    refine e.trans ?_
    push_cast
    ring
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- The plane circle with its blackboard framing twisted `m` times has `m` twists. -/
theorem exists_isFramingShift_unknot (m : ℤ) :
    ∃ K : FramedLink E3 1, K.toLink = unknot ∧ IsFramingShift K m := by
  have h := isFramingShift_twist (isFramingShift_zero (K := verticalUnknot) fun _ _ => rfl)
    fun _ => m
  exact ⟨_, rfl, by simpa using h⟩

/-- One positive twist does not count `-1`. -/
theorem not_isFramingShift_twist_unknot :
    ¬ IsFramingShift (verticalUnknot.twist fun _ => 1) (-1) := fun h => by
  have h1 := isFramingShift_twist (isFramingShift_zero (K := verticalUnknot) fun _ _ => rfl)
    fun _ => 1
  simpa using isFramingShift_unique h h1

/-- The right-handed trefoil with its blackboard framing has no twists, although its self-linking
number is `3`. -/
theorem isFramingShift_rightTrefoil (K : FramedLink E3 1) (hK : K.IsBlackboard)
    (h : K.toLink = rightTrefoil) : IsFramingShift K 0 ∧ K.IsSelfLinkingNumber 3 := by
  refine ⟨isFramingShift_zero hK, ?_⟩
  obtain ⟨ε, hε, he⟩ :=
    FramedLink.exists_pos_linkingIntegral_pushoff_rightTrefoil_of_isBlackboard hK h
  exact K.exists_pos_forall_link_pushoff 0 (half_pos hε) fun δ h0 h1 =>
    (he δ h0 (h1.trans_lt (half_lt_self hε))).trans (by norm_num)

/-! ### Diagrams and the Kauffman bracket -/

/-- For a link with a regular projection the number of twists is the sum over the components of the
self-linking number minus the writhe of the curve of the component in the diagram. -/
theorem isFramingShift_of_isProjectionOf {D : PlaneDiagram n} (hD : D.IsProjectionOf K.toLink)
    {k : Fin n → ℤ} (hk : ∀ i, (K.component i).IsSelfLinkingNumber (k i)) :
    IsFramingShift K (∑ i, (k i - ∑ᶠ p ∈ D.overCrossings i i, D.localWrithe p)) := by
  refine ⟨FramedLink.blackboard K.toLink vertical hD.vertical_ne_smul_deriv, k, _,
    fun _ _ => rfl, rfl, hk, fun i => ?_, rfl⟩
  obtain ⟨u, hu, h⟩ := hD.exists_pos_linkingIntegral_self_add_vertical i
  exact FramedLink.exists_pos_forall_link_pushoff _ i (half_pos hu) fun ε h0 h1 =>
    h ε h0 (h1.trans_lt (half_lt_self hu))

/-- **The Kauffman bracket of a framed link from any diagram.**  Let `t` be the number of twists of
the framing of `K` against the blackboard framing, and let `P` be the code of a diagram to which `K`
projects.  Then the bracket of the framed link swept out by the bands along `K` is `(-A ^ 3) ^ t`
times the bracket of `P`. -/
theorem linkValue_bandLink {R : Type*} [CommRing R] (A : Rˣ) {t : ℤ} (ht : IsFramingShift K t)
    {D : PlaneDiagram n} (hD : D.IsProjectionOf K.toLink) {P : PD} {o : P.Orientation}
    (hP : P.Presents o D) {w : ℝ} (hw : 0 < w) (hb : Skein.IsBandFamily (𝓡 3) (K.bandOfWidth w)) :
    KauffmanBracket.linkValue A (K.bandLink w hb) =
      ((KauffmanBracket.curlFactor A ^ t : Rˣ) : R) * KauffmanBracket.diagramValue A P := by
  obtain ⟨k, hk⟩ := exists_isSelfLinkingNumber K
  have hcode : Skein.KauffmanSphere.IsCode (K.bandLink w hb) P := by
    refine ⟨n, K.bandOfWidth w, hb, o, rfl, ?_⟩
    rw [Skein.KauffmanSphere.coreLink, K.toLink_ofBands_bandOfWidth hb]
    exact ⟨D, hP, hD.isDiagramOf⟩
  have hf : (K.bandLink w hb).framing = ∑ i, k i := by
    choose e he h using fun i => (hk i).exists_linkingIntegral_pushoff_eq
    obtain ⟨ε, hε, hεw, hεe⟩ := exists_pos_le_forall_le e he hw
    have h1 := K.framing_bandLink hb hw hε hεw
    have h2 : ∀ i, linkingIntegral (K.toFun i) (K.pushoff i ε) = 4 * Real.pi * k i :=
      fun i => h i ε hε (hεe i)
    rw [Finset.sum_congr rfl fun i _ => h2 i, ← Finset.mul_sum] at h1
    have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
    exact_mod_cast mul_left_cancel₀ hpi h1
  have ht' : t = (K.bandLink w hb).framing - LinkPoly.KauffmanDescent.selfWrithe P := by
    rw [isFramingShift_unique ht (isFramingShift_of_isProjectionOf hD hk), Finset.sum_sub_distrib,
      hP.sum_finsum_overCrossings_eq hD, hf]
  rw [KauffmanBracket.SpaceSanity.linkValue_eq_bracket,
    Skein.FramedLink.bracket_eq_of_isCode A hcode, ← ht',
    KauffmanBracket.DiagramSanity.diagramValue_eq_bracketAt]
  rfl

end Published2.BlackboardFraming.Sanity
