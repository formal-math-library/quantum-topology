import Canon.Other.Proofs.Lemmas.KnotPolynomial.BracketInvariance
import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanSkein.Value
import Canon.Other.Proofs.Lemmas.Knot.LinkingNumberDiagram
import Canon.Other.Proofs.Lemmas.Skein.WritheForm.Isotopy

/-!
# The bracket of a framed link in space

At a unit `A` the Kauffman bracket of any blackboard diagram of a framed link in space is one
number, the bracket of the link. It is invariant under isotopy, and links with the same curves
have brackets that differ by the factor `-A³` to the difference of their writhes.
-/

noncomputable section

open LaurentPolynomial
open scoped Manifold ContDiff

namespace Canon.Skein.SpaceBracket

open FrameParity WritheForm

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The ring map that substitutes `A` for the variable of Laurent polynomials. -/
def evalAt : ℤ[T;T⁻¹] →+* R := LaurentPolynomial.eval₂ (Int.castRingHom R) A

lemma evalAt_T (n : ℤ) : evalAt A (T n) = ((A ^ n : Rˣ) : R) := by
  simp [evalAt]

/-- The factor `-A³` of a positive curl. -/
def curlFactor : Rˣ := -(A ^ 3)

open Classical in
/-- The bracket of a planar code at `A`, and zero on the other codes. -/
def diagramValue (D : UnorientedDiagram) : R :=
  if D.IsPlanar then evalAt A D.kauffmanBracket else 0

lemma diagramValue_eq {D : UnorientedDiagram} (h : D.IsPlanar) :
    diagramValue A D = evalAt A D.kauffmanBracket :=
  if_pos h

/-- The bracket of codes is an invariant of regular isotopy with curl factor `-A³`. -/
theorem isRegularInvariant_diagramValue : IsRegularInvariant (curlFactor A) (diagramValue A) where
  invariant D D' hD hD' h := by
    rw [diagramValue_eq A hD, diagramValue_eq A hD',
      (UnorientedDiagram.RegularEquiv.of_move hD hD' h).kauffmanBracket_eq]
  curl D D' c s e hD hD' hk he := by
    rw [diagramValue_eq A hD, diagramValue_eq A hD', hk.kauffmanBracket_eq he, map_mul]
    congr 1
    by_cases hs : (s : ℕ) % 2 = 0
    · rw [if_pos hs, if_pos (Nat.even_iff.2 hs), map_neg, evalAt_T]
      simp [curlFactor]
    · rw [if_neg hs, if_neg (mt Nat.even_iff.1 hs), map_neg, evalAt_T]
      simp [curlFactor]
  eq_zero_of_not_isPlanar D h := if_neg h

/-- Some blackboard diagram of a framed link in space. -/
def someDiagram (L : FramedLink (𝓡 3) E3) : UnorientedDiagram :=
  (toSpatial L).exists_representsFramed.choose.toUnorientedDiagram

lemma someDiagram_representsFramed (L : FramedLink (𝓡 3) E3) :
    (someDiagram L).RepresentsFramed (toSpatial L) :=
  .of_linkDiagram (toSpatial L).exists_representsFramed.choose_spec
    (UnorientedDiagram.isIso_refl _)

/-- The bracket at `A` of a framed link in space. -/
def linkValue (L : FramedLink (𝓡 3) E3) : R := diagramValue A (someDiagram L)

/-- Every blackboard diagram of a link has the bracket of the link. -/
theorem linkValue_eq {L : FramedLink (𝓡 3) E3} {D : UnorientedDiagram}
    (h : D.RepresentsFramed (toSpatial L)) : linkValue A L = diagramValue A D :=
  (isRegularInvariant_diagramValue A).eq_of_representsFramed (someDiagram_representsFramed L) h
    (SpatialFramedLink.isIsotopicUnoriented_refl _)

/-- A family of framed links gives an isotopy of framed links in space that keeps the numbers of
the components. -/
lemma toSpatial_isIsotopicVia_of_family {n : ℕ} {Φ : Fin n → ℝ × ℝ → TangentBundle (𝓡 3) E3}
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3).tangent ∞ (Φ i))
    (hb : ∀ s, IsFramedLinkBand fun i t => Φ i (s, t)) :
    (toSpatial ⟨n, fun i t => Φ i (0, t), hb 0⟩).IsIsotopicVia
      (toSpatial ⟨n, fun i t => Φ i (1, t), hb 1⟩) (Equiv.refl _) := by
  let M : ℝ → SpatialFramedLink := fun u => toSpatial ⟨n, fun i t => Φ i (u, t), hb u⟩
  exact SpatialFramedLink.isIsotopicVia_of_family (F := M 0) (G := M 1) (Equiv.refl _)
    (H := fun i u => (M u).curve i) (W := fun i u => (M u).framing i)
    (fun i => ((Bundle.contMDiff_proj (TangentSpace (𝓡 3) : E3 → Type _)).comp (hs i)).contDiff)
    (fun i => ((contMDiff_snd_tangentBundle_modelSpace (𝕜 := ℝ) E3 (𝓡 3) (n := ∞)).comp
      (hs i)).contDiff)
    (fun i u => (M u).periodic i) (fun i u => (M u).deriv_ne_zero i)
    (fun u i j s t h => (M u).eq_imp i j s t h) (fun i u => (M u).isFraming i)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl

/-- One step of isotopy of framed links is an isotopy of unoriented framed links in space. -/
theorem toSpatial_isIsotopicUnoriented {L L' : FramedLink (𝓡 3) E3} (h : L.IsotopyStep L') :
    (toSpatial L).IsIsotopicUnoriented (toSpatial L') := by
  obtain ⟨e, r, Φ, hs, hb, h0, h1⟩ := h
  obtain ⟨n, b, hLb⟩ := L
  change Fin n → ℝ × ℝ → TangentBundle (𝓡 3) E3 at Φ
  obtain rfl : b = fun i t => Φ i (0, t) := funext fun i => funext fun t => (h0 i t).symm
  have hfam : (toSpatial ⟨n, fun i t => Φ i (0, t), hb 0⟩).IsIsotopic _ :=
    ⟨_, toSpatial_isIsotopicVia_of_family hs hb⟩
  set G := toSpatial ⟨n, fun i t => Φ i (1, t), hb 1⟩
  have h1' : ∀ (i : Fin n) (t : ℝ),
      Φ i (1, t) = L'.band (e i) (if r i = true then -t else t) := h1
  refine hfam.isIsotopicUnoriented.trans ⟨r, e, .refl, fun _ => .id,
    fun (i : Fin n) t => ?_, fun (i : Fin n) => ?_⟩
  · show (if r i then (Φ i (1, -t)).proj else (Φ i (1, t)).proj) = (L'.band (e i) t).proj
    rw [h1', h1']
    cases r i <;> simp
  · have hc : (G.reverseComponents r).curve i = fun t => (toSpatial L').curve (e i) t :=
      funext fun t => by
        show (if r i then (Φ i (1, -t)).proj else (Φ i (1, t)).proj) = (L'.band (e i) t).proj
        rw [h1', h1']
        cases r i <;> simp
    have hw : (G.reverseComponents r).framing i = fun t => (toSpatial L').framing (e i) t :=
      funext fun t => by
        show (if r i then (Φ i (1, -t)).snd else (Φ i (1, t)).snd) = (L'.band (e i) t).snd
        rw [h1', h1']
        cases r i
        · rfl
        · exact congrArg (fun u => ((L'.band (e i) u).2 : E3)) (neg_neg t)
    simp only [AmbientIsotopy.refl, CircleReparam.id, fderiv_fun_id,
      ContinuousLinearMap.coe_id', id_eq, hw]
    exact ((toSpatial L').isFraming (e i)).homotopic_refl

/-- The bracket is invariant under isotopy. -/
theorem linkValue_eq_of_isotopyStep {L L' : FramedLink (𝓡 3) E3} (h : L.IsotopyStep L') :
    linkValue A L = linkValue A L' :=
  (isRegularInvariant_diagramValue A).eq_of_representsFramed (someDiagram_representsFramed L)
    (someDiagram_representsFramed L') (toSpatial_isIsotopicUnoriented h)

/-- Isotopic links have the same bracket. -/
theorem linkValue_eq_of_isIsotopic {L L' : FramedLink (𝓡 3) E3} (h : L.IsIsotopic L') :
    linkValue A L = linkValue A L' := by
  induction h with
  | rel x y h => exact linkValue_eq_of_isotopyStep A h
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The writhe of a diagram of a framed link is the sum of the entries of its linking matrix. -/
lemma writhe_eq_sum_linkingMatrix {G : SpatialFramedLink} {D : LinkDiagram}
    (h : D.RepresentsFramed G) : D.writhe = ∑ i, ∑ j, G.linkingMatrix i j := by
  classical
  rw [h.writhe_eq, G.toLink.two_mul_totalLinkingNumber, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp only [ne_eq, not_true, dite_false, add_zero]
  rw [show G.linkingMatrix i i = G.framingNumber i from dif_pos rfl, add_comm]
  refine congrArg (· + _) (Finset.sum_congr rfl fun j hj => ?_)
  have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  rw [dif_pos hne, show G.linkingMatrix i j = _ from dif_neg hne]

/-- The writhe of a diagram of a link with its own directions. -/
lemma writhe_eq_orientedWrithe {L : FramedLink (𝓡 3) E3} {D : LinkDiagram}
    (h : D.RepresentsFramed (toSpatial L)) : D.writhe = orientedWrithe L 1 :=
  (writhe_eq_sum_linkingMatrix h).trans <| Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ =>
      show _ = (1 : ℤ) * 1 * (toSpatial L).linkingMatrix i j by rw [one_mul, one_mul]

/-- A change of the framings multiplies the bracket by `-A³` to the change of the writhe. -/
theorem linkValue_of_curve_eq {n : ℕ} {b b' : Fin n → ℝ → TangentBundle (𝓡 3) E3}
    (hb : IsFramedLinkBand b) (hb' : IsFramedLinkBand b')
    (h : ∀ i t, (b' i t).proj = (b i t).proj) :
    ((curlFactor A ^ (-orientedWrithe ⟨n, b, hb⟩ 1) : Rˣ) : R) * linkValue A ⟨n, b, hb⟩ =
      ((curlFactor A ^ (-orientedWrithe ⟨n, b', hb'⟩ 1) : Rˣ) : R) *
        linkValue A ⟨n, b', hb'⟩ := by
  obtain ⟨E, hE⟩ := (toSpatial ⟨n, b, hb⟩).exists_representsFramed
  obtain ⟨E', hE'⟩ := (toSpatial ⟨n, b', hb'⟩).exists_representsFramed
  rw [linkValue_eq A (.of_linkDiagram hE (UnorientedDiagram.isIso_refl _)),
    linkValue_eq A (.of_linkDiagram hE' (UnorientedDiagram.isIso_refl _)),
    ← writhe_eq_orientedWrithe hE, ← writhe_eq_orientedWrithe hE']
  refine (isRegularInvariant_diagramValue A).zpow_neg_writhe_mul_eq
    (hE.represents.reidemeisterEquiv hE'.represents ?_)
  exact ⟨Equiv.refl _, .refl, fun _ => .id, fun i t => (h i t).symm⟩

/-- A link without components has bracket `1`. -/
theorem linkValue_of_numComponents_eq_zero {L : FramedLink (𝓡 3) E3}
    (h : L.numComponents = 0) : linkValue A L = 1 := by
  have hD := someDiagram_representsFramed L
  have hn : (someDiagram L).numComponents = 0 := hD.numComponents_eq.trans h
  obtain ⟨hc, hf⟩ := not_or.1 (mt (UnorientedDiagram.numComponents_ne_zero_iff _).2 (not_not.2 hn))
  rw [not_not] at hc hf
  have : IsEmpty (Fin (someDiagram L).numCrossings) := by rw [hc]; infer_instance
  rw [linkValue, diagramValue_eq A hD.isPlanar, UnorientedDiagram.kauffmanBracket,
    UnorientedDiagram.sum_state_eq_of_isEmpty]
  simp [UnorientedDiagram.stateCircles, numClassesUnder, Finset.univ_eq_empty, hc, hf]

end Canon.Skein.SpaceBracket
