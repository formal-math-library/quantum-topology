import Canon.Other.Proofs.Lemmas.Knot.FramingReversal
import Canon.Other.Proofs.Lemmas.Skein.WritheForm.Basic

/-!
# The sum over directions of the writhes is invariant under isotopy

A family of framed links keeps the linking matrix; renumbering permutes it, and reversing a
component changes the signs of its row and column.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.WritheForm

open FrameParity

/-- The Gauss integral of two loops, either of them perhaps run backwards. -/
lemma gaussLinkingIntegral_comp_directions {γ δ : ℝ → E3} (h : AreDisjointLoops γ δ) (a b : Bool) :
    gaussLinkingIntegral (fun t => γ (if a then -t else t)) (fun t => δ (if b then -t else t)) =
      ((((if a then -1 else 1 : ℤˣ) * if b then -1 else 1 : ℤˣ) : ℤ) : ℝ) *
        gaussLinkingIntegral γ δ := by
  have h₁ := h.symm.comp_neg_right
  have e₁ : gaussLinkingIntegral (fun t => γ (-t)) δ = -gaussLinkingIntegral γ δ := by
    rw [gaussLinkingIntegral_comm h₁, gaussLinkingIntegral_comp_neg_right h.symm,
      gaussLinkingIntegral_comm h]
  cases a <;> cases b <;>
    simp [e₁, gaussLinkingIntegral_comp_neg_right h, h.gaussLinkingIntegral_comp_neg]

section Family

variable {n : ℕ} {Φ : Fin n → ℝ × ℝ → TangentBundle (𝓡 3) E3}

/-- A smooth family of framed links keeps the linking matrix. -/
lemma linkingMatrix_family (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3).tangent ∞ (Φ i))
    (hb : ∀ s, IsFramedLinkBand fun i t => Φ i (s, t)) (i j : Fin n) :
    (toSpatial ⟨n, fun i t => Φ i (1, t), hb 1⟩).linkingMatrix i j =
      (toSpatial ⟨n, fun i t => Φ i (0, t), hb 0⟩).linkingMatrix i j := by
  let M : ℝ → SpatialFramedLink := fun s => toSpatial ⟨n, fun i t => Φ i (s, t), hb s⟩
  have hx : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => (Φ k p).proj := fun k =>
    ((Bundle.contMDiff_proj (TangentSpace (𝓡 3) : E3 → Type _)).comp (hs k)).contDiff
  rcases eq_or_ne i j with rfl | hij
  · rw [show (M 1).linkingMatrix i i = (M 1).framingNumber i from dif_pos rfl,
      show (M 0).linkingMatrix i i = (M 0).framingNumber i from dif_pos rfl]
    refine (M 1).framingNumber_eq_of_hasPushOffLinking i (HasPushOffLinking.of_family
      (Γ := fun u => (M u).curve i) (W := fun u => (M u).framing i) (hx i)
      (((contMDiff_snd_tangentBundle_modelSpace (𝕜 := ℝ) E3 (𝓡 3) (n := ∞)).comp
        (hs i)).contDiff) (fun u => (M u).periodic i) (fun u s t e => ((M u).eq_imp i i s t e).2)
      (fun u => (M u).deriv_ne_zero i) (fun u => (M u).isFraming i) ?_)
    exact (M 0).hasPushOffLinking_framingNumber i
  · rw [show (M 1).linkingMatrix i j = (M 1).toLink.linkingNumber hij from dif_neg hij,
      show (M 0).linkingMatrix i j = (M 0).toLink.linkingNumber hij from dif_neg hij]
    refine linkingNumber_eq_of_eq_intCast _ (Eq.trans ?_
      (linkingNumber_cast ((M 0).toLink.areDisjointLoops hij)).symm)
    exact gaussLinkingIntegral_eq_of_homotopy (Γ := fun u => (M u).curve i)
      (Δ := fun u => (M u).curve j) (hx i).continuous
      (contDiff_deriv_snd (f := fun u => (M u).curve i) (hx i)).continuous (hx j).continuous
      (contDiff_deriv_snd (f := fun u => (M u).curve j) (hx j)).continuous
      (fun u => (M u).toLink.areDisjointLoops hij) 1 0

end Family

variable {L L' : FramedLink (𝓡 3) E3}

/-- The linking matrix of a link with renumbered and perhaps reversed components. -/
lemma linkingMatrix_of_band_eq (e : Fin L.numComponents ≃ Fin L'.numComponents)
    (r : Fin L.numComponents → Bool)
    (h : ∀ i t, L.band i t = L'.band (e i) (if r i then -t else t))
    (i j : Fin L.numComponents) :
    (toSpatial L).linkingMatrix i j =
      (((if r i then -1 else 1 : ℤˣ) * if r j then -1 else 1 : ℤˣ) : ℤ) *
        (toSpatial L').linkingMatrix (e i) (e j) := by
  set G := toSpatial L'
  have hc : ∀ k, (toSpatial L).curve k = fun t => G.curve (e k) (if r k then -t else t) :=
    fun k => funext fun t => congrArg Bundle.TotalSpace.proj (h k t)
  rcases eq_or_ne i j with rfl | hij
  · rw [show (toSpatial L).linkingMatrix i i = (toSpatial L).framingNumber i from dif_pos rfl,
      show G.linkingMatrix (e i) (e i) = G.framingNumber (e i) from dif_pos rfl,
      ← pow_two, Int.units_sq, Units.val_one, one_mul]
    refine (toSpatial L).framingNumber_eq_of_hasPushOffLinking i ?_
    rw [hc i, show (toSpatial L).framing i = fun t => G.framing (e i) (if r i then -t else t) from
      funext fun t => congrArg (fun p : TangentBundle (𝓡 3) E3 => (p.2 : E3)) (h i t)]
    cases r i
    · simpa using G.hasPushOffLinking_framingNumber (e i)
    · simpa using (G.hasPushOffLinking_framingNumber (e i)).comp_neg
        (G.eventually_areDisjointLoops_pushOff_framing (e i))
  · have hij' : e i ≠ e j := e.injective.ne hij
    rw [show (toSpatial L).linkingMatrix i j = (toSpatial L).toLink.linkingNumber hij from
      dif_neg hij, show G.linkingMatrix (e i) (e j) = G.toLink.linkingNumber hij' from
      dif_neg hij']
    refine linkingNumber_eq_of_eq_intCast _ ?_
    rw [hc i, hc j, gaussLinkingIntegral_comp_directions (G.toLink.areDisjointLoops hij'),
      Int.cast_mul]
    exact congrArg _ (linkingNumber_cast (G.toLink.areDisjointLoops hij')).symm

/-- A step of isotopy renumbers the linking matrix and changes signs of rows and columns. -/
lemma exists_linkingMatrix_eq_of_isotopyStep (h : L.IsotopyStep L') :
    ∃ (e : Fin L.numComponents ≃ Fin L'.numComponents) (s : Fin L.numComponents → ℤˣ),
      ∀ i j, (toSpatial L).linkingMatrix i j =
        (s i : ℤ) * s j * (toSpatial L').linkingMatrix (e i) (e j) := by
  obtain ⟨e, r, Φ, hs, hb, h0, h1⟩ := h
  refine ⟨e, fun i => if r i then -1 else 1, fun i j => ?_⟩
  have key : ∀ b hb', b = L.band → (toSpatial ⟨L.numComponents, b, hb'⟩).linkingMatrix i j =
      (toSpatial L).linkingMatrix i j := by
    rintro _ _ rfl
    rfl
  rw [← key _ (hb 0) (funext fun i => funext (h0 i)), ← linkingMatrix_family hs hb i j,
    linkingMatrix_of_band_eq (L := ⟨L.numComponents, fun i t => Φ i (1, t), hb 1⟩) e r h1 i j,
    Units.val_mul]

/-- Isotopic links have the same sum over directions. -/
theorem writheSum_eq_of_isotopyStep {R : Type*} [CommRing R] (ι : Rˣ) (h : L.IsotopyStep L') :
    writheSum L ι = writheSum L' ι := by
  obtain ⟨e, s, hM⟩ := exists_linkingMatrix_eq_of_isotopyStep h
  refine Fintype.sum_equiv ((Equiv.mulRight s).trans (Equiv.arrowCongr e (Equiv.refl _))) _ _
    fun σ => congrArg (fun m : ℤ => ((ι ^ m : Rˣ) : R)) ?_
  refine Fintype.sum_equiv e _ _ fun i => Fintype.sum_equiv e _ _ fun j => ?_
  simp only [Equiv.trans_apply, Equiv.coe_mulRight, Equiv.arrowCongr_apply, Equiv.coe_refl,
    Function.comp_apply, id, Equiv.symm_apply_apply, Pi.mul_apply, Units.val_mul]
  rw [hM i j]
  ring

end Canon.Skein.WritheForm
