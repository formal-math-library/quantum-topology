import Canon.Other.Proofs.Lemmas.Knot.LinkingMatrixSymm
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.HandleSlideLinking
import Canon.Other.Proofs.Lemmas.Skein.Slide.FramingChange
import Canon.Other.Proofs.Lemmas.Skein.Slide.TorusLinking
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# The slid link in an embedded thickened punctured torus

Let two components of a framed link be the longitude and the meridian of an embedded thickened
punctured torus, the meridian above, and the others miss the torus. Replacing the meridian by the
diagonal, with one negative turn of the framing, adds the row and the column of the longitude to
those of the meridian in the linking matrix.

## Main results

* `Canon.SpatialFramedLink.exists_slidLink`
-/

noncomputable section

open Set Function Module Matrix LaurentPolynomial
open scoped Manifold ContDiff Polynomial

namespace Canon

namespace Skein.Slide

open Torus FrameParity

variable {Ψ : punctured × openUnitInterval → E3}
  (hΨ : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) ∞ Ψ) (hinj : Injective Ψ)
  (himm : ∀ x, Injective (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) Ψ x))

/-- The components of the pair in the embedding are the two layers with their upward
velocities. -/
lemma plumbedPair_band_eq_layer (γ δ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured) :
    (plumbedPair hΨ hinj himm γ δ).band (Fin.castAdd 1 (0 : Fin 1)) =
        (fun t => (⟨layer Ψ γ (3 / 4) t, layerVelocity Ψ γ (3 / 4) t⟩ :
          TangentBundle (𝓡 3) E3)) ∧
      (plumbedPair hΨ hinj himm γ δ).band (Fin.natAdd 1 (0 : Fin 1)) =
        (fun t => (⟨layer Ψ δ (1 / 4) t, layerVelocity Ψ δ (1 / 4) t⟩ :
          TangentBundle (𝓡 3) E3)) := by
  have angles : ∀ x : Canon.Torus, x = angleMap 1 (Complex.arg x.1, Complex.arg x.2) := fun x =>
    Prod.ext (by simp [angleMap, Circle.exp_arg]) (by simp [angleMap, Circle.exp_arg])
  refine ⟨funext fun t => ?_, funext fun t => ?_⟩
  · exact ((plumbedPair_band hΨ hinj himm γ δ t (angles _) (angles _)).1).trans
      (tangentMap_puncturedPoint_layer hΨ (by norm_num) (angles _))
  · exact ((plumbedPair_band hΨ hinj himm γ δ t (angles _) (angles _)).2).trans
      (tangentMap_puncturedPoint_layer hΨ (by norm_num) (angles _))

include hΨ hinj in
/-- A component along a layer framed upwards has the linking number of two heights as framing
number. -/
lemma framingNumber_cast_of_layer (F : SpatialFramedLink) (c : Fin F.numComponents)
    {γ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured} {z : ℝ}
    (hz : z ∈ Ioo (1 / 8 : ℝ) (7 / 8)) (hc : F.curve c = layer Ψ γ z)
    (hv : F.framing c = layerVelocity Ψ γ z) :
    (F.framingNumber c : ℝ) =
      gaussLinkingIntegral (layer Ψ γ (1 / 4)) (layer Ψ γ (3 / 4)) := by
  have hd := areDisjointLoops_layer (γ := γ) (δ := γ) hΨ hinj (a := 1 / 4) (b := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  rw [F.framingNumber_eq_of_hasPushOffLinking c (k := linkingNumber hd) (by
    rw [hc, hv]
    exact hasPushOffLinking_layerVelocity hΨ hinj hz (hc ▸ hv ▸ F.isFraming c)
      (hc ▸ F.deriv_ne_zero c) (linkingNumber_cast hd).symm), linkingNumber_cast]

end Skein.Slide

namespace SpatialFramedLink

open Skein Skein.FrameParity Skein.SpaceBracket Skein.Slide Skein.Torus Skein.WritheForm

/-- Linking numbers of different components are Gauss integrals. -/
lemma linkingMatrix_cast_of_ne (F : SpatialFramedLink) {k l : Fin F.numComponents} (h : k ≠ l) :
    (F.linkingMatrix k l : ℝ) = gaussLinkingIntegral (F.curve k) (F.curve l) := by
  rw [linkingMatrix, dif_neg h, Link.linkingNumber, linkingNumber_cast]

/-- One negative turn of a framing: the values in the colours change by the inverse twist and the
framing number drops by one. -/
lemma exists_negative_turn (L : SpatialFramedLink) (i : Fin L.numComponents) :
    ∃ (g : Fin L.numComponents → ℝ → E3) (hg : ∀ k, IsFraming (L.curve k) (g k)),
      (∀ k, k ≠ i → g k = L.framing k) ∧
      (⟨L.toLink, g, hg⟩ : SpatialFramedLink).framingNumber i = L.framingNumber i - 1 ∧
      ∀ (R : Type) [CommRing R] (A : Rˣ) (P : Fin L.numComponents → R[X]) (m : ℤ),
        P i = Polynomial.Chebyshev.S R m →
          threadValue A (⟨L.toLink, g, hg⟩ : SpatialFramedLink).toFramedLink P =
            (((((-1 : Rˣ) ^ m) * A ^ (m * m + 2 * m)) ^ (-1 : ℤ) : Rˣ) : R) *
              threadValue A L.toFramedLink P := by
  classical
  set F : FramedLink (𝓡 3) E3 := L.toFramedLink
  let i₀ : Fin F.numComponents := i
  have hE : finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  obtain ⟨u, hus, hup, huproj, hpos⟩ := exists_positive_normal hE (standardOrientation 3)
    (F.isFramedLinkBand.smooth i₀) (F.isFramedLinkBand.periodic i₀)
    (F.isFramedLinkBand.independent i₀)
  have hu : IsNormalField F i₀ u := ⟨hus, hup, huproj, fun t => by
    obtain ⟨f, -, -, hf⟩ := hpos t
    refine (linearIndependent_triple_iff hE).1 (Decidable.by_contra fun hdep => hf.ne' ?_)
    exact f.map_linearDependent _ hdep⟩
  have hθ : IsAngle (fun t : ℝ => -(2 * Real.pi * t)) (-1) :=
    ⟨(contDiff_const.mul contDiff_id).neg, fun t => by push_cast; ring⟩
  let r : FramedLink (𝓡 3) E3 := rotatedLink hu hθ
  let g : Fin L.numComponents → ℝ → E3 := fun k t => ((toSpatial r).framing k t)
  have hupd : ∀ k : Fin F.numComponents, k ≠ i₀ → ∀ t, r.band k t = F.band k t := fun k hk t =>
    congrFun (update_of_ne hk _ _) t
  have hproj : ∀ k : Fin F.numComponents, ∀ t, (r.band k t).proj = L.curve k t := fun k t => by
    rcases eq_or_ne k i₀ with hk | hk
    · subst hk
      exact congrArg Bundle.TotalSpace.proj (congrFun (update_self (f := F.band) _ _) t)
    · exact congrArg Bundle.TotalSpace.proj (hupd k hk t)
  have hne : ∀ k, k ≠ i → g k = L.framing k := fun k hk => funext fun t =>
    congrArg (fun p : TangentBundle (𝓡 3) E3 => (p.2 : E3)) (hupd k hk t)
  have hg : ∀ k, IsFraming (L.curve k) (g k) := fun k => by
    have h := (toSpatial r).isFraming k
    rwa [show (toSpatial r).curve k = L.curve k from funext (hproj k)] at h
  have hval : ∀ (R : Type) [CommRing R] (A : Rˣ) (P : Fin L.numComponents → R[X]) (m : ℤ),
      P i = Polynomial.Chebyshev.S R m →
        threadValue A (⟨L.toLink, g, hg⟩ : SpatialFramedLink).toFramedLink P =
          (((((-1 : Rˣ) ^ m) * A ^ (m * m + 2 * m)) ^ (-1 : ℤ) : Rˣ) : R) *
            threadValue A L.toFramedLink P := fun R _ A P m hP => by
    rw [← spaceBracket_threadEach A (⟨L.toLink, g, hg⟩ : SpatialFramedLink).toFramedLink P,
      ← spaceBracket_threadEach A L.toFramedLink P, ← smul_eq_mul, ← map_smul,
      ← SkeinModule.threadEach_rotatedLink hE hu hpos hθ P hP]
    refine congrArg (spaceBracket A) ?_
    refine SkeinModule.threadEach_of_band_eq (K := r)
      (K' := (⟨L.toLink, g, hg⟩ : SpatialFramedLink).toFramedLink) (Equiv.refl _) (fun _ => false)
      (fun k t => ?_) P
    exact Bundle.TotalSpace.ext (hproj k t).symm HEq.rfl
  refine ⟨g, hg, hne, ?_, hval⟩
  have h1 := hval _ (isUnit_T (R := ℤ) 1).unit
    (fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] 1) 1 rfl
  have h2 := threadValue_colour_of_update L.toLink L.isFraming hg i hne fun _ => 1
  have hX : threadValue (isUnit_T (R := ℤ) 1).unit L.toFramedLink
      (fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] 1) ≠ 0 := by
    simp only [Polynomial.Chebyshev.S_one, threadValue_X]
    exact linkValue_T_ne_zero _
  have h3 := mul_right_cancel₀ hX (h2.symm.trans h1)
  have e : ((-1 : ℤ[T;T⁻¹]ˣ) ^ (1 : ℤ) * (isUnit_T (R := ℤ) 1).unit ^ ((1 : ℤ) * 1 + 2 * 1)) =
      curlFactor (isUnit_T (R := ℤ) 1).unit := by
    rw [curlFactor, zpow_one, neg_one_mul]; norm_num
  rw [e] at h3
  have h4 := curlFactor_T_zpow_injective (Units.ext h3)
  show (⟨L.toLink, g, hg⟩ : SpatialFramedLink).framingNumber i = L.framingNumber i - 1
  change (⟨L.toLink, g, hg⟩ : SpatialFramedLink).framingNumber i - L.framingNumber i = -1 at h4
  omega

/-- **The slid link**: replacing the meridian by the diagonal with one negative turn gives the
congruence by a transvection. -/
theorem exists_slidLink {Ψ : punctured × openUnitInterval → E3}
    (hΨ : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) ∞ Ψ) (hinj : Injective Ψ)
    (ho : IsOrientationPreserving (thickeningOrientation puncturedOrientation)
      (standardOrientation 3) Ψ)
    (L : SpatialFramedLink) {i j : Fin L.numComponents} (hij : i ≠ j)
    (hspec : ∀ k, k ≠ i → k ≠ j → Disjoint (range (L.curve k)) (range Ψ))
    (hi : L.toFramedLink.band i = (plumbedPair hΨ hinj ho.injective_mfderiv x₂
      x₁).band (Fin.castAdd 1 (0 : Fin 1)))
    (hj : L.toFramedLink.band j = (plumbedPair hΨ hinj ho.injective_mfderiv x₂
      x₁).band (Fin.natAdd 1 (0 : Fin 1))) :
    ∃ (L₃ L' : SpatialFramedLink) (e₃ : Fin L.numComponents ≃ Fin L₃.numComponents)
      (e : Fin L.numComponents ≃ Fin L'.numComponents),
      (∀ k, k ≠ i → L₃.toFramedLink.band (e₃ k) = L.toFramedLink.band k) ∧
      (∀ k, k ≠ i → L'.toFramedLink.band (e k) = L.toFramedLink.band k) ∧
      L₃.toFramedLink.band (e₃ i) = (plumbedPair hΨ hinj ho.injective_mfderiv x₃
        x₁).band (Fin.castAdd 1 (0 : Fin 1)) ∧
      L'.curve (e i) = layer Ψ x₃ (3 / 4) ∧
      (∀ (R : Type) [CommRing R] (A : Rˣ) (P : Fin L.numComponents → R[X]) (m : ℤ),
        P i = Polynomial.Chebyshev.S R m →
          threadValue A L'.toFramedLink (P ∘ e.symm) =
            (((((-1 : Rˣ) ^ m) * A ^ (m * m + 2 * m)) ^ (-1 : ℤ) : Rˣ) : R) *
              threadValue A L₃.toFramedLink (P ∘ e₃.symm)) ∧
      L'.linkingMatrix.submatrix e e =
        (transvection j i (1 : ℤ))ᵀ * L.linkingMatrix * transvection j i (1 : ℤ) := by
  classical
  rw [(plumbedPair_band_eq_layer hΨ hinj ho.injective_mfderiv x₂ x₁).1] at hi
  rw [(plumbedPair_band_eq_layer hΨ hinj ho.injective_mfderiv x₂ x₁).2] at hj
  have hci : L.curve i = layer Ψ x₂ (3 / 4) := funext fun t =>
    congrArg Bundle.TotalSpace.proj (congrFun hi t)
  have hcj : L.curve j = layer Ψ x₁ (1 / 4) := funext fun t =>
    congrArg Bundle.TotalSpace.proj (congrFun hj t)
  have hvi : L.framing i = layerVelocity Ψ x₂ (3 / 4) := funext fun t =>
    congrArg (fun p : TangentBundle (𝓡 3) E3 => (p.2 : E3)) (congrFun hi t)
  have hvj : L.framing j = layerVelocity Ψ x₁ (1 / 4) := funext fun t =>
    congrArg (fun p : TangentBundle (𝓡 3) E3 => (p.2 : E3)) (congrFun hj t)
  have m1 : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have m3 : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  let P₃ := plumbedPair hΨ hinj ho.injective_mfderiv x₃ x₁
  let c₀ : Fin P₃.numComponents := Fin.castAdd 1 (0 : Fin 1)
  have hp₃ : P₃.band c₀ = fun t => (⟨layer Ψ x₃ (3 / 4) t, layerVelocity Ψ x₃ (3 / 4) t⟩ :
      TangentBundle (𝓡 3) E3) := (plumbedPair_band_eq_layer hΨ hinj ho.injective_mfderiv x₃ x₁).1
  let bL : Fin L.numComponents → ℝ → TangentBundle (𝓡 3) E3 := L.toFramedLink.band
  let b : Fin L.numComponents → ℝ → TangentBundle (𝓡 3) E3 := update bL i (P₃.band c₀)
  -- the diagonal misses the other components
  have hoff : ∀ k, k ≠ i → ∀ s t, L.curve k s ≠ layer Ψ x₃ (3 / 4) t := fun k hk s t => by
    rcases eq_or_ne k j with rfl | hkj
    · rw [hcj]; exact layer_ne hinj m1 m3 (by norm_num) s t
    · exact fun e => disjoint_left.1 (hspec k hk hkj) (mem_range_self s) (e ▸ mem_range_self _)
  have hbi : b i = P₃.band c₀ := update_self ..
  have hbk : ∀ k, k ≠ i → b k = bL k := fun k hk => update_of_ne hk ..
  have hb : IsFramedLinkBand b := by
    refine ⟨fun k => ?_, fun k => ?_, fun k l s t h => ?_, fun k t => ?_⟩
    · rcases eq_or_ne k i with hk | hk
      · rw [hk, hbi]; exact P₃.isFramedLinkBand.smooth c₀
      · rw [hbk k hk]; exact L.toFramedLink.isFramedLinkBand.smooth k
    · rcases eq_or_ne k i with hk | hk
      · rw [hk, hbi]; exact P₃.isFramedLinkBand.periodic c₀
      · rw [hbk k hk]; exact L.toFramedLink.isFramedLinkBand.periodic k
    · rcases eq_or_ne k i with hk | hk <;> rcases eq_or_ne l i with hl | hl
      · rw [hk, hl, hbi] at h
        exact ⟨hk.trans hl.symm, (P₃.isFramedLinkBand.injective c₀ c₀ s t h).2⟩
      · rw [hk, hbi, hbk l hl, hp₃] at h
        exact absurd h.symm (hoff l hl t s)
      · rw [hl, hbi, hbk k hk, hp₃] at h
        exact absurd h (hoff k hk s t)
      · rw [hbk k hk, hbk l hl] at h
        exact L.toFramedLink.isFramedLinkBand.injective k l s t h
    · rcases eq_or_ne k i with hk | hk
      · rw [hk, hbi]; exact P₃.isFramedLinkBand.independent c₀ t
      · rw [hbk k hk]; exact L.toFramedLink.isFramedLinkBand.independent k t
  let L₃ : SpatialFramedLink := toSpatial (⟨L.numComponents, b, hb⟩ : FramedLink (𝓡 3) E3)
  obtain ⟨g, hg, hne, hturn, hval⟩ := L₃.exists_negative_turn i
  let L' : SpatialFramedLink := ⟨L₃.toLink, g, hg⟩
  have hc₃ : ∀ k, k ≠ i → L₃.curve k = L.curve k ∧ L₃.framing k = L.framing k := fun k hk =>
    ⟨funext fun t => congrArg Bundle.TotalSpace.proj (congrFun (hbk k hk) t),
      funext fun t =>
        congrArg (fun p : TangentBundle (𝓡 3) E3 => (p.2 : E3)) (congrFun (hbk k hk) t)⟩
  have hc₃i : L₃.curve i = layer Ψ x₃ (3 / 4) := funext fun t =>
    congrArg Bundle.TotalSpace.proj (congrFun (hbi.trans hp₃) t)
  have hv₃i : L₃.framing i = layerVelocity Ψ x₃ (3 / 4) := funext fun t =>
    congrArg (fun p : TangentBundle (𝓡 3) E3 => (p.2 : E3)) (congrFun (hbi.trans hp₃) t)
  refine ⟨L₃, L', Equiv.refl _, Equiv.refl _, fun k hk => funext fun t => ?_,
    fun k hk => funext fun t => ?_, funext fun t => ?_, hc₃i,
    fun R _ A P m hP => hval R A P m hP, ?_⟩
  · show (⟨L₃.curve k t, L₃.framing k t⟩ : TangentBundle (𝓡 3) E3) = _
    rw [(hc₃ k hk).1, (hc₃ k hk).2]; rfl
  · show (⟨L₃.curve k t, g k t⟩ : TangentBundle (𝓡 3) E3) = _
    rw [hne k hk, (hc₃ k hk).1, (hc₃ k hk).2]; rfl
  · show (⟨L₃.curve i t, L₃.framing i t⟩ : TangentBundle (𝓡 3) E3) = _
    rw [hc₃i, hv₃i]
    exact (congrFun hp₃ t).symm
  -- the entries of the linking matrix
  have keep : ∀ k l, k ≠ i → l ≠ i → L'.linkingMatrix k l = L.linkingMatrix k l :=
    fun k l hk hl => linkingMatrix_eq_of_curves (L := L) (L' := L') (i := k) (k := l)
      (i' := k) (k' := l) Iff.rfl (hc₃ k hk).1 (hc₃ l hl).1 ((hne k hk).trans (hc₃ k hk).2)
  have hfj : (L.linkingMatrix j j : ℝ) =
      gaussLinkingIntegral (layer Ψ x₁ (1 / 4)) (layer Ψ x₁ (3 / 4)) := by
    rw [show L.linkingMatrix j j = L.framingNumber j from dif_pos rfl]
    exact framingNumber_cast_of_layer hΨ hinj L j (by norm_num) hcj hvj
  have hrow : ∀ k, k ≠ i → L'.linkingMatrix k i = L.linkingMatrix k i + L.linkingMatrix k j := by
    intro k hk
    have hmiss : ∀ (x : punctured) (s : ℝ), L.curve k s ≠ Ψ (x, toHeight (3 / 4)) := fun x s => by
      rcases eq_or_ne k j with rfl | hkj
      · rw [hcj]
        intro e
        have h := congrArg (fun q : punctured × openUnitInterval => (q.2 : ℝ)) (hinj e)
        norm_num [coe_toHeight m1, coe_toHeight m3] at h
      · exact fun e => disjoint_left.1 (hspec k hk hkj) (mem_range_self s) (e ▸ mem_range_self _)
    apply Int.cast_injective (α := ℝ)
    push_cast
    rw [linkingMatrix_cast_of_ne L' (show (k : Fin L'.numComponents) ≠ i from hk),
      linkingMatrix_cast_of_ne L hk, hci]
    show gaussLinkingIntegral (L₃.curve k) (L₃.curve i) = _
    rw [(hc₃ k hk).1, hc₃i, gaussLinkingIntegral_layer_x₃ hΨ ((L.smooth k).of_le (by simp))
      (L.periodic k) hmiss]
    rcases eq_or_ne k j with rfl | hkj
    · rw [hfj, hcj]; ring
    · rw [linkingMatrix_cast_of_ne L hkj, hcj, gaussLinkingIntegral_layer_height hΨ
        ((L.smooth k).of_le (by simp)) (L.periodic k) m3 m1 fun z _ s t e =>
          disjoint_left.1 (hspec k hk hkj) (mem_range_self s) (e ▸ mem_range_self _)]
      ring
  have hdiag : L'.linkingMatrix i i =
      L.linkingMatrix i i + 2 * L.linkingMatrix i j + L.linkingMatrix j j := by
    apply Int.cast_injective (α := ℝ)
    push_cast
    rw [show L'.linkingMatrix i i = L₃.framingNumber i - 1 from (dif_pos rfl).trans hturn,
      Int.cast_sub, framingNumber_cast_of_layer hΨ hinj L₃ i (by norm_num) hc₃i hv₃i,
      gaussLinkingIntegral_layer_x₃_self hΨ hinj ho, hfj,
      show L.linkingMatrix i i = L.framingNumber i from dif_pos rfl,
      framingNumber_cast_of_layer hΨ hinj L i (by norm_num) hci hvi,
      linkingMatrix_cast_of_ne L hij, hci, hcj]
    push_cast
    ring
  have hsym := L'.isSymm_linkingMatrix
  ext a c
  show L'.linkingMatrix a c = _
  rw [show (transvection j i (1 : ℤ))ᵀ = transvection i j 1 by
    simp [transvection, transpose_single]]
  rcases eq_or_ne a i with ha | ha <;> rcases eq_or_ne c i with hc | hc
  · rw [ha, hc, mul_transvection_apply_same, transvection_mul_apply_same,
      transvection_mul_apply_same, L.isSymm_linkingMatrix.apply i j, hdiag]
    ring
  · rw [ha, mul_transvection_apply_of_ne _ _ _ _ hc, transvection_mul_apply_same,
      show L'.linkingMatrix i c = L'.linkingMatrix c i from hsym.apply c i, hrow c hc,
      L.isSymm_linkingMatrix.apply i c, L.isSymm_linkingMatrix.apply j c]
    ring
  · rw [hc, mul_transvection_apply_same, transvection_mul_apply_of_ne _ _ _ _ ha,
      transvection_mul_apply_of_ne _ _ _ _ ha, hrow a ha]
    ring
  · rw [mul_transvection_apply_of_ne _ _ _ _ hc, transvection_mul_apply_of_ne _ _ _ _ ha,
      keep a c ha hc]

end SpatialFramedLink

end Canon
