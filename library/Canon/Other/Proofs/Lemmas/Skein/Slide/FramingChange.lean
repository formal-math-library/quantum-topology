import Canon.Other.Proofs.Lemmas.Knot.ResolutionSum
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket
import Canon.Other.Proofs.Lemmas.Skein.Slide.ColourTwist
import Canon.Other.Proofs.Lemmas.Skein.Slide.ThreadValue
import Canon.Other.Proofs.Knot.Framed.Sphere
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Threaded brackets and changes of framing

A framing of a component that differs from another by `d` in the framing number multiplies the
bracket threaded with the colour `m` on that component by the `d`-th power of
`(-1)^m A^(m² + 2m)`. The number of turns between two framings is read off from the bracket
itself, which is not zero at `A = 1`.

## Main results

* `Canon.Skein.SpaceBracket.linkValue_T_ne_zero`
* `Canon.Skein.SpaceBracket.threadValue_colour_of_framing`
-/

noncomputable section

open Module Function LaurentPolynomial
open scoped Manifold ContDiff

namespace Canon.Skein.SpaceBracket

open FrameParity WritheForm

/-- The bracket in space of a link is not the zero Laurent polynomial. -/
theorem linkValue_T_ne_zero (L : FramedLink (𝓡 3) E3) :
    linkValue (isUnit_T (R := ℤ) 1).unit L ≠ 0 := by
  obtain ⟨D, hD⟩ := (toSpatial L).exists_representsFramed
  intro h
  have hv := (linkValue_map (isUnit_T (R := ℤ) 1).unit
    (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 : ℤ[T;T⁻¹] →+* ℤ) L).trans (by rw [h, map_zero])
  rw [linkValue_of_representsFramed _ (.of_linkDiagram hD (UnorientedDiagram.isIso_refl _)),
    show Units.map ((LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 : ℤ[T;T⁻¹] →+* ℤ) : ℤ[T;T⁻¹] →* ℤ)
      (isUnit_T (R := ℤ) 1).unit = 1 from Units.ext (by simp)] at hv
  simp only [UnorientedDiagram.kauffmanBracket, circleValue, evalAt, map_sum, map_mul, map_pow,
    map_sub, map_neg, eval₂_T, one_zpow, Units.val_one, one_mul] at hv
  norm_num [UnorientedDiagram.sum_neg_two_pow_stateCircles] at hv

/-- Two framings of one component differ by full turns. -/
theorem exists_threadValue_update_eq {n : ℕ} {b b' : Fin n → ℝ → TangentBundle (𝓡 3) E3}
    (hb : IsFramedLinkBand b) (h : IsFramedLinkBand b') (i : Fin n)
    {g : ℝ → TangentBundle (𝓡 3) E3} (heq : b' = update b i g)
    (hproj : ∀ t, (g t).proj = (b i t).proj) :
    ∃ k : ℤ, ∀ (R : Type) [CommRing R] (A : Rˣ) (P : Fin n → Polynomial R) (m : ℤ),
      P i = Polynomial.Chebyshev.S R m →
      threadValue A (⟨n, b', h⟩ : FramedLink (𝓡 3) E3) P =
        (((((-1 : Rˣ) ^ m) * A ^ (m * m + 2 * m)) ^ k : Rˣ) : R) *
          threadValue A (⟨n, b, hb⟩ : FramedLink (𝓡 3) E3) P := by
  obtain ⟨k, hk⟩ := SkeinModule.exists_threadEach_update_eq (standardOrientation 3)
    finrank_euclideanSpace_fin hb h i heq hproj
  refine ⟨k, fun R _ A P m hP => ?_⟩
  rw [← spaceBracket_threadEach A (⟨n, b', h⟩ : FramedLink (𝓡 3) E3) P,
    ← spaceBracket_threadEach A (⟨n, b, hb⟩ : FramedLink (𝓡 3) E3) P, hk R A P m hP, map_smul,
    smul_eq_mul]
  rfl

/-- Powers of the curl factor at the variable are distinct. -/
theorem curlFactor_T_zpow_injective :
    Injective fun k : ℤ => curlFactor (isUnit_T (R := ℤ) 1).unit ^ k := by
  intro a b hab
  let f : ℤ[T;T⁻¹] →+* ℚ := LaurentPolynomial.eval₂ (Int.castRingHom ℚ)
    (Units.mk0 (2 : ℚ) two_ne_zero)
  have hf : ((Units.map (f : ℤ[T;T⁻¹] →* ℚ) (curlFactor (isUnit_T (R := ℤ) 1).unit) : ℚˣ) :
      ℚ) = -8 := by
    simp only [curlFactor, map_neg, Units.coe_map, MonoidHom.coe_coe, Units.val_neg,
      Units.val_pow_eq_pow_val, map_pow, IsUnit.unit_spec, f, eval₂_T, zpow_one, Units.val_mk0]
    norm_num
  have h := congrArg (fun u : ℤ[T;T⁻¹]ˣ => |((Units.map (f : ℤ[T;T⁻¹] →* ℚ) u : ℚˣ) : ℚ)|) hab
  simp only [map_zpow, Units.val_zpow_eq_zpow_val, hf, abs_zpow] at h
  exact zpow_right_injective₀ (by norm_num : (0 : ℚ) < |-8|) (by norm_num) h

/-- The framing number of a component depends on that component alone. -/
private theorem framingNumber_congr {K : Link} {f g : Fin K.numComponents → ℝ → E3}
    (hf : ∀ j, IsFraming (K.curve j) (f j)) (hg : ∀ j, IsFraming (K.curve j) (g j))
    {i : Fin K.numComponents} (h : g i = f i) :
    (⟨K, g, hg⟩ : SpatialFramedLink).framingNumber i =
      (⟨K, f, hf⟩ : SpatialFramedLink).framingNumber i := by
  have e : ∀ ε, (⟨K, g, hg⟩ : SpatialFramedLink).pushOff i ε =
      (⟨K, f, hf⟩ : SpatialFramedLink).pushOff i ε := fun ε => funext fun t => by
    simp only [SpatialFramedLink.pushOff, h]
  simp only [SpatialFramedLink.framingNumber, e]

/-- The twist of the colour `m` to the difference of two framing numbers. -/
theorem threadValue_colour_of_update (K : Link)
    {f g : Fin K.numComponents → ℝ → E3} (hf : ∀ j, IsFraming (K.curve j) (f j))
    (hg : ∀ j, IsFraming (K.curve j) (g j)) (i : Fin K.numComponents)
    (hne : ∀ j, j ≠ i → g j = f j) (m : Fin K.numComponents → ℤ) :
    threadValue (isUnit_T (R := ℤ) 1).unit (⟨K, g, hg⟩ : SpatialFramedLink).toFramedLink
        (fun j : Fin K.numComponents => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (m j)) =
      ((((((-1 : ℤ[T;T⁻¹]ˣ) ^ m i) * (isUnit_T (R := ℤ) 1).unit ^ (m i * m i + 2 * m i)) ^
        ((⟨K, g, hg⟩ : SpatialFramedLink).framingNumber i -
          (⟨K, f, hf⟩ : SpatialFramedLink).framingNumber i) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) *
        threadValue (isUnit_T (R := ℤ) 1).unit (⟨K, f, hf⟩ : SpatialFramedLink).toFramedLink
          (fun j : Fin K.numComponents => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (m j)) := by
  classical
  set F : SpatialFramedLink := ⟨K, f, hf⟩
  set G : SpatialFramedLink := ⟨K, g, hg⟩
  let b : Fin K.numComponents → ℝ → TangentBundle (𝓡 3) E3 := fun j t => ⟨K.curve j t, f j t⟩
  let b' : Fin K.numComponents → ℝ → TangentBundle (𝓡 3) E3 := fun j t => ⟨K.curve j t, g j t⟩
  have heq : b' = update b i (b' i) := funext fun j => by
    rcases eq_or_ne j i with rfl | hj
    · rw [update_self]
    · rw [update_of_ne hj]
      simp only [b, b', hne j hj]
  obtain ⟨k, hk⟩ := exists_threadValue_update_eq (b := b) (b' := b')
    F.toFramedLink.isFramedLinkBand G.toFramedLink.isFramedLinkBand i heq fun _ => rfl
  have hd : G.framingNumber i - F.framingNumber i = k := by
    have h1 := hk _ (isUnit_T (R := ℤ) 1).unit (fun _ => Polynomial.X) 1
      (Polynomial.Chebyshev.S_one _).symm
    change threadValue _ G.toFramedLink (fun _ => Polynomial.X) =
      _ * threadValue _ F.toFramedLink (fun _ => Polynomial.X) at h1
    rw [threadValue_X, threadValue_X,
      show ((-1 : ℤ[T;T⁻¹]ˣ) ^ (1 : ℤ) * (isUnit_T (R := ℤ) 1).unit ^ ((1 : ℤ) * 1 + 2 * 1)) =
        curlFactor (isUnit_T (R := ℤ) 1).unit by
        rw [curlFactor, zpow_one, neg_one_mul]; norm_num] at h1
    have hw := linkValue_of_curve_eq (isUnit_T (R := ℤ) 1).unit F.toFramedLink.isFramedLinkBand
      G.toFramedLink.isFramedLinkBand fun (_ : Fin K.numComponents) _ => rfl
    change _ * linkValue (isUnit_T (R := ℤ) 1).unit F.toFramedLink =
      _ * linkValue (isUnit_T (R := ℤ) 1).unit G.toFramedLink at hw
    rw [h1, ← mul_assoc, ← Units.val_mul, ← zpow_add] at hw
    have := curlFactor_T_zpow_injective
      (Units.ext (mul_right_cancel₀ (linkValue_T_ne_zero _) hw))
    have hW : orientedWrithe G.toFramedLink 1 - orientedWrithe F.toFramedLink 1 =
        G.framingNumber i - F.framingNumber i := by
      show (∑ x : Fin K.numComponents, ∑ y : Fin K.numComponents,
          (1 : ℤ) * 1 * G.linkingMatrix x y) -
        (∑ x : Fin K.numComponents, ∑ y : Fin K.numComponents,
          (1 : ℤ) * 1 * F.linkingMatrix x y) = _
      simp only [one_mul, ← Finset.sum_sub_distrib]
      have hxy : ∀ x y : Fin K.numComponents, G.linkingMatrix x y - F.linkingMatrix x y =
          if x = i ∧ y = i then G.framingNumber i - F.framingNumber i else 0 := fun x y => by
        rcases eq_or_ne x y with rfl | hxy
        · rw [show G.linkingMatrix x x = G.framingNumber x from dif_pos rfl,
            show F.linkingMatrix x x = F.framingNumber x from dif_pos rfl]
          rcases eq_or_ne x i with rfl | hx
          · simp
          · rw [if_neg fun h => hx h.1, sub_eq_zero]
            exact framingNumber_congr hf hg (hne x hx)
        · rw [show G.linkingMatrix x y = K.linkingNumber hxy from dif_neg hxy,
            show F.linkingMatrix x y = K.linkingNumber hxy from dif_neg hxy, sub_self,
            if_neg fun h => hxy (h.1.trans h.2.symm)]
      simp [hxy, ite_and]
    change -orientedWrithe F.toFramedLink 1 = -orientedWrithe G.toFramedLink 1 + k at this
    omega
  rw [hd]
  exact hk _ (isUnit_T (R := ℤ) 1).unit _ (m i) rfl

/-- A change of the framings multiplies the bracket threaded with the colours `m` by the twists
of the colours to the changes of the framing numbers. -/
theorem threadValue_colour_of_framing (K : Link)
    {f g : Fin K.numComponents → ℝ → E3} (hf : ∀ j, IsFraming (K.curve j) (f j))
    (hg : ∀ j, IsFraming (K.curve j) (g j)) (m : Fin K.numComponents → ℤ) :
    threadValue (isUnit_T (R := ℤ) 1).unit (⟨K, g, hg⟩ : SpatialFramedLink).toFramedLink
        (fun j : Fin K.numComponents => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (m j)) =
      (∏ j, (((((-1 : ℤ[T;T⁻¹]ˣ) ^ m j) * (isUnit_T (R := ℤ) 1).unit ^ (m j * m j + 2 * m j)) ^
        ((⟨K, g, hg⟩ : SpatialFramedLink).framingNumber j -
          (⟨K, f, hf⟩ : SpatialFramedLink).framingNumber j) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) *
        threadValue (isUnit_T (R := ℤ) 1).unit (⟨K, f, hf⟩ : SpatialFramedLink).toFramedLink
          (fun j : Fin K.numComponents => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (m j)) := by
  classical
  suffices key : ∀ (s : Finset (Fin K.numComponents)) (φ : Fin K.numComponents → ℝ → E3)
      (hφ : ∀ j, IsFraming (K.curve j) (φ j)), (∀ j, j ∉ s → φ j = f j) →
      threadValue (isUnit_T (R := ℤ) 1).unit (⟨K, φ, hφ⟩ : SpatialFramedLink).toFramedLink
          (fun j : Fin K.numComponents => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (m j)) =
        (∏ j ∈ s, (((((-1 : ℤ[T;T⁻¹]ˣ) ^ m j) *
          (isUnit_T (R := ℤ) 1).unit ^ (m j * m j + 2 * m j)) ^
          ((⟨K, φ, hφ⟩ : SpatialFramedLink).framingNumber j -
            (⟨K, f, hf⟩ : SpatialFramedLink).framingNumber j) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) *
          threadValue (isUnit_T (R := ℤ) 1).unit (⟨K, f, hf⟩ : SpatialFramedLink).toFramedLink
            (fun j : Fin K.numComponents => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (m j)) from
    key Finset.univ g hg fun j hj => absurd (Finset.mem_univ j) hj
  intro s
  induction s using Finset.induction with
  | empty =>
    intro φ hφ h
    obtain rfl : φ = f := funext fun j => h j (Finset.notMem_empty j)
    simp
  | insert i s hi ih =>
    intro φ hφ h
    have hψ : ∀ j, IsFraming (K.curve j) (update φ i (f i) j) := fun j => by
      rcases eq_or_ne j i with rfl | hj
      · simpa using hf j
      · simpa [update_of_ne hj] using hφ j
    have hfr : ∀ j, j ≠ i → (⟨K, update φ i (f i), hψ⟩ : SpatialFramedLink).framingNumber j =
        (⟨K, φ, hφ⟩ : SpatialFramedLink).framingNumber j := fun j hj =>
      framingNumber_congr hφ hψ (update_of_ne hj _ _)
    have hfi : (⟨K, update φ i (f i), hψ⟩ : SpatialFramedLink).framingNumber i =
        (⟨K, f, hf⟩ : SpatialFramedLink).framingNumber i :=
      framingNumber_congr hf hψ (update_self _ _ _)
    rw [threadValue_colour_of_update K hψ hφ i (fun j hj => (update_of_ne hj _ _).symm) m,
      ih _ hψ fun j hj => ?_, Finset.prod_insert hi, mul_assoc, hfi,
      Finset.prod_congr rfl fun j hj => by rw [hfr j fun e => hi (e ▸ hj)]]
    rcases eq_or_ne j i with rfl | hji
    · exact update_self ..
    · rw [update_of_ne hji, h j (by simp [hji, hj])]

end Canon.Skein.SpaceBracket
