import Canon.Other.Proofs.Knot.Link.Sublink
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FirstOrder.FramingIndependence
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FirstOrder.OhtsukiCoefficient
import Canon.Other.Proofs.Lemmas.QuantumInvariant.UnifiedDetermined
import Canon.Other.Proofs.Lemmas.Skein.Slide.ProjectionBridge
import Canon.Other.Proofs.Lemmas.Skein.Slide.SublinkThread

/-!
# The first Ohtsuki coefficient from any projection of a link

For a link without linking, framed by signs, four times the coefficient of `q - 1` of the element
of the Habiro ring of its values is read from the alternating sums in colour two of any projection
of the link, whatever the writhes of its components; for a sublink only the sets of its components
take part.

## Main results

* `Canon.LinkDiagram.Visits.four_mul_coeff_one_taylorOne`
* `Canon.LinkDiagram.Visits.four_mul_coeff_one_taylorOne_sublink`
-/

noncomputable section

open Finset LaurentPolynomial

namespace Canon.LinkDiagram

open Skein.SpaceBracket KnotPolynomial

variable {D : LinkDiagram} {L : Link}

/-- Four times the coefficient of `q - 1` of a link framed by signs, from a diagram matched to
some framing of the link so that coloured brackets are threaded brackets. -/
theorem four_mul_coeff_one_taylorOne_of_threadValue
    {f : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hf : ∀ i, IsFraming (L.curve i) (f i)} (κ : D.Component ≃ Fin L.numComponents)
    (hlkκ : ∀ x y, D.doubledLinkingMatrix x y =
      2 * (⟨L, f, hf⟩ : SpatialFramedLink).linkingMatrix (κ x) (κ y))
    (hκ : ∀ c : Fin L.numComponents → ℤ,
      evalAt (isUnit_T (R := ℤ) 1).unit (D.coloredBracket (c ∘ κ)) =
        threadValue (isUnit_T (R := ℤ) 1).unit (⟨L, f, hf⟩ : SpatialFramedLink).toFramedLink
          (fun i : Fin L.numComponents => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (c i)))
    {g : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hg : ∀ i, IsFraming (L.curve i) (g i)} {u : Fin L.numComponents → ℤˣ}
    (hu : ∀ i, (⟨L, g, hg⟩ : SpatialFramedLink).framingNumber i = (u i : ℤ))
    (hlk : ∀ i j (h : i ≠ j), L.linkingNumber h = 0) {J : HabiroRing ℤ}
    (hJ : ∀ (r : ℕ) (z : ℂˣ), 1 ≤ r → IsPrimitiveRoot (z : ℂ) (4 * r) →
      ∀ (h : IsOfFinOrder ((z : ℂ) ^ 4)) (x : ℂ),
        (⟨L, g, hg⟩ : SpatialFramedLink).IsWRTValue r z x ↔
          x = HabiroRing.eval ((z : ℂ) ^ 4) h J) :
    4 * ((PowerSeries.coeff 1 (HabiroRing.taylorOne J) : ℤ) : ℚ) = ∑ S : Finset D.Component,
      (∏ x ∈ S, -((u (κ x) : ℤ) : ℚ)) * PowerSeries.coeff (S.card + 1) (D.altTwo S) /
        4 ^ S.card := by
  classical
  set F : SpatialFramedLink := ⟨L, g, hg⟩
  have hdiag : F.linkingMatrix = Matrix.diagonal fun i => (u i : ℤ) := by
    ext i j
    rcases eq_or_ne i j with rfl | h
    · rw [Matrix.diagonal_apply_eq]
      exact (dif_pos rfl).trans (hu i)
    · rw [Matrix.diagonal_apply_ne _ h]
      exact (dif_neg h).trans (hlk i j h)
  obtain ⟨E, hE⟩ := F.exists_representsFramed
  obtain ⟨κE, hlkE, hκE⟩ := hE.exists_evalAt_coloredBracket_eq (isUnit_T (R := ℤ) 1).unit
  have huE : E.doubledLinkingMatrix = Matrix.diagonal fun y => 2 * (u (κE y) : ℤ) :=
    Matrix.ext fun a b => by
      rw [hlkE, hdiag]
      simp [Matrix.diagonal_apply]
  obtain ⟨J', hJ', hc⟩ := hE.exists_habiroRing_coeff_one huE
  obtain rfl : J = J' := HabiroRing.eq_of_eval_eq fun ζ hζ => by
    obtain ⟨ζ₄, h, rfl⟩ := exists_primitiveRoot_pow_four_eq hζ
    exact (hJ' _ ζ₄ hζ.orderOf_pos h hζ _).1 ((hJ _ ζ₄ hζ.orderOf_pos h hζ _).2 rfl)
  have halt : ∀ S, E.altTwo (S.map (κ.trans κE.symm).toEmbedding) = D.altTwo S :=
    altTwo_eq_of_framings (g := g) (hg := hg) (κD := κ) (κE := κE) hlkκ hκ hlkE hκE
  rw [hc]
  refine (sum_equiv (κ.trans κE.symm).finsetCongr (fun S => by simp) fun S _ => ?_).symm
  rw [Equiv.finsetCongr_apply, halt, prod_map, card_map]
  simp

/-- Four times the coefficient of `q - 1` of a link framed by signs, from a projection of it. -/
theorem Visits.four_mul_coeff_one_taylorOne (V : D.Visits L)
    (κ : D.Component ≃ Fin L.numComponents) (hκ : ∀ v, κ (D.componentAt v) = (V.strand v).1)
    {g : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hg : ∀ i, IsFraming (L.curve i) (g i)} {u : Fin L.numComponents → ℤˣ}
    (hu : ∀ i, (⟨L, g, hg⟩ : SpatialFramedLink).framingNumber i = (u i : ℤ))
    (hlk : ∀ i j (h : i ≠ j), L.linkingNumber h = 0) {J : HabiroRing ℤ}
    (hJ : ∀ (r : ℕ) (z : ℂˣ), 1 ≤ r → IsPrimitiveRoot (z : ℂ) (4 * r) →
      ∀ (h : IsOfFinOrder ((z : ℂ) ^ 4)) (x : ℂ),
        (⟨L, g, hg⟩ : SpatialFramedLink).IsWRTValue r z x ↔
          x = HabiroRing.eval ((z : ℂ) ^ 4) h J) :
    4 * ((PowerSeries.coeff 1 (HabiroRing.taylorOne J) : ℤ) : ℚ) = ∑ S : Finset D.Component,
      (∏ x ∈ S, -((u (κ x) : ℤ) : ℚ)) * PowerSeries.coeff (S.card + 1) (D.altTwo S) /
        4 ^ S.card := by
  have hV : D.IsProjectionVia L V.strand := ⟨V.injective, V.mem_range,
    fun c => ⟨V.meets c, V.higher c, V.positive c⟩, V.next, V.free⟩
  exact four_mul_coeff_one_taylorOne_of_threadValue
    (f := (L.blackboard V.generic.immersed).framing)
    (hf := (L.blackboard V.generic.immersed).isFraming) (g := g) (hg := hg) κ
    (V.doubledLinkingMatrix_eq κ hκ)
    (fun c => hV.evalAt_coloredBracket_eq _ V.generic κ hκ c) hu hlk hJ

/-- The alternating sums of a diagram with the coloured brackets of some of the components of
another, with the same writhes, are those of that one. -/
theorem altTwo_map_eq {E : LinkDiagram} (Φ : E.Component ↪ D.Component)
    (hs : ∀ y, E.selfWrithe y = D.selfWrithe (Φ y))
    (hc : ∀ m : D.Component → ℤ, (∀ x, x ∉ Set.range Φ → m x = 0) →
      E.coloredBracket (m ∘ Φ) = D.coloredBracket m) (S : Finset E.Component) :
    D.altTwo (S.map Φ) = E.altTwo S := by
  classical
  rw [altTwo, altTwo]
  congr 1
  refine (sum_bij (fun U _ => U.map Φ) (fun U hU => by simpa using hU)
    (fun U _ W _ h => map_injective Φ h) (fun U hU => ?_) fun U _ => ?_).symm
  · obtain ⟨W, hW, rfl⟩ := subset_map_iff.1 (mem_powerset.1 hU)
    exact ⟨W, mem_powerset.2 hW, rfl⟩
  rw [← Finset.map_sdiff, card_map, sum_map]
  simp only [← hs]
  refine congrArg _ (congrArg _ ?_)
  have hm : ∀ x, x ∉ Set.range Φ → ((if x ∈ U.map Φ then 2 else 1 : ℕ) : ℤ) - 1 = 0 :=
      fun x hx => by
    rw [if_neg fun h => hx ?_]
    · norm_num
    · obtain ⟨y, -, rfl⟩ := mem_map.1 h
      exact Set.mem_range_self y
  rw [framedColoredJones, framedColoredJones, ← hc _ hm]
  refine congrArg₂ _ (congrArg _ ?_) ?_
  · rw [← prod_subset (subset_univ (univ.map Φ)) fun x _ hx => ?_, prod_map]
    · simp [hs]
    · have hx' : x ∉ Set.range Φ := fun ⟨y, hy⟩ => hx (mem_map.2 ⟨y, mem_univ _, hy⟩)
      rw [hm x hx']
      simp
  · simp only [Function.comp_def, Finset.mem_map']

/-- Four times the coefficient of `q - 1` of a sublink framed by signs, from a projection of the
whole link. -/
theorem Visits.four_mul_coeff_one_taylorOne_sublink (V : D.Visits L)
    (κ : D.Component ≃ Fin L.numComponents) (hκ : ∀ v, κ (D.componentAt v) = (V.strand v).1)
    (C : Finset (Fin L.numComponents))
    {g : Fin (L.sublink C).numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hg : ∀ i, IsFraming ((L.sublink C).curve i) (g i)} {u : Fin L.numComponents → ℤˣ}
    (hu : ∀ i, (⟨L.sublink C, g, hg⟩ : SpatialFramedLink).framingNumber i =
      (u (C.orderEmbOfFin rfl i) : ℤ))
    (hlk : ∀ i j (h : i ≠ j), L.linkingNumber h = 0) {J : HabiroRing ℤ}
    (hJ : ∀ (r : ℕ) (z : ℂˣ), 1 ≤ r → IsPrimitiveRoot (z : ℂ) (4 * r) →
      ∀ (h : IsOfFinOrder ((z : ℂ) ^ 4)) (x : ℂ),
        (⟨L.sublink C, g, hg⟩ : SpatialFramedLink).IsWRTValue r z x ↔
          x = HabiroRing.eval ((z : ℂ) ^ 4) h J) :
    4 * ((PowerSeries.coeff 1 (HabiroRing.taylorOne J) : ℤ) : ℚ) =
      ∑ S ∈ (univ.filter fun x => κ x ∈ C).powerset,
        (∏ x ∈ S, -((u (κ x) : ℤ) : ℚ)) * PowerSeries.coeff (S.card + 1) (D.altTwo S) /
          4 ^ S.card := by
  classical
  set B : SpatialFramedLink := L.blackboard V.generic.immersed
  set ι : Fin C.card ↪ Fin L.numComponents := (C.orderEmbOfFin rfl).toEmbedding
  let G : SpatialFramedLink :=
    ⟨L.sublink C, fun a => B.framing (ι a), fun a => B.isFraming (ι a)⟩
  obtain ⟨E, hE⟩ := G.exists_representsFramed
  obtain ⟨κE, hlkE, hκE⟩ := hE.exists_evalAt_coloredBracket_eq (isUnit_T (R := ℤ) 1).unit
  rw [four_mul_coeff_one_taylorOne_of_threadValue
    (u := fun i : Fin (L.sublink C).numComponents => u (ι i)) κE hlkE hκE
    hu (fun i j h => hlk (ι i) (ι j) (ι.injective.ne h)) hJ]
  let Φ : E.Component ↪ D.Component := (κE.toEmbedding.trans ι).trans κ.symm.toEmbedding
  have hV : D.IsProjectionVia L V.strand := ⟨V.injective, V.mem_range,
    fun c => ⟨V.meets c, V.higher c, V.positive c⟩, V.next, V.free⟩
  have hs : ∀ y, E.selfWrithe y = D.selfWrithe (Φ y) := fun y => by
    have h₁ := ((E.doubledLinkingMatrix_self y).symm.trans (hlkE y y)).trans
      (congrArg (2 * ·) (dif_pos rfl))
    have h₂ := ((D.doubledLinkingMatrix_self (Φ y)).symm.trans
      (V.doubledLinkingMatrix_eq κ hκ (Φ y) (Φ y))).trans (congrArg (2 * ·) (dif_pos rfl))
    rw [show κ (Φ y) = ι (κE y) from κ.apply_symm_apply _] at h₂
    have e : G.framingNumber (κE y) =
        (L.blackboard V.generic.immersed).framingNumber (ι (κE y)) := rfl
    omega
  have hrange : ∀ x, x ∈ Set.range Φ ↔ κ x ∈ C := fun x => by
    have : κ x ∈ C ↔ κ x ∈ Set.range ι := by
      show κ x ∈ C ↔ κ x ∈ Set.range (C.orderEmbOfFin rfl)
      rw [range_orderEmbOfFin]
      rfl
    rw [this]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨κE y, (κ.apply_symm_apply _).symm⟩
    · rintro ⟨a, ha⟩
      exact ⟨κE.symm a, κ.injective (by
        rw [← ha]
        exact (κ.apply_symm_apply _).trans (congrArg ι (κE.apply_symm_apply a)))⟩
  have hcol : ∀ m : D.Component → ℤ, (∀ x, x ∉ Set.range Φ → m x = 0) →
      E.coloredBracket (m ∘ Φ) = D.coloredBracket m := fun m hm => by
    have h₁ := hκE fun a : Fin (L.sublink C).numComponents => m (κ.symm (ι a))
    have h₂ := hV.evalAt_coloredBracket_eq (isUnit_T (R := ℤ) 1).unit V.generic κ hκ (m ∘ κ.symm)
    rw [evalAt_variable] at h₁ h₂
    rw [show (m ∘ κ.symm) ∘ κ = m by funext x; simp] at h₂
    refine h₁.trans (h₂.trans ?_).symm
    refine (threadValue_sublink (isUnit_T (R := ℤ) 1).unit B.toFramedLink ι
      (fun i : Fin L.numComponents => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (m (κ.symm i)))
      fun c hc => ?_).trans rfl
    rw [hm (κ.symm c) fun h => hc ?_, Polynomial.Chebyshev.S_zero]
    have := (hrange _).1 h
    rw [show κ (κ.symm c) = c from κ.apply_symm_apply _] at this
    show c ∈ Set.range (C.orderEmbOfFin rfl)
    rw [range_orderEmbOfFin]
    exact this
  refine sum_bij (fun S _ => S.map Φ) (fun S _ => ?_) (fun U _ W _ h => map_injective Φ h)
    (fun S hS => ?_) fun S _ => ?_
  · refine mem_powerset.2 fun x hx => mem_filter.2 ⟨mem_univ x, (hrange x).1 ?_⟩
    obtain ⟨y, -, rfl⟩ := mem_map.1 hx
    exact Set.mem_range_self y
  · refine ⟨univ.filter fun y => Φ y ∈ S, mem_univ _, ?_⟩
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun hx => ?_⟩
    obtain ⟨y, rfl⟩ := (hrange x).2 (mem_filter.1 (mem_powerset.1 hS hx)).2
    exact ⟨y, hx, rfl⟩
  · rw [altTwo_map_eq Φ hs hcol, card_map, prod_map]
    refine congrArg (· / _) (congrArg (· * _) ?_)
    refine prod_congr rfl fun y _ => ?_
    rw [show κ (Φ y) = ι (κE y) from κ.apply_symm_apply _]

end Canon.LinkDiagram

end
