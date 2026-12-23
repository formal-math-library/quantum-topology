/-
Tests for the Kauffman multi-bracket of framed links of space.
-/
import Canon.Published2.KauffmanBracket.MultiBracket
import Canon.Export.Skein.ColouredLink.Sanity
import Canon.Lemmas.SharedLemmasB.SkeinModuleMap
import Canon.Lemmas.Export.Skein.BlackboardBracket
import Canon.Published2.KauffmanBracket.Space.Sanity
import Canon.Published2.KauffmanBracket.UnknotValue
import Canon.Topology.Knot.ColoredJones.KauffmanBracket.BracketValue

/-!
# Tests for `Published2.KauffmanBracket.multiBracket`

* Monomials give brackets of cables, the colour `z` the bracket of the link itself, and the value is
  linear in each colour.
* On a link with a blackboard diagram it is the multi-bracket of the diagram.
* The flat unknot evaluates its colour at the value of a circle; Chebyshev colours give the values
  of the coloured unknot.
* On a framed link given by tubes it is `Kauffman.multiBracket`, if the skein module of these links
  is free on the empty link.
-/

namespace Published2.KauffmanBracket.MultiBracketSanity

open scoped Manifold
open Polynomial Skein Export ColouredLinkSanity SpaceSanity

variable {R : Type*} [CommRing R] (A : Rˣ) {n : ℕ}
  (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))

/-- **Monomials** give brackets of cables. -/
theorem multiBracket_X_pow (hb : IsBandFamily (𝓡 3) b) (k : Fin n → ℕ) :
    multiBracket A (fun i => (X : R[X]) ^ k i) b = linkValue A (cable (𝓡 3) b k) := by
  have hL : IsBandParametrisation ⟨bandSet b, n, b, hb, rfl⟩ b := ⟨hb, rfl⟩
  exact congrArg (spaceBracket A) (colouredLink_X_pow _ A hL k)

/-- The colour `z` at every component gives the bracket of the link. -/
theorem multiBracket_X {L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hb : IsBandParametrisation L b) : multiBracket A (fun _ => (X : R[X])) b = linkValue A L :=
  congrArg (spaceBracket A) (colouredLink_X _ A hb)

/-- The value is additive in each colour. -/
theorem multiBracket_update_add (P : Fin n → R[X]) (i : Fin n) (p q : R[X]) :
    multiBracket A (Function.update P i (p + q)) b =
      multiBracket A (Function.update P i p) b + multiBracket A (Function.update P i q) b := by
  simp only [multiBracket, colouredLink_update_add, map_add]

/-- The value is homogeneous in each colour. -/
theorem multiBracket_update_smul (P : Fin n → R[X]) (i : Fin n) (c : R) (p : R[X]) :
    multiBracket A (Function.update P i (c • p)) b =
      c * multiBracket A (Function.update P i p) b := by
  simp only [multiBracket, colouredLink_update_smul, map_smul, smul_eq_mul]

/-- **Diagrams.** On a framed link that is isotopic to one with the blackboard framing of a diagram,
it is the multi-bracket of the diagram. -/
theorem multiBracket_eq_multiBracketAt {P : Diagram.PD} {o : P.Orientation}
    {K L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n} {D : Diagram.PlaneDiagram n}
    {comp : P.Dart → Fin n} {par : P.Dart → ℝ}
    (hK : ∀ i t, K.framing i t 2 = 0 ∧ inner ℝ (K.framing i t) (deriv (K.toFun i) t) = 0)
    (hP : P.IsMarking o D comp par) {e : P.Component ≃ Fin n}
    (he : ∀ d, e (P.componentOf d) = comp d) (hD : D.IsProjectionOf K.toLink)
    (hKL : K.IsotopicB L) {w : ℝ} (hw : 0 < w) (hb : IsBandFamily (𝓡 3) (L.bandOfWidth w))
    (q : Fin n → R[X]) :
    multiBracket A q (L.bandOfWidth w) = LinkPoly.multiBracketAt A P fun c => q (e c) := by
  rw [← bracket_thread_blackboard A hK hP he hD hKL hw hb q, multiBracket, spaceBracket_eq_bracket]
  exact congrArg (SkeinModule.bracket A) (colouredLink_eq_threadFamily _ A q hb)

/-- **The flat unknot** evaluates its colour at the value of a circle. -/
theorem multiBracket_flatUnknotBand (P : Fin 1 → R[X]) :
    multiBracket A P flatUnknotBand = (P 0).eval (unknotValue A) := by
  have h := bracketEquiv_colouredLink_flatUnknot A P
  rw [show -((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) = unknotValue A by rw [unknotValue]; ring] at h
  rw [← h, multiBracket, spaceBracket_eq_bracket]
  rfl

/-- With a Chebyshev colour the flat unknot has the value of the coloured unknot. -/
theorem multiBracket_flatUnknotBand_S (k : ℤ) :
    multiBracket A (fun _ => Chebyshev.S R k) flatUnknotBand = colouredUnknotValue A k :=
  multiBracket_flatUnknotBand A _

/-- At `A = 2` modulo `101` a circle has the value `-17 / 4 = 21`, and the flat unknot has the value
`43` at the colour `1 + 2 z`. -/
theorem multiBracket_two_flatUnknotBand :
    multiBracket two (fun _ => 1 + 2 * X) flatUnknotBand = 43 := by
  rw [multiBracket_flatUnknotBand]
  simp only [eval_add, eval_one, eval_mul, eval_ofNat, eval_X]
  decide

/-! ### Framed links given by tubes -/

section Tubes

open scoped TensorProduct unitInterval LaurentPolynomial ContDiff
open Set

/-- The coordinates of a point of space. -/
def coords (x : E3) : ℝ × ℝ × ℝ := (x 0, x 1, x 2)

variable {n : ℕ} {b : Fin n → ℝ × ℝ → E3} {o : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)}
  {o' : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)} {K : _root_.FramedLink (ℝ × ℝ × ℝ)}
  {A : ℤ[T;T⁻¹]ˣ}

theorem contMDiff_coords : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ coords := by
  rw [contMDiff_iff_contDiff]
  unfold coords
  fun_prop

theorem injective_coords : Function.Injective coords := by
  intro x y h
  ext i
  simp only [coords, Prod.mk.injEq] at h
  fin_cases i
  exacts [h.1, h.2.1, h.2.2]

/-- The framed link of disjoint parallel bands inside given bands. -/
theorem exists_framedLink_subBands {b : Fin n → ℝ × ℝ → ℝ × ℝ × ℝ}
    (hb : IsBandFamily 𝓘(ℝ, ℝ × ℝ × ℝ) b) (k : Fin n → ℕ) (u v : Fin n → ℕ → ℝ)
    (huv : ∀ i, ∀ j < k i, u i j < v i j) (hlo : ∀ i, ∀ j < k i, -1 ≤ u i j)
    (hhi : ∀ i, ∀ j < k i, v i j ≤ 1) (hord : ∀ i, ∀ j' < k i, ∀ j < j', v i j < u i j') :
    ∃ L : Skein.FramedLink 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ),
      (L : Set (ℝ × ℝ × ℝ)) =
        ⋃ i, b i '' (univ ×ˢ ⋃ j ∈ Finset.range (k i), Icc (u i j) (v i j)) := by
  have h := bandConditions_subBandFamily (p := -1) (q := 1) (W := {t : ℝ | |t| ≤ 1}) (by norm_num)
    hb k u v huv (fun i j hj t ht => abs_le.2 ⟨(hlo i j hj).trans ht.1, ht.2.trans (hhi i j hj)⟩)
    fun i j hj j' hj' hne => by
      rcases lt_or_gt_of_ne hne with h | h
      · exact disjoint_Icc_of_lt (hord i j' hj' j h)
      · exact (disjoint_Icc_of_lt (hord i j hj j' h)).symm
  refine ⟨⟨_, _, _, isBandFamily_of_Icc h, rfl⟩, ?_⟩
  exact (bandSet_eq_setOf_Icc _).trans (setOf_subBandFamily (by norm_num) b k u v huv)

/-- The class of a cable of a framed link given by tubes is the Kauffman bracket of the cable of its
bands, times the class of the empty link. -/
theorem skeinClass_cable_eq (hj : (Manifold.Orientation.euclidean 3).Preserves o coords)
    (ho : ∀ x, o'.toFun x = o.toFun x) (hb : IsBandFamily (𝓡 3) b) (e : Fin n ≃ K.ι)
    (hK : ∀ i s (t : I), 1 / 4 ≤ (t : ℝ) → (t : ℝ) ≤ 3 / 4 →
      K.toFun (e i) (Circle.exp (2 * Real.pi * s), t, ⟨1 / 2, by norm_num, by norm_num⟩) =
        coords (b i (s, 4 * t - 2)))
    (hA : (A : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1) (k : K.ι → ℕ) :
    Kauffman.skeinClass _ o' (K.cable k) = linkValue A (cable (𝓡 3) b fun i => k (e i)) •
      Kauffman.skeinClass _ o' (FramedLink.empty (ℝ × ℝ × ℝ)) := by
  obtain ⟨Φ, hΦ, -⟩ := SharedLemmasB.exists_skeinModule_map ho hA
  have hb' : IsBandFamily 𝓘(ℝ, ℝ × ℝ × ℝ) fun i p => coords (b i p) :=
    hb.comp_of_preserves contMDiff_coords injective_coords hj
  set k' : Fin n → ℕ := fun i => k (e i) with hk'
  set u : Fin n → ℕ → ℝ := fun i j => -1 + 8 * j / (4 * k' i - 3) with hu
  set v : Fin n → ℕ → ℝ := fun i j => -1 + (8 * j + 2) / (4 * k' i - 3) with hv
  have hpos : ∀ {i j}, j < k' i → (0 : ℝ) < 4 * k' i - 3 := fun {i j} hj => by
    have : (1 : ℝ) ≤ k' i := by exact_mod_cast (Nat.zero_le j).trans_lt hj
    linarith
  have huv : ∀ i, ∀ j < k' i, u i j < v i j := fun i j hj => by
    have := div_lt_div_of_pos_right (show (8 * j : ℝ) < 8 * j + 2 by linarith) (hpos hj)
    simp only [hu, hv]
    linarith
  have hlo : ∀ i, ∀ j < k' i, -1 ≤ u i j := fun i j hj => by
    have := div_nonneg (show (0 : ℝ) ≤ 8 * j by positivity) (hpos hj).le
    simp only [hu]
    linarith
  have hhi : ∀ i, ∀ j < k' i, v i j ≤ 1 := fun i j hj => by
    have h1 : (j : ℝ) + 1 ≤ k' i := by exact_mod_cast hj
    have := (div_le_iff₀ (hpos hj)).2 (show (8 * j + 2 : ℝ) ≤ 2 * (4 * k' i - 3) by linarith)
    simp only [hv]
    linarith
  have hord : ∀ i, ∀ j' < k' i, ∀ j < j', v i j < u i j' := fun i j' hj' j hjj => by
    have h1 : (j : ℝ) + 1 ≤ j' := by exact_mod_cast hjj
    have := div_lt_div_of_pos_right (show (8 * j + 2 : ℝ) < 8 * j' by linarith) (hpos hj')
    simp only [hu, hv]
    linarith
  obtain ⟨L, hL⟩ := exists_framedLink_subBands hb' k' u v huv hlo hhi hord
  have hribbon : (K.cable k).ribbon = L := by
    rw [hL]
    refine Subset.antisymm ?_ (iUnion_subset fun i => ?_)
    · rintro _ ⟨⟨κ, j⟩, θ, s, rfl⟩
      obtain ⟨i, rfl⟩ := e.surjective κ
      obtain ⟨r, rfl⟩ := Circle.exp_surjective θ
      have hp := hpos (i := i) j.2
      set t : I := (FramedLink.parallelCopy (k (e i)) j
        (Circle.exp r, FramedLink.band s, ⟨1 / 2, by norm_num, by norm_num⟩)).2.1 with ht
      have ht' : (4 * (t : ℝ) - 2) = -1 + (8 * j + 2 * s) / (4 * k' i - 3) := by
        have hp' : (4 * (k (e i) : ℝ) - 3) ≠ 0 := hp.ne'
        rw [ht, show k' i = k (e i) from rfl]
        simp only [FramedLink.parallelCopy, FramedLink.band, ContinuousMap.coe_mk]
        field_simp
        ring
      have h0 := div_nonneg (show (0 : ℝ) ≤ 8 * j + 2 * s by have := s.2.1; positivity) hp.le
      have h1 := div_le_div_of_nonneg_right (show (8 * j + 2 * s : ℝ) ≤ 8 * j + 2 by
        linarith [s.2.2]) hp.le
      have h2 := div_le_div_of_nonneg_right (show (8 * j : ℝ) ≤ 8 * j + 2 * s by
        linarith [s.2.1]) hp.le
      have h3 := hhi i j j.2
      simp only [hv] at h3
      refine mem_iUnion.2 ⟨i, (r / (2 * Real.pi), 4 * t - 2), ⟨mem_univ _, mem_iUnion₂.2
        ⟨j, Finset.mem_range.2 j.2, ?_, ?_⟩⟩, ?_⟩
      · rw [ht']; simp only [hu]; linarith
      · rw [ht']; simp only [hv]; linarith
      · have := hK i (r / (2 * Real.pi)) t (by linarith) (by linarith)
        rw [mul_div_cancel₀ _ (by positivity)] at this
        exact this.symm
    · rintro _ ⟨⟨r, t⟩, ⟨-, ht⟩, rfl⟩
      obtain ⟨j, hj, h1, h2⟩ := mem_iUnion₂.1 ht
      have hj' := Finset.mem_range.1 hj
      have hp := hpos hj'
      have hp' : (4 * (k (e i) : ℝ) - 3) ≠ 0 := hp.ne'
      have h3 := hlo i j hj'
      have h4 := hhi i j hj'
      simp only [hu, hv] at h1 h2 h3 h4
      obtain ⟨s, hs⟩ : ∃ s : I, (s : ℝ) = ((t + 1) * (4 * k' i - 3) - 8 * j) / 2 := by
        refine ⟨⟨((t + 1) * (4 * k' i - 3) - 8 * j) / 2, ?_, ?_⟩, rfl⟩
        · have := (div_le_iff₀ hp).1 (show 8 * (j : ℝ) / (4 * k' i - 3) ≤ t + 1 by linarith)
          linarith
        · have := (le_div_iff₀ hp).1 (show t + 1 ≤ (8 * (j : ℝ) + 2) / (4 * k' i - 3) by linarith)
          linarith
      refine ⟨⟨e i, j, hj'⟩, Circle.exp (2 * Real.pi * r), s, ?_⟩
      set t' : I := (FramedLink.parallelCopy (k (e i)) ⟨j, hj'⟩ (Circle.exp (2 * Real.pi * r),
          FramedLink.band s, ⟨1 / 2, by norm_num, by norm_num⟩)).2.1
      have ht' : (t' : ℝ) = (t + 2) / 4 := by
        change ((k (e i) : ℝ) - 1 + 2 * j + (1 + 2 * (s : ℝ)) / 4) / (4 * k (e i) - 3) = _
        rw [div_eq_div_iff hp' (by norm_num), hs, show k' i = k (e i) from rfl]
        ring
      refine (hK i r t' (by rw [ht']; linarith) (by rw [ht']; linarith)).trans ?_
      rw [ht', show 4 * ((t + 2) / 4) - 2 = t by ring]
  have h1 : SkeinModule.mk o ℤ[T;T⁻¹] A (cable 𝓘(ℝ, ℝ × ℝ × ℝ) (fun i p => coords (b i p)) k') =
      SkeinModule.mk o ℤ[T;T⁻¹] A L :=
    SkeinModule.mk_eq_of_isotopic o _ A
      (FramedLink.cable_bandIsotopic hb' k' u v huv hlo hhi hord L hL).isotopic
  have h2 := congrArg (SkeinModule.map (Manifold.Orientation.euclidean 3) o ℤ[T;T⁻¹] A coords)
    (spaceBracket_smul_empty A (SkeinModule.mk _ _ A (cable (𝓡 3) b k')))
  rw [SkeinModule.map_mk_cable contMDiff_coords injective_coords hj hb, map_smul, h1,
    SkeinModule.map_mk_of_coe_eq contMDiff_coords injective_coords hj (L' := ∅) (by simp)] at h2
  have h3 := congrArg Φ h2
  rw [map_smul, hΦ L _ hribbon, hΦ ∅ (FramedLink.empty _)
    (eq_empty_of_forall_notMem fun x ⟨κ, _⟩ => κ.elim)] at h3
  exact h3.symm

/-- **Framed links given by tubes.** If the skein module of these links is free on the empty link,
so that they have a bracket, their multi-bracket is that of the bands in the tubes. -/
theorem multiBracket_eq_kauffmanMultiBracket
    (hj : (Manifold.Orientation.euclidean 3).Preserves o coords)
    (ho : ∀ x, o'.toFun x = o.toFun x)
    (h : Function.Bijective (LinearMap.toSpanSingleton ℤ[T;T⁻¹] _
      (Kauffman.skeinClass _ o' (FramedLink.empty (ℝ × ℝ × ℝ)))))
    (hb : IsBandFamily (𝓡 3) b) (e : Fin n ≃ K.ι)
    (hK : ∀ i s (t : I), 1 / 4 ≤ (t : ℝ) → (t : ℝ) ≤ 3 / 4 →
      K.toFun (e i) (Circle.exp (2 * Real.pi * s), t, ⟨1 / 2, by norm_num, by norm_num⟩) =
        coords (b i (s, 4 * t - 2)))
    (hA : (A : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1) (P : K.ι → ℤ[T;T⁻¹][X]) :
    multiBracket A (fun i => P (e i)) b = Kauffman.multiBracket o' K (⨂ₜ[ℤ[T;T⁻¹]] κ, P κ) := by
  classical
  have hupd : ∀ (P : K.ι → ℤ[T;T⁻¹][X]) κ p, (fun i => Function.update P κ p (e i)) =
      Function.update (fun i => P (e i)) (e.symm κ) p := fun P κ p =>
    Function.update_comp_equiv P e κ p
  let f : MultilinearMap ℤ[T;T⁻¹] (fun _ : K.ι => ℤ[T;T⁻¹][X]) ℤ[T;T⁻¹] :=
    MultilinearMap.mk' (fun P => multiBracket A (fun i => P (e i)) b)
      (fun P κ p q => by simp only [hupd, multiBracket_update_add])
      (fun P κ c p => by simp only [hupd, multiBracket_update_smul, smul_eq_mul])
  have key : f = (Kauffman.multiBracket o' K).compMultilinearMap (PiTensorProduct.tprod _) := by
    refine Module.Basis.ext_multilinear (fun _ => Polynomial.basisMonomials _) fun k => ?_
    have h1 : f (fun κ => Polynomial.basisMonomials _ (k κ)) =
        linkValue A (cable (𝓡 3) b fun i => k (e i)) := by
      rw [← multiBracket_X_pow A b hb]
      simp only [f, MultilinearMap.mk'_apply, Polynomial.coe_basisMonomials,
        Polynomial.monomial_one_right_eq_X_pow]
    have h2 : Kauffman.multiBracketSkein o' K (⨂ₜ[ℤ[T;T⁻¹]] κ, Polynomial.basisMonomials _ (k κ)) =
        Kauffman.skeinClass _ o' (K.cable k) := by
      rw [Kauffman.multiBracketSkein, ← Basis.piTensorProduct_apply, Module.Basis.constr_basis]
    rw [h1, LinearMap.compMultilinearMap_apply, Kauffman.multiBracket, LinearMap.comp_apply, h2,
      skeinClass_cable_eq hj ho hb e hK hA k, map_smul, Kauffman.bracket_skeinClass_empty o' h,
      smul_eq_mul, mul_one]
  exact congrArg (fun g => g P) key

end Tubes

end Published2.KauffmanBracket.MultiBracketSanity
