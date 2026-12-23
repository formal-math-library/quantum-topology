import Canon.Lemmas.Surface.IntersectionSimpleDiagram
import Canon.Skein.FourHoledSphere.Coordinates
import Mathlib.Algebra.Polynomial.Degree.Defs

noncomputable section

open Set Topology

local notation "𝕀" => Ioo (-1 : ℝ) 1
local notation "D²" => Metric.closedBall (0 : ℂ) 1

namespace FourHoledSphere.Sanity

variable {v : Fin 4 ↪ ClosedSurface 0}

/-- Characterisation: the inner puncture `vᵢ` is an end of the arc `i`, so it lies on it. -/
theorem arcDecoration_inner_mem (d : ArcDecoration v) (i : Fin 3) :
    v i.castSucc ∈ range (d.arc i) :=
  ⟨0, d.arc_zero i⟩

/-- Characterisation: an inner puncture other than `vᵢ` does not lie on the arc `i`: it lies on
its own arc, and distinct arcs meet only at `v₃`. The punctures are distinct because `v` is an
embedding of `Fin 4`. -/
theorem arcDecoration_other_inner_notMem (d : ArcDecoration v) {i j : Fin 3} (h : i ≠ j) :
    v j.castSucc ∉ range (d.arc i) := by
  intro hm
  have h1 : v j.castSucc ∈ range (d.arc i) ∩ range (d.arc j) := ⟨hm, ⟨0, d.arc_zero j⟩⟩
  rw [d.inter_eq i j h, Set.mem_singleton_iff] at h1
  exact (Fin.castSucc_lt_last j).ne (v.injective h1)

/-- Non-instance: distinct arcs of a decoration are distinct maps (three copies of one arc are not
a decoration). -/
theorem arcDecoration_arc_ne (d : ArcDecoration v) {i j : Fin 3} (h : i ≠ j) :
    d.arc i ≠ d.arc j := by
  intro hij
  have h1 := d.inter_eq i j h
  rw [hij, Set.inter_self] at h1
  have a : d.arc j 0 ∈ range (d.arc j) := mem_range_self _
  rw [h1, Set.mem_singleton_iff, d.arc_zero] at a
  exact (Fin.castSucc_lt_last j).ne (v.injective a)

/-- Between its ends an arc of a decoration meets no puncture. At the puncture of either end this
is the injectivity of the embedded arc. Another inner puncture `v_j` lies on the arc `j`, and
distinct arcs meet only at `v₃` (`inter_eq`), while `v_j ≠ v₃` because `v` is an embedding of
`Fin 4`. -/
theorem arcDecoration_ne_puncture (d : ArcDecoration v) (i : Fin 3) (t : unitInterval)
    (h0 : t ≠ 0) (h1 : t ≠ 1) (j : Fin 4) : d.arc i t ≠ v j := by
  intro h
  rcases Fin.eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | rfl
  · by_cases hk : i = k
    · subst hk
      exact h0 ((d.isEmbedding i).injective (h.trans (d.arc_zero i).symm))
    · exact arcDecoration_other_inner_notMem d hk ⟨t, h⟩
  · exact h1 ((d.isEmbedding i).injective (h.trans (d.arc_one i).symm))

/-- Degenerate: the empty link (the unit) is a coordinate link. -/
theorem isCoordinateLink_empty :
    IsCoordinateLink v (FramedLink.empty (FiniteTypeSurface 0 (Finset.univ.map v) × 𝕀)) :=
  ⟨⟨fun k => Empty.elim k, fun a _ _ => Empty.elim a.1, fun k => Empty.elim k⟩,
    fun k => Empty.elim k⟩

/-- Characterisation: no component of a coordinate link is a trivial curve. -/
theorem isCoordinateLink_not_trivial {L : FramedLink (FiniteTypeSurface 0 (Finset.univ.map v) × 𝕀)}
    (hL : IsCoordinateLink v L) (k : L.ι) :
    ¬Surface.BoundsDisk (range (SurfaceFramedLink.core L k)) :=
  hL.1.2.2 k

/-- Cross-check with the library's peripheral curves: a component of a coordinate link that is a
`FiniteTypeSurface.IsPeripheralCurve` bounds a disc containing the outer puncture `v₃` (only
outer-peripheral components are allowed). -/
theorem isCoordinateLink_peripheral
    {L : FramedLink (FiniteTypeSurface 0 (Finset.univ.map v) × 𝕀)} (hL : IsCoordinateLink v L)
    (k : L.ι) (hP : FiniteTypeSurface.IsPeripheralCurve (range (SurfaceFramedLink.core L k))) :
    ∃ e : D² → ClosedSurface 0, IsEmbedding e ∧
      e '' {z | ‖(z : ℂ)‖ = 1} = Subtype.val '' range (SurfaceFramedLink.core L k) ∧
      v 3 ∈ range e := by
  obtain ⟨e, he, hb, w, ⟨hwV, hwe⟩, huniq⟩ := hP
  refine ⟨e, he, hb, ?_⟩
  obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hwV
  by_cases hj : j = Fin.last 3
  · subst hj
    exact hwe
  · exfalso
    obtain ⟨i, rfl⟩ : ∃ i : Fin 3, i.castSucc = j := ⟨j.castPred hj, Fin.castSucc_castPred j hj⟩
    refine hL.2 k i ⟨e, he, hb, fun j' => ⟨fun h => ?_, fun h => h ▸ hwe⟩⟩
    exact v.injective (huniq (v j') ⟨Finset.mem_map_of_mem _ (Finset.mem_univ _), h⟩)

/-- The geometric intersection number of the empty set with anything is `0`. -/
theorem geometricIntersection_empty {F : Type*} [TopologicalSpace F] (β : Set F) :
    geometricIntersection (∅ : Set F) β = 0 := by
  have key : geometricIntersection (∅ : Set F) β ≤
      ((Homeomorph.refl F : F → F) '' (∅ : Set F) ∩ (Homeomorph.refl F : F → F) '' β).encard := by
    rw [geometricIntersection_eq_iInf]
    exact iInf₂_le (fun _ _ => Homeomorph.refl F)
      (fun _ => ⟨continuous_snd, rfl, ∅, isCompact_empty, fun _ _ _ => rfl⟩)
  simpa using key

/-- Degenerate: the empty link has coordinates `(0, 0, 0)`. -/
theorem arcCoordinates_empty (d : ArcDecoration v) :
    arcCoordinates d (FramedLink.empty (FiniteTypeSurface 0 (Finset.univ.map v) × 𝕀))
      isCoordinateLink_empty = 0 := by
  have hE : (⋃ k, range (SurfaceFramedLink.core
      (FramedLink.empty (FiniteTypeSurface 0 (Finset.univ.map v) × 𝕀)) k)) = ∅ :=
    Set.iUnion_eq_empty.mpr fun k => Empty.elim k
  funext i
  simp [arcCoordinates, hE, geometricIntersection_empty]

/-- Index convention of the formula: if the intersection numbers with `α, β, γ` are `1, 1, 0`,
the coordinates are `(2, 0, 0)` (`a = x 0` counts `α`–`β` arcs; the formula has no halving). The
intersection numbers are assumed; no particular curve is asserted to have them. -/
theorem arcCoordinates_of_one_one_zero (d : ArcDecoration v)
    (L : FramedLink (FiniteTypeSurface 0 (Finset.univ.map v) × 𝕀)) (hL : IsCoordinateLink v L)
    (h0 : geometricIntersection (⋃ k, range (SurfaceFramedLink.core L k))
      (Subtype.val ⁻¹' range (d.arc 0)) = 1)
    (h1 : geometricIntersection (⋃ k, range (SurfaceFramedLink.core L k))
      (Subtype.val ⁻¹' range (d.arc 1)) = 1)
    (h2 : geometricIntersection (⋃ k, range (SurfaceFramedLink.core L k))
      (Subtype.val ⁻¹' range (d.arc 2)) = 0) :
    arcCoordinates d L hL = ![2, 0, 0] := by
  funext i
  fin_cases i <;> simp [arcCoordinates, h0, h1, h2]

/-- Index convention of the formula: if the intersection numbers with `α, β, γ` are all `1`, the
coordinates are `(1, 1, 1)`. The intersection numbers are assumed; no particular curve is
asserted to have them. -/
theorem arcCoordinates_of_one_one_one (d : ArcDecoration v)
    (L : FramedLink (FiniteTypeSurface 0 (Finset.univ.map v) × 𝕀)) (hL : IsCoordinateLink v L)
    (h : ∀ i, geometricIntersection (⋃ k, range (SurfaceFramedLink.core L k))
      (Subtype.val ⁻¹' range (d.arc i)) = 1) :
    arcCoordinates d L hL = ![1, 1, 1] := by
  funext i
  fin_cases i <;> simp [arcCoordinates, h]

/-- `(2, 0, 0)` and `(1, 1, 1)` have complexities `a + b + c` equal to `2` and `3`. -/
theorem linearComplexity_values :
    linearComplexity ![2, 0, 0] = 2 ∧ linearComplexity ![1, 1, 1] = 3 := ⟨rfl, rfl⟩

/-- Characterisation: a coordinatewise smaller, different point has strictly smaller `a + b + c`
(the ordering used in Lemma 5.5). -/
theorem linearComplexity_lt {x y : Fin 3 → ℕ} (hle : x ≤ y) (hne : x ≠ y) :
    linearComplexity x < linearComplexity y := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra h
    exact hne (funext fun i => not_not.mp fun hi => h ⟨i, hi⟩)
  have h0 : x 0 ≤ y 0 := hle 0
  have h1 : x 1 ≤ y 1 := hle 1
  have h2 : x 2 ≤ y 2 := hle 2
  unfold linearComplexity
  fin_cases i
  · have := lt_of_le_of_ne h0 hi; omega
  · have := lt_of_le_of_ne h1 hi; omega
  · have := lt_of_le_of_ne h2 hi; omega

/-- `(2, 0, 0)` and `(1, 1, 1)` have complexities `a² + b² + c²` equal to `4` and `3`. -/
theorem quadraticComplexity_values :
    quadraticComplexity ![2, 0, 0] = 4 ∧ quadraticComplexity ![1, 1, 1] = 3 := ⟨rfl, rfl⟩

/-- Characterisation: a coordinatewise smaller, different point has strictly smaller
`a² + b² + c²`. -/
theorem quadraticComplexity_lt {x y : Fin 3 → ℕ} (hle : x ≤ y) (hne : x ≠ y) :
    quadraticComplexity x < quadraticComplexity y := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra h
    exact hne (funext fun i => not_not.mp fun hi => h ⟨i, hi⟩)
  have h0 := Nat.pow_le_pow_left (hle 0) 2
  have h1 := Nat.pow_le_pow_left (hle 1) 2
  have h2 := Nat.pow_le_pow_left (hle 2) 2
  have hlt : ∀ j, x j ≠ y j → x j ^ 2 < y j ^ 2 := fun j hj =>
    Nat.pow_lt_pow_left (lt_of_le_of_ne (hle j) hj) two_ne_zero
  unfold quadraticComplexity
  fin_cases i
  · have := hlt 0 hi; omega
  · have := hlt 1 hi; omega
  · have := hlt 2 hi; omega

end FourHoledSphere.Sanity

namespace MvPolynomial.Sanity

open MvPolynomial

/-- The width of a monomial in finitely many variables counts the variables of positive power. -/
theorem monomialWidth_eq_card_filter {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι →₀ ℕ) :
    monomialWidth m = (Finset.univ.filter fun i => m i ≠ 0).card := by
  unfold monomialWidth
  congr 1
  ext i
  simp

/-- The exponent of `x²y³z` in the variables `x, y, z`. -/
abbrev x2y3z : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![2, 3, 1]

/-- The exponent of `x` in the variables `x, y, z`. -/
abbrev xOnly : Fin 3 →₀ ℕ := Finsupp.single 0 1

/-- The width of `x²y³z` is `3`. -/
theorem monomialWidth_x2y3z : monomialWidth x2y3z = 3 := by
  rw [monomialWidth_eq_card_filter]
  simp only [Finsupp.coe_equivFunOnFinite_symm]
  decide

/-- The maximal width of `x²y³z + x` is `3`. -/
theorem maxWidth_x2y3z_add_x :
    maxWidth (monomial x2y3z (1 : ℤ) + monomial xOnly 1) = 3 := by
  apply le_antisymm
  · apply Finset.sup_le
    intro m _
    calc monomialWidth m = m.support.card := rfl
      _ ≤ Finset.univ.card := Finset.card_le_univ _
      _ = 3 := by simp
  · refine monomialWidth_x2y3z.symm.le.trans (Finset.le_sup (f := monomialWidth) ?_)
    have hne : x2y3z ≠ xOnly := by
      intro h
      have := DFunLike.congr_fun h 0
      simp [xOnly] at this
    rw [mem_support_iff, coeff_add]
    simp [coeff_monomial, hne.symm]

/-- The maximal width of `x + y` is `1` (not the number `2` of variables occurring). -/
theorem maxWidth_x_add_y :
    maxWidth (monomial (Finsupp.single (0 : Fin 2) 1) (1 : ℤ) +
      monomial (Finsupp.single 1 1) 1) = 1 := by
  apply le_antisymm
  · apply Finset.sup_le
    intro m hm
    have hm' := support_add hm
    rw [Finset.mem_union] at hm'
    rcases hm' with hm' | hm' <;>
    · rw [Finset.mem_singleton.mp (support_monomial_subset hm'), monomialWidth,
        Finsupp.support_single _ one_ne_zero]
      rfl
  · have h1 : monomialWidth (Finsupp.single (0 : Fin 2) 1) = 1 := by
      rw [monomialWidth, Finsupp.support_single _ one_ne_zero]; rfl
    refine h1.symm.le.trans (Finset.le_sup (f := monomialWidth) ?_)
    have hne : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := by
      intro h
      have := DFunLike.congr_fun h 0
      simp at this
    rw [mem_support_iff, coeff_add]
    simp [coeff_monomial, hne]

/-- Degenerate: the maximal width of the zero polynomial is `0`. -/
theorem maxWidth_zero : maxWidth (0 : MvPolynomial (Fin 3) ℤ) = 0 := by
  simp [maxWidth]

end MvPolynomial.Sanity

namespace CoveringBouquet.Sanity

open CoveringBouquet MvPolynomial.Sanity

/-- One covering with two leaves: variables `N`, `q₁₁`, `q₁₂`. -/
abbrev V12 : Type := Var 1 fun _ => 2

/-- Two coverings with no leaves: variables `N₁`, `N₂`. -/
abbrev V20 : Type := Var 2 fun _ => 0

/-- The monomial `N^a q₁₁^b q₁₂^c`. -/
abbrev mono12 (a b c : ℕ) : V12 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (fun _ => a) fun p => ![b, c] p.2)

/-- The monomial `N₁^a N₂^b`. -/
abbrev mono20 (a b : ℕ) : V20 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim ![a, b] fun p => p.2.elim0)

/-- The total degree in the `N`s comes first: `N q₁₁⁵ ≺ N² q₁₁`. -/
theorem prec_totalDegree : MonomialPrec (mono12 1 5 0) (mono12 2 1 0) := by
  simp only [MonomialPrec, monomialKey, monomialWidth_eq_card_filter, Finsupp.comapDomain_apply,
    Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.single_apply, Finsupp.coe_equivFunOnFinite_symm]
  decide

/-- Then the width of `Q / ∏ N_k` in the `N`s: `N₁³ N₂ ≺ N₁² N₂²`. -/
theorem prec_widthQuotient : MonomialPrec (mono20 3 1) (mono20 2 2) := by
  simp only [MonomialPrec, monomialKey, monomialWidth_eq_card_filter, Finsupp.comapDomain_apply,
    Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.single_apply, Finsupp.coe_equivFunOnFinite_symm]
  decide

/-- The width in the `q`s comes before the powers of the `q`s: `N q₁₁⁵ ≺ N q₁₁ q₁₂`. -/
theorem prec_widthLeaves : MonomialPrec (mono12 1 5 0) (mono12 1 1 1) := by
  simp only [MonomialPrec, monomialKey, monomialWidth_eq_card_filter, Finsupp.comapDomain_apply,
    Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.single_apply, Finsupp.coe_equivFunOnFinite_symm]
  decide

/-- The power of `q₁₁` comes before that of `q₁₂`: `N q₁₁ q₁₂² ≺ N q₁₁² q₁₂`. -/
theorem prec_leafOrder : MonomialPrec (mono12 1 1 2) (mono12 1 2 1) := by
  simp only [MonomialPrec, monomialKey, monomialWidth_eq_card_filter, Finsupp.comapDomain_apply,
    Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.single_apply, Finsupp.coe_equivFunOnFinite_symm]
  decide

/-- Decided case off the source's domain (a monomial not divisible by `∏ N_k`): for one covering
with no leaves, the constant monomial has key `[0, 0, 0]`, so `1 ≺ N`. -/
theorem prec_const :
    monomialKey (γ := 1) (β := fun _ => 0) 0 = [0, 0, 0] ∧
      MonomialPrec (γ := 1) (β := fun _ => 0) 0 (Finsupp.single (.inl 0) 1) := by
  simp only [MonomialPrec, monomialKey, monomialWidth_eq_card_filter, Finsupp.comapDomain_apply,
    Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply]
  decide

end CoveringBouquet.Sanity

namespace FourHoledSphere.Sanity

variable {v : Fin 4 ↪ ClosedSurface 0}

/-- Characterisation: the outer puncture `v₃` lies on every arc of a decoration. -/
theorem arcDecoration_outer_mem (d : ArcDecoration v) (i : Fin 3) : v 3 ∈ range (d.arc i) :=
  ⟨1, d.arc_one i⟩

end FourHoledSphere.Sanity

namespace FourHoledSphere.Sanity.Petals

/-- An interior point of the disc is identified with no other point (genus `0`). -/
theorem mk_eq_mk_iff_of_norm_lt {w u : D²} (hu : ‖(u : ℂ)‖ < 1) :
    (Quotient.mk _ w : ClosedSurface 0) = Quotient.mk _ u ↔ w = u := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have h' := Quotient.exact h
  change Canon.Skein.polygonCode 0 w = Canon.Skein.polygonCode 0 u at h'
  unfold Canon.Skein.polygonCode at h'
  simp only [hu, ↓reduceIte] at h'
  split_ifs at h' with hw
  · exact Subtype.ext (Sum.inl_injective h')

/-- On the open unit ball the quotient map is an open embedding (open sets are saturated). -/
theorem isOpenEmbedding_mk_ball :
    IsOpenEmbedding fun z : {z : D² // ‖(z : ℂ)‖ < 1} =>
      (Quotient.mk _ z.1 : ClosedSurface 0) := by
  have hB : IsOpen {z : D² | ‖(z : ℂ)‖ < 1} := isOpen_lt (by fun_prop) continuous_const
  refine .of_continuous_injective_isOpenMap (continuous_quotient_mk'.comp continuous_subtype_val)
    (fun a b h => Subtype.ext ((mk_eq_mk_iff_of_norm_lt b.2).1 h)) fun U hU => ?_
  rw [← isQuotientMap_quotient_mk'.isOpen_preimage]
  convert hB.isOpenMap_subtype_val U hU using 1
  ext w
  constructor
  · rintro ⟨u, hu, hwu⟩
    exact ⟨u, hu, ((mk_eq_mk_iff_of_norm_lt u.2).1 hwu.symm).symm⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, hu, rfl⟩

/-- The open unit disc, as a subset of the closed one. -/
abbrev Ball : Type := {z : D² // ‖(z : ℂ)‖ < 1}

/-- The point `w` of the open cell. -/
def ball (w : ℂ) (hw : ‖w‖ < 1) : Ball := ⟨⟨w, mem_closedBall_zero_iff.2 hw.le⟩, hw⟩

/-- The point of `ClosedSurface 0` under a point of the open cell. -/
def mk (z : Ball) : ClosedSurface 0 := Quotient.mk _ z.1

theorem isEmbedding_mk : IsEmbedding mk := isOpenEmbedding_mk_ball.isEmbedding

theorem continuous_mk : Continuous mk := isEmbedding_mk.continuous

theorem mk_injective : Function.Injective mk := isEmbedding_mk.injective

/-- Two points of the open cell agree iff their complex coordinates do. -/
theorem mk_eq_mk_iff {a b : Ball} : mk a = mk b ↔ ((a.1 : D²) : ℂ) = b.1 :=
  ⟨fun h => congrArg (fun x : Ball => ((x.1 : D²) : ℂ)) (mk_injective h),
    fun h => congrArg mk (Subtype.ext (Subtype.ext h))⟩

/-- The teardrop map `z ↦ (1 − Re z)/4 · (1 + (Im z / 2) i)`: it sends `1` to `0` (the tip) and
the closed unit disc injectively into the cone `|Im u| ≤ Re u / 2`. -/
def tear (z : ℂ) : ℂ := (((1 - z.re) / 4 : ℝ) : ℂ) * (1 + ((z.im / 2 : ℝ) : ℂ) * Complex.I)

theorem tear_re (z : ℂ) : (tear z).re = (1 - z.re) / 4 := by
  simp only [tear, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.one_re, Complex.add_im, Complex.one_im, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

theorem tear_im (z : ℂ) : (tear z).im = (1 - z.re) / 4 * (z.im / 2) := by
  simp only [tear, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.one_re, Complex.add_im, Complex.one_im, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

theorem continuous_tear : Continuous tear := by
  unfold tear
  fun_prop

/-- A point of the closed unit disc has `|Re z| ≤ 1`, `|Im z| ≤ 1` and `Re z² + Im z² ≤ 1`. -/
theorem disc_facts {z : ℂ} (hz : ‖z‖ ≤ 1) :
    |z.re| ≤ 1 ∧ |z.im| ≤ 1 ∧ z.re * z.re + z.im * z.im ≤ 1 :=
  ⟨(Complex.abs_re_le_norm z).trans hz, (Complex.abs_im_le_norm z).trans hz, by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]
    exact pow_le_one₀ (norm_nonneg z) hz⟩

theorem tear_re_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 ≤ (tear z).re := by
  rw [tear_re]
  have := (abs_le.1 (disc_facts hz).1).2
  linarith

theorem tear_re_le {z : ℂ} (hz : ‖z‖ ≤ 1) : (tear z).re ≤ 1 / 2 := by
  rw [tear_re]
  have := (abs_le.1 (disc_facts hz).1).1
  linarith

/-- The teardrop lies in the cone `|Im u| ≤ Re u / 2`. -/
theorem abs_tear_im_le {z : ℂ} (hz : ‖z‖ ≤ 1) : |(tear z).im| ≤ (tear z).re / 2 := by
  have h1 := tear_re_nonneg hz
  obtain ⟨hs1, hs2⟩ := abs_le.1 (disc_facts hz).2.1
  rw [tear_re] at h1
  rw [tear_im, tear_re, abs_le]
  constructor <;> nlinarith [mul_nonneg h1 (sub_nonneg.2 hs2),
    mul_nonneg h1 (by linarith : (0 : ℝ) ≤ z.im + 1)]

/-- The teardrop map is injective on the closed unit disc. -/
theorem tear_injOn {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (h : tear z = tear w) : z = w := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rw [tear_re, tear_re] at hre
  rw [tear_im, tear_im] at him
  have e1 : z.re = w.re := by linarith
  apply Complex.ext e1
  by_cases h1 : z.re = 1
  · have hz2 := (disc_facts hz).2.2
    have hw2 := (disc_facts hw).2.2
    have e2 : w.re = 1 := by rw [← e1]; exact h1
    rw [h1] at hz2
    rw [e2] at hw2
    have hz0 : z.im = 0 := mul_self_eq_zero.1 (le_antisymm (by linarith) (mul_self_nonneg z.im))
    have hw0 : w.im = 0 := mul_self_eq_zero.1 (le_antisymm (by linarith) (mul_self_nonneg w.im))
    rw [hz0, hw0]
  · have hx : (1 - z.re) / 4 ≠ 0 := by
      intro h0
      apply h1
      linarith
    rw [← e1] at him
    have := mul_left_cancel₀ hx him
    linarith

theorem tear_one : tear 1 = 0 := by
  apply Complex.ext <;> simp [tear_re, tear_im]

theorem eq_one_of_tear_eq_zero {z : ℂ} (hz : ‖z‖ ≤ 1) (h : tear z = 0) : z = 1 :=
  tear_injOn hz (by simp) (h.trans tear_one.symm)

theorem tear_zero_ne : tear 0 ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  rw [tear_re] at this
  norm_num at this

/-- The rotation `iᵏ` applied to the `k`-th teardrop. -/
def rot (k : Fin 3) : ℂ := Complex.I ^ (k : ℕ)

theorem rot_ne_zero (k : Fin 3) : rot k ≠ 0 := pow_ne_zero _ Complex.I_ne_zero

theorem norm_rot (k : Fin 3) : ‖rot k‖ = 1 := by
  rw [rot, norm_pow, Complex.norm_I, one_pow]

/-- Points of the cone `|Im u| ≤ Re u / 2` rotated by distinct `iʲ, iᵏ` (`j, k < 3`) agree only at
`0`: the three rotated cones meet pairwise only at the origin. -/
theorem cone_eq_zero {j k : Fin 3} (hjk : j ≠ k) {u w : ℂ} (hu : |u.im| ≤ u.re / 2)
    (hw : |w.im| ≤ w.re / 2) (h : rot j * u = rot k * w) : u = 0 := by
  obtain ⟨a1, a2⟩ := abs_le.1 hu
  obtain ⟨b1, b2⟩ := abs_le.1 hw
  fin_cases j <;> fin_cases k <;> first | exact absurd rfl hjk | skip
  all_goals
    simp [rot, Complex.ext_iff, Complex.I_sq] at h
    obtain ⟨h1, h2⟩ := h
    rw [Complex.ext_iff, Complex.zero_re, Complex.zero_im]
    exact ⟨by linarith, by linarith⟩

/-- The `k`-th petal: the teardrop rotated by `iᵏ`. -/
def petal (k : Fin 3) (z : ℂ) : ℂ := rot k * tear z

theorem continuous_petal (k : Fin 3) : Continuous (petal k) := continuous_const.mul continuous_tear

/-- The petals lie in the open unit disc (`‖petal k z‖² ≤ (1/2)² + (1/4)² < 1`). -/
theorem norm_petal_lt {k : Fin 3} {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖petal k z‖ < 1 := by
  rw [petal, norm_mul, norm_rot, one_mul,
    ← pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm, Complex.normSq_apply]
  have h1 := tear_re_nonneg hz
  have h3 := tear_re_le hz
  obtain ⟨hi1, hi2⟩ := abs_le.1 (abs_tear_im_le hz)
  have hi3 : (tear z).im ≤ 1 / 4 := by linarith
  have hi4 : 0 ≤ (tear z).im + 1 / 4 := by linarith
  nlinarith [mul_nonneg h1 (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 hi3) hi4]

theorem petal_one (k : Fin 3) : petal k 1 = 0 := by rw [petal, tear_one, mul_zero]

theorem tear_eq_of_petal_eq {k : Fin 3} {z w : ℂ} (h : petal k z = petal k w) : tear z = tear w :=
  mul_left_cancel₀ (rot_ne_zero k) h

/-- A petal is injective on the closed unit disc. -/
theorem petal_injOn {k : Fin 3} {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (h : petal k z = petal k w) : z = w :=
  tear_injOn hz hw (tear_eq_of_petal_eq h)

/-- Only the tip `1` of the disc is sent to `0`. -/
theorem eq_one_of_petal_eq_zero {k : Fin 3} {z : ℂ} (hz : ‖z‖ ≤ 1) (h : petal k z = 0) : z = 1 :=
  eq_one_of_tear_eq_zero hz ((mul_eq_zero.1 h).resolve_left (rot_ne_zero k))

/-- Distinct petals meet only at the common tip `0`. -/
theorem tear_eq_zero_of_petal_eq {j k : Fin 3} (hjk : j ≠ k) {z w : ℂ} (hz : ‖z‖ ≤ 1)
    (hw : ‖w‖ ≤ 1) (h : petal j z = petal k w) : tear z = 0 :=
  cone_eq_zero hjk (abs_tear_im_le hz) (abs_tear_im_le hw) h

theorem eq_one_of_petal_eq {j k : Fin 3} (hjk : j ≠ k) {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (h : petal j z = petal k w) : z = 1 :=
  eq_one_of_tear_eq_zero hz (tear_eq_zero_of_petal_eq hjk hz hw h)

/-- The punctures in `ℂ`: `vₖ = iᵏ/4` (`k < 3`, the image of the centre of the disc under the
`k`-th petal) and `v₃ = 0` (the common tip). -/
def punct : Fin 4 → ℂ := Fin.snoc (fun k : Fin 3 => petal k 0) 0

theorem punct_castSucc (k : Fin 3) : punct k.castSucc = petal k 0 := by simp [punct]

theorem punct_last : punct (Fin.last 3) = 0 := by
  unfold punct
  rw [Fin.snoc_last]

theorem punct_three : punct 3 = 0 := punct_last

theorem norm_punct_lt (j : Fin 4) : ‖punct j‖ < 1 := by
  rcases Fin.eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | rfl
  · rw [punct_castSucc]
    exact norm_petal_lt (by simp)
  · rw [punct_last, norm_zero]
    exact zero_lt_one

theorem punct_injective : Function.Injective punct := by
  intro j j' h
  rcases Fin.eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | rfl <;>
    rcases Fin.eq_castSucc_or_eq_last j' with ⟨k', rfl⟩ | rfl
  · rw [punct_castSucc, punct_castSucc] at h
    by_cases hk : k = k'
    · rw [hk]
    · exact absurd (tear_eq_zero_of_petal_eq hk (by simp) (by simp) h) tear_zero_ne
  · rw [punct_castSucc, punct_last] at h
    exact absurd (eq_one_of_petal_eq_zero (by simp) h) zero_ne_one
  · rw [punct_last, punct_castSucc] at h
    exact absurd (eq_one_of_petal_eq_zero (by simp) h.symm) zero_ne_one
  · rfl

/-- The four punctures of `F_{0,4}` in the open cell: `v = (⟦1/4⟧, ⟦i/4⟧, ⟦-1/4⟧, ⟦0⟧)`. -/
def v : Fin 4 ↪ ClosedSurface 0 :=
  ⟨fun j => mk (ball (punct j) (norm_punct_lt j)), fun _ _ h => punct_injective (mk_eq_mk_iff.1 h)⟩

/-- A point of the unit interval, as a complex number, lies in the closed unit disc. -/
theorem norm_ofReal_le (t : unitInterval) : ‖((t : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t.2.1]
  exact t.2.2

/-- The point of the closed disc under a point of the unit interval: the radius from the centre
`0` of the disc to its point `1`. -/
def ofSeg (t : unitInterval) : D² := ⟨((t : ℝ) : ℂ), mem_closedBall_zero_iff.2 (norm_ofReal_le t)⟩

theorem continuous_ofSeg : Continuous ofSeg := by
  unfold ofSeg
  fun_prop

theorem isEmbedding_ofSeg : IsEmbedding ofSeg :=
  (continuous_ofSeg.isClosedEmbedding fun _ _ h =>
    Subtype.ext (Complex.ofReal_injective (congrArg (fun z : D² => (z : ℂ)) h))).isEmbedding

/-- The `k`-th petal as a map of the closed disc into the open cell. -/
def pB (k : Fin 3) (z : D²) : Ball :=
  ball (petal k z) (norm_petal_lt (mem_closedBall_zero_iff.1 z.2))

theorem continuous_pB (k : Fin 3) : Continuous (pB k) := by
  have := continuous_petal k
  unfold pB ball
  fun_prop

theorem pB_injective (k : Fin 3) : Function.Injective (pB k) := fun z w h =>
  Subtype.ext (petal_injOn (mem_closedBall_zero_iff.1 z.2) (mem_closedBall_zero_iff.1 w.2)
    (congrArg (fun x : Ball => ((x.1 : D²) : ℂ)) h))

theorem isEmbedding_pB (k : Fin 3) : IsEmbedding (pB k) :=
  ((continuous_pB k).isClosedEmbedding (pB_injective k)).isEmbedding

/-- The `k`-th arc: the image under the `k`-th petal of the radius from the centre of the disc to
its tip, the straight segment `t ↦ iᵏ (1 − t)/4`. -/
def arc (k : Fin 3) : C(unitInterval, ClosedSurface 0) :=
  ⟨fun t => mk (pB k (ofSeg t)),
    continuous_mk.comp ((continuous_pB k).comp continuous_ofSeg)⟩

theorem isEmbedding_arc (k : Fin 3) : IsEmbedding (arc k) :=
  isEmbedding_mk.comp ((isEmbedding_pB k).comp isEmbedding_ofSeg)

theorem arc_zero (k : Fin 3) : arc k 0 = v k.castSucc :=
  mk_eq_mk_iff.2 (by
    show petal k ((0 : ℝ) : ℂ) = punct k.castSucc
    rw [Complex.ofReal_zero, punct_castSucc])

theorem arc_one (k : Fin 3) : arc k 1 = v 3 :=
  mk_eq_mk_iff.2 (by
    show petal k ((1 : ℝ) : ℂ) = punct 3
    rw [Complex.ofReal_one, petal_one, punct_three])

end FourHoledSphere.Sanity.Petals

namespace FourHoledSphere.Sanity

open Petals in
/-- Figure 3 of Bullock–Przytycki §5.2 in the open cell of the polygon model: three straight
segments, the `k`-th from the inner puncture `vₖ = ⟦iᵏ/4⟧` to the outer puncture `v₃ = ⟦0⟧`,
pairwise meeting only at `v₃`.
Catalogue: qt-def-arc-crossing-coordinate-encoding-of-curves-on-the-four-holed. -/
def arcDecoration_prepWitness : ArcDecoration Petals.v where
  arc := Petals.arc
  isEmbedding := isEmbedding_arc
  arc_zero := Petals.arc_zero
  arc_one := Petals.arc_one
  inter_eq j k hjk := by
    ext y
    constructor
    · rintro ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
      have h' : petal j ((s : ℝ) : ℂ) = petal k ((t : ℝ) : ℂ) := (mk_eq_mk_iff.1 ht).symm
      have hs1 : ((s : ℝ) : ℂ) = 1 :=
        eq_one_of_petal_eq hjk (norm_ofReal_le s) (norm_ofReal_le t) h'
      have hs : s = 1 :=
        Subtype.ext (Complex.ofReal_injective (hs1.trans Complex.ofReal_one.symm))
      rw [Set.mem_singleton_iff, hs]
      exact Petals.arc_one j
    · intro hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨⟨1, Petals.arc_one j⟩, ⟨1, Petals.arc_one k⟩⟩

end FourHoledSphere.Sanity

namespace FourHoledSphere.Sanity

open Polynomial

/-- Agreement (Gilmer–Masbaum §6): `f` has degree exactly `n` — its degree is `n` and the
coefficient of `xⁿ` is non-zero — iff Mathlib's `Polynomial.degree f = n`.
Catalogue: qt-def-degree-exactly-n-for-a-polynomial. -/
theorem degree_eq_iff_natDegree_eq_and_coeff_ne_zero {R : Type*} [Semiring R] (f : R[X])
    (n : ℕ) : Polynomial.degree f = n ↔ f.natDegree = n ∧ f.coeff n ≠ 0 := by
  constructor
  · intro h
    have hn := natDegree_eq_of_degree_eq_some h
    have hf : f ≠ 0 := by
      rintro rfl
      simp at h
    refine ⟨hn, ?_⟩
    rw [← hn, coeff_natDegree]
    exact leadingCoeff_ne_zero.2 hf
  · rintro ⟨hn, hc⟩
    have hf : f ≠ 0 := fun h => hc (by simp [h])
    rw [degree_eq_natDegree hf, hn]

end FourHoledSphere.Sanity

