/-
Tests of transparent polynomials.
-/
import Canon.Skein.TransparentPolynomial
import Canon.Skein.Algebra.Sanity
import Canon.Lemmas.Skein.BandAnnulus
import Canon.Lemmas.Skein.Cores
import Canon.Lemmas.Skein.Homotopy.Invariance
import Canon.Lemmas.Skein.Threading
import Canon.Lemmas.Skein.TorusSlopeBand
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Tests of transparent polynomials

* Constant polynomials are transparent at every `ξ` (`isTransparent_C`), and the transparent
  polynomials at `ξ` are closed under sums and scalar multiples: they form a linear subspace of
  `ℂ[z]` containing the constants.
* Every polynomial is transparent at `ξ = -1` (`isTransparent_neg_one`): there a crossing can
  be changed, and the class of a framed link depends only on the homotopy classes of its
  components.  So the polynomial `z` is transparent at `-1`.
* The polynomial `z` is not transparent at a primitive twelfth root of unity
  (`not_isTransparent_X`).  In the thickened torus the longitude at height `3` is isotopic to the
  longitude at height `-3`, across the meridian at height `0`; the union of the meridian with
  the first is the product of the two curves in one order, its union with the second the
  product in the other order, and the two products differ.  So the isotopy of `K₁` to `K₂` is
  not one in the complement of `K`, and transparency is a condition.

So whether a nonconstant polynomial is transparent depends on `ξ`.  That the Chebyshev
polynomial `T_N` is transparent when `ξ ^ 4` is a primitive `N`-th root of unity is a theorem of
Lê; the case `N = 1`, `ξ = -1` of the polynomial `T_1 = z` is among the tests.
-/

namespace Skein.TransparentPolynomialSanity

open scoped Manifold ContDiff
open Polynomial Set

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {R : Type*} [CommRing R] (o : Manifold.Orientation I M) (A : Rˣ)

omit [IsManifold I ∞ M] in
/-- Two bands of a family of three bands form a family of bands. -/
theorem isBandFamily_pair {b : Fin 3 → ℝ × ℝ → M} (hb : IsBandFamily I b) {i j : Fin 3}
    (hij : i ≠ j) : IsBandFamily I ![b i, b j] := by
  have h := hb.reindex (σ := ![i, j]) (by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all)
  have e : (fun x => b (![i, j] x)) = ![b i, b j] := by
    funext x
    fin_cases x <;> rfl
  rwa [e] at h

/-- Threading a constant along the first of two disjoint framed knots and `X` along the second
gives the constant times the class of the second knot. -/
theorem thread_C_X [T2Space M] {b₀ b₁ : ℝ × ℝ → M} (hb : IsBandFamily I ![b₀, b₁]) (c : R)
    {L : FramedLink I M} (hL : (L : Set M) = bandSet (fun _ : Fin 1 => b₁)) :
    threadFamily o A ![C c, X] ![b₀, b₁] = c • SkeinModule.mk o R A L := by
  have hP : (![C c, X] : Fin 2 → R[X]) =
      fun i => monomial (![0, 1] i) (![c, 1] i) := by
    funext i
    fin_cases i
    · simp [monomial_zero_left]
    · simp [monomial_one_one_eq_X]
  rw [hP, thread_monomial]
  have hcable : cable I ![b₀, b₁] ![0, 1] = L := by
    refine FramedLink.ext ?_
    rw [coe_cable hb, hL]
    ext x
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      fin_cases i
      · simp [parallelStrip_zero] at ht
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          parallelStrip_one] at ht
        exact ⟨0, s, t, ht, rfl⟩
    · rintro ⟨-, s, t, ht, rfl⟩
      refine ⟨1, s, t, ?_, rfl⟩
      simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, parallelStrip_one]
      exact ht
  rw [hcable]
  simp [Fin.prod_univ_two]

end General

section NegOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- At `A = -1`, the class of `j` parallel copies of a framed knot `K` together with a framed
knot `K₁` does not change when `K₁` is replaced by a framed knot `K₂` isotopic to it in the
manifold, across `K` or not: the core curves of the two links are homotopic one by one. -/
theorem mk_cable_eq_of_isotopicB [T2Space M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) {b : Fin 3 → ℝ × ℝ → M} (hb : IsBandFamily I b)
    {L₁ L₂ : FramedLink I M} (h₁ : (L₁ : Set M) = bandSet (fun _ : Fin 1 => b 1))
    (h₂ : (L₂ : Set M) = bandSet (fun _ : Fin 1 => b 2)) (hiso : L₁.IsotopicB L₂) (j : ℕ) :
    SkeinModule.mk o ℂ (-1) (cable I ![b 0, b 1] ![j, 1]) =
      SkeinModule.mk o ℂ (-1) (cable I ![b 0, b 2] ![j, 1]) := by
  have pair : ∀ i : Fin 3, i ≠ 0 → IsBandFamily I ![b 0, b i] := by
    intro i hi
    have h := hb.reindex (σ := ![0, i]) (by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> simp_all [eq_comm])
    have e : (fun x => b (![0, i] x)) = ![b 0, b i] := by
      funext x
      fin_cases x <;> rfl
    rwa [e] at h
  have hp1 := pair 1 (by decide)
  have hp2 := pair 2 (by decide)
  have hb1 : IsBandFamily I (fun _ : Fin 1 => b 1) :=
    hb.reindex (σ := fun _ : Fin 1 => (1 : Fin 3)) (Function.injective_of_subsingleton _)
  have hb2 : IsBandFamily I (fun _ : Fin 1 => b 2) :=
    hb.reindex (σ := fun _ : Fin 1 => (2 : Fin 3)) (Function.injective_of_subsingleton _)
  -- the core curves of the two cables
  have hc1 := FramedLink.hasCores_coreLoop (hp1.cableBands ![j, 1])
    (coe_cable_eq_bandSet_cableBands hp1 ![j, 1])
  have hc2 := FramedLink.hasCores_coreLoop (hp2.cableBands ![j, 1])
    (coe_cable_eq_bandSet_cableBands hp2 ![j, 1])
  -- the core curves of `K₁` and `K₂` are homotopic, up to reversal
  obtain ⟨e, he⟩ := FramedLink.HasCores.exists_equiv_homotopic_of_isotopic hiso
    (FramedLink.hasCores_coreLoop hb1 h₁) (FramedLink.hasCores_coreLoop hb2 h₂)
  have he0 := he 0
  rw [Subsingleton.elim (e 0) 0] at he0
  -- the core curves of the cables: those along `K` agree, the last ones are those of `K₁`, `K₂`
  have hfst : ∀ l : Fin (∑ i, ![j, 1] i), (finSigmaFinEquiv.symm l).1 = 0 →
      (hp1.cableBands ![j, 1]).coreLoop l = (hp2.cableBands ![j, 1]).coreLoop l := by
    intro l hl
    ext z
    obtain ⟨s, rfl⟩ := Circle.exists_exp_two_pi_mul z
    rw [IsBandFamily.coreLoop_exp, IsBandFamily.coreLoop_exp]
    simp only [cableBands, subBandFamily, hl, Matrix.cons_val_zero]
  have hsnd : ∀ (i : Fin 3) (hi : IsBandFamily I ![b 0, b i])
      (hbi : IsBandFamily I (fun _ : Fin 1 => b i)) (l : Fin (∑ i, ![j, 1] i)),
      (finSigmaFinEquiv.symm l).1 = 1 →
      (hi.cableBands ![j, 1]).coreLoop l = hbi.coreLoop 0 := by
    intro i hi hbi l hl
    ext z
    obtain ⟨s, rfl⟩ := Circle.exists_exp_two_pi_mul z
    rw [IsBandFamily.coreLoop_exp, IsBandFamily.coreLoop_exp]
    have h2 : ((finSigmaFinEquiv.symm l).2 : ℕ) = 0 := by
      have := (finSigmaFinEquiv.symm l).2.2
      simp only [hl, Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
      omega
    simp only [cableBands, subBandFamily, hl, h2, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      subBand, widthAffine_apply, stripCentre, stripWidth]
    norm_num
  have hcase : ∀ l : Fin (∑ i, ![j, 1] i),
      (finSigmaFinEquiv.symm l).1 = 0 ∨ (finSigmaFinEquiv.symm l).1 = 1 := by
    intro l
    generalize (finSigmaFinEquiv.symm l).1 = i
    fin_cases i <;> simp
  rcases he0 with hh | hh
  · refine Homotopy.mk_eq_of_hasCores_of_homotopic o hE ℂ hc1 hc2 fun l => ?_
    rcases hcase l with hl | hl
    · rw [hfst l hl]
    · rw [hsnd 1 hp1 hb1 l hl, hsnd 2 hp2 hb2 l hl]
      exact hh
  · classical
    refine Homotopy.mk_eq_of_hasCores_of_homotopic o hE ℂ hc1
      (hc2.reverse {l | (finSigmaFinEquiv.symm l).1 = 1}) fun l => ?_
    rcases hcase l with hl | hl
    · have hmem : l ∉ {l : Fin (∑ i, ![j, 1] i) | (finSigmaFinEquiv.symm l).1 = 1} := by
        simp [hl]
      simp only [hmem, if_false]
      rw [hfst l hl]
    · have hmem : l ∈ {l : Fin (∑ i, ![j, 1] i) | (finSigmaFinEquiv.symm l).1 = 1} := hl
      simp only [hmem, if_true]
      rw [hsnd 1 hp1 hb1 l hl, hsnd 2 hp2 hb2 l hl]
      exact hh

end NegOne

/-- **Constants are transparent.**  For a constant polynomial `c`, the element `c(K) ∪ K_i` is
`c` times the class of `K_i`, and isotopic framed knots have the same class. -/
theorem isTransparent_C (ξ : ℂˣ) (c : ℂ) : IsTransparent ξ (C c) := by
  intro E _ _ H _ I M _ _ _ _ _ o b L₁ L₂ _ hb h₁ h₂ hiso
  rw [thread_C_X o ξ (isBandFamily_pair hb (by decide)) c h₁,
    thread_C_X o ξ (isBandFamily_pair hb (by decide)) c h₂,
    SkeinModule.mk_eq_of_isotopic o ℂ ξ hiso]

/-- The zero polynomial is transparent. -/
theorem isTransparent_zero (ξ : ℂˣ) : IsTransparent ξ 0 := by
  have h := isTransparent_C ξ 0
  rwa [C_0] at h

/-- The sum of two transparent polynomials is transparent. -/
theorem isTransparent_add {ξ : ℂˣ} {p q : ℂ[X]} (hp : IsTransparent ξ p)
    (hq : IsTransparent ξ q) : IsTransparent ξ (p + q) := by
  intro E _ _ H _ I M _ _ _ _ _ o b L₁ L₂ hdim hb h₁ h₂ hiso
  have e : ∀ r : ℂ[X], (![r, X] : Fin 2 → ℂ[X]) = Function.update ![(0 : ℂ[X]), X] 0 r := by
    intro r
    funext i
    fin_cases i <;> simp
  rw [e (p + q), thread_update_add, thread_update_add, ← e p, ← e q,
    hp E H I M o b L₁ L₂ hdim hb h₁ h₂ hiso, hq E H I M o b L₁ L₂ hdim hb h₁ h₂ hiso]

/-- A scalar multiple of a transparent polynomial is transparent. -/
theorem isTransparent_smul {ξ : ℂˣ} {p : ℂ[X]} (hp : IsTransparent ξ p) (c : ℂ) :
    IsTransparent ξ (c • p) := by
  intro E _ _ H _ I M _ _ _ _ _ o b L₁ L₂ hdim hb h₁ h₂ hiso
  have e : ∀ r : ℂ[X], (![r, X] : Fin 2 → ℂ[X]) = Function.update ![(0 : ℂ[X]), X] 0 r := by
    intro r
    funext i
    fin_cases i <;> simp
  rw [e (c • p), thread_update_smul, thread_update_smul, ← e p,
    hp E H I M o b L₁ L₂ hdim hb h₁ h₂ hiso]

/-- Adding a constant does not change whether a polynomial is transparent. -/
theorem isTransparent_add_C_iff {ξ : ℂˣ} {p : ℂ[X]} (c : ℂ) :
    IsTransparent ξ (p + C c) ↔ IsTransparent ξ p := by
  constructor
  · intro h
    have h' := isTransparent_add h (isTransparent_C ξ (-c))
    rwa [add_assoc, ← C_add, add_neg_cancel, C_0, add_zero] at h'
  · intro h
    exact isTransparent_add h (isTransparent_C ξ c)

/-- **Every polynomial is transparent at `ξ = -1`.**  There the two sides of the skein relation
at a crossing do not change when the crossing is changed, so the class of a framed link depends
only on the homotopy classes of its components, and an isotopy of `K₁` across `K` is a homotopy
of the components of `K ^ (j) ∪ K₁`. -/
theorem isTransparent_neg_one (p : ℂ[X]) : IsTransparent (-1) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact isTransparent_add hp hq
  | monomial j a =>
    intro E _ _ H _ I M _ _ _ _ _ o b L₁ L₂ hdim hb h₁ h₂ hiso
    have hP : (![monomial j a, X] : Fin 2 → ℂ[X]) =
        fun i => monomial (![j, 1] i) (![a, 1] i) := by
      funext i
      fin_cases i
      · simp
      · simp [monomial_one_one_eq_X]
    rw [hP, thread_monomial, thread_monomial, mk_cable_eq_of_isotopicB o hdim hb h₁ h₂ hiso j]

/-! ### A polynomial which is not transparent -/

section Torus

open AlgebraSanity

/-- The three bands of the test in the thickened torus: the vertical bands of half-height `1`
over the meridian `{(z, 1)}` at height `0`, and over the longitude `{(1, z)}` at the heights `3`
and `-3`. -/
noncomputable def bands (i : Fin 3) : ℝ × ℝ → (Circle × Circle) × ℝ :=
  verticalBand (Torus.slopeParam (![1, 0, 0] i) (![0, 1, 1] i)) (fun _ => ![0, 3, -3] i) 1

/-- The three bands are pairwise disjoint embedded annuli. -/
theorem isBandFamily_bands : IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) bands := by
  refine isBandFamily_verticalBand_const (I := (𝓡 1).prod (𝓡 1)) (r := fun _ => 1)
    (fun _ => one_pos) (fun i => Torus.contMDiff_slopeParam _ _)
    (fun i => Torus.periodic_slopeParam _ _) (fun i t => ?_) (fun i t t' e => ?_)
    (fun i j hij _ => ?_) (fun i t => BoundarylessManifold.isInteriorPoint)
  · refine Torus.mfderiv_slopeParam_ne_zero ?_ t
    fin_cases i <;> simp
  · refine (Torus.slopeParam_eq_iff ?_).1 e
    fin_cases i
    · exact isCoprime_one_left
    · exact isCoprime_one_right
    · exact isCoprime_one_right
  · fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num

/-- The set swept out by the band of the meridian and one of the two bands of the longitude. -/
theorem bandSet_pair (j : Fin 3) (hj : j ≠ 0) :
    bandSet ![bands 0, bands j] =
      torusCurve 1 0 ×ˢ Icc (-1 : ℝ) 1 ∪
        torusCurve 0 1 ×ˢ Icc (![0, 3, -3] j - 1) (![0, 3, -3] j + 1) := by
  have e : (![bands 0, bands j] : Fin 2 → ℝ × ℝ → (Circle × Circle) × ℝ) =
      fun i => verticalBand (![Torus.slopeParam 1 0, Torus.slopeParam 0 1] i)
        (fun _ => ![0, ![0, 3, -3] j] i) ((fun _ => 1) i) := by
    funext i
    fin_cases i
    · rfl
    · fin_cases j
      · exact absurd rfl hj
      · rfl
      · rfl
  rw [e, bandSet_verticalBand_const _ _ (fun _ => one_pos)]
  ext x
  simp only [mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    mem_union, range_slopeParam_eq_torusCurve, zero_sub, zero_add]

/-- **The polynomial `z` is not transparent at a primitive twelfth root of unity.**  In the
thickened torus, the union of the meridian at height `0` with the longitude at height `3` and
its union with the longitude at height `-3` have different classes, although the two longitudes
are isotopic. -/
theorem not_isTransparent_X {ξ : ℂˣ} (hξ : IsPrimitiveRoot ξ 12) : ¬ IsTransparent ξ X := by
  intro h
  have hb := isBandFamily_bands
  have hI : (-1 : ℝ) < 1 := by norm_num
  -- the two longitudes, isotopic in the thickened torus
  have hb1 : IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => bands 1) :=
    hb.reindex (σ := fun _ : Fin 1 => (1 : Fin 3)) (Function.injective_of_subsingleton _)
  have hb2 : IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => bands 2) :=
    hb.reindex (σ := fun _ : Fin 1 => (2 : Fin 3)) (Function.injective_of_subsingleton _)
  have hK₁ := FramedLink.coe_ofSet_bandSet hb1
  have hK₂ := FramedLink.coe_ofSet_bandSet hb2
  have hs : ∀ m : ℝ, bandSet (fun _ : Fin 1 =>
      verticalBand (Torus.slopeParam 0 1) (fun _ => m) 1) =
      ⋃ _ : Fin 1, range (Torus.slopeParam 0 1) ×ˢ Icc (m - 1) (m + 1) := fun m =>
    bandSet_verticalBand_const (fun _ : Fin 1 => Torus.slopeParam 0 1) (fun _ => m)
      (r := fun _ => 1) (fun _ => one_pos)
  have hiso : (FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (bandSet fun _ : Fin 1 => bands 1)).IsotopicB
      (FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (bandSet fun _ : Fin 1 => bands 2)) :=
    (FramedLink.bandIsotopic_of_iUnion_prod_Icc (I := (𝓡 1).prod (𝓡 1))
      (γ := fun _ : Fin 1 => Torus.slopeParam 0 1) (a := fun _ => 3 - 1) (b := fun _ => 3 + 1)
      (a' := fun _ => -3 - 1) (b' := fun _ => -3 + 1) (fun _ => by norm_num)
      (fun _ => by norm_num) (fun _ => Torus.contMDiff_slopeParam _ _)
      (fun _ => Torus.periodic_slopeParam _ _)
      (fun _ t => Torus.mfderiv_slopeParam_ne_zero (Or.inr one_ne_zero) t)
      (fun _ t t' e => (Torus.slopeParam_eq_iff isCoprime_one_right).1 e)
      (fun i j hij => absurd (Subsingleton.elim i j) hij)
      (fun _ t => BoundarylessManifold.isInteriorPoint)
      (hK₁.trans (hs 3)) (hK₂.trans (hs (-3)))).isotopic
  have hdim : Module.finrank ℝ ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ) = 3 := by
    simp [Module.finrank_prod]
  have key := h _ _ _ _ (thickenedOrientation Surface.torusOrientation) bands _ _ hdim hb hK₁
    hK₂ hiso
  -- both sides are classes of framed links
  have hXX : (![X, X] : Fin 2 → ℂ[X]) = fun _ => X := by
    funext i
    fin_cases i <;> rfl
  have hp1 := isBandFamily_pair hb (i := 0) (j := 1) (by decide)
  have hp2 := isBandFamily_pair hb (i := 0) (j := 2) (by decide)
  rw [hXX, thread_X _ ξ hp1 _ (FramedLink.coe_ofSet_bandSet hp1),
    thread_X _ ξ hp2 _ (FramedLink.coe_ofSet_bandSet hp2)] at key
  -- the two products of the meridian and the longitude
  obtain ⟨L₁, L₂, Lp, Lm, h₁, h₂, hp, hm, -, -⟩ := exists_mul_mk_mk_torus ℂ ξ
  have e1 : torusCurve (-1) 0 = torusCurve 1 0 := by
    ext x
    simp only [torusCurve, zpow_neg, zpow_one, zpow_zero, mem_range]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z⁻¹, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z⁻¹, by simp⟩
  have e2 : torusCurve (-1) 1 = range fun z : Circle => (z, z⁻¹) := by
    ext x
    simp only [torusCurve, zpow_neg, zpow_one, mem_range]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z⁻¹, by simp⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z⁻¹, by simp⟩
  have up := mk_torusCurve_union_of_det_eq_one ℂ ξ (p := 0) (q := 1) (r := -1) (s := 0)
    (by norm_num) (a := 2) (b := 4) (c := -1) (d := 1) (a₀ := -1) (b₀ := 1) (a₁ := -1)
    (b₁ := 1) (by norm_num) hI (by norm_num) hI hI
    (L := FramedLink.ofSet _ (bandSet ![bands 0, bands 1])) (L0 := Lm) (Li := Lp)
    (by
      rw [FramedLink.coe_ofSet_bandSet hp1, bandSet_pair 1 (by decide), union_comm, e1]
      norm_num)
    (by
      rw [hm]
      norm_num [e2])
    (by
      rw [hp]
      norm_num [torusCurve])
  have down := mk_torusCurve_union_of_det_eq_one ℂ ξ (p := 1) (q := 0) (r := 0) (s := 1)
    (by norm_num) (a := -1) (b := 1) (c := -4) (d := -2) (a₀ := -1) (b₀ := 1) (a₁ := -1)
    (b₁ := 1) hI (by norm_num) (by norm_num) hI hI
    (L := FramedLink.ofSet _ (bandSet ![bands 0, bands 2])) (L0 := Lp) (Li := Lm)
    (by
      have e3 : (![0, 3, -3] : Fin 3 → ℝ) 2 = -3 := rfl
      rw [FramedLink.coe_ofSet_bandSet hp2, bandSet_pair 2 (by decide), e3]
      norm_num)
    (by
      rw [hp]
      norm_num [torusCurve])
    (by
      rw [hm]
      norm_num [torusCurve])
  refine mul_mk_mk_torus_ne_swap hξ h₁ h₂ ?_
  rw [mul_mk_mk_torus ℂ ξ h₁ h₂ hp hm, mul_mk_mk_torus_swap ℂ ξ h₁ h₂ hp hm, ← up, ← down]
  exact key.symm

/-- For some nonzero complex number `ξ`, the polynomial `z` is not transparent at `ξ`. -/
theorem exists_not_isTransparent_X : ∃ ξ : ℂˣ, ¬ IsTransparent ξ X := by
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (12 : ℕ))) 12 :=
    Complex.isPrimitiveRoot_exp 12 (by norm_num)
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℂˣ, IsPrimitiveRoot ξ 12 :=
    ⟨hζ.isUnit (by norm_num) |>.unit, IsPrimitiveRoot.coe_units_iff.1 (by simpa using hζ)⟩
  exact ⟨ξ, not_isTransparent_X hξ⟩

end Torus

end Skein.TransparentPolynomialSanity
