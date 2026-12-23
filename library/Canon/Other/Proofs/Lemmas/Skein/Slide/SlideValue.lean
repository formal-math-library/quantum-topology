import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.KirbyShell
import Canon.Other.Proofs.Lemmas.Skein.Slide.Coloured
import Canon.Other.Proofs.Lemmas.Skein.Slide.PlumbedValue
import Canon.Other.Proofs.Lemmas.Skein.Slide.RoundVanishing
import Canon.Other.Proofs.Lemmas.Skein.Slide.Torus

/-!
# The value of a slide over the Kirby colour

A plumbed pair in space consists of a core `x₁` and, above it, a curve `x₂` that crosses it once.
Beside a link away from the plumbing, and at a `4r`-th root of unity, the core carrying the Kirby
colour of level `r` cannot tell the colour `m` of their sum `x₃` from the twist of the colour times
the colour `m` of the curve `x₂`.

## Main results

* `Canon.Skein.Slide.exists_plumbedFunctional`
* `Canon.Skein.Slide.spaceBracket_threadEach_plumbedPair_band`
* `Canon.Skein.Slide.spaceBracket_threadEach_plumbedPair_band_even`: the same for the Kirby colour
  of even colours and an even colour.
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace Canon.Skein.Slide

open SkeinModule Torus

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- The Kirby colour of level `r` as a polynomial in a curve. -/
def kirbyPolynomial (A : Rˣ) (r : ℕ) : R[X] :=
  ∑ j ∈ Finset.range (r - 1), kirbyWeight (A⁻¹ ^ 2) 1 j • Chebyshev.S R (j : ℤ)

lemma aeval_kirbyPolynomial {B : Type*} [Ring B] [Algebra R B] (X : B) (r : ℕ) :
    aeval X (kirbyPolynomial A r) = kirbyElement (A⁻¹ ^ 2) X 1 (r - 1) := by
  simp only [kirbyPolynomial, kirbyElement, map_sum, map_smul, colour]

/-- At a `4r`-th root of unity at which `1 - A⁻⁴` is regular, `[r]` vanishes. -/
lemma weight_pred_eq_zero {r : ℕ} (hr : 1 ≤ r) (hA : A ^ (4 * r) = 1)
    (hreg : ∀ x : R, (1 - ((A⁻¹ ^ 2 : Rˣ) : R) ^ 2) * x = 0 → x = 0) :
    weight (A⁻¹ ^ 2) (r - 1) = 0 := by
  refine hreg _ ?_
  rw [one_sub_sq_mul_weight, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, sub_eq_zero]
  refine congrArg Units.val ?_
  rw [← inv_pow, inv_inv, ← pow_mul, ← pow_mul, eq_comm, inv_pow, inv_eq_iff_mul_eq_one, ← pow_add,
    show 2 * (r - 1 + 2) + 2 * (r - 1) = 4 * r by omega]
  exact hA

/-- The second and third curve of the torus satisfy the third relation of the slide. -/
lemma mul_third_slideRelations (A : Rˣ) :
    puncturedClass A x₂ * ((-(↑A⁻¹ : R) ^ 3) • puncturedClass A x₃) =
      ((A⁻¹ ^ 2 : Rˣ) : R) • (((-(↑A⁻¹ : R) ^ 3) • puncturedClass A x₃) * puncturedClass A x₂) +
        (((A⁻¹ ^ 2 : Rˣ) : R) ^ 3 - ((A⁻¹ ^ 2 : Rˣ) : R)) • puncturedClass A x₁ := by
  obtain ⟨-, h₂, -⟩ := commutator_relations (R := R) A
  have hA : (A : R) * ↑A⁻¹ = 1 := A.mul_inv
  have h := congrArg (fun x => (↑A⁻¹ : R) • x) h₂
  simp only [smul_sub, smul_smul, Units.inv_mul, one_smul, sub_eq_iff_eq_add] at h
  rw [mul_smul_comm, smul_mul_assoc, h, Units.val_pow_eq_pow_val]
  match_scalars <;> first
    | ring1
    | linear_combination (-(↑A⁻¹ : R) ^ 2 * ((A : R) * ↑A⁻¹ + 1)) * hA

variable {Ψ : punctured × openUnitInterval → EuclideanSpace ℝ (Fin 3)}

/-- Beside a link away from an embedded thickened punctured torus, the bracket is a linear
function on the skein algebra of the torus; it kills every multiple of the colour `r - 1` of the
core at a `4r`-th root of unity. -/
theorem exists_plumbedFunctional [Nontrivial R]
    (hΨ : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) ∞ Ψ) (hinj : Injective Ψ)
    (ho : IsOrientationPreserving (thickeningOrientation puncturedOrientation)
      (standardOrientation 3) Ψ)
    (S : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) (hSV : S.image ⊆ V)
    (hV : Disjoint (range Ψ) V) (Pₛ : Fin S.numComponents → R[X])
    (hreg : ∀ x : R, (((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) * x = 0 → x = 0)
    {r : ℕ} (hr : 1 ≤ r) (hA : A ^ (4 * r) = 1) (hrr : ∀ x : R, (r : R) * x = 0 → x = 0) :
    ∃ f : SkeinAlgebra puncturedOrientation R A →ₗ[R] R,
      (∀ P W, f (P * colour R (puncturedClass A x₁) ((r : ℤ) - 1) * W) = 0) ∧
      ∀ (γ δ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured) (P Q : R[X])
        (hd : Disjoint (plumbedPair hΨ hinj ho.injective_mfderiv γ δ).image S.image),
        f (aeval (puncturedClass A γ) P * aeval (puncturedClass A δ) Q) =
          SpaceBracket.spaceBracket A (threadEach (standardOrientation 3) A
            ((plumbedPair hΨ hinj ho.injective_mfderiv γ δ).union S hd)
            (Fin.append ![P, Q] Pₛ)) := by
  obtain ⟨S₀, hS₀⟩ := S.exists_map_subtypeVal_eq V hSV
  have hVo := (standardOrientation 3).isOrientationPreserving_restrict V
  have hS := hS₀ Subtype.val_injective hVo.injective_mfderiv
  have hfg : Disjoint (range Ψ) (range (Subtype.val : V → EuclideanSpace ℝ (Fin 3))) := by
    rw [Subtype.range_coe_subtype]
    exact hV
  subst hS
  set θ := threadEach ((standardOrientation 3).restrict V) A S₀ Pₛ
  refine ⟨(SpaceBracket.spaceBracket A).comp ((union₂ R A hΨ hinj ho contMDiff_subtype_val
    Subtype.val_injective hVo hfg).flip θ), fun P W => ?_, fun γ δ P Q hd => ?_⟩
  swap
  · refine (congrArg (fun x => SpaceBracket.spaceBracket A (union₂ R A hΨ hinj ho
      contMDiff_subtype_val Subtype.val_injective hVo hfg x θ))
      (threadEach_stack_flatLift γ δ P Q).symm).trans (congrArg _ ?_)
    exact (threadEach_union_map (γ.flatLift.stack δ.flatLift) S₀ ![P, Q] Pₛ hΨ hinj ho
      contMDiff_subtype_val Subtype.val_injective hVo hfg hd).symm
  -- a product of skeins is the skein threaded along a stack
  have hmul : ∀ (L K : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (punctured × openUnitInterval))
      (P : Fin L.numComponents → R[X]) (Q : Fin K.numComponents → R[X]),
      (show SkeinAlgebra puncturedOrientation R A from threadEach _ A L P) *
          (show SkeinAlgebra puncturedOrientation R A from threadEach _ A K Q) =
        (show SkeinAlgebra puncturedOrientation R A from
          threadEach (thickeningOrientation puncturedOrientation) A (L.stack K)
            (Fin.append P Q)) := fun L K P Q =>
    (threadEach_union_map L K P Q contMDiff_raise raise_injective
      (isOrientationPreserving_raise puncturedOrientation) contMDiff_lower lower_injective
      (isOrientationPreserving_lower puncturedOrientation) disjoint_range_raise_lower _).symm
  induction P using SkeinAlgebra.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [add_mul, map_add, ha, hb, add_zero]
  | hmk s L =>
  induction W using SkeinAlgebra.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [mul_add, map_add, ha, hb, add_zero]
  | hmk t K =>
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, map_smul, map_smul]
  have hL : SkeinAlgebra.mk puncturedOrientation R A L =
      (show SkeinAlgebra puncturedOrientation R A from threadEach _ A L fun _ => X) :=
    (threadEach_X L).symm
  have hK : SkeinAlgebra.mk puncturedOrientation R A K =
      (show SkeinAlgebra puncturedOrientation R A from threadEach _ A K fun _ => X) :=
    (threadEach_X K).symm
  have hx : colour R (puncturedClass A x₁) ((r : ℤ) - 1) =
      (show SkeinAlgebra puncturedOrientation R A from
        threadEach _ A x₁.flatLift fun _ => Chebyshev.S R ((r : ℤ) - 1)) :=
    isThreading_iff_eq_threadEach.1 (SkeinAlgebra.isThreading_flatLift x₁)
  rw [hL, hK, hx, hmul]
  erw [hmul]
  show s • t • SpaceBracket.spaceBracket A (union₂ R A hΨ hinj ho contMDiff_subtype_val
    Subtype.val_injective hVo hfg (threadEach (thickeningOrientation puncturedOrientation) A
      ((L.stack x₁.flatLift).stack K)
      (Fin.append (Fin.append (fun _ => X) fun _ => Chebyshev.S R ((r : ℤ) - 1)) fun _ => X)) θ) = 0
  refine (congrArg (fun z => s • t • z) (?_ : _ = (0 : R))).trans (by simp)
  have hd : Disjoint (((L.stack x₁.flatLift).stack K).map hΨ hinj ho.injective_mfderiv).image
      (S₀.map contMDiff_subtype_val Subtype.val_injective hVo.injective_mfderiv).image := by
    rw [FramedLink.image_map, FramedLink.image_map]
    exact hfg.mono (image_subset_range _ _) (image_subset_range _ _)
  refine (congrArg (SpaceBracket.spaceBracket A) (threadEach_union_map
    ((L.stack x₁.flatLift).stack K) S₀ _ Pₛ hΨ hinj ho contMDiff_subtype_val
    Subtype.val_injective hVo hfg hd).symm).trans ?_
  refine SpaceBracket.spaceBracket_threadEach_colour_eq_zero hreg hr hA hrr _
    (Fin.castAdd _ (Fin.castAdd _ (Fin.natAdd _ (0 : Fin 1)))) _ ?_
  exact (Fin.append_left _ _ _).trans ((Fin.append_left _ _ _).trans (Fin.append_right _ _ _))

/-- Beside a link away from the plumbing the bracket is a functional on the skein algebra of the
torus for which `x₁`, `x₂` and `(-A⁻³) x₃` are the curves of a coloured slide. -/
theorem exists_plumbedColouredSlide [Nontrivial R]
    (hΨ : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) ∞ Ψ) (hinj : Injective Ψ)
    (ho : IsOrientationPreserving (thickeningOrientation puncturedOrientation)
      (standardOrientation 3) Ψ)
    (S : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) (hSV : S.image ⊆ V)
    (hV : Disjoint (range Ψ) V) (Pₛ : Fin S.numComponents → R[X])
    (hreg : ∀ x : R, (((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) * x = 0 → x = 0)
    {r : ℕ} (hr : 1 ≤ r) (hA : A ^ (4 * r) = 1) (hrr : ∀ x : R, (r : R) * x = 0 → x = 0) :
    ∃ f : SkeinAlgebra puncturedOrientation R A →ₗ[R] R,
      ColouredSlide (A⁻¹ ^ 2) f (puncturedClass A x₁) (puncturedClass A x₂)
        ((-(↑A⁻¹ : R) ^ 3) • puncturedClass A x₃) (r - 1) ∧
      ∀ (γ δ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured) (P Q : R[X])
        (hd : Disjoint (plumbedPair hΨ hinj ho.injective_mfderiv γ δ).image S.image),
        f (aeval (puncturedClass A γ) P * aeval (puncturedClass A δ) Q) =
          SpaceBracket.spaceBracket A (threadEach (standardOrientation 3) A
            ((plumbedPair hΨ hinj ho.injective_mfderiv γ δ).union S hd)
            (Fin.append ![P, Q] Pₛ)) := by
  obtain ⟨f, hkill, hf⟩ := exists_plumbedFunctional hΨ hinj ho S V hSV hV Pₛ hreg hr hA hrr
  have hm : ((A⁻¹ ^ 2 : Rˣ) : R) ^ 2 = ((A ^ (-2 : ℤ) : Rˣ) : R) * ((A ^ (-2 : ℤ) : Rˣ) : R) := by
    rw [← Units.val_mul, ← Units.val_pow_eq_pow_val, ← pow_two]
    simp [zpow_neg]
  have hsub : 1 - ((A⁻¹ ^ 2 : Rˣ) : R) ^ 2 =
      ((A ^ (-2 : ℤ) : Rˣ) : R) * (((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) := by
    rw [hm, mul_sub, ← Units.val_mul, ← zpow_add]
    simp [← mul_pow]
  have hc : ∀ x : R, (1 - ((A⁻¹ ^ 2 : Rˣ) : R) ^ 2) * x = 0 → x = 0 := fun x hx => hreg x (by
    rw [hsub, mul_assoc] at hx
    exact (Units.mul_right_eq_zero _).1 hx)
  have hc' : ∀ x : R, (1 - ((A⁻¹ ^ 2 : Rˣ)⁻¹ : Rˣ).val ^ 2) * x = 0 → x = 0 := fun x hx => hc x (by
    have h : (((A⁻¹ ^ 2 : Rˣ)⁻¹ : Rˣ) : R) * ((A⁻¹ ^ 2 : Rˣ) : R) = 1 := Units.inv_mul _
    linear_combination (-((A⁻¹ ^ 2 : Rˣ) : R) ^ 2) * hx -
      x * ((((A⁻¹ ^ 2 : Rˣ)⁻¹ : Rˣ) : R) * ((A⁻¹ ^ 2 : Rˣ) : R) + 1) * h)
  have hn : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
  refine ⟨f, ?_, hf⟩
  exact
    { relations := Torus.slideRelations A
      mul_third := mul_third_slideRelations A
      weight_eq_zero := weight_pred_eq_zero hr hA hc
      cancel := hc'
      cancel' := hc
      kills := fun P W => by rw [hn]; exact hkill P W }

/-- Beside a link away from the plumbing the Kirby colour on the core `x₁` cannot tell the colour
`m` of the sum `x₃` from the twist of the colour times the colour `m` of the curve `x₂`. -/
theorem spaceBracket_threadEach_plumbedPair_band [Nontrivial R]
    (hΨ : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) ∞ Ψ) (hinj : Injective Ψ)
    (ho : IsOrientationPreserving (thickeningOrientation puncturedOrientation)
      (standardOrientation 3) Ψ)
    (S : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) (hSV : S.image ⊆ V)
    (hV : Disjoint (range Ψ) V) (Pₛ : Fin S.numComponents → R[X])
    (hreg : ∀ x : R, (((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) * x = 0 → x = 0)
    {r : ℕ} (hr : 1 ≤ r) (hA : A ^ (4 * r) = 1) (hrr : ∀ x : R, (r : R) * x = 0 → x = 0) (m : ℕ)
    (hd₃ : Disjoint (plumbedPair hΨ hinj ho.injective_mfderiv x₃ x₁).image S.image)
    (hd₂ : Disjoint (plumbedPair hΨ hinj ho.injective_mfderiv x₂ x₁).image S.image) :
    SpaceBracket.spaceBracket A (threadEach (standardOrientation 3) A
        ((plumbedPair hΨ hinj ho.injective_mfderiv x₃ x₁).union S hd₃)
        (Fin.append ![Chebyshev.S R (m : ℤ), kirbyPolynomial A r] Pₛ)) =
      twistValue A m * SpaceBracket.spaceBracket A (threadEach (standardOrientation 3) A
        ((plumbedPair hΨ hinj ho.injective_mfderiv x₂ x₁).union S hd₂)
        (Fin.append ![Chebyshev.S R (m : ℤ), kirbyPolynomial A r] Pₛ)) := by
  obtain ⟨f, hslide, hf⟩ := exists_plumbedColouredSlide hΨ hinj ho S V hSV hV Pₛ hreg hr hA hrr
  have hkey := map_colour_band f A hslide (s := 1) (by simp) m 1
  have hone : (-(A : R) ^ 3) * (-(↑A⁻¹ : R) ^ 3) = 1 := by
    rw [neg_mul_neg, ← mul_pow, Units.mul_inv, one_pow]
  rw [one_mul, one_mul, smul_smul, hone, one_smul, one_pow, one_mul, smul_eq_mul,
    ← aeval_kirbyPolynomial] at hkey
  rwa [colour, colour, hf x₃ x₁ _ _ hd₃, hf x₂ x₁ _ _ hd₂] at hkey

/-- The weight `(-1) ^ j [j + 1]` of the colour `j` is the value of a circle of that colour. -/
lemma kirbyWeight_eq_circleWeight (A : Rˣ) (j : ℕ) :
    kirbyWeight (A⁻¹ ^ 2) (1 : R) j = ProductToSum.circleWeight A j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [kirbyWeight, weight_zero, ProductToSum.circleWeight]
  | one => simp [kirbyWeight, weight, ProductToSum.circleWeight, zpow_neg, zpow_ofNat]; ring
  | more j h₀ h₁ =>
    have hS : ProductToSum.circleWeight A ((j + 2 : ℕ) : ℤ) =
        (-((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) *
            ProductToSum.circleWeight A ((j + 1 : ℕ) : ℤ) -
          ProductToSum.circleWeight A (j : ℤ) := by
      simp [ProductToSum.circleWeight, Chebyshev.S_add_two]
    rw [hS, ← h₀, ← h₁]
    simp only [kirbyWeight, weight_add_two, one_pow, one_mul, pow_succ]
    simp [zpow_neg, zpow_ofNat]
    ring

/-- The Kirby colours of signs `1` and `-1` add up to twice the even one. -/
lemma kirbyElement_add_kirbyElement_neg {B : Type*} [Ring B] [Algebra R B] (A : Rˣ) (X : B)
    (M : ℕ) :
    kirbyElement (A⁻¹ ^ 2) X 1 (2 * M) + kirbyElement (A⁻¹ ^ 2) X (-1) (2 * M) =
      (2 : R) • aeval X (ProductToSum.evenKirbyColour A M) := by
  induction M with
  | zero => simp [kirbyElement, ProductToSum.evenKirbyColour]
  | succ M ih =>
    have hw₀ : kirbyWeight (A⁻¹ ^ 2) (-1 : R) (2 * M) = kirbyWeight (A⁻¹ ^ 2) (1 : R) (2 * M) := by
      simp [kirbyWeight, pow_mul]
    have hw₁ : kirbyWeight (A⁻¹ ^ 2) (-1 : R) (2 * M + 1) =
        -kirbyWeight (A⁻¹ ^ 2) (1 : R) (2 * M + 1) := by
      simp [kirbyWeight, pow_succ _ (2 * M), pow_mul]
    rw [ProductToSum.evenKirbyColour, Finset.sum_range_succ, map_add, smul_add,
      ← ProductToSum.evenKirbyColour, ← ih, show 2 * (M + 1) = 2 * M + 1 + 1 by ring, kirbyElement,
      kirbyElement, kirbyElement, kirbyElement, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, hw₀, hw₁,
      kirbyWeight_eq_circleWeight A (2 * M), map_mul, aeval_C, ← Algebra.smul_def]
    push_cast
    simp only [colour]
    module

/-- Beside a link away from the plumbing the Kirby colour of even colours on the core `x₁` cannot
tell an even colour of the sum `x₃` from the twist of the colour times that colour of `x₂`. -/
theorem spaceBracket_threadEach_plumbedPair_band_even [Nontrivial R]
    (hΨ : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) ∞ Ψ) (hinj : Injective Ψ)
    (ho : IsOrientationPreserving (thickeningOrientation puncturedOrientation)
      (standardOrientation 3) Ψ)
    (S : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) (hSV : S.image ⊆ V)
    (hV : Disjoint (range Ψ) V) (Pₛ : Fin S.numComponents → R[X])
    (hreg : ∀ x : R, (((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) * x = 0 → x = 0)
    (h2 : ∀ x : R, 2 * x = 0 → x = 0) {M : ℕ} (hA : A ^ (2 * (2 * M + 1)) = 1)
    (hrr : ∀ x : R, ((2 * M + 1 : ℕ) : R) * x = 0 → x = 0) (k : ℕ)
    (hd₃ : Disjoint (plumbedPair hΨ hinj ho.injective_mfderiv x₃ x₁).image S.image)
    (hd₂ : Disjoint (plumbedPair hΨ hinj ho.injective_mfderiv x₂ x₁).image S.image) :
    SpaceBracket.spaceBracket A (threadEach (standardOrientation 3) A
        ((plumbedPair hΨ hinj ho.injective_mfderiv x₃ x₁).union S hd₃)
        (Fin.append ![Chebyshev.S R ((2 * k : ℕ) : ℤ), ProductToSum.evenKirbyColour A M] Pₛ)) =
      twistValue A (2 * k) * SpaceBracket.spaceBracket A (threadEach (standardOrientation 3) A
        ((plumbedPair hΨ hinj ho.injective_mfderiv x₂ x₁).union S hd₂)
        (Fin.append ![Chebyshev.S R ((2 * k : ℕ) : ℤ), ProductToSum.evenKirbyColour A M] Pₛ)) := by
  obtain ⟨f, hslide, hf⟩ := exists_plumbedColouredSlide hΨ hinj ho S V hSV hV Pₛ hreg
    (r := 2 * M + 1) (by omega)
    (by rw [show 4 * (2 * M + 1) = 2 * (2 * M + 1) * 2 by ring, pow_mul, hA, one_pow]) hrr
  rw [show 2 * M + 1 - 1 = 2 * M by omega] at hslide
  have hkey : ∀ s : R, s * s = 1 →
      f (colour R (puncturedClass A x₃) ((2 * k : ℕ) : ℤ) *
          kirbyElement (A⁻¹ ^ 2) (puncturedClass A x₁) s (2 * M)) =
        twistValue A (2 * k) * f (colour R (puncturedClass A x₂) ((2 * k : ℕ) : ℤ) *
          kirbyElement (A⁻¹ ^ 2) (puncturedClass A x₁) s (2 * M)) := fun s hs => by
    have h := map_colour_band f A hslide hs (2 * k) 1
    have hone : (-(A : R) ^ 3) * (-(↑A⁻¹ : R) ^ 3) = 1 := by
      rw [neg_mul_neg, ← mul_pow, Units.mul_inv, one_pow]
    rwa [one_mul, one_mul, smul_smul, hone, one_smul,
      show s ^ (2 * k) = 1 by rw [pow_mul, sq, hs, one_pow], one_mul, smul_eq_mul] at h
  rw [← hf x₃ x₁ _ _ hd₃, ← hf x₂ x₁ _ _ hd₂]
  refine sub_eq_zero.1 (h2 _ ?_)
  have hpos := hkey 1 (one_mul _)
  have hneg := hkey (-1) (by simp)
  have hsum : ∀ Y,
      (2 : R) * f (Y * aeval (puncturedClass A x₁) (ProductToSum.evenKirbyColour A M)) =
      f (Y * kirbyElement (A⁻¹ ^ 2) (puncturedClass A x₁) 1 (2 * M)) +
        f (Y * kirbyElement (A⁻¹ ^ 2) (puncturedClass A x₁) (-1) (2 * M)) := fun Y => by
    rw [← map_add, ← mul_add, kirbyElement_add_kirbyElement_neg, mul_smul_comm, map_smul,
      smul_eq_mul]
  have e₃ := hsum (colour R (puncturedClass A x₃) ((2 * k : ℕ) : ℤ))
  have e₂ := hsum (colour R (puncturedClass A x₂) ((2 * k : ℕ) : ℤ))
  simp only [colour] at hpos hneg e₃ e₂ ⊢
  linear_combination e₃ - twistValue A (2 * k) * e₂ + hpos + hneg

end Canon.Skein.Slide

end
