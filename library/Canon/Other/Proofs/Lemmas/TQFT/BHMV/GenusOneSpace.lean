import Canon.Other.Proofs.Lemmas.DiagramAlgebra.ChebyshevQuantumInteger
import Canon.Other.Proofs.Lemmas.Skein.LensBasis.Pairing
import Canon.Other.Proofs.Lemmas.Skein.ModelReduction
import Canon.Other.Proofs.Lemmas.Skein.Slide.ShellAlgebra
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket
import Canon.Other.Proofs.Lemmas.Skein.Torus.Assembly
import Canon.Other.Proofs.Lemmas.Skein.Torus.PeripheralSpanning
import Canon.Other.Proofs.Lemmas.Skein.Torus.SpaceForm
import Canon.Other.Proofs.Lemmas.Skein.Torus.Spanning
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Cyclic
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Separation
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SpaceSpan
import Canon.Other.Proofs.Lemmas.TQFT.Handlebody.GenusOneCollar
import Canon.Other.Proofs.TQFT.BHMV.Representation
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The state space of the torus

Through the collar of genus one the pairing of the vacuum with the skeins that act on it is the
space form of the standard torus, which is a matrix coefficient of the vacuum representation. So
the colours of the longitude have the Hopf pairing `(-1) ^ (i + j) [(i + 1) (j + 1)]`, and at a
root of unity of odd order `N` they satisfy the relations of the level `N`, are eigenvectors of the
meridian and form a basis of the state space with `(N - 1) / 2` elements.

## Main results

* `Canon.GenusOneSpace.pairing_meridian_longitude`
* `Canon.GenusOneSpace.colour_sub_one`, `Canon.GenusOneSpace.colour_symm`
* `Canon.GenusOneSpace.aeval_chebyshevC_longitude`
* `Canon.GenusOneSpace.linearIndependent_colour`, `Canon.GenusOneSpace.span_colour_eq_top`
* `Canon.GenusOneSpace.finrank_eq`
-/

noncomputable section

open Polynomial Canon.Skein.Torus Canon.Skein.Torus.Vacuum
open scoped Manifold ContDiff

namespace Canon.GenusOneSpace

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The representation of the skeins of the standard torus on the state space of the handlebody
of genus one that it bounds. -/
def torusOperator : SkeinAlgebra orientation R A →ₐ[R] Module.End R (bhmvStateSpace R A [1]) :=
  (bhmvRepresentation R A GenusOneCollar.isBoundaryCollar_collar).comp
    (SkeinAlgebra.inducedMap R A FlatTorus.torusDiffeomorph.symm.contMDiff
      FlatTorus.torusDiffeomorph.symm.injective
      FlatTorus.isOrientationPreserving_torusDiffeomorph_symm)

/-- The vector of the empty link in the state space of genus one. -/
def vacuum : bhmvStateSpace R A [1] :=
  bhmvStateSpace.vector R A (FramedLink.emptyLink _ _)

/-- The pairing of a vector with the empty link outside, as a scalar. -/
def pairing : bhmvStateSpace R A [1] →ₗ[R] R :=
  Skein.SpaceBracket.spaceBracket A ∘ₗ BHMVPlanar.emptyPairing R A [1]

/-- The pairing of the vacuum moved by a skein is the space form of the standard torus. -/
theorem pairing_apply_vacuum (x : SkeinAlgebra orientation R A) :
    pairing A (torusOperator A x (vacuum A)) =
      torusFormOfSpace (Skein.SpaceBracket.spaceBracket A) x := by
  induction x using SkeinAlgebra.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hmk r L =>
    simp only [map_smul, LinearMap.smul_apply]
    congr 1
    let t := FlatTorus.torusDiffeomorph.symm
    have hto := FlatTorus.isOrientationPreserving_torusDiffeomorph_symm
    let hc := GenusOneCollar.isBoundaryCollar_collar
    obtain ⟨g, hg, hgi, hgimm, h0, h1⟩ := GenusOneCollar.exists_family
    set L' := L.map (Skein.contMDiff_thicken t.contMDiff)
      (t.injective.prodMap Function.injective_id)
      (Skein.isOrientationPreserving_thicken t.contMDiff hto).injective_mfderiv with hL'
    rw [torusOperator, AlgHom.comp_apply, SkeinAlgebra.inducedMap_mk, vacuum, pairing,
      LinearMap.comp_apply, torusFormOfSpace_mk]
    refine congrArg _ ?_
    obtain ⟨a, ha⟩ := L'.exists_image_subset_Ioi
    have hempty : (FramedLink.emptyLink (𝓡 3) (standardHandlebodyUnion [1])).image = ∅ := by
      simp [FramedLink.image, FramedLink.support, FramedLink.emptyLink]
    rw [isTQFTOperator_bhmvRepresentation R A hc L' a _ ha (by simp [hempty]) (by simp [hempty]),
      BHMVPlanar.emptyPairing_vector]
    have hf₀ : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) ∞
        (Subtype.val ∘ GenusOneCollar.collar ∘ Prod.map t id) :=
      contMDiff_subtype_val.comp (hc.contMDiff.comp (Skein.contMDiff_thicken t.contMDiff))
    have ho₀ : IsOrientationPreserving (Skein.thickeningOrientation orientation)
        (standardOrientation 3) (Subtype.val ∘ GenusOneCollar.collar ∘ Prod.map t id) :=
      (isOrientationPreserving_standardHandlebodyOrientation [1]).comp
        (hc.isOrientationPreserving.comp (Skein.isOrientationPreserving_thicken t.contMDiff hto)
          (hc.contMDiff.mdifferentiable (by simp))
          ((Skein.contMDiff_thicken t.contMDiff).mdifferentiable (by simp)))
        (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp))
        ((hc.contMDiff.comp (Skein.contMDiff_thicken t.contMDiff)).mdifferentiable (by simp))
    have e := LinearMap.congr_fun (SkeinModule.map_eq_of_family (R := R) (A := A) hg hgi hgimm h0 h1
      hf₀ contMDiff_spaceEmbedding
      (Subtype.val_injective.comp (hc.injective.comp (t.injective.prodMap Function.injective_id)))
      spaceEmbedding_injective ho₀ isOrientationPreserving_spaceEmbedding)
      (SkeinModule.mk _ R A L)
    rw [SkeinModule.map_mk, SkeinModule.map_mk] at e
    refine Eq.trans (SkeinModule.mk_eq_mk_of_isIsotopic
      (FramedLink.isIsotopic_of_support_eq ?_)) e
    rw [BHMVPlanar.inSpace, FramedLink.support_map, FramedLink.support_union, hL',
      FramedLink.map_map (hgf := hc.contMDiff.comp (Skein.contMDiff_thicken t.contMDiff))
        (hgfinj := hc.injective.comp (t.injective.prodMap Function.injective_id))
        (hgfimm := injective_mfderiv_comp hc.contMDiff (Skein.contMDiff_thicken t.contMDiff)
          hc.injective_mfderiv
          (Skein.isOrientationPreserving_thicken t.contMDiff hto).injective_mfderiv),
      show (FramedLink.emptyLink (𝓡 3) (standardHandlebodyUnion [1])).support = ∅ from
        Set.iUnion_eq_empty.2 fun i => i.elim0, Set.union_empty, FramedLink.support_map,
      FramedLink.support_map, Set.image_image]
    exact Set.image_congr' fun v => (tangentMap_comp_at v
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
      ((hc.contMDiff.comp (Skein.contMDiff_thicken t.contMDiff)).mdifferentiableAt
        (by simp))).symm

/-- The pairing of a moved vector of the vacuum. -/
lemma pairing_apply_apply (x y : SkeinAlgebra orientation R A) :
    pairing A (torusOperator A x (torusOperator A y (vacuum A))) =
      torusFormOfSpace (Skein.SpaceBracket.spaceBracket A) (x * y) := by
  rw [← pairing_apply_vacuum, map_mul, Module.End.mul_apply]

variable {K : Type*} [Field K] {A : Kˣ}

/-- A vector which every skein moves to a vector of pairing zero is zero. -/
theorem eq_zero_of_forall_pairing {v : bhmvStateSpace K A [1]}
    (hv : ∀ x, pairing A (torusOperator A x v) = 0) : v = 0 := by
  refine BHMVPlanar.eq_zero_of_forall_emptyPairing_eq_zero (BHMVPlanar.spanSpace K A)
    (isTQFTOperator_bhmvRepresentation K A GenusOneCollar.isBoundaryCollar_collar) fun z => ?_
  let t := FlatTorus.torusDiffeomorph.symm
  have ht := FlatTorus.isOrientationPreserving_torusDiffeomorph_symm
  obtain ⟨x, rfl⟩ : ∃ x, SkeinAlgebra.inducedMap K A t.contMDiff t.injective ht x = z :=
    ⟨_, SkeinAlgebra.map_map_of_leftInverse K A t.symm.contMDiff t.symm.injective
      ht.symm_diffeomorph t.contMDiff t.injective ht t.apply_symm_apply z⟩
  have h := hv x
  rw [pairing, LinearMap.comp_apply, torusOperator, AlgHom.comp_apply] at h
  obtain ⟨s, hs⟩ : ∃ s : K, ∀ y, y = BHMVPlanar.emptyPairing K A [1]
      (bhmvRepresentation K A GenusOneCollar.isBoundaryCollar_collar
        (SkeinAlgebra.inducedMap K A t.contMDiff t.injective ht x) v) →
      y = s • SkeinModule.mk (standardOrientation 3) K A (FramedLink.emptyLink _ _) := by
    generalize BHMVPlanar.emptyPairing K A [1] _ = y
    suffices ∃ s : K, y = s • SkeinModule.mk (standardOrientation 3) K A
        (FramedLink.emptyLink _ _) from this.imp fun s e _ hy => hy.trans e
    induction y using SkeinModule.induction_on with
    | h0 => exact ⟨0, (zero_smul _ _).symm⟩
    | hmk a L => obtain ⟨u, hu⟩ := BHMVPlanar.spanSpace K A L; exact ⟨a * u, by rw [hu, smul_smul]⟩
    | hadd a b ha hb =>
      obtain ⟨u, rfl⟩ := ha
      obtain ⟨w, rfl⟩ := hb
      exact ⟨u + w, (add_smul _ _ _).symm⟩
  rw [hs _ rfl, map_smul, Skein.SpaceBracket.spaceBracket_empty, smul_eq_mul, mul_one] at h
  rw [hs _ rfl, h, zero_smul]

/-- The eigenvalue of the meridian on the colour `j` of the longitude. -/
def meridianEigenvalue (A : Kˣ) (j : ℤ) : K :=
  -((A ^ (2 * j + 2) : Kˣ) : K) - ((A ^ (-(2 * j + 2)) : Kˣ) : K)

/-- The vector of the colour `j` of the longitude. -/
def colour (A : Kˣ) (j : ℤ) : bhmvStateSpace K A [1] :=
  torusOperator A (aeval (threaded A 1 0) (Chebyshev.S K j)) (vacuum A)

/-- The sequence of a polynomial in the longitude: its values at the eigenvalues of the meridian
times the quantum integers. -/
def sequence (A : Kˣ) (P : K[X]) : ℤ → K :=
  aeval (symm A (1, 0) : Module.End K (ℤ → K)) P (qInt (A ^ 2))

lemma sequence_apply (P : K[X]) (n : ℤ) :
    sequence A P n = P.eval (meridianEigenvalue A (n - 1)) * qInt (A ^ 2) n := by
  rw [sequence, aeval_symm_longitude, meridianEigenvalue, show 2 * (n - 1) + 2 = 2 * n by ring,
    neg_sub_left, neg_sub_left, add_comm]

/-- A space form on a threaded curve above a polynomial in the longitude. -/
lemma pairing_threaded_aeval (v : ℤ × ℤ) (P : K[X]) :
    pairing A (torusOperator A (threaded A v.1 v.2)
      (torusOperator A (aeval (threaded A 1 0) P) (vacuum A))) =
        symm A v (sequence A P) 1 := by
  rw [pairing_apply_apply]
  exact (isSpaceForm_torusFormOfSpace _ (Skein.SpaceBracket.spaceBracket_empty A)).apply_mul_aeval
    P v

/-- A space form on two threaded curves above a polynomial in the longitude. -/
lemma pairing_threaded_threaded_aeval (v w : ℤ × ℤ) (P : K[X]) :
    pairing A (torusOperator A (threaded A v.1 v.2) (torusOperator A (threaded A w.1 w.2)
      (torusOperator A (aeval (threaded A 1 0) P) (vacuum A)))) =
        symm A v (symm A w (sequence A P)) 1 := by
  rw [← Module.End.mul_apply, ← map_mul, threaded_mul_threaded_pair, map_add, map_smul, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_add, map_smul, map_smul,
    pairing_threaded_aeval, pairing_threaded_aeval, symm_symm]
  rfl

/-- The pairing of a polynomial in the longitude at the vacuum. -/
lemma pairing_aeval (P : K[X]) :
    pairing A (torusOperator A (aeval (threaded A 1 0) P) (vacuum A)) = sequence A P 1 := by
  have hφ := isSpaceForm_torusFormOfSpace _ (Skein.SpaceBracket.spaceBracket_empty A)
  rw [pairing_apply_vacuum, sequence_apply, qInt_sq_one, mul_one]
  have hδ : meridianEigenvalue A (1 - 1) = Vacuum.circleValue A := by
    simp [meridianEigenvalue, Vacuum.circleValue, zpow_ofNat]
    ring
  rw [hδ]
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, eval_add, hp, hq]
  | monomial n a =>
    rw [aeval_monomial, ← Algebra.smul_def, map_smul, eval_monomial, smul_eq_mul]
    congr 1
    induction n with
    | zero => simpa using hφ.map_one
    | succ n ih => rw [pow_succ', hφ.longitude_mul, ih, pow_succ']

/-- A polynomial in the longitude whose sequence is zero kills the vacuum. -/
theorem apply_eq_zero {P : K[X]} (h : sequence A P = 0) :
    torusOperator A (aeval (threaded A 1 0) P) (vacuum A) = 0 := by
  refine eq_zero_of_forall_pairing fun x => ?_
  refine (Submodule.span_le (p := LinearMap.ker (pairing A ∘ₗ
    (LinearMap.applyₗ (torusOperator A (aeval (threaded A 1 0) P) (vacuum A))).comp
      (torusOperator A).toLinearMap))).2 ?_
      (top_le_span_threadedFamily A (Submodule.mem_top : x ∈ _))
  rintro _ ⟨_ | v, rfl⟩
  · show pairing A (torusOperator A 1 _) = 0
    rw [map_one, Module.End.one_apply, pairing_aeval, h, Pi.zero_apply]
  · show pairing A (torusOperator A (threaded A v.1.1 v.1.2) _) = 0
    rw [pairing_threaded_aeval, h, map_zero, Pi.zero_apply]

/-- `(A² - A⁻²) [n] = A ^ 2n - A ^ (-2n)`. -/
lemma sub_mul_qInt_sq (n : ℤ) :
    (((A ^ (2 : ℤ) : Kˣ) : K) - ((A ^ (-2 : ℤ) : Kˣ) : K)) * qInt (A ^ 2) n =
      ((A ^ (2 * n) : Kˣ) : K) - ((A ^ (-(2 * n)) : Kˣ) : K) := by
  have h : ∀ k : ℕ, (((A ^ (2 : ℤ) : Kˣ) : K) - ((A ^ (-2 : ℤ) : Kˣ) : K)) * qInt (A ^ 2) k =
      ((A ^ (2 * (k : ℤ)) : Kˣ) : K) - ((A ^ (-(2 * (k : ℤ))) : Kˣ) : K) := fun k => by
    rw [qInt_natCast, show A ^ (2 : ℤ) = A ^ 2 from zpow_ofNat A 2,
      show A ^ (-2 : ℤ) = (A ^ 2)⁻¹ by rw [zpow_neg, zpow_ofNat], sub_mul_qNat,
      ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, zpow_neg,
      show A ^ (2 * (k : ℤ)) = (A ^ 2) ^ k by rw [zpow_mul, zpow_ofNat, zpow_natCast], inv_pow]
  rcases n.eq_nat_or_neg with ⟨k, rfl | rfl⟩
  · exact h k
  · rw [qInt_neg, mul_neg, h, mul_neg, neg_neg, neg_sub]

/-- The sequence of a colour: `(-1) ^ j [n (j + 1)]`. -/
theorem sequence_chebyshevS (hq : ((A ^ (2 : ℤ) : Kˣ) : K) - ((A ^ (-2 : ℤ) : Kˣ) : K) ≠ 0)
    (j n : ℤ) : sequence A (Chebyshev.S K j) n =
      (((-1 : Kˣ) ^ j : Kˣ) : K) * qInt (A ^ 2) (n * (j + 1)) := by
  refine mul_left_cancel₀ hq ?_
  rw [sequence_apply, mul_left_comm, sub_mul_qInt_sq, mul_left_comm _ (((-1 : Kˣ) ^ j : Kˣ) : K),
    sub_mul_qInt_sq, meridianEigenvalue, show 2 * (n - 1) + 2 = n * 2 by ring,
    show -(n * 2) = n * -2 by ring, show 2 * n = n * 2 by ring, show -(n * 2) = n * -2 by ring,
    zpow_mul, zpow_mul, mul_comm, ProductToSum.mul_eval_chebyshevS, ← zpow_mul, ← zpow_mul]
  congr 2 <;> ring_nf

/-- The meridian multiplies a colour by its eigenvalue. -/
theorem meridian_colour (hq : ((A ^ (2 : ℤ) : Kˣ) : K) - ((A ^ (-2 : ℤ) : Kˣ) : K) ≠ 0) (j : ℤ) :
    torusOperator A (threaded A 0 1) (colour A j) = meridianEigenvalue A j • colour A j := by
  have hg : symm A (0, 1) (sequence A (Chebyshev.S K j)) =
      meridianEigenvalue A j • sequence A (Chebyshev.S K j) := by
    funext n
    refine mul_left_cancel₀ hq ?_
    rw [Pi.smul_apply, smul_eq_mul, symm_apply, factor_zero_one, factor_zero_neg_one,
      sequence_chebyshevS hq, sequence_chebyshevS hq, sequence_chebyshevS hq,
      meridianEigenvalue]
    have hw := fun m => sub_mul_qInt_sq (A := A) m
    have hz : ∀ a b : ℤ, ((A ^ a : Kˣ) : K) * ((A ^ b : Kˣ) : K) = ((A ^ (a + b) : Kˣ) : K) :=
      fun a b => by rw [zpow_add, Units.val_mul]
    linear_combination (norm := ring_nf)
      -((((-1 : Kˣ) ^ j : Kˣ) : K)) * hw ((n + 1) * (j + 1)) -
        (((-1 : Kˣ) ^ j : Kˣ) : K) * hw ((n - 1) * (j + 1)) +
        (((-1 : Kˣ) ^ j : Kˣ) : K) * (((A ^ (2 * j + 2) : Kˣ) : K) +
          ((A ^ (-(2 * j + 2)) : Kˣ) : K)) * hw (n * (j + 1)) +
        (((-1 : Kˣ) ^ j : Kˣ) : K) * (hz (2 * j + 2) (2 * (n * (j + 1))) +
          hz (-(2 * j + 2)) (2 * (n * (j + 1))) - hz (2 * j + 2) (-(2 * (n * (j + 1)))) -
          hz (-(2 * j + 2)) (-(2 * (n * (j + 1)))))
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_pairing fun x => ?_
  rw [map_sub, map_smul, map_sub, map_smul, sub_eq_zero, colour]
  refine LinearMap.congr_fun (f := pairing A ∘ₗ (LinearMap.applyₗ (torusOperator A (threaded A 0 1)
      (torusOperator A (aeval (threaded A 1 0) (Chebyshev.S K j)) (vacuum A)))).comp
        (torusOperator A).toLinearMap)
    (g := meridianEigenvalue A j • (pairing A ∘ₗ (LinearMap.applyₗ
      (torusOperator A (aeval (threaded A 1 0) (Chebyshev.S K j)) (vacuum A))).comp
        (torusOperator A).toLinearMap))
    (LinearMap.ext_on_range (top_le_iff.1 (top_le_span_threadedFamily A)) fun o => ?_) x
  rcases o with _ | v
  · show pairing A (torusOperator A 1 (torusOperator A (threaded A 0 1)
        (torusOperator A (aeval (threaded A 1 0) (Chebyshev.S K j)) (vacuum A)))) =
      meridianEigenvalue A j • pairing A (torusOperator A 1
        (torusOperator A (aeval (threaded A 1 0) (Chebyshev.S K j)) (vacuum A)))
    rw [map_one, Module.End.one_apply, Module.End.one_apply, pairing_threaded_aeval (0, 1),
      pairing_aeval, hg]
    rfl
  · show pairing A (torusOperator A (threaded A v.1.1 v.1.2) (torusOperator A (threaded A 0 1)
        (torusOperator A (aeval (threaded A 1 0) (Chebyshev.S K j)) (vacuum A)))) =
      meridianEigenvalue A j • pairing A (torusOperator A (threaded A v.1.1 v.1.2)
        (torusOperator A (aeval (threaded A 1 0) (Chebyshev.S K j)) (vacuum A)))
    rw [pairing_threaded_threaded_aeval v.1 (0, 1), hg, map_smul, pairing_threaded_aeval]
    rfl

/-- A polynomial in the meridian multiplies a colour by its value at the eigenvalue. -/
lemma aeval_meridian_colour (hq : ((A ^ (2 : ℤ) : Kˣ) : K) - ((A ^ (-2 : ℤ) : Kˣ) : K) ≠ 0)
    (P : K[X]) (j : ℤ) :
    torusOperator A (aeval (threaded A 0 1) P) (colour A j) =
      P.eval (meridianEigenvalue A j) • colour A j := by
  induction P using Polynomial.induction_on with
  | C a => simp [Algebra.algebraMap_eq_smul_one]
  | add p q hp hq' => simp only [map_add, LinearMap.add_apply, hp, hq', eval_add, add_smul]
  | monomial n a hn =>
    rw [show C a * X ^ (n + 1) = (C a * X ^ n) * X by ring, map_mul, map_mul, aeval_X,
      Module.End.mul_apply, meridian_colour hq, map_smul, hn, smul_smul, eval_mul_X, mul_comm]

/-- The Hopf pairing of the colour `i` of the meridian with the colour `j` of the longitude. -/
theorem pairing_meridian_longitude
    (hq : ((A ^ (2 : ℤ) : Kˣ) : K) - ((A ^ (-2 : ℤ) : Kˣ) : K) ≠ 0) (i j : ℤ) :
    pairing A (torusOperator A (aeval (threaded A 0 1) (Chebyshev.S K i)) (colour A j)) =
      (((-1 : Kˣ) ^ (i + j) : Kˣ) : K) * qInt (A ^ 2) ((i + 1) * (j + 1)) := by
  rw [aeval_meridian_colour hq, map_smul, colour, pairing_aeval, smul_eq_mul, sequence_chebyshevS
      hq, one_mul]
  have e := sequence_chebyshevS hq i (j + 1)
  rw [sequence_apply, add_sub_cancel_right] at e
  rw [mul_left_comm, e, ← mul_assoc, ← Units.val_mul, ← zpow_add, add_comm j i, mul_comm (j + 1)]

/-- The pairing of a colour with the vacuum. -/
theorem pairing_colour (hq : ((A ^ (2 : ℤ) : Kˣ) : K) - ((A ^ (-2 : ℤ) : Kˣ) : K) ≠ 0) (j : ℤ) :
    pairing A (colour A j) = (((-1 : Kˣ) ^ j : Kˣ) : K) * qInt (A ^ 2) (j + 1) := by
  rw [colour, pairing_aeval, sequence_chebyshevS hq, one_mul]

/-- A subspace that holds the vacuum and is kept by the longitude and the meridian is the whole
state space of the torus. -/
theorem eq_top_of_invariant (hq : ((A ^ (2 : ℤ) : Kˣ) : K) - ((A ^ (-2 : ℤ) : Kˣ) : K) ≠ 0)
    {W : Submodule K (bhmvStateSpace K A [1])} (hv : vacuum A ∈ W)
    (hl : ∀ w ∈ W, torusOperator A (threaded A 1 0) w ∈ W)
    (hmW : ∀ w ∈ W, torusOperator A (threaded A 0 1) w ∈ W) : W = ⊤ := by
  let S : Subalgebra K (SkeinAlgebra orientation K A) :=
    { carrier := {x | ∀ w ∈ W, torusOperator A x w ∈ W}
      mul_mem' := fun hx hy w hw => by
        rw [map_mul, Module.End.mul_apply]
        exact hx _ (hy w hw)
      add_mem' := fun hx hy w hw => by
        rw [map_add, LinearMap.add_apply]
        exact add_mem (hx w hw) (hy w hw)
      algebraMap_mem' := fun r w hw => by
        rw [AlgHom.commutes, Module.algebraMap_end_apply]
        exact Submodule.smul_mem _ _ hw }
  have h11 : threaded A 1 1 ∈ S := by
    have e1 := threaded_mul_threaded_pair A (1, 0) (0, 1)
    have e2 := threaded_mul_threaded_pair A (0, 1) (1, 0)
    have e3 : threaded A (-1) 1 = threaded A 1 (-1) := by simpa using threaded_neg A 1 (-1)
    simp [e3] at e1 e2
    have hd : (((A ^ (2 : ℤ) : Kˣ) : K) - ((A ^ (-2 : ℤ) : Kˣ) : K)) • threaded A 1 1 =
        (A : K) • (threaded A 1 0 * threaded A 0 1) -
          (A : K)⁻¹ • (threaded A 0 1 * threaded A 1 0) := by
      rw [e1, e2, zpow_two, show (-2 : ℤ) = -1 + -1 by norm_num, zpow_add, zpow_neg_one,
        Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val]
      module
    have : threaded A 1 1 = (((A ^ (2 : ℤ) : Kˣ) : K) - ((A ^ (-2 : ℤ) : Kˣ) : K))⁻¹ •
        ((A : K) • (threaded A 1 0 * threaded A 0 1) -
          (A : K)⁻¹ • (threaded A 0 1 * threaded A 1 0)) := by
      rw [← hd, smul_smul, inv_mul_cancel₀ hq, one_smul]
    rw [this]
    exact S.smul_mem (sub_mem (S.smul_mem (mul_mem hl hmW) _) (S.smul_mem (mul_mem hmW hl) _)) _
  have htop : S = ⊤ := by
    refine top_le_iff.1 fun x _ => ?_
    obtain ⟨y, rfl⟩ := capping_surjective K A x
    have hy : y ∈ threeCurveSubalgebra A := by
      rw [threeCurveSubalgebra_eq_top (top_le_span_peripheralFamily A)]
      exact Algebra.mem_top
    obtain ⟨h1, h2, h3⟩ := capping_standardCurves A
    refine (Algebra.adjoin_le (S := S.comap (capping A)) ?_) hy
    rintro _ (rfl | rfl | rfl)
    · show capping A _ ∈ S; rw [h1]; exact hl
    · show capping A _ ∈ S; rw [h2]; exact hmW
    · show capping A _ ∈ S; rw [h3]; exact h11
  refine top_le_iff.1 fun v _ => ?_
  obtain ⟨z, rfl⟩ := exists_apply_vector_empty_eq
    (isTQFTOperator_bhmvRepresentation K A GenusOneCollar.isBoundaryCollar_collar) v
  let t := FlatTorus.torusDiffeomorph.symm
  have ht := FlatTorus.isOrientationPreserving_torusDiffeomorph_symm
  obtain ⟨x, rfl⟩ : ∃ x, SkeinAlgebra.inducedMap K A t.contMDiff t.injective ht x = z :=
    ⟨_, SkeinAlgebra.map_map_of_leftInverse K A t.symm.contMDiff t.symm.injective
      ht.symm_diffeomorph t.contMDiff t.injective ht t.apply_symm_apply z⟩
  exact (htop ▸ Algebra.mem_top : x ∈ S) _ hv

section Odd

variable {N : ℕ} (hN : Odd N) (hN3 : 3 ≤ N) (hA : IsPrimitiveRoot (A : K) N)
include hN hN3 hA

omit hN3 in
/-- A power of the parameter is one only if its exponent is a multiple of the order. -/
lemma dvd_of_zpow_eq_one {n : ℤ} (h : A ^ (2 * n) = 1) : (N : ℤ) ∣ n := by
  have h2 := ((IsPrimitiveRoot.coe_units_iff.1 hA).zpow_eq_one_iff_dvd _).1 h
  refine Int.dvd_of_dvd_mul_right_of_gcd_one h2 ?_
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, Int.gcd_natCast_natCast]
  exact Nat.coprime_two_right.2 hN

lemma sub_ne_zero_of_odd : ((A ^ (2 : ℤ) : Kˣ) : K) - ((A ^ (-2 : ℤ) : Kˣ) : K) ≠ 0 := fun h => by
  have h4 : A ^ (2 * 2 : ℤ) = 1 := by
    rw [show (2 * 2 : ℤ) = 2 - -2 by norm_num, zpow_sub, ← Units.ext (sub_eq_zero.1 h),
      mul_inv_cancel]
  have := Int.le_of_dvd two_pos (dvd_of_zpow_eq_one hN hA h4)
  omega

omit hN hN3 in
lemma zpow_two_mul_add (n k : ℤ) : A ^ (2 * (n * (N : ℤ) + k)) = A ^ (2 * k) := by
  rw [mul_add, zpow_add, show 2 * (n * (N : ℤ)) = (N : ℤ) * (2 * n) by ring, zpow_mul,
    zpow_natCast, (IsPrimitiveRoot.coe_units_iff.1 hA).pow_eq_one, one_zpow, one_mul]

/-- The colour `N - 1` is zero. -/
theorem colour_sub_one : colour A ((N : ℤ) - 1) = 0 := by
  refine apply_eq_zero (funext fun n => ?_)
  rw [sequence_chebyshevS (sub_ne_zero_of_odd hN hN3 hA), sub_add_cancel, Pi.zero_apply]
  refine mul_eq_zero_of_right _ ((mul_eq_zero.1 ?_).resolve_left (sub_ne_zero_of_odd hN hN3 hA))
  rw [sub_mul_qInt_sq, show -(2 * (n * (N : ℤ))) = 2 * (-n * N + 0) by ring,
    show 2 * (n * (N : ℤ)) = 2 * (n * N + 0) by ring, zpow_two_mul_add hA,
    zpow_two_mul_add hA, sub_self]

/-- The colours `N - 2 - j` and `j` are equal. -/
theorem colour_symm (j : ℤ) : colour A ((N : ℤ) - 2 - j) = colour A j := by
  have hq := sub_ne_zero_of_odd hN hN3 hA
  rw [← sub_eq_zero, colour, colour, ← LinearMap.sub_apply, ← map_sub, ← map_sub]
  refine apply_eq_zero (funext fun n => ?_)
  rw [sequence, map_sub, LinearMap.sub_apply, Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
  show sequence A _ n = sequence A _ n
  rw [sequence_chebyshevS hq, sequence_chebyshevS hq]
  have hsign : ((-1 : Kˣ) ^ ((N : ℤ) - 2 - j)) = -(-1) ^ j := by
    obtain ⟨k, rfl⟩ := hN
    rw [show ((2 * k + 1 : ℕ) : ℤ) - 2 - j = 2 * ((k : ℤ) - 1) + 1 + -j by push_cast; ring,
      zpow_add, zpow_add, zpow_mul, show ((-1 : Kˣ) ^ (2 : ℤ)) = 1 by norm_num, one_zpow,
      zpow_one, one_mul, zpow_neg, ← inv_zpow, inv_neg, inv_one, neg_one_mul]
  rw [hsign, Units.val_neg, neg_mul, ← mul_neg]
  congr 1
  refine mul_left_cancel₀ hq ?_
  rw [mul_neg, sub_mul_qInt_sq, sub_mul_qInt_sq,
    show -(2 * (n * ((N : ℤ) - 2 - j + 1))) = 2 * (-n * N + n * (j + 1)) by ring,
    show 2 * (n * ((N : ℤ) - 2 - j + 1)) = 2 * (n * N + -(n * (j + 1))) by ring,
    zpow_two_mul_add hA, zpow_two_mul_add hA,
    show 2 * -(n * (j + 1)) = -(2 * (n * (j + 1))) by ring, neg_sub]

omit hN hN3 hA in
/-- The longitude raises and lowers the colour. -/
lemma longitude_colour (j : ℤ) :
    torusOperator A (threaded A 1 0) (colour A j) = colour A (j + 1) + colour A (j - 1) := by
  have e := Chebyshev.S_add_two K (j - 1)
  rw [show j - 1 + 2 = j + 1 by ring, sub_add_cancel] at e
  rw [colour, colour, colour, ← Module.End.mul_apply, ← map_mul, ← LinearMap.add_apply, ← map_add,
    ← map_add, e, sub_add_cancel, map_mul (aeval (threaded A 1 0)), aeval_X, map_mul]

omit hN3 hA in
lemma colour_index (hN3 : 3 ≤ N) : 2 * (((N - 1) / 2 : ℕ) : ℤ) = (N : ℤ) - 1 := by
  obtain ⟨k, rfl⟩ := hN
  omega

/-- The colours below `(N - 1) / 2` span the state space of the torus. -/
theorem span_colour_eq_top :
    Submodule.span K (Set.range fun i : Fin ((N - 1) / 2) => colour A i) = ⊤ := by
  have hq := sub_ne_zero_of_odd hN hN3 hA
  have hm := colour_index hN hN3
  set m := (N - 1) / 2
  set W := Submodule.span K (Set.range fun i : Fin m => colour A i)
  have hcol : ∀ j : ℤ, -1 ≤ j → j ≤ m → colour A j ∈ W := by
    intro j h1 h2
    rcases eq_or_lt_of_le h1 with rfl | h1
    · simp [colour]
    rcases eq_or_lt_of_le h2 with rfl | h2
    · rw [← colour_symm hN hN3 hA, show (N : ℤ) - 2 - m = ((m - 1 : ℕ) : ℤ) by omega]
      exact Submodule.subset_span ⟨⟨m - 1, by omega⟩, rfl⟩
    · lift j to ℕ using (by omega)
      exact Submodule.subset_span ⟨⟨j, by omega⟩, rfl⟩
  have hl : ∀ w ∈ W, torusOperator A (threaded A 1 0) w ∈ W := fun w hw =>
    (Submodule.span_le (p := W.comap (torusOperator A (threaded A 1 0)))).2 (by
      rintro _ ⟨i, rfl⟩
      show torusOperator A (threaded A 1 0) (colour A i) ∈ W
      rw [longitude_colour]
      exact add_mem (hcol _ (by omega) (by omega)) (hcol _ (by omega) (by omega))) hw
  have hmW : ∀ w ∈ W, torusOperator A (threaded A 0 1) w ∈ W := fun w hw =>
    (Submodule.span_le (p := W.comap (torusOperator A (threaded A 0 1)))).2 (by
      rintro _ ⟨i, rfl⟩
      show torusOperator A (threaded A 0 1) (colour A i) ∈ W
      rw [meridian_colour hq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)) hw
  exact eq_top_of_invariant hq (by simpa [colour] using hcol 0 (by omega) (by omega)) hl hmW

/-- The colours below `(N - 1) / 2` are independent. -/
theorem linearIndependent_colour :
    LinearIndependent K fun i : Fin ((N - 1) / 2) => colour A i := by
  have hq := sub_ne_zero_of_odd hN hN3 hA
  have hm := colour_index hN hN3
  set m := (N - 1) / 2
  refine Module.End.eigenvectors_linearIndependent' (torusOperator A (threaded A 0 1))
    (fun i : Fin m => meridianEigenvalue A i) (fun i j e => Fin.ext ?_) _ fun i =>
    Module.End.hasEigenvector_iff.2
      ⟨Module.End.mem_eigenspace_iff.2 (meridian_colour hq _), fun h => ?_⟩
  · by_contra hij
    set a : ℤ := 2 * (((i : ℕ) : ℤ) + 1) with ha
    set b : ℤ := 2 * (((j : ℕ) : ℤ) + 1) with hb
    simp only [meridianEigenvalue, show 2 * ((i : ℕ) : ℤ) + 2 = a by rw [ha]; ring,
      show 2 * ((j : ℕ) : ℤ) + 2 = b by rw [hb]; ring] at e
    have f : (((A ^ a : Kˣ) : K) - ((A ^ b : Kˣ) : K)) *
        (1 - ((A ^ (-(a + b)) : Kˣ) : K)) = 0 := by
      have g₁ : ((A ^ a : Kˣ) : K) * ((A ^ (-(a + b)) : Kˣ) : K) = ((A ^ (-b) : Kˣ) : K) := by
        rw [← Units.val_mul, ← zpow_add]; ring_nf
      have g₂ : ((A ^ b : Kˣ) : K) * ((A ^ (-(a + b)) : Kˣ) : K) = ((A ^ (-a) : Kˣ) : K) := by
        rw [← Units.val_mul, ← zpow_add]; ring_nf
      linear_combination -e - g₁ + g₂
    rcases mul_eq_zero.1 f with f | f
    · have hd := dvd_of_zpow_eq_one hN hA (n := ((i : ℕ) : ℤ) - j) (by
        rw [show 2 * (((i : ℕ) : ℤ) - j) = a - b by rw [ha, hb]; ring, zpow_sub,
          Units.ext (sub_eq_zero.1 f), mul_inv_cancel])
      have := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by omega, by omega⟩)
      omega
    · have hd := dvd_of_zpow_eq_one hN hA (n := -(((i : ℕ) : ℤ) + j + 2)) (by
        rw [show 2 * -(((i : ℕ) : ℤ) + j + 2) = -(a + b) by rw [ha, hb]; ring]
        exact Units.ext (by simpa using (sub_eq_zero.1 f).symm))
      have := Int.le_of_dvd (by omega) (dvd_neg.1 hd)
      omega
  · have e := congrArg (pairing A) h
    rw [pairing_colour hq, map_zero] at e
    have h0 := (mul_eq_zero.1 e).resolve_left (Units.ne_zero _)
    rw [show ((i : ℕ) : ℤ) + 1 = (((i : ℕ) + 1 : ℕ) : ℤ) by push_cast; rfl] at h0
    refine qInt_ne_zero (A ^ 2) (fun h2 => ?_) h0
    have hd := dvd_of_zpow_eq_one hN hA (n := 2 * (((i : ℕ) : ℤ) + 1)) (by
      refine Units.ext ?_
      rw [show 2 * (2 * (((i : ℕ) : ℤ) + 1)) = ((2 * (2 * ((i : ℕ) + 1)) : ℕ) : ℤ) by
        push_cast; ring, zpow_natCast]
      simpa [← pow_mul, mul_assoc] using h2)
    have := Int.le_of_dvd (by omega) hd
    omega

/-- The state space of the torus has dimension `(N - 1) / 2`. -/
theorem finrank_eq : Module.finrank K (bhmvStateSpace K A [1]) = (N - 1) / 2 := by
  rw [← finrank_top, ← span_colour_eq_top hN hN3 hA,
    finrank_span_eq_card (linearIndependent_colour hN hN3 hA), Fintype.card_fin]

/-- The Chebyshev polynomial `T_N` of the longitude acts as `-2`. -/
theorem aeval_chebyshevC_longitude :
    torusOperator A (aeval (threaded A 1 0) (Chebyshev.C K N)) = (-2 : K) • 1 := by
  have hq := sub_ne_zero_of_odd hN hN3 hA
  have hb : colour A (N : ℤ) = -colour A 0 := by
    have e := longitude_colour (A := A) ((N : ℤ) - 1)
    rw [colour_sub_one hN hN3 hA, map_zero, sub_add_cancel,
      show (N : ℤ) - 1 - 1 = N - 2 - 0 by ring, colour_symm hN hN3 hA] at e
    exact eq_neg_of_add_eq_zero_left e.symm
  have h0 : torusOperator A (aeval (threaded A 1 0) (Chebyshev.C K N)) (vacuum A) =
      (-2 : K) • vacuum A := by
    rw [ProductToSum.chebyshevC_eq_sub, map_sub, map_sub, LinearMap.sub_apply]
    show colour A N - colour A ((N : ℤ) - 2) = _
    rw [show (N : ℤ) - 2 = N - 2 - 0 by ring, colour_symm hN hN3 hA, hb]
    simp [colour]
    module
  refine LinearMap.ext_on_range (span_colour_eq_top hN hN3 hA) fun i => ?_
  rw [colour, ← Module.End.mul_apply, ← map_mul, ← map_mul, mul_comm, map_mul, map_mul,
    Module.End.mul_apply, h0, map_smul]
  rfl

end Odd

end Canon.GenusOneSpace

end
