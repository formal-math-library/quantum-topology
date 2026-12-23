import Canon.AlgebraicTopology.EulerCharacteristic.Sanity
import Canon.Lemmas.SingularHomology.CellComplement
import Canon.Lemmas.SingularHomology.EulerAdditivity
import Canon.Lemmas.SingularHomology.EulerOpenUnion
import Canon.Sutured.Models.BallBands
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The ball with two parallel sutures

Two parallels of the sphere, with the orientations of the boundary of the two discs beyond them,
are the sutures of a sutured structure on the ball in which `R₊` is two discs and `R₋` an annulus.
It has an annulus on its only boundary component and is not balanced, as `2 ≠ 0`.

## Main definitions

* `Sutured.Test.twoSutures`: the sutured structure.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Module Set Manifold

noncomputable section

namespace Sutured.Test

attribute [local instance] finrank_real_complex_fact'

/-- The parameter of the band in the upper collar: `1/2` at the lower edge and `1` at the upper. -/
def collarParam (t : ℝ) : ℝ := 3 / 4 + Real.arctan t / Real.pi

theorem contDiff_collarParam : ContDiff ℝ ∞ collarParam :=
  contDiff_const.add (Real.contDiff_arctan.div_const _)

theorem hasDerivAt_collarParam (t : ℝ) :
    HasDerivAt collarParam ((1 / (1 + t ^ 2)) / Real.pi) t :=
  ((Real.hasDerivAt_arctan t).div_const _).const_add _

theorem strictMono_collarParam : StrictMono collarParam := fun a b h => by
  simp only [collarParam]
  gcongr

theorem collarParam_pos (t : ℝ) : 0 < collarParam t := by
  have h := Real.neg_pi_div_two_lt_arctan t
  have : -(1 / 2 : ℝ) < Real.arctan t / Real.pi := by
    rw [lt_div_iff₀ Real.pi_pos]; linarith
  simp only [collarParam]; linarith

theorem collarParam_one : collarParam 1 = 1 := by
  simp only [collarParam, Real.arctan_one]; field_simp; norm_num

theorem collarParam_neg_one : collarParam (-1) = 1 / 2 := by
  simp only [collarParam, Real.arctan_neg, Real.arctan_one]; field_simp; norm_num

/-- The collar above the equator for `σ = 1`, its half-turn about a horizontal axis for `σ = -1`. -/
def sideCollar (σ : ℤˣ) (p : Circle × ℝ) : ClosedBall 3 :=
  band (p.1 ^ (σ : ℤ), ((σ : ℤ) : ℝ) * collarParam p.2)

theorem contMDiff_sideCollar (σ : ℤˣ) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ (sideCollar σ) := by
  have h2 : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      fun p : Circle × ℝ => ((σ : ℤ) : ℝ) * collarParam p.2 :=
    (contDiff_const.mul contDiff_collarParam).comp_contMDiff contMDiff_snd
  rcases Int.units_eq_one_or σ with rfl | rfl
  · refine contMDiff_band.comp ((ContMDiff.congr contMDiff_fst fun p => ?_).prodMk h2)
    simp
  · refine contMDiff_band.comp ((ContMDiff.congr (contMDiff_fst.inv) fun p => ?_).prodMk h2)
    simp

theorem isEmbedding_sideCollar (σ : ℤˣ) : Topology.IsEmbedding (sideCollar σ) := by
  have hg : Topology.IsEmbedding fun t : ℝ => ((σ : ℤ) : ℝ) * collarParam t := by
    have hc : Continuous fun t : ℝ => ((σ : ℤ) : ℝ) * collarParam t :=
      continuous_const.mul contDiff_collarParam.continuous
    rcases Int.units_eq_one_or σ with rfl | rfl
    · convert strictMono_collarParam.isEmbedding_of_ordConnected
        ((isPreconnected_range contDiff_collarParam.continuous).ordConnected) using 1
      funext t; simp
    · convert (Homeomorph.neg ℝ).isEmbedding.comp (strictMono_collarParam.isEmbedding_of_ordConnected
        ((isPreconnected_range contDiff_collarParam.continuous).ordConnected)) using 1
      funext t; simp
  have hz : Topology.IsEmbedding fun z : Circle => z ^ (σ : ℤ) := by
    rcases Int.units_eq_one_or σ with rfl | rfl
    · convert Topology.IsEmbedding.id using 1
      funext z; simp
    · convert (Homeomorph.inv Circle).isEmbedding using 1
      funext z; simp
  exact band_isEmbedding.comp (hz.prodMap hg)

/-- Scaling the last two vectors of a positive frame by numbers of positive product. -/
theorem isPositiveFrame_smul_pair {p : ClosedBall 3} {u v w : TangentSpace (𝓡∂ 3) p} {a c : ℝ}
    (hac : 0 < a * c) (h : IsPositiveFrame (ClosedBall.orientation 3) p ![u, v, w]) :
    IsPositiveFrame (ClosedBall.orientation 3) p ![u, a • v, c • w] := by
  obtain ⟨b, hb, ho⟩ := h
  have hd := (ClosedBall.orientation_eq_iff_det_pos p b).1 ho
  refine exists_basis_orientation_eq _ ?_
  simp only [hb] at hd
  set B := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  set D := mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → _) p
  have e : (fun i => D (![u, a • v, c • w] i)) =
      Function.update (Function.update (fun i => D (![u, v, w] i)) 1 (a • D v)) 2 (c • D w) := by
    funext i
    fin_cases i <;> simp
  rw [e, AlternatingMap.map_update_smul, Function.update_eq_self_iff.2 (by simp),
    AlternatingMap.map_update_smul, Function.update_eq_self_iff.2 (by simp), smul_eq_mul,
    smul_eq_mul, ← mul_assoc]
  refine mul_pos (mul_comm a c ▸ hac) (hd.trans_eq ?_)
  congr 1

theorem positive_sideCollar (σ : ℤˣ) (z : Circle) (t : ℝ)
    (ν : TangentSpace (𝓡∂ 3) (sideCollar σ (z, t)))
    (hν : IsOutwardPointing (𝓡∂ 3) (sideCollar σ (z, t)) ν) :
    IsPositiveFrame (ClosedBall.orientation 3) (sideCollar σ (z, t))
      ![ν, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => sideCollar σ (z * Circle.exp s, t)) 0 (1 : ℝ),
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => sideCollar σ (z, s)) t (1 : ℝ)] := by
  set ε : ℝ := ((σ : ℤ) : ℝ)
  set w : Circle := z ^ (σ : ℤ)
  set l := fun s : ℝ => ε * collarParam s
  have hε : ε * ε = 1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [ε]
  have hexp : ∀ s : ℝ, (z * Circle.exp s) ^ (σ : ℤ) = w * Circle.exp (ε * s) := fun s => by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [w, ε, mul_comm]
  have hl : HasDerivAt l (ε * ((1 / (1 + t ^ 2)) / Real.pi)) t :=
    (hasDerivAt_collarParam t).const_mul ε
  have hg : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => band (w, s)) (l t) :=
    ((contMDiff_band.comp (contMDiff_const.prodMk contMDiff_id)) (l t)).mdifferentiableAt (by simp)
  have hA : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => band (w * Circle.exp s, l t)) (ε * 0) :=
    ((contMDiff_band.comp ((contMDiff_const.mul contMDiff_circleExp).prodMk
      contMDiff_const)) _).mdifferentiableAt (by simp)
  have hm : HasDerivAt (fun s : ℝ => ε * s) ε 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul ε
  have hd1 : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => sideCollar σ (z * Circle.exp s, t)) 0 (1 : ℝ) =
      ε • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => band (w * Circle.exp s, l t)) 0 (1 : ℝ) := by
    have h1 := mfderiv_comp (I' := 𝓘(ℝ, ℝ)) (0 : ℝ) hA hm.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hm.hasFDerivAt.fderiv, mul_zero] at h1
    have hcomp : (fun s : ℝ => sideCollar σ (z * Circle.exp s, t)) =
        (fun s : ℝ => band (w * Circle.exp s, l t)) ∘ fun s : ℝ => ε * s :=
      funext fun s => by simp [sideCollar, hexp, l]; rfl
    rw [← hcomp] at h1
    have h2 := ContinuousLinearMap.map_smul
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => band (w * Circle.exp s, l t)) 0) ε (1 : ℝ)
    have h3 : (ContinuousLinearMap.toSpanSingleton ℝ ε) (1 : ℝ) = ε • (1 : ℝ) := by simp
    exact (congrArg (fun L => L (1 : ℝ)) h1).trans
      ((congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => band (w * Circle.exp s, l t)) 0) h3).trans h2)
  have hd2 : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => sideCollar σ (z, s)) t (1 : ℝ) =
      (ε * ((1 / (1 + t ^ 2)) / Real.pi)) •
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => band (w, s)) (l t) (1 : ℝ) := by
    have h1 := mfderiv_comp (I' := 𝓘(ℝ, ℝ)) t hg hl.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hl.hasFDerivAt.fderiv] at h1
    refine (congrArg (fun L => L (1 : ℝ)) h1).trans ?_
    refine Eq.trans (congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => band (w, s)) (l t))
      (show (ContinuousLinearMap.toSpanSingleton ℝ (ε * ((1 / (1 + t ^ 2)) / Real.pi))) (1 : ℝ) =
        (ε * ((1 / (1 + t ^ 2)) / Real.pi)) • (1 : ℝ) by simp)) ?_
    exact ContinuousLinearMap.map_smul _ _ (1 : ℝ)
  rw [hd1, hd2]
  refine isPositiveFrame_smul_pair ?_ (positive_band w (l t) ν hν)
  rw [← mul_assoc, hε, one_mul]
  positivity

theorem val_sideCollar_two (σ : ℤˣ) (p : Circle × ℝ) :
    (sideCollar σ p).val 2 = ((σ : ℤ) : ℝ) * bandHeight (collarParam p.2) := by
  rw [sideCollar, val_band_two]
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [bandHeight_neg]

theorem abs_val_sideCollar_two (σ : ℤˣ) (p : Circle × ℝ) :
    |(sideCollar σ p).val 2| = bandHeight (collarParam p.2) := by
  have h : 0 < bandHeight (collarParam p.2) :=
    bandHeight_zero ▸ bandHeight_lt_iff.2 (collarParam_pos _)
  rw [val_sideCollar_two, abs_mul, abs_of_pos h]
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp

/-- The side of the collar number `i`. -/
def sideOf (i : Fin 2) : ℤˣ := if i = 0 then 1 else -1

theorem exists_sideCollar_eq {x : ClosedBall 3} (hx : ‖x.val‖ = 1)
    (ha : bandHeight (1 / 2) < |x.val 2|) (he : |x.val 2| < bandHeight 1) :
    ∃ (i : Fin 2) (p : Circle × ℝ), p.2 ∈ Ioo (-1 : ℝ) 1 ∧ sideCollar (sideOf i) p = x := by
  have hsq : x.val 2 ^ 2 < 1 := by
    have := abs_lt.1 (abs_bandHeight_lt_one 1)
    nlinarith [abs_nonneg (x.val 2), sq_abs (x.val 2)]
  obtain ⟨⟨z, t⟩, rfl⟩ := exists_band_eq_of_sq_lt hx hsq
  rw [val_band_two] at ha he
  dsimp only at ha he
  have key : ∀ u, 1 / 2 < u → u < 1 → ∃ s ∈ Ioo (-1 : ℝ) 1, collarParam s = u := fun u h1 h2 =>
    intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ 1) contDiff_collarParam.continuous.continuousOn
      (show u ∈ Ioo (collarParam (-1)) (collarParam 1) by
        rw [collarParam_one, collarParam_neg_one]; exact ⟨h1, h2⟩)
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg (bandHeight_zero ▸ bandHeight_le_iff.2 ht), bandHeight_lt_iff] at ha he
    obtain ⟨s, hs, hst⟩ := key t ha he
    exact ⟨0, (z, s), hs, by simp [sideCollar, sideOf, hst]⟩
  · rw [abs_of_nonpos (bandHeight_zero ▸ bandHeight_le_iff.2 ht), ← bandHeight_neg,
      bandHeight_lt_iff] at ha he
    obtain ⟨s, hs, hst⟩ := key (-t) ha he
    exact ⟨1, (z⁻¹, s), hs, by simp [sideCollar, sideOf, hst]⟩

theorem continuous_abs_two : Continuous fun x : ClosedBall 3 => |x.val 2| :=
  continuous_abs.comp ((EuclideanSpace.proj (2 : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp ClosedBall.continuous_val)

/-- Non-example of a balanced manifold with an annulus on every boundary component: the ball with
two parallel sutures. -/
def twoSutures : SuturedManifold (ClosedBall.orientation 3) where
  numAnnuli := 2
  collar i := ⟨sideCollar (sideOf i), contMDiff_sideCollar _⟩
  collar_isEmbedding _ := isEmbedding_sideCollar _
  collar_subset _ := by
    rintro _ ⟨p, rfl⟩
    rw [ClosedBall.boundary_eq]
    exact norm_bandPoint _
  collar_disjoint i j hij := disjoint_left.2 fun x hi hj => hij (by
    obtain ⟨p, rfl⟩ := hi
    obtain ⟨q, hq⟩ := hj
    replace hq : sideCollar (sideOf j) q = sideCollar (sideOf i) p := hq
    have h := congrArg Prod.snd (band_injective hq)
    have h1 := collarParam_pos p.2
    have h2 := collarParam_pos q.2
    fin_cases i <;> fin_cases j <;> simp [sideOf] at h ⊢ <;> linarith)
  tori := ∅
  rPlus := {x | ‖x.val‖ = 1 ∧ bandHeight 1 ≤ |x.val 2|}
  rMinus := {x | ‖x.val‖ = 1 ∧ |x.val 2| ≤ bandHeight (1 / 2)}
  isClosed_tori := isClosed_empty
  isClosed_rPlus := (isClosed_eq ClosedBall.continuous_val.norm continuous_const).inter
    (isClosed_le continuous_const continuous_abs_two)
  isClosed_rMinus := (isClosed_eq ClosedBall.continuous_val.norm continuous_const).inter
    (isClosed_le continuous_abs_two continuous_const)
  disjoint_rPlus_rMinus := disjoint_left.2 fun x h1 h2 => by
    linarith [h1.2, h2.2, bandHeight_lt_iff.2 (by norm_num : (1 / 2 : ℝ) < 1)]
  disjoint_tori := empty_disjoint _
  disjoint_tori_collar _ := empty_disjoint _
  tori_torus _ h := h.elim
  boundary_eq := by
    rw [ClosedBall.boundary_eq]
    ext x
    constructor
    · intro hx
      rcases le_or_gt (bandHeight 1) |x.val 2| with he | he
      · exact Or.inl (Or.inl (Or.inl ⟨hx, he⟩))
      rcases le_or_gt |x.val 2| (bandHeight (1 / 2)) with ha | ha
      · exact Or.inl (Or.inl (Or.inr ⟨hx, ha⟩))
      obtain ⟨i, p, hp, h⟩ := exists_sideCollar_eq hx ha he
      exact Or.inr (mem_iUnion.2 ⟨i, p, hp, h⟩)
    · rintro (((h | h) | h) | h)
      exacts [h.1, h.1, h.elim, by
        obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 h
        exact norm_bandPoint _]
  mem_rPlus_iff i p := by
    show ‖(sideCollar (sideOf i) p).val‖ = 1 ∧ bandHeight 1 ≤ |(sideCollar (sideOf i) p).val 2| ↔ _
    rw [and_iff_right (show ‖(sideCollar (sideOf i) p).val‖ = 1 from norm_bandPoint _),
      abs_val_sideCollar_two, bandHeight_le_iff]
    conv_lhs => rw [← collarParam_one, strictMono_collarParam.le_iff_le]
  mem_rMinus_iff i p := by
    show ‖(sideCollar (sideOf i) p).val‖ = 1 ∧
      |(sideCollar (sideOf i) p).val 2| ≤ bandHeight (1 / 2) ↔ _
    rw [and_iff_right (show ‖(sideCollar (sideOf i) p).val‖ = 1 from norm_bandPoint _),
      abs_val_sideCollar_two, bandHeight_le_iff]
    conv_lhs => rw [← collarParam_neg_one, strictMono_collarParam.le_iff_le]
  positive i := positive_sideCollar (sideOf i)

theorem twoSutures_rPlus_eq : twoSutures.rPlus = cap 1 ∪ cap (-1) := by
  ext x
  show ‖x.val‖ = 1 ∧ bandHeight 1 ≤ |x.val 2| ↔
    ‖x.val‖ = 1 ∧ (Real.sqrt 2)⁻¹ ≤ 1 * x.val 2 ∨ ‖x.val‖ = 1 ∧ (Real.sqrt 2)⁻¹ ≤ -1 * x.val 2
  rw [show bandHeight 1 = (Real.sqrt 2)⁻¹ from heightFun_one, le_abs, one_mul, neg_one_mul,
    and_or_left]

/-- `R₊` is two discs, of Euler characteristic two. -/
theorem eulerCharacteristic_twoSutures_rPlus :
    AlgebraicTopology.eulerCharacteristic ↥twoSutures.rPlus = 2 := by
  have h : ∀ σ : ℝ, σ ^ 2 = 1 → ContractibleSpace (cap σ) := fun σ hσ => by
    have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
      (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
    exact (capDisc σ hσ).contractibleSpace
  have := h 1 (one_pow 2)
  have := h (-1) (by norm_num)
  have : CompactSpace (cap (-1)) := isCompact_iff_compactSpace.1 (isClosed_cap (-1)).isCompact
  let f : cap 1 ⊕ cap (-1) → ↥twoSutures.rPlus := Sum.elim
    (fun x => ⟨x, twoSutures_rPlus_eq.superset (Or.inl x.2)⟩)
    (fun x => ⟨x, twoSutures_rPlus_eq.superset (Or.inr x.2)⟩)
  have hf : Continuous f := by
    apply Continuous.sumElim <;> exact Continuous.subtype_mk continuous_subtype_val _
  have hb : Function.Bijective f := by
    refine ⟨?_, fun ⟨x, hx⟩ => ?_⟩
    · rintro (a | a) (b | b) hab <;> have hab := congrArg Subtype.val hab <;>
        simp only [f, Sum.elim_inl, Sum.elim_inr] at hab
      · exact congrArg _ (Subtype.ext hab)
      · exact absurd (show (a : ClosedBall 3) ∈ cap (-1) from hab ▸ b.2) (notMem_cap_neg a.2)
      · exact absurd (show (b : ClosedBall 3) ∈ cap (-1) from hab ▸ a.2) (notMem_cap_neg b.2)
      · exact congrArg _ (Subtype.ext hab)
    · rcases twoSutures_rPlus_eq.subset hx with h | h
      exacts [⟨Sum.inl ⟨x, h⟩, rfl⟩, ⟨Sum.inr ⟨x, h⟩, rfl⟩]
  rw [← AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_homeomorph_invariant
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hf),
    And.right (AlgebraicTopology.IsHomologyFinite.sum
      AlgebraicTopology.isHomologyFinite_of_contractibleSpace
      AlgebraicTopology.isHomologyFinite_of_contractibleSpace),
    AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_contractible,
    AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_contractible]
  norm_num

/-- `R₋` is an annulus, of Euler characteristic zero. -/
theorem eulerCharacteristic_twoSutures_rMinus :
    AlgebraicTopology.eulerCharacteristic ↥twoSutures.rMinus = 0 := by
  let f : Circle × unitInterval → ↥twoSutures.rMinus := fun p =>
    ⟨band (p.1, (p.2 : ℝ) - 1 / 2), norm_bandPoint _, by
      rw [val_band_two, abs_le, ← bandHeight_neg, bandHeight_le_iff, bandHeight_le_iff]
      constructor <;> linarith [p.2.2.1, p.2.2.2]⟩
  have hf : Continuous f := Continuous.subtype_mk
    (band_isEmbedding.continuous.comp (continuous_fst.prodMk
      ((continuous_subtype_val.comp continuous_snd).sub continuous_const))) _
  have hb : Function.Bijective f := by
    refine ⟨fun p q h => ?_, fun ⟨x, hn, hx⟩ => ?_⟩
    · have h := band_injective (congrArg Subtype.val h)
      simp only [Prod.mk.injEq, sub_left_inj] at h
      exact Prod.ext h.1 (Subtype.ext h.2)
    · obtain ⟨⟨z, t⟩, rfl⟩ := exists_band_eq_of_sq_lt hn (by
        have := abs_lt.1 (abs_bandHeight_lt_one (1 / 2))
        nlinarith [abs_nonneg (x.val 2), sq_abs (x.val 2)])
      rw [val_band_two, abs_le, ← bandHeight_neg, bandHeight_le_iff, bandHeight_le_iff] at hx
      exact ⟨(z, ⟨t + 1 / 2, by constructor <;> linarith [hx.1, hx.2]⟩), by simp [f]⟩
  rw [← AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_homeomorph_invariant
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hf),
    AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_annulus]

/-- The whole boundary sphere meets an annulus. -/
theorem boundary_inter_annuli_twoSutures {x : ClosedBall 3}
    (hx : x ∈ (𝓡∂ 3).boundary (ClosedBall 3)) :
    (connectedComponentIn ((𝓡∂ 3).boundary (ClosedBall 3)) x ∩ twoSutures.annuli).Nonempty := by
  refine ⟨sideCollar 1 (1, 0), ?_, mem_iUnion.2 ⟨(0 : Fin 2), (1, 0), by simp, rfl⟩⟩
  have hS : IsPreconnected ((𝓡∂ 3).boundary (ClosedBall 3)) := by
    rw [ClosedBall.boundary_eq, show {p : ClosedBall 3 | ‖p.val‖ = 1} =
        ClosedBall.val ⁻¹' Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 by ext; simp,
      ← ClosedBall.isEmbedding_val.isInducing.isPreconnected_image, image_preimage_eq_of_subset]
    · refine (isConnected_sphere ?_ (0 : EuclideanSpace ℝ (Fin 3)) zero_le_one).isPreconnected
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
    · intro v hv
      exact ⟨ClosedBall.mk v (mem_sphere_zero_iff_norm.1 hv).le, rfl⟩
  rw [hS.connectedComponentIn hx, ClosedBall.boundary_eq]
  exact norm_bandPoint _

end Sutured.Test
