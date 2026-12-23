import Canon.Other.Proofs.Lemmas.StableHomotopy.StageNormalForm
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Loops over finite stages

A loop in a Thom space is homotopic to one whose points lie over a finite stage of Milnor's join.
The long vectors are first sent to infinity; the others then form a compact family, on which the
heights of finitely many copies of the group have a positive sum, and the heights are rescaled onto
these copies.

## Main results

* `Canon.StableHomotopy.ThomDatum.exists_homotopic_stage`
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory OnePoint Topology Topology.Homotopy Filter
open scoped unitInterval

section Cut

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [ProperSpace A]

/-- Shrinking the vectors into the ball of radius the inverse of the parameter. -/
def shrinkChart (p : I × A) : I × OnePoint A :=
  (p.1, ((1 + (p.1 : ℝ) * ‖p.2‖)⁻¹ • p.2 : A))

omit [ProperSpace A] in
theorem isOpenEmbedding_shrinkChart : IsOpenEmbedding (shrinkChart : I × A → I × OnePoint A) := by
  let S : Set (I × A) := {p | (p.1 : ℝ) * ‖p.2‖ < 1}
  have hS : IsOpen S := isOpen_lt
    ((continuous_subtype_val.comp continuous_fst).mul continuous_snd.norm) continuous_const
  have hpos : ∀ p : I × A, 0 < 1 + (p.1 : ℝ) * ‖p.2‖ := fun p =>
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg p.1.2.1 (norm_nonneg _))
  have hn : ∀ p : I × A,
      ‖(1 + (p.1 : ℝ) * ‖p.2‖)⁻¹ • p.2‖ = (1 + (p.1 : ℝ) * ‖p.2‖)⁻¹ * ‖p.2‖ := fun p => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hpos p).le)]
  have hm : ∀ p : I × A, (p.1, (1 + (p.1 : ℝ) * ‖p.2‖)⁻¹ • p.2) ∈ S := fun p => by
    change (p.1 : ℝ) * ‖(1 + (p.1 : ℝ) * ‖p.2‖)⁻¹ • p.2‖ < 1
    rw [hn, ← mul_assoc, mul_comm (p.1 : ℝ), mul_assoc, inv_mul_lt_iff₀ (hpos p)]
    linarith
  let e : I × A ≃ₜ S :=
    { toFun := fun p => ⟨_, hm p⟩
      invFun := fun p => (p.1.1, (1 - (p.1.1 : ℝ) * ‖p.1.2‖)⁻¹ • p.1.2)
      left_inv := fun p => by
        refine Prod.ext rfl ?_
        have h := hpos p
        simp only [hn, smul_smul]
        rw [show (1 - (p.1 : ℝ) * ((1 + (p.1 : ℝ) * ‖p.2‖)⁻¹ * ‖p.2‖))⁻¹ *
            (1 + (p.1 : ℝ) * ‖p.2‖)⁻¹ = 1 by field_simp; ring, one_smul]
      right_inv := fun ⟨⟨τ, w⟩, hp⟩ => by
        refine Subtype.ext (Prod.ext rfl ?_)
        have h : 0 < 1 - (τ : ℝ) * ‖w‖ := sub_pos.2 hp
        change (1 + (τ : ℝ) * ‖(1 - (τ : ℝ) * ‖w‖)⁻¹ • w‖)⁻¹ • (1 - (τ : ℝ) * ‖w‖)⁻¹ • w = w
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h.le), smul_smul,
          show (1 + (τ : ℝ) * ((1 - (τ : ℝ) * ‖w‖)⁻¹ * ‖w‖))⁻¹ *
            (1 - (τ : ℝ) * ‖w‖)⁻¹ = 1 by field_simp; ring, one_smul]
      continuous_toFun := (continuous_fst.prodMk (((continuous_const.add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_snd.norm)).inv₀
          fun p => (hpos p).ne').smul continuous_snd)).subtype_mk _
      continuous_invFun := by
        have h : Continuous fun p : S => 1 - ((p : I × A).1 : ℝ) * ‖(p : I × A).2‖ := by fun_prop
        exact (continuous_fst.comp continuous_subtype_val).prodMk
          ((h.inv₀ fun p => (sub_pos.2 p.2).ne').smul
            (continuous_snd.comp continuous_subtype_val)) }
  exact ((IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe).comp
    hS.isOpenEmbedding_subtypeVal).comp e.isOpenEmbedding

/-- The vectors of length at least the inverse of the parameter sent to infinity, the others
stretched. -/
def cutVector (p : I × OnePoint A) : OnePoint A :=
  OnePoint.map Prod.snd (collapseMap shrinkChart p)

theorem continuous_cutVector : Continuous (cutVector : I × OnePoint A → OnePoint A) := by
  refine (OnePoint.continuous_map continuous_snd ?_).comp
    (continuous_collapseMap isOpenEmbedding_shrinkChart)
  rw [coclosedCompact_eq_cocompact, coclosedCompact_eq_cocompact]
  exact (isProperMap_iff_tendsto_cocompact.1 isProperMap_snd_of_compactSpace).2

omit [ProperSpace A] in
theorem cutVector_shrinkChart (p : I × A) :
    cutVector (shrinkChart p) = (p.2 : OnePoint A) := by
  rw [cutVector, collapseMap, isOpenEmbedding_shrinkChart.injective.extend_apply]
  rfl

omit [ProperSpace A] in
theorem ne_shrinkChart_infty (τ : I) (q : I × A) :
    shrinkChart q ≠ (τ, ∞) := fun h => coe_ne_infty _ (congrArg Prod.snd h)

omit [ProperSpace A] in
@[simp]
theorem cutVector_infty (τ : I) : cutVector (τ, (∞ : OnePoint A)) = ∞ := by
  rw [cutVector, collapseMap, Function.extend_apply' _ _ _ fun ⟨q, hq⟩ =>
    ne_shrinkChart_infty τ q hq]
  rfl

omit [ProperSpace A] in
theorem cutVector_zero (v : OnePoint A) : cutVector (0, v) = v := by
  induction v using OnePoint.rec with
  | infty => exact cutVector_infty 0
  | coe w => exact (congrArg cutVector (by simp [shrinkChart])).trans (cutVector_shrinkChart (0, w))

omit [ProperSpace A] in
/-- A finite value comes from a short vector and is a multiple of it. -/
theorem exists_of_cutVector_eq_coe {τ : I} {v : OnePoint A} {u : A}
    (h : cutVector (τ, v) = (u : OnePoint A)) :
    ∃ w : A, v = (w : OnePoint A) ∧ (τ : ℝ) * ‖w‖ < 1 ∧ ∃ c : ℝ, u = c • w := by
  unfold cutVector collapseMap at h
  by_cases he : ∃ q, shrinkChart q = (τ, v)
  · obtain ⟨⟨τ', u'⟩, hq⟩ := he
    rw [← hq, isOpenEmbedding_shrinkChart.injective.extend_apply, OnePoint.map_some] at h
    obtain rfl : u' = u := OnePoint.coe_injective h
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hq
    have hp : 0 < 1 + (τ' : ℝ) * ‖u'‖ :=
      add_pos_of_pos_of_nonneg one_pos (mul_nonneg τ'.2.1 (norm_nonneg _))
    refine ⟨_, rfl, ?_, (1 + (τ' : ℝ) * ‖u'‖), (smul_inv_smul₀ hp.ne' u').symm⟩
    change (τ' : ℝ) * ‖(1 + (τ' : ℝ) * ‖u'‖)⁻¹ • u'‖ < 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hp.le), ← mul_assoc, mul_comm (τ' : ℝ),
      mul_assoc, inv_mul_lt_iff₀ hp]
    linarith
  · rw [Function.extend_apply' _ _ _ he] at h
    exact absurd h.symm (coe_ne_infty u)

omit [ProperSpace A] in
theorem cutVector_one_of_le {w : A} (h : 1 ≤ ‖w‖) : cutVector (1, (w : OnePoint A)) = ∞ := by
  by_contra hne
  obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.1 hne
  obtain ⟨w', hw, hlt, -⟩ := exists_of_cutVector_eq_coe hu.symm
  obtain rfl := OnePoint.coe_injective hw
  simp only [Set.Icc.coe_one, one_mul] at hlt
  linarith

end Cut

namespace Cone

variable {G K : Type}

/-- The height of a point of the cone multiplied by a real number and clamped to the interval. -/
def rescale (c : ℝ) : Cone G → Cone G :=
  Quotient.map (fun a => (Set.projIcc 0 1 zero_le_one (c * a.1), a.2)) fun _ _ h =>
    coneSetoid_map (u := fun t : I => Set.projIcc 0 1 zero_le_one (c * t)) h
      (by simp) id

theorem height_rescale {c : ℝ} {x : Cone G} (h : c * height x ∈ I) :
    (height (rescale c x) : ℝ) = c * height x := by
  induction x using Quotient.inductionOn with
  | _ a => exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one h)

theorem rescale_one (x : Cone G) : rescale 1 x = x := by
  induction x using Quotient.inductionOn with
  | _ a =>
    refine congrArg (Quotient.mk _) (Prod.ext ?_ rfl)
    simp

theorem map_rescale (f : G → K) (c : ℝ) (x : Cone G) :
    map f (rescale c x) = rescale c (map f x) := by
  induction x using Quotient.inductionOn with
  | _ a => rfl

theorem continuous_rescale [TopologicalSpace G] :
    Continuous fun p : ℝ × Cone G => rescale p.1 p.2 :=
  isQuotientMap_quotient_mk'.continuous_lift_prod_right (g := fun p : ℝ × Cone G => rescale p.1 p.2)
    (continuous_quotient_mk'.comp ((continuous_projIcc.comp (continuous_fst.mul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))).prodMk
        (continuous_snd.comp continuous_snd)))

end Cone

variable {G : Type} [TopologicalSpace G] [CompactSpace G] [T2Space G]

namespace UniversalSpace

/-- The sum of the heights of the first copies, up to the copy `L`. -/
def partialSum (L : ℕ) (x : UniversalSpace G) : ℝ :=
  ∑ i ∈ Finset.range (L + 1), (Cone.height (x.1 i) : ℝ)

omit [CompactSpace G] [T2Space G] in
theorem continuous_height_apply (i : ℕ) :
    Continuous fun x : {x : ℕ → Cone G // (∃ N, ∀ i ≥ N, Cone.height (x i) = 0) ∧
      ∑ᶠ i, (Cone.height (x i) : ℝ) = 1} => (Cone.height (x.1 i) : ℝ) :=
  continuous_subtype_val.comp
    (Cone.continuous_height.comp ((continuous_apply i).comp continuous_subtype_val))

theorem continuous_partialSum (L : ℕ) : Continuous (partialSum (G := G) L) :=
  continuous_finsetSum _ fun i _ => continuous_height_apply i

theorem partialSum_mono {L L' : ℕ} (h : L ≤ L') (x : UniversalSpace G) :
    partialSum L x ≤ partialSum L' x :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    fun _ _ _ => (Cone.height _).2.1

theorem exists_partialSum_eq_one (x : UniversalSpace G) : ∃ L, partialSum L x = 1 := by
  obtain ⟨⟨N, hN⟩, hs⟩ := x.2
  refine ⟨N, Eq.trans (Eq.symm ?_) hs⟩
  refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact hi (by simp [hN i (by omega)])

/-- The factor of the copy `i` in the compression onto the copies up to `L`. -/
def compressFactor (L : ℕ) (s : I) (x : UniversalSpace G) (i : ℕ) : ℝ :=
  if i < L + 1 then (1 - s) + s / partialSum L x else 1 - s

/-- The compressed point is again a point of the universal space. -/
theorem compress_mem (L : ℕ) (s : I) (x : UniversalSpace G) (hx : 0 < partialSum L x) :
    (∃ N, ∀ i ≥ N, Cone.height (Cone.rescale (compressFactor L s x i) (x.1 i)) = 0) ∧
      ∑ᶠ i, (Cone.height (Cone.rescale (compressFactor L s x i) (x.1 i)) : ℝ) = 1 := by
  obtain ⟨⟨N, hN⟩, hs⟩ := x.2
  let M := max N (L + 1)
  let a : ℕ → ℝ := fun i => compressFactor L s x i * Cone.height (x.1 i)
  have h0 : ∀ i, 0 ≤ a i := fun i => by
    refine mul_nonneg ?_ (Cone.height _).2.1
    unfold compressFactor
    split_ifs
    · exact add_nonneg (sub_nonneg.2 s.2.2) (div_nonneg s.2.1 hx.le)
    · exact sub_nonneg.2 s.2.2
  have hsum : ∑ i ∈ Finset.range M, a i = 1 := by
    have hM : ∑ i ∈ Finset.range M, (Cone.height (x.1 i) : ℝ) = 1 := by
      refine Eq.trans (Eq.symm ?_) hs
      refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
      simp only [Finset.coe_range, Set.mem_Iio]
      by_contra h
      exact hi (by simp [hN i ((le_max_left _ _).trans (not_lt.1 h))])
    have e : ∀ i, a i = (1 - s) * Cone.height (x.1 i) +
        if i < L + 1 then (s / partialSum L x) * Cone.height (x.1 i) else 0 := fun i => by
      simp only [a, compressFactor]
      split_ifs <;> ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hM, mul_one, ← Finset.sum_filter]
    rw [show (Finset.range M).filter (· < L + 1) = Finset.range (L + 1) by
      ext i; simp [M]; omega]
    change (1 - (s : ℝ)) + s / partialSum L x * partialSum L x = 1
    field_simp
    ring
  have hle : ∀ i, a i ∈ I := fun i => ⟨h0 i, by
    by_cases hi : i < M
    · exact (Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_range.2 hi)).trans hsum.le
    · simp [a, hN i ((le_max_left _ _).trans (not_lt.1 hi))]⟩
  have hh : ∀ i, (Cone.height (Cone.rescale (compressFactor L s x i) (x.1 i)) : ℝ) = a i :=
    fun i => Cone.height_rescale (hle i)
  refine ⟨⟨M, fun i hi => Subtype.ext ?_⟩, ?_⟩
  · rw [hh]
    simp [a, hN i ((le_max_left _ _).trans hi)]
  · simp only [hh]
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range M) fun i hi => ?_, hsum]
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra h
    exact hi (by simp [a, hN i ((le_max_left _ _).trans (not_lt.1 h))])

/-- The heights moved onto the copies up to `L`. -/
def compress (L : ℕ) (s : I) (x : UniversalSpace G) (hx : 0 < partialSum L x) : UniversalSpace G :=
  ⟨fun i => Cone.rescale (compressFactor L s x i) (x.1 i), compress_mem L s x hx⟩

theorem continuous_compress (L : ℕ) :
    Continuous fun p : I × {x : UniversalSpace G // 0 < partialSum L x} =>
      compress L p.1 p.2.1 p.2.2 := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  have hc : Continuous fun p : I × {x : UniversalSpace G // 0 < partialSum L x} =>
      compressFactor L p.1 p.2.1 i := by
    have hs : Continuous fun p : I × {x : UniversalSpace G // 0 < partialSum L x} => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    unfold compressFactor
    split_ifs
    · exact (continuous_const.sub hs).add (hs.div
        ((continuous_partialSum L).comp (continuous_subtype_val.comp continuous_snd))
        fun p => p.2.2.ne')
    · exact continuous_const.sub hs
  exact Cone.continuous_rescale.comp (hc.prodMk ((continuous_apply i).comp
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))))

theorem compress_zero (L : ℕ) (x : UniversalSpace G) (hx : 0 < partialSum L x) :
    compress L 0 x hx = x := by
  refine Subtype.ext (funext fun i => ?_)
  simp [compress, compressFactor, Cone.rescale_one]

/-- The end of the compression lies in the stage `L`. -/
theorem exists_compress_one_eq [Group G] (L : ℕ) (x : UniversalSpace G) (hx : 0 < partialSum L x) :
    ∃ y : JoinStage G L, compress L 1 x hx = y.toUniversal := by
  set z := compress L 1 x hx with hz
  have h0 : ∀ i, ¬i < L + 1 → Cone.height (z.1 i) = 0 := fun i hi => by
    refine Subtype.ext ?_
    have hf : compressFactor L 1 x i = 0 := by rw [compressFactor, if_neg hi]; simp
    rw [hz]
    change (Cone.height (Cone.rescale (compressFactor L 1 x i) (x.1 i)) : ℝ) = _
    rw [hf, Cone.height_rescale (by simp)]
    simp
  have hs : ∑ i : Fin (L + 1), (Cone.height (z.1 i) : ℝ) = 1 := by
    rw [← Finset.sum_range (f := fun i => (Cone.height (z.1 i) : ℝ))]
    refine Eq.trans (Eq.symm ?_) z.2.2
    refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra h
    exact hi (by simp [h0 i h])
  refine ⟨⟨fun i => z.1 i, hs⟩, Subtype.ext (funext fun i => ?_)⟩
  simp only [JoinStage.toUniversal]
  split_ifs with h
  · rfl
  · generalize hw : z.1 i = w
    have := h0 i h
    rw [hw] at this
    induction w using Quotient.inductionOn with
    | _ a =>
      obtain ⟨t, g⟩ := a
      obtain rfl : t = 0 := this
      exact Cone.mk_zero _ _

theorem partialSum_smul [Group G] (L : ℕ) (g : G) (x : UniversalSpace G) :
    partialSum L (g • x) = partialSum L x :=
  Finset.sum_congr rfl fun i _ => congrArg Subtype.val (Cone.height_map (g * ·) (x.1 i))

theorem compress_smul [Group G] (L : ℕ) (s : I) (g : G) (x : UniversalSpace G)
    (hx : 0 < partialSum L x) (hgx : 0 < partialSum L (g • x)) :
    compress L s (g • x) hgx = g • compress L s x hx := by
  refine Subtype.ext (funext fun i => ?_)
  have hf : compressFactor L s (g • x) i = compressFactor L s x i := by
    unfold compressFactor
    rw [partialSum_smul]
  change Cone.rescale (compressFactor L s (g • x) i) (Cone.map (g * ·) (x.1 i)) =
    Cone.map (g * ·) (Cone.rescale (compressFactor L s x i) (x.1 i))
  rw [hf]
  exact (Cone.map_rescale _ _ _).symm

end UniversalSpace

namespace ThomDatum

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : ThomDatum ι) {q : ℕ}

/-- A point with its vector cut. -/
def cutPoint (p : I × D.Point q) : D.Point q :=
  ⟨(p.2.1.1, p.2.1.2.1, cutVector (p.1, p.2.1.2.2)), fun u hu i => by
    obtain ⟨w, hw, -, c, rfl⟩ := exists_of_cutVector_eq_coe hu
    simp [Finset.sum_congr rfl fun k _ => mul_left_comm (p.2.1.2.1.1 i k) c (w k),
      ← Finset.mul_sum, p.2.2 w hw i]⟩

/-- The classes with their vectors cut. -/
def cutClass (p : I × D.ThomSpace q) : D.ThomSpace q :=
  Quotient.map (fun a => D.cutPoint (p.1, a)) (fun a b h => by
    rcases h with ⟨ha, hb⟩ | ⟨g, hg, rfl⟩
    · exact Or.inl ⟨by simp [cutPoint, ha], by simp [cutPoint, hb]⟩
    · exact Or.inr ⟨g, hg, rfl⟩) p.2

theorem continuous_cutClass : Continuous (D.cutClass (q := q)) :=
  isQuotientMap_quotient_mk'.continuous_lift_prod_right (g := D.cutClass)
    (continuous_quotient_mk'.comp (Continuous.subtype_mk
      ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
        ((continuous_fst.comp (continuous_snd.comp
          (continuous_subtype_val.comp continuous_snd))).prodMk
          (continuous_cutVector.comp (continuous_fst.prodMk (continuous_snd.comp
            (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))))) _))

open Classical in
/-- A point cut and compressed, or the base point where the compression is not defined. -/
def compressPoint (L : ℕ) (s : I) (a : D.Point q) : D.ThomSpace q :=
  if h : a.1.2.2 ≠ ∞ ∧ 0 < UniversalSpace.partialSum L a.1.1 then
    Quotient.mk _ ⟨(UniversalSpace.compress L s a.1.1 h.2, (D.cutPoint (1, a)).1.2),
      (D.cutPoint (1, a)).2⟩
  else D.basePoint q

/-- The classes cut and compressed onto the stage `L`. -/
def compressClass (L : ℕ) (p : I × D.ThomSpace q) : D.ThomSpace q :=
  Quotient.lift (D.compressPoint L p.1) (fun a b h => by
    rcases h with ⟨ha, hb⟩ | ⟨g, hg, rfl⟩
    · simp [compressPoint, ha, hb]
    · by_cases hP : a.1.2.2 ≠ ∞ ∧ 0 < UniversalSpace.partialSum L a.1.1
      · have hP' : (g • a).1.2.2 ≠ ∞ ∧ 0 < UniversalSpace.partialSum L (g • a).1.1 :=
          ⟨hP.1, (UniversalSpace.partialSum_smul L g a.1.1).symm ▸ hP.2⟩
        rw [compressPoint, compressPoint, dif_pos hP, dif_pos hP']
        exact Quotient.sound (Or.inr ⟨g, hg, Subtype.ext (Prod.ext
          (UniversalSpace.compress_smul L p.1 g a.1.1 hP.2 hP'.2).symm rfl)⟩)
      · have hP' : ¬((g • a).1.2.2 ≠ ∞ ∧ 0 < UniversalSpace.partialSum L (g • a).1.1) :=
          fun h => hP ⟨h.1, UniversalSpace.partialSum_smul L g a.1.1 ▸ h.2⟩
        rw [compressPoint, compressPoint, dif_neg hP, dif_neg hP']) p.2

/-- The classes with finite vector over points with positive height up to the copy `L`. -/
def positiveSet (L q : ℕ) : Set (D.ThomSpace q) :=
  Quotient.mk _ '' {a : D.Point q | a.1.2.2 ≠ ∞ ∧ 0 < UniversalSpace.partialSum L a.1.1}

theorem preimage_positiveSet (L : ℕ) : Quotient.mk (D.thomSetoid q) ⁻¹' D.positiveSet L q =
    {a : D.Point q | a.1.2.2 ≠ ∞ ∧ 0 < UniversalSpace.partialSum L a.1.1} := by
  refine Set.Subset.antisymm ?_ fun a ha => ⟨a, ha, rfl⟩
  rintro a ⟨b, hb, e⟩
  rcases Quotient.exact (s := D.thomSetoid q) e with ⟨h, -⟩ | ⟨g, hg, rfl⟩
  · exact absurd h hb.1
  · exact ⟨hb.1, (UniversalSpace.partialSum_smul L g b.1.1).symm ▸ hb.2⟩

theorem isOpen_positiveSet (L : ℕ) : IsOpen (D.positiveSet L q) := by
  refine isQuotientMap_quotient_mk'.isOpen_preimage.1 ?_
  change IsOpen (Quotient.mk (D.thomSetoid q) ⁻¹' D.positiveSet L q)
  rw [preimage_positiveSet]
  exact (OnePoint.isClosed_infty.isOpen_compl.preimage
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))).inter
    (isOpen_lt continuous_const ((UniversalSpace.continuous_partialSum L).comp
      (continuous_fst.comp continuous_subtype_val)))

theorem continuous_compressClass (L : ℕ) :
    Continuous fun p : I × D.positiveSet L q =>
      D.compressClass L (p.1, (p.2 : D.ThomSpace q)) := by
  have hq : IsQuotientMap ((D.positiveSet L q).restrictPreimage (Quotient.mk (D.thomSetoid q))) :=
    isQuotientMap_quotient_mk'.restrictPreimage_isOpen (D.isOpen_positiveSet L)
  refine hq.continuous_lift_prod_right
    (g := fun p : I × D.positiveSet L q => D.compressClass L (p.1, (p.2 : D.ThomSpace q))) ?_
  have hmem : ∀ p : I × (Quotient.mk (D.thomSetoid q) ⁻¹' D.positiveSet L q),
      (p.2.1.1.2.2 ≠ ∞ ∧ 0 < UniversalSpace.partialSum L p.2.1.1.1) := fun p =>
    (Set.ext_iff.1 (D.preimage_positiveSet L) p.2.1).1 p.2.2
  have hcut : Continuous (D.cutPoint (q := q)) := Continuous.subtype_mk
    ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
      ((continuous_fst.comp (continuous_snd.comp
        (continuous_subtype_val.comp continuous_snd))).prodMk
        (continuous_cutVector.comp (continuous_fst.prodMk (continuous_snd.comp
          (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))))) _
  let F : I × (Quotient.mk (D.thomSetoid q) ⁻¹' D.positiveSet L q) → D.Point q := fun p =>
    ⟨(UniversalSpace.compress L p.1 p.2.1.1.1 (hmem p).2, (D.cutPoint (1, p.2.1)).1.2),
      (D.cutPoint (1, p.2.1)).2⟩
  have hF : Continuous F := Continuous.subtype_mk
    (((UniversalSpace.continuous_compress L).comp (continuous_fst.prodMk
      (((continuous_fst.comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_snd))).subtype_mk fun p => (hmem p).2)))).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp (hcut.comp
        (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd)))))) _
  refine (continuous_quotient_mk'.comp hF).congr fun p => ?_
  change Quotient.mk _ (F p) = D.compressPoint L p.1 p.2.1
  rw [compressPoint, dif_pos (hmem p)]

/-- The classes with a vector in the closed unit ball. -/
def shortSet (q : ℕ) : Set (D.ThomSpace q) :=
  Quotient.mk _ '' {a : D.Point q | a.1.2.2 ∈ ((↑) : Ambient ι q → OnePoint (Ambient ι q)) ''
    Metric.closedBall 0 1}

/-- The classes with a vector outside the open unit ball. -/
def longSet (q : ℕ) : Set (D.ThomSpace q) :=
  Quotient.mk _ '' {a : D.Point q | a.1.2.2 ∉ ((↑) : Ambient ι q → OnePoint (Ambient ι q)) ''
    Metric.ball 0 1}

theorem isClosed_shortSet : IsClosed (D.shortSet q) :=
  D.isClosed_image_mk (((isCompact_closedBall _ _).image continuous_coe).isClosed.preimage
    (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))

theorem isClosed_longSet : IsClosed (D.longSet q) :=
  D.isClosed_image_mk ((OnePoint.isOpenMap_coe _ Metric.isOpen_ball).isClosed_compl.preimage
    (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))

theorem compressClass_longSet (L : ℕ) (s : I) {c : D.ThomSpace q} (hc : c ∈ D.longSet q) :
    D.compressClass L (s, c) = D.basePoint q := by
  obtain ⟨a, ha, rfl⟩ := hc
  change D.compressPoint L s a = _
  rw [compressPoint]
  split_ifs with h
  · refine Quotient.sound (Or.inl ⟨?_, rfl⟩)
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 h.1
    change cutVector (1, a.1.2.2) = ∞
    rw [← hw]
    refine cutVector_one_of_le ?_
    by_contra hlt
    exact ha ⟨w, by simpa using not_le.1 hlt, hw⟩
  · rfl

/-- Every loop is homotopic to one over a finite stage. -/
theorem exists_homotopic_stage {m : ℕ}
    (f : Ω^ (Fin m) (D.madsenTillmann.space q) (D.madsenTillmann.base q)) :
    ∃ (L : ℕ) (g : Ω^ (Fin m) (D.madsenTillmann.space q) (D.madsenTillmann.base q)),
      GenLoop.Homotopic f g ∧ ∀ y, g y ∈ D.stageSet L 0 q := by
  let g₀ : (Fin m → I) → D.ThomSpace q := fun y => f y
  have hg₀ : Continuous g₀ := map_continuous f.1
  obtain ⟨L, hL⟩ : ∃ L, g₀ ⁻¹' D.shortSet q ⊆ g₀ ⁻¹' D.positiveSet L q := by
    refine ((D.isClosed_shortSet.preimage hg₀).isCompact).elim_directed_cover _
      (fun L => (D.isOpen_positiveSet L).preimage hg₀) ?_ (Monotone.directed_le ?_)
    · rintro y ⟨a, ⟨w, -, hw⟩, e⟩
      obtain ⟨L, hL⟩ := UniversalSpace.exists_partialSum_eq_one a.1.1
      exact Set.mem_iUnion.2 ⟨L, a, ⟨hw ▸ coe_ne_infty w, hL.symm ▸ one_pos⟩, e⟩
    · exact fun L L' h y ⟨a, ⟨ha, hp⟩, e⟩ =>
        ⟨a, ⟨ha, hp.trans_le (UniversalSpace.partialSum_mono h _)⟩, e⟩
  have hbase : ∀ y ∈ Cube.boundary (Fin m), g₀ y = D.basePoint q := f.2
  have hcb : ∀ τ, D.cutClass (τ, D.basePoint q) = D.basePoint q := fun τ =>
    Quotient.sound (Or.inl ⟨by simp [cutPoint], rfl⟩)
  have hkb : ∀ s, D.compressClass L (s, D.basePoint q) = D.basePoint q := fun s =>
    dif_neg fun h => h.1 rfl
  let g₁ : Ω^ (Fin m) (D.madsenTillmann.space q) (D.madsenTillmann.base q) :=
    ⟨⟨fun y => D.cutClass (1, g₀ y), D.continuous_cutClass.comp (continuous_const.prodMk hg₀)⟩,
      fun y hy => (congrArg (fun c => D.cutClass (1, c)) (hbase y hy)).trans (hcb 1)⟩
  let K : I × (Fin m → I) → D.ThomSpace q := fun p => D.compressClass L (p.1, g₀ p.2)
  have hK : Continuous K := by
    have hsub : ∀ p : I × (Fin m → I), g₀ p.2 ∈ D.shortSet q ∨ g₀ p.2 ∈ D.longSet q := fun p => by
      induction g₀ p.2 using Quotient.inductionOn with
      | _ a =>
        by_cases h : a.1.2.2 ∈ ((↑) : Ambient ι q → OnePoint _) '' Metric.ball 0 1
        · exact Or.inl ⟨a, Set.image_mono Metric.ball_subset_closedBall h, rfl⟩
        · exact Or.inr ⟨a, h, rfl⟩
    have hs : IsClosed {p : I × (Fin m → I) | g₀ p.2 ∈ D.shortSet q} :=
      (D.isClosed_shortSet.preimage (hg₀.comp continuous_snd))
    have hl : IsClosed {p : I × (Fin m → I) | g₀ p.2 ∈ D.longSet q} :=
      (D.isClosed_longSet.preimage (hg₀.comp continuous_snd))
    rw [← continuousOn_univ, ← Set.eq_univ_of_forall (s := {p : I × (Fin m → I) |
      g₀ p.2 ∈ D.shortSet q} ∪ {p | g₀ p.2 ∈ D.longSet q}) hsub]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hs hl
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (D.continuous_compressClass L).comp
        (f := fun p : {p : I × (Fin m → I) | g₀ p.2 ∈ D.shortSet q} =>
          (p.1.1, (⟨g₀ p.1.2, hL p.2⟩ : D.positiveSet L q)))
        ((continuous_fst.comp continuous_subtype_val).prodMk
          ((hg₀.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _))
    · exact (continuousOn_const (c := D.basePoint q)).congr
        fun p hp => D.compressClass_longSet L p.1 hp
  let g₂ : Ω^ (Fin m) (D.madsenTillmann.space q) (D.madsenTillmann.base q) :=
    ⟨⟨fun y => K (1, y), hK.comp (continuous_const.prodMk continuous_id)⟩,
      fun y hy => (congrArg (fun c => D.compressClass L (1, c)) (hbase y hy)).trans (hkb 1)⟩
  have h0 : ∀ y, D.cutClass (0, g₀ y) = g₀ y := fun y => by
    induction g₀ y using Quotient.inductionOn with
    | _ a => exact congrArg (Quotient.mk _) (Subtype.ext (Prod.ext rfl
        (Prod.ext rfl (cutVector_zero _))))
  have hK0 : ∀ y, K (0, y) = g₁ y := fun y => by
    have hy : g₀ y ∈ D.positiveSet L q ∨ g₀ y ∈ D.longSet q := by
      induction hc : g₀ y using Quotient.inductionOn with
      | _ a =>
        by_cases h : a.1.2.2 ∈ ((↑) : Ambient ι q → OnePoint _) '' Metric.ball 0 1
        · exact Or.inl (hc ▸ hL (show g₀ y ∈ D.shortSet q from
            ⟨a, Set.image_mono Metric.ball_subset_closedBall h, hc.symm⟩))
        · exact Or.inr ⟨a, h, rfl⟩
    change D.compressClass L (0, g₀ y) = D.cutClass (1, g₀ y)
    rcases hy with ⟨a, ha, e⟩ | hy
    · rw [← e]
      refine (dif_pos ha).trans (congrArg (Quotient.mk _) (Subtype.ext (Prod.ext ?_ rfl)))
      exact UniversalSpace.compress_zero L a.1.1 ha.2
    · obtain ⟨a, ha, e⟩ := hy
      rw [D.compressClass_longSet L 0 ⟨a, ha, e⟩, ← e]
      refine (Quotient.sound (Or.inl ⟨?_, rfl⟩)).symm
      change cutVector (1, a.1.2.2) = ∞
      induction hv : a.1.2.2 using OnePoint.rec with
      | infty => exact cutVector_infty 1
      | coe w => exact cutVector_one_of_le (by
          by_contra hlt
          exact ha ⟨w, by simpa using not_le.1 hlt, hv.symm⟩)
  refine ⟨L, g₂, GenLoop.Homotopic.trans (g := g₁) ?_ ?_, fun y => ?_⟩
  · exact ⟨⟨⟨⟨fun p => D.cutClass (p.1, g₀ p.2),
      D.continuous_cutClass.comp (continuous_fst.prodMk (hg₀.comp continuous_snd))⟩, h0,
      fun y => rfl⟩, fun s y hy => (congrArg (fun c => D.cutClass (s, c)) (hbase y hy)).trans
        ((hcb s).trans (hbase y hy).symm)⟩⟩
  · exact ⟨⟨⟨⟨K, hK⟩, hK0, fun y => rfl⟩,
      fun s y hy => (congrArg (fun c => D.compressClass L (s, c)) (hbase y hy)).trans
        ((hkb s).trans (g₁.2 y hy).symm)⟩⟩
  · change D.compressClass L (1, g₀ y) ∈ D.stageSet L 0 q
    induction g₀ y using Quotient.inductionOn with
    | _ a =>
      change D.compressPoint L 1 a ∈ _
      rw [compressPoint]
      split_ifs with h
      · exact ⟨_, Or.inr ⟨UniversalSpace.exists_compress_one_eq L a.1.1 h.2,
          fun i k hk => absurd hk (Nat.not_lt_zero _)⟩, rfl⟩
      · exact ⟨_, Or.inl rfl, rfl⟩

end ThomDatum

end StableHomotopy

end Canon

end
