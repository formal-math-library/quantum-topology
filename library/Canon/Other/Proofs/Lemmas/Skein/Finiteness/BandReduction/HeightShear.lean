import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Other.Proofs.Lemmas.Skein.Encircling.BoxPieces
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy

/-!
# Raising the points over a plane region

A small shift of the heights that depends on the plane coordinates alone and vanishes outside the
box is, cut off away from height zero, an isotopy of space supported in the box. It raises flat
and nearly flat vertically framed points without turning their vectors.
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff Topology

namespace Canon

namespace Skein.Encircling

open LineKink (Space framed)

/-- The cut off of a shift: one near height zero, zero near the faces. -/
def shiftCut (z : ℝ) : ℝ := smoothTransition (5 / 2 - 3 * z) + smoothTransition (5 / 2 + 3 * z) - 1

lemma shiftCut_eq_one {z : ℝ} (h : |z| ≤ 1 / 2) : shiftCut z = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  simp [shiftCut, smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 5 / 2 - 3 * z by linarith),
    smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 5 / 2 + 3 * z by linarith)]

lemma shiftCut_eq_zero {z : ℝ} (h : 5 / 6 ≤ |z|) : shiftCut z = 0 := by
  rcases le_abs.1 h with h | h
  · simp [shiftCut, smoothTransition.zero_of_nonpos (show 5 / 2 - 3 * z ≤ 0 by linarith),
      smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 5 / 2 + 3 * z by linarith)]
  · simp [shiftCut, smoothTransition.zero_of_nonpos (show 5 / 2 + 3 * z ≤ 0 by linarith),
      smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 5 / 2 - 3 * z by linarith)]

lemma contDiff_shiftCut : ContDiff ℝ ∞ shiftCut := by unfold shiftCut; fun_prop

lemma abs_deriv_shiftCut_le (z : ℝ) : |deriv shiftCut z| ≤ 12 := by
  have hs : ∀ x, HasDerivAt smoothTransition (deriv smoothTransition x) x := fun x =>
    ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero x).hasDerivAt
  have h : HasDerivAt shiftCut (deriv smoothTransition (5 / 2 - 3 * z) * -(3 * 1) +
      deriv smoothTransition (5 / 2 + 3 * z) * (3 * 1)) z :=
    (((hs _).comp z (((hasDerivAt_id' z).const_mul 3).const_sub _)).add
      ((hs _).comp z (((hasDerivAt_id' z).const_mul 3).const_add _))).sub_const 1
  rw [h.deriv, abs_le]
  have hnonneg : ∀ x, 0 ≤ deriv smoothTransition x := fun x =>
    smoothTransition.monotone.deriv_nonneg
  have a := hnonneg (5 / 2 - 3 * z)
  have b := deriv_smoothTransition_le_two (5 / 2 - 3 * z)
  have c := hnonneg (5 / 2 + 3 * z)
  have d := deriv_smoothTransition_le_two (5 / 2 + 3 * z)
  constructor <;> linarith

/-- The heights shifted by a function of the plane coordinates, cut off away from height zero. -/
def shiftMap (S : ℝ → ℝ → ℝ) (p : Space) : Space :=
  p + (S (p 0) (p 1) * shiftCut (p 2)) • vertical

@[simp] lemma shiftMap_zero (S : ℝ → ℝ → ℝ) (p : Space) : shiftMap S p 0 = p 0 := by
  simp [shiftMap, vertical]

@[simp] lemma shiftMap_one (S : ℝ → ℝ → ℝ) (p : Space) : shiftMap S p 1 = p 1 := by
  simp [shiftMap, vertical]

lemma shiftMap_two (S : ℝ → ℝ → ℝ) (p : Space) :
    shiftMap S p 2 = p 2 + S (p 0) (p 1) * shiftCut (p 2) := by
  simp [shiftMap, vertical]

variable {S : ℝ → ℝ → ℝ}

lemma strictMono_shift {t : ℝ} (ht : |t| ≤ 1 / 16) : StrictMono fun z => z + t * shiftCut z := by
  refine strictMono_of_hasDerivAt_pos (fun z => (hasDerivAt_id' z).add
    ((contDiff_shiftCut.differentiable (by simp) z).hasDerivAt.const_mul t)) fun z => ?_
  have h : |t * deriv shiftCut z| ≤ 1 / 16 * 12 := by
    rw [abs_mul]; exact mul_le_mul ht (abs_deriv_shiftCut_le z) (abs_nonneg _) (by norm_num)
  linarith [(abs_le.1 h).1]

lemma contDiff_shiftMap (hS : ContDiff ℝ ∞ fun x : ℝ × ℝ => S x.1 x.2) :
    ContDiff ℝ ∞ (shiftMap S) :=
  contDiff_id.add (((hS.comp (by fun_prop : ContDiff ℝ ∞ fun p : Space => (p 0, p 1))).mul
    (contDiff_shiftCut.comp (by fun_prop : ContDiff ℝ ∞ fun p : Space => p 2))).smul
      contDiff_const)

lemma injective_shiftMap (hS : ∀ u y, |S u y| ≤ 1 / 16) : Injective (shiftMap S) := by
  intro p q e
  have h0 : p 0 = q 0 := by simpa using congrArg (fun p : Space => p 0) e
  have h1 : p 1 = q 1 := by simpa using congrArg (fun p : Space => p 1) e
  have h2 := congrArg (fun p : Space => p 2) e
  simp only [shiftMap_two, h0, h1] at h2
  ext i
  fin_cases i
  exacts [h0, h1, (strictMono_shift (hS _ _)).injective h2]

lemma fderiv_shiftMap_vertical (hS : ContDiff ℝ ∞ fun x : ℝ × ℝ => S x.1 x.2) (p : Space) :
    fderiv ℝ (shiftMap S) p vertical =
      (1 + S (p 0) (p 1) * deriv shiftCut (p 2)) • vertical := by
  have hline : HasDerivAt (fun t : ℝ => p + t • vertical) vertical 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const vertical).const_add p
  have h2 := (((contDiff_shiftMap hS).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hline (by simp))
  refine h2.unique (HasDerivAt.congr_of_eventuallyEq
    (f := fun t : ℝ => p + t • vertical + (S (p 0) (p 1) * shiftCut (p 2 + t)) • vertical) ?_
    (Filter.Eventually.of_forall fun t => ?_))
  · have hc : HasDerivAt (fun t => shiftCut (p 2 + t)) (deriv shiftCut (p 2)) 0 := by
      refine HasDerivAt.comp_const_add (p 2) 0 ?_
      simpa using (contDiff_shiftCut.differentiable (by simp) (p 2)).hasDerivAt
    rw [add_smul, one_smul]
    exact hline.add ((hc.const_mul _).smul_const vertical)
  · simp [shiftMap, vertical]

lemma injective_fderiv_shiftMap (hS : ContDiff ℝ ∞ fun x : ℝ × ℝ => S x.1 x.2)
    (hb : ∀ u y, |S u y| ≤ 1 / 16) (p : Space) : Injective (fderiv ℝ (shiftMap S) p) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hd := ((contDiff_shiftMap hS).differentiable (by simp) p).hasFDerivAt
  have hi : ∀ i : Fin 3, HasFDerivAt (fun q => shiftMap S q i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (shiftMap S) p)) p :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp p hd
  have h0 : v 0 = 0 := by
    have := DFunLike.congr_fun ((hi 0).unique (by
      simpa using! (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := p))) v
    simpa [hv] using this.symm
  have h1 : v 1 = 0 := by
    have := DFunLike.congr_fun ((hi 1).unique (by
      simpa using! (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt (x := p))) v
    simpa [hv] using this.symm
  have hv' : v = v 2 • vertical := by ext i; fin_cases i <;> simp [vertical, h0, h1]
  rw [hv', map_smul, fderiv_shiftMap_vertical hS, smul_smul] at hv
  have h2 := congrArg (fun x : Space => x 2) hv
  simp [vertical] at h2
  have h : |S (p 0) (p 1) * deriv shiftCut (p 2)| ≤ 1 / 16 * 12 := by
    rw [abs_mul]; exact mul_le_mul (hb _ _) (abs_deriv_shiftCut_le _) (abs_nonneg _) (by norm_num)
  rcases h2 with h2 | h2
  · rw [hv', h2, zero_smul]
  · linarith [(abs_le.1 h).1]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {o : ManifoldOrientation I M} {φ : Space → M}
  {C : Set (TangentBundle I M)} {Q : Set (Space × Space)} {L : FramedLink I M}

/-- **Raising heights.** Vertically framed points of height at most one half may be raised by a
small shift that depends on the plane coordinates and vanishes outside the middle of the box. -/
theorem HoldsInBox.exists_isIsotopic_shift (h : HoldsInBox φ C Q L)
    (hφ : IsPositiveEmbedding o φ) (hS : ContDiff ℝ ∞ fun x : ℝ × ℝ => S x.1 x.2)
    (hb : ∀ u y, |S u y| ≤ 1 / 16) (hsupp : ∀ u y, S u y ≠ 0 → |u| ≤ 1 / 2 ∧ |y| ≤ 1 / 2)
    (hQ : ∀ q ∈ Q, |q.1 2| < 1 / 2 ∧ q.2 = vertical) :
    ∃ L', L.IsIsotopic L' ∧ HoldsInBox φ C
      ((fun q => (q.1 + S (q.1 0) (q.1 1) • vertical, q.2)) '' Q) L' := by
  set g : ℝ → Space → Space := fun s => shiftMap fun u y => smoothTransition s * S u y with hg
  have hgS : ∀ s, (ContDiff ℝ ∞ fun x : ℝ × ℝ => smoothTransition s * S x.1 x.2) ∧
      ∀ u y, |smoothTransition s * S u y| ≤ 1 / 16 := fun s => ⟨contDiff_const.mul hS, fun u y => by
    rw [abs_mul, abs_of_nonneg (smoothTransition.nonneg s)]
    nlinarith [smoothTransition.le_one s, abs_nonneg (S u y), hb u y,
      smoothTransition.nonneg s]⟩
  set K : Set Space := {p | ∀ i, |p i| ≤ 5 / 6} with hKdef
  have hK : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_
      ((Metric.isBounded_closedBall (x := (0 : Space)) (r := 2)).subset fun p hp => ?_)
    · simp only [K, ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
    · rw [Metric.mem_closedBall, dist_zero_right,
        ← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith [hp 0, hp 1, hp 2, abs_nonneg (p 0), abs_nonneg (p 1), abs_nonneg (p 2)]
  have hfix : ∀ s, ∀ p ∉ K, g s p = p := fun s p hp => by
    have : S (p 0) (p 1) * shiftCut (p 2) = 0 := by
      by_contra hne
      obtain ⟨hS0, hc⟩ := mul_ne_zero_iff.1 hne
      obtain ⟨h0, h1⟩ := hsupp _ _ hS0
      refine hp fun i => ?_
      fin_cases i
      exacts [h0.trans (by norm_num), h1.trans (by norm_num),
        (not_le.1 fun h => hc (shiftCut_eq_zero h)).le]
    simp [g, shiftMap, mul_assoc, this]
  have hout : ∀ z ∈ C, z.proj ∉ φ '' K := fun z hz hmem =>
    h.1.notMem_of_mem_left (mem_image_of_mem _ hz)
      (image_mono (fun p (hp : p ∈ K) i => (hp i).trans_lt (by norm_num : (5 / 6 : ℝ) < 1)) hmem)
  obtain ⟨L', hiso, hsupp'⟩ := FramedLink.exists_isIsotopic_extendById hφ.2.1 hφ.1
    hφ.bijective_mfderiv (g := g)
    (by
      show ContDiff ℝ ∞ fun p : ℝ × Space => p.2 +
        (smoothTransition p.1 * S (p.2 0) (p.2 1) * shiftCut (p.2 2)) • vertical
      exact contDiff_snd.add ((((smoothTransition.contDiff.comp contDiff_fst).mul
        (hS.comp (f := fun p : ℝ × Space => (p.2 0, p.2 1)) (by fun_prop))).mul
          (contDiff_shiftCut.comp (by fun_prop))).smul contDiff_const))
    hK hfix (fun p => by simp [g, shiftMap])
    (fun s => injective_shiftMap (hgS s).2)
    (fun s p => injective_fderiv_shiftMap (hgS s).1 (hgS s).2 p)
    L (K := C) (P := (fun q => (⟨q.1, q.2⟩ : TangentBundle 𝓘(ℝ, Space) Space)) '' inBox Q)
    hout (by rw [h.2, image_image]; rfl)
  have hval : ∀ q ∈ inBox Q, g 1 q.1 = q.1 + S (q.1 0) (q.1 1) • vertical := fun q hq => by
    simp [g, shiftMap, shiftCut_eq_one (hQ q hq.1).1.le]
  have hder : ∀ q ∈ inBox Q, fderiv ℝ (g 1) q.1 q.2 = q.2 := fun q hq => by
    obtain ⟨hz, hv⟩ := hQ q hq.1
    have hc : deriv shiftCut (q.1 2) = 0 :=
      (Filter.EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)) (by
        filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hz] with z hz'
        exact shiftCut_eq_one hz'.le)).trans (deriv_const _ _)
    rw [hv, hg, fderiv_shiftMap_vertical (hgS 1).1, hc]
    simp
  refine ⟨L', hiso, h.1, hsupp'.trans ?_⟩
  rw [image_image, image_image]
  congr 1
  have hbox : ∀ p : Space, |p 2| < 1 / 2 →
      (p + S (p 0) (p 1) • vertical ∈ modelBox ↔ p ∈ modelBox) := fun p hp => by
    have hs := abs_le.1 (hb (p 0) (p 1))
    have hp' := abs_lt.1 hp
    simp only [modelBox, mem_ofPred_eq, Fin.forall_fin_succ]
    simp [vertical, abs_lt]
    intros
    constructor <;> intro h <;> constructor <;> linarith
  have hkey : ∀ q ∈ inBox Q,
      tangentMap 𝓘(ℝ, Space) 𝓘(ℝ, Space) (g 1) ⟨q.1, q.2⟩ =
        (⟨q.1 + S (q.1 0) (q.1 1) • vertical, q.2⟩ : TangentBundle 𝓘(ℝ, Space) Space) :=
    fun q hq => Bundle.TotalSpace.ext (hval q hq)
      (heq_of_eq ((DFunLike.congr_fun mfderiv_eq_fderiv q.2).trans (hder q hq)))
  ext z
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨_, ⟨mem_image_of_mem _ hq.1, (hbox _ (hQ q hq.1).1).2 hq.2⟩, ?_⟩
    exact congrArg (tangentMap 𝓘(ℝ, Space) I φ) (hkey q hq).symm
  · rintro ⟨_, ⟨⟨q, hq, rfl⟩, hb'⟩, rfl⟩
    have hqb : q.1 ∈ modelBox := (hbox _ (hQ q hq).1).1 hb'
    refine ⟨q, ⟨hq, hqb⟩, ?_⟩
    exact congrArg (tangentMap 𝓘(ℝ, Space) I φ) (hkey q ⟨hq, hqb⟩)

end Skein.Encircling

end Canon

end
