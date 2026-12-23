import Canon.Other.Proofs.Lemmas.Analysis.DiffeomorphStep
import Canon.Other.Proofs.Lemmas.Analysis.PointMoves
import Canon.Other.Proofs.Lemmas.Analysis.RegularLevelCount
import Canon.Other.Proofs.Lemmas.Analysis.SmallDisplacement
import Canon.Other.Proofs.Lemmas.Analysis.SmallFamily
import Canon.Other.Proofs.Lemmas.Manifold.BandMotion
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Seam

/-!
# Position of flat diagrams with respect to seams

A flat diagram whose strands are straight near the curves of a diagram is moved, away from the
curves, to one that crosses the seams transversally. Such a diagram has finitely many crossings
with the seams, none of them at the last end. A diagram straight near the curves is straightened in
the whole zone of the bands by stretching the bands, which keeps the axes of the seams.

## Main results

* `Canon.exists_isSeamTransverse`
* `Canon.IsSeamTransverse.finite_shadow_inter_axis`, `Canon.Seam.neg_of_apply_mem_shadow`
* `Canon.IsSeamTransverse.exists_isStraightAt`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff Real

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {L L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)} {g : F → F}

section Moved

/-- The shadow of a moved link moves by the differential. -/
lemma FramedLink.shadowVelocity_of_fst_eq {e : Fin L.numComponents ≃ Fin L'.numComponents}
    (hg : ContMDiff I I ∞ g) (he : ∀ i t, (L'.curve (e i) t).1 = g (L.curve i t).1)
    (i : Fin L.numComponents) (t : ℝ) :
    L'.shadowVelocity I Prod.fst (e i) t =
      (show E →L[ℝ] E from mfderiv I I g (L.curve i t).1)
        (L.shadowVelocity (I := I) Prod.fst i t) := by
  show mfderiv 𝓘(ℝ) I (fun u => (L'.curve (e i) u).1) t (1 : ℝ) = _
  rw [show (fun u => (L'.curve (e i) u).1) = g ∘ fun u => (L.curve i u).1 from funext (he i),
    mfderiv_comp t (hg.mdifferentiableAt (by simp))
      ((L.contMDiff_curve_fst i).mdifferentiableAt (by simp))]
  rfl

/-- Transversality to a curve that the motion fixes is kept. -/
lemma FramedLink.IsShadowTransverse.of_fst_eq {γ : SimpleClosedCurve I F}
    (h : L.IsShadowTransverse γ) {e : Fin L.numComponents ≃ Fin L'.numComponents}
    (hg : ContMDiff I I ∞ g) (hinj : Injective g) (himm : ∀ x, Injective (mfderiv I I g x))
    (he : ∀ i t, (L'.curve (e i) t).1 = g (L.curve i t).1) (hfix : ∀ t, g (γ t) = γ t) :
    L'.IsShadowTransverse γ := by
  intro j s t hst
  obtain ⟨i, rfl⟩ := e.surjective j
  rw [he] at hst
  have hx : (L.curve i s).1 = γ t := hinj (hst.trans (hfix t).symm)
  set D : E →L[ℝ] E := mfderiv I I g (γ t) with hD
  have hv : D (γ.velocity t) = (γ.velocity t : E) := by
    have h1 := mfderiv_comp t (g := g) (f := γ.toFun) (hg.mdifferentiableAt (by simp))
      (γ.contMDiff_toFun.mdifferentiableAt (by simp))
    rw [show g ∘ γ.toFun = γ.toFun from funext hfix] at h1
    exact (DFunLike.congr_fun h1 (1 : ℝ)).symm
  have hli : LinearIndependent ℝ (M := E) ![L.shadowVelocity I Prod.fst i s, γ.velocity t] :=
    h i s t hx
  show LinearIndependent ℝ (M := E) ![L'.shadowVelocity I Prod.fst (e i) s, γ.velocity t]
  have hvel : L'.shadowVelocity I Prod.fst (e i) s = D (L.shadowVelocity I Prod.fst i s) := by
    rw [FramedLink.shadowVelocity_of_fst_eq hg he]
    exact congrArg (fun y => (show E →L[ℝ] E from mfderiv I I g y)
      (L.shadowVelocity (I := I) Prod.fst i s)) hx
  rw [hvel, ← hv]
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have hDi : Injective D := himm (γ t)
  refine LinearIndependent.pair_iff.1 hli a b (hDi ?_)
  rw [map_zero, map_add, map_smul, map_smul]
  exact hab

/-- A flat link follows a motion of the surface component by component. -/
lemma FramedLink.IsFlat.exists_moved [FiniteDimensional ℝ E] [T2Space F] (hL : L.IsFlat)
    {Φ : ℝ → F → F} (hΦ : ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × F => Φ p.1 p.2)
    (hinj : ∀ s, Injective (Φ s)) (himm : ∀ s x, Injective (mfderiv I I (Φ s) x))
    (h0 : ∀ x, Φ 0 x = x) :
    ∃ (L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval))
      (e : Fin L.numComponents ≃ Fin L'.numComponents), L.IsIsotopic L' ∧ L'.IsFlat ∧
      (∀ i t, (L'.curve (e i) t).1 = Φ 1 (L.curve i t).1) ∧ L'.shadow = Φ 1 '' L.shadow := by
  obtain ⟨L', e, hiso, hv, he⟩ := hL.isVerticallyFramed.exists_isIsotopic_move hΦ hinj himm h0
  have he' : ∀ i t, (L'.curve (e i) t).1 = Φ 1 (L.curve i t).1 := fun i t =>
    congrArg Prod.fst (he i t)
  refine ⟨L', e, hiso, hL.of_fst_eq hv e (hinj 1) he' (fun i j s t h => by rw [he, he, h]), he', ?_⟩
  ext x
  rw [FramedLink.mem_shadow]
  constructor
  · rintro ⟨j, t, rfl⟩
    obtain ⟨i, rfl⟩ := e.surjective j
    exact ⟨_, FramedLink.mem_shadow.2 ⟨i, t, rfl⟩, (he' i t).symm⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_shadow.1 hy
    exact ⟨e i, t, he' i t⟩

end Moved

variable {P : SimpleDiagram I F} {b : Fin P.numComponents → ℝ × ℝ → F}
  {K : ℕ} {S : Fin K → Seam P b} {m : Fin P.numComponents → ℕ}
  {x : (i : Fin P.numComponents) → Fin (m i) → ℝ} {δ : ℝ}

omit [TopologicalSpace F] in
/-- A set of the surface keeps its trace on a part that an injective map fixes. -/
lemma image_inter_eq_of_fixed {f : F → F} (hf : Injective f) {A Z : Set F}
    (hfix : ∀ z ∈ Z, f z = z) : f '' A ∩ Z = A ∩ Z := by
  ext z
  refine ⟨fun ⟨⟨y, hy, e⟩, hz⟩ => ⟨?_, hz⟩, fun ⟨hz, hzZ⟩ => ⟨⟨z, hz, hfix z hzZ⟩, hzZ⟩⟩
  rwa [← hf (e.trans (hfix z hz).symm)]

omit [IsManifold I ∞ F] in
/-- The curves are not in the range of a seam. -/
lemma Seam.apply_zero_notMem (S : Seam P b) (hcore : ∀ i t, b i (t, 0) = P.component i t)
    (i : Fin P.numComponents) (t : ℝ) : b i (t, 0) ∉ range S.chart := fun h =>
  disjoint_left.1 S.disjoint_support h (mem_iUnion.2 ⟨i, t, (hcore i t).symm⟩)

omit [IsManifold I ∞ F] in
/-- The straight strands near the curves lie off the angles that the seams use. -/
lemma fract_notMem_Ioo (hx : ∀ i j, |x i j| < 1 / 8) {i : Fin P.numComponents} {j : Fin (m i)}
    {t : ℝ} {n : ℤ} (h : t = x i j + n) : Int.fract t ∉ Ioo (1 / 8 : ℝ) (7 / 8) := by
  intro hI
  have hj := abs_lt.1 (hx i j)
  have h1 := Int.fract_add_floor t
  have h2 : |((⌊t⌋ - n : ℤ) : ℝ)| < 1 := by
    push_cast
    rw [abs_lt]
    constructor <;> linarith [hI.1, hI.2]
  have h3 : ((⌊t⌋ : ℤ) : ℝ) = n := by
    exact_mod_cast sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by exact_mod_cast h2))
  linarith [hI.1, hI.2]

/-- Straight strands do not meet a seam in the zone in which they are straight. -/
lemma Seam.notMem_shadow (S : Seam P b) (hx : ∀ i j, |x i j| < 1 / 8) (hδ : δ ≤ 1)
    (hstr : ∀ i t s, |s| ≤ δ → (b i (t, s) ∈ L.shadow ↔ ∃ j, ∃ n : ℤ, t = x i j + n))
    {i : Fin P.numComponents} {t s : ℝ} (hs : |s| ≤ δ) (h : b i (t, s) ∈ range S.chart) :
    b i (t, s) ∉ L.shadow := fun hL => by
  obtain ⟨j, n, e⟩ := (hstr i t s hs).1 hL
  exact fract_notMem_Ioo hx e (S.fract_mem i t s (hs.trans hδ) h)

/-- The shadow meets the closed axis only on the axis. -/
lemma Seam.shadow_inter_closure_axis (S : Seam P b) (hx : ∀ i j, |x i j| < 1 / 8) (hδ : 0 ≤ δ)
    (hstr : ∀ i t s, |s| ≤ δ → (b i (t, s) ∈ L.shadow ↔ ∃ j, ∃ n : ℤ, t = x i j + n)) :
    L.shadow ∩ closure S.axis = L.shadow ∩ S.axis := by
  refine Subset.antisymm (fun y hy => ⟨hy.1, ?_⟩) (inter_subset_inter_right _ subset_closure)
  rcases S.closure_axis hy.2 with h | h
  · exact h
  obtain ⟨i, ⟨t, s⟩, ⟨⟨ht1, ht2⟩, hs⟩, rfl⟩ := mem_iUnion.1 h
  obtain ⟨j, n, e⟩ := (hstr i t 0 (by simpa using hδ)).1 (by rw [← (hs : s = 0)]; exact hy.1)
  refine absurd ⟨?_, ?_⟩ (fract_notMem_Ioo hx e) <;>
    rw [Int.fract_eq_self.2 ⟨by linarith, by linarith⟩] <;> linarith

/-- The coordinates of the shadow in a seam. -/
def Seam.coord (S : Seam P b) (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval))
    (i : Fin L.numComponents) (t : ℝ) : ℝ × ℝ :=
  invFun S.chart (L.curve i t).1

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The coordinates of the shadow in a seam are smooth in it. -/
lemma Seam.contDiffAt_coord (S : Seam P b) {i : Fin L.numComponents} {t : ℝ} {p : ℝ × ℝ}
    (h : (L.curve i t).1 = S.chart p) : ContDiffAt ℝ ∞ (S.coord L i) t := by
  have h' := contMDiffAt_invFun S.contMDiff S.isOpenEmbedding (S.bijective_mfderiv p)
  rw [← h] at h'
  exact contMDiffAt_iff_contDiffAt.1 (h'.comp t ((L.contMDiff_curve_fst i) t))

omit [FiniteDimensional ℝ E] in
/-- The shadow is transversal to the axis exactly where its height over the axis is regular. -/
lemma Seam.linearIndependent_iff (S : Seam P b) {i : Fin L.numComponents} {t X : ℝ}
    (h : (L.curve i t).1 = S.chart (X, 0)) :
    LinearIndependent ℝ ![L.shadowVelocity I Prod.fst i t,
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I S.chart (X, 0) ((1, 0) : ℝ × ℝ) : E)] ↔
      deriv (fun u => (S.coord L i u).2) t ≠ 0 := by
  set w := S.coord L i
  have hw : w t = (X, 0) := by
    simp only [w, Seam.coord, h, leftInverse_invFun S.isOpenEmbedding.injective _]
  have hc := S.contDiffAt_coord h
  have hev : (fun u => (L.curve i u).1) =ᶠ[𝓝 t] S.chart ∘ w := by
    filter_upwards [(L.contMDiff_curve_fst i).continuous.continuousAt.eventually_mem
      (S.isOpenEmbedding.isOpen_range.mem_nhds ⟨_, h.symm⟩)] with u hu
    exact (invFun_eq hu).symm
  have hd := (hc.differentiableAt (by simp)).hasDerivAt
  have hsnd : deriv (fun u => (w u).2) t = (deriv w t).2 :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd).deriv
  set D : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I S.chart (X, 0)
  have hD : Bijective D := S.bijective_mfderiv (X, 0)
  have hvel : L.shadowVelocity I Prod.fst i t = D (deriv w t) := by
    show mfderiv 𝓘(ℝ) I (fun u => (L.curve i u).1) t (1 : ℝ) = _
    rw [hev.mfderiv_eq, mfderiv_comp t (S.contMDiff.mdifferentiableAt (by simp))
      (hd.differentiableAt.mdifferentiableAt)]
    have e : (show ℝ →L[ℝ] ℝ × ℝ from mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) w t) 1 = deriv w t := by
      rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv]
    exact (congrArg (show ℝ × ℝ →L[ℝ] E from mfderiv 𝓘(ℝ, ℝ × ℝ) I S.chart (w t)) e).trans
      (congrArg (fun q => (show ℝ × ℝ →L[ℝ] E from mfderiv 𝓘(ℝ, ℝ × ℝ) I S.chart q) (deriv w t))
        hw)
  rw [hvel, hsnd]
  show LinearIndependent ℝ (M := E) ![D (deriv w t), D (1, 0)] ↔ _
  rw [LinearIndependent.pair_iff]
  constructor
  · intro hli h0
    have := hli 1 (-(deriv w t).1) (by
      rw [one_smul, ← map_smul, ← map_add]
      refine (congrArg D ?_).trans (map_zero D)
      ext <;> simp [h0])
    simp at this
  · intro h0 a c hac
    rw [← map_smul, ← map_smul, ← map_add, ← map_zero D] at hac
    have e := hD.1 hac
    have e1 : a = 0 := by
      have := congrArg Prod.snd e
      simpa [h0] using this
    exact ⟨e1, by simpa [e1] using congrArg Prod.fst e⟩

/-- The position is transversal to one seam. -/
def IsTransversalSeam (S : Seam P b) (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) :
    Prop :=
  ∀ i t X, (L.curve i t).1 = S.chart (X, 0) →
    LinearIndependent ℝ ![L.shadowVelocity I Prod.fst i t,
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I S.chart (X, 0) ((1, 0) : ℝ × ℝ) : E)]

omit [FiniteDimensional ℝ E] in
/-- A transversal shadow meets an axis finitely often. -/
lemma IsTransversalSeam.finite {S : Seam P b} (h : IsTransversalSeam S L)
    (hx : ∀ i j, |x i j| < 1 / 8) (hδ : 0 ≤ δ)
    (hstr : ∀ i t s, |s| ≤ δ → (b i (t, s) ∈ L.shadow ↔ ∃ j, ∃ n : ℤ, t = x i j + n)) :
    (L.shadow ∩ S.axis).Finite := by
  set A : Fin L.numComponents → Set ℝ := fun i =>
    {t | t ∈ Icc (0 : ℝ) 1 ∧ (L.curve i t).1 ∈ closure S.axis}
  have hax : ∀ i t, (L.curve i t).1 ∈ closure S.axis → (L.curve i t).1 ∈ S.axis := fun i t ht =>
    ((S.shadow_inter_closure_axis hx hδ hstr).subset
      ⟨FramedLink.mem_shadow.2 ⟨i, t, rfl⟩, ht⟩).2
  have hfin : ∀ i, (A i).Finite := fun i => by
    refine (isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter
      (isClosed_closure.preimage (L.contMDiff_curve_fst i).continuous)) fun t ht => ht.1).finite
      (isDiscrete_iff_discreteTopology.2 (discreteTopology_subtype_iff.2 fun t ht => ?_))
    rw [Filter.inf_principal_eq_bot]
    obtain ⟨⟨X, Y⟩, ⟨-, rfl⟩, hY⟩ := hax i t ht.2
    have hd : HasDerivAt (fun u => (S.coord L i u).2)
        (deriv (fun u => (S.coord L i u).2) t) t :=
      ((contDiff_snd.contDiffAt.comp t (S.contDiffAt_coord hY.symm)).differentiableAt
        (by simp)).hasDerivAt
    filter_upwards [hd.eventually_ne (c := (0 : ℝ))
      ((S.linearIndependent_iff hY.symm).1 (h i t X hY.symm))] with u hu hmem
    obtain ⟨⟨X', Y'⟩, ⟨-, rfl⟩, hY'⟩ := hax i u hmem.2
    refine hu ?_
    simp only [Seam.coord, ← hY', leftInverse_invFun S.isOpenEmbedding.injective _]
  refine (finite_iUnion fun i => (hfin i).image fun t => (L.curve i t).1).subset ?_
  rintro y ⟨hy, hyA⟩
  obtain ⟨i, t, rfl⟩ := FramedLink.mem_shadow.1 hy
  have e : (L.curve i (Int.fract t)).1 = (L.curve i t).1 := by
    rw [show Int.fract t = t - ⌊t⌋ * 1 by rw [mul_one, Int.self_sub_floor],
      (L.periodic_curve i).sub_int_mul_eq]
  refine mem_iUnion.2 ⟨i, Int.fract t, ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩, e⟩
  show (L.curve i (Int.fract t)).1 ∈ closure S.axis
  rw [e]
  exact subset_closure hyA

omit [FiniteDimensional ℝ E] in
/-- No crossing lies at the last end of a seam. -/
lemma Seam.neg_of_apply_mem_shadow (S : Seam P b) (hx : ∀ i j, |x i j| < 1 / 8)
    (hstr : ∀ i, L.IsStraightAt (b i) (x i)) {X : ℝ} (h : S.chart (X, 0) ∈ L.shadow) : X < 0 := by
  by_contra hX
  rw [not_lt] at hX
  rw [S.apply_end X 0 hX] at h
  refine S.notMem_shadow hx le_rfl hstr ?_ ⟨(X, 0), S.apply_end X 0 hX⟩ h
  rcases S.sign_eq with e | e <;> simp [e, abs_of_pos (Real.exp_pos _), hX]

omit [FiniteDimensional ℝ E] in
/-- A motion that maps an axis onto itself keeps transversality to it. -/
lemma IsTransversalSeam.of_fst_eq {S : Seam P b} (h : IsTransversalSeam S L)
    {e : Fin L.numComponents ≃ Fin L'.numComponents} (hg : ContMDiff I I ∞ g) (hinj : Injective g)
    (himm : ∀ y, Injective (mfderiv I I g y))
    (he : ∀ i t, (L'.curve (e i) t).1 = g (L.curve i t).1)
    (hto : MapsTo g S.axis S.axis) (honto : S.axis ⊆ g '' S.axis) :
    IsTransversalSeam S L' := by
  intro j t X' hjt
  obtain ⟨i, rfl⟩ := e.surjective j
  rw [he] at hjt
  obtain ⟨_, ⟨⟨X, Y⟩, ⟨-, rfl⟩, rfl⟩, hgX⟩ := honto ⟨(X', 0), ⟨mem_univ _, rfl⟩, rfl⟩
  have hL : (L.curve i t).1 = S.chart (X, 0) := hinj (hjt.trans hgX.symm)
  set ξ : ℝ → ℝ × ℝ := fun u => invFun S.chart (g (S.chart (u, 0)))
  have hξ : ∀ u, S.chart (ξ u) = g (S.chart (u, 0)) ∧ (ξ u).2 = 0 := fun u => by
    obtain ⟨q, ⟨-, hq⟩, e⟩ := hto ⟨(u, 0), ⟨mem_univ _, rfl⟩, rfl⟩
    simp only [ξ, ← e, leftInverse_invFun S.isOpenEmbedding.injective q]
    exact ⟨trivial, hq⟩
  have hξX : ξ X = (X', 0) := by
    simp only [ξ, hgX, leftInverse_invFun S.isOpenEmbedding.injective _]
  have hi := contMDiffAt_invFun S.contMDiff S.isOpenEmbedding (S.bijective_mfderiv (X', 0))
  rw [← hgX] at hi
  have hline : ContMDiff 𝓘(ℝ) I ∞ fun u => g (S.chart (u, 0)) :=
    hg.comp (S.contMDiff.comp (contDiff_id.prodMk contDiff_const).contMDiff)
  have hξc : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ ξ X :=
    ContMDiffAt.comp (f := fun u => g (S.chart (u, 0))) (g := invFun S.chart) X hi (hline X)
  have hξd : HasDerivAt ξ (deriv ξ X) X :=
    ((contMDiffAt_iff_contDiffAt.1 hξc).differentiableAt (by simp)).hasDerivAt
  have hξ2 : (deriv ξ X).2 = 0 := by
    refine ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt X hξd).unique ?_
    exact (hasDerivAt_const X (0 : ℝ)).congr_of_eventuallyEq (.of_forall fun u => (hξ u).2)
  set D : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I S.chart (X, 0)
  set D' : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I S.chart (X', 0)
  set G : E →L[ℝ] E := mfderiv I I g (S.chart (X, 0))
  have hGD : G (D (1, 0)) = (deriv ξ X).1 • D' (1, 0) := by
    have hline' : HasDerivAt (fun u : ℝ => ((u, 0) : ℝ × ℝ)) (1, 0) X :=
      (hasDerivAt_id X).prodMk (hasDerivAt_const X 0)
    have e1 : HasMFDerivAt 𝓘(ℝ) I (fun u => g (S.chart (u, 0))) X
        (G.comp (D.comp ((1 : ℝ →L[ℝ] ℝ).smulRight ((1, 0) : ℝ × ℝ)))) :=
      (hg.mdifferentiableAt (by simp)).hasMFDerivAt.comp X
        ((S.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp X
          hline'.hasFDerivAt.hasMFDerivAt)
    have hc : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) I S.chart (ξ X) D' := by
      rw [hξX]
      exact (S.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
    have e2 : HasMFDerivAt 𝓘(ℝ) I (fun u => g (S.chart (u, 0))) X
        (D'.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (deriv ξ X))) :=
      (hc.comp X hξd.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq
        (.of_forall fun u => (hξ u).1.symm)
    have e := DFunLike.congr_fun (hasMFDerivAt_unique e1 e2) (1 : ℝ)
    replace e : G (D ((1 : ℝ) • ((1, 0) : ℝ × ℝ))) = D' ((1 : ℝ) • deriv ξ X) := e
    rw [one_smul, one_smul] at e
    rw [e, ← map_smul]
    congr 1
    ext <;> simp [hξ2]
  have hli : LinearIndependent ℝ (M := E) ![L.shadowVelocity I Prod.fst i t, D (1, 0)] :=
    h i t X hL
  show LinearIndependent ℝ (M := E) ![L'.shadowVelocity I Prod.fst (e i) t, D' (1, 0)]
  have hvel : L'.shadowVelocity I Prod.fst (e i) t = G (L.shadowVelocity I Prod.fst i t) := by
    rw [FramedLink.shadowVelocity_of_fst_eq hg he]
    exact congrArg (fun y => (show E →L[ℝ] E from mfderiv I I g y)
      (L.shadowVelocity (I := I) Prod.fst i t)) hL
  have hGi : Injective G := himm (S.chart (X, 0))
  have hξ1 : (deriv ξ X).1 ≠ 0 := fun h0 => by
    rw [h0, zero_smul, ← map_zero G] at hGD
    exact hli.ne_zero 1 (hGi hGD)
  rw [hvel]
  refine LinearIndependent.pair_iff.2 fun a c hac => ?_
  have hac' : G (((deriv ξ X).1 * a) • L.shadowVelocity I Prod.fst i t + c • D (1, 0)) = G 0 := by
    rw [map_zero, map_add, map_smul, map_smul, hGD, smul_smul c, mul_comm c, mul_smul, mul_smul,
      ← smul_add, hac, smul_zero]
  obtain ⟨ha, hc⟩ := LinearIndependent.pair_iff.1 hli _ _ (hGi hac')
  exact ⟨(mul_eq_zero.1 ha).resolve_left hξ1, hc⟩

variable [I.Boundaryless] [T2Space F]

/-- The zone of the bands in which the strands are straight. -/
def bandZone (b : Fin P.numComponents → ℝ × ℝ → F) (a : ℝ) : Set F :=
  ⋃ i, b i '' {q | |q.2| ≤ a}

omit [IsManifold I ∞ F] [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space F] in
lemma isCompact_bandZone (hb : ∀ i, IsAnnularBand I (b i)) (a : ℝ) :
    IsCompact (bandZone b a) :=
  isCompact_iUnion fun i => (hb i).isCompact_image_strip a

omit [IsManifold I ∞ F] [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space F] in
lemma range_component_subset_bandZone (hcore : ∀ i t, b i (t, 0) = P.component i t) {a : ℝ}
    (ha : 0 ≤ a) (i : Fin P.numComponents) : (P.component i).range ⊆ bandZone b a := by
  rintro _ ⟨t, rfl⟩
  exact mem_iUnion.2 ⟨i, (t, 0), by simpa using ha, hcore i t⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space F] in
/-- A motion that fixes the zone keeps straight strands, the numbers of crossings with the curves
and transversality to them. -/
lemma straight_of_fst_eq (hcore : ∀ i t, b i (t, 0) = P.component i t)
    (hL : L.IsTransverseFlat P) (hstr : ∀ i, L.IsStraightAt (b i) (x i))
    {e : Fin L.numComponents ≃ Fin L'.numComponents} (hg : ContMDiff I I ∞ g) (hinj : Injective g)
    (himm : ∀ y, Injective (mfderiv I I g y)) (hflat : L'.IsFlat)
    (he : ∀ i t, (L'.curve (e i) t).1 = g (L.curve i t).1) (hsh : L'.shadow = g '' L.shadow)
    (hfix : ∀ z ∈ bandZone b 1, g z = z) :
    L'.IsTransverseFlat P ∧ (∀ i, L'.IsStraightAt (b i) (x i)) ∧
      crossingNumbers P L' = crossingNumbers P L := by
  refine ⟨⟨hflat, fun i => (hL.2 i).of_fst_eq hg hinj himm he fun t =>
    hfix _ (range_component_subset_bandZone hcore zero_le_one i ⟨t, rfl⟩)⟩, fun i t s hs => ?_,
    funext fun i => ?_⟩
  · rw [← hstr i t s hs]
    have hz : b i (t, s) ∈ bandZone b 1 := mem_iUnion.2 ⟨i, (t, s), hs, rfl⟩
    have := Set.ext_iff.1 (image_inter_eq_of_fixed hinj hfix (A := L.shadow)) (b i (t, s))
    simpa [hsh, hz] using this
  · rw [crossingNumbers, crossingNumbers, hsh]
    exact congrArg ncard (image_inter_eq_of_fixed hinj fun z hz =>
      hfix z (range_component_subset_bandZone hcore zero_le_one i hz))

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- A small motion in the strip of a seam makes a shadow transversal to its axis. -/
lemma Seam.exists_motion (S : Seam P b) (hb : ∀ i, IsAnnularBand I (b i))
    (hx : ∀ i j, |x i j| < 1 / 8) (hstr : ∀ i, L.IsStraightAt (b i) (x i)) :
    ∃ Φ : ℝ → F → F, ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × F => Φ p.1 p.2) ∧
      (∀ s, Injective (Φ s)) ∧ (∀ s y, Injective (mfderiv I I (Φ s) y)) ∧ (∀ y, Φ 0 y = y) ∧
      (∀ y, (y ∈ bandZone b 1 ∨ y ∉ range S.chart) → Φ 1 y = y) ∧
      ∀ (L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval))
        (e : Fin L.numComponents ≃ Fin L'.numComponents),
        (∀ i t, (L'.curve (e i) t).1 = Φ 1 (L.curve i t).1) → IsTransversalSeam S L' := by
  have hψ := S.isOpenEmbedding
  have hZ := (isCompact_bandZone hb 1).isClosed
  set C₀ := L.shadow ∩ S.axis
  have hC₀ : IsCompact C₀ := by
    rw [show C₀ = L.shadow ∩ closure S.axis from
      (S.shadow_inter_closure_axis hx zero_le_one hstr).symm]
    exact L.isCompact_shadow.inter_right isClosed_closure
  have hC₀r : C₀ ⊆ range S.chart := fun y hy => image_subset_range _ _ hy.2
  set Kc := S.chart ⁻¹' C₀
  have hKc : IsCompact Kc := hψ.isInducing.isCompact_preimage' hC₀ hC₀r
  set O := S.chart ⁻¹' (bandZone b 1)ᶜ
  have hKO : Kc ⊆ O := fun q hq hz => by
    obtain ⟨i, ⟨t, s⟩, hs, e⟩ := mem_iUnion.1 hz
    exact S.notMem_shadow hx le_rfl hstr hs ⟨q, e.symm⟩ (e ▸ hq.1)
  obtain ⟨χ, hχ, hχ1, hχc, hχO⟩ := exists_contDiff_bump hKc
    (hZ.isOpen_compl.preimage hψ.continuous) hKO
  set N := interior {q : ℝ × ℝ | χ q = 1}
  have hKN : Kc ⊆ N := subset_interior_iff_mem_nhdsSet.2 hχ1
  set C₁ := (tsupport χ ∩ S.chart ⁻¹' L.shadow) \ N
  have hC₁ : IsCompact C₁ :=
    (hχc.inter_right (L.isCompact_shadow.isClosed.preimage hψ.continuous)).diff isOpen_interior
  have hev₁ : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ q ∈ C₁, |a * χ q| < |q.2| :=
    IsCompact.eventually_forall_of_forall_eventually hC₁ fun q hq =>
      ((continuous_fst.mul (hχ.continuous.comp continuous_snd)).abs).continuousAt.eventually_lt
        ((continuous_snd.comp continuous_snd).abs).continuousAt (by
          simp only [Pi.mul_apply, zero_mul, abs_zero, comp_apply, abs_pos]
          intro h0
          exact hq.2 (hKN ⟨hq.1.2, q, ⟨mem_univ _, h0⟩, rfl⟩))
  let X : ℝ → ℝ × ℝ → ℝ × ℝ := fun a q => (0, a * χ q)
  have hX : ContDiff ℝ ∞ (uncurry X) :=
    contDiff_const.prodMk (contDiff_fst.mul (hχ.comp contDiff_snd))
  have hev₂ : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ q, ‖fderiv ℝ (X a) q‖₊ ≤ 1 / 2 :=
    eventually_nnnorm_fderiv_le hX (funext fun q => by simp [X]) hχc
      (fun a q hq => by simp [X, image_eq_zero_of_notMem_tsupport hq]) (by norm_num)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hev₁.and hev₂)
  let f : Fin L.numComponents → ℝ → ℝ := fun i u => (S.coord L i u).2
  let T : Fin L.numComponents → Set ℝ := fun i => {u | (L.curve i u).1 ∈ S.chart '' N}
  have hcoord : ∀ i u q, (L.curve i u).1 = S.chart q → S.coord L i u = q := fun i u q h => by
    simp only [Seam.coord, h, leftInverse_invFun hψ.injective q]
  have hnull := volume_iUnion_critical_eq_zero (f := f) (s := T) fun i u ⟨q, _, hq⟩ =>
    (contDiff_snd.contDiffAt.comp u (S.contDiffAt_coord hq.symm)).differentiableAt (by simp)
  obtain ⟨c, hc, hcn⟩ : ∃ c ∈ Metric.ball (0 : ℝ) r,
      c ∉ ⋃ i, f i '' {u ∈ T i | deriv (f i) u = 0} := by
    by_contra! h
    exact (Metric.measure_ball_pos MeasureTheory.volume (0 : ℝ) hr).ne'
      (MeasureTheory.measure_mono_null h hnull)
  let σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ∀ s, dist (σ s * -c) 0 < r := fun s => by
    rw [dist_zero_right, norm_mul, norm_neg, Real.norm_of_nonneg (Real.smoothTransition.nonneg s)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one s)).trans_lt
      (by simpa using hc)
  let G : ℝ → ℝ × ℝ → ℝ × ℝ := fun s q => q + X (σ s * -c) q
  have hG : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => G p.1 p.2 :=
    contDiff_snd.add (hX.comp (((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      contDiff_const).prodMk contDiff_snd))
  have hXd : ∀ a, Differentiable ℝ (X a) := fun a =>
    ((hX.comp (contDiff_prodMk_right a)).differentiable (by simp) :)
  have hGi : ∀ s, Injective (G s) := fun s p q e => by
    have hl := (lipschitzWith_of_nnnorm_fderiv_le (hXd (σ s * -c))
      (hball (hσ s)).2).dist_le_mul p q
    have e' : X (σ s * -c) p - X (σ s * -c) q = q - p := by
      have e₁ : p + X (σ s * -c) p = q + X (σ s * -c) q := e
      rw [sub_eq_sub_iff_add_eq_add, add_comm _ p, e₁]
    rw [dist_eq_norm, dist_eq_norm, e', norm_sub_rev q p] at hl
    norm_num at hl
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (by linarith) (norm_nonneg _)))
  have hGd : ∀ s q, Injective (fderiv ℝ (G s) q) := fun s q => by
    set Z := fderiv ℝ (X (σ s * -c)) q
    have hfd : fderiv ℝ (G s) q = ContinuousLinearMap.id ℝ (ℝ × ℝ) + Z :=
      ((hasFDerivAt_id q).add (hXd _ q).hasFDerivAt).fderiv
    refine (injective_iff_map_eq_zero _).2 fun v hv => norm_eq_zero.1 ?_
    rw [hfd, add_apply, ContinuousLinearMap.id_apply,
      add_eq_zero_iff_eq_neg] at hv
    have h2 : ‖Z v‖ ≤ 1 / 2 * ‖v‖ := (Z.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (hball (hσ s)).2 q) (norm_nonneg v))
    have h3 : ‖v‖ = ‖Z v‖ := by rw [congrArg norm hv, norm_neg]
    linarith [norm_nonneg v]
  have hG0 : ∀ s q, q ∉ tsupport χ → G s q = q := fun s q hq => by
    simp [G, X, image_eq_zero_of_notMem_tsupport hq]
  have hout : ∀ {s y}, y ∉ S.chart '' tsupport χ → extendById S.chart (G s) y = y :=
    fun {s y} hy => extendById_of_notMem hψ hG0 hy
  have hbij := S.bijective_mfderiv
  refine ⟨fun s => extendById S.chart (G s),
    contMDiff_extendById S.contMDiff hψ hbij hG hχc hG0,
    injective_extendById hψ hG0 hGi,
    injective_mfderiv_extendById S.contMDiff hψ hbij hG hχc hG0 hGd, fun y => ?_,
    fun y hy => hout ?_, ?_⟩
  · by_cases hy : y ∈ range S.chart
    · obtain ⟨q, rfl⟩ := hy
      simp [extendById_apply hψ.injective, G, X, σ, Real.smoothTransition.zero, Prod.mk_zero_zero]
    · exact extend_apply' _ _ _ hy
  · rintro ⟨q, hq, rfl⟩
    exact hy.elim (hχO hq) fun h => h (mem_range_self q)
  intro L' e he j t X₁ hjt
  replace he : ∀ i t, (L'.curve (e i) t).1 = extendById S.chart (G 1) (L.curve i t).1 := he
  obtain ⟨i, rfl⟩ := e.surjective j
  obtain ⟨q, hq⟩ : ∃ q, S.chart q = (L.curve i t).1 := by
    by_contra h
    rw [he, hout fun ⟨q, _, hq⟩ => h ⟨q, hq⟩] at hjt
    exact h ⟨_, hjt.symm⟩
  have hG1 : G 1 q = (X₁, 0) := hψ.injective (by
    rw [← hjt, he, ← hq, extendById_apply hψ.injective])
  have hq2 : q.2 + -c * χ q = 0 := by
    have := congrArg Prod.snd hG1
    simpa [G, X, σ, Real.smoothTransition.one] using this
  have hqN : q ∈ N := by
    by_contra hqN
    have hqL : S.chart q ∈ L.shadow := hq.symm ▸ FramedLink.mem_shadow.2 ⟨i, t, rfl⟩
    by_cases hqs : q ∈ tsupport χ
    · have := (hball (show dist (-c) 0 < r by simpa using hc)).1 q ⟨⟨hqs, hqL⟩, hqN⟩
      rw [show -c * χ q = -q.2 by linarith, abs_neg] at this
      exact lt_irrefl _ this
    · rw [image_eq_zero_of_notMem_tsupport hqs, mul_zero, add_zero] at hq2
      exact hqN (hKN ⟨hqL, q, ⟨mem_univ _, hq2⟩, rfl⟩)
  have hχq : χ q = 1 := interior_subset (s := {q : ℝ × ℝ | χ q = 1}) hqN
  rw [S.linearIndependent_iff hjt]
  have hev : (fun u => (S.coord L' (e i) u).2) =ᶠ[𝓝 t] fun u => f i u + -c := by
    filter_upwards [(L.contMDiff_curve_fst i).continuous.continuousAt.eventually_mem
      ((hψ.isOpenMap N isOpen_interior).mem_nhds ⟨q, hqN, hq⟩)] with u hu
    obtain ⟨p, hp, hpu⟩ := hu
    have hu' : (L'.curve (e i) u).1 = S.chart (G 1 p) := by
      rw [he, ← hpu, extendById_apply hψ.injective]
    have hp1 : χ p = 1 := interior_subset (s := {q : ℝ × ℝ | χ q = 1}) hp
    simp only [f]
    rw [hcoord i u p hpu.symm]
    simp only [Seam.coord, hu', leftInverse_invFun hψ.injective (G 1 p)]
    simp [G, X, σ, Real.smoothTransition.one, hp1]
  rw [hev.deriv_eq, deriv_add_const]
  intro hd
  refine hcn (mem_iUnion.2 ⟨i, t, ⟨⟨q, hqN, hq⟩, hd⟩, ?_⟩)
  simp only [f, hcoord i t q hq.symm]
  rw [hχq] at hq2
  linarith

omit [I.Boundaryless] [FiniteDimensional ℝ E] [T2Space F] in
/-- Transversality to every seam. -/
lemma isSeamTransverse_iff : IsSeamTransverse S L ↔ ∀ k, IsTransversalSeam (S k) L := Iff.rfl

omit [I.Boundaryless] in
/-- **Transversality to seams.** A flat diagram with straight strands near the curves is isotopic to
one with the same strands that crosses all seams transversally. -/
theorem exists_isSeamTransverse (hb : ∀ i, IsAnnularBand I (b i))
    (hcore : ∀ i t, b i (t, 0) = P.component i t) (hS : IsSeamFamily S)
    (hx : ∀ i j, |x i j| < 1 / 8) (hL : L.IsTransverseFlat P)
    (hstr : ∀ i, L.IsStraightAt (b i) (x i)) :
    ∃ L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval),
      L.IsIsotopic L' ∧ L'.IsTransverseFlat P ∧ (∀ i, L'.IsStraightAt (b i) (x i)) ∧
      crossingNumbers P L' = crossingNumbers P L ∧ IsSeamTransverse S L' := by
  suffices h : ∀ J : Finset (Fin K), ∃ L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval),
      L.IsIsotopic L' ∧ L'.IsTransverseFlat P ∧ (∀ i, L'.IsStraightAt (b i) (x i)) ∧
      crossingNumbers P L' = crossingNumbers P L ∧ ∀ k ∈ J, IsTransversalSeam (S k) L' by
    obtain ⟨L', h1, h2, h3, h4, h5⟩ := h Finset.univ
    exact ⟨L', h1, h2, h3, h4, fun k => h5 k (Finset.mem_univ k)⟩
  intro J
  induction J using Finset.induction with
  | empty => exact ⟨L, .refl L, hL, hstr, rfl, by simp⟩
  | insert k J hk ih =>
    obtain ⟨L₁, hiso₁, hL₁, hstr₁, hn₁, hJ₁⟩ := ih
    obtain ⟨Φ, hΦ, hinj, himm, h0, hfix, htr⟩ := (S k).exists_motion hb hx hstr₁
    obtain ⟨L₂, e, hiso₂, hflat, he, hsh⟩ := hL₁.1.exists_moved hΦ hinj himm h0
    have hΦ1 : ContMDiff I I ∞ (Φ 1) := hΦ.comp (contMDiff_const.prodMk contMDiff_id)
    obtain ⟨h2, h3, h4⟩ := straight_of_fst_eq hcore hL₁ hstr₁ hΦ1 (hinj 1) (himm 1) hflat he hsh
      fun z hz => hfix z (.inl hz)
    refine ⟨L₂, .trans _ _ _ hiso₁ hiso₂, h2, h3, h4.trans hn₁, fun l hl => ?_⟩
    rcases eq_or_ne l k with rfl | hlk
    · exact htr L₂ e he
    have hax : ∀ y ∈ (S l).axis, Φ 1 y = y := fun y hy => hfix y (.inr fun h =>
      disjoint_left.1 (hS.disjoint_range hlk) (image_subset_range _ _ hy) h)
    exact (hJ₁ l ((Finset.mem_insert.1 hl).resolve_left hlk)).of_fst_eq hΦ1 (hinj 1) (himm 1) he
      (fun y hy => by rw [hax y hy]; exact hy) fun y hy => ⟨y, hy, hax y hy⟩

omit [I.Boundaryless] [FiniteDimensional ℝ E] [T2Space F] in
/-- A shadow transversal to the seams meets each axis finitely often. -/
theorem IsSeamTransverse.finite_shadow_inter_axis (hT : IsSeamTransverse S L)
    (hx : ∀ i j, |x i j| < 1 / 8) (hδ : 0 ≤ δ)
    (hstr : ∀ i t s, |s| ≤ δ → (b i (t, s) ∈ L.shadow ↔ ∃ j, ∃ n : ℤ, t = x i j + n)) (k : Fin K) :
    (L.shadow ∩ (S k).axis).Finite :=
  (isSeamTransverse_iff.1 hT k).finite hx hδ hstr

/-- An increasing motion of the line that fixes `0` and everything outside `(-2, 2)` and carries
`δ` and `-δ` to `1` and `-1`. -/
lemma exists_unit_stretch (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ s, 0 < deriv h s) ∧ (∀ s, s ∉ Ioo (-2 : ℝ) 2 → h s = s) ∧
      h 0 = 0 ∧ h δ = 1 ∧ h (-δ) = -1 := by
  obtain ⟨u, hu, hu', hufix, huδ⟩ := exists_move_point (p := 0) (q := 2) (x := δ) (y := 1)
    ⟨hδ0, by linarith⟩ ⟨one_pos, by norm_num⟩
  obtain ⟨v, hv, hv', hvfix, hvδ⟩ := exists_move_point (p := -2) (q := 0) (x := -δ) (y := -1)
    ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩
  refine ⟨u ∘ v, hu.comp hv, fun s => ?_, fun s hs => ?_, ?_, ?_, ?_⟩
  · rw [deriv_comp s (hu.differentiable (by simp) _) (hv.differentiable (by simp) _)]
    exact mul_pos (hu' _) (hv' _)
  · show u (v s) = s
    rw [hvfix s fun h => hs ⟨h.1, h.2.trans (by norm_num)⟩,
      hufix s fun h => hs ⟨(by norm_num : (-2 : ℝ) < 0).trans h.1, h.2⟩]
  · show u (v 0) = 0
    rw [hvfix 0 (by simp), hufix 0 (by simp)]
  · show u (v δ) = 1
    rw [hvfix δ fun h => by linarith [h.2], huδ]
  · show u (v (-δ)) = -1
    rw [hvδ, hufix _ fun h => by linarith [h.1]]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- Stretching one band straightens the strands in its whole zone and keeps the axes. -/
lemma exists_bandStretch (hb : ∀ i, IsAnnularBand I (b i))
    (hcore : ∀ i t, b i (t, 0) = P.component i t)
    (hdisj : Pairwise fun i j => Disjoint (range (b i)) (range (b j))) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (i : Fin P.numComponents) :
    ∃ Φ : ℝ → F → F, ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × F => Φ p.1 p.2) ∧
      (∀ s, Injective (Φ s)) ∧ (∀ s y, Injective (mfderiv I I (Φ s) y)) ∧ (∀ y, Φ 0 y = y) ∧
      (∀ j t, Φ 1 (b j (t, 0)) = b j (t, 0)) ∧ (∀ j, j ≠ i → ∀ q, Φ 1 (b j q) = b j q) ∧
      (∀ t s, |s| ≤ 1 → ∃ s₀, |s₀| ≤ δ ∧ Φ 1 (b i (t, s₀)) = b i (t, s)) ∧
      ∀ T : Seam P b, MapsTo (Φ 1) T.axis T.axis ∧ T.axis ⊆ Φ 1 '' T.axis := by
  obtain ⟨h, hh, hh', hfix, h0, hδ, hδ'⟩ := exists_unit_stretch hδ0 hδ1
  have hmono := strictMono_of_deriv_pos hh'
  have h2 : h 2 = 2 := hfix 2 (by simp)
  have h2' : h (-2) = -2 := hfix (-2) (by simp)
  set σ : ℝ → ℝ := Real.smoothTransition
  have hσ0 : ∀ τ, 0 ≤ σ τ := Real.smoothTransition.nonneg
  have hσ1 : ∀ τ, σ τ ≤ 1 := Real.smoothTransition.le_one
  let φ : ℝ → ℝ → ℝ := fun τ s => (1 - σ τ) * s + σ τ * h s
  have hφd : ∀ τ s, HasDerivAt (φ τ) ((1 - σ τ) * 1 + σ τ * deriv h s) s := fun τ s =>
    ((hasDerivAt_id s).const_mul _).add
      (((hh.differentiable (by simp) s).hasDerivAt).const_mul _)
  have hφpos : ∀ τ s, 0 < (1 - σ τ) * 1 + σ τ * deriv h s := fun τ s => by
    rcases (hσ0 τ).eq_or_lt with e | e
    · rw [← e]; norm_num
    · nlinarith [mul_pos e (hh' s), hσ1 τ]
  let g : ℝ → ℝ × ℝ → ℝ × ℝ := fun τ q => (q.1, φ τ q.2)
  have hg : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => g p.1 p.2 := by
    have hs : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => σ p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact (contDiff_fst.comp contDiff_snd).prodMk
      (((contDiff_const.sub hs).mul (contDiff_snd.comp contDiff_snd)).add
        (hs.mul (hh.comp (contDiff_snd.comp contDiff_snd))))
  have hgd : ∀ τ q, Injective (fderiv ℝ (g τ) q) := fun τ q => by
    have hf : HasFDerivAt (g τ) ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (((1 - σ τ) * 1 + σ τ * deriv h q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
      hasFDerivAt_fst.prodMk ((hφd τ q.2).comp_hasFDerivAt q hasFDerivAt_snd)
    rw [hf.fderiv]
    intro v w e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact Prod.ext e1 (mul_left_cancel₀ (hφpos τ q.2).ne' (by simpa using e2))
  obtain ⟨Φ, hΦ, hinj, himm, hΦb, hout, hid⟩ := (hb i).exists_motion (g := g) hg
    (fun τ u v => by simp [g])
    (fun τ p q e => by
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      exact Prod.ext e1
        ((strictMono_of_deriv_pos fun s => (hφd τ s).deriv ▸ hφpos τ s).injective e2))
    hgd (a := 2) fun τ q hq => by
      have : h q.2 = q.2 := hfix _ fun hI => hq.not_ge (abs_lt.2 hI).le
      simp [g, φ, this, sub_mul]
  have h1 : ∀ t s, Φ 1 (b i (t, s)) = b i (t, h s) := fun t s => by
    rw [hΦb]
    simp [g, φ, σ, Real.smoothTransition.one]
  have hother : ∀ j, j ≠ i → ∀ q, Φ 1 (b j q) = b j q := fun j hj q => hout 1 _ fun hq =>
    disjoint_left.1 (hdisj hj) (mem_range_self q) (image_subset_range _ _ hq)
  have himage : ∀ {a c : ℝ}, a ≤ c → ∀ s ∈ Icc (h a) (h c), ∃ s₀ ∈ Icc a c, h s₀ = s :=
    fun hac s hs => intermediate_value_Icc hac hh.continuous.continuousOn hs
  refine ⟨Φ, hΦ, hinj, himm, hid 0 (funext fun q => by
    simp [g, φ, σ, Real.smoothTransition.zero]), fun j t => ?_, hother, fun t s hs => ?_,
    fun T => ?_⟩
  · rcases eq_or_ne j i with rfl | hj
    · rw [h1, h0]
    · exact hother j hj _
  · obtain ⟨s₀, hs₀, e⟩ := himage (show -δ ≤ δ by linarith) s
      (by rw [hδ, hδ']; exact abs_le.1 hs)
    exact ⟨s₀, abs_le.2 hs₀, by rw [h1, e]⟩
  have hsign : ∀ s, s ≠ 0 → 0 < s * h s := fun s hs => by
    rcases lt_or_gt_of_ne hs with hn | hn
    · exact mul_pos_of_neg_of_neg hn (h0 ▸ hmono hn)
    · exact mul_pos hn (h0 ▸ hmono hn)
  have hne : ∀ {t s}, b i (t, s) ∈ T.axis → s ≠ 0 := fun {t s} hy hs0 =>
    T.apply_zero_notMem hcore i t (hs0 ▸ image_subset_range _ _ hy)
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · by_cases hz : y ∈ b i '' {q | |q.2| ≤ 2}
    · obtain ⟨⟨t, s⟩, hs, rfl⟩ := hz
      have hs' := abs_le.1 (show |s| ≤ 2 from hs)
      rw [h1]
      refine T.axis_radial i t s (h s) hs (abs_le.2 ⟨?_, ?_⟩) (hsign s (hne hy)) hy
      · exact h2' ▸ hmono.monotone hs'.1
      · exact h2 ▸ hmono.monotone hs'.2
    · rwa [hout 1 y hz]
  · by_cases hz : y ∈ b i '' {q | |q.2| ≤ 2}
    · obtain ⟨⟨t, s⟩, hs, rfl⟩ := hz
      obtain ⟨s₀, hs₀, e⟩ := himage (show (-2 : ℝ) ≤ 2 by norm_num) s
        (by rw [h2, h2']; exact abs_le.1 hs)
      have hs0 : s₀ ≠ 0 := fun e0 => hne hy (by rw [← e, e0, h0])
      refine ⟨b i (t, s₀), T.axis_radial i t s s₀ hs (abs_le.2 hs₀) ?_ hy, by rw [h1, e]⟩
      rw [← e, mul_comm]
      exact hsign s₀ hs0
    · exact ⟨y, hy, hout 1 y hz⟩

/-- **Straightening.** A transversal diagram that is straight near the curves is isotopic to one
that is straight in the whole zones of the bands and meets the axes of the seams as often. -/
theorem IsSeamTransverse.exists_isStraightAt (hb : ∀ i, IsAnnularBand I (b i))
    (hcore : ∀ i t, b i (t, 0) = P.component i t)
    (hdisj : Pairwise fun i j => Disjoint (range (b i)) (range (b j)))
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hL : L.IsTransverseFlat P)
    (hstr : ∀ i t s, |s| ≤ δ → (b i (t, s) ∈ L.shadow ↔ ∃ j, ∃ n : ℤ, t = x i j + n))
    (hT : IsSeamTransverse S L) :
    ∃ L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval),
      L.IsIsotopic L' ∧ L'.IsTransverseFlat P ∧ (∀ i, L'.IsStraightAt (b i) (x i)) ∧
      crossingNumbers P L' = crossingNumbers P L ∧ IsSeamTransverse S L' ∧
      seamCrossings S L' = seamCrossings S L := by
  suffices h : ∀ J : Finset (Fin P.numComponents),
      ∃ L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval),
        L.IsIsotopic L' ∧ L'.IsTransverseFlat P ∧
        (∀ i t s, (|s| ≤ δ ∨ i ∈ J ∧ |s| ≤ 1) →
          (b i (t, s) ∈ L'.shadow ↔ ∃ j, ∃ n : ℤ, t = x i j + n)) ∧
        crossingNumbers P L' = crossingNumbers P L ∧ IsSeamTransverse S L' ∧
        seamCrossings S L' = seamCrossings S L by
    obtain ⟨L', h1, h2, h3, h4⟩ := h Finset.univ
    exact ⟨L', h1, h2, fun i t s hs => h3 i t s (.inr ⟨Finset.mem_univ i, hs⟩), h4⟩
  intro J
  induction J using Finset.induction with
  | empty =>
    exact ⟨L, .refl L, hL, fun i t s h => hstr i t s (h.resolve_right (by simp)), rfl, hT, rfl⟩
  | insert i J _ ih =>
    obtain ⟨L₁, hiso₁, hL₁, hstr₁, hn₁, hT₁, hc₁⟩ := ih
    obtain ⟨Φ, hΦ, hinj, himm, h0, hcoreFix, hother, hstretch, hax⟩ :=
      exists_bandStretch hb hcore hdisj hδ0 hδ1 i
    obtain ⟨L₂, e, hiso₂, hflat, he, hsh⟩ := hL₁.1.exists_moved hΦ hinj himm h0
    have hΦ1 : ContMDiff I I ∞ (Φ 1) := hΦ.comp (contMDiff_const.prodMk contMDiff_id)
    have hcurve : ∀ j t, Φ 1 (P.component j t) = P.component j t := fun j t => by
      rw [← hcore, hcoreFix]
    refine ⟨L₂, .trans _ _ _ hiso₁ hiso₂, ⟨hflat, fun j => (hL₁.2 j).of_fst_eq hΦ1 (hinj 1)
      (himm 1) he (hcurve j)⟩, fun j t s hs => ?_, ?_, fun k => ?_, ?_⟩
    · rw [hsh]
      rcases eq_or_ne j i with rfl | hj
      · have hs1 : |s| ≤ 1 := hs.elim (fun h => h.trans hδ1) And.right
        obtain ⟨s₀, hs₀, e₀⟩ := hstretch t s hs1
        rw [← e₀, (hinj 1).mem_set_image]
        exact hstr₁ j t s₀ (.inl hs₀)
      · rw [← hother j hj (t, s), (hinj 1).mem_set_image]
        exact hstr₁ j t s (hs.imp_right fun h => ⟨(Finset.mem_insert.1 h.1).resolve_left hj, h.2⟩)
    · rw [← hn₁]
      funext j
      rw [crossingNumbers, crossingNumbers, hsh]
      exact congrArg ncard (image_inter_eq_of_fixed (hinj 1) fun z ⟨t, ht⟩ => ht ▸ hcurve j t)
    · exact (isSeamTransverse_iff.1 hT₁ k).of_fst_eq hΦ1 (hinj 1) (himm 1) he (hax (S k)).1
        (hax (S k)).2
    · rw [← hc₁, seamCrossings, seamCrossings]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← ncard_image_of_injective (L₁.shadow ∩ (S k).axis) (hinj 1), image_inter (hinj 1), hsh]
      congr 1
      exact congrArg _ (Subset.antisymm (hax (S k)).2 (hax (S k)).1.image_subset)

end Canon

end
