import Canon.Other.Proofs.Lemmas.Skein.Slide.TurnValue
import Canon.Other.Proofs.Lemmas.Skein.Tubular.CopiesOfCopies
import Canon.Other.Proofs.Lemmas.Skein.Tubular.Extension
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Basic

/-!
# Several components with turned framings

When every component of a link makes full turns of its framing, threading colours multiplies by
the twists of the colours to the numbers of turns, so threading a sum of colours is threading the
sum with the twisted weights along the link without turns. The circles over points of the discs of
positive tubes, framed by a turning vector of the disc, are of this kind.

## Main results

* `Canon.SkeinModule.threadEach_sum_of_turns`
* `Canon.SkeinModule.threadEach_sum_turnedCircles`
-/

noncomputable section

open Module Set Function Polynomial
open Canon.Skein (IsNormalField IsAngle rotatedLink rotatedPoint triple modelVec)
open scoped Manifold ContDiff

namespace Canon.SkeinModule

section Turns

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M} {R : Type*} [CommRing R] {A : Rˣ}

/-- Colours on components that make turns gain the twists, whatever is on the others. -/
theorem threadEach_colour_of_turns (hE : finrank ℝ E = 3) {L L' : FramedLink I M}
    (e : Fin L.numComponents ≃ Fin L'.numComponents) {s : Finset (Fin L.numComponents)}
    {u : Fin L.numComponents → ℝ → TangentBundle I M} (hu : ∀ i ∈ s, IsNormalField L i (u i))
    (hpos : ∀ i ∈ s, ∀ t, IsPositiveFrame (o.orient (L.band i t).proj)
      (triple hE (curveVelocity I (fun s => (L.band i s).proj) t : E) ((L.band i t).2 : E)
        ((u i t).2 : E)))
    {θ : Fin L.numComponents → ℝ → ℝ} {k : Fin L.numComponents → ℤ}
    (hθ : ∀ i ∈ s, IsAngle (θ i) (k i))
    (hb : ∀ i ∈ s, ∀ t, L'.band (e i) t = rotatedPoint (L.band i t) (u i t) (θ i t))
    (hb' : ∀ i ∉ s, ∀ t, L'.band (e i) t = L.band i t)
    {m : Fin L.numComponents → ℤ} {P : Fin L.numComponents → R[X]}
    (hP : ∀ i ∈ s, P i = Chebyshev.S R (m i)) :
    threadEach o A L' (P ∘ e.symm) =
      (∏ i ∈ s, (((((-1 : Rˣ) ^ m i) * A ^ (m i * m i + 2 * m i)) ^ k i : Rˣ) : R)) •
        threadEach o A L P := by
  classical
  let g : Fin L.numComponents → ℝ → TangentBundle I M := fun i t =>
    rotatedPoint (L.band i t) (u i t) (θ i t)
  have key : ∀ s' ⊆ s, IsFramedLinkBand (s'.piecewise g L.band) ∧
      ∀ h : IsFramedLinkBand (s'.piecewise g L.band),
        threadEach o A ⟨L.numComponents, _, h⟩ P =
          (∏ i ∈ s', (((((-1 : Rˣ) ^ m i) * A ^ (m i * m i + 2 * m i)) ^ k i : Rˣ) : R)) •
            threadEach o A L P := by
    intro s'
    induction s' using Finset.induction_on with
    | empty =>
      refine fun _ => ⟨by simpa using L.isFramedLinkBand, fun h => ?_⟩
      simp only [Finset.prod_empty, one_smul]
      rfl
    | @insert i s' his ih =>
      intro hsub
      obtain ⟨hi, hs'⟩ := Finset.insert_subset_iff.1 hsub
      obtain ⟨h, ht⟩ := ih hs'
      have hbi : s'.piecewise g L.band i = L.band i := Finset.piecewise_eq_of_notMem _ _ _ his
      let Ls : FramedLink I M := ⟨L.numComponents, _, h⟩
      have hbs : Ls.band i = L.band i := hbi
      have hu' : IsNormalField Ls i (u i) :=
        ⟨(hu i hi).smooth, (hu i hi).periodic, fun t => ((hu i hi).proj t).trans (by rw [hbs]),
          fun t => by rw [hbs]; exact (hu i hi).independent t⟩
      have hband : (insert i s').piecewise g L.band =
          update Ls.band i (fun t => rotatedPoint (Ls.band i t) (u i t) (θ i t)) := by
        rw [Finset.piecewise_insert, hbs]
      rw [hband]
      refine ⟨(rotatedLink hu' (hθ i hi)).isFramedLinkBand, fun h' => ?_⟩
      have h2 := threadEach_rotatedLink (o := o) (A := A) hE hu'
        (fun t => by rw [hbs]; exact hpos i hi t) (hθ i hi) P (hP i hi)
      rw [ht h, smul_smul] at h2
      rw [Finset.prod_insert his]
      exact h2
  obtain ⟨h, ht⟩ := key s Finset.Subset.rfl
  refine (threadEach_of_band_eq (o := o) (A := A) (K := ⟨L.numComponents, _, h⟩) (K' := L') e
    (fun _ => false) (fun i t => ?_) P).trans (ht h)
  show L'.band (e i) t = s.piecewise g L.band i t
  by_cases hi : i ∈ s
  · rw [Finset.piecewise_eq_of_mem _ _ _ hi, hb i hi]
  · rw [Finset.piecewise_eq_of_notMem _ _ _ hi, hb' i hi]

/-- A sum of colours on components that make turns is the sum with the twisted weights, whatever
is on the others. -/
theorem threadEach_sum_of_turns (hE : finrank ℝ E = 3) {L L' : FramedLink I M}
    (e : Fin L.numComponents ≃ Fin L'.numComponents) {s : Finset (Fin L.numComponents)}
    {u : Fin L.numComponents → ℝ → TangentBundle I M} (hu : ∀ i ∈ s, IsNormalField L i (u i))
    (hpos : ∀ i ∈ s, ∀ t, IsPositiveFrame (o.orient (L.band i t).proj)
      (triple hE (curveVelocity I (fun s => (L.band i s).proj) t : E) ((L.band i t).2 : E)
        ((u i t).2 : E)))
    {θ : Fin L.numComponents → ℝ → ℝ} {k : Fin L.numComponents → ℤ}
    (hθ : ∀ i ∈ s, IsAngle (θ i) (k i))
    (hb : ∀ i ∈ s, ∀ t, L'.band (e i) t = rotatedPoint (L.band i t) (u i t) (θ i t))
    (hb' : ∀ i ∉ s, ∀ t, L'.band (e i) t = L.band i t)
    {ι : Type*} [Fintype ι] (w : ι → R) (m : ι → ℕ) (P : Fin L.numComponents → R[X]) :
    threadEach o A L'
        ((fun i => if i ∈ s then ∑ a, w a • Chebyshev.S R (m a : ℤ) else P i) ∘ e.symm) =
      threadEach o A L fun i => if i ∈ s then ∑ a,
        (w a * (((((-1 : Rˣ) ^ (m a : ℤ)) * A ^ ((m a : ℤ) * m a + 2 * m a)) ^ k i : Rˣ) : R)) •
          Chebyshev.S R (m a : ℤ) else P i := by
  classical
  let μ : Fin L.numComponents → Option ι → R := fun i a => a.elim 1 fun a =>
    (((((-1 : Rˣ) ^ (m a : ℤ)) * A ^ ((m a : ℤ) * m a + 2 * m a)) ^ k i : Rˣ) : R)
  let wc : Fin L.numComponents → Option ι → R := fun i a =>
    if i ∈ s then a.elim 0 w else a.elim 1 fun _ => 0
  let Q : Fin L.numComponents → Option ι → R[X] := fun i a =>
    a.elim (P i) fun a => Chebyshev.S R (m a : ℤ)
  have hl : ((fun i => if i ∈ s then ∑ a, w a • Chebyshev.S R (m a : ℤ) else P i) ∘ e.symm) =
      fun c => ∑ a, wc (e.symm c) a • Q (e.symm c) a := funext fun c => by
    by_cases hc : e.symm c ∈ s <;> simp [wc, Q, hc, Fintype.sum_option]
  have hr : (fun i => if i ∈ s then ∑ a,
        (w a * (((((-1 : Rˣ) ^ (m a : ℤ)) * A ^ ((m a : ℤ) * m a + 2 * m a)) ^ k i : Rˣ) : R)) •
          Chebyshev.S R (m a : ℤ) else P i) =
      fun i => ∑ a, (wc i a * if i ∈ s then μ i a else 1) • Q i a := funext fun i => by
    by_cases hi : i ∈ s <;> simp [wc, Q, μ, hi, Fintype.sum_option]
  rw [hl, hr, threadEach_sum, threadEach_sum]
  refine (Fintype.sum_equiv (e.arrowCongr (Equiv.refl (Option ι))) _ _ fun g => ?_).symm
  show _ = (∏ c, wc (e.symm c) (g (e.symm c))) •
    threadEach o A L' fun c => Q (e.symm c) (g (e.symm c))
  rw [Equiv.prod_comp e.symm fun i => wc i (g i), Finset.prod_mul_distrib]
  by_cases h0 : ∀ i ∈ s, (g i).isSome
  · have h := threadEach_colour_of_turns (o := o) (A := A) hE e hu hpos hθ hb hb'
      (m := fun i => (((g i).map m).getD 0 : ℤ)) (P := fun i => Q i (g i)) fun i hi => by
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (h0 i hi)
        simp [Q, ha]
    rw [show (fun c => Q (e.symm c) (g (e.symm c))) = (fun i => Q i (g i)) ∘ e.symm from rfl, h,
      ← smul_smul, Finset.prod_ite_mem, Finset.univ_inter]
    congr 2
    refine Finset.prod_congr rfl fun i hi => ?_
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (h0 i hi)
    simp [μ, ha]
  · push Not at h0
    obtain ⟨i, hi, hn⟩ := h0
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by
      simp [wc, hi, Option.not_isSome_iff_eq_none.1 (by simpa using hn)]),
      zero_mul, zero_smul, zero_smul]

end Turns

/-- Beside any threaded link, the circles over points of the discs of positive tubes, framed by
turning unit vectors of the discs and threaded with a sum of colours, are the circles with the
constant vertical framing threaded with the twisted sums. -/
theorem threadEach_sum_turnedCircles {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : ManifoldOrientation (𝓡 3) M} {R : Type*} [CommRing R] {A : Rˣ} {n : ℕ}
    {T : Fin n → ℝ × ℂ → M} (hT : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T i))
    (hper : ∀ i t z, T i (t + 1, z) = T i (t, z))
    (hpos : ∀ i q, PreservesOrientationAt SolidTorus.coverManifoldOrientation o (T i) q)
    (c : Fin n → ℂ) (k : Fin n → ℤ) {K L L' : FramedLink (𝓡 3) M}
    (hd : Disjoint K.image L.image) (hd' : Disjoint K.image L'.image)
    (eL : Fin n ≃ Fin L.numComponents) (eL' : Fin n ≃ Fin L'.numComponents)
    (hL : ∀ i t, L.band (eL i) t =
      tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) ⟨(t, c i), ((0 : ℝ), Complex.I)⟩)
    (hL' : ∀ i t, L'.band (eL' i) t =
      tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) ⟨(t, c i), ((0 : ℝ), unitPoint (k i * t))⟩)
    {ι : Type*} [Fintype ι] (w : ι → R) (m : ι → ℕ) (P : Fin K.numComponents → R[X]) :
    threadEach o A (K.union L' hd') (Fin.append P fun _ => ∑ a, w a • Chebyshev.S R (m a : ℤ)) =
      threadEach o A (K.union L hd) (Fin.append P fun i => ∑ a,
        (w a * (((((-1 : Rˣ) ^ (m a : ℤ)) * A ^ ((m a : ℤ) * m a + 2 * m a)) ^ k (eL.symm i) :
          Rˣ) : R)) • Chebyshev.S R (m a : ℤ)) := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  let u : Fin L.numComponents → ℝ → TangentBundle (𝓡 3) M := fun i t =>
    tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T (eL.symm i)) ⟨(t, c (eL.symm i)), ((0 : ℝ), (-1 : ℂ))⟩
  have hbi : ∀ i t, L.band i t = tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T (eL.symm i))
      ⟨(t, c (eL.symm i)), ((0 : ℝ), Complex.I)⟩ := fun i t => by
    conv_lhs => rw [← eL.apply_symm_apply i]
    exact hL _ _
  have hvel : ∀ i t, curveVelocity (𝓡 3) (fun s => (L.band i s).proj) t =
      differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T (eL.symm i)) (t, c (eL.symm i)) ((1 : ℝ), (0 : ℂ)) :=
    fun i t => by
    have hc : (fun s => (L.band i s).proj) = T (eL.symm i) ∘ fun s : ℝ => (s, c (eL.symm i)) :=
      funext fun s => by rw [hbi]; rfl
    have hl : HasFDerivAt (fun s : ℝ => (s, c (eL.symm i)))
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℂ)) t :=
      (hasFDerivAt_id t).prodMk (hasFDerivAt_const _ _)
    have h := (((hT (eL.symm i)).contMDiff.mdifferentiableAt (by simp)
      (x := (t, c (eL.symm i)))).hasMFDerivAt).comp t hl.hasMFDerivAt
    rw [hc]
    refine (DFunLike.congr_fun h.mfderiv (1 : ℝ)).trans ?_
    rfl
  have hframe : ∀ i t, IsPositiveFrame (o.orient (L.band i t).proj)
      (triple hE (curveVelocity (𝓡 3) (fun s => (L.band i s).proj) t : EuclideanSpace ℝ (Fin 3))
        ((L.band i t).2 : EuclideanSpace ℝ (Fin 3)) ((u i t).2 : EuclideanSpace ℝ (Fin 3))) :=
    fun i t => by
    rw [hvel, hbi]
    refine Skein.isPositiveFrame_triple_map (hE' := SolidTorus.finrank_cover)
      (hpos (eL.symm i) (t, c (eL.symm i))) ?_
    show IsPositiveFrame SolidTorus.coverOrientation (triple SolidTorus.finrank_cover
      ((1 : ℝ), (0 : ℂ)) ((0 : ℝ), Complex.I) ((0 : ℝ), (-1 : ℂ)))
    rw [SolidTorus.coverOrientation, Basis.isPositiveFrame_orientation, Basis.det_reindex,
      Basis.det_apply, Matrix.det_fin_three]
    simp [Basis.toMatrix_apply, SolidTorus.coverBasis, triple]
  have hu : ∀ i, IsNormalField L i (u i) := fun i => by
    refine ⟨?_, fun t => ?_, fun t => by rw [hbi]; rfl, fun t => ?_⟩
    · have hg : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℂ).tangent ∞ fun t : ℝ =>
          (⟨(t, c (eL.symm i)), ((0 : ℝ), (-1 : ℂ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)) :=
        fun t => by
        rw [Bundle.contMDiffAt_totalSpace]
        refine ⟨(contDiff_id.prodMk contDiff_const).contMDiff t, ?_⟩
        simp only [trivializationAt_model_space_apply]
        exact contMDiffAt_const
      exact ((hT (eL.symm i)).contMDiff.contMDiff_tangentMap (m := ∞) le_rfl).comp hg
    · show tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T (eL.symm i)) _ = _
      let sh : ℝ × ℂ → ℝ × ℂ := fun z => (z.1 + 1, z.2)
      have hsh : HasFDerivAt sh (ContinuousLinearMap.id ℝ (ℝ × ℂ)) (t, c (eL.symm i)) :=
        ((hasFDerivAt_fst.add_const 1).prodMk hasFDerivAt_snd).congr_fderiv (by ext v <;> simp)
      have h := (((hT (eL.symm i)).contMDiff.mdifferentiableAt (by simp)
        (x := sh (t, c (eL.symm i)))).hasMFDerivAt).comp (t, c (eL.symm i)) hsh.hasMFDerivAt
      have he : T (eL.symm i) ∘ sh = T (eL.symm i) := funext fun z => hper _ z.1 z.2
      rw [he] at h
      refine Bundle.TotalSpace.ext (hper _ _ _) (heq_of_eq ?_)
      exact (DFunLike.congr_fun h.mfderiv ((0 : ℝ), (-1 : ℂ))).symm
    · obtain ⟨f, -, -, hf⟩ := hframe i t
      classical
      refine (Skein.linearIndependent_triple_iff hE).1
        (Decidable.by_contra fun hdep => hf.ne' ?_)
      exact f.map_linearDependent _ hdep
  let θ : Fin L.numComponents → ℝ → ℝ := fun i t =>
    2 * Real.pi * (k (eL.symm i) : ℝ) * t - Real.pi / 2
  have hθ : ∀ i, IsAngle (θ i) (k (eL.symm i)) := fun i =>
    ⟨(contDiff_const.mul contDiff_id).sub contDiff_const, fun t => by simp only [θ]; ring⟩
  classical
  let e : Fin (K.numComponents + L.numComponents) ≃ Fin (K.numComponents + L'.numComponents) :=
    finSumFinEquiv.symm.trans (((Equiv.refl _).sumCongr (eL.symm.trans eL')).trans finSumFinEquiv)
  let s : Finset (Fin (K.union L hd).numComponents) :=
    Finset.univ.filter fun i : Fin (K.numComponents + L.numComponents) => K.numComponents ≤ i
  have hs : ∀ i : Fin (K.numComponents + L.numComponents), i ∈ s → ∃ j, i = Fin.natAdd _ j :=
    fun i hi => by
    induction i using Fin.addCases with
    | left i => exact absurd (Finset.mem_filter.1 hi).2 (not_le.2 i.2)
    | right i => exact ⟨i, rfl⟩
  have hl : ∀ i, (Fin.castAdd _ i : Fin (K.numComponents + L.numComponents)) ∉ s := fun i hi =>
    absurd (Finset.mem_filter.1 hi).2 (not_le.2 i.2)
  have hr : ∀ i, (Fin.natAdd _ i : Fin (K.numComponents + L.numComponents)) ∈ s := fun i =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.le_add_right _ _⟩
  have hband : ∀ j, (K.union L hd).band (Fin.natAdd _ j) = L.band j := fun j =>
    Fin.append_right K.band L.band j
  have H := threadEach_sum_of_turns (o := o) (A := A) hE (L := K.union L hd)
    (L' := K.union L' hd') e (s := s)
    (u := Fin.append (fun i => K.band i) u) (θ := Fin.append (fun _ _ => 0) θ)
    (k := Fin.append (fun _ => 0) fun i => k (eL.symm i))
    (fun i hi => by
      obtain ⟨j, rfl⟩ := hs i hi
      rw [Fin.append_right]
      exact ⟨(hu j).smooth, (hu j).periodic, fun t => by rw [hband]; exact (hu j).proj t,
        fun t => by rw [hband]; exact (hu j).independent t⟩)
    (fun i hi t => by
      obtain ⟨j, rfl⟩ := hs i hi
      rw [Fin.append_right, hband]
      exact hframe j t)
    (fun i hi => by
      obtain ⟨j, rfl⟩ := hs i hi
      rw [Fin.append_right, Fin.append_right]
      exact hθ j)
    (fun i hi t => ?_) (fun i hi t => ?_) w m (Fin.append P fun _ => 0)
  · refine Eq.trans ?_ (H.trans ?_) <;> refine congrArg (threadEach o A _) (funext fun i => ?_)
    · induction i using Fin.addCases with
      | left i =>
        have he : e.symm (Fin.castAdd _ i) = Fin.castAdd _ i := by simp [e]
        refine (Fin.append_left P (fun _ => ∑ a, w a • Chebyshev.S R (m a : ℤ)) i).trans ?_
        refine Eq.trans ?_ (congrArg (fun z => if z ∈ s then ∑ a, w a • Chebyshev.S R (m a : ℤ)
          else Fin.append P (fun _ => 0) z) he).symm
        exact ((if_neg (hl i)).trans (Fin.append_left _ _ i)).symm
      | right i =>
        have he : e.symm (Fin.natAdd _ i) = Fin.natAdd _ (eL (eL'.symm i)) := by simp [e]
        refine (Fin.append_right P (fun _ => ∑ a, w a • Chebyshev.S R (m a : ℤ)) i).trans ?_
        refine Eq.trans ?_ (congrArg (fun z => if z ∈ s then ∑ a, w a • Chebyshev.S R (m a : ℤ)
          else Fin.append P (fun _ => 0) z) he).symm
        exact (if_pos (hr _)).symm
    · induction i using Fin.addCases with
      | left i =>
        exact ((if_neg (hl i)).trans (Fin.append_left _ _ i)).trans (Fin.append_left _ _ i).symm
      | right i =>
        refine (if_pos (hr i)).trans ?_
        simp
  rotate_left
  · induction i using Fin.addCases with
    | right i => exact absurd (hr i) hi
    | left i =>
      have he : e (Fin.castAdd _ i) = Fin.castAdd _ i := by simp [e]
      exact (congrFun ((congrArg _ he).trans (Fin.append_left K.band L'.band i)) t).trans
        (congrFun (Fin.append_left K.band L.band i).symm t)
  obtain ⟨i, rfl⟩ := hs i hi
  rw [Fin.append_right, Fin.append_right, hband]
  show Fin.append K.band L'.band (e (Fin.natAdd _ i)) t = _
  simp only [e, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply,
    Sum.map_inr, finSumFinEquiv_apply_right, Fin.append_right]
  rw [hL', hbi]
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T (eL.symm i)) (t, c (eL.symm i))
      ((0 : ℝ), unitPoint (k (eL.symm i) * t)) =
    Real.cos (θ i t) • differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T (eL.symm i)) (t, c (eL.symm i))
        ((0 : ℝ), Complex.I) +
      Real.sin (θ i t) • differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T (eL.symm i)) (t, c (eL.symm i))
        ((0 : ℝ), (-1 : ℂ))
  rw [← map_smul, ← map_smul, ← map_add]
  refine congrArg _ (Prod.ext (by simp) ?_)
  simp only [θ, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, Prod.smul_mk, Prod.mk_add_mk,
    unitPoint, show 2 * Real.pi * ((k (eL.symm i) : ℝ) * t) =
      2 * Real.pi * (k (eL.symm i) : ℝ) * t by ring]
  apply Complex.ext <;>
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.neg_re,
      Complex.neg_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, smul_eq_mul] <;>
    ring

end Canon.SkeinModule

end
