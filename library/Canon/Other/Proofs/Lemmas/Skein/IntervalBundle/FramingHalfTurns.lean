import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.FramingTurn
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.HalfTurns
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.TurnTwist

/-!
# The half turns count the change of a class with the framing

Two framed links on the same curves with immersed shadows have half turns that differ by an even
number `2n`, and their classes differ by the factor `(-A³) ^ n`.
-/

noncomputable section

open Bundle Function Module Set
open scoped Manifold ContDiff Topology Real

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M] [T2Space M]
  {o : ManifoldOrientation J M} {p : M → F} {w : TurnForms o} (hp : IsLineFibred I J p)
  (R : Type*) [CommRing R] (A : Rˣ)

include hp

/-- A change of the framing of one component by `n` turns adds `2n` half turns and multiplies the
class by `(-A³) ^ n`. -/
theorem exists_halfTurns_update {L : FramedLink J M} {i : Fin L.numComponents}
    (him : ∀ j t, L.shadowVelocity I p j t ≠ 0) {g : ℝ → TangentBundle J M}
    (h : IsFramedLinkBand (update L.band i g)) (hproj : ∀ t, (g t).proj = (L.band i t).proj)
    (hint : J.IsInteriorPoint (L.curve i 0)) :
    ∃ n : ℤ, halfTurns I w p (⟨_, _, h⟩ : FramedLink J M) = halfTurns I w p L + 2 * n ∧
      SkeinModule.mk o R A (⟨_, _, h⟩ : FramedLink J M) =
        (((-(A ^ 3)) ^ n : Rˣ) : R) • SkeinModule.mk o R A L := by
  classical
  have hE : finrank ℝ E' = 3 := w.finrank_eq
  obtain ⟨u, hus, hup, huproj, hpos⟩ := exists_positive_normal hE o
    (L.isFramedLinkBand.smooth i) (L.isFramedLinkBand.periodic i)
    (L.isFramedLinkBand.independent i)
  have hu : IsNormalField L i u := ⟨hus, hup, huproj, fun t => by
    obtain ⟨f, -, -, hf⟩ := hpos t
    refine (linearIndependent_triple_iff hE).1 (Decidable.by_contra fun hdep => hf.ne' ?_)
    exact f.map_linearDependent _ hdep⟩
  obtain ⟨n, θ, hθ, G, hG, hGp, hGproj, hGi, h0, h1⟩ := exists_rotated_family hE hu h hproj
  have hcurve : ∀ {b : ℝ → TangentBundle J M} (hb : IsFramedLinkBand (update L.band i b)),
      (∀ t, (b t).proj = (L.band i t).proj) →
      ∀ j, (⟨_, _, hb⟩ : FramedLink J M).curve j = L.curve j := fun {b} hb he j =>
          funext fun t => by
    show (update L.band i b j t).proj = (L.band j t).proj
    rcases eq_or_ne j i with hj | hj
    · rw [hj, update_self]; exact he t
    · rw [update_of_ne hj]
  have himu : ∀ {b : ℝ → TangentBundle J M} (hb : IsFramedLinkBand (update L.band i b)),
      (∀ t, (b t).proj = (L.band i t).proj) →
      ∀ j t, (⟨_, _, hb⟩ : FramedLink J M).shadowVelocity I p j t ≠ 0 := fun {b} hb he j t => by
    rw [FramedLink.shadowVelocity, hcurve hb he j]
    exact him j t
  refine ⟨n, ?_, ?_⟩
  · have hGb : ∀ s, IsFramedLinkBand (update L.band i fun t => G (s, t)) := fun s =>
      isFramedLinkBand_update (hG.comp (f := fun t => (s, t))
        (contDiff_const.prodMk contDiff_id).contMDiff) (hGp s) (hGproj s) (hGi s)
    have hgr : halfTurns I w p (⟨_, _, h⟩ : FramedLink J M) =
        halfTurns I w p (rotatedLink hu hθ) := by
      refine halfTurns_eq_of_family hp (Equiv.refl _) (fun _ => false)
        (Φ := fun j q => update L.band i (fun t => G (q.1, t)) j q.2) (fun j => ?_) hGb
        (fun s _ => himu (hGb s) (hGproj s)) (fun j t => ?_) fun j t => ?_
      · rcases eq_or_ne j i with hj | hj
        · rw [hj]; simp only [update_self]; exact hG
        · simp only [update_of_ne hj]
          exact (L.isFramedLinkBand.smooth j).comp contDiff_snd.contMDiff
      · rcases eq_or_ne j i with hj | hj
        · simp [hj, h0]
        · simp [update_of_ne hj]
      · rcases eq_or_ne j i with hj | hj
        · show update L.band i _ j t = update L.band i _ j t
          simp [hj, h1]
        · show update L.band i _ j t = update L.band i _ j t
          simp [update_of_ne hj]
    have hrot : framingTurn I w p (fun t => rotatedPoint (L.band i t) (u t) (θ t)) 0 1 =
        framingTurn I w p (L.band i) 0 1 + ((2 * n : ℤ) : ℝ) := by
      have hvol : ∀ t ∈ uIcc (0 : ℝ) 1, 0 < w.vol (L.band i t).proj
          ![modelVec (I := J) (curveVelocity J (fun s => (L.band i s).proj) t),
            modelVec (I := J) (L.band i t).2, modelVec (I := J) (u t).2] := fun t _ => by
        refine lt_of_lt_of_eq (w.vol_pos _ _ (hpos t)) (congrArg (w.vol _) (funext fun k => ?_))
        fin_cases k <;> rfl
      have hθ1 : θ 1 = θ 0 + n * (2 * π) := by simpa using hθ.2 0
      have hvel := curveVelocity_add_intCast (I := J) (L.contMDiff_curve i) (L.periodic_curve i) 0 1
      rw [Int.cast_one, zero_add] at hvel
      rw [framingTurn_rotatedPoint hp (fun t _ => isShadowBandAt_band hp.contMDiff (him i t))
        hθ.1.continuous.continuousOn (fun t _ => hus.continuous.continuousAt) huproj hvol
        (.inr ⟨by rw [hθ1, Real.cos_add_int_mul_two_pi], by rw [hθ1, Real.sin_add_int_mul_two_pi],
          by simpa using L.isFramedLinkBand.periodic i 0, by simpa using hup 0, hvel⟩), hθ1]
      push_cast
      field_simp
      ring
    rw [hgr, ← sub_eq_iff_eq_add', halfTurns, halfTurns]
    refine (Finset.sum_sub_distrib _ _).symm.trans
      ((Finset.sum_eq_single i (fun j _ hj => ?_)
        (fun h => absurd (Finset.mem_univ i) h)).trans ?_)
    · show round (framingTurn I w p (update L.band i _ j) 0 1) - _ = 0
      rw [update_of_ne hj, sub_self]
    · show round (framingTurn I w p (update L.band i _ i) 0 1) - _ = 2 * n
      rw [update_self, hrot, round_add_intCast]
      ring
  · have key : ∀ (m : ℤ) (φ : ℝ → ℝ) (hφ : IsAngle φ m), SkeinModule.mk o R A (rotatedLink hu hφ) =
        (((-(A ^ 3)) ^ m : Rˣ) : R) • SkeinModule.mk o R A L := by
      have hone : ∀ (m m' : ℤ) {φ φ' : ℝ → ℝ} (hφ : IsAngle φ m) (hφ' : IsAngle φ' m'),
          m' = m + 1 → SkeinModule.mk o R A (rotatedLink hu hφ') = ((-(A ^ 3) : Rˣ) : R) •
            SkeinModule.mk o R A (rotatedLink hu hφ) := fun m m' φ φ' hφ hφ' hm => by
        subst hm
        rw [mk_rotatedLink_add_one o R hE hu hint (hpos 0) hφ hφ']
        simp
      have hlin : ∀ m : ℤ, IsAngle (fun t => m * (2 * π) * t) m := fun m =>
        ⟨contDiff_const.mul contDiff_id, fun t => by ring⟩
      intro m
      induction m using Int.induction_on with
      | zero =>
        intro φ hφ
        rw [mk_rotatedLink_eq hu hφ (hlin 0), zpow_zero, Units.val_one, one_smul]
        refine SkeinModule.mk_eq_mk_of_isIsotopic
          (FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun j => funext fun t => ?_)
        rcases eq_or_ne j i with hj | hj
        · simp [rotatedLink, rotatedPoint, hj]; rfl
        · exact (congrFun (update_of_ne hj _ _) t).symm
      | succ k ih =>
        intro φ hφ
        rw [hone k _ (hlin k) hφ rfl, ih _ (hlin k), smul_smul, ← Units.val_mul, zpow_add_one,
            mul_comm]
      | pred k ih =>
        intro φ hφ
        have := ih _ (hlin (-(k : ℤ)))
        rw [hone _ _ hφ (hlin (-(k : ℤ))) (by ring)] at this
        rw [zpow_sub_one, mul_comm, Units.val_mul, mul_smul, ← this, smul_smul, ← Units.val_mul,
          inv_mul_cancel, Units.val_one, one_smul]
    rw [← key n θ hθ]
    exact SkeinModule.mk_eq_mk_of_isIsotopic (isIsotopic_update hG hGp hGproj hGi h _ h0 h1)

/-- Links with the same curves and immersed shadows in the interior have half turns that differ by
`2n` and classes that differ by the factor `(-A³) ^ n`. -/
theorem exists_halfTurns_of_curve_eq (L L' : FramedLink J M)
    (e : Fin L.numComponents ≃ Fin L'.numComponents)
    (heq : ∀ j t, L'.curve (e j) t = L.curve j t)
    (him : ∀ j t, L.shadowVelocity I p j t ≠ 0) (hint : ∀ j, J.IsInteriorPoint (L.curve j 0)) :
    ∃ n : ℤ, halfTurns I w p L' = halfTurns I w p L + 2 * n ∧
      SkeinModule.mk o R A L' = (((-(A ^ 3)) ^ n : Rˣ) : R) • SkeinModule.mk o R A L := by
  have heq_congr : ∀ {b b' : Fin L.numComponents → ℝ → TangentBundle J M}, b = b' →
      ∀ (hb : IsFramedLinkBand b) (hb' : IsFramedLinkBand b'),
        (⟨_, b, hb⟩ : FramedLink J M) = ⟨_, b', hb'⟩ := by
    rintro b _ rfl hb hb'; rfl
  let f (s : Finset (Fin L.numComponents)) (j : Fin L.numComponents) : ℝ → TangentBundle J M :=
    if j ∈ s then L'.band (e j) else L.band j
  have hproj : ∀ s j t, (f s j t).proj = L.curve j t := fun s j t => by
    simp only [f]
    split_ifs
    exacts [heq j t, rfl]
  have hcur : ∀ s j, (fun t => (f s j t).proj) = L.curve j := fun s j => funext (hproj s j)
  have hf : ∀ s, IsFramedLinkBand (f s) := fun s => by
    refine ⟨fun j => ?_, fun j => ?_, fun j l x y hxy => ?_, fun j t => ?_⟩
    · simp only [f]
      split_ifs
      exacts [L'.isFramedLinkBand.smooth _, L.isFramedLinkBand.smooth _]
    · simp only [f]
      split_ifs
      exacts [L'.isFramedLinkBand.periodic _, L.isFramedLinkBand.periodic _]
    · exact L.isFramedLinkBand.injective j l x y (by rw [hproj, hproj] at hxy; exact hxy)
    · have : ∀ b, b = L'.band (e j) ∨ b = L.band j → LinearIndependent ℝ (M := E')
          ![modelVec (I := J) (curveVelocity J (fun u => (b u).proj) t),
            modelVec (I := J) (b t).2] := by
        rintro b (rfl | rfl)
        exacts [L'.isFramedLinkBand.independent _ t, L.isFramedLinkBand.independent j t]
      exact this (f s j) (ite_eq_or_eq _ _ _)
  have hstep : ∀ (b : Fin L.numComponents → ℝ → TangentBundle J M) (hb : IsFramedLinkBand b)
      (a : Fin L.numComponents) (g : ℝ → TangentBundle J M),
      (∀ j t, (b j t).proj = L.curve j t) → ∀ (h1 : IsFramedLinkBand (update b a g)),
      (∀ t, (g t).proj = L.curve a t) → ∃ m : ℤ,
        halfTurns I w p (⟨_, _, h1⟩ : FramedLink J M) =
          halfTurns I w p (⟨_, b, hb⟩ : FramedLink J M) + 2 * m ∧
        SkeinModule.mk o R A (⟨_, _, h1⟩ : FramedLink J M) =
          (((-(A ^ 3)) ^ m : Rˣ) : R) • SkeinModule.mk o R A (⟨_, b, hb⟩ : FramedLink J M) :=
    fun b hb a g hbp h1 hg => by
      refine exists_halfTurns_update (w := w) hp R A (L := (⟨_, b, hb⟩ : FramedLink J M)) (i := a)
        (fun j t => ?_) h1 (fun t => (hg t).trans (hbp a t).symm) ?_
      · have hc : (⟨_, b, hb⟩ : FramedLink J M).curve j = L.curve j := funext (hbp j)
        rw [FramedLink.shadowVelocity, hc]
        exact him j t
      · show J.IsInteriorPoint (b a 0).proj
        rw [hbp]
        exact hint a
  have key : ∀ s : Finset (Fin L.numComponents), ∃ n : ℤ,
      halfTurns I w p (⟨_, _, hf s⟩ : FramedLink J M) = halfTurns I w p L + 2 * n ∧
        SkeinModule.mk o R A (⟨_, _, hf s⟩ : FramedLink J M) =
          (((-(A ^ 3)) ^ n : Rˣ) : R) • SkeinModule.mk o R A L := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp [halfTurns, f], by simp [f]⟩
    | insert a s ha ih =>
      obtain ⟨n, hn, hn'⟩ := ih
      have e1 : f (insert a s) = update (f s) a (L'.band (e a)) := funext fun j => by
        rcases eq_or_ne j a with rfl | hj
        · simp [f]
        · simp [f, hj]
      have h1 : IsFramedLinkBand (update (f s) a (L'.band (e a))) := e1 ▸ hf _
      obtain ⟨m, hm, hm'⟩ := hstep (f s) (hf s) a (L'.band (e a)) (hproj s) h1 (heq a)
      have e2 : (⟨_, _, hf (insert a s)⟩ : FramedLink J M) = ⟨_, _, h1⟩ :=
        heq_congr e1 (hf _) h1
      refine ⟨n + m, ?_, ?_⟩
      · rw [e2, hm, hn]; ring
      · rw [e2, hm', hn', smul_smul, ← Units.val_mul, ← zpow_add, add_comm]
  obtain ⟨n, hn, hn'⟩ := key Finset.univ
  refine ⟨n, ?_, ?_⟩
  · rw [← hn]
    refine (Fintype.sum_equiv e _ _ fun j => ?_).symm
    show round (framingTurn I w p (f Finset.univ j) 0 1) = _
    rw [show f Finset.univ j = L'.band (e j) from if_pos (Finset.mem_univ j)]
  · rw [← hn']
    exact (SkeinModule.mk_eq_mk_of_isIsotopic
      (FramedLink.isIsotopic_of_band_eq (L := (⟨_, _, hf Finset.univ⟩ : FramedLink J M)) e
        fun j => (if_pos (Finset.mem_univ j)).symm)).symm

end Canon.Skein

end
