import Canon.Other.Proofs.Lemmas.Skein.Homotopy.FamilyFraming
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.FramedCrossing
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.FramingAtHit

/-!
# A crossing time of a family of curves

When a family of closed curves, immersed at one time, passes at that time once regularly through
one of its strands that stands still, the curves carry framings with which the members just before
and just after are isotopic to the two sides of one crossing, delayed by either sign of a bump.
-/

noncomputable section

open Set Filter Bundle Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein

lemma abs_sin_pi_mul_add_int (x : ℝ) (k : ℤ) :
    |Real.sin (Real.pi * (x + k))| = |Real.sin (Real.pi * x)| := by
  rw [mul_add, mul_comm Real.pi (k : ℝ), Real.sin_add_int_mul_pi]
  simp [abs_mul, abs_zpow]

/-- Periodic squares around centres that differ by no integer are disjoint when small. -/
lemma exists_periodicSquare_disjoint {P : Prop} {s₀ t₀ u₀ : ℝ}
    (h : P → ∀ k : ℤ, u₀ ≠ t₀ + k) :
    ∃ γ > 0, P → ∀ p ∈ periodicSquare s₀ t₀ γ, p ∉ periodicSquare s₀ u₀ γ := by
  by_cases hP : P
  swap
  · exact ⟨1, one_pos, fun h' => absurd h' hP⟩
  have hG : 0 < |Real.sin (Real.pi * (u₀ - t₀))| := by
    refine abs_pos.2 fun h0 => ?_
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h0
    refine h hP k ?_
    rw [mul_comm] at hk
    linarith [mul_left_cancel₀ Real.pi_ne_zero hk]
  refine ⟨|Real.sin (Real.pi * (u₀ - t₀))| / 3, by positivity, fun _ p h1 h2 => ?_⟩
  have e : Real.pi * (u₀ - t₀) = Real.pi * (p.2 - t₀) - Real.pi * (p.2 - u₀) := by ring
  have hb : |Real.sin (Real.pi * (u₀ - t₀))| ≤
      |Real.sin (Real.pi * (p.2 - t₀))| + |Real.sin (Real.pi * (p.2 - u₀))| := by
    rw [e, Real.sin_sub]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
    · exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    · exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
  linarith [h1.2, h2.2]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- Independence of the velocity and the framing may be checked in a chart. -/
lemma linearIndependent_of_coord {b : ℝ × ℝ → TangentBundle I M}
    (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ b) {x : M} {p : ℝ × ℝ}
    (hp : (b p).proj ∈ (extChartAt I x).source)
    (h : LinearIndependent ℝ
      ![fderiv ℝ (fun q => (tangentCoord I x (b q)).1) p (0, 1), (tangentCoord I x (b p)).2]) :
    LinearIndependent ℝ ![curveVelocity I (fun u => (b (p.1, u)).proj) p.2, (b p).2] := by
  have hv := mfderiv_extChartAt_curveVelocity_comp (γ := fun u => (p.1, u)) (r := p.2) (hb p)
    (hasDerivAt_slice p.1 p.2) hp
  rw [← linearIndependent_extChartAt_pair_iff hp,
    show mfderiv I 𝓘(ℝ, E) (extChartAt I x) (b p).proj
      (curveVelocity I (fun u => (b (p.1, u)).proj) p.2) = _ from hv]
  exact h

omit [FiniteDimensional ℝ E] in
/-- The framing of a family of periodic curves may be made equal near one point of the parameters
to a periodic vector field independent of the velocity there, changing it only nearby. -/
lemma exists_framing_spot {b : ℝ × ℝ → TangentBundle I M}
    (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ b) (hper : ∀ s, Periodic (fun t => b (s, t)) 1)
    {x : M} {W : ℝ × ℝ → E} {s₀ a γ : ℝ} (hγ : 0 < γ)
    (hx : (b (s₀, a)).proj ∈ (extChartAt I x).source)
    (hW : ∀ p, (b p).proj ∈ (extChartAt I x).source → ContDiffAt ℝ ∞ W p)
    (hWper : ∀ (p : ℝ × ℝ) (k : ℤ), W (p.1, p.2 - k) = W p)
    (hli : LinearIndependent ℝ
      ![fderiv ℝ (fun q => (tangentCoord I x (b q)).1) (s₀, a) (0, 1), W (s₀, a)]) :
    ∃ b' : ℝ × ℝ → TangentBundle I M, ∃ R > 0, R ≤ γ ∧ ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ b' ∧
      (∀ s, Periodic (fun t => b' (s, t)) 1) ∧ (∀ p, (b' p).proj = (b p).proj) ∧
      (∀ p ∉ periodicSquare s₀ a γ, b' p = b p) ∧
      ∀ p ∈ periodicSquare s₀ a R, (b p).proj ∈ (extChartAt I x).source ∧
        LinearIndependent ℝ ![fderiv ℝ (fun q => (tangentCoord I x (b q)).1) p (0, 1), W p] ∧
        (tangentCoord I x (b' p)).2 = W p := by
  set C : ℝ × ℝ → E := fun q => (tangentCoord I x (b q)).1
  have hP : ∀ (p : ℝ × ℝ) (k : ℤ), b (p.1, p.2 - k) = b p := fun p k => by
    simpa using (hper p.1).sub_int_mul_eq (x := p.2) k
  have hCper : ∀ (p : ℝ × ℝ) (k : ℤ), C (p.1, p.2 - k) = C p := fun p k => by simp [C, hP p k]
  let Q : ℝ × ℝ → Prop := fun p => (b p).proj ∈ (extChartAt I x).source ∧
    LinearIndependent ℝ ![fderiv ℝ C p (0, 1), W p]
  have hQper : ∀ (p : ℝ × ℝ) (k : ℤ), Q (p.1, p.2 - k) → Q p := fun p k h => by
    simpa only [Q, hP p k, fderiv_sub_int hCper p k, hWper p k] using h
  have hQ : ∀ᶠ p in 𝓝 (s₀, a), Q p := by
    have h2 : ContinuousAt (fun p => (![fderiv ℝ C p (0, 1), W p] : Fin 2 → E)) (s₀, a) :=
      continuousAt_pi.2 fun j => by
        fin_cases j
        exacts [continuousAt_timeDeriv (hb _) hx, (hW _ hx).continuousAt]
    filter_upwards [(contMDiffAt_proj_comp (hb (s₀, a))).continuousAt.eventually_mem
        ((isOpen_extChartAt_source x).mem_nhds hx),
      h2.eventually_mem (isOpen_setOfPred_linearIndependent.mem_nhds hli)]
      with p h₁ h₂ using ⟨h₁, h₂⟩
  obtain ⟨R₁, hR₁, hR₁Q⟩ := exists_periodicSquare_subset hQper hQ
  set R := min R₁ γ / 2
  have hR : 0 < R := half_pos (lt_min hR₁ hγ)
  have h2R : 2 * R ≤ R₁ ∧ 2 * R ≤ γ := by
    have e : 2 * R = min R₁ γ := mul_div_cancel₀ _ two_ne_zero
    constructor <;> linarith [min_le_left R₁ γ, min_le_right R₁ γ]
  have hmono : ∀ {r r' : ℝ}, r ≤ r' → ∀ p ∈ periodicSquare s₀ a r, p ∈ periodicSquare s₀ a r' :=
    fun h p hp => ⟨hp.1.trans h, hp.2.trans h⟩
  have hsub : ∀ p ∈ periodicSquare s₀ a (2 * R), Q p := fun p hp => hR₁Q p (hmono h2R.1 p hp)
  set χ := squareBump s₀ a R hR
  have hts : tsupport χ ⊆ periodicSquare s₀ a (2 * R) := tsupport_squareBump_subset hR
  have hsrc : ∀ p ∈ tsupport χ, (b p).proj ∈ (extChartAt I x).source := fun p hp =>
    (hsub p (hts hp)).1
  refine ⟨reframe I x χ W b, R, hR, by linarith [h2R.2],
    contMDiff_reframe hsrc hb (contDiff_squareBump hR) fun p hp => hW p (hsrc p hp),
    fun s t => ?_, proj_reframe hsrc,
    fun p hp => if_pos (by_contra fun h => hp (hmono h2R.2 p (hts (subset_closure h)))),
    fun p hp => ?_⟩
  · have hB : χ (s, t + 1) = χ (s, t) := periodic_squareBump hR s t
    have hW1 : W (s, t + 1) = W (s, t) := by
      simpa [sub_eq_add_neg] using hWper (s, t) (-1)
    simp only [reframe, hB, hW1, show b (s, t + 1) = b (s, t) from hper s t]
  · have hQp := hsub p (hmono (by linarith) p hp)
    refine ⟨hQp.1, hQp.2, ?_⟩
    rw [tangentCoord_reframe hQp.1, show χ p = 1 from squareBump_eq_one hR hp]
    simp

variable [T2Space M] {n : ℕ} {Φ : Fin n → ℝ × ℝ → TangentBundle I M} {i₀ j₀ : Fin n}
  {s₀ t₀ u₀ ε r : ℝ}

/-- At a time at which a family of immersed closed curves passes once regularly through one of its
static strands, with suitable framings the members just before and just after are isotopic to a
crossing and to the switched crossing, given by delays along the bump of the crossing model. -/
theorem exists_self_crossing (hE : finrank ℝ E = 3) (o : ManifoldOrientation I M)
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i))
    (hper : ∀ i s, Periodic (fun t => Φ i (s, t)) 1) (hε : 0 < ε) (hr : 0 < r)
    (himm : ∀ i t, curveVelocity I (fun t => (Φ i (s₀, t)).proj) t ≠ 0)
    (hhit : (Φ i₀ (s₀, t₀)).proj = (Φ j₀ (s₀, u₀)).proj)
    (hstatic : ∀ s u, |s - s₀| ≤ ε → |u - u₀| < r →
      (Φ j₀ (s, u)).proj = (Φ j₀ (s₀, u)).proj)
    (hreg : IsRegularHit I (Φ i₀) (fun u => (Φ j₀ (s₀, u)).proj) (s₀, t₀, u₀))
    (hne : i₀ = j₀ → ∀ k : ℤ, u₀ ≠ t₀ + k)
    (honly : ∀ i j s t u, |s - s₀| ≤ ε → (Φ i (s, t)).proj = (Φ j (s, u)).proj →
      (i = j ∧ ∃ k : ℤ, u = t + k) ∨ (s = s₀ ∧
        ((i = i₀ ∧ (∃ k : ℤ, t = t₀ + k) ∧ j = j₀ ∧ ∃ k : ℤ, u = u₀ + k) ∨
         (i = j₀ ∧ (∃ k : ℤ, t = u₀ + k) ∧ j = i₀ ∧ ∃ k : ℤ, u = t₀ + k)))) :
    ∃ (φ : EuclideanSpace ℝ (Fin 3) → M) (C : Set (TangentBundle I M)) (δ c : ℝ)
      (b b' bp bm : Fin n → ℝ → TangentBundle I M) (hb : IsFramedLinkBand b)
      (hb' : IsFramedLinkBand b') (hbp : IsFramedLinkBand bp) (hbm : IsFramedLinkBand bm)
      (LA LB : FramedLink I M),
      IsPositiveEmbedding o φ ∧ AgreesWith φ C crossingModel ⟨n, b, hb⟩ ∧
      AgreesWith φ C loweredModel ⟨n, b', hb'⟩ ∧
      AgreesWith φ C smoothingModelA LA ∧ AgreesWith φ C smoothingModelB LB ∧
      0 < δ ∧ δ < 1 / 2 ∧ c ≠ 0 ∧ |c| ≤ ε ∧
      (∀ i t, (b i t).proj =
        (Φ i (s₀ + (if i = i₀ then c * crossingBump δ t₀ t else 0), t)).proj) ∧
      (∀ i t, (b' i t).proj =
        (Φ i (s₀ + (if i = i₀ then -c * crossingBump δ t₀ t else 0), t)).proj) ∧
      (∀ i t, (bp i t).proj = (Φ i (s₀ + c, t)).proj) ∧
      (∀ i t, (bm i t).proj = (Φ i (s₀ - c, t)).proj) ∧
      FramedLink.IsIsotopic ⟨n, b, hb⟩ ⟨n, bp, hbp⟩ ∧
      FramedLink.IsIsotopic ⟨n, b', hb'⟩ ⟨n, bm, hbm⟩ ∧
      (∀ p ∈ modelBox, p 1 = 0 → φ p = (Φ i₀ (s₀ + c * p 2, t₀ + δ * p 0)).proj) ∧
      (∀ p ∈ modelBox, p 0 = 0 → p 2 = 0 → φ p = (Φ j₀ (s₀, u₀ + δ * p 1)).proj) ∧
      ∀ i t, (b i t).proj ∈ φ '' modelBox →
        (i = i₀ ∧ ∃ a : ℝ, ∃ k : ℤ, |a| < δ ∧ t = t₀ + a + k) ∨
          (i = j₀ ∧ ∃ a : ℝ, ∃ k : ℤ, |a| < δ ∧ t = u₀ + a + k) := by
  classical
  set x := (Φ j₀ (s₀, u₀)).proj
  set κ : ℝ → M := fun u => (Φ j₀ (s₀, u)).proj
  have hκ : ContMDiff 𝓘(ℝ) I ∞ κ := (Bundle.contMDiff_proj (IB := I)
    (TangentSpace I : M → Type _)).comp ((hΦ j₀).comp
      (contDiff_const.prodMk contDiff_id).contMDiff)
  obtain ⟨ρ, ν, hbox⟩ := exists_isHitBox hE o (hΦ i₀) hκ hhit hreg
  have hν : ν ≠ 0 := by rcases hbox.sign with h | h <;> simp [h]
  have hx : x ∈ (extChartAt I x).source := mem_extChartAt_source x
  set C : ℝ × ℝ → E := fun q => (tangentCoord I x (Φ i₀ q)).1
  have htriple : LinearIndependent ℝ ![fderiv ℝ C (s₀, t₀) (1, 0), fderiv ℝ C (s₀, t₀) (0, 1),
      deriv (extChartAt I x ∘ κ) u₀] :=
    linearIndependent_coord_of_hit (Φ := Φ i₀) (k := κ) (q := (s₀, t₀, u₀)) (hΦ i₀) hκ hhit hreg
  have hpair : ∀ {v : Fin 2 → Fin 3}, Injective v → v 1 = 0 → LinearIndependent ℝ
      ![(![fderiv ℝ C (s₀, t₀) (1, 0), fderiv ℝ C (s₀, t₀) (0, 1),
          deriv (extChartAt I x ∘ κ) u₀] : Fin 3 → E) (v 0),
        ν • fderiv ℝ C (s₀, t₀) (1, 0)] := fun {v} hv h0 => by
    convert (htriple.comp v hv).units_smul ![1, Units.mk0 ν hν] using 1
    funext l
    fin_cases l <;> simp [h0, Units.smul_def]
  have hCper : ∀ (p : ℝ × ℝ) (k : ℤ), C (p.1, p.2 - k) = C p := fun p k => by
    have : Φ i₀ (p.1, p.2 - k) = Φ i₀ p := by
      simpa using (hper i₀ p.1).sub_int_mul_eq (x := p.2) k
    simp [C, this]
  obtain ⟨γ, hγ, hsep⟩ := exists_periodicSquare_disjoint (s₀ := s₀) hne
  -- the framing near the moving and near the static strand
  obtain ⟨m₁, R₁, hR₁, hR₁γ, hm₁, hm₁per, hm₁proj, hm₁out, hm₁in⟩ :=
    exists_framing_spot (hΦ i₀) (hper i₀) (W := fun p => ν • fderiv ℝ C p (1, 0)) hγ
      (hhit ▸ hx : (Φ i₀ (s₀, t₀)).proj ∈ (extChartAt I x).source)
      (fun p hp => (((contDiffAt_tangentCoord (hΦ i₀ p) hp).fst.fderiv_right (m := ∞) le_rfl
        ).clm_apply contDiffAt_const).const_smul ν)
      (fun p k => by simp only [fderiv_sub_int hCper p k])
      (hpair (v := ![1, 0]) (by decide) rfl)
  set b₁ : Fin n → ℝ × ℝ → TangentBundle I M := update Φ i₀ m₁
  have hb₁ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (b₁ i) := fun i => by
    by_cases h : i = i₀ <;> simp [b₁, h, hm₁, hΦ]
  have hb₁per : ∀ i s, Periodic (fun t => b₁ i (s, t)) 1 := fun i s => by
    rcases eq_or_ne i i₀ with rfl | h
    · simpa [b₁] using hm₁per s
    · simpa [b₁, h] using hper i s
  have hb₁proj : ∀ i p, (b₁ i p).proj = (Φ i p).proj := fun i p => by
    by_cases h : i = i₀ <;> simp [b₁, h, hm₁proj]
  have hcoord₁ : (fun q => (tangentCoord I x (b₁ j₀ q)).1) =
      fun q => (tangentCoord I x (Φ j₀ q)).1 :=
    funext fun q => congrArg (extChartAt I x) (hb₁proj j₀ q)
  have hvelK : fderiv ℝ (fun q => (tangentCoord I x (Φ j₀ q)).1) (s₀, u₀) (0, 1) =
      deriv (extChartAt I x ∘ κ) u₀ :=
    (mfderiv_extChartAt_curveVelocity_comp (γ := fun u => (s₀, u)) (r := u₀) (hΦ j₀ _)
      (hasDerivAt_slice s₀ u₀) hx).symm.trans
      (mfderiv_extChartAt_curveVelocity (I := I) (hκ.mdifferentiableAt (by simp)) hx)
  obtain ⟨m₂, R₂, hR₂, hR₂γ, hm₂, hm₂per, hm₂proj, hm₂out, hm₂in⟩ :=
    exists_framing_spot (hb₁ j₀) (hb₁per j₀) (W := fun _ => ν • fderiv ℝ C (s₀, t₀) (1, 0))
      (s₀ := s₀) (a := u₀) hγ (by rw [hb₁proj]; exact hx) (fun p _ => contDiffAt_const)
      (fun p k => rfl) (by
        rw [hcoord₁, hvelK]
        exact hpair (v := ![2, 0]) (by decide) rfl)
  set b₂ : Fin n → ℝ × ℝ → TangentBundle I M := update b₁ j₀ m₂
  have hb₂ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (b₂ i) := fun i => by
    by_cases h : i = j₀ <;> simp [b₂, h, hm₂, hb₁]
  have hb₂per : ∀ i s, Periodic (fun t => b₂ i (s, t)) 1 := fun i s => by
    rcases eq_or_ne i j₀ with rfl | h
    · simpa [b₂] using hm₂per s
    · simpa [b₂, h] using hb₁per i s
  have hb₂proj : ∀ i p, (b₂ i p).proj = (Φ i p).proj := fun i p => by
    by_cases h : i = j₀ <;> simp [b₂, h, hm₂proj, hb₁proj]
  have hcoord₂ : ∀ i, (fun q => (tangentCoord I x (b₂ i q)).1) =
      fun q => (tangentCoord I x (Φ i q)).1 :=
    fun i => funext fun q => congrArg (extChartAt I x) (hb₂proj i q)
  have hin₁ : ∀ p ∈ periodicSquare s₀ t₀ R₁, b₂ i₀ p = m₁ p := fun p hp => by
    by_cases h : i₀ = j₀
    · subst h
      simp only [b₂, update_self]
      refine (hm₂out p (hsep rfl p ⟨hp.1.trans hR₁γ, hp.2.trans hR₁γ⟩)).trans ?_
      simp [b₁]
    · simp [b₂, b₁, h]
  have hin₂ : ∀ p, b₂ j₀ p = m₂ p := fun p => by simp [b₂]
  -- the parameters framed so far
  let D : Fin n → Set ℝ := fun i => {t | (i = i₀ ∧ |Real.sin (Real.pi * (t - t₀))| ≤ R₁) ∨
    (i = j₀ ∧ |Real.sin (Real.pi * (t - u₀))| ≤ R₂)}
  have hclosed : ∀ (P : Prop) (a R : ℝ),
      IsClosed {t : ℝ | P ∧ |Real.sin (Real.pi * (t - a))| ≤ R} := fun P a R => by
    by_cases hP : P
    · simpa [hP] using isClosed_le (f := fun t : ℝ => |Real.sin (Real.pi * (t - a))|)
        (g := fun _ => R) (by fun_prop) continuous_const
    · simp [hP]
  have hD : ∀ i, IsClosed (D i) := fun i => (hclosed _ _ _).union (hclosed _ _ _)
  have hDper : ∀ i t (k : ℤ), t ∈ D i → t + k ∈ D i := fun i t k ht => by
    simp only [D, mem_ofPred_eq, add_sub_right_comm, abs_sin_pi_mul_add_int] at ht ⊢
    exact ht
  have hDb : ∀ i, ∀ t ∈ D i, LinearIndependent ℝ
      ![curveVelocity I (fun u => (b₂ i (s₀, u)).proj) t, (b₂ i (s₀, t)).2] := by
    rintro i t (⟨rfl, ht⟩ | ⟨rfl, ht⟩)
    · have hp : (s₀, t) ∈ periodicSquare s₀ t₀ R₁ := ⟨by simpa using hR₁.le, ht⟩
      refine linearIndependent_of_coord (hb₂ i) (x := x) (p := (s₀, t)) ?_ ?_
      · rw [hb₂proj]; exact (hm₁in _ hp).1
      · rw [hcoord₂, hin₁ _ hp, (hm₁in _ hp).2.2]
        exact (hm₁in _ hp).2.1
    · have hp : (s₀, t) ∈ periodicSquare s₀ u₀ R₂ := ⟨by simpa using hR₂.le, ht⟩
      refine linearIndependent_of_coord (hb₂ i) (x := x) (p := (s₀, t)) ?_ ?_
      · rw [hb₂proj, ← hb₁proj]; exact (hm₂in _ hp).1
      · rw [hcoord₂, hin₂, (hm₂in _ hp).2.2, ← hcoord₁]
        exact (hm₂in _ hp).2.1
  choose Ψ hΨ hΨper hproj hkeep hind using fun i =>
    exists_framing_extend hE (hb₂ i) (hb₂per i) (s₀ := s₀) (fun t => by
      rw [show (fun u => (b₂ i (s₀, u)).proj) = fun u => (Φ i (s₀, u)).proj from
        funext fun u => hb₂proj _ _]
      exact himm i t) (hD i) (hDper i) (hDb i)
  have hΨproj : ∀ i p, (Ψ i p).proj = (Φ i p).proj := fun i p =>
    (hproj i p).trans (hb₂proj i p)
  have hcoord : ∀ i, (fun q => (tangentCoord I x (Ψ i q)).1) =
      fun q => (tangentCoord I x (Φ i q)).1 :=
    fun i => funext fun q => congrArg (extChartAt I x) (hΨproj i q)
  set r' := min r (min R₁ R₂ / 4)
  have hr' : 0 < r' := lt_min hr (div_pos (lt_min hR₁ hR₂) (by norm_num))
  have hr₁ : r' ≤ R₁ / 4 := (min_le_right _ _).trans
    (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hr₂ : r' ≤ R₂ / 4 := (min_le_right _ _).trans
    (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  obtain ⟨φ, K, δ, c, hb, hb', hp, hm, hφ, hC, hcε, hAb, hAb', ip, im⟩ :=
    exists_framed_crossing (o := o) (i₀ := i₀) (j₀ := j₀) (ρ := ρ) (ν := ν) hΨ hΨper hind hε hr'
      (by simp only [hΨproj]; exact hbox.congr (hΨproj i₀))
      (by simp only [hΨproj]; exact hhit)
      (fun s u hs hu => by
        simp only [hΨproj]; exact hstatic s u hs (hu.trans_le (min_le_left _ _)))
      hne (fun i j s t u hs e => honly i j s t u hs (by simpa only [hΨproj] using e))
      (fun a c ha hc => by
        have hp := mem_periodicSquare (s₀ := s₀) (t₀ := t₀) hR₁ (hc.trans_le hr₁)
          (ha.trans_le hr₁)
        simp only [hΨproj]
        rw [show (fun q => (tangentCoord I (Φ j₀ (s₀, u₀)).proj (Ψ i₀ q)).1) = C from hcoord i₀]
        rw [hkeep i₀ _ (.inl ⟨rfl, hp.2⟩), hin₁ _ hp, (hm₁in _ hp).2.2])
      (fun a ha => by
        have hp := mem_periodicSquare (s₀ := s₀) (t₀ := u₀) (c := 0) hR₂ (by simpa using hR₂)
          (ha.trans_le hr₂)
        rw [add_zero] at hp
        simp only [hΨproj]
        rw [show (fun q => (tangentCoord I (Φ j₀ (s₀, u₀)).proj (Ψ i₀ q)).1) = C from hcoord i₀]
        rw [hkeep j₀ _ (.inr ⟨rfl, hp.2⟩), hin₂, (hm₂in _ hp).2.2])
  obtain ⟨LA, LB, hA, hB⟩ := exists_kauffmanTriple hφ hAb
  refine ⟨φ, K, δ, c, _, _, _, _, hb, hb', hp, hm, LA, LB, hφ, hAb, hAb', hA, hB, hC.width_pos,
    hC.width_lt, abs_pos.1 hC.height_pos, hcε,
    fun i t => by simp [scaleFraming, clock, hΨproj],
    fun i t => by simp [scaleFraming, clock, hΨproj], fun i t => hΨproj i _,
    fun i t => hΨproj i _, ip.isIsotopic hb hp, im.isIsotopic hb' hm,
    fun p hp' h1 => (congrArg TotalSpace.proj (hC.pointΦ p hp' h1)).symm.trans (hΨproj _ _),
    fun p hp' h0 h2 => (congrArg TotalSpace.proj (hC.pointK p hp' h0 h2)).symm.trans (hΨproj _ _),
    fun i t hmem => ?_⟩
  simp only [scaleFraming, clock, add_zero] at hmem
  have hs : |s₀ + (if i = i₀ then c * crossingBump δ t₀ t else 0) - s₀| ≤ |c| := by
    rw [add_sub_cancel_left]
    split_ifs
    · simpa using IsCrossingBox.abs_delay_le (m := c) rfl hC.height_pos (.inl rfl) δ t₀ t
    · simp
  obtain ⟨p, hp', k, ⟨hi, -, ht, -⟩ | ⟨hi, -, -, ht⟩⟩ := hC.meets i _ t hs hmem
  · exact .inl ⟨hi, _, k, hC.abs_width_mul_lt hp' 0, ht⟩
  · exact .inr ⟨hi, _, k, hC.abs_width_mul_lt hp' 1, ht⟩

end Canon.Skein
