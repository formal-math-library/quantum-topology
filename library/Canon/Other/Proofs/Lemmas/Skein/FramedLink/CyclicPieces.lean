import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.BandPath
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Framed links from pieces continued along a permutation

Finitely many pieces of framed curves, each on the unit time interval and continued smoothly by
its successor under a permutation, close up to a framed link, one component for each cycle. When
the pieces depend smoothly on a parameter, so does the link. Hence two links whose framed points
are those of the first and the last member of such a family are isotopic.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*}

/-- A family, over a parameter `s`, of pieces of framed curves on the unit interval: each is
continued smoothly by its successor, is a band, and no point is met twice. -/
structure IsPieceFamily (succ : Equiv.Perm ι) (P : ι → ℝ × ℝ → TangentBundle I M) : Prop where
  smooth : ∀ p, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (P p) (univ ×ˢ Ioo (-(1 / 3)) (4 / 3))
  next : ∀ p s τ, |τ| < 1 / 3 → P p (s, 1 + τ) = P (succ p) (s, τ)
  independent : ∀ p s, ∀ τ ∈ Ico (0 : ℝ) 1,
    LinearIndependent ℝ ![curveVelocity I (fun u => (P p (s, u)).proj) τ, (P p (s, τ)).2]
  injective : ∀ s p q, ∀ σ ∈ Ico (0 : ℝ) 1, ∀ τ ∈ Ico (0 : ℝ) 1,
    (P p (s, σ)).proj = (P q (s, τ)).proj → p = q ∧ σ = τ

namespace IsPieceFamily

variable {succ : Equiv.Perm ι} {P : ι → ℝ × ℝ → TangentBundle I M}

/-- The loop through a piece that follows the successors. -/
def loop (succ : Equiv.Perm ι) (P : ι → ℝ × ℝ → TangentBundle I M) (r : ι) (x : ℝ × ℝ) :
    TangentBundle I M :=
  P ((succ ^ ⌊(minimalPeriod succ r : ℝ) * x.2⌋) r)
    (x.1, Int.fract ((minimalPeriod succ r : ℝ) * x.2))

/-- The pieces are periodic points of the successor. -/
lemma minimalPeriod_pos [Finite ι] (succ : Equiv.Perm ι) (r : ι) : 0 < minimalPeriod succ r :=
  Function.minimalPeriod_pos_of_mem_periodicPts (succ.injective.mem_periodicPts r)

omit [IsManifold I ∞ M] in
/-- A loop has period one. -/
lemma periodic_loop (r : ι) (s : ℝ) : Periodic (fun t => loop succ P r (s, t)) 1 := fun t => by
  have e : (succ ^ (minimalPeriod succ r : ℤ)) r = r := by
    rw [zpow_natCast, Equiv.Perm.coe_pow]
    exact isPeriodicPt_minimalPeriod succ r
  simp only [loop, mul_add, mul_one, Int.floor_add_natCast, Int.fract_add_natCast, zpow_add,
    Equiv.Perm.mul_apply, e]

variable (h : IsPieceFamily succ P)
include h

/-- Near a time the loop is one piece, read at affine times. -/
lemma loop_eventuallyEq (r : ι) (x : ℝ × ℝ) :
    loop succ P r =ᶠ[𝓝 x] fun y => P ((succ ^ ⌊(minimalPeriod succ r : ℝ) * x.2⌋) r)
      (y.1, (minimalPeriod succ r : ℝ) * y.2 - ⌊(minimalPeriod succ r : ℝ) * x.2⌋) := by
  set k : ℝ := (minimalPeriod succ r : ℝ)
  set m : ℤ := ⌊k * x.2⌋
  have ht : Tendsto (fun y : ℝ × ℝ => k * y.2) (𝓝 x) (𝓝 (k * x.2)) :=
    (continuous_const.mul continuous_snd).tendsto x
  have hm := Int.floor_le (k * x.2)
  filter_upwards [ht.eventually (gt_mem_nhds (Int.lt_floor_add_one (k * x.2))),
    ht.eventually (lt_mem_nhds (show (m : ℝ) - 1 / 3 < k * x.2 by linarith))] with y h₁ h₂
  simp only [loop]
  rcases lt_or_ge (k * y.2) m with hlt | hge
  · have hf : ⌊k * y.2⌋ = m - 1 :=
      Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [Int.fract, hf, show ((m - 1 : ℤ) : ℝ) = (m : ℝ) - 1 by push_cast; ring,
      show k * y.2 - ((m : ℝ) - 1) = 1 + (k * y.2 - m) by ring,
      h.next _ _ _ (abs_lt.2 ⟨by linarith, by linarith⟩), ← Equiv.Perm.mul_apply,
      ← zpow_one_add, add_sub_cancel]
  · rw [Int.fract, Int.floor_eq_iff.2 ⟨hge, h₁⟩]

/-- Near a time the loop is smooth. -/
lemma contMDiff_loop (r : ι) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (loop succ P r) := fun x => by
  refine ContMDiffAt.congr_of_eventuallyEq ?_ (h.loop_eventuallyEq r x)
  have hsm : ContDiff ℝ ∞ fun y : ℝ × ℝ =>
      (y.1, (minimalPeriod succ r : ℝ) * y.2 - ⌊(minimalPeriod succ r : ℝ) * x.2⌋) := by fun_prop
  refine ((h.smooth _).contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, ?_, ?_⟩)).comp
    x hsm.contMDiff.contMDiffAt
  · linarith [Int.floor_le ((minimalPeriod succ r : ℝ) * x.2)]
  · linarith [Int.lt_floor_add_one ((minimalPeriod succ r : ℝ) * x.2)]

variable [Finite ι]

/-- One member of a family of loops is a band. -/
lemma isBandAt_loop (r : ι) (s t : ℝ) : IsBandAt (fun u => loop succ P r (s, u)) t := by
  set k : ℝ := (minimalPeriod succ r : ℝ)
  have hk : k ≠ 0 := Nat.cast_ne_zero.2 (minimalPeriod_pos succ r).ne'
  set p := (succ ^ ⌊k * t⌋) r
  have hmem : k * t - ⌊k * t⌋ ∈ Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.2 (Int.floor_le _), by linarith [Int.lt_floor_add_one (k * t)]⟩
  have hb : IsBandAt (fun u => P p (s, u)) (-(⌊k * t⌋ : ℝ) + k * t) := by
    rw [neg_add_eq_sub]
    refine ⟨((h.smooth p).contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      ⟨trivial, ?_, ?_⟩)).comp _ (contDiff_prodMk_right s).contMDiff.contMDiffAt,
      h.independent p s _ hmem⟩
    · linarith [hmem.1]
    · linarith [hmem.2]
  refine (hb.comp_affine hk).congr ?_
  have := ((continuous_const.prodMk continuous_id).tendsto t).eventually
    (h.loop_eventuallyEq r (s, t))
  filter_upwards [this] with u hu
  simpa [neg_add_eq_sub] using hu

/-- The loops of representatives of the cycles, one for each, form framed links through exactly
the framed points of the pieces. -/
theorem exists_representatives : ∃ (n : ℕ) (r : Fin n → ι),
    (∀ i j, succ.SameCycle (r i) (r j) → i = j) ∧
    (∀ s, IsFramedLinkBand fun i t => loop succ P (r i) (s, t)) ∧
    ∀ s, ⋃ i, Set.range (fun t => loop succ P (r i) (s, t)) =
      ⋃ p, (fun τ => P p (s, τ)) '' Icc 0 1 := by
  classical
  let S := Equiv.Perm.SameCycle.setoid succ
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Quotient S)
  let r : Fin n → ι := fun i => (e.symm i).out
  have hcycle : ∀ i j, succ.SameCycle (r i) (r j) → i = j := fun i j hs => by
    simpa [r] using Quotient.sound (s := S) hs
  refine ⟨n, r, hcycle, fun s => ?_, fun s => ?_⟩
  · refine ⟨fun i t => (h.isBandAt_loop (r i) s t).smooth, fun i => periodic_loop (r i) s,
      fun i j a b hab => ?_, fun i t => (h.isBandAt_loop (r i) s t).independent⟩
    obtain ⟨hpq, hfr⟩ := h.injective s _ _ _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ _
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ hab
    have hij : i = j := by
      refine hcycle i j
        ((Equiv.Perm.sameCycle_zpow_left (n := ⌊(minimalPeriod succ (r i) : ℝ) * a⌋)).1 ?_)
      rw [hpq]
      exact Equiv.Perm.sameCycle_zpow_left.2 (Equiv.Perm.SameCycle.refl _ _)
    subst hij
    refine ⟨rfl, ?_⟩
    set k := minimalPeriod succ (r i)
    set A := ⌊(k : ℝ) * a⌋
    set B := ⌊(k : ℝ) * b⌋
    have hdvd : (k : ℤ) ∣ B - A := by
      refine (MulAction.zpow_smul_eq_iff_minimalPeriod_dvd (a := succ) (b := r i)).1 ?_
      rw [Equiv.Perm.smul_def, sub_eq_neg_add, zpow_add, Equiv.Perm.mul_apply, ← hpq,
        ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨q, mul_left_cancel₀ (Nat.cast_ne_zero.2 (minimalPeriod_pos succ (r i)).ne' :
      (k : ℝ) ≠ 0) ?_⟩
    have hq' : (B : ℝ) - A = k * q := by exact_mod_cast hq
    have hfr' : (k : ℝ) * a - A = (k : ℝ) * b - B := hfr
    linear_combination -hfr' + hq'
  · refine subset_antisymm (iUnion_subset fun i => ?_) (iUnion_subset fun p => ?_)
    · rintro _ ⟨t, rfl⟩
      exact mem_iUnion.2 ⟨_, _, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩
    · have key : ∀ q, ∀ τ ∈ Ico (0 : ℝ) 1,
          P q (s, τ) ∈ ⋃ i, Set.range fun t => loop succ P (r i) (s, t) := by
        intro q τ hτ
        set i := e (Quotient.mk S q)
        obtain ⟨j, hj⟩ : succ.SameCycle (r i) q :=
          Quotient.exact (s := S) (by simp [r, i])
        have hk : (minimalPeriod succ (r i) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.2 (minimalPeriod_pos succ (r i)).ne'
        refine mem_iUnion.2 ⟨i, ((j : ℝ) + τ) / (minimalPeriod succ (r i) : ℝ), ?_⟩
        simp only [loop, mul_div_cancel₀ _ hk]
        rw [Int.fract_intCast_add, Int.fract_eq_self.2 hτ, Int.floor_intCast_add,
          Int.floor_eq_zero_iff.2 hτ, add_zero, hj]
      rintro _ ⟨τ, hτ, rfl⟩
      rcases eq_or_lt_of_le hτ.2 with rfl | hlt
      · have := h.next p s 0 (by norm_num)
        rw [add_zero] at this
        show P p (s, 1) ∈ _
        exact this ▸ key _ 0 ⟨le_rfl, zero_lt_one⟩
      · exact key _ τ ⟨hτ.1, hlt⟩

/-- The pieces close up to a smooth family of framed links through exactly their framed points. -/
theorem exists_family : ∃ (n : ℕ) (Φ : Fin n → ℝ × ℝ → TangentBundle I M),
    (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i)) ∧
    (∀ s, IsFramedLinkBand fun i t => Φ i (s, t)) ∧
    ∀ s, ⋃ i, Set.range (fun t => Φ i (s, t)) =
      ⋃ p, (fun τ => P p (s, τ)) '' Icc 0 1 :=
  have ⟨n, r, _, hb, hs⟩ := h.exists_representatives
  ⟨n, fun i => loop succ P (r i), fun i => h.contMDiff_loop _, hb, hs⟩

/-- At every parameter some framed link runs through the framed points of the pieces. -/
theorem exists_framedLink (s : ℝ) :
    ∃ L : FramedLink I M, L.support = ⋃ p, (fun τ => P p (s, τ)) '' Icc 0 1 := by
  obtain ⟨n, Φ, -, hb, hs⟩ := h.exists_family
  exact ⟨⟨n, _, hb s⟩, hs s⟩

/-- Links through the framed points of the first and of the last member of a family of pieces are
isotopic. -/
theorem isIsotopic [T2Space M] {L₀ L₁ : FramedLink I M}
    (h₀ : L₀.support = ⋃ p, (fun τ => P p (0, τ)) '' Icc 0 1)
    (h₁ : L₁.support = ⋃ p, (fun τ => P p (1, τ)) '' Icc 0 1) : L₀.IsIsotopic L₁ := by
  obtain ⟨n, Φ, hΦ, hb, hs⟩ := h.exists_family
  have e₀ : L₀.support = (⟨n, _, hb 0⟩ : FramedLink I M).support := h₀.trans (hs 0).symm
  have e₁ : (⟨n, _, hb 1⟩ : FramedLink I M).support = L₁.support := (hs 1).trans h₁.symm
  have hstep : FramedLink.IsotopyStep (⟨n, _, hb 0⟩ : FramedLink I M) ⟨n, _, hb 1⟩ :=
    ⟨Equiv.refl _, fun _ => false, Φ, hΦ, hb, fun _ _ => rfl, fun _ _ => by simp⟩
  exact (Relation.EqvGen.trans _ _ _ (FramedLink.isIsotopic_of_support_eq e₀)
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hstep)
      (FramedLink.isIsotopic_of_support_eq e₁)))

end IsPieceFamily

end Canon
