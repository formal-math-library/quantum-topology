import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.BoxStep
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.BoxWindows

/-!
# General position by small perturbations

Curves close to a diagram are brought to general position with a second diagram window by window,
along families in which any property that is open in families persists.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface.CurveDiagram

variable {S : MarkedSurface} {A B : CurveDiagram S}

/-- A family of controlled curves is an isotopy. -/
lemma BoxSystem.isIsotopic_of_isControlled {W : BoxSystem A B}
    {G : ℝ → Fin B.numCurves → ℝ → S.carrier} (hG : B.IsShapedFamily G)
    (hW : ∀ s, W.IsControlled (G s)) : (hW 0).diagram.IsIsotopic (hW 1).diagram :=
  isIsotopic_of_family (Φ := fun i s => G s i)
    ⟨hG.contMDiffOn, fun s => (hW s).isTransverseMulticurve, fun _ => eqOn_refl _ _⟩ rfl

/-- Close curves move by an isotopy to curves in general position, keeping any property open in
families. -/
theorem BoxSystem.exists_perturbation (W : BoxSystem A B) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ P : (Fin B.numCurves → ℝ → S.carrier) → Prop,
      B.IsOpenInFamilies P → (∀ c, B.IsShapedCurves c → P c → W.IsClose η c) →
      ∀ c, B.IsShapedCurves c → P c → ∀ hc : W.IsControlled c,
        ∃ c', ∃ h : W.IsControlled c', P c' ∧ A.IsInGeneralPosition h.diagram ∧
          hc.diagram.IsIsotopic h.diagram := by
  classical
  obtain ⟨D⟩ := W.nonempty_windows
  filter_upwards [D.eventually_mem_carrier] with η hη P hP hPW c hsh hPc hc
  have hctl : ∀ c, B.IsShapedCurves c → P c → W.IsControlled c := fun c h1 h2 =>
    (hη c h1 (hPW c h1 h2)).1
  -- make the windows good one by one
  suffices key : ∀ s : Finset (Σ i, Fin (D.num i + 1)), ∃ c', ∃ h : W.IsControlled c', P c' ∧
      hc.diagram.IsIsotopic h.diagram ∧ ∀ p ∈ s, ∀ t ∈ Ioo (((p.2 : ℕ) - 2 : ℝ) / D.num p.1)
          ((((p.2 : ℕ) : ℝ) + 2) / D.num p.1) ∩ paramDomain (B.isArc p.1),
        IsGoodAt A B c' p.1 t by
    obtain ⟨c', h, hP', hiso, hgood⟩ := key Finset.univ
    refine ⟨c', h, hP', h.isInGeneralPosition fun i t ht => ?_, hiso⟩
    obtain ⟨m, hm, htm⟩ : ∃ m : ℤ, IsShift (B.isArc i) m ∧ t + m ∈ Icc (0 : ℝ) 1 := by
      cases hi : B.isArc i
      · exact ⟨-⌊t⌋, isShift_of_eq_false rfl _, by push_cast; linarith [Int.floor_le t],
          by push_cast; linarith [Int.lt_floor_add_one t]⟩
      · exact ⟨0, fun _ => rfl, by simpa [hi, paramDomain] using ht⟩
    have hN : (0 : ℝ) < D.num i := by
      exact_mod_cast (show 0 < D.num i by linarith [D.le_num i])
    set k := ⌊(t + m) * D.num i⌋₊
    have hk0 : (k : ℝ) ≤ (t + m) * D.num i := Nat.floor_le (mul_nonneg htm.1 hN.le)
    have hk : k ≤ D.num i := Nat.floor_le_of_le (mul_le_of_le_one_left hN.le htm.2)
    have hk1 := Nat.lt_floor_add_one ((t + m) * D.num i)
    refine .of_add h.shaped hm (hgood ⟨i, k, Nat.lt_succ_of_le hk⟩ (Finset.mem_univ _) _
      ⟨⟨?_, ?_⟩, add_mem_paramDomain hm ht⟩)
    · rw [div_lt_iff₀ hN]
      show (k : ℝ) - 2 < _
      linarith
    · rw [lt_div_iff₀ hN]
      show _ < (k : ℝ) + 2
      linarith
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨c, hc, hPc, .refl _, by simp⟩
  | @insert p s _ ih =>
    obtain ⟨c', h, hP', hiso, hgood⟩ := ih
    obtain ⟨i, k⟩ := p
    have hk : (k : ℕ) ≤ D.num i := Nat.lt_succ_iff.1 k.2
    have hN : (0 : ℝ) < D.num i := by
      exact_mod_cast (show 0 < D.num i by linarith [D.le_num i])
    set a : ℝ := ((k : ℕ) - 2) / D.num i with ha
    set b : ℝ := ((k : ℕ) + 2) / D.num i with hb
    set δ : ℝ := 1 / D.num i with hδ
    have hsub : ∀ t ∈ Icc (a - δ) (b + δ),
        t ∈ Icc (((k : ℕ) - 3 : ℝ) / D.num i) ((((k : ℕ) : ℝ) + 3) / D.num i) := fun t ht => by
      have h1 : ((k : ℕ) - 3 : ℝ) / D.num i = a - δ := by rw [ha, hδ]; ring
      have h2 : (((k : ℕ) : ℝ) + 3) / D.num i = b + δ := by rw [hb, hδ]; ring
      rwa [h1, h2]
    have hlen : b + δ ≤ a - δ + 1 := by
      have h6 : 6 / (D.num i : ℝ) ≤ 1 := by
        rw [div_le_one hN]; exact_mod_cast (show 6 ≤ D.num i by linarith [D.le_num i])
      have : b + δ - (a - δ) = 6 / D.num i := by rw [ha, hb, hδ]; ring
      linarith
    have hp : W.IsPiece (D.box i k) (D.shift i k) a b δ :=
      ⟨(D.curve_eq i k hk).symm ▸ D.isShift i k hk, one_div_pos.2 hN, hlen,
        fun t ht => (D.mem i k hk t (hsub t ht.1)).1⟩
    obtain ⟨G, hG, hG0, hGP, -, hnew, hold⟩ := hp.exists_good_step h (fun t ht => by
      rw [D.curve_eq i k hk] at ht ⊢
      exact (hη c' h.shaped (hPW c' h.shaped hP')).2 i k hk t
        ⟨hsub t ⟨by linarith [ht.1.1, one_div_pos.2 hN], by linarith [ht.1.2, one_div_pos.2 hN]⟩,
          ht.2⟩) hP hctl hP'
    have hW : ∀ u, W.IsControlled (G u) := fun u => hctl _ (hG.isShapedCurves u) (hGP u)
    refine ⟨G 1, hW 1, hGP 1, Relation.EqvGen.trans _ _ _ hiso ?_, fun q hq t ht => ?_⟩
    · have := BoxSystem.isIsotopic_of_isControlled hG hW
      subst hG0
      exact this
    rcases Finset.mem_insert.1 hq with rfl | hq
    · rw [D.curve_eq i k hk] at hnew
      exact hnew t ht
    · exact hold q.1 t ht.2 (hgood q hq t ht)

end Canon.MarkedSurface.CurveDiagram

end
