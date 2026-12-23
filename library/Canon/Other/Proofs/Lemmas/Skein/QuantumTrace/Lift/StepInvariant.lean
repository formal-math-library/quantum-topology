import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Lift.Existence
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Lift.StepLift
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Lift.StepMotion
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Lift.StepStates
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The state sum of classes is constant along admissible steps

Along a family of tangles admissible at the zero lines of bands over the cuts the inverse images
move smoothly near every parameter, so the state sum of classes is locally constant, hence constant.

## Main results

* `Canon.SurfaceGluing.isStepInvariant_classValue`: constancy along admissible steps.
* `Canon.SurfaceGluing.IsCompatible.exists_bands_isStepInvariant`: bands with this property.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.SurfaceGluing

open Skein

variable {S : MarkedSurface} {G : SurfaceGluing S} {R : Type*} [CommRing R] {u : Rˣ} {ι : Type*}
  {b : ι → LevelBand S.punctured}

/-- The value of a member of an admissible family of tangles does not depend on the member. -/
theorem classValue_member_eq (hb : Pairwise (Disjoint on fun e => (b e).range))
    (hcuts : ∀ x, (∀ e, x ∉ (b e).strip 0 0) → x ∈ G.offCut)
    (hline : ∀ e, ∀ x ∈ (b e).strip 0 0, x ∉ G.offCut)
    (hedge : ∀ (k : Fin G.numPieces) (x y : (G.piece k).punctured), SameBoundaryEdge x y →
      G.proj k x = G.proj k y → G.proj k x ∉ G.offCut → x = y)
    {n m : ℕ} {Γ : Fin n ⊕ Fin m → ℝ × ℝ → FramedPoint S.punctured}
    (hΓ : ∀ c, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Γ c) (univ ×ˢ times c))
    (hT : ∀ x, IsTangle fun c s => Γ c (x, s))
    (hadm : ∀ x, IsAdmissible b (fun _ => 0) fun c s => Γ c (x, s))
    (σ : Fin m × Bool → ℤˣ) (x₀ x₁ : ℝ) :
    G.classValue u (StatedTangle.ofStrands (fun c s => Γ c (x₀, s)) (hT x₀) σ) =
      G.classValue u (StatedTangle.ofStrands (fun c s => Γ c (x₁, s)) (hT x₁) σ) := by
  set v := fun x => G.classValue u (StatedTangle.ofStrands (fun c s => Γ c (x, s)) (hT x) σ)
  suffices h : IsLocallyConstant v from h.apply_eq_of_preconnectedSpace x₀ x₁
  refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun x₀ => ?_
  obtain ⟨V, hV, hVc, hx₀, P, hP, hnone, hseg⟩ :=
    exists_segment_motion hb hcuts hline hΓ hT hadm x₀
  obtain ⟨N, M, D, hD, hpre⟩ := exists_preimage_family hb hcuts hedge hΓ hT hadm hV hVc hx₀
    (fun j => (hP j).1) hnone hseg
  choose hDT hpre using hpre
  filter_upwards [hV.mem_nhds hx₀] with x₁ hx₁
  -- the family near the parameter, run over the real line
  let ρ : ℝ → ℝ := fun s => x₀ + Real.smoothTransition s * (x₁ - x₀)
  have hρ : ContDiff ℝ ∞ ρ :=
    contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  have hρV : ∀ s, ρ s ∈ V := fun s => hVc.add_smul_sub_mem hx₀ hx₁
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hq : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun p : ℝ × ℝ => (ρ p.1, p.2) :=
    ((hρ.comp contDiff_fst).prodMk contDiff_snd).contMDiff
  have h := classValue_eq_of_family (u := u) (γ := fun c p => Γ c (ρ p.1, p.2))
    (fun x => hT (ρ x))
    (fun i e => ((FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 2) × ℝ) _).comp
      ((hΓ (.inr i)).continuousOn.comp_continuous (hρ.continuous.prodMk continuous_const)
        fun s => mk_mem_prod (mem_univ _) (endTime_mem e))).continuousOn)
    σ (D := fun k c p => D k c (ρ p.1, p.2))
    (fun k c => (hD k c).comp hq.contMDiffOn fun p hp => mk_mem_prod (hρV p.1) hp.2)
    (fun k x => hDT (ρ x) (hρV x) k) (fun x _ => hpre (ρ x) (hρV x))
  have h0 : ρ 0 = x₀ := by simp [ρ, Real.smoothTransition.zero]
  have h1 : ρ 1 = x₁ := by simp [ρ, Real.smoothTransition.one]
  change v (ρ 0) = v (ρ 1) at h
  rw [h0, h1] at h
  exact h.symm

/-- **Invariance along admissible steps**: the state sum of classes is constant along admissible
steps at bands whose zero lines are the cuts. -/
theorem isStepInvariant_classValue (hb : Pairwise (Disjoint on fun e => (b e).range))
    (hcuts : ∀ x, (∀ e, x ∉ (b e).strip 0 0) → x ∈ G.offCut)
    (hline : ∀ e, ∀ x ∈ (b e).strip 0 0, x ∉ G.offCut)
    (hedge : ∀ (k : Fin G.numPieces) (x y : (G.piece k).punctured), SameBoundaryEdge x y →
      G.proj k x = G.proj k y → G.proj k x ∉ G.offCut → x = y) :
    IsStepInvariant b (G.classValue u) := by
  rintro α β ⟨a, a', t, Γ, hΓ, hT, hadm, h₀, h₁, hσ⟩
  set M := fun x => StatedTangle.ofStrands (fun c s => Γ c (x, s)) (hT x) α.state
  have hM : ∀ x c s, (M x).toTangle.strands c s = Γ c (x, s) := fun x c s => by
    rcases c with i | i <;> rfl
  -- the two sides are the first and the last member, renumbered
  have h0 : G.classValue u α = G.classValue u (M 0) := by
    refine classValue_eq_of_support_eq (Subset.antisymm ?_ ?_) (congrArg range (funext fun p => ?_))
    · intro w hw
      obtain ⟨c, s, hs, rfl⟩ := exists_of_mem_support hw
      exact ((hM 0 c s).trans (h₀ c s hs)) ▸
        (strands_mem_support (T := (M 0).toTangle) (c := c) hs)
    · intro w hw
      obtain ⟨c, s, hs, rfl⟩ := exists_of_mem_support hw
      rw [hM 0 c s, h₀ c s hs]
      exact strands_mem_support hs
    · exact congrArg (fun w => (w.proj, α.state p)) (h₀ (.inr p.1) _ (endTime_mem p.2)).symm
  have htimes := fun c => (times_sumCongr a a' c).1
  have h1 : G.classValue u β = G.classValue u (M 1) := by
    refine classValue_eq_of_support_eq (Subset.antisymm ?_ ?_) (Subset.antisymm ?_ ?_)
    · intro w hw
      obtain ⟨c, s, hs, rfl⟩ := exists_of_mem_support hw
      obtain ⟨c', s', hs', -, -, he⟩ := h₁.exists_eq hs
      rw [show β.toTangle.strands c s = Γ c' (1, s') from he, ← hM 1 c' s']
      exact strands_mem_support (T := (M 1).toTangle) hs'
    · intro w hw
      obtain ⟨c, s, hs, rfl⟩ := exists_of_mem_support hw
      rw [hM 1 c s, show Γ c (1, s) = _ from (h₁ c s hs).symm]
      exact strands_mem_support ((htimes c).symm ▸ turnTime_mem_times t hs)
    all_goals rintro _ ⟨⟨i, e⟩, rfl⟩
    · obtain ⟨i, rfl⟩ := a'.surjective i
      refine ⟨(i, xor (t (.inr i)) e), Prod.ext ?_ ?_⟩
      · have := h₁ (.inr i) (endTime (xor (t (.inr i)) e)) (endTime_mem _)
        refine congrArg (fun w => w.proj) (this.symm.trans ?_)
        show β.toTangle.arc (a' i) _ = β.toTangle.arc (a' i) (endTime e)
        congr 1
        cases ht : t (.inr i) <;> cases e <;> simp [turnTime, turnSum, endTime, ht]
      · refine (hσ i (xor (t (.inr i)) e)).symm.trans ?_
        rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
    · change Fin α.numArcs at i
      refine ⟨(a' i, xor (t (.inr i)) e), Prod.ext ?_ (hσ i e)⟩
      refine congrArg (fun w => w.proj) (Eq.trans ?_ (h₁ (.inr i) (endTime e) (endTime_mem e)))
      show β.toTangle.arc (a' i) _ = β.toTangle.arc (a' i) _
      congr 1
      cases ht : t (.inr i) <;> cases e <;> simp [turnTime, turnSum, endTime, ht]
  rw [h0, h1]
  exact classValue_member_eq hb hcuts hline hedge hΓ hT hadm α.state 0 1

/-- A gluing compatible with triangulations has bands with the cuts as zero lines, at which
admissibility means having an inverse image and the state sum of classes is constant along
admissible steps. -/
theorem IsCompatible.exists_bands_isStepInvariant {T : IdealTriangulation S}
    {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}
    (h : G.IsCompatible T Tp π) :
    ∃ b : Fin G.numCuts → LevelBand S.punctured, Pairwise (Disjoint on fun c => (b c).range) ∧
      (∀ c, (b c).strip 0 0 = (Subtype.val : S.punctured → S.carrier) ⁻¹' (G.cutArc c).inner) ∧
      (∀ α : Tangle S.punctured,
        IsAdmissible b (fun _ => 0) α.strands ↔ ∃ β, G.IsPreimage α β) ∧
      IsStepInvariant b (G.classValue u) := by
  obtain ⟨b, hb, hzero⟩ := G.exists_levelBands
  have hcuts := mem_offCut_of_cutBands hzero
  have hedge : ∀ (k : Fin G.numPieces) (x y : (G.piece k).punctured), SameBoundaryEdge x y →
      G.proj k x = G.proj k y → G.proj k x ∉ G.offCut → x = y :=
    fun k x y hs hp hc => h.eq_of_sameBoundaryEdge hs hp hc
  refine ⟨b, hb, hzero, fun α => ⟨fun hα => ?_, fun ⟨β, hβ⟩ => ?_⟩, ?_⟩
  · exact exists_isPreimage_of_isAdmissible hb hcuts hedge hα
  · exact isAdmissible_of_isPreimage hb hcuts (fun c => ⟨c, (hzero c).subset⟩)
      (fun k x c y hx hxc hy => h.exists_sameBoundaryEdge_over hx hxc hy) hβ
  · exact isStepInvariant_classValue hb hcuts
      (fun c x hx hoff => hoff c ((hzero c).subset hx)) hedge

end Canon.SurfaceGluing

end
