import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SmoothLoop
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.Transport

/-!
# Based loops and their transport

The transport once round a closed curve only depends on its class with base point the start of the
curve, it is the inverse of an element that the curve represents, and every element is the
transport round a smooth curve at any given point that rests there near the integers.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

variable {M : Type*} [TopologicalSpace M] [PathConnectedSpace M] {x₀ : M} {G : Type*} [Group G]
  {ρ : FundamentalGroup M x₀ →* G}

/-- The transport along a constant curve is trivial. -/
lemma transport_eq_one_of_const {δ : C(ℝ, M)} (h : ∀ t ∈ Icc (0 : ℝ) 1, δ t = δ 0) :
    transport ρ δ 0 1 = 1 := by
  rw [transport_eq_of_eqOn δ δ ⟨fun _ => 0, continuous_const⟩ h]
  exact transport_self δ 0

/-- The transports once round the ends of a homotopy of closed curves are conjugate by that along
the track of the start. -/
lemma transport_eq_conj_of_homotopy (F : C(ℝ × ℝ, M)) (hF : ∀ s t, F (s, t + 1) = F (s, t))
    {c c' σ : C(ℝ, M)} (hc : ∀ t, c t = F (0, t)) (hc' : ∀ t, c' t = F (1, t))
    (hσ : ∀ s, σ s = F (s, 0)) :
    transport ρ c' 0 1 = (transport ρ σ 0 1)⁻¹ * transport ρ c 0 1 * transport ρ σ 0 1 := by
  obtain rfl : c = F.comp ⟨fun t => (0, t), by fun_prop⟩ := ContinuousMap.ext hc
  obtain rfl : c' = F.comp ⟨fun t => (1, t), by fun_prop⟩ := ContinuousMap.ext hc'
  obtain rfl : σ = F.comp ⟨fun s => (s, 0), by fun_prop⟩ := ContinuousMap.ext hσ
  have e : F.comp ⟨fun s => (s, 0), by fun_prop⟩ = F.comp ⟨fun s => (s, 1), by fun_prop⟩ :=
    ContinuousMap.ext fun s => (by simpa using (hF s 0).symm : F (s, 0) = F (s, 1))
  conv_rhs => enter [2]; rw [e]
  simp only [transport_comp, ContinuousMap.coe_mk]
  rw [mul_assoc, transport_mul, transport_inv, transport_mul]

/-- Curves that are homotopic with the start kept fixed have the same transport once round. -/
lemma transport_eq_of_based_homotopy (F : C(ℝ × ℝ, M)) (hF : ∀ s t, F (s, t + 1) = F (s, t))
    (h0 : ∀ s, F (s, 0) = F (0, 0)) {c c' : C(ℝ, M)} (hc : ∀ t, c t = F (0, t))
    (hc' : ∀ t, c' t = F (1, t)) : transport ρ c 0 1 = transport ρ c' 0 1 := by
  rw [transport_eq_conj_of_homotopy F hF hc hc' (σ := F.comp ⟨fun s => (s, 0), by fun_prop⟩)
      fun _ => rfl, transport_eq_one_of_const
        (δ := F.comp ⟨fun s => (s, 0), by fun_prop⟩) fun t _ => (h0 t).trans (h0 0).symm]
  simp

/-- A closed curve represents the inverse of its transport once round. -/
lemma loopRepresents_transport_inv (c : C(ℝ, M)) (hc : Periodic c 1) :
    LoopRepresents c (transport (MonoidHom.id (FundamentalGroup M x₀)) c 0 1)⁻¹ := by
  let s : Path (0 : ℝ) 1 := ⟨⟨fun u => (u : ℝ), continuous_subtype_val⟩, rfl, rfl⟩
  let ℓ : Path (c 0) (c 0) :=
    ⟨c.comp ⟨Subtype.val, continuous_subtype_val⟩, by simp, by simpa using hc 0⟩
  refine ⟨ℓ, PathConnectedSpace.somePath _ _, fun _ => rfl, ?_⟩
  rw [transport_eq c s, pathValue_congr _ (s.map c.continuous) ℓ fun _ => rfl, pathValue, inv_inv]
  simp only [MonoidHom.id_apply, basedLoop, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]

variable (I) in
/-- Every element is the transport round a smooth curve at a given point, resting there near the
integers. -/
lemma exists_smooth_based_loop (q : M) (a : FundamentalGroup M x₀) :
    ∃ (f : C(ℝ, M)) (r : ℝ), ContMDiff 𝓘(ℝ) I ∞ f ∧ Periodic f 1 ∧ 0 < r ∧
      (∀ (t : ℝ) (k : ℤ), |t - k| ≤ r → f t = q) ∧
      transport (MonoidHom.id (FundamentalGroup M x₀)) f 0 1 = a := by
  set p := PathConnectedSpace.somePath x₀ q
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective
    (((Path.Homotopic.Quotient.mk p).symm.trans (FundamentalGroup.toPath a⁻¹)).trans
      (Path.Homotopic.Quotient.mk p))
  obtain ⟨f, r, F, hsm, hper, hr, hrest, hFper, hF0, hF1, hFb⟩ :=
    exists_smooth_loop_homotopy (I := I) γ
  let f₀ : C(ℝ, M) := F.comp ⟨fun t => (0, t), by fun_prop⟩
  refine ⟨⟨f, hsm.continuous⟩, r, hsm, hper, hr, hrest, ?_⟩
  rw [← transport_eq_of_based_homotopy F hFper (fun s => (hFb s).trans (hFb 0).symm)
    (c := f₀) (fun _ => rfl) fun t => (hF1 t).symm]
  let s : Path (0 : ℝ) 1 := ⟨⟨fun u => (u : ℝ), continuous_subtype_val⟩, rfl, rfl⟩
  rw [transport_eq f₀ s, pathValue_congr _ (s.map f₀.continuous) γ fun u => ?_, pathValue]
  swap
  · show F (0, (u : ℝ)) = γ u
    rw [hF0]
    rcases u.2.2.eq_or_lt with h | h
    · rw [show u = 1 from Subtype.ext h]
      simp
    · rw [Int.fract_eq_self.2 ⟨u.2.1, h⟩, γ.extend_apply u.2]
  rw [inv_eq_iff_eq_inv, hγ, MonoidHom.id_apply, basedLoop]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl]

end Canon.Skein
