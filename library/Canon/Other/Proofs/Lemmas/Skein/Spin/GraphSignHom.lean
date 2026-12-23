import Canon.Other.Proofs.Lemmas.Skein.Spin.DetourLoop
import Canon.Other.Proofs.Lemmas.Skein.Spin.GraphCrossing

/-!
# The sign of the graph knot is multiplicative

On a surface a sign of framed links of `F × S¹` that isotopy keeps and that flips at Kauffman
triples gives the graph knots of loops of vectors a sign that, normalised by its value at the
constant loop, is multiplicative on the fundamental group of the nonzero vectors.
-/

noncomputable section

open scoped Manifold ContDiff
open Function Module

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  [BoundarylessManifold I F] [T2Space F]
  {o : ManifoldOrientation (I.prod (𝓡 1)) (F × Circle)}
  {ε : FramedLink (I.prod (𝓡 1)) (F × Circle) → ℤˣ} {v₀ : NonzeroTangent I F}
  {q : FundamentalGroup (NonzeroTangent I F) v₀ → ℤˣ}

/-- The sign of the graph knot, times its value at the constant loop, is multiplicative. -/
theorem graphSign_mul (hE : finrank ℝ E = 2) (hε : IsFlipSign o ε)
    (hq : ∀ (g) (u : ℝ → NonzeroTangent I F) (hu : IsHorizontalKnot (fun t => (u t).1) id),
      LoopRepresents u g → ε hu.knot = q g)
    (g₁ g₂ : FundamentalGroup (NonzeroTangent I F) v₀) :
    q (g₁ * g₂) * q 1 = q g₁ * q 1 * (q g₂ * q 1) := by
  obtain ⟨ψ, c₁, w, hc₁, ⟨lw, p, hlw, hg₂⟩, hpair⟩ := exists_detour hE g₁
  let N := NonzeroTangent.opens I F
  -- the product with a loop that rests at the start of the detour
  have key : ∀ (c : ℝ), c ∈ Set.Ioc 0 c₁ → ∀ (f : ℝ → N) (ℓ : Path (w 0) (w 0)),
      ContMDiff 𝓘(ℝ) I.tangent ∞ f → Periodic f 1 →
      (∀ (t : ℝ) (k : ℤ), |t - k| ≤ c → f t = w 0) → (∀ t : unitInterval, ℓ t = f t) →
      ∃ h : IsSplicePair ψ c (fun t => (f t).1) fun t => (w t).1,
      ε (isHorizontalKnot_graph h.smooth_left h.periodic_left h.ne_zero_left).knot =
          q (FundamentalGroup.fromPath (.mk ((p.trans ℓ).trans p.symm))) ∧
        ε (isHorizontalKnot_graph h.contMDiff_spliceLoop
            (IsSplicePair.spliceLoop_periodic h.periodic_left h.periodic_right _)
            (fun τ => h.spliceLoop_ne_zero _ τ)).knot =
          q (FundamentalGroup.fromPath (.mk ((p.trans (ℓ.trans lw)).trans p.symm))) := by
    intro c hc f ℓ hf hfper hrest hℓ
    have h := hpair c hc (fun t => (f t).1) (contMDiff_subtype_val.comp hf)
      (fun t => congrArg Subtype.val (hfper t)) (fun t => (f t).2) fun t ht =>
        congrArg Subtype.val (hrest t 0 (by simpa using ht))
    have hf0 : f 0 = w 0 := hrest 0 0 (by simpa using hc.1.le)
    refine ⟨h, hq _ f _ ?_, hq _ (fun τ => ⟨_, h.spliceLoop_ne_zero _ τ⟩) _ ?_⟩
    · exact ⟨ℓ.cast hf0 hf0, p.cast rfl hf0, hℓ, rfl⟩
    · have hwc : Continuous w := h.smooth_right.continuous.subtype_mk fun t => (w t).2
      have hrep := loopRepresents_spliced (X := NonzeroTangent I F) (u := fun t => f t) (w := w)
        hc.1 h.le hf.continuous hwc hfper (fun t => Subtype.ext (h.periodic_right t))
        hrest
        (U := fun τ => ⟨spliceLoop (c / 4) (fun t => (f t).1) (fun t => (w t).1) τ,
          h.spliceLoop_ne_zero _ τ⟩)
        (fun τ k hk => Subtype.ext (if_pos ⟨k, hk⟩))
        (fun τ hk => Subtype.ext (if_neg fun ⟨k, e⟩ => hk k e)) p
        ℓ lw (fun t => hℓ t) hlw
      exact hrep
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective
    (((Path.Homotopic.Quotient.mk p).symm.trans (g₂ : Path.Homotopic.Quotient v₀ v₀)).trans
      (Path.Homotopic.Quotient.mk p))
  let γ' : FundamentalGroup N (w 0 : N) :=
    (FundamentalGroup.fromPath (.mk γ) : FundamentalGroup (NonzeroTangent I F) (w 0))
  obtain ⟨f, r, ℓ, hf, hfper, hr, hrest, hℓ, hγℓ⟩ :
      ∃ (f : ℝ → N) (r : ℝ) (ℓ : Path (w 0) (w 0)), ContMDiff 𝓘(ℝ) I.tangent ∞ f ∧
        Periodic f 1 ∧ 0 < r ∧ (∀ (t : ℝ) (k : ℤ), |t - k| ≤ r → f t = w 0) ∧
        (∀ t : unitInterval, ℓ t = f t) ∧
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) =
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ) :=
    exists_resting_loop (I := I.tangent) γ'
  have hγℓ' : Path.Homotopic.Quotient.mk γ = Path.Homotopic.Quotient.mk ℓ := hγℓ
  rw [hγℓ'] at hγ
  have hc : min c₁ r ∈ Set.Ioc 0 c₁ := ⟨lt_min hc₁ hr, min_le_left _ _⟩
  obtain ⟨h₀, e₀, e₀'⟩ := key _ hc (fun _ => w 0) (Path.refl (w 0)) contMDiff_const
    (fun _ => rfl) (fun _ _ _ => rfl) fun _ => rfl
  obtain ⟨h, e, e'⟩ := key _ hc f ℓ hf hfper
    (fun t k ht => hrest t k (ht.trans (min_le_right _ _))) hℓ
  set P := Path.Homotopic.Quotient.mk p with hP
  have cancel : ∀ X : Path.Homotopic.Quotient v₀ v₀,
      (P.trans ((P.symm.trans X).trans P)).trans P.symm = X := fun X => by
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
    rw [← Path.Homotopic.Quotient.trans_assoc P P.symm, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
  have hone : FundamentalGroup.fromPath (.mk ((p.trans (Path.refl (w 0))).trans p.symm)) =
      (1 : FundamentalGroup (NonzeroTangent I F) v₀) := by
    show Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.refl v₀
    simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  have hright : FundamentalGroup.fromPath
      (.mk ((p.trans ((Path.refl (w 0)).trans lw)).trans p.symm)) = g₁ := by
    rw [hg₂]
    simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  have hleft : FundamentalGroup.fromPath (.mk ((p.trans ℓ).trans p.symm)) = g₂ := by
    show Path.Homotopic.Quotient.mk _ = (g₂ : Path.Homotopic.Quotient v₀ v₀)
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm, hγ]
    exact cancel _
  have hprod : FundamentalGroup.fromPath (.mk ((p.trans (ℓ.trans lw)).trans p.symm)) =
      g₁ * g₂ := by
    rw [FundamentalGroup.mul_def, ← hleft, hg₂]
    show Path.Homotopic.Quotient.mk _ = (Path.Homotopic.Quotient.mk _).trans
      (Path.Homotopic.Quotient.mk _)
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc P.symm P, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  rw [hone] at e₀
  rw [hright] at e₀'
  rw [hleft] at e
  rw [hprod] at e'
  have d₀ := h₀.flipSign_splice hE hε
  have d := h.flipSign_splice hE hε
  rw [e₀, e₀'] at d₀
  rw [e, e'] at d
  rw [d, d₀]
  have arith : ∀ a b x : ℤˣ, -(a * x) * b = -(b * x) * b * (a * b) := by decide
  exact arith _ _ _

end Canon.Skein

end
