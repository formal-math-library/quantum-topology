/-
Curves representing one conjugacy class of the fundamental group are isotopic.
-/
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.FreeHomotopy
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SmoothLoop
import Canon.Other.Proofs.Lemmas.Skein.LoopClass
import Canon.Surface.Intersection
import Canon.Surface.Wajnryb.Proofs.Twists.Isotopic

/-!
# Curves with one class in the fundamental group

Two smooth simple closed curves of a compact oriented surface that represent, up to conjugation
and inversion, one element other than the identity of the fundamental group are isotopic.

## Main result

* `Surface.isotopicWithCompactSupport_of_loopRepresents`
-/

open Set Metric
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Surface

variable {S : Type*} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {x₀ : S}

omit [IsManifold (𝓡 2) ∞ S] [T2Space S] in
/-- A closed curve inside a closed disc of a chart represents only the identity. -/
theorem eq_one_of_loopRepresents_of_mem_disc {γ : ℝ → S} (hc : Continuous γ)
    (hp : Function.Periodic γ 1) {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    (he : closedBall 0 1 ⊆ e.target) (hγ : ∀ t, γ t ∈ e.symm '' closedBall 0 1)
    {a : FundamentalGroup S x₀} (ha : Canon.LoopRepresents γ a) : a = 1 := by
  have hsrc : ∀ t, γ t ∈ e.source ∧ e (γ t) ∈ closedBall 0 1 := fun t => by
    obtain ⟨v, hv, h⟩ := hγ t
    rw [← h, e.right_inv (he hv)]
    exact ⟨e.map_target (he hv), hv⟩
  have hec : Continuous fun t => e (γ t) :=
    continuous_iff_continuousAt.2 fun t => (e.continuousAt (hsrc t).1).comp hc.continuousAt
  let v : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun q =>
    (1 - (projIcc 0 1 zero_le_one q.1 : ℝ)) • e (γ q.2)
  have hv : ∀ q, v q ∈ e.target := fun q => he (by
    obtain ⟨h0, h1⟩ := (projIcc (0 : ℝ) 1 zero_le_one q.1).2
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have := mem_closedBall_zero_iff.1 (hsrc q.2).2
    nlinarith [norm_nonneg (e (γ q.2))])
  have hvc : Continuous v :=
    ((continuous_const.sub (continuous_subtype_val.comp
      (continuous_projIcc.comp continuous_fst))).smul (hec.comp continuous_snd))
  let H : C(ℝ × ℝ, S) := ⟨fun q => e.symm (v q), e.continuousOn_symm.comp_continuous hvc hv⟩
  have h0 : (fun t => H (0, t)) = γ := funext fun t => by
    show e.symm (v (0, t)) = γ t
    simp [v, e.left_inv (hsrc t).1]
  have h1 : (fun t => H (1, t)) = fun _ => e.symm 0 := funext fun t => by
    show e.symm (v (1, t)) = _
    simp [v]
  have hk := Canon.LoopRepresents.of_homotopy (H := H) (fun s t => by
    show e.symm (v (s, t + 1)) = e.symm (v (s, t))
    simp [v, hp t]) (h0.symm ▸ ha)
  rw [h1] at hk
  obtain ⟨ℓ, p, hℓ, rfl⟩ := hk
  obtain rfl : ℓ = Path.refl _ := Path.ext (funext fun t => hℓ t)
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl,
    Path.Homotopic.Quotient.mk_symm]
  exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.trans_symm _)

/-- **One class, one curve up to isotopy.** Smooth simple closed curves representing conjugate
elements other than the identity, or one the inverse of the other, are isotopic. -/
theorem isotopicWithCompactSupport_of_loopRepresents [CompactSpace S]
    (o : Manifold.Orientation (𝓡 2) S) (a b : Canon.SimpleClosedCurve (𝓡 2) S)
    {u v : FundamentalGroup S x₀} (ha : Canon.LoopRepresents a.toFun u)
    (hb : Canon.LoopRepresents b.toFun v) (huv : IsConj u v ∨ IsConj u v⁻¹) (hne : u ≠ 1) :
    IsotopicWithCompactSupport a.range b.range := by
  obtain ⟨ε, hε, hb'⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      Canon.LoopRepresents (fun s => b.toFun (ε * s)) u := by
    rcases huv with h | h
    · exact ⟨1, .inl rfl, by simpa using hb.of_isConj h.symm⟩
    · exact ⟨-1, .inr rfl, by simpa using (hb.reverse b.periodic).of_isConj h.symm⟩
  have hper : Function.Periodic (fun s => b.toFun (ε * s)) 1 := fun s => by
    rcases hε with rfl | rfl
    · simpa using b.periodic s
    · show b.toFun (-1 * (s + 1)) = b.toFun (-1 * s)
      rw [← b.periodic (-1 * (s + 1))]
      congr 1
      ring
  obtain ⟨H, hH, hH0, hH1⟩ := ha.exists_homotopy hb' a.periodic hper
  have hhom : LoopHomotopic a.toFun fun s => b.toFun (ε * s) :=
    ⟨H, H.continuous, hH0 0 le_rfl, hH1 1 le_rfl, hH⟩
  rcases exists_discs_or_exists_diffeomorph_isotopy o a b hε hhom with
    ⟨e, -, ⟨he, hr⟩, -⟩ | ⟨f, G, hG, hG0, hG1, hf⟩
  · exact (hne (eq_one_of_loopRepresents_of_mem_disc a.contMDiff_toFun.continuous a.periodic he
      (fun t => image_mono sphere_subset_closedBall
        (hr ▸ mem_range_self t : a.toFun t ∈ e.symm '' sphere 0 1)) ha)).elim
  · exact ⟨G, hG, hG0, ⟨univ, isCompact_univ, fun t x hx => (hx (mem_univ x)).elim⟩,
      by rw [hG1]; exact hf⟩

end Surface
