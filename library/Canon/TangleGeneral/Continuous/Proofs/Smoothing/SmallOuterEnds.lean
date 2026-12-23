import Canon.Bridge.Proofs.HigherBord.Smoothing.Intervals

/-!
# Smoothing outer ends by small affine changes of time

The affine changes of time which make the outer ends of a roomy family smooth can be chosen with
parameters in any open set of parameters which contains the trivial ones.  So whatever is open in
the changes of time is kept along the deformation.

## Main results

* `TangleGeneral.Continuous.exists_smoothOuterEnds_mem`
-/

open Set HigherBord
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Continuous

variable {n d m l : ℕ} {k : Fin d → ℕ} {F : Finset (Fin (l + 1))}
  {v : ExtSimplex l → FamilyMember d m k}

/-- **Outer ends become smooth by small affine changes of time**: their parameters stay in a
given open set containing the trivial ones. -/
theorem exists_smoothOuterEnds_mem (hv : IsMemberFamily n v) (hr : IsRoomyFamily v)
    (hF : IsSmoothOnFaces n F v) (O : Set (ExtSimplex l × ((Fin d → ℝ) × (Fin d → ℝ))))
    (hO : IsOpen O) (h0 : ∀ s, (s, (1, 0)) ∈ O) :
    ∃ a b : C(ExtSimplex l × unitInterval, Fin d → ℝ), (∀ q i, 0 < a q i) ∧
      (∀ s, a (s, 0) = 1 ∧ b (s, 0) = 0) ∧
      IsRoomyFamily (fun s ↦ (v s).affineTime (a (s, 1)) (b (s, 1))) ∧
      (∀ i, ExtSimplex.IsSmooth (fun s ↦ ((v s).affineTime (a (s, 1)) (b (s, 1))).lo i 0) ∧
        ExtSimplex.IsSmooth fun s ↦
          ((v s).affineTime (a (s, 1)) (b (s, 1))).hi i (Fin.last (k i))) ∧
      (∀ j ∈ F, ∀ (s : ExtSimplex l) (t : unitInterval), s.1 j = 0 →
        a (s, t) = 1 ∧ b (s, t) = 0) ∧
      ∀ q : ExtSimplex l × unitInterval, (q.1, (a q, b q)) ∈ O := by
  obtain ⟨G, rfl⟩ := hv
  -- the outer ends, and the change of time moving them to given ends
  let f : ExtSimplex l → (Fin d → ℝ) × (Fin d → ℝ) := fun s ↦
    (fun i ↦ G.grid.lo i 0 s, fun i ↦ G.grid.hi i (Fin.last (k i)) s)
  have hlt : ∀ s i, (f s).1 i < (f s).2 i := fun s i ↦
    (G.grid.lo_lt_hi i 0 s).trans_le (G.grid.monotone_hi i s (Fin.zero_le _))
  have hden : ∀ s i, (f s).2 i - (f s).1 i ≠ 0 := fun s i ↦ (sub_pos.2 (hlt s i)).ne'
  have hf : Continuous f := (continuous_pi fun i ↦ (G.grid.lo i 0).continuous).prodMk
    (continuous_pi fun i ↦ (G.grid.hi i (Fin.last (k i))).continuous)
  let ab : ExtSimplex l × ((Fin d → ℝ) × (Fin d → ℝ)) → (Fin d → ℝ) × (Fin d → ℝ) := fun p ↦
    (fun i ↦ (p.2.2 i - p.2.1 i) / ((f p.1).2 i - (f p.1).1 i),
      fun i ↦ p.2.1 i - (p.2.2 i - p.2.1 i) / ((f p.1).2 i - (f p.1).1 i) * (f p.1).1 i)
  have hab : Continuous ab := by
    have hq : ∀ i, Continuous fun p : ExtSimplex l × ((Fin d → ℝ) × (Fin d → ℝ)) ↦
        (p.2.2 i - p.2.1 i) / ((f p.1).2 i - (f p.1).1 i) := fun i ↦
      Continuous.div (by fun_prop) (by fun_prop) fun p ↦ hden p.1 i
    exact (continuous_pi hq).prodMk (continuous_pi fun i ↦
      Continuous.sub (by fun_prop) ((hq i).mul (by fun_prop)))
  have hab₀ : ∀ s, ab (s, f s) = (1, 0) := fun s ↦ by
    refine Prod.ext (funext fun i ↦ div_self (hden s i)) (funext fun i ↦ ?_)
    change (f s).1 i - ((f s).2 i - (f s).1 i) / ((f s).2 i - (f s).1 i) * (f s).1 i = 0
    rw [div_self (hden s i), one_mul, sub_self]
  let P : Set (ExtSimplex l × ((Fin d → ℝ) × (Fin d → ℝ))) :=
    {p | ∀ i, p.2.1 i < p.2.2 i} ∩ (fun p ↦ (p.1, ab p)) ⁻¹' O
  have hP : IsOpen P := by
    refine IsOpen.inter ?_ (hO.preimage (continuous_fst.prodMk hab))
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (by fun_prop) (by fun_prop)
  obtain ⟨f', hf', heq, hseg⟩ := exists_smooth_approximation_faces F hf (fun j hj γ hγ hγj ↦
    (contDiff_pi.2 fun i ↦ (contDiff_endpoint_comp hF hj hγ hγj i 0).1).prodMk
      (contDiff_pi.2 fun i ↦ (contDiff_endpoint_comp hF hj hγ hγj i (Fin.last (k i))).2))
    hP fun s ↦ ⟨hlt s, by simpa [hab₀] using h0 s⟩
  let c : ExtSimplex l × unitInterval → (Fin d → ℝ) × (Fin d → ℝ) :=
    fun q ↦ f q.1 + (q.2 : ℝ) • (f' q.1 - f q.1)
  have hc : Continuous c := (hf.comp continuous_fst).add
    ((continuous_subtype_val.comp continuous_snd).smul
      (((continuous_of_isSmooth hf').comp continuous_fst).sub (hf.comp continuous_fst)))
  have habc : Continuous fun q ↦ ab (q.1, c q) := hab.comp (continuous_fst.prodMk hc)
  let a : C(ExtSimplex l × unitInterval, Fin d → ℝ) := ⟨_, habc.fst⟩
  let b : C(ExtSimplex l × unitInterval, Fin d → ℝ) := ⟨_, habc.snd⟩
  have ha : ∀ q i, 0 < a q i := fun q i ↦
    div_pos (sub_pos.2 ((hseg q.1 (q.2 : ℝ) q.2.2).1 i)) (sub_pos.2 (hlt q.1 i))
  have hfix : ∀ q, c q = f q.1 → a q = 1 ∧ b q = 0 := fun q hq ↦ by
    have : ab (q.1, c q) = (1, 0) := by rw [hq, hab₀]
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  have hend : ∀ q i, a q i * (f q.1).1 i + b q i = (c q).1 i ∧
      a q i * (f q.1).2 i + b q i = (c q).2 i := fun q i ↦ by
    have h : a q i * ((f q.1).2 i - (f q.1).1 i) = (c q).2 i - (c q).1 i :=
      div_mul_cancel₀ _ (hden q.1 i)
    have hb : b q i = (c q).1 i - a q i * (f q.1).1 i := rfl
    constructor <;> linarith
  refine ⟨a, b, ha, fun s ↦ hfix _ (by simp [c]), ?_, fun i ↦ ?_,
    fun j hj s t hs ↦ hfix _ (by simp [c, heq j hj s hs]), fun q ↦ (hseg q.1 _ q.2.2).2⟩
  · exact hr.affineTime (a.comp ⟨fun s ↦ (s, 1), by fun_prop⟩)
      (b.comp ⟨fun s ↦ (s, 1), by fun_prop⟩) fun s i ↦ ha _ i
  · obtain ⟨g, hg, hgf⟩ := hf'
    have hc₁ : ∀ s, c (s, 1) = f' s := fun s ↦ by simp [c]
    refine ⟨⟨fun x ↦ (g x).1 i, (contDiff_apply ℝ ℝ i).comp (contDiff_fst.comp hg), fun s ↦ ?_⟩,
      ⟨fun x ↦ (g x).2 i, (contDiff_apply ℝ ℝ i).comp (contDiff_snd.comp hg), fun s ↦ ?_⟩⟩
    · exact ((congrArg (fun p ↦ p.1 i) (hgf s)).trans
        (congrArg (fun p ↦ p.1 i) (hc₁ s).symm)).trans (hend (s, 1) i).1.symm
    · exact ((congrArg (fun p ↦ p.2 i) (hgf s)).trans
        (congrArg (fun p ↦ p.2 i) (hc₁ s).symm)).trans (hend (s, 1) i).2.symm

end TangleGeneral.Continuous
