/-
The toolkit of a marked surface from the laws of twists and the lemmas on crossings.
-/
import Canon.Lemmas.NormalSurfaces.Conjugacy.Filled.Pieces
import Canon.Lemmas.NormalSurfaces.Conjugacy.Sweep.Twist.Complete
import Canon.Lemmas.NormalSurfaces.Conjugacy.Sweep.Twist.Joined
import Canon.Lemmas.NormalSurfaces.Conjugacy.Sweep.Twist.Short
import Canon.Surface.ConjugacyProblem.Proofs.Filled.Fields
import Canon.Surface.ConjugacyProblem.Proofs.Model.Curves
import Canon.Surface.ConjugacyProblem.Proofs.Segment.Systole

/-!
# The toolkit of a marked surface

The number of the toolkit is one for the steps of a ball, a square of that of a multicurve, and
its bound is one iterate of the bound of the laws of twists.

## Main results

* `NormalSurfaces.Conjugacy.MarkedSurface.exists_toolkit`: the toolkit.
-/

noncomputable section

open Set Canon Surface
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace NormalSurfaces.Conjugacy.MarkedSurface

variable {G : ℕ} (M : MarkedSurface G)

/-- The toolkit from the laws of twists and the weights. -/
theorem exists_toolkit (F₀ : Finset M.Curve) {H : ℕ} {f : ℕ → ℕ}
    {d : M.Curve → M.Curve → M.Curve → ℤ} (hH : 3 * G - 3 ≤ H)
    (L : TwistLaws (M.curveData F₀) H f d)
    (hweight : ∀ a c, (M.curveData F₀).weight ((M.curveData F₀).family a) c ≤
      f H * (M.curveData F₀).len a c) :
    ∃ T : Toolkit (MulAut (SurfaceGroup G)) M.Curve ((H + 1) ^ 2 + H) (f^[60 + 3 * H]),
      T.toCurveData = M.curveData F₀ := by
  set D := M.curveData F₀ with hD
  set k := 60 + 3 * H
  have hHH : H ≤ (H + 1) ^ 2 + H := Nat.le_add_left _ _
  have hcard : ∀ C, D.IsMulti C → C.card ≤ H := fun C h => (card_le F₀ h).trans hH
  have hk : ∀ {j} (N), j ≤ k → f^[j] N ≤ f^[k] N := fun N hj =>
    L.iterate_le_iterate hj le_rfl
  have hf : ∀ N, f N ≤ f^[k] N := fun N => hk (j := 1) N (by omega)
  have hsys : ∀ N, 2 * (2 * N + 1) ^ 2 ≤ f^[k] N := fun N => by
    have h0 : 2 * N + 2 ≤ f N := by
      have := (L.op_le_f (le_refl N) (le_refl N)).2.2
      omega
    have h1 : (2 * N + 1) ^ 2 ≤ f^[2] N :=
      ((L.op_le_f (show 2 * N + 1 ≤ f N by omega) (show 2 ≤ f N by omega)).1).trans_eq rfl
    have h2 : 2 ≤ f^[2] N := le_trans (show 2 ≤ f N by omega) (L.le_f _)
    exact (L.op_le_f h2 h1).2.1.trans ((Function.iterate_succ_apply' f 2 N).symm.le.trans
      (hk N (by omega)))
  have hfH : f H ≤ f^[k] ((H + 1) ^ 2 + H) := (L.mono_f hHH).trans (hf _)
  refine ⟨{ toCurveData := D
            le_f := L.le_iterate k
            mono_f := L.mono_f.iterate k
            op_le_f := fun {x y N} hx hy => ?_
            small_mono := L.small_mono
            small_inv := L.small_inv
            len_smul := L.len_smul
            one_le_len := L.one_le_len
            len_mul_le := L.len_mul_le
            inter_comm := M.inter_comm
            inter_smul := M.inter_smul
            isMulti_iff := fun _ => Iff.rfl
            card_le := fun h => (hcard _ h).trans hHH
            weight_le := fun a c => (hweight a c).trans (Nat.mul_le_mul_right _ hfH)
            len_le_weight := fun a c => (L.len_le_weight a c).trans (Nat.mul_le_mul_right _ hfH)
            exists_pieces := fun {C} hC => ?_
            inter_le_of_systole := fun {C c e} F F' u v σ {R N} hC hc hl hσ hleast h₁ h₂ hR hN =>
              (M.inter_le_of_systole F₀ F F' u v σ hc hl hσ hleast h₁ h₂ hR).trans (hsys N)
            exists_short := fun {r φ N C a c} hN hC ha hc =>
              (L.exists_short (hHH.trans hN) hC.1 ha.2 hc).imp fun e he =>
                ⟨he.1, he.2.trans (hk N (by omega))⟩
            fills_or_exists_system := fun {r φ C} P hC hoff hmeet => ?_
            exists_complete := fun {r φ N C a} P hN hC hdisp hP hF hPc hPP hPφ => ?_
            joined_of_fills := fun {r φ N C a b} P hN hC ha hb hP hF hPc hlen => ?_ }, rfl⟩
  · obtain ⟨h1, h2, h3⟩ := L.op_le_f hx hy
    exact ⟨h1.trans (hf _), h2.trans (hf _), h3.trans (hf _)⟩
  · obtain ⟨Q, hQ, hQ'⟩ := D.exists_pieces_of_card_le M.inter_comm M.inter_self
      (fun _ => Iff.rfl) hcard hC
    exact ⟨Q, hQ.trans hHH, hQ'⟩
  · rcases CurveData.fills_or_exists_isSystem (D := D) M.inter_comm M.inter_smul (fun _ => Iff.rfl)
      M.inter_self hcard (exists_isBoundaryFamily F₀) le_rfl P hC hoff hmeet with
      h | ⟨C', h₁, h₂, h₃, h₄⟩
    · exact Or.inl h
    · refine Or.inr ⟨C', h₁, h₂, h₃, fun x hx hxC e => (h₄ x hx hxC e).trans
        (Nat.mul_le_mul_right _ ?_)⟩
      exact le_trans (by simpa using (L.op_le_f (Nat.zero_le _) (Nat.zero_le _)).2.2) (hf _)
  · obtain ⟨m, hm, hlen⟩ := L.exists_complete (hHH.trans hN) hC hdisp hP hF hPc hPP hPφ
    refine ⟨m, ⟨fun i => L.small_mono (hm.1 i) (hk N (by omega)),
      fun c hc => (hm.2 c hc).trans (hk N (by omega))⟩,
      fun e he he' => (hlen e he he').trans (hk N (by omega))⟩
  · have hJ := L.joined_of_fills (hHH.trans hN) hC ha hb hP hF hPc hlen
    have hle := hk (j := 38) N (by omega)
    clear hb hlen
    induction hJ with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h ih =>
      refine ih.tail ?_
      exact ⟨⟨fun i => L.small_mono (h.1.1 i) hle, fun c hc => (h.1.2 c hc).trans hle⟩,
        ⟨fun i => L.small_mono (h.2.1.1 i) hle, fun c hc => (h.2.1.2 c hc).trans hle⟩,
        L.small_mono h.2.2 hle⟩

end NormalSurfaces.Conjugacy.MarkedSurface

end
