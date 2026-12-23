import Canon.Skein.CharacterVariety.Universal.GoldmanBracket
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.Instances.Real

open Set unitInterval Matrix
open scoped MatrixGroups Manifold TensorProduct

namespace Skein

section Goldman

local notation "𝚺" g:max => Canon.Skein.FiniteTypeSurface.Carrier ⟨g, ∅⟩

variable {g : ℕ} {x₀ : 𝚺 g} {φ : FundamentalGroup (𝚺 g) x₀ ≃* SurfaceGroup g}
  (B : GoldmanBracket g φ)

/-- Leibniz forces `{x, 1} = 0`. -/
theorem GoldmanBracket.bracket_one (x : ReducedCharacterRing ℂ 2 (SurfaceGroup g)) :
    B.bracket x 1 = 0 := by
  simpa using B.leibniz x 1 1

/-- Antisymmetry forces `{x, x} = 0` (over `ℂ`). -/
theorem GoldmanBracket.bracket_self (x : ReducedCharacterRing ℂ 2 (SurfaceGroup g)) :
    B.bracket x x = 0 := by
  have h2 : (2 : ℂ) • B.bracket x x = 0 := by
    rw [two_smul]; nth_rewrite 1 [B.antisymm x x]; exact neg_add_cancel _
  calc B.bracket x x = (2⁻¹ : ℂ) • ((2 : ℂ) • B.bracket x x) := by rw [smul_smul]; norm_num
    _ = 0 := by rw [h2, smul_zero]

/-- Goldman's formula at a single positive crossing `α(s) = β(t)` (as for `a₁, b₁` on the torus):
`{t_α, t_β} = t_{α_s β_t} - ½ t_α t_β`. -/
theorem GoldmanBracket.bracket_of_single_crossing (α β : C(Circle, 𝚺 g))
    (h : Canon.Skein.IsTransversePair α β) (s t : Circle)
    (hst : {p : Circle × Circle | α p.1 = β p.2} = {(s, t)})
    (hpos : Canon.Skein.crossingSign α β s t = 1) :
    B.bracket (goldmanTrace φ (Canon.Skein.loopPath α)) (goldmanTrace φ (Canon.Skein.loopPath β)) =
      goldmanCrossingTrace φ α β s t - (2⁻¹ : ℂ) •
        (goldmanTrace φ (Canon.Skein.loopPath α) * goldmanTrace φ (Canon.Skein.loopPath β)) := by
  have hf : h.1.toFinset = {(s, t)} := by ext; simp [hst]
  rw [B.goldman α β h, hf, Finset.sum_singleton, hpos]
  simp

/-- `SurfaceGroup 0` is trivial. -/
private theorem surfaceGroup_zero_subsingleton : Subsingleton (SurfaceGroup 0) := by
  have hw : ∀ w : FreeGroup (Fin 0 ⊕ Fin 0), w = 1 := fun w =>
    FreeGroup.induction_on w rfl (fun a => isEmptyElim a) (fun a _ => isEmptyElim a)
      (fun x y hx hy => by rw [hx, hy, one_mul])
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := PresentedGroup.mk_surjective _ x
  obtain ⟨b, rfl⟩ := PresentedGroup.mk_surjective _ y
  rw [hw a, hw b]

/-- `t_1 = 2`. -/
private theorem traceFunction_one {G : Type} [Group G] :
    traceFunction ℂ 2 G 1 = 2 := by
  have : characterTrace ℂ 2 G 1 = 2 := Subtype.ext (by
    simp only [characterTrace, map_one, SpecialLinearGroup.coe_one, trace_one, Fintype.card_fin]
    exact (map_ofNat (characterRing ℂ 2 G).val 2).symm)
  rw [traceFunction, this, map_ofNat]

open Classical in
/-- In genus `0` every loop trace is `2` (or `0` off the component of `x₀`). -/
private theorem goldmanTrace_genus_zero {x₀ : 𝚺 0}
    (φ : FundamentalGroup (𝚺 0) x₀ ≃* SurfaceGroup 0) {y : 𝚺 0} (ξ : Path y y) :
    goldmanTrace φ ξ = if Joined x₀ y then 2 else 0 := by
  have := surfaceGroup_zero_subsingleton
  unfold goldmanTrace
  split_ifs
  · rw [Subsingleton.elim (φ _) 1, traceFunction_one]
  · rfl

open Classical in
/-- Degenerate case: on the sphere `Σ₀` the zero bracket satisfies Goldman's formula. -/
theorem goldmanBracket_genus_zero_nonempty {x₀ : 𝚺 0}
    (φ : FundamentalGroup (𝚺 0) x₀ ≃* SurfaceGroup 0) : Nonempty (GoldmanBracket 0 φ) := by
  refine ⟨⟨0, by simp, by simp, by simp, fun α β h => ?_⟩⟩
  have hα : ∀ u, Joined (α 1) (α u) := fun u =>
    (PathConnectedSpace.joined 1 u).map α.continuous
  have hβ : ∀ u, Joined (β 1) (β u) := fun u =>
    (PathConnectedSpace.joined 1 u).map β.continuous
  refine (Finset.sum_eq_zero fun p hp => ?_).symm
  have hp' : α p.1 = β p.2 := h.1.mem_toFinset.1 hp
  have hc : goldmanCrossingTrace φ α β p.1 p.2 = if Joined x₀ (α 1) then 2 else 0 := by
    rw [goldmanCrossingTrace, dif_pos hp', goldmanTrace_genus_zero]
    refine if_congr ⟨fun hj => hj.trans (by simpa using (hα p.1).symm),
      fun hj => hj.trans (by simpa using hα p.1)⟩ rfl rfl
  have hb : (if Joined x₀ (β 1) then (2 : ReducedCharacterRing ℂ 2 (SurfaceGroup 0)) else 0) =
      if Joined x₀ (α 1) then 2 else 0 :=
    if_congr ⟨fun hj => (hj.trans (hβ p.2)).trans (hp' ▸ (hα p.1).symm),
      fun hj => (hj.trans (hα p.1)).trans (hp' ▸ (hβ p.2).symm)⟩ rfl rfl
  rw [hc, goldmanTrace_genus_zero, goldmanTrace_genus_zero]
  rw [hb]
  split_ifs
  · rw [show (2 : ReducedCharacterRing ℂ 2 (SurfaceGroup 0)) * 2 = (2 : ℂ) • 2 by
      rw [ofNat_smul_eq_nsmul (R := ℂ), two_nsmul, two_mul], smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul, sub_self, smul_zero]
  · simp

end Goldman

end Skein

