import Canon.Other.Proofs.Lemmas.Manifold.PointPushGroup
import Canon.Other.Proofs.Lemmas.Manifold.PointPush.Unique
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.Main
import Canon.Other.Proofs.Lemmas.GroupTheory.FreeGroupPairs
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.LoopDetection

/-!
# Mapping classes of the pointed standard surface are read on the loops

The fundamental group of the standard surface of genus at least two has trivial centre. So by
Baer's theorem a diffeomorphism that fixes the base point and conjugates the loops by a class is a
push along exactly that class, and two diffeomorphisms with one action on the loops are isotopic
holding the base point.

## Main results

* `Canon.StandardSurface.eq_one_of_forall_commute`: the centre is trivial;
* `Canon.StandardSurface.isPointPush_of_loopAction_eq`: inner actions come from pushes;
* `Canon.StandardSurface.isSmoothlyIsotopicToId_of_loopAction_eq`: the action decides the class.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g : ℕ}

/-- In a free group only the identity commutes with two generators. -/
private theorem eq_one_of_commute_of {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    {z : FreeGroup α} (ha : Commute z (FreeGroup.of a)) (hb : Commute z (FreeGroup.of b)) :
    z = 1 := by
  have key : ∀ c, Commute z (FreeGroup.of c) → ∃ n : ℤ, z = FreeGroup.of c ^ n := fun c hc => by
    obtain ⟨d, ⟨m, hm⟩, ⟨n, hn⟩⟩ := inCyclic_of_commute_of_isFreeGroup hc
    simp only at hm hn
    have hn1 : n * Multiplicative.toAdd (FreeGroup.lift
        (Pi.mulSingle c (Multiplicative.ofAdd (1 : ℤ))) d) = 1 := by
      have h := congrArg (fun w => Multiplicative.toAdd
        (FreeGroup.lift (Pi.mulSingle c (Multiplicative.ofAdd (1 : ℤ))) w)) hn
      simpa using h
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hn1 with rfl | rfl
    · exact ⟨m, by rw [← hn, zpow_one]; exact hm.symm⟩
    · exact ⟨-m, by rw [← hn, zpow_neg_one, inv_zpow', neg_neg]; exact hm.symm⟩
  obtain ⟨n, rfl⟩ := key a ha
  obtain ⟨m, hm⟩ := key b hb
  have h := congrArg (fun w => Multiplicative.toAdd
    (FreeGroup.lift (Pi.mulSingle a (Multiplicative.ofAdd (1 : ℤ))) w)) hm
  simp [Pi.mulSingle_eq_of_ne hab.symm] at h
  simp [h]

/-- In genus at least two only the trivial class commutes with all loop classes. -/
theorem eq_one_of_forall_commute (hg : 2 ≤ g) {z : FundamentalGroup (Surface g) (base g)}
    (hz : ∀ δ, Commute z δ) : z = 1 := by
  by_contra hne
  obtain ⟨W, hW⟩ := exists_upperHom g
  obtain ⟨φ, hb, -, -, hW1⟩ := exists_map_loopAction_ne_one hW hne
  have hb' : φ.symm (base g) = base g := by
    conv_lhs => rw [← hb]
    exact φ.symm_apply_apply _
  have hcomm : ∀ k : Fin g, Commute (W (loopAction φ hb z)) (FreeGroup.of k) := fun k => by
    have h : loopAction φ hb (loopAction φ.symm hb' ((loops g).x k)) = (loops g).x k := by
      rw [← loopAction_trans]
      refine Eq.trans ?_ (loopAction_refl ((loops g).x k))
      simp only [loopAction]
      congr 2
      exact ContinuousMap.ext fun p => φ.apply_symm_apply p
    have := ((hz (loopAction φ.symm hb' ((loops g).x k))).map (loopAction φ hb)).map W
    rwa [h, (hW k).1] at this
  exact hW1 (eq_one_of_commute_of (show (⟨0, by omega⟩ : Fin g) ≠ ⟨1, by omega⟩ by simp)
    (hcomm _) (hcomm _))

/-- A diffeomorphism fixing the base point that conjugates the loops by a class pushes the base
point along that class. -/
theorem isPointPush_of_loopAction_eq (hg : 2 ≤ g) (φ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g)
    (hb : φ (base g) = base g) {δ : FundamentalGroup (Surface g) (base g)}
    (h : ∀ γ, loopAction φ hb γ = δ * γ * δ⁻¹) : IsPointPush (base g) δ φ := by
  obtain ⟨q, hq⟩ : ∃ q : Path (base g) (base g), FundamentalGroup.fromPath (.mk q) = δ⁻¹ :=
    by
      generalize δ⁻¹ = e
      induction e using Path.Homotopic.Quotient.ind with
      | mk q => exact ⟨q, rfl⟩
  obtain ⟨F, G, hF, hG, hGF, hFG, -, h0, h1⟩ := Baer.isSmoothlyIsotopicToId_of_inner (by omega)
    φ.toHomeomorph ⟨φ.contMDiff, φ.symm.contMDiff⟩ (x := base g) (q.cast hb rfl) fun a => by
      have h' := h a
      rw [← inv_inv δ, ← hq] at h'
      have h'' : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) * loopAction φ hb a *
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))⁻¹ = a := by rw [h']; group
      refine Eq.trans ?_ h''
      induction a using Path.Homotopic.Quotient.ind with | mk α => ?_
      rw [loopAction, FundamentalGroup.mapOfEq_apply]
      exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => by
        simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply,
          Path.symm_apply]
        split_ifs <;> rfl))
  let Φ : ℝ → (Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g) := fun t =>
    { toFun := fun x => F (t, x)
      invFun := fun x => G (t, x)
      left_inv := hGF t
      right_inv := hFG t
      contMDiff_toFun := hF.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hG.comp (contMDiff_const.prodMk contMDiff_id) }
  let p : Path (base g) (base g) :=
    { toFun := fun t => F ((t : ℝ), base g)
      continuous_toFun := hF.continuous.comp (continuous_subtype_val.prodMk continuous_const)
      source' := h0 _
      target' := (h1 _).trans hb }
  have hp : IsPointPush (base g) (FundamentalGroup.fromPath (.mk p)) φ :=
    ⟨Φ, hF, h0, h1, fun t x hx => by simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx,
      p, fun _ => rfl, rfl⟩
  set z := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)
  have hzδ : δ⁻¹ * z = 1 := eq_one_of_forall_commute hg fun γ => by
    have e : z * γ * z⁻¹ = δ * γ * δ⁻¹ := (hp.mapOfEq_eq γ).symm.trans (h γ)
    rw [mul_inv_eq_iff_eq_mul] at e
    show δ⁻¹ * z * γ = γ * (δ⁻¹ * z)
    rw [mul_assoc, e]
    group
  rwa [← inv_mul_eq_one.1 hzδ] at hp

/-- Diffeomorphisms fixing the base point with one action on the loops are isotopic holding it. -/
theorem isSmoothlyIsotopicToId_of_loopAction_eq (hg : 2 ≤ g)
    (φ ψ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g) (hφ : φ (base g) = base g)
    (hψ : ψ (base g) = base g) (h : ∀ γ, loopAction φ hφ γ = loopAction ψ hψ γ) :
    IsSmoothlyIsotopicToId (𝓡 2) {base g} (φ.symm ∘ ψ) := by
  have hb : φ.symm (base g) = base g := by
    conv_lhs => rw [← hφ]
    exact φ.symm_apply_apply _
  have hpush : IsPointPush (base g) 1 (ψ.trans φ.symm) :=
    isPointPush_of_loopAction_eq hg _ (by simp [hψ, hb]) fun γ => by
      rw [loopAction_trans ψ φ.symm hψ hb, ← h, ← loopAction_trans φ φ.symm hφ hb]
      refine Eq.trans ?_ ((loopAction_refl γ).trans (by group))
      simp only [loopAction]
      congr 2
      exact ContinuousMap.ext fun p => φ.symm_apply_apply p
  exact PointPush.isSmoothlyIsotopicToId_symm_comp (base g)
    (φ := Diffeomorph.refl (𝓡 2) (Surface g) ∞) (γ := 1)
    ⟨fun _ => Diffeomorph.refl _ _ _, contMDiff_snd, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl,
      Path.refl _, fun _ => rfl, rfl⟩ hpush

end Canon.StandardSurface

end
