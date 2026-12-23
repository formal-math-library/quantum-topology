import Canon.Other.Proofs.Lemmas.Skein.Finiteness.Criterion
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.PieceVariation
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.OpenPiece

/-!
# Families of pieces in an open piece

A family of pieces of framed curves with unit parts in an open subset is a family of pieces of
that open submanifold. So it gives links there, their isotopies and bounds on their variation.
-/

noncomputable section

open Set Function Bundle Filter
open scoped Manifold ContDiff Topology

namespace Canon.IsPieceFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*} {succ : Equiv.Perm ι} {P : ι → ℝ × ℝ → TangentBundle I M}
  {U : TopologicalSpace.Opens M}

/-- Pieces whose unit parts lie in an open subset are pieces of that open submanifold. -/
theorem exists_lift (h : IsPieceFamily succ P)
    (hU : ∀ p s, ∀ τ ∈ Icc (0 : ℝ) 1, (P p (s, τ)).proj ∈ U) :
    ∃ P' : ι → ℝ × ℝ → TangentBundle I U, IsPieceFamily succ P' ∧
      ∀ p s, ∀ τ ∈ Ioo (-(1 / 3) : ℝ) (4 / 3),
        tangentMap I I (Subtype.val : U → M) (P' p (s, τ)) = P p (s, τ) := by
  have hdom : ∀ p s, ∀ τ ∈ Ioo (-(1 / 3) : ℝ) (4 / 3), (P p (s, τ)).proj ∈ U := by
    intro p s τ hτ
    rcases lt_or_ge τ 0 with h0 | h0
    · rw [← succ.apply_symm_apply p, ← h.next _ s τ (abs_lt.2 ⟨hτ.1, by linarith⟩)]
      exact hU _ s _ ⟨by linarith [hτ.1], by linarith⟩
    rcases le_or_gt τ 1 with h1 | h1
    · exact hU p s τ ⟨h0, h1⟩
    · rw [show τ = 1 + (τ - 1) by ring,
        h.next p s (τ - 1) (abs_lt.2 ⟨by linarith, by linarith [hτ.2]⟩)]
      exact hU _ s _ ⟨by linarith, by linarith [hτ.2]⟩
  rcases isEmpty_or_nonempty U with he | he
  · have : IsEmpty ι := ⟨fun p => he.elim ⟨_, hU p 0 0 ⟨le_rfl, zero_le_one⟩⟩⟩
    exact ⟨isEmptyElim, ⟨isEmptyElim, isEmptyElim, isEmptyElim,
      fun _ p => isEmptyElim p⟩, isEmptyElim⟩
  set v := tangentMap I I (Subtype.val : U → M)
  set r : M → U := invFun Subtype.val
  have hrval : ∀ x : U, r x = x := leftInverse_invFun Subtype.val_injective
  have hrs : ContMDiffOn I I ∞ r U := fun x hx => by
    refine ContMDiffAt.contMDiffWithinAt ((contMDiffAt_subtype_iff (x := ⟨x, hx⟩)).1 ?_)
    rw [show (fun y : U => r y) = id from funext hrval]
    exact contMDiffAt_id
  have hmap : ∀ z : TangentBundle I M, z.proj ∈ U → v (tangentMap I I r z) = z := fun z hz => by
    have h1 : MDifferentiableAt I I r z.proj :=
      ((hrs z.proj hz).contMDiffAt (U.isOpen.mem_nhds hz)).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt I I (Subtype.val : U → M) (r z.proj) :=
      contMDiff_subtype_val.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) _
    show tangentMap I I _ (tangentMap I I r z) = z
    rw [← tangentMap_comp_at z h2 h1]
    have hv : Subtype.val ∘ r =ᶠ[𝓝 z.proj] id :=
      eventually_of_mem (U.isOpen.mem_nhds hz) fun y hy => congrArg Subtype.val (hrval ⟨y, hy⟩)
    rw [tangentMap, hv.mfderiv_eq, hv.self_of_nhds, mfderiv_id]
    rfl
  have hon : ContMDiffOn I.tangent I.tangent ∞ (tangentMap I I r)
      (TotalSpace.proj ⁻¹' (U : Set M)) :=
    (hrs.contMDiffOn_tangentMapWithin le_rfl U.isOpen.uniqueMDiffOn).congr fun z hz =>
      (tangentMapWithin_eq_tangentMap (U.isOpen.uniqueMDiffWithinAt hz)
        (((hrs z.proj hz).contMDiffAt (U.isOpen.mem_nhds hz)).mdifferentiableAt (by simp))).symm
  set P' : ι → ℝ × ℝ → TangentBundle I U := fun p x => tangentMap I I r (P p x)
  have hval : ∀ p s, ∀ τ ∈ Ioo (-(1 / 3) : ℝ) (4 / 3), v (P' p (s, τ)) = P p (s, τ) :=
    fun p s τ hτ => hmap _ (hdom p s τ hτ)
  refine ⟨P', ⟨fun p => hon.comp (h.smooth p) fun x hx => hdom p x.1 x.2 hx.2,
    fun p s τ hτ => congrArg (tangentMap I I r) (h.next p s τ hτ),
    fun p s τ hτ => ?_, fun s p q σ hσ τ hτ e => ?_⟩, hval⟩
  · have hτ' : τ ∈ Ioo (-(1 / 3) : ℝ) (4 / 3) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    set γ : ℝ → U := fun u => (P' p (s, u)).proj
    have hev : Subtype.val ∘ γ =ᶠ[𝓝 τ] fun u => (P p (s, u)).proj :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hτ') fun u hu =>
        congrArg (fun z : TangentBundle I M => z.proj) (hval p s u hu)
    have hdγ : MDifferentiableAt 𝓘(ℝ) I γ τ := by
      have hsm : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun x => (P' p x).proj) (s, τ) :=
        ((Bundle.contMDiff_proj (IB := I) (TangentSpace I : U → Type _)).contMDiffAt.comp _
          ((hon.comp (h.smooth p) fun x hx => hdom p x.1 x.2 hx.2).contMDiffAt
            ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hτ'⟩)))
      exact (hsm.comp τ (contDiff_prodMk_right s).contMDiff.contMDiffAt).mdifferentiableAt (by simp)
    have hind := h.independent p s τ hτ
    have hp : (P p (s, τ)) = v (P' p (s, τ)) := (hval p s τ hτ').symm
    have hvel : HEq (curveVelocity I (fun u => (P p (s, u)).proj) τ)
        (mfderiv I I (Subtype.val : U → M) (γ τ) (curveVelocity I γ τ)) := by
      refine heq_of_eq ?_
      rw [curveVelocity, ← hev.mfderiv_eq,
        mfderiv_comp τ (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)) hdγ]
      rfl
    rw [LinearIndependent.pair_iff] at hind ⊢
    intro x y hxy
    refine hind x y ?_
    have hmfd := congrArg (mfderiv I I (Subtype.val : U → M) (γ τ)) hxy
    rw [map_add, map_smul, map_smul, map_zero] at hmfd
    have h2 : (P p (s, τ)).2 = mfderiv I I (Subtype.val : U → M) (γ τ) (P' p (s, τ)).2 := by
      rw [hp]
      rfl
    rw [eq_of_heq hvel, h2]
    exact hmfd
  · refine h.injective s p q σ hσ τ hτ ?_
    rw [← hval p s σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩,
      ← hval q s τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩]
    exact congrArg Subtype.val e

/-- Pieces in an open subset close up to links of it with the same framed points; those at the
first and the last parameter are isotopic there, and they vary at most at the rate of the
pieces. -/
theorem exists_pieceLink [FiniteDimensional ℝ E] [Finite ι] (h : IsPieceFamily succ P)
    (hU : ∀ p s, ∀ τ ∈ Icc (0 : ℝ) 1, (P p (s, τ)).proj ∈ U) :
    ∃ L : ℝ → FramedLink I U,
      (∀ s, (Skein.pieceLink (L s)).support = ⋃ p, (fun τ => P p (s, τ)) '' Icc 0 1) ∧
      (T2Space M → (L 0).IsIsotopic (L 1)) ∧
      ∀ s (g : M → ℝ) (B : ℝ),
        (∀ p, ∀ τ ∈ Ico (0 : ℝ) 1, |deriv (fun u => g (P p (s, u)).proj) τ| ≤ B) →
        0 ≤ B → (Skein.pieceLink (L s)).variation g ≤ Nat.card ι * B := by
  obtain ⟨P', hP', hval⟩ := h.exists_lift hU
  choose L hL hvar using fun s => hP'.exists_framedLink_variation_le s
  refine ⟨L, fun s => ?_, fun _ => hP'.isIsotopic (hL 0) (hL 1), fun s g B hB hB0 => ?_⟩
  · rw [Skein.pieceLink, FramedLink.support_map, hL, image_iUnion]
    refine iUnion_congr fun p => ?_
    rw [image_image]
    exact image_congr fun τ hτ => hval p s τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  · rw [Skein.pieceLink, FramedLink.variation_map]
    refine hvar s _ B (fun p τ hτ => ?_) hB0
    refine le_of_eq_of_le (congrArg abs (EventuallyEq.deriv_eq ?_)) (hB p τ hτ)
    refine eventually_of_mem (isOpen_Ioo.mem_nhds
      (show τ ∈ Ioo (-(1 / 3) : ℝ) (4 / 3) from ⟨by linarith [hτ.1], by linarith [hτ.2]⟩))
      fun u hu => ?_
    exact congrArg (fun z : TangentBundle I M => g z.proj) (hval p s u hu)

end Canon.IsPieceFamily

end
