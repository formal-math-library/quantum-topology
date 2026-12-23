import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.Windows
import Canon.Other.Proofs.Lemmas.Manifold.Link.Motion
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy

/-!
# Motions of a surface from motions of the plane

A motion of the plane fixed outside a compact set extends along a window by the identity to a
motion of the surface, and motions with disjoint supports combine.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

namespace LinkMotion

/-- A motion keeps the set outside which it is fixed. -/
lemma mapsTo_of_fixed (T : LinkMotion I F) {K : Set F}
    (h : ∀ s, ∀ x ∉ K, T.toFun s x = x) (s : ℝ) : MapsTo (T.toFun s) K K := fun x hx =>
  by_contra fun hn => hn <| by
    rw [(LeftInverse.injective (T.left_inv s)) (h s _ hn)]
    exact hx

/-- Motions fixed outside disjoint sets combine into one that agrees with each on its set. -/
theorem exists_combination {k : ℕ} (K : Fin k → Set F) (hd : Pairwise (Disjoint on K))
    (T : Fin k → LinkMotion I F) (h : ∀ j s, ∀ x ∉ K j, (T j).toFun s x = x) :
    ∃ S : LinkMotion I F, (∀ s, ∀ x ∉ ⋃ j, K j, S.toFun s x = x) ∧
      ∀ j s, ∀ x ∈ K j, S.toFun s x = (T j).toFun s x := by
  induction k with
  | zero => exact ⟨LinkMotion.refl (M := F) (J := I), fun _ _ _ => rfl, fun j => j.elim0⟩
  | succ k ih =>
    obtain ⟨S, hS, hSK⟩ := ih (fun j => K j.succ)
      (fun a b hab => hd fun e => hab (Fin.succ_injective _ e)) (fun j => T j.succ)
      fun j => h j.succ
    refine ⟨S.trans (T 0), fun s x hx => ?_, fun j s x hx => ?_⟩
    · show (T 0).toFun s (S.toFun s x) = x
      rw [hS s x fun hm => ?_, h 0 s x fun hm => hx (mem_iUnion.2 ⟨0, hm⟩)]
      obtain ⟨j, hj⟩ := mem_iUnion.1 hm
      exact hx (mem_iUnion.2 ⟨j.succ, hj⟩)
    · show (T 0).toFun s (S.toFun s x) = _
      induction j using Fin.cases with
      | zero =>
        rw [hS s x fun hm => ?_]
        obtain ⟨j, hj⟩ := mem_iUnion.1 hm
        exact (hd (Fin.succ_ne_zero j).symm).notMem_of_mem_left hx hj
      | succ j =>
        rw [hSK j s x hx]
        exact h 0 s _ ((hd (Fin.succ_ne_zero j)).notMem_of_mem_left
          ((T j.succ).mapsTo_of_fixed (h j.succ) s hx))

end LinkMotion

variable [FiniteDimensional ℝ E] [T2Space F]

/-- A motion of the plane fixed outside a compact set gives a motion of the surface that moves
the window in the same way and is fixed outside the image of the set. -/
theorem IsSurfaceWindow.exists_motion {φ : ℝ × ℝ → F} (hφ : IsSurfaceWindow I φ)
    (hE : Module.finrank ℝ E = 2) (T : LinkMotion 𝓘(ℝ, ℂ) ℂ) {C : Set ℂ} (hC : IsCompact C)
    (hT : ∀ s, ∀ z ∉ C, T.toFun s z = z) :
    ∃ S : LinkMotion I F,
      (∀ s, ∀ x ∉ (φ ∘ Complex.equivRealProdCLM) '' C, S.toFun s x = x) ∧
      ∀ s z, S.toFun s (φ (Complex.equivRealProdCLM z)) =
        φ (Complex.equivRealProdCLM (T.toFun s z)) := by
  set e := Complex.equivRealProdCLM
  set ψ : ℂ → F := φ ∘ e
  have hψ : ContMDiff 𝓘(ℝ, ℂ) I ∞ ψ := hφ.1.comp e.contDiff.contMDiff
  have hψe : IsOpenEmbedding ψ := (hφ.isOpenEmbedding hE).comp e.toHomeomorph.isOpenEmbedding
  have hψb : ∀ z, Bijective (mfderiv 𝓘(ℝ, ℂ) I ψ z) := fun z => by
    have he : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) e z = (e : ℂ →L[ℝ] ℝ × ℝ) := by
      rw [mfderiv_eq_fderiv, e.fderiv]
    rw [mfderiv_comp z ((hφ.1 _).mdifferentiableAt (by simp))
      ((e.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)), he]
    exact (hφ.bijective_mfderiv hE (e z)).comp e.bijective
  have hinv : ∀ s, ∀ z ∉ C, T.invFun s z = z := fun s z hz => by
    conv_lhs => rw [← hT s z hz]
    exact T.left_inv s z
  have hsmooth : ∀ {g : ℝ → ℂ → ℂ}, ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × ℂ => g q.1 q.2) → ContDiff ℝ ∞ fun q : ℝ × ℂ => g q.1 q.2 := fun h => by
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff] at h
  have hfix : ∀ {g : ℝ → ℂ → ℂ}, (∀ s, ∀ z ∉ C, g s z = z) → ∀ s, ∀ x ∉ ψ '' C,
      extendById ψ (g s) x = x := fun hg s x hx => extendById_of_notMem hψe hg hx
  have hcancel : ∀ {P Q : ℝ → ℂ → ℂ}, (∀ s q, P s (Q s q) = q) → ∀ s x,
      extendById ψ (P s) (extendById ψ (Q s) x) = x := fun {P Q} h s x => by
    by_cases hx : x ∈ range ψ
    · obtain ⟨q, rfl⟩ := hx
      rw [extendById_apply hψe.injective, extendById_apply hψe.injective, h]
    · simp only [extendById, extend_apply' _ _ _ hx, id]
  refine ⟨{
    toFun := fun s => extendById ψ (T.toFun s)
    invFun := fun s => extendById ψ (T.invFun s)
    contMDiff_toFun := contMDiff_extendById hψ hψe hψb (hsmooth T.contMDiff_toFun) hC hT
    contMDiff_invFun := contMDiff_extendById hψ hψe hψb (hsmooth T.contMDiff_invFun) hC hinv
    left_inv := hcancel T.left_inv
    right_inv := hcancel T.right_inv
    zero := fun x => by
      by_cases hx : x ∈ range ψ
      · obtain ⟨q, rfl⟩ := hx
        rw [extendById_apply hψe.injective, T.zero]
      · exact extend_apply' _ _ _ hx
    boundary := fun s x hx => by
      have hnot : x ∉ ψ '' C := fun ⟨y, _, hy⟩ =>
        (I.isBoundaryPoint_iff_not_isInteriorPoint _).1 hx (hy ▸ (hφ.2.2 _).1)
      filter_upwards [(hC.image hψ.continuous).isClosed.isOpen_compl.mem_nhds hnot] with y hy
      exact hfix hT s y hy }, fun s x hx => hfix hT s x hx,
    fun s z => extendById_apply hψe.injective _ _⟩

end Canon
