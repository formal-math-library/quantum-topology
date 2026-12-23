import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CoreFinger
import Canon.Other.Proofs.Lemmas.Skein.Threading.Coloured
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# From a longitude to the core

In a surgery exchange a straight curve beside the core of an old tube, framed along itself, is a
circle round the new core, and the reverse. A straight curve in a tube, framed by any horizontal
vector, threads like the core.

## Main results

* `Canon.IsSurgeryExchange.tangentMap_exchange`
* `Canon.IsTubeSystem.isFramedLinkBand_straight`
* `Canon.IsTubeSystem.threadEach_straight_eq_core`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {n : ℕ}

namespace IsSurgeryExchange

variable {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N}
  {τ : Fin n → ℝ × ℂ → M} {σ : Fin n → ℝ × ℂ → N} {ψ : M → N}

/-- The exchange carries a straight curve beside an old core, framed along itself, to a circle
round the new core, framed along itself. -/
theorem tangentMap_exchange (G : IsSurgeryExchange o o' τ σ ψ) (i : Fin n) {r : ℝ} (hr : 0 < r)
    (t u : ℝ) :
    tangentMap (𝓡 3) (𝓡 3) ψ (tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (τ i)
        ⟨(u, r * unitPoint t), ((1 : ℝ), (0 : ℂ))⟩) =
      tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i)
        ⟨(t, r * unitPoint u), ((0 : ℝ), 2 * π * Complex.I * (r * unitPoint u))⟩ := by
  have hne : τ i (u, r * unitPoint t) ∉ tubeCores τ := fun h => by
    obtain ⟨j, x, e⟩ := mem_iUnion.1 h
    have h0 := (G.source_tubes.eq_imp _ _ _ _ e.symm).2.1
    rw [mul_eq_zero, Complex.ofReal_eq_zero] at h0
    exact h0.elim hr.ne' fun h => by simpa [h] using norm_unitPoint t
  let γ : ℝ → ℝ × ℂ := fun x => (x, r * unitPoint t)
  let δ : ℝ → ℝ × ℂ := fun x => (t, r * unitPoint x)
  have hγ : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℂ) γ u
      (ContinuousLinearMap.toSpanSingleton ℝ ((1 : ℝ), (0 : ℂ))) :=
    ((hasDerivAt_id u).prodMk (hasDerivAt_const u _)).hasFDerivAt.hasMFDerivAt
  have hδ' : HasDerivAt δ ((0 : ℝ), 2 * π * Complex.I * (r * unitPoint u)) u := by
    rw [show 2 * π * Complex.I * (r * unitPoint u) = (r : ℂ) * (2 * π * Complex.I * unitPoint u) by
      ring]
    exact (hasDerivAt_const u t).prodMk ((hasDerivAt_unitPoint u).const_mul (r : ℂ))
  have hδ : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℂ) δ u
      (ContinuousLinearMap.toSpanSingleton ℝ ((0 : ℝ), 2 * π * Complex.I * (r * unitPoint u))) :=
    hδ'.hasFDerivAt.hasMFDerivAt
  have hτ := ((G.source_tubes.isLocalDiffeomorph i).contMDiff.mdifferentiableAt (by simp)
    (x := γ u)).hasMFDerivAt
  have hψ := ((G.isLocalDiffeomorphAt _ hne).mdifferentiableAt (by simp)).hasMFDerivAt
  have hσ := ((G.target_tubes.isLocalDiffeomorph i).contMDiff.mdifferentiableAt (by simp)
    (x := δ u)).hasMFDerivAt
  have h1 := hψ.comp u (hτ.comp u hγ)
  rw [show ψ ∘ τ i ∘ γ = σ i ∘ δ from funext fun x => (G.exchange i t x r hr).symm] at h1
  have h2 : mfderiv (𝓡 3) (𝓡 3) ψ (τ i (γ u)) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (τ i) (γ u)
        (ContinuousLinearMap.toSpanSingleton ℝ ((1 : ℝ), (0 : ℂ)) 1)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) (δ u) (ContinuousLinearMap.toSpanSingleton ℝ
        ((0 : ℝ), 2 * π * Complex.I * (r * unitPoint u)) 1) :=
    congrArg (fun f => f (1 : ℝ)) (hasMFDerivAt_unique h1 (hσ.comp u hδ))
  rw [ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.toSpanSingleton_apply,
    one_smul, one_smul] at h2
  exact Bundle.TotalSpace.ext (G.exchange i t u r hr).symm (heq_of_eq h2)

end IsSurgeryExchange

namespace IsTubeSystem

variable {θ : Fin n → ℝ × ℂ → M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The differentials of a tube are periodic along it. -/
theorem tangentMap_add_one (h : IsTubeSystem θ) (i : Fin n) (t : ℝ) (z : ℂ) (v : ℝ × ℂ) :
    tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (θ i) ⟨(t + 1, z), v⟩ =
      tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (θ i) ⟨(t, z), v⟩ := by
  have hd : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (fun p : ℝ × ℂ => p + ((1 : ℝ), (0 : ℂ))) (t, z)
      (ContinuousLinearMap.id ℝ (ℝ × ℂ)) := ((hasFDerivAt_id _).add_const _).hasMFDerivAt
  have hc := (((h.isLocalDiffeomorph i).contMDiff.mdifferentiableAt (by simp)
    (x := (t, z) + ((1 : ℝ), (0 : ℂ)))).hasMFDerivAt).comp (t, z) hd
  rw [show θ i ∘ (fun p : ℝ × ℂ => p + ((1 : ℝ), (0 : ℂ))) = θ i from funext fun p =>
    (congrArg (θ i) (Prod.ext rfl (add_zero p.2) : p + ((1 : ℝ), (0 : ℂ)) = (p.1 + 1, p.2))).trans
      (h.periodic i p.1 p.2),
    show (t, z) + ((1 : ℝ), (0 : ℂ)) = (t + 1, z) by simp] at hc
  exact Bundle.TotalSpace.ext (h.periodic i t z)
    (heq_of_eq (congrArg (fun f => f v) hc.mfderiv).symm)

/-- Straight curves in the tubes framed by non-zero horizontal vectors give the bands of a framed
link. -/
theorem isFramedLinkBand_straight (h : IsTubeSystem θ) {c w : Fin n → ℂ} (hw : ∀ j, w j ≠ 0) :
    IsFramedLinkBand fun (j : Fin n) (t : ℝ) =>
      tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (θ j) ⟨(t, c j), ((0 : ℝ), w j)⟩ := by
  refine ⟨fun j => ?_, fun j t => h.tangentMap_add_one j t _ _, fun i j s t e => ?_, fun j t => ?_⟩
  · have hm : ContMDiff 𝓘(ℝ) (𝓘(ℝ, ℝ × ℂ).prod 𝓘(ℝ, ℝ × ℂ)) ∞
        fun t : ℝ => (((t, c j), ((0 : ℝ), w j)) : ModelProd (ℝ × ℂ) (ℝ × ℂ)) :=
      (contMDiff_id.prodMk_space contMDiff_const).prodMk contMDiff_const
    erw [chartedSpaceSelf_prod] at hm
    exact ((h.isLocalDiffeomorph j).contMDiff.contMDiff_tangentMap (by simp)).comp
      (contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp hm)
  · obtain ⟨hij, -, k, hk⟩ := h.eq_imp _ _ _ _ e
    exact ⟨hij, k, hk⟩
  · set D := (h.isLocalDiffeomorph j (t, c j)).mfderivToContinuousLinearEquiv (by simp) with hD
    have hv : curveVelocity (𝓡 3) (fun u => θ j (u, c j)) t = D ((1 : ℝ), (0 : ℂ)) := by
      have hp : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℂ) (fun u : ℝ => (u, c j)) t
          (ContinuousLinearMap.toSpanSingleton ℝ ((1 : ℝ), (0 : ℂ))) :=
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t _)).hasFDerivAt.hasMFDerivAt
      show mfderiv 𝓘(ℝ) (𝓡 3) (θ j ∘ fun u : ℝ => (u, c j)) t (1 : ℝ) = _
      rw [((((h.isLocalDiffeomorph j).contMDiff.mdifferentiableAt (by simp)
        (x := (t, c j))).hasMFDerivAt).comp t hp).mfderiv, hD]
      show mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (θ j) (t, c j)
        (ContinuousLinearMap.toSpanSingleton ℝ ((1 : ℝ), (0 : ℂ)) 1) =
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (θ j) (t, c j) ((1 : ℝ), (0 : ℂ))
      rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    show LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 3))
      ![curveVelocity (𝓡 3) (fun u => θ j (u, c j)) t, D ((0 : ℝ), w j)]
    rw [hv]
    refine LinearIndependent.pair_iff.2 fun a b e => ?_
    have e' : (a • ((1 : ℝ), (0 : ℂ)) + b • ((0 : ℝ), w j) : ℝ × ℂ) = 0 :=
      D.injective ((map_add D _ _).trans ((congrArg₂ (· + ·) (map_smul D a _)
        (map_smul D b _)).trans
        (e.trans (map_zero D).symm)))
    simpa [hw j] using e'

variable [T2Space M] {o : ManifoldOrientation (𝓡 3) M} {R : Type*} [CommRing R] {A : Rˣ}

/-- Straight curves in tubes, framed by non-zero horizontal vectors and run in either direction,
thread beside a link off the tubes like the cores with the constant framing. -/
theorem threadEach_straight_eq_core (h : IsTubeSystem θ) (K : FramedLink (𝓡 3) M)
    (hK : ∀ j, Disjoint K.image (range (θ j))) {c w : Fin n → ℂ} (hw : ∀ j, w j ≠ 0)
    (P : Fin n → Polynomial R) (S : Fin K.numComponents → Polynomial R)
    (L L' : FramedLink (𝓡 3) M) (rev : Fin n → Bool)
    (e : Fin n ⊕ Fin K.numComponents ≃ Fin L.numComponents)
    (e' : Fin n ⊕ Fin K.numComponents ≃ Fin L'.numComponents)
    (hL : ∀ j t, L.band (e (.inl j)) (if rev j then -t else t) =
      tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (θ j) ⟨(t, c j), ((0 : ℝ), w j)⟩)
    (hLK : ∀ k t, L.band (e (.inr k)) t = K.band k t)
    (hL' : ∀ j t, L'.band (e' (.inl j)) t =
      tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (θ j) ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩)
    (hL'K : ∀ k t, L'.band (e' (.inr k)) t = K.band k t) :
    SkeinModule.threadEach o A L (Sum.elim P S ∘ e.symm) =
      SkeinModule.threadEach o A L' (Sum.elim P S ∘ e'.symm) := by
  let C : Fin n → ℝ → ℂ := fun j s => ((1 - s : ℝ) : ℂ) * c j
  let W : Fin n → ℝ → ℂ := fun j s => w j * Complex.exp (-((s : ℂ) * Complex.log (w j)))
  let Φ : Fin n → ℝ × ℝ → TangentBundle (𝓡 3) M := fun j p =>
    tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (θ j) ⟨(p.2, C j p.1), ((0 : ℝ), W j p.1)⟩
  have hΦ : FramedLink.IsSmoothFamily Φ := by
    refine ⟨fun j => ?_, fun s => h.isFramedLinkBand_straight (c := fun j => C j s)
      (w := fun j => W j s) fun j => mul_ne_zero (hw j) (Complex.exp_ne_zero _)⟩
    have hC : ContDiff ℝ ∞ fun p : ℝ × ℝ => C j p.1 :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_fst)).mul contDiff_const
    have hW : ContDiff ℝ ∞ fun p : ℝ × ℝ => W j p.1 :=
      contDiff_const.mul
        (((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).neg.cexp)
    have hm : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℂ).prod 𝓘(ℝ, ℝ × ℂ)) ∞
        fun p : ℝ × ℝ => (((p.2, C j p.1), ((0 : ℝ), W j p.1)) : ModelProd (ℝ × ℂ) (ℝ × ℂ)) :=
      (contDiff_snd.prodMk hC).contMDiff.prodMk (contDiff_const.prodMk hW).contMDiff
    erw [chartedSpaceSelf_prod] at hm
    exact ((h.isLocalDiffeomorph j).contMDiff.contMDiff_tangentMap (by simp)).comp
      (contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp hm)
  have hd : ∀ s, Disjoint (hΦ.member s).image
      ((FramedLink.isSmoothFamily_const K).member s).image := fun s => by
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
    obtain ⟨j, u, hu⟩ := FramedLink.mem_image.1 hx'
    exact (hK i).notMem_of_mem_left (FramedLink.mem_image.2 ⟨j, u, hu⟩) (mem_range_self _)
  set F := hΦ.append (FramedLink.isSmoothFamily_const K) hd
  let Ψ : Fin K.numComponents → ℝ × ℝ → TangentBundle (𝓡 3) M := fun k p => K.band k p.2
  -- a member of the family with its colours renumbered
  have key : ∀ (s : ℝ) (T : FramedLink (𝓡 3) M) (r : Fin n → Bool)
      (f : Fin n ⊕ Fin K.numComponents ≃ Fin T.numComponents),
      (∀ j t, T.band (f (.inl j)) (if r j then -t else t) = Φ j (s, t)) →
      (∀ k t, T.band (f (.inr k)) t = K.band k t) →
      SkeinModule.threadEach o A T (Sum.elim P S ∘ f.symm) =
        SkeinModule.threadEach o A (F.member s) (Fin.append P S) := fun s T r f h₁ h₂ => by
    refine Eq.trans (congrArg (SkeinModule.threadEach o A T) ?_)
      (SkeinModule.threadEach_of_band_eq (K := F.member s) (K' := T) (finSumFinEquiv.symm.trans f)
        (Fin.append r fun _ => false) (fun i t => ?_) (Fin.append P S))
    · funext i
      obtain ⟨x, rfl⟩ := f.surjective i
      show Sum.elim P S (f.symm (f x)) = Fin.append P S (finSumFinEquiv (f.symm (f x)))
      rw [f.symm_apply_apply]
      rcases x with j | k <;> simp
    · show T.band (f (finSumFinEquiv.symm i)) (if Fin.append r _ i then -t else t) =
        Fin.append Φ Ψ i (s, t)
      induction i using Fin.addCases with
      | left j => simp [h₁]
      | right k => simp [h₂, Ψ]
  have e0 : ∀ j, C j 0 = c j ∧ W j 0 = w j := fun j => by simp [C, W]
  have e1 : ∀ j, C j 1 = 0 ∧ W j 1 = 1 := fun j => by
    simp [C, W, Complex.exp_neg, Complex.exp_log (hw j), hw j]
  rw [key 0 L rev e (fun j t => (hL j t).trans (congrArg₂
      (fun a b => tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (θ j) ⟨(t, a), ((0 : ℝ), b)⟩)
        (e0 j).1.symm (e0 j).2.symm)) hLK,
    key 1 L' (fun _ => false) e' (fun j t => (hL' j t).trans (congrArg₂
      (fun a b => tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (θ j) ⟨(t, a), ((0 : ℝ), b)⟩)
        (e1 j).1.symm (e1 j).2.symm)) hL'K]
  exact F.threadEach_eq _ 0 1

end IsTubeSystem

end Canon

end
