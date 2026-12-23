import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CompactIsotopy
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Motion
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Basic

/-!
# Isotopies of space inside the cube move tangles

An isotopy of space that fixes everything outside a compact part of the cube between the collars of
a tangle moves the tangle to one with the same collars by a motion.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein.RibbonTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {G : Tangle κ Coupon} {δ : ℝ} {g : Space → Space}

/-- The cube between the collars of height `δ` of its bottom and its top face. -/
def betweenCollars (δ : ℝ) : Set Space := {z | z ∈ modelBox ∧ |z 1| < 1 - δ}

/-- The part of the cube between two collars is open. -/
lemma isOpen_betweenCollars (δ : ℝ) : IsOpen (betweenCollars δ) := by
  simp only [betweenCollars, modelBox, ofPred_and, ofPred_forall]
  exact (isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const).inter
    (isOpen_lt (by fun_prop) continuous_const)

/-- A diffeomorphism of space is immersive. -/
lemma injective_mfderiv_diffeomorph (Φ : Space ≃ₘ⟮𝓡 3, 𝓡 3⟯ Space) (x : Space) :
    Injective (mfderiv (𝓡 3) (𝓡 3) Φ x) :=
  (Φ.mfderivToContinuousLinearEquiv (by simp) x).injective

/-- The end of an isotopy inside a set is immersive. -/
lemma injective_mfderiv_of_isIsotopicToIdIn {U : Set Space}
    (hg : IsIsotopicToIdIn (𝓡 3) U g) (x : Space) : Injective (mfderiv (𝓡 3) (𝓡 3) g x) := by
  obtain ⟨Φ, rfl⟩ := hg.exists_diffeomorph
  exact injective_mfderiv_diffeomorph Φ x

/-- The image of a tangle under the end of an isotopy inside a set. -/
def moved {U : Set Space} (G : Tangle κ Coupon) (hg : IsIsotopicToIdIn (𝓡 3) U g) :
    Tangle κ Coupon :=
  G.map hg.contMDiff hg.bijective.1 (injective_mfderiv_of_isIsotopicToIdIn hg)

/-- Between the collars a tangle is moved inside the cube with its collars unchanged. -/
theorem IsBoxed.moved (hG : IsBoxed G δ) (hg : IsIsotopicToIdIn (𝓡 3) (betweenCollars δ) g) :
    IsBoxed (RibbonTangle.moved G hg) δ := by
  have hin : ∀ {x}, x ∈ modelBox → g x ∈ modelBox := fun {x} hx => by
    by_cases h : x ∈ betweenCollars δ
    · exact (hg.mapsTo h).1
    · rwa [hg.apply_of_notMem h]
  -- off the moved region the map is the identity to first order
  have hid : ∀ {x}, 1 - δ ≤ |g x 1| → g x = x ∧ g =ᶠ[𝓝 x] id := fun {x} hx => by
    have h : x ∉ betweenCollars δ := fun h => (hg.mapsTo h).2.not_ge hx
    exact ⟨hg.apply_of_notMem h, hg.eventually_eq_self h⟩
  have hfree : ∀ i b, IsFreeEnd G i b →
      g (G.edge i ((b : ℕ) : ℝ)).proj = (G.edge i ((b : ℕ) : ℝ)).proj := fun i b h =>
    hg.apply_of_notMem fun hm => by
      have h1 := (hG.free_mem i b h).2.1
      have h2 := hm.2
      linarith [hG.pos]
  refine ⟨hG.pos, fun i t => hg.mapsTo (hG.loop_mem i t), fun c p hp =>
    hg.mapsTo (hG.coupon_mem c p hp), fun i t ht => hin (hG.edge_mem i t ht), fun i b h => ?_,
    fun i t ht hle => ?_⟩
  · show |g (G.edge i ((b : ℕ) : ℝ)).proj 0| < 1 ∧ |g (G.edge i ((b : ℕ) : ℝ)).proj 1| = 1 ∧
      g (G.edge i ((b : ℕ) : ℝ)).proj 2 = 0
    rw [hfree i b h]
    exact hG.free_mem i b h
  · change 1 - δ ≤ |g (G.edge i t).proj 1| at hle
    obtain ⟨hx, hev⟩ := hid hle
    rw [hx] at hle
    have hd : mfderiv (𝓡 3) (𝓡 3) g (G.edge i t).proj = ContinuousLinearMap.id ℝ _ := by
      rw [hev.mfderiv_eq, mfderiv_id]
    have hb : tangentMap (𝓡 3) (𝓡 3) g (G.edge i t) = G.edge i t := by
      refine Bundle.TotalSpace.ext hx (heq_of_eq ?_)
      show mfderiv (𝓡 3) (𝓡 3) g (G.edge i t).proj (G.edge i t).2 = _
      rw [hd]
      rfl
    have hv : (RibbonTangle.moved G hg).velocity (Sum.inr i) t = G.velocity (Sum.inr i) t :=
      (G.velocity_map _ _ _ (Sum.inr i) ht).trans (by
        show mfderiv (𝓡 3) (𝓡 3) g (G.edge i t).proj _ = _
        rw [hd]
        rfl)
    have hp : ribbonPointAt (RibbonTangle.moved G hg) (Sum.inr i) t =
        ribbonPointAt G (Sum.inr i) t :=
      Prod.ext hb (Prod.ext (Bundle.TotalSpace.ext hx (heq_of_eq hv)) rfl)
    show g (G.edge i t).proj 2 = 0 ∧ speed (RibbonTangle.moved G hg) (Sum.inr i) t 1 ≠ 0 ∧
      IsFramedLeft (ribbonPointAt (RibbonTangle.moved G hg) (Sum.inr i) t)
    rw [hp, hx, show speed (RibbonTangle.moved G hg) (Sum.inr i) t = speed G (Sum.inr i) t from hv]
    exact hG.collar i t ht hle

/-- Between the collars an isotopy of space gives a motion of a tangle to its image. -/
theorem IsBoxed.relIsotopic_moved (hG : IsBoxed G δ)
    (hg : IsIsotopicToIdIn (𝓡 3) (betweenCollars δ) g) :
    RelIsotopic G (RibbonTangle.moved G hg) := by
  have hg' := hg
  obtain ⟨Φ, hΦ, -, hΦ0, rfl, K, hK, hKV, hfix⟩ := hg'
  have hbox : ∀ s {x}, x ∈ modelBox → Φ s x ∈ modelBox := fun s {x} hx => by
    by_cases h : Φ s x ∈ K
    · exact (hKV h).1
    · rwa [← (Φ s).injective (hfix s _ h)] at hx
  have hloop : ∀ i t, (G.loop i t).proj ∈ modelBox := fun i t => (hG.loop_mem i t).1
  have hF := contMDiff_tangentMap_family (g := fun s x => Φ s x) hΦ
  have hzero : ∀ b : TangentBundle (𝓡 3) Space, tangentMap (𝓡 3) (𝓡 3) (Φ 0) b = b := fun b => by
    rw [show (Φ 0 : Space → Space) = id from funext hΦ0, tangentMap_id]
    rfl
  -- near the free ends nothing moves
  have hend : ∀ q : Fin G.numEdges × Fin 2, ∃ η > 0, IsFreeEnd G q.1 q.2 → ∀ t ∈ Icc (0 : ℝ) 1,
      |t - ((q.2 : ℕ) : ℝ)| < η → (G.edge q.1 t).proj ∉ K := by
    rintro ⟨i, b⟩
    by_cases hf : IsFreeEnd G i b
    swap
    · exact ⟨1, one_pos, fun h => absurd h hf⟩
    have hbI : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
    have hnot : (G.edge i ((b : ℕ) : ℝ)).proj ∈ Kᶜ := fun h => by
      have h1 := (hG.free_mem i b hf).2.1
      have h2 := (hKV h).2
      linarith [hG.pos]
    have hc := (G.mdifferentiableWithinAt_edge i hbI).continuousWithinAt
    obtain ⟨η, hη, hsub⟩ :=
      Metric.mem_nhdsWithin_iff.1 (hc (hK.isClosed.isOpen_compl.mem_nhds hnot))
    exact ⟨η, hη, fun _ t ht htη => hsub ⟨by rwa [Metric.mem_ball, Real.dist_eq], ht⟩⟩
  choose η hη hηK using hend
  obtain ⟨η₀, hη₀, hle⟩ : ∃ η₀ > (0 : ℝ), ∀ q, η₀ ≤ η q := by
    rcases isEmpty_or_nonempty (Fin G.numEdges × Fin 2) with h | h
    · exact ⟨1, one_pos, isEmptyElim⟩
    · obtain ⟨q₀, hq₀⟩ := Finite.exists_min η
      exact ⟨η q₀, hη q₀, hq₀⟩
  refine Motion.relIsotopic
    { loop := fun i p => tangentMap (𝓡 3) (𝓡 3) (Φ p.1) (G.loop i p.2)
      edge := fun i p => tangentMap (𝓡 3) (𝓡 3) (Φ p.1) (G.edge i p.2)
      coupon := fun c p => Φ p.1 (G.coupon c p.2)
      smooth_loop := fun i => hF.comp (contDiff_fst.contMDiff.prodMk
        ((G.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff))
      smooth_edge := fun i => hF.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
        ((G.smooth_edge i).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2))
      smooth_coupon := fun c => hΦ.comp (contDiff_fst.contMDiff.prodMk
        ((G.smooth_coupon c).comp contDiff_snd.contMDiff))
      exists_tangle := fun s => ⟨G.map (Φ s).contMDiff (Φ s).injective
        (injective_mfderiv_diffeomorph (Φ s)), rfl, Equiv.refl _, Equiv.refl _, Equiv.refl _,
        fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
        fun _ _ _ => rfl⟩
      loop_zero := fun i t => hzero _
      edge_zero := fun i t _ => hzero _
      coupon_zero := fun c p _ => hΦ0 _
      numEnds_eq := rfl
      hasPieces_one := ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl,
        fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
      loop_mem := fun i s t => hbox s (hloop i t)
      edge_mem := fun i s t ht => hbox s (hG.edge_mem i t ht)
      coupon_mem := fun c s p hp => hbox s (hG.coupon_mem c p hp).1
      fixed_ends := ⟨η₀, hη₀, fun i b hf s t ht htη => ?_⟩ }
  have hev : (Φ s : Space → Space) =ᶠ[𝓝 (G.edge i t).proj] id :=
    eventuallyEq_of_mem (hK.isClosed.isOpen_compl.mem_nhds
      (hηK (i, b) hf t ht (htη.trans_le (hle _)))) fun y hy => hfix s y hy
  refine Bundle.TotalSpace.ext hev.eq_of_nhds (heq_of_eq ?_)
  show mfderiv (𝓡 3) (𝓡 3) (Φ s) (G.edge i t).proj (G.edge i t).2 = _
  rw [hev.mfderiv_eq, mfderiv_id]
  rfl

end Canon.Skein.RibbonTangle
